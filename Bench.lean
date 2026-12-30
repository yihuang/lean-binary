import Binary

/-!
# Bench

Micro-benchmark for the `@[csimp]` implementations of `Binary.Fast` and
`Binary.UInt256`.  Build and run with `lake build bench &&
./.lake/build/bin/bench`; it exits non-zero if a fast path disagrees with its
definition.

`ref` is the pipeline the definitions describe, spelled out here so that
`@[csimp]` cannot rewrite it: `encodeBE` and `encodeLE` carry no `@[csimp]`
attribute, so `natsToUInt8 (encodeBE len n)` compiles to exactly what
`encodeBEU` used to.  `now` is what any module importing `Binary.Fast`
(directly or transitively) actually runs today — including the calls written
as `encodeBEU`, which is why measuring `encodeBEU` itself would show no
difference.

Inputs vary with the loop counter: on a constant argument the Lean compiler
caches the closed term and every row measures nothing.
-/

open Binary

def reps : Nat := 20000
def trials : Nat := 5

/-- One timed pass of `n` iterations: elapsed nanoseconds and checksum. -/
def onePass (n : Nat) (act : Nat → Nat) : IO (Nat × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut checksum := 0
  for i in [0:n] do
    checksum := checksum + act i
  let t1 ← IO.monoNanosNow
  return (t1 - t0, checksum)

/-- Discard one warmup pass, then report the fastest of `trials`.  A single
unwarmed pass tracks machine state closely enough that whole tables drift 20%
between runs; the minimum is the pass least perturbed by the scheduler. -/
def timeIt (label : String) (act : Nat → Nat) (n : Nat := reps) (unit : String := "op") :
    IO Unit := do
  let _ ← onePass n act
  let mut best := 0
  let mut checksum := 0
  for _ in [0:trials] do
    let (ns, c) ← onePass n act
    checksum := c
    if best == 0 || ns < best then best := ns
  IO.println s!"  {label}: {best / n} ns/{unit}  (checksum {checksum % 97})"

/-- Time one full pass over every word of a buffer, reported per word. -/
def timeItWords (label : String) (words : Nat) (read : Nat → Nat) : IO Unit :=
  timeIt label (fun i => read (i * 32) % 97) words "word"

def w : Nat := 0x123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0

/-! The layered pipeline, written out so `@[csimp]` cannot rewrite it. -/

def encodeLEURef (len n : Nat) : List UInt8 := natsToUInt8 (encodeLE len n)
def encodeBEURef (len n : Nat) : List UInt8 := natsToUInt8 (encodeBE len n)
def encodeLEBytesRef (len n : Nat) : ByteArray := (natsToUInt8 (encodeLE len n)).toByteArray
def encodeBEBytesRef (len n : Nat) : ByteArray := (natsToUInt8 (encodeBE len n)).toByteArray
def decodeLEURef (bs : List UInt8) : Nat := decodeLE (uint8ToNats bs)
def decodeBEURef (bs : List UInt8) : Nat := decodeBE (uint8ToNats bs)
def decodeBEBytesRef (ba : ByteArray) : Nat := decodeBE (uint8ToNats ba.data.toList)
def decodeLEBytesRef (ba : ByteArray) : Nat := decodeLE (uint8ToNats ba.data.toList)

/-! The minimal and signed codecs, routed through the `List Nat` pipeline —
what a module that misses the `Binary.Fast` import scoping (or a signed layer
that delegated down to `encodeBE`) would actually compile. These rows guard
the regression the library docs warn about. -/

def encodeBEMinBytesRef (n : Nat) : ByteArray :=
  (natsToUInt8 (encodeBE (minBytes n) n)).toByteArray
def encodeTwosBEBytesRef (len : Nat) (v : Int) : ByteArray :=
  (natsToUInt8 (encodeBE len (twosRep len v))).toByteArray

/-! The `UInt256` bridges as their definitions spell them.  `ofBitVec` and
`toNat` carry no `@[csimp]`, so these go through the bit vector and a wide
`Nat`. -/

def ofNatRef (n : Nat) : UInt256 := UInt256.ofBitVec (BitVec.ofNat 256 n)
def ofIntRef (i : Int) : UInt256 :=
  if 0 ≤ i then ofNatRef i.toNat else ofNatRef (2 ^ 256 - ((-i).toNat % 2 ^ 256))
def toIntRef (x : UInt256) : Int :=
  if x.toNat < 2 ^ 255 then (x.toNat : Int) else (x.toNat : Int) - ((2 ^ 256 : Nat) : Int)
def ofBEByteArrayRef (ba : ByteArray) : UInt256 := ofNatRef (decodeBEU ba.data.toList)
def toBEBytesRef (x : UInt256) : List UInt8 := encodeBEU 32 x.toNat
def ofBEBytesRef (bs : List UInt8) : UInt256 := ofNatRef (decodeBEU bs)
def u64ToBEBytesRef (x : UInt64) : List UInt8 := encodeBEU 8 x.toNat
def u64OfBEBytesRef (bs : List UInt8) : UInt64 := UInt64.ofNat (decodeBEU bs)

/-- A checksum of a word that stays in machine words: `toNat` of a limb at or
above `2 ^ 63` is a bignum, and would be the row. -/
def fold (x : UInt256) : Nat := ((x.l0 ^^^ x.l1 ^^^ x.l2 ^^^ x.l3) % 251).toNat

/-! ## word operations

Each row costs what its limb form does: the bitwise three are limbwise, `add`
carries, `sub` is two adds and a complement, `mul` is six full limb products and
four wrapping ones. -/

def opWords : Array UInt256 :=
  (List.range 256).toArray.map fun i =>
    ⟨0x1234567890abcdef, 0xfedcba0987654321, 0x0f1e2d3c4b5a6978, 0x1122334455667788 + i.toUInt64⟩

/-- The same words as 32-byte buffers and as byte lists, and small negatives. -/
def wordBufs : Array ByteArray := opWords.map UInt256.toBEByteArray
def wordLists : Array (List UInt8) := opWords.map UInt256.toBEBytes
def negWords : Array UInt256 :=
  (List.range 256).toArray.map fun i => ~~~(⟨0, 0, 0, 1000 + i.toUInt64⟩ : UInt256)

/-- `n` applications, returning a checksum so nothing is dead code.  `n` reaches
the loop, or Lean floats the whole call into a cached constant.

`f` is a parameter, so every row pays an indirect call the operation itself
would not — read these against each other, not as the cost of one `&&&`. -/
def opRun (f : UInt256 → UInt256 → UInt256) (n : Nat) : Nat := Id.run do
  let mut acc : UInt64 := 0
  for i in [0:n] do
    acc := acc ^^^ (f opWords[i % 256]! opWords[(i + 7) % 256]!).l3
  return acc.toNat

/-! ## filling a buffer with words

The three routes a caller has for putting `words` words into a buffer:
appending whole encodings (the `HAppend` route, already `@[csimp]`-fast
underneath), copying encodings into a pre-sized buffer (`copySlice`), and
the limb-direct in-place writer.  The target is uniquely referenced in all
three, so the rows are about the writes themselves, not buffer cloning. -/

/-- Append whole encodings to a growing buffer. -/
def fillAppend (words : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (words * 32)
  for i in [0:words] do
    b := b ++ UInt256.toBEByteArray opWords[i % 256]!
  return b

/-- Copy encodings into a pre-sized buffer, one `copySlice` per word. -/
def fillCopy (words : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.mk (Array.replicate (words * 32) 0)
  for i in [0:words] do
    b := ByteArray.copySlice (UInt256.toBEByteArray opWords[i % 256]!) 0 b (i * 32) 32
  return b

/-- Write the words straight into a pre-sized buffer, `writeBEAt` per word.
The recursive form carries the size invariant (`b.size = words * 32`) and the
bound that keeps an offset from wrapping; the `for` loop would expose neither. -/
def fillWriteAtAux (words : Nat) (hcap : words * 32 < 2 ^ 32)
    (i : Nat) (b : ByteArray) (hb : b.size = words * 32) : ByteArray :=
  if h : i < words then
    fillWriteAtAux words hcap (i + 1)
      (UInt256.writeBEAt opWords[i % 256]! b (USize.ofNat (i * 32))
        (by rw [USize.toNat_ofNat_of_lt_32 (by omega), hb]; omega))
      (by rw [UInt256.size_writeBEAt]; exact hb)
  else
    b
termination_by words - i

def fillWriteAt (words : Nat) (hcap : words * 32 < 2 ^ 32) : ByteArray :=
  fillWriteAtAux words hcap 0 (ByteArray.mk (Array.replicate (words * 32) 0))
    (by simp [ByteArray.size])

def fillPushBE (words : Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (words * 32)
  for i in [0:words] do
    b := UInt256.pushBE opWords[i % 256]! b
  return b

def benchOps : IO Unit := do
  -- a process starts on a cold core: unwarmed, the first row read up to 70% high
  let _ ← onePass (5 * reps) (fun i => opRun UInt256.and (64 + i % 3))
  IO.println "== word operations (2000 per call) =="
  timeItWords "and " 64 (fun i => opRun UInt256.and (2000 + i % 3))
  timeItWords "or  " 64 (fun i => opRun UInt256.or  (2000 + i % 3))
  timeItWords "xor " 64 (fun i => opRun UInt256.xor (2000 + i % 3))
  timeItWords "add " 64 (fun i => opRun UInt256.add (2000 + i % 3))
  timeItWords "sub " 64 (fun i => opRun UInt256.sub (2000 + i % 3))
  timeItWords "mul " 64 (fun i => opRun UInt256.mul (2000 + i % 3))

def main : IO Unit := do
  benchOps
  IO.println "== encode one 32-byte word =="
  timeIt "baseline: one bignum add" (fun i => (w + i) % 256)
  timeIt "encodeBEU        (ref) " (fun i => (encodeBEURef 32 (w + i)).length)
  timeIt "encodeBEU        (now) " (fun i => (encodeBEU 32 (w + i)).length)
  timeIt "encodeLEU        (ref) " (fun i => (encodeLEURef 32 (w + i)).length)
  timeIt "encodeLEU        (now) " (fun i => (encodeLEU 32 (w + i)).length)
  timeIt "encodeBEBytes    (ref) " (fun i => (encodeBEBytesRef 32 (w + i)).size)
  timeIt "encodeBEBytes    (now) " (fun i => (encodeBEBytes 32 (w + i)).size)
  timeIt "encodeLEBytes    (ref) " (fun i => (encodeLEBytesRef 32 (w + i)).size)
  timeIt "encodeLEBytes    (now) " (fun i => (encodeLEBytes 32 (w + i)).size)
  IO.println "== encode one 32-byte word, width computed / signed =="
  timeIt "encodeBEMinBytes (ref) " (fun i => (encodeBEMinBytesRef (w + i)).size)
  timeIt "encodeBEMinBytes (now) " (fun i => (encodeBEMinBytes (w + i)).size)
  timeIt "encodeTwosBEBytes(ref) " (fun i => (encodeTwosBEBytesRef 32 (-(w + i : Int))).size)
  timeIt "encodeTwosBEBytes(now) " (fun i => (encodeTwosBEBytes 32 (-(w + i : Int))).size)
  IO.println "== decode one 32-byte word =="
  let bs := encodeBEU 32 w
  let ba := encodeBEBytes 32 w
  timeIt "decodeBEU        (ref) " (fun i => decodeBEURef bs % 97 + i % 2)
  timeIt "decodeBEU        (now) " (fun i => decodeBEU bs % 97 + i % 2)
  timeIt "decodeLEU        (ref) " (fun i => decodeLEURef bs % 97 + i % 2)
  timeIt "decodeLEU        (now) " (fun i => decodeLEU bs % 97 + i % 2)
  timeIt "decodeBEBytes    (ref) " (fun i => decodeBEBytesRef ba % 97 + i % 2)
  timeIt "decodeBEBytes    (now) " (fun i => decodeBEBytes ba % 97 + i % 2)
  timeIt "decodeLEBytes    (ref) " (fun i => decodeLEBytesRef ba % 97 + i % 2)
  timeIt "decodeLEBytes    (now) " (fun i => decodeLEBytes ba % 97 + i % 2)
  IO.println "== read every 32-byte word out of one buffer =="
  -- What a field-at-a-time reader does: the slicing spelled out (`ref`) walks
  -- the buffer from the front for every window, so the pass is quadratic in
  -- the word count; the windowed read is O(32) per word.
  for words in [16, 128] do
    let buf := encodeBEBytes (words * 32) w
    IO.println s!"-- {words} words ({buf.size} bytes)"
    timeItWords "slice + decode      (ref) " words
      (fun off => decodeBEU ((buf.data.toList.drop off).take 32))
    timeItWords "decodeBEBytesFrom   (now) " words
      (fun off => decodeBEBytesFrom buf off 32)
  -- The buffer above is one value zero-padded to width, so all but its last
  -- word are zero — the cheap case, where the accumulator never leaves zero.
  -- This one is full width in every word, which is what an ABI `uint256[]` of
  -- amounts or hashes is, and it is what the `Nat` codec is slowest at.
  let wide : ByteArray := Id.run do
    let mut b := ByteArray.emptyWithCapacity (128 * 32)
    for i in [0:128] do
      b := b ++ encodeBEBytes 32 (w + i)
    return b
  IO.println s!"-- 128 words, every one full width ({wide.size} bytes)"
  timeItWords "decodeBEBytesFrom (as Nat) " 128
    (fun off => decodeBEBytesFrom wide off 32)
  timeItWords "slice + decodeLEU      (ref) " 128
    (fun off => decodeLEU ((wide.data.toList.drop off).take 32))
  timeItWords "decodeLEBytesFrom (as Nat) " 128
    (fun off => decodeLEBytesFrom wide off 32)
  -- the same word read straight into limbs: no `Nat` is built at all
  timeItWords "ofBEByteArrayAt  (as limbs)" 128
    (fun off => if h : off + 32 ≤ wide.size then
        let v := UInt256.ofBEByteArrayAt wide off h
        (v.l0 ^^^ v.l1 ^^^ v.l2 ^^^ v.l3).toNat
      else 0)
  IO.println "== write one word into a shared buffer =="
  -- The target is shared with the closure, so every route pays the same
  -- one copy of it; the rows isolate the write itself.  `ref` is the list
  -- splice `writeBEAt_eq` states, `ref2` the practical copy route a caller
  -- had before: encode to a fresh array, `copySlice` it in.
  let buf64 := encodeBEBytes (64 * 32) w
  have hbuf : buf64.size = 64 * 32 := by
    change (encodeBEBytes (64 * 32) w).size = 64 * 32
    simp only [size_encodeBEBytes]
  timeIt "splice take++enc++drop (ref) " (fun i =>
    let off := i % 64 * 32
    let x := opWords[i % 256]!
    ((buf64.data.toList.take off ++ UInt256.toBEBytes x
      ++ buf64.data.toList.drop (off + 32)).toByteArray).size)
  timeIt "copySlice of encode    (ref2)" (fun i =>
    (ByteArray.copySlice (UInt256.toBEByteArray opWords[i % 256]!) 0
      buf64 (i % 64 * 32) 32).size)
  have hoff (i : Nat) : (USize.ofNat (i % 64 * 32)).toNat + 32 ≤ buf64.size := by
    rw [USize.toNat_ofNat_of_lt_32 (by omega)]; omega
  timeIt "writeBEAt              (now) " (fun i =>
    (UInt256.writeBEAt opWords[i % 256]! buf64 (USize.ofNat (i % 64 * 32)) (hoff i)).size)
  timeIt "writeLEAt              (now) " (fun i =>
    (UInt256.writeLEAt opWords[i % 256]! buf64 (USize.ofNat (i % 64 * 32)) (hoff i)).size)
  IO.println "== fill a fresh 64-word buffer (unique target) =="
  timeIt "++ toBEByteArray    (ref) " (fun i => (fillAppend (64 + i % 3)).size)
  timeIt "copySlice loop      (ref2)" (fun i => (fillCopy (64 + i % 3)).size)
  timeIt "writeBEAt loop     (now) " (fun i => (fillWriteAt (64 + i % 3) (by omega)).size)
  -- the two pre-sized rows above build their zeroed target inside the timed
  -- call; this is that alone, to be read off them
  timeIt "zeroed target alone       " (fun i =>
    (ByteArray.mk (Array.replicate ((64 + i % 3) * 32) 0)).size)
  IO.println "== append one word (push) =="
  timeIt "pushBE             (now) " (fun i => (fillPushBE (64 + i % 3)).size)
  IO.println "== a word and its Nat / Int views =="
  timeIt "ofNat, below 2^64  (ref) " (fun i => fold (ofNatRef (i + 5)))
  timeIt "ofNat, below 2^64  (now) " (fun i => fold (UInt256.ofNat (i + 5)))
  timeIt "ofNat, full width  (ref) " (fun i => fold (ofNatRef (w + i)))
  timeIt "ofNat, full width  (now) " (fun i => fold (UInt256.ofNat (w + i)))
  timeIt "ofInt, -small      (ref) " (fun i => fold (ofIntRef (-((i + 5 : Nat) : Int))))
  timeIt "ofInt, -small      (now) " (fun i => fold (UInt256.ofInt (-((i + 5 : Nat) : Int))))
  timeIt "toInt, -small      (ref) " (fun i => if toIntRef negWords[i % 256]! < 0 then 1 else 2)
  timeIt "toInt, -small      (now) " (fun i => if (negWords[i % 256]!).toInt < 0 then 1 else 2)
  IO.println "== a word from its own 32-byte buffer, and as a byte list =="
  timeIt "ofBEByteArray      (ref) " (fun i => fold (ofBEByteArrayRef wordBufs[i % 256]!))
  timeIt "ofBEByteArray      (now) " (fun i => fold (UInt256.ofBEByteArray wordBufs[i % 256]!))
  timeIt "toBEBytes          (ref) " (fun i => (toBEBytesRef opWords[i % 256]!).length)
  timeIt "toBEBytes          (now) " (fun i => (UInt256.toBEBytes opWords[i % 256]!).length)
  timeIt "ofBEBytes          (ref) " (fun i => fold (ofBEBytesRef wordLists[i % 256]!))
  timeIt "ofBEBytes          (now) " (fun i => fold (UInt256.ofBEBytes wordLists[i % 256]!))
  IO.println "== UInt64 as a byte list, value above 2^63 =="
  let hi : UInt64 := 0xfedcba0987654321
  timeIt "UInt64.toBEBytes   (ref) " (fun i => (u64ToBEBytesRef (hi + i.toUInt64)).length)
  timeIt "UInt64.toBEBytes   (now) " (fun i => (UInt64.toBEBytes (hi + i.toUInt64)).length)
  timeIt "UInt64.ofBEBytes   (ref) " (fun i =>
    ((u64OfBEBytesRef [0xfe, 0xdc, 0xba, 0x09, 0x87, 0x65, 0x43, UInt8.ofNat i]) % 251).toNat)
  timeIt "UInt64.ofBEBytes   (now) " (fun i =>
    ((UInt64.ofBEBytes [0xfe, 0xdc, 0xba, 0x09, 0x87, 0x65, 0x43, UInt8.ofNat i]) % 251).toNat)
  IO.println "== agreement (this is what the @[csimp] theorems assert) =="
  let x := opWords[3]!
  let neg := negWords[3]!
  let checks : List (String × Bool) := [
    ("encodeBEU", encodeBEU 32 w == encodeBEURef 32 w),
    ("encodeLEU", encodeLEU 32 w == encodeLEURef 32 w),
    ("encodeBEBytes", encodeBEBytes 32 w == encodeBEBytesRef 32 w),
    ("encodeLEBytes", encodeLEBytes 32 w == encodeLEBytesRef 32 w),
    ("decodeBEU", decodeBEU bs == decodeBEURef bs),
    ("decodeLEU", decodeLEU bs == decodeLEURef bs),
    ("decodeBEBytes", decodeBEBytes ba == decodeBEBytesRef ba),
    ("decodeLEBytes", decodeLEBytes ba == decodeLEBytesRef ba),
    ("decodeBEBytesFrom", decodeBEBytesFrom wide 61 45 == decodeBEU ((wide.data.toList.drop 61).take 45)),
    ("decodeLEBytesFrom", decodeLEBytesFrom wide 61 45 == decodeLEU ((wide.data.toList.drop 61).take 45)),
    ("encodeBEMinBytes", encodeBEMinBytes w == encodeBEMinBytesRef w),
    ("encodeTwosBEBytes", encodeTwosBEBytes 32 (-(w : Int)) == encodeTwosBEBytesRef 32 (-(w : Int))),
    ("ofNat", UInt256.ofNat (w * 7 + 5) == ofNatRef (w * 7 + 5) && UInt256.ofNat 5 == ofNatRef 5),
    ("ofInt", UInt256.ofInt (-(w : Int)) == ofIntRef (-(w : Int)) && UInt256.ofInt (-5) == ofIntRef (-5)),
    ("toInt", x.toInt == toIntRef x && neg.toInt == toIntRef neg),
    ("add / sub", (x + neg).toNat == (x.toNat + neg.toNat) % 2 ^ 256
      && (x - neg).toNat == (2 ^ 256 - neg.toNat + x.toNat) % 2 ^ 256),
    ("ofBEByteArray", UInt256.ofBEByteArray wordBufs[3]! == ofBEByteArrayRef wordBufs[3]!
      && UInt256.ofBEByteArray ba == ofBEByteArrayRef ba),
    ("ofLEByteArray", UInt256.ofLEByteArray (UInt256.toLEByteArray x) == x),
    ("toBEBytes", UInt256.toBEBytes x == toBEBytesRef x && UInt256.toLEBytes x == (toBEBytesRef x).reverse),
    ("ofBEBytes", UInt256.ofBEBytes wordLists[3]! == ofBEBytesRef wordLists[3]!
      && UInt256.ofLEBytes (wordLists[3]!).reverse == x),
    ("UInt64 codecs", UInt64.toBEBytes hi == u64ToBEBytesRef hi
      && UInt64.ofBEBytes (u64ToBEBytesRef hi) == hi && UInt64.ofLEBytes (UInt64.toLEBytes hi) == hi)]
  let bad := (checks.filter (!·.2)).map (·.1)
  unless bad.isEmpty do
    throw (IO.userError s!"fast paths that disagree with their definition: {bad}")
  IO.println s!"  all {checks.length} agree"
