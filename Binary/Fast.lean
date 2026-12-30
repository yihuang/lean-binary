import Binary.ByteArray

/-!
# Binary.Fast

Efficient **compiled implementations** of the codecs, each proved equal to the
definition it replaces and registered with `@[csimp]`.

## What costs what

`encodeLE` walks the value one digit at a time:

```
| len+1, n => (n % 256) :: encodeLE len (n / 256)
```

`n` is an arbitrary `Nat`, so above `2 ^ 63` it is a GMP bignum and each `/`
and `%` is a call that allocates.  A 32-byte word costs 32 of them — about
4.8 µs, against ~30 ns for all the list plumbing around it.  Decoding is the
mirror image: one bignum multiply-and-add per byte.

## The fix: one bignum operation per eight bytes

`Nat` arithmetic is only expensive while the operand is a bignum.  The fast
codecs therefore work **eight bytes at a time**: `UInt64.ofNat n` takes the low
64 bits into a machine word (no allocation), those eight bytes are produced or
consumed with `UInt64` shifts and multiplies (free), and a single `n >>> 64`
advances to the next chunk.  A 32-byte word costs 4 bignum operations instead
of 32.

Chunking is licensed by two `Binary.Core` laws, `encodeLE_add` (a fixed-width
encoding may be computed in pieces) and `encodeLE_mod_of_dvd` (the low `len`
bytes only depend on `n` modulo anything `256 ^ len` divides, which is what
makes it sound to read a chunk out of a *truncating* `UInt64`), together with
their `Binary.UInt8` liftings.  This module adds only what is specific to the
64-bit window and the machine-word arithmetic.

## Why `@[csimp]`

The definitions — and therefore every theorem about them — are untouched; the
compiler is told to run a different function, on the strength of a proof that
the two are equal.  Nothing here is trusted: each `..._eq_fast` theorem is an
ordinary theorem, and deleting the `@[csimp]` attributes would change
performance and nothing else.

`@[csimp]` rewrites calls in modules compiled *after* the attribute is in
scope, so this module is imported by the codec modules built on it
(`Binary.Fixed`, `Binary.Minimal`, `Binary.Signed`, `Binary.UInt256`) rather than
the other way round; anything downstream of those gets the fast code too.
-/

namespace Binary

/-! ## The 64-bit window

`UInt64.ofNat n` truncates to `n % 2 ^ 64`.  These four facts say that this is
invisible to the low eight bytes, and that `n >>> 64` is exactly "drop them". -/

/-- `2 ^ 64` is eight bytes' worth: the radix of every chunk step. -/
theorem two_pow_64_eq : (2 : Nat) ^ 64 = 256 ^ 8 := by
  rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]

/-- Advancing to the next chunk is division by the radix. -/
theorem shiftRight_64 (n : Nat) : n >>> 64 = n / 256 ^ 8 := by
  rw [Nat.shiftRight_eq_div_pow, two_pow_64_eq]

/-- Attaching a decoded chunk is multiplication by the radix. -/
theorem shiftLeft_64 (n : Nat) : n <<< 64 = n * 256 ^ 8 := by
  rw [Nat.shiftLeft_eq, two_pow_64_eq]

/-- Shifting distributes over addition.  Named after core's `Int.add_shiftLeft`,
which is this statement one type up; core has no `Nat` counterpart.  Not to be
confused with `Nat.shiftLeft_add`, which composes two shifts. -/
theorem add_shiftLeft (a b k : Nat) : (a + b) <<< k = (a <<< k) + (b <<< k) := by
  rw [Nat.shiftLeft_eq, Nat.add_mul, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq]

/-- A value `a` bytes up, shifted by `k` bits. -/
theorem pow256_mul_shiftLeft (a n k : Nat) : (256 ^ a * n) <<< k = n <<< (k + 8 * a) := by
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_add, Nat.pow_mul]
  ac_rfl

/-- `256 ^ len` divides `2 ^ 64` whenever `len ≤ 8`: the side condition that
lets a `len`-byte encoding be read out of a truncating `UInt64`. -/
theorem pow256_dvd_two_pow_64 {len : Nat} (h : len ≤ 8) : 256 ^ len ∣ 2 ^ 64 := by
  rw [show (256 : Nat) ^ len = 2 ^ (8 * len) by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]]
  exact Nat.pow_dvd_pow 2 (by omega)

/-- Up to eight bytes do not notice the 64-bit window. -/
theorem encodeLEU_window {len : Nat} (h : len ≤ 8) (n : Nat) :
    encodeLEU len (UInt64.ofNat n).toNat = encodeLEU len n := by
  rw [UInt64.toNat_ofNat', encodeLEU_mod_of_dvd (pow256_dvd_two_pow_64 h)]

theorem encodeBEU_window {len : Nat} (h : len ≤ 8) (n : Nat) :
    encodeBEU len (UInt64.ofNat n).toNat = encodeBEU len n := by
  rw [UInt64.toNat_ofNat', encodeBEU_mod_of_dvd (pow256_dvd_two_pow_64 h)]

/-- One chunk step: the low eight bytes come from the machine word, the rest
from `n` shifted down by 64 bits. -/
theorem encodeLEU_chunk {len : Nat} (h : 8 ≤ len) (n : Nat) :
    encodeLEU len n = encodeLEU 8 (UInt64.ofNat n).toNat ++ encodeLEU (len - 8) (n >>> 64) := by
  rw [encodeLEU_window (Nat.le_refl 8), shiftRight_64, ← encodeLEU_add,
    show 8 + (len - 8) = len by omega]

theorem encodeBEU_chunk {len : Nat} (h : 8 ≤ len) (n : Nat) :
    encodeBEU len n = encodeBEU (len - 8) (n >>> 64) ++ encodeBEU 8 (UInt64.ofNat n).toNat := by
  rw [encodeBEU_window (Nat.le_refl 8), shiftRight_64, ← encodeBEU_add,
    show 8 + (len - 8) = len by omega]

/-! ## Emitting a chunk

Four emitters, one per output shape the fast encoders need: a list built
directly, a list consed onto an accumulator, and the two `ByteArray`
equivalents.  All four run on `UInt64` alone. -/

/-- Shifting a machine word right by 8 divides its value by 256. -/
theorem toNat_shiftRight_eight (x : UInt64) : (x >>> 8).toNat = x.toNat / 256 := by
  rw [UInt64.toNat_shiftRight, show (UInt64.toNat 8 % 64) = 8 by decide,
    Nat.shiftRight_eq_div_pow]

/-- A machine word's byte `0` is the `Nat` digit `n % 256`. -/
theorem toUInt8_eq_ofNat_mod (x : UInt64) : x.toUInt8 = UInt8.ofNat (x.toNat % 256) := by
  rw [← UInt8.toNat_inj, UInt64.toNat_toUInt8, UInt8.toNat_ofNat']
  show x.toNat % 256 = x.toNat % 256 % 256
  rw [Nat.mod_mod]

/-- A machine word's byte `l` — one shift, then truncate — is the `Nat` digit
`n / 256 ^ l % 256`, as long as the shift stays inside the word. -/
theorem toUInt8_shiftRight_digit (x : UInt64) {l : Nat} (h : l ≤ 7) :
    (x >>> UInt64.ofNat (8 * l)).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ l % 256) := by
  rw [toUInt8_eq_ofNat_mod, UInt64.toNat_shiftRight, UInt64.toNat_ofNat',
    show 8 * l % 2 ^ 64 % 64 = 8 * l by omega, Nat.shiftRight_eq_div_pow,
    show (2 : Nat) ^ (8 * l) = 256 ^ l by rw [Nat.pow_mul]]

/-- The low `len` bytes of a machine word, least significant first. -/
def leChunk (len : Nat) (x : UInt64) : List UInt8 :=
  match len with
  | 0 => []
  | l + 1 => x.toUInt8 :: leChunk l (x >>> 8)

/-- The low `len` bytes of a machine word, most significant first, consed onto
`acc` (so the caller supplies the *more* significant part). -/
def beChunk (len : Nat) (x : UInt64) (acc : List UInt8) : List UInt8 :=
  match len with
  | 0 => acc
  | l + 1 => beChunk l (x >>> 8) (x.toUInt8 :: acc)

/-- The low `len` bytes of a machine word pushed onto a `ByteArray`, least
significant first. -/
def pushLEChunk (len : Nat) (x : UInt64) (acc : ByteArray) : ByteArray :=
  match len with
  | 0 => acc
  | l + 1 => pushLEChunk l (x >>> 8) (acc.push x.toUInt8)

/-- `pushLEChunk 8` unrolled straight-line: low byte first, then the next
seven.  The shifts all read the original word, and the accumulator stays
uniquely referenced, so every push lands in place. -/
def pushLELimb (x : UInt64) (acc : ByteArray) : ByteArray :=
  ((((((((acc.push (x >>> 0).toUInt8).push (x >>> 8).toUInt8).push
    (x >>> 16).toUInt8).push (x >>> 24).toUInt8).push (x >>> 32).toUInt8).push
    (x >>> 40).toUInt8).push (x >>> 48).toUInt8).push (x >>> 56).toUInt8)

/-- The low `len` bytes of a machine word pushed onto a `ByteArray`, most
significant first: byte `l` is one shift off the unshifted word, so the
accumulator is passed owned and every push lands in place — no chunk list,
no copy.  Meaningful for `len ≤ 8`, the tail the fast encoder hands it;
past that the shift would leave the word. -/
def pushBEChunk (len : Nat) (x : UInt64) (acc : ByteArray) : ByteArray :=
  match len with
  | 0 => acc
  | l + 1 => pushBEChunk l x (acc.push (x >>> UInt64.ofNat (8 * l)).toUInt8)

/-- `pushBEChunk 8` unrolled straight-line, the shift amounts now literals.
The eight shifts all read the original word, so they carry no dependency
chain, and the accumulator stays uniquely referenced throughout. -/
def pushBELimb (x : UInt64) (acc : ByteArray) : ByteArray :=
  ((((((((acc.push (x >>> 56).toUInt8).push (x >>> 48).toUInt8).push
    (x >>> 40).toUInt8).push (x >>> 32).toUInt8).push (x >>> 24).toUInt8).push
    (x >>> 16).toUInt8).push (x >>> 8).toUInt8).push (x >>> 0).toUInt8)

theorem leChunk_eq (len : Nat) (x : UInt64) : leChunk len x = encodeLEU len x.toNat := by
  induction len generalizing x with
  | zero => rfl
  | succ l ih =>
      rw [leChunk, ih, toNat_shiftRight_eight, encodeLEU_succ, toUInt8_eq_ofNat_mod]

theorem beChunk_eq (len : Nat) (x : UInt64) (acc : List UInt8) :
    beChunk len x acc = encodeBEU len x.toNat ++ acc := by
  induction len generalizing x acc with
  | zero => rfl
  | succ l ih =>
      rw [beChunk, ih, toNat_shiftRight_eight, encodeBEU_succ, toUInt8_eq_ofNat_mod,
        List.append_assoc, List.cons_append, List.nil_append]

theorem pushLEChunk_eq (len : Nat) (x : UInt64) (acc : ByteArray) :
    (pushLEChunk len x acc).data.toList = acc.data.toList ++ encodeLEU len x.toNat := by
  induction len generalizing x acc with
  | zero => simp [pushLEChunk, encodeLEU, natsToUInt8, encodeLE]
  | succ l ih =>
      rw [pushLEChunk, ih, ByteArray.data_push, Array.toList_push, toNat_shiftRight_eight,
        encodeLEU_succ, toUInt8_eq_ofNat_mod, List.append_assoc, List.cons_append,
        List.nil_append]

/-- `pushLELimb` is `pushLEChunk 8` definitionally, so its law is that one's. -/
theorem pushLELimb_eq (x : UInt64) (acc : ByteArray) :
    (pushLELimb x acc).data.toList = acc.data.toList ++ encodeLEU 8 x.toNat :=
  pushLEChunk_eq 8 x acc

theorem pushBEChunk_eq {len : Nat} (h : len ≤ 8) (x : UInt64) (acc : ByteArray) :
    (pushBEChunk len x acc).data.toList = acc.data.toList ++ encodeBEU len x.toNat := by
  induction len generalizing acc with
  | zero => simp [pushBEChunk, encodeBEU, natsToUInt8, encodeBE, encodeLE]
  | succ l ih =>
      rw [pushBEChunk, ih (by omega), ByteArray.data_push, Array.toList_push,
        toUInt8_shiftRight_digit x (by omega), encodeBEU_cons, List.append_assoc,
        List.cons_append, List.nil_append]

/-- `pushBELimb` is `pushBEChunk 8` definitionally, so its law is that one's. -/
theorem pushBELimb_eq (x : UInt64) (acc : ByteArray) :
    (pushBELimb x acc).data.toList = acc.data.toList ++ encodeBEU 8 x.toNat :=
  pushBEChunk_eq (Nat.le_refl 8) x acc

/-! ## Fast encoders

Each is the same loop over the four emitters: peel eight bytes while more than
eight remain, then emit the short tail straight out of the machine word. -/

/-- Little-endian `List UInt8` encoding, eight bytes per bignum operation. -/
def encodeLEUFast (len n : Nat) : List UInt8 :=
  if 8 < len then leChunk 8 (UInt64.ofNat n) ++ encodeLEUFast (len - 8) (n >>> 64)
  else leChunk len (UInt64.ofNat n)
termination_by len

/-- Big-endian `List UInt8` encoding: the chunks arrive least significant
first, so they are consed onto an accumulator. -/
def encodeBEUFast.loop (acc : List UInt8) (len n : Nat) : List UInt8 :=
  if 8 < len then loop (beChunk 8 (UInt64.ofNat n) acc) (len - 8) (n >>> 64)
  else beChunk len (UInt64.ofNat n) acc
termination_by len

/-- Big-endian `List UInt8` encoding, eight bytes per bignum operation. -/
def encodeBEUFast (len n : Nat) : List UInt8 := encodeBEUFast.loop [] len n

/-- Little-endian `ByteArray` encoding: no list is built at all. -/
def encodeLEBytesFast.loop (acc : ByteArray) (len n : Nat) : ByteArray :=
  if 8 < len then loop (pushLELimb (UInt64.ofNat n) acc) (len - 8) (n >>> 64)
  else pushLEChunk len (UInt64.ofNat n) acc
termination_by len

/-- Little-endian `ByteArray` encoding, into a buffer sized in advance. -/
def encodeLEBytesFast (len n : Nat) : ByteArray :=
  encodeLEBytesFast.loop (ByteArray.emptyWithCapacity len) len n

/-- Big-endian `ByteArray` encoding: recurse on the more significant chunks
first, then push the low eight bytes. -/
def encodeBEBytesFast.loop (acc : ByteArray) (len n : Nat) : ByteArray :=
  if 8 < len then pushBELimb (UInt64.ofNat n) (loop acc (len - 8) (n >>> 64))
  else pushBEChunk len (UInt64.ofNat n) acc
termination_by len

/-- Big-endian `ByteArray` encoding, into a buffer sized in advance. -/
def encodeBEBytesFast (len n : Nat) : ByteArray :=
  encodeBEBytesFast.loop (ByteArray.emptyWithCapacity len) len n

/-- `ByteArray.emptyWithCapacity` reserves space but starts empty. -/
theorem toList_emptyWithCapacity (c : Nat) :
    (ByteArray.emptyWithCapacity c).data.toList = [] := rfl

@[csimp] theorem encodeLEU_eq_fast : @encodeLEU = @encodeLEUFast := by
  funext len n
  induction len, n using encodeLEUFast.induct with
  | case1 len n h ih =>
      rw [encodeLEUFast, ite_eq_left h, leChunk_eq, ← ih, ← encodeLEU_chunk (by omega)]
  | case2 len n h => rw [encodeLEUFast, ite_eq_right h, leChunk_eq, encodeLEU_window (by omega)]

theorem encodeBEUFast.loop_eq (acc : List UInt8) (len n : Nat) :
    encodeBEUFast.loop acc len n = encodeBEU len n ++ acc := by
  induction acc, len, n using encodeBEUFast.loop.induct with
  | case1 acc len n h ih =>
      rw [encodeBEUFast.loop, ite_eq_left h, ih, beChunk_eq, ← List.append_assoc,
        ← encodeBEU_chunk (by omega)]
  | case2 acc len n h =>
      rw [encodeBEUFast.loop, ite_eq_right h, beChunk_eq, encodeBEU_window (by omega)]

@[csimp] theorem encodeBEU_eq_fast : @encodeBEU = @encodeBEUFast := by
  funext len n
  rw [encodeBEUFast, encodeBEUFast.loop_eq, List.append_nil]

theorem encodeLEBytesFast.loop_eq (acc : ByteArray) (len n : Nat) :
    (encodeLEBytesFast.loop acc len n).data.toList = acc.data.toList ++ encodeLEU len n := by
  induction acc, len, n using encodeLEBytesFast.loop.induct with
  | case1 acc len n h ih =>
      rw [encodeLEBytesFast.loop, ite_eq_left h, ih, pushLELimb_eq, List.append_assoc,
        ← encodeLEU_chunk (by omega)]
  | case2 acc len n h =>
      rw [encodeLEBytesFast.loop, ite_eq_right h, pushLEChunk_eq, encodeLEU_window (by omega)]

theorem encodeBEBytesFast.loop_eq (acc : ByteArray) (len n : Nat) :
    (encodeBEBytesFast.loop acc len n).data.toList = acc.data.toList ++ encodeBEU len n := by
  induction len, n using encodeBEBytesFast.loop.induct with
  | case1 len n h ih =>
      rw [encodeBEBytesFast.loop, ite_eq_left h, pushBELimb_eq, ih, List.append_assoc,
        ← encodeBEU_chunk (by omega)]
  | case2 len n h =>
      rw [encodeBEBytesFast.loop, ite_eq_right h, pushBEChunk_eq (by omega),
        encodeBEU_window (by omega)]

@[csimp] theorem encodeLEBytes_eq_fast : @encodeLEBytes = @encodeLEBytesFast := by
  funext len n
  apply ByteArray.data_inj
  rw [← Array.toList_inj, encodeLEBytesFast, encodeLEBytesFast.loop_eq,
    toList_emptyWithCapacity, List.nil_append, encodeLEBytes, List.toList_data_toByteArray]

@[csimp] theorem encodeBEBytes_eq_fast : @encodeBEBytes = @encodeBEBytesFast := by
  funext len n
  apply ByteArray.data_inj
  rw [← Array.toList_inj, encodeBEBytesFast, encodeBEBytesFast.loop_eq,
    toList_emptyWithCapacity, List.nil_append, encodeBEBytes, List.toList_data_toByteArray]

/-! ## Accumulating a chunk

The decoding direction: shift bytes into a machine word, which is sound as long
as what has accumulated still fits in 64 bits. -/

/-- Shift one byte into a machine word. -/
def beWordStep (acc : UInt64) (b : UInt8) : UInt64 := acc * 256 + b.toUInt64

theorem toNat_beWordStep {acc : UInt64} (b : UInt8) (h : acc.toNat * 256 + 256 ≤ 2 ^ 64) :
    (beWordStep acc b).toNat = acc.toNat * 256 + b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  rw [beWordStep, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64,
    show (256 : UInt64).toNat = 256 by decide, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- Folding bytes into a machine word computes the big-endian value they denote,
provided the result fits.  The hypothesis reads "`acc` followed by `bs.length`
more bytes still fits in 64 bits". -/
theorem toNat_foldl_beWordStep (acc : UInt64) (bs : List UInt8)
    (h : (acc.toNat + 1) * 256 ^ bs.length ≤ 2 ^ 64) :
    (bs.foldl beWordStep acc).toNat = acc.toNat * 256 ^ bs.length + decodeBEU bs := by
  induction bs generalizing acc with
  | nil => simp [decodeBEU, decodeBE, decodeLE, uint8ToNats]
  | cons b bs ih =>
      have hpow : (256 : Nat) ^ (b :: bs).length = 256 * 256 ^ bs.length := by
        rw [List.length_cons, Nat.pow_add_one, Nat.mul_comm]
      -- restate the hypothesis with the head's contribution split off
      rw [show (acc.toNat + 1) * 256 ^ (b :: bs).length =
          (acc.toNat * 256 + 256) * 256 ^ bs.length by
        rw [hpow, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul]] at h
      -- the head byte fits: the tail's `256 ^ n` factor only makes it bigger
      have hstep := toNat_beWordStep (acc := acc) b
        (Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) h)
      -- and the tail still fits once the head has been shifted in
      have htail : ((beWordStep acc b).toNat + 1) * 256 ^ bs.length ≤ 2 ^ 64 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by rw [hstep]; have := b.toNat_lt; omega)) h
      rw [List.foldl_cons, ih _ htail, hstep, decodeBEU_cons, hpow, Nat.add_mul, Nat.mul_assoc,
        Nat.add_assoc]

/-- Eight bytes accumulated into one machine word, most significant first. -/
def beWord8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  beWordStep (beWordStep (beWordStep (beWordStep (beWordStep (beWordStep (beWordStep
    (beWordStep 0 b0) b1) b2) b3) b4) b5) b6) b7

/-- The eight bytes at `off`, as one machine word.  The in-bounds proof is an
argument so the reads compile to unchecked loads: `ba[i]!` re-tests
`i < ba.size` and carries a panic branch for every byte, and a caller reading a
fixed-width word has already established the bound to know the word is there. -/
@[inline] def beWord8At (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) : UInt64 :=
  beWord8 ba[off] ba[off+1] ba[off+2] ba[off+3]
          ba[off+4] ba[off+5] ba[off+6] ba[off+7]

/-- The checked read is the `!` read, wherever the bound holds — the step any
agreement proof against a `!`-written reader needs. -/
theorem beWord8At_eq (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) :
    beWord8At ba off h =
      beWord8 ba[off]! ba[off+1]! ba[off+2]! ba[off+3]!
              ba[off+4]! ba[off+5]! ba[off+6]! ba[off+7]! := by
  unfold beWord8At
  congr 1 <;> exact (getElem!_pos ba _ (by omega)).symm

theorem toNat_beWord8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (beWord8 b0 b1 b2 b3 b4 b5 b6 b7).toNat = decodeBEU [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have h := toNat_foldl_beWordStep 0 [b0, b1, b2, b3, b4, b5, b6, b7] (by
    show (0 + 1) * 256 ^ 8 ≤ 2 ^ 64
    rw [← two_pow_64_eq, Nat.one_mul]
    exact Nat.le_refl _)
  rw [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add] at h
  rw [← h]
  rfl

/-- The eight bytes at `off`, least significant first, as one machine word:
`beWord8At` read backwards, with the same unchecked loads. -/
@[inline] def leWord8At (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) : UInt64 :=
  beWord8 ba[off+7] ba[off+6] ba[off+5] ba[off+4]
          ba[off+3] ba[off+2] ba[off+1] ba[off]

theorem leWord8At_eq (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) :
    leWord8At ba off h =
      beWord8 ba[off+7]! ba[off+6]! ba[off+5]! ba[off+4]!
              ba[off+3]! ba[off+2]! ba[off+1]! ba[off]! := by
  unfold leWord8At
  congr 1 <;> exact (getElem!_pos ba _ (by omega)).symm

/-- Eight bytes as a little-endian value: the machine word read backwards. -/
theorem toNat_beWord8_reverse (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (beWord8 b7 b6 b5 b4 b3 b2 b1 b0).toNat = decodeLEU [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [toNat_beWord8, ← decodeBEU_reverse]; rfl

/-! ## Fast decoders -/

/-- Big-endian `List UInt8` decoding, eight bytes per bignum operation.  The
accumulator advances by `<<< 64`, mirroring the encoders' `>>> 64`. -/
def decodeBEUFast.loop (acc : Nat) : List UInt8 → Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      loop ((acc <<< 64) + (beWord8 b0 b1 b2 b3 b4 b5 b6 b7).toNat) rest
  | bs => bs.foldl (fun acc b => acc * 256 + b.toNat) acc

/-- Big-endian `List UInt8` decoding, eight bytes per bignum operation. -/
def decodeBEUFast (bs : List UInt8) : Nat := decodeBEUFast.loop 0 bs

/-- Little-endian `List UInt8` decoding: the chunks arrive least significant
first, so the low chunks are accumulated as they are read.  The accumulator
holds the low-order chunks already seen and `k` is their bit offset; the
final short tail is shifted by `k` and added at the end. -/
def decodeLEUFast.loop (acc k : Nat) : List UInt8 → Nat
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      loop (acc + ((beWord8 b7 b6 b5 b4 b3 b2 b1 b0).toNat <<< k)) (k + 64) rest
  | bs => acc + (bs.foldr (fun b acc => b.toNat + 256 * acc) 0 <<< k)

/-- Little-endian `List UInt8` decoding, eight bytes per bignum operation. -/
def decodeLEUFast (bs : List UInt8) : Nat := decodeLEUFast.loop 0 0 bs

theorem decodeBEUFast.loop_eq (acc : Nat) (bs : List UInt8) :
    decodeBEUFast.loop acc bs = acc * 256 ^ bs.length + decodeBEU bs := by
  induction acc, bs using decodeBEUFast.loop.induct with
  | case1 acc b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
      rw [decodeBEUFast.loop, ih, toNat_beWord8, shiftLeft_64,
        show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
          [b0, b1, b2, b3, b4, b5, b6, b7] ++ rest from rfl,
        decodeBEU_append, List.length_append, Nat.pow_add,
        show ([b0, b1, b2, b3, b4, b5, b6, b7] : List UInt8).length = 8 from rfl,
        Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  | case2 acc bs hne =>
      rw [decodeBEUFast.loop, decodeBEU_foldl]
      exact hne

@[csimp] theorem decodeBEU_eq_fast : @decodeBEU = @decodeBEUFast := by
  funext bs
  rw [decodeBEUFast, decodeBEUFast.loop_eq, Nat.zero_mul, Nat.zero_add]

theorem decodeLEUFast.loop_eq (acc k : Nat) (bs : List UInt8) :
    decodeLEUFast.loop acc k bs = acc + (decodeLEU bs <<< k) := by
  induction acc, k, bs using decodeLEUFast.loop.induct with
  | case1 acc k b0 b1 b2 b3 b4 b5 b6 b7 rest ih =>
      rw [decodeLEUFast.loop, ih, toNat_beWord8_reverse,
        show (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) =
          [b0, b1, b2, b3, b4, b5, b6, b7] ++ rest from rfl,
        decodeLEU_append,
        show ([b0, b1, b2, b3, b4, b5, b6, b7] : List UInt8).length = 8 from rfl,
        add_shiftLeft, pow256_mul_shiftLeft, Nat.add_assoc]
  | case2 acc k bs hne =>
      rw [decodeLEUFast.loop, decodeLEU_foldr]
      exact hne

@[csimp] theorem decodeLEU_eq_fast : @decodeLEU = @decodeLEUFast := by
  funext bs
  rw [decodeLEUFast, decodeLEUFast.loop_eq]
  simp [Nat.shiftLeft_eq]

/-! ## Windowed `ByteArray` reads

`decodeBEBytesFrom ba off len` is specified by slicing — `drop off`, then
`take len` — which is the wrong thing to run: the slice copies the buffer
into a boxed `Array UInt8` and then allocates a cons cell per byte, and a
caller decoding many fields out of one buffer pays that per field.

The implementations below walk the window by index instead, eight bytes per
bignum operation as the list decoders do, with a byte loop for the last
fewer-than-eight.  The window is clamped to the buffer once, so a chunk is read
with its bound proved rather than re-tested per byte.  Each step is the splitting
law of the specification, `decodeBEBytesFrom_add` / `decodeLEBytesFrom_add`. -/

/-- One byte off the front of a window, as an indexed read. -/
theorem window_peel (ba : ByteArray) (i len : Nat) (h : i < ba.size) :
    (ba.data.toList.drop i).take (len + 1) =
      ba[i]! :: (ba.data.toList.drop (i + 1)).take len := by
  have hl : i < ba.data.toList.length := by
    rwa [← ByteArray.size_eq_toList_length]
  rw [List.drop_eq_getElem_cons hl, List.take_succ_cons, getElem!_pos ba i h]
  rfl

/-- A window that ends inside the buffer has exactly the length it asks for. -/
theorem window_length (ba : ByteArray) (i len : Nat) (h : i + len ≤ ba.size) :
    ((ba.data.toList.drop i).take len).length = len := by
  rw [List.length_take, List.length_drop, ← ByteArray.size_eq_toList_length]
  omega

/-- A window clamped to the buffer is the window `take` already gives. -/
theorem window_clamp (ba : ByteArray) (off len : Nat) :
    (ba.data.toList.drop off).take (min (off + len) ba.size - off) =
      (ba.data.toList.drop off).take len := by
  rw [List.take_eq_take_iff, List.length_drop, ← ByteArray.size_eq_toList_length]
  omega

/-- An eight-byte window, byte by byte. -/
theorem window_eight (ba : ByteArray) (i : Nat) (h : i + 8 ≤ ba.size) :
    (ba.data.toList.drop i).take 8 =
      [ba[i]!, ba[i+1]!, ba[i+2]!, ba[i+3]!, ba[i+4]!, ba[i+5]!, ba[i+6]!, ba[i+7]!] := by
  simp (disch := omega) only [window_peel, List.take_zero]

/-! ### big-endian -/

/-- Splitting law: the front of a window is shifted past the rest. -/
theorem decodeBEBytesFrom_add (ba : ByteArray) (off a b : Nat) (h : off + a + b ≤ ba.size) :
    decodeBEBytesFrom ba off (a + b) =
      decodeBEBytesFrom ba off a * 256 ^ b + decodeBEBytesFrom ba (off + a) b := by
  rw [decodeBEBytesFrom, List.take_add, List.drop_drop, decodeBEU_append, window_length ba _ b h]
  rfl

theorem decodeBEBytesFrom_one (ba : ByteArray) (i : Nat) (h : i < ba.size) :
    decodeBEBytesFrom ba i 1 = (ba[i]!).toNat := by
  rw [decodeBEBytesFrom, window_peel ba i 0 h]
  simp [decodeBEU, uint8ToNats, decodeBE, decodeLE]

theorem decodeBEBytesFrom_eight (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) :
    decodeBEBytesFrom ba off 8 = (beWord8At ba off h).toNat := by
  rw [decodeBEBytesFrom, window_eight ba off h, beWord8At_eq, toNat_beWord8]

/-- The tail of a window: fewer than eight bytes, one bignum step each. -/
def decodeBEFromFast.byteLoop (ba : ByteArray) (acc : Nat) (i stop : Nat) : Nat :=
  if i < stop then byteLoop ba (acc * 256 + (ba[i]!).toNat) (i + 1) stop else acc
termination_by stop - i

/-- The window walked eight bytes at a time, then the short tail. -/
def decodeBEFromFast.loop (ba : ByteArray) (acc : Nat) (i stop : Nat) (hs : stop ≤ ba.size) :
    Nat :=
  if h : i + 8 ≤ stop then
    loop ba ((acc <<< 64) + (beWord8At ba i (by omega)).toNat) (i + 8) stop hs
  else byteLoop ba acc i stop
termination_by stop - i

/-- Big-endian windowed read. -/
def decodeBEBytesFromFast (ba : ByteArray) (off len : Nat) : Nat :=
  decodeBEFromFast.loop ba 0 off (min (off + len) ba.size) (Nat.min_le_right _ _)

theorem decodeBEFromFast.byteLoop_eq (ba : ByteArray) (hs : stop ≤ ba.size) (acc i : Nat) :
    byteLoop ba acc i stop = acc * 256 ^ (stop - i) + decodeBEBytesFrom ba i (stop - i) := by
  induction acc, i using decodeBEFromFast.byteLoop.induct ba stop with
  | case1 acc i h ih =>
      rw [byteLoop, ite_eq_left h, ih, show stop - i = 1 + (stop - (i + 1)) by omega,
        decodeBEBytesFrom_add ba i 1 _ (by omega), decodeBEBytesFrom_one ba i (by omega),
        Nat.pow_add, Nat.pow_one, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  | case2 acc i h =>
      rw [byteLoop, ite_eq_right h, show stop - i = 0 by omega, Nat.pow_zero, Nat.mul_one]
      rfl

theorem decodeBEFromFast.loop_eq (ba : ByteArray) (hs : stop ≤ ba.size) (acc i : Nat) :
    loop ba acc i stop hs = acc * 256 ^ (stop - i) + decodeBEBytesFrom ba i (stop - i) := by
  induction acc, i using decodeBEFromFast.loop.induct ba stop hs with
  | case1 acc i h ih =>
      rw [loop, dite_eq_left h, ih, show stop - i = 8 + (stop - (i + 8)) by omega,
        decodeBEBytesFrom_add ba i 8 _ (by omega), decodeBEBytesFrom_eight ba i (by omega),
        shiftLeft_64, Nat.pow_add, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  | case2 acc i h => rw [loop, dite_eq_right h, byteLoop_eq ba hs]

@[csimp] theorem decodeBEBytesFrom_eq_fast : @decodeBEBytesFrom = @decodeBEBytesFromFast := by
  funext ba off len
  rw [decodeBEBytesFromFast, decodeBEFromFast.loop_eq ba (Nat.min_le_right _ _),
    Nat.zero_mul, Nat.zero_add]
  exact congrArg decodeBEU (window_clamp ba off len).symm

/-! ### little-endian

The same walk from the least significant end: `k` is the bit offset of the
chunk being read, as in `decodeLEUFast.loop`. -/

/-- Splitting law: the rest of a window is shifted past its front. -/
theorem decodeLEBytesFrom_add (ba : ByteArray) (off a b : Nat) (h : off + a ≤ ba.size) :
    decodeLEBytesFrom ba off (a + b) =
      decodeLEBytesFrom ba off a + 256 ^ a * decodeLEBytesFrom ba (off + a) b := by
  rw [decodeLEBytesFrom, List.take_add, List.drop_drop, decodeLEU_append, window_length ba _ a h]
  rfl

theorem decodeLEBytesFrom_one (ba : ByteArray) (i : Nat) (h : i < ba.size) :
    decodeLEBytesFrom ba i 1 = (ba[i]!).toNat := by
  rw [decodeLEBytesFrom, window_peel ba i 0 h]
  simp [decodeLEU, uint8ToNats, decodeLE]

theorem decodeLEBytesFrom_eight (ba : ByteArray) (off : Nat) (h : off + 8 ≤ ba.size) :
    decodeLEBytesFrom ba off 8 = (leWord8At ba off h).toNat := by
  rw [decodeLEBytesFrom, window_eight ba off h, leWord8At_eq, toNat_beWord8_reverse]

def decodeLEFromFast.byteLoop (ba : ByteArray) (acc k : Nat) (i stop : Nat) : Nat :=
  if i < stop then byteLoop ba (acc + ((ba[i]!).toNat <<< k)) (k + 8) (i + 1) stop else acc
termination_by stop - i

def decodeLEFromFast.loop (ba : ByteArray) (acc k : Nat) (i stop : Nat) (hs : stop ≤ ba.size) :
    Nat :=
  if h : i + 8 ≤ stop then
    loop ba (acc + ((leWord8At ba i (by omega)).toNat <<< k)) (k + 64) (i + 8) stop hs
  else byteLoop ba acc k i stop
termination_by stop - i

/-- Little-endian windowed read. -/
def decodeLEBytesFromFast (ba : ByteArray) (off len : Nat) : Nat :=
  decodeLEFromFast.loop ba 0 0 off (min (off + len) ba.size) (Nat.min_le_right _ _)

theorem decodeLEFromFast.byteLoop_eq (ba : ByteArray) (hs : stop ≤ ba.size) (acc k i : Nat) :
    byteLoop ba acc k i stop = acc + (decodeLEBytesFrom ba i (stop - i) <<< k) := by
  induction acc, k, i using decodeLEFromFast.byteLoop.induct ba stop with
  | case1 acc k i h ih =>
      rw [byteLoop, ite_eq_left h, ih, show stop - i = 1 + (stop - (i + 1)) by omega,
        decodeLEBytesFrom_add ba i 1 _ (by omega), decodeLEBytesFrom_one ba i (by omega),
        add_shiftLeft, pow256_mul_shiftLeft, Nat.add_assoc]
  | case2 acc k i h =>
      rw [byteLoop, ite_eq_right h, show stop - i = 0 by omega,
        show decodeLEBytesFrom ba i 0 = 0 from rfl, Nat.zero_shiftLeft, Nat.add_zero]

theorem decodeLEFromFast.loop_eq (ba : ByteArray) (hs : stop ≤ ba.size) (acc k i : Nat) :
    loop ba acc k i stop hs = acc + (decodeLEBytesFrom ba i (stop - i) <<< k) := by
  induction acc, k, i using decodeLEFromFast.loop.induct ba stop hs with
  | case1 acc k i h ih =>
      rw [loop, dite_eq_left h, ih, show stop - i = 8 + (stop - (i + 8)) by omega,
        decodeLEBytesFrom_add ba i 8 _ (by omega), decodeLEBytesFrom_eight ba i (by omega),
        add_shiftLeft, pow256_mul_shiftLeft, Nat.add_assoc]
  | case2 acc k i h => rw [loop, dite_eq_right h, byteLoop_eq ba hs]

@[csimp] theorem decodeLEBytesFrom_eq_fast : @decodeLEBytesFrom = @decodeLEBytesFromFast := by
  funext ba off len
  rw [decodeLEBytesFromFast, decodeLEFromFast.loop_eq ba (Nat.min_le_right _ _),
    Nat.zero_add, Nat.shiftLeft_zero]
  exact congrArg decodeLEU (window_clamp ba off len).symm

/-! ## The `ByteArray` decoders

A whole buffer is the window at offset `0`, so `decodeBEBytes` and
`decodeLEBytes` run the windowed readers and never touch `ByteArray.data` —
an `@[extern]` conversion that copies the packed bytes into a boxed
`Array UInt8`.  It pays only because the walk is chunked: a byte at a time, the
bignum steps cost more than the copy saves. -/

/-- Big-endian `ByteArray` decoding: the window over the whole buffer. -/
def decodeBEBytesFast (ba : ByteArray) : Nat := decodeBEBytesFromFast ba 0 ba.size

/-- Little-endian `ByteArray` decoding: the window over the whole buffer. -/
def decodeLEBytesFast (ba : ByteArray) : Nat := decodeLEBytesFromFast ba 0 ba.size

@[csimp] theorem decodeBEBytes_eq_fast : @decodeBEBytes = @decodeBEBytesFast := by
  funext ba
  rw [decodeBEBytesFast, ← decodeBEBytesFrom_eq_fast, decodeBEBytesFrom_zero]

@[csimp] theorem decodeLEBytes_eq_fast : @decodeLEBytes = @decodeLEBytesFast := by
  funext ba
  rw [decodeLEBytesFast, ← decodeLEBytesFrom_eq_fast, decodeLEBytesFrom_zero]

end Binary
