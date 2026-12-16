-- `Binary.Fast`, not `Binary.ByteArray`: its `@[csimp]` replacements only reach
-- bodies compiled after them, and this module's codecs must get the fast path.
import Binary.Fast

/-!
# Binary.UInt256

A 256-bit unsigned integer type (the EVM word size), held as four `UInt64`
limbs, together with the usual fixed-width endianness codec (32 bytes) and its
roundtrip theorems.

`BitVec 256` is the obvious representation and was the one used here, but it
is `Fin (2 ^ 256)`, which is a `Nat`, which above `2 ^ 63` is a heap GMP
integer — so every operation on a word allocates, the byte codec most of all.
Four limbs are one heap object with four unboxed scalars.  `toBitVec` is still
here, now computed rather than stored, and every theorem is still stated
through it or through `toNat`.

Contents:

* the type `UInt256` with `toBitVec` / `ofBitVec` and their roundtrips,
  `ofNat` / `toNat`, numerals, equality, `Repr`, and wrap-around arithmetic /
  bitwise operations defined through the bit vector;
* the bridge lemmas `toNat_lt`, `toNat_ofNat`, `toNat_inj`, `ofNat_toNat`,
  and the two limb decompositions — `toNat_eq_limbs` for building a value out
  of limbs, `toNat_window_l0` … `l3` for reading them back out;
* the byte codec `toBEBytes` / `toLEBytes` / `ofBEBytes` / `ofLEBytes`
  with the four roundtrip theorems;
* the `ByteArray` codec `toBEByteArray` / `toLEByteArray` / `ofBEByteArray` /
  `ofLEByteArray` with refinement lemmas (agreement with the `List UInt8`
  codec) and the four roundtrip theorems;
* and the limb-direct entry points that make the representation pay —
  `toBEByteArrayFast` and `toLEByteArrayFast`, swapped in for the generic
  `ByteArray` encoders by `@[csimp]`, `pushBE` / `pushLE` for appending a
  word to an existing buffer in place, `writeBEAt` / `writeLEAt` for writing
  a word into a pre-sized buffer at an offset, and `ofBEByteArrayAt` for
  reading a big-endian word at a known offset, with `toNat_ofBEByteArrayAt`
  as its agreement.  None of these builds a `Nat`; asking one of their
  results for its `toNat` gives the cost straight back.
-/

namespace Binary

/-- A 256-bit unsigned integer, as four 64-bit limbs, most significant first.

`BitVec 256` would be the obvious field, and was: it is `Fin (2 ^ 256)`, which
is a `Nat`, which above `2 ^ 63` is a heap GMP integer.  Every operation on
one — including each step of the byte codec — then allocates.  Four `UInt64`s
are one heap object with four unboxed scalars, and reading a 32-byte word into
them costs 29 ns where the `Nat` costs 908.

`toBitVec` below is the same bit vector, now computed rather than stored: it
is the *denotation*, and every theorem in this file is still stated through
it or through `toNat`.  Nothing in the codec calls it. -/
structure UInt256 where
  /-- Bits 255…192. -/
  l0 : UInt64
  /-- Bits 191…128. -/
  l1 : UInt64
  /-- Bits 127…64. -/
  l2 : UInt64
  /-- Bits 63…0. -/
  l3 : UInt64
  deriving DecidableEq

namespace UInt256

/-- The bit vector a word denotes — the four limbs concatenated. -/
def toBitVec (x : UInt256) : BitVec 256 :=
  x.l0.toBitVec ++ x.l1.toBitVec ++ x.l2.toBitVec ++ x.l3.toBitVec

/-- Split a bit vector into limbs.  Inverse to `toBitVec`. -/
def ofBitVec (v : BitVec 256) : UInt256 :=
  ⟨⟨v.extractLsb' 192 64⟩, ⟨v.extractLsb' 128 64⟩, ⟨v.extractLsb' 64 64⟩, ⟨v.extractLsb' 0 64⟩⟩

@[simp] theorem toBitVec_ofBitVec (v : BitVec 256) : (ofBitVec v).toBitVec = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [toBitVec, ofBitVec, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  have h4 : i - 64 - 64 - 64 < 64 := by omega
  by_cases h1 : i < 64
  · simp [h1]
  · by_cases h2 : i - 64 < 64
    · rw [ite_eq_right h1, ite_eq_left h2, show (64 : Nat) + (i - 64) = i from by omega]
      simp [h2]
    · by_cases h3 : i - 64 - 64 < 64
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3,
          show (128 : Nat) + (i - 64 - 64) = i from by omega]
        simp [h3]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
          show (192 : Nat) + (i - 64 - 64 - 64) = i from by omega]
        simp [h4]

/-! Reading a limb back out of the concatenation.  Core has no
`extractLsb'`-of-`append` lemma, so each of the four is the same `getLsbD`
argument: peel the three `append`s, then rewrite the index. -/

private theorem getLsbD_l0 (a b c d : BitVec 64) {i : Nat} (hi : i < 64) :
    (a ++ b ++ c ++ d).getLsbD (192 + i) = a.getLsbD i := by
  simp only [BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show 192 + i - 64 - 64 - 64 = i from by omega]

private theorem getLsbD_l1 (a b c d : BitVec 64) {i : Nat} (hi : i < 64) :
    (a ++ b ++ c ++ d).getLsbD (128 + i) = b.getLsbD i := by
  simp only [BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    show 128 + i - 64 - 64 = i from by omega]

private theorem getLsbD_l2 (a b c d : BitVec 64) {i : Nat} (hi : i < 64) :
    (a ++ b ++ c ++ d).getLsbD (64 + i) = c.getLsbD i := by
  simp only [BitVec.getLsbD_append]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), show 64 + i - 64 = i from by omega]

private theorem getLsbD_l3 (a b c d : BitVec 64) {i : Nat} (hi : i < 64) :
    (a ++ b ++ c ++ d).getLsbD i = d.getLsbD i := by
  simp only [BitVec.getLsbD_append]
  rw [ite_eq_left (by omega)]

theorem ofBitVec_toBitVec (x : UInt256) : ofBitVec x.toBitVec = x := by
  obtain ⟨a, b, c, d⟩ := x
  simp only [ofBitVec, toBitVec, UInt256.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply UInt64.toBitVec_inj.1 <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi;
     simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and])
  · exact getLsbD_l0 _ _ _ _ hi
  · exact getLsbD_l1 _ _ _ _ hi
  · exact getLsbD_l2 _ _ _ _ hi
  · simpa using getLsbD_l3 a.toBitVec b.toBitVec c.toBitVec d.toBitVec hi

/-- Wrap-around constructor from a natural number (`n mod 2^256`). -/
def ofNat (n : Nat) : UInt256 := ofBitVec (BitVec.ofNat 256 n)

/-- The value as a natural number. -/
def toNat (x : UInt256) : Nat := x.toBitVec.toNat

/-- The modulus `2^256`. -/
def size : Nat := 2 ^ 256

/-- The byte width of `UInt256` (the EVM word size). -/
abbrev byteSize : Nat := 32

/-! ## Limb ↔ `Int` bridge -/

/-- The 256-bit two's-complement word of an integer (modulo `2 ^ 256`).  On
the ABI's valid range this is exactly `encodeInt`'s representative: positive
values as themselves, negative values as `2 ^ 256 + i`. -/
def ofInt (i : Int) : UInt256 :=
  if 0 ≤ i then ofNat i.toNat
  else ofNat (2 ^ 256 - ((-i).toNat % 2 ^ 256))

/-- The signed two's-complement interpretation of a 256-bit word. -/
def toInt (x : UInt256) : Int :=
  if x.toNat < 2 ^ 255 then (x.toNat : Int)
  else (x.toNat : Int) - ((2 ^ 256 : Nat) : Int)

/-! ## Bridge lemmas between `ofNat` and `toNat` -/

theorem toNat_lt (x : UInt256) : x.toNat < size := x.toBitVec.isLt

theorem toInt_bounds (x : UInt256) :
    -((2 ^ 255 : Nat) : Int) ≤ x.toInt ∧ x.toInt < ((2 ^ 255 : Nat) : Int) := by
  unfold toInt
  have hlt : x.toNat < 2 ^ 256 := by simpa [size] using x.toNat_lt
  split <;> rename_i h <;> omega
theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % size := by
  rw [toNat, ofNat, toBitVec_ofBitVec]
  exact BitVec.toNat_ofNat ..

theorem toNat_inj {x y : UInt256} : x.toNat = y.toNat ↔ x = y := by
  constructor
  · intro h
    have hb : x.toBitVec = y.toBitVec := BitVec.toNat_inj.mp h
    rw [← ofBitVec_toBitVec x, ← ofBitVec_toBitVec y, hb]
  · intro h; rw [h]

theorem ofNat_toNat (x : UInt256) : ofNat x.toNat = x := by
  apply toNat_inj.mp
  rw [toNat_ofNat, Nat.mod_eq_of_lt x.toNat_lt]

/-- The natural number represented by `ofInt i` inside a valid signed width. -/
theorem toNat_ofInt_of_bounds {i : Int} {k : Nat} (hk0 : 0 < k) (hk : k ≤ 256)
    (hi : -((2 ^ (k - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (k - 1) : Nat) : Int)) :
    (ofInt i).toNat =
      if 0 ≤ i then i.toNat else 2 ^ 256 - (-i).toNat := by
  unfold ofInt
  have hle : 2 ^ (k - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by omega) (by omega : k - 1 ≤ 255)
  have hleI : ((2 ^ (k - 1) : Nat) : Int) ≤ ((2 ^ 255 : Nat) : Int) := by exact_mod_cast hle
  by_cases hpos : 0 ≤ i
  · rw [ite_eq_left hpos, ite_eq_left hpos, toNat_ofNat, show size = 2 ^ 256 from rfl]
    have hlt : i.toNat < 2 ^ 256 := by
      have h : i < ((2 ^ 255 : Nat) : Int) := by omega
      omega
    rw [Nat.mod_eq_of_lt hlt]
  · rw [ite_eq_right hpos, ite_eq_right hpos, toNat_ofNat, show size = 2 ^ 256 from rfl]
    have hneg : i < 0 := by omega
    have hmag : (-i).toNat ≤ 2 ^ 255 := by
      have h : -((2 ^ 255 : Nat) : Int) ≤ i := by omega
      omega
    have hmod : (-i).toNat % 2 ^ 256 = (-i).toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmag (by decide))
    rw [hmod]
    by_cases heq : (-i).toNat = 0
    · have : i = 0 := by omega
      omega
    · have hposmag : 0 < (-i).toNat := by omega
      rw [Nat.mod_eq_of_lt (by omega)]

/-- On the valid signed width, `toInt` inverts `ofInt`. -/
theorem toInt_ofInt_of_bounds {i : Int} {k : Nat} (hk0 : 0 < k) (hk : k ≤ 256)
    (hi : -((2 ^ (k - 1) : Nat) : Int) ≤ i ∧ i < ((2 ^ (k - 1) : Nat) : Int)) :
    (ofInt i).toInt = i := by
  unfold toInt
  rw [toNat_ofInt_of_bounds hk0 hk hi]
  have hle : 2 ^ (k - 1) ≤ 2 ^ 255 := Nat.pow_le_pow_right (by omega) (by omega : k - 1 ≤ 255)
  have hleI : ((2 ^ (k - 1) : Nat) : Int) ≤ ((2 ^ 255 : Nat) : Int) := by exact_mod_cast hle
  by_cases hpos : 0 ≤ i
  · rw [ite_eq_left hpos]
    have hlt : i.toNat < 2 ^ 255 := by
      have h : i < ((2 ^ 255 : Nat) : Int) := by omega
      omega
    rw [ite_eq_left hlt]
    omega
  · rw [ite_eq_right hpos]
    have hneg : i < 0 := by omega
    have hmag : (-i).toNat ≤ 2 ^ 255 := by
      have h : -((2 ^ 255 : Nat) : Int) ≤ i := by omega
      omega
    have hge : ¬ (2 ^ 256 - (-i).toNat < 2 ^ 255) := by omega
    rw [ite_eq_right hge]
    have hcast : ((2 ^ 256 - (-i).toNat : Nat) : Int) = ((2 ^ 256 : Nat) : Int) - ((-i).toNat : Int) := by
      omega
    rw [hcast]
    omega

/-- `toInt` is injective on 256-bit words. -/
theorem toInt_inj {x y : UInt256} (h : x.toInt = y.toInt) : x = y := by
  apply toNat_inj.mp
  unfold toInt at h
  have hx : x.toNat < 2 ^ 256 := by simpa [size] using x.toNat_lt
  have hy : y.toNat < 2 ^ 256 := by simpa [size] using y.toNat_lt
  by_cases hx2 : x.toNat < 2 ^ 255 <;> by_cases hy2 : y.toNat < 2 ^ 255 <;>
    simp only [hx2, hy2, ite_true, ite_false] at h
  all_goals omega



/-- The bound in the `256 ^ byteSize` form used by the byte-codec layer. -/
theorem toNat_lt_256 (x : UInt256) : x.toNat < 256 ^ byteSize := by
  have h := x.toNat_lt
  have e : 256 ^ byteSize = size := by decide
  rwa [e]

/-! ## Basic instances -/

instance : OfNat UInt256 n := ⟨ofNat n⟩
instance : Inhabited UInt256 := ⟨ofNat 0⟩
instance : BEq UInt256 := ⟨fun a b => a.l0 == b.l0 && a.l1 == b.l1 && a.l2 == b.l2 && a.l3 == b.l3⟩
instance : Repr UInt256 := ⟨fun x _ => repr x.toNat⟩
instance : ToString UInt256 := ⟨fun x => toString x.toNat⟩

/-! ## Wrap-around arithmetic and bitwise operations (inherited from `BitVec 256`) -/

protected def add (a b : UInt256) : UInt256 := ofBitVec (a.toBitVec + b.toBitVec)
protected def sub (a b : UInt256) : UInt256 := ofBitVec (a.toBitVec - b.toBitVec)
protected def mul (a b : UInt256) : UInt256 := ofBitVec (a.toBitVec * b.toBitVec)
protected def and (a b : UInt256) : UInt256 := ofBitVec (a.toBitVec &&& b.toBitVec)
protected def or (a b : UInt256) : UInt256 := ofBitVec (a.toBitVec ||| b.toBitVec)
protected def xor (a b : UInt256) : UInt256 := ofBitVec (a.toBitVec ^^^ b.toBitVec)
protected def not (a : UInt256) : UInt256 := ofBitVec (~~~ a.toBitVec)
protected def shiftLeft (a : UInt256) (n : Nat) : UInt256 := ofBitVec (a.toBitVec <<< n)
protected def shiftRight (a : UInt256) (n : Nat) : UInt256 := ofBitVec (a.toBitVec >>> n)

/-! ### the bitwise operations, limb-native

The definitions above are the specification — a word operation *means* the
`BitVec 256` one.  They were also how it got computed, and that is the bignum
back: `toBitVec` rebuilds a 256-bit `BitVec`, which is a `Fin (2 ^ 256)`, which
is a `Nat`, so a heap GMP integer above `2 ^ 63`; the operation runs on that;
`ofBitVec` takes it apart again.  The limbs were paying for storage only.

Bitwise operations are exactly limbwise — `BitVec.and_append` and its siblings
say the concatenation distributes — so no carry reasoning is needed.
`@[csimp]` redirects code generation and leaves the definitions, and every
theorem about them, alone.

Everything below is limb-native except the shifts, which stay on the `BitVec`
route deliberately: the shift amount is a runtime `Nat`, so a limb version wants
case analysis on `n / 64` and `n % 64` plus the `UInt64 >>> 64` boundary —
bit-level reasoning rather than the arithmetic the other six needed — and
nothing depends on them yet.  Measured at ~2750 ns an operation against ~14 for
the bitwise three, if that changes.

`bv_decide` would discharge any of these in a line and must not be used: it
emits a per-proof native axiom, which would land in the trust base of everything
downstream.  These proofs need `propext` and `Quot.sound`, and `Classical.choice`
for `not`, `sub` and `mul`. -/

protected def andFast (a b : UInt256) : UInt256 :=
  ⟨a.l0 &&& b.l0, a.l1 &&& b.l1, a.l2 &&& b.l2, a.l3 &&& b.l3⟩

protected def orFast (a b : UInt256) : UInt256 :=
  ⟨a.l0 ||| b.l0, a.l1 ||| b.l1, a.l2 ||| b.l2, a.l3 ||| b.l3⟩

protected def xorFast (a b : UInt256) : UInt256 :=
  ⟨a.l0 ^^^ b.l0, a.l1 ^^^ b.l1, a.l2 ^^^ b.l2, a.l3 ^^^ b.l3⟩

protected def notFast (a : UInt256) : UInt256 :=
  ⟨~~~a.l0, ~~~a.l1, ~~~a.l2, ~~~a.l3⟩

/-- Every swap below is this step: the fast form denotes the same bit vector,
so `ofBitVec` of that bit vector *is* the fast form. -/
private theorem ofBitVec_eq {x : UInt256} {v : BitVec 256} (h : v = x.toBitVec) :
    ofBitVec v = x := by rw [h, ofBitVec_toBitVec]

@[csimp] theorem and_eq_andFast : @UInt256.and = @UInt256.andFast := by
  funext a b
  exact ofBitVec_eq (by
    simp only [toBitVec, UInt256.andFast, UInt64.toBitVec_and, ← BitVec.and_append])

@[csimp] theorem or_eq_orFast : @UInt256.or = @UInt256.orFast := by
  funext a b
  exact ofBitVec_eq (by
    simp only [toBitVec, UInt256.orFast, UInt64.toBitVec_or, ← BitVec.or_append])

@[csimp] theorem xor_eq_xorFast : @UInt256.xor = @UInt256.xorFast := by
  funext a b
  exact ofBitVec_eq (by
    simp only [toBitVec, UInt256.xorFast, UInt64.toBitVec_xor, ← BitVec.xor_append])

@[csimp] theorem not_eq_notFast : @UInt256.not = @UInt256.notFast := by
  funext a
  exact ofBitVec_eq (by
    simp only [toBitVec, UInt256.notFast, UInt64.toBitVec_not, ← BitVec.not_append])

/-- The value in terms of its limbs.  `BitVec.toNat_append` gives the `|||`
form; each `or` is an `add` because the lower part is below the shift. -/
theorem toNat_eq_limbs (x : UInt256) :
    x.toNat = ((x.l0.toNat * 2 ^ 64 + x.l1.toNat) * 2 ^ 64 + x.l2.toNat) * 2 ^ 64
      + x.l3.toNat := by
  have h1 := x.l1.toBitVec.isLt
  have h2 := x.l2.toBitVec.isLt
  have h3 := x.l3.toBitVec.isLt
  simp only [toNat, toBitVec, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using h3),
    ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using h2),
    ← Nat.shiftLeft_add_eq_or_of_lt (by simpa using h1)]
  simp only [Nat.shiftLeft_eq]
  rfl

/-! ### addition, limb-native

`add` cannot be done by a distribution lemma the way the bitwise four were: it
carries across limbs.  So the schoolbook chain, least significant limb first,
with the carry out of each step detected by wraparound — `x + y` wraps iff the
sum landed below `x`, and adding the incoming carry can wrap once more.

The specification stays `ofBitVec (a.toBitVec + b.toBitVec)`; the swap is proved
through `toNat`, where `toNat_add` already says what the specification computes
and `toNat_eq_limbs` says what the limbs denote.  `omega` does the rest, one
limb at a time. -/

/-- One limb of the chain: `x + y + c`, and the carry out.  `x + y` wraps iff
the sum landed below `x`, and adding the incoming carry can wrap once more; at
most one of the two happens, so a single `||` is the carry. -/
@[inline] private def addLimb (x y c : UInt64) : UInt64 × UInt64 :=
  let s := x + y
  let t := s + c
  (t, if s < x || t < s then 1 else 0)

/-- The limb step is exactly division with remainder by `2 ^ 64`: the low half
is the sum modulo, the carry is the quotient. -/
private theorem addLimb_spec (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (addLimb x y c).1.toNat + 2 ^ 64 * (addLimb x y c).2.toNat
      = x.toNat + y.toNat + c.toNat := by
  -- in `2 ^ 64` form, not `UInt64.size`: `omega` treats the latter as opaque
  have hx : x.toNat < 2 ^ 64 := UInt64.toNat_lt x
  have hy : y.toNat < 2 ^ 64 := UInt64.toNat_lt y
  have hlow : (addLimb x y c).1.toNat = (x.toNat + y.toNat + c.toNat) % 2 ^ 64 := by
    simp only [addLimb, UInt64.toNat_add]
    omega
  have hcarry : (addLimb x y c).2.toNat = (x.toNat + y.toNat + c.toNat) / 2 ^ 64 := by
    simp only [addLimb]
    split
    · next h =>
        simp only [Bool.or_eq_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
          decide_eq_true_eq] at h
        simp only [UInt64.toNat_ofNat]
        omega
    · next h =>
        simp only [Bool.or_eq_true, UInt64.lt_iff_toNat_lt, UInt64.toNat_add,
          decide_eq_true_eq, not_or, Nat.not_lt] at h
        simp only [UInt64.toNat_ofNat]
        omega
  rw [hlow, hcarry]
  omega

/-- Everything the chain needs of one step, in one place: the pair is division
with remainder by `2 ^ 64` — low half the remainder, carry the quotient — the
carry is a bit, which is what lets the next step apply, and the low half is
bounded, which `omega` cannot read off the type.  Bundled so the caller never
has to spell the nested `addLimb` terms out. -/
private theorem addLimb_ok (x y c : UInt64) (hc : c.toNat ≤ 1) :
    (addLimb x y c).1.toNat + 2 ^ 64 * (addLimb x y c).2.toNat
        = x.toNat + y.toNat + c.toNat
      ∧ (addLimb x y c).2.toNat ≤ 1
      ∧ (addLimb x y c).1.toNat < 2 ^ 64 :=
  ⟨addLimb_spec x y c hc, by simp only [addLimb]; split <;> simp, UInt64.toNat_lt _⟩

protected def addFast (a b : UInt256) : UInt256 :=
  let p3 := addLimb a.l3 b.l3 0
  let p2 := addLimb a.l2 b.l2 p3.2
  let p1 := addLimb a.l1 b.l1 p2.2
  let p0 := addLimb a.l0 b.l0 p1.2
  ⟨p0.1, p1.1, p2.1, p3.1⟩

/-- What the specification computes, spelled out here rather than taken from
`toNat_add`: that one is stated over `+`, so it lives below the `Add` instance,
and the `@[csimp]` has to sit above the instance to reach it. -/
private theorem toNat_add_def (a b : UInt256) :
    (UInt256.add a b).toNat = (a.toNat + b.toNat) % 2 ^ 256 := by
  rw [UInt256.add, toNat, toBitVec_ofBitVec]; exact BitVec.toNat_add ..

@[csimp] theorem add_eq_addFast : @UInt256.add = @UInt256.addFast := by
  funext a b
  rw [← toNat_inj]
  -- each step's incoming carry is inferred from the previous step's bound
  have h3 := addLimb_ok a.l3 b.l3 0 (by simp)
  have h2 := addLimb_ok a.l2 b.l2 _ h3.2.1
  have h1 := addLimb_ok a.l1 b.l1 _ h2.2.1
  have h0 := addLimb_ok a.l0 b.l0 _ h1.2.1
  -- without this the chain starts from an opaque `UInt64.toNat 0`
  simp only [show (0 : UInt64).toNat = 0 from rfl] at h3
  -- `omega` cannot get a limb's bound from its type
  have ba0 := UInt64.toNat_lt a.l0; have ba1 := UInt64.toNat_lt a.l1
  have ba2 := UInt64.toNat_lt a.l2; have ba3 := UInt64.toNat_lt a.l3
  have bb0 := UInt64.toNat_lt b.l0; have bb1 := UInt64.toNat_lt b.l1
  have bb2 := UInt64.toNat_lt b.l2; have bb3 := UInt64.toNat_lt b.l3
  rw [toNat_add_def, UInt256.addFast]
  simp only [toNat_eq_limbs]
  omega

/-- `a - b` as `a + ~b + 1`, the two's-complement identity, so subtraction
reuses the limb adder rather than needing a borrow chain of its own.  Two adds
and a complement is more work than a dedicated chain would be, and a great deal
less than rebuilding a bignum. -/
protected def subFast (a b : UInt256) : UInt256 :=
  UInt256.addFast (UInt256.addFast a (UInt256.notFast b)) ⟨0, 0, 0, 1⟩

@[csimp] theorem sub_eq_subFast : @UInt256.sub = @UInt256.subFast := by
  funext a b
  rw [← toNat_inj]
  have hb : b.toNat < 2 ^ 256 := b.toNat_lt
  have hnot : (UInt256.notFast b).toNat = 2 ^ 256 - 1 - b.toNat := by
    rw [← not_eq_notFast, UInt256.not, toNat, toBitVec_ofBitVec]
    exact BitVec.toNat_not
  have hone : (⟨0, 0, 0, 1⟩ : UInt256).toNat = 1 := by rw [toNat_eq_limbs]; rfl
  have hsub : (UInt256.sub a b).toNat = (2 ^ 256 - b.toNat + a.toNat) % 2 ^ 256 := by
    rw [UInt256.sub, toNat, toBitVec_ofBitVec]; exact BitVec.toNat_sub ..
  have hadd : ∀ x y : UInt256,
      (UInt256.addFast x y).toNat = (x.toNat + y.toNat) % 2 ^ 256 := fun x y => by
    rw [← add_eq_addFast]; exact toNat_add_def x y
  rw [hsub, UInt256.subFast, hadd, hadd, hnot, hone]
  omega

/-- The full `64×64 → 128` product, as `(low, high)` — low half first, the same
convention as `addLimb` and `acc`, so the spec equations all read
`.1 + 2 ^ 64 * .2`. -/
@[inline] private def mul64 (x y : UInt64) : UInt64 × UInt64 :=
  let b : UInt64 := 4294967296
  let xl := x % b; let xh := x / b
  let yl := y % b; let yh := y / b
  let ll := xl * yl
  let lh := xl * yh
  let hl := xh * yl
  let t := ll / b + lh % b + hl % b
  (t % b * b + ll % b, xh * yh + lh / b + hl / b + t / b)

/-- The product is `low + 2 ^ 64 * high`, and the low half is a word — the
same bundle shape as `addLimb_ok`, so the capstone proof never spells the
`mul64` terms out to state a bound. -/
private theorem mul64_spec (x y : UInt64) :
    (mul64 x y).1.toNat + 2 ^ 64 * (mul64 x y).2.toNat = x.toNat * y.toNat
      ∧ (mul64 x y).1.toNat < 2 ^ 64 := by
  refine ⟨?_, UInt64.toNat_lt _⟩
  have hb : (4294967296 : UInt64).toNat = 2 ^ 32 := rfl
  have hx := UInt64.toNat_lt x
  have hy := UInt64.toNat_lt y
  -- tight bounds on the half-products: the high half fits only just
  have q1 : x.toNat % 2 ^ 32 * (y.toNat % 2 ^ 32) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have q2 : x.toNat % 2 ^ 32 * (y.toNat / 2 ^ 32) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have q3 : x.toNat / 2 ^ 32 * (y.toNat % 2 ^ 32) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have q4 : x.toNat / 2 ^ 32 * (y.toNat / 2 ^ 32) ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  -- the expansion `omega` cannot do: variable times variable, and no `ring` here
  have hexp : ∀ xh xl yh yl : Nat,
      (xh * 2 ^ 32 + xl) * (yh * 2 ^ 32 + yl)
        = xh * yh * 2 ^ 64 + (xh * yl + xl * yh) * 2 ^ 32 + xl * yl := by
    intro xh xl yh yl
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  have hxy := hexp (x.toNat / 2 ^ 32) (x.toNat % 2 ^ 32) (y.toNat / 2 ^ 32) (y.toNat % 2 ^ 32)
  rw [Nat.div_add_mod', Nat.div_add_mod'] at hxy
  simp only [mul64, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div,
    UInt64.toNat_mod, hb]
  omega

/-- One accumulation step: add `v` into the running low half, counting the
wraps.  The carry is compared out, not branched on — an `if` here would put the
pair constructor under a branch and the compiler then boxes both halves through
the join point, a heap allocation per step. -/
@[inline] private def acc (s : UInt64 × UInt64) (v : UInt64) : UInt64 × UInt64 :=
  let t := s.1 + v
  (t, s.2 + (decide (t < s.1)).toUInt64)

/-- `acc` preserves the running value `low + 2 ^ 64 * count`. -/
private theorem acc_ok (s : UInt64 × UInt64) (v : UInt64) (hs : s.2.toNat < 2 ^ 64 - 1) :
    (acc s v).1.toNat + 2 ^ 64 * (acc s v).2.toNat
        = s.1.toNat + 2 ^ 64 * s.2.toNat + v.toNat
      ∧ (acc s v).2.toNat ≤ s.2.toNat + 1 := by
  have hv := UInt64.toNat_lt v
  have h1 := UInt64.toNat_lt s.1
  by_cases h : s.1 + v < s.1
  · have hb : ((decide (s.1 + v < s.1)).toUInt64).toNat = 1 := by rw [decide_eq_true h]; rfl
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
    refine ⟨?_, ?_⟩ <;> simp only [acc, UInt64.toNat_add, hb] <;> omega
  · have hb : ((decide (s.1 + v < s.1)).toUInt64).toNat = 0 := by rw [decide_eq_false h]; rfl
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add] at h
    refine ⟨?_, ?_⟩ <;> simp only [acc, UInt64.toNat_add, hb] <;> omega

/-- Folding `acc` over a list of addends preserves the running value and grows
the carry count by at most one a step.  The list is a proof device only: the
multiplier's unrolled `acc (acc (s, 0) v₁) v₂` *is* `[v₁, v₂].foldl acc (s, 0)`
definitionally, so nothing is allocated at runtime. -/
private theorem accs_ok : ∀ (vs : List UInt64) (s : UInt64 × UInt64),
    s.2.toNat + vs.length < 2 ^ 64 - 1 →
    (vs.foldl acc s).1.toNat + 2 ^ 64 * (vs.foldl acc s).2.toNat
        = s.1.toNat + 2 ^ 64 * s.2.toNat + (vs.map UInt64.toNat).sum
      ∧ (vs.foldl acc s).2.toNat ≤ s.2.toNat + vs.length
  | [], s, _ => by simp
  | v :: vs, s, h => by
      have h1 := acc_ok s v (by simp at h; omega)
      have h2 := accs_ok vs (acc s v) (by simp at h; omega)
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.length_cons] at *
      omega

/-- The two accumulation widths the multiplier uses, named so the assembly
proof and the definition mention the same term.  Each is `accs_ok` at a literal
list, which is definitionally the unrolled fold. -/
@[inline] private def acc2 (s v₁ v₂ : UInt64) : UInt64 × UInt64 :=
  acc (acc (s, 0) v₁) v₂

@[inline] private def acc5 (s v₁ v₂ v₃ v₄ v₅ : UInt64) : UInt64 × UInt64 :=
  acc (acc (acc (acc (acc (s, 0) v₁) v₂) v₃) v₄) v₅

/-- Value equation and the word bound on the low half, bundled like
`addLimb_ok` so the capstone proof never spells the nested terms out. -/
private theorem acc2_ok (s v₁ v₂ : UInt64) :
    (acc2 s v₁ v₂).1.toNat + 2 ^ 64 * (acc2 s v₁ v₂).2.toNat
        = s.toNat + (v₁.toNat + v₂.toNat)
      ∧ (acc2 s v₁ v₂).1.toNat < 2 ^ 64 :=
  ⟨by simpa [acc2] using (accs_ok [v₁, v₂] (s, 0) (by simp)).1, UInt64.toNat_lt _⟩

private theorem acc5_ok (s v₁ v₂ v₃ v₄ v₅ : UInt64) :
    (acc5 s v₁ v₂ v₃ v₄ v₅).1.toNat + 2 ^ 64 * (acc5 s v₁ v₂ v₃ v₄ v₅).2.toNat
        = s.toNat + (v₁.toNat + (v₂.toNat + (v₃.toNat + (v₄.toNat + v₅.toNat))))
      ∧ (acc5 s v₁ v₂ v₃ v₄ v₅).1.toNat < 2 ^ 64 :=
  ⟨by simpa [acc5] using (accs_ok [v₁, v₂, v₃, v₄, v₅] (s, 0) (by simp)).1,
   UInt64.toNat_lt _⟩

/-- Six full limb products accumulated into three weights, and a fourth row of
wrapping products.  Products of total weight four and above are dropped: they
are multiples of `2 ^ 256`.  In the weight-3 row even the carries are weight
four, so its four products need only their low halves — the wrapping `*` — and
the whole row is a plain wrapping sum. -/
protected def mulFast (a b : UInt256) : UInt256 :=
  -- limbs least-significant first
  let A0 := a.l3; let A1 := a.l2; let A2 := a.l1; let A3 := a.l0
  let B0 := b.l3; let B1 := b.l2; let B2 := b.l1; let B3 := b.l0
  let p00 := mul64 A0 B0
  let p01 := mul64 A0 B1; let p10 := mul64 A1 B0
  let p02 := mul64 A0 B2; let p11 := mul64 A1 B1; let p20 := mul64 A2 B0
  let w1 := acc2 p00.2 p01.1 p10.1
  let w2 := acc5 w1.2 p01.2 p10.2 p02.1 p11.1 p20.1
  let w3 := w2.2 + p02.2 + p11.2 + p20.2 + A0 * B3 + A1 * B2 + A2 * B1 + A3 * B0
  ⟨w3, w2.1, w1.1, p00.1⟩

/-- What the specification computes, as `toNat_add_def` does for addition. -/
private theorem toNat_mul_def (a b : UInt256) :
    (UInt256.mul a b).toNat = (a.toNat * b.toNat) % 2 ^ 256 := by
  rw [UInt256.mul, toNat, toBitVec_ofBitVec]; exact BitVec.toNat_mul ..

@[csimp] theorem mul_eq_mulFast : @UInt256.mul = @UInt256.mulFast := by
  funext a b
  rw [← toNat_inj]
  -- the six full limb products (the weight-3 row is wrapping `*`, handled below)
  have m00 := mul64_spec a.l3 b.l3
  have m01 := mul64_spec a.l3 b.l2
  have m10 := mul64_spec a.l2 b.l3
  have m02 := mul64_spec a.l3 b.l1
  have m11 := mul64_spec a.l2 b.l2
  have m20 := mul64_spec a.l1 b.l3
  -- the two carry-counted accumulations, values and bounds bundled
  have hw1 := acc2_ok (mul64 a.l3 b.l3).2 (mul64 a.l3 b.l2).1 (mul64 a.l2 b.l3).1
  have hw2 := acc5_ok (acc2 (mul64 a.l3 b.l3).2 (mul64 a.l3 b.l2).1 (mul64 a.l2 b.l3).1).2
    (mul64 a.l3 b.l2).2 (mul64 a.l2 b.l3).2 (mul64 a.l3 b.l1).1 (mul64 a.l2 b.l2).1
    (mul64 a.l1 b.l3).1
  -- the sixteen-term expansion: `omega` cannot multiply two variables, and the
  -- terms of weight four and above are the multiple of `2 ^ 256` that vanishes
  have hexp : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Nat,
      (((a0 * 2^64 + a1) * 2^64 + a2) * 2^64 + a3) * (((b0 * 2^64 + b1) * 2^64 + b2) * 2^64 + b3)
        = (a3*b3 + (a3*b2 + a2*b3) * 2^64 + (a3*b1 + a2*b2 + a1*b3) * 2^128
           + (a3*b0 + a2*b1 + a1*b2 + a0*b3) * 2^192)
          + 2^256 * ((a2*b0 + a1*b1 + a0*b2) + (a1*b0 + a0*b1) * 2^64 + a0*b0 * 2^128) := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  have hab := hexp a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat
    b.l0.toNat b.l1.toNat b.l2.toNat b.l3.toNat
  rw [toNat_mul_def, UInt256.mulFast]
  -- `toNat_add`/`toNat_mul` turn the wrapping weight-3 row into `%`-arithmetic
  simp only [toNat_eq_limbs, UInt64.toNat_add, UInt64.toNat_mul]
  omega

instance : Add UInt256 := ⟨UInt256.add⟩
instance : Sub UInt256 := ⟨UInt256.sub⟩
instance : Mul UInt256 := ⟨UInt256.mul⟩
instance : AndOp UInt256 := ⟨UInt256.and⟩
instance : OrOp UInt256 := ⟨UInt256.or⟩
instance : XorOp UInt256 := ⟨UInt256.xor⟩
instance : Complement UInt256 := ⟨UInt256.not⟩
instance : HShiftLeft UInt256 Nat UInt256 := ⟨UInt256.shiftLeft⟩
instance : HShiftRight UInt256 Nat UInt256 := ⟨UInt256.shiftRight⟩

theorem toNat_add (a b : UInt256) : (a + b).toNat = (a.toNat + b.toNat) % size :=
  by rw [show a + b = UInt256.add a b from rfl, UInt256.add, toNat, toBitVec_ofBitVec]; exact BitVec.toNat_add ..

theorem toNat_mul (a b : UInt256) : (a * b).toNat = (a.toNat * b.toNat) % size :=
  by rw [show a * b = UInt256.mul a b from rfl, UInt256.mul, toNat, toBitVec_ofBitVec]; exact BitVec.toNat_mul ..

theorem toNat_sub (a b : UInt256) : (a - b).toNat = (size - b.toNat + a.toNat) % size :=
  by rw [show a - b = UInt256.sub a b from rfl, UInt256.sub, toNat, toBitVec_ofBitVec]; exact BitVec.toNat_sub ..

/-! ## limb decomposition

What the byte codec needs: the value a word denotes, in terms of its limbs.
`BitVec.toNat_append` gives the `|||` form; each `or` is an `add` because the
lower part is below the shift. -/

/-- Each limb is the corresponding 64-bit window of the value.  Stated in the
`>>> s % 2 ^ 64` form because that is what the byte codec's `encodeBEU_add`
chain produces.  Proved of `ofBitVec` first, where the limbs are literally
the windows, then transported along `ofBitVec_toBitVec`. -/
private theorem window_ofBitVec (v : BitVec 256) :
    (v.toNat >>> 192 % 2 ^ 64 = (ofBitVec v).l0.toNat)
    ∧ (v.toNat >>> 128 % 2 ^ 64 = (ofBitVec v).l1.toNat)
    ∧ (v.toNat >>> 64 % 2 ^ 64 = (ofBitVec v).l2.toNat)
    ∧ (v.toNat >>> 0 % 2 ^ 64 = (ofBitVec v).l3.toNat) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem toNat_window_l0 (x : UInt256) : x.toNat >>> 192 % 2 ^ 64 = x.l0.toNat := by
  have h := (window_ofBitVec x.toBitVec).1; rwa [ofBitVec_toBitVec] at h

theorem toNat_window_l1 (x : UInt256) : x.toNat >>> 128 % 2 ^ 64 = x.l1.toNat := by
  have h := (window_ofBitVec x.toBitVec).2.1; rwa [ofBitVec_toBitVec] at h

theorem toNat_window_l2 (x : UInt256) : x.toNat >>> 64 % 2 ^ 64 = x.l2.toNat := by
  have h := (window_ofBitVec x.toBitVec).2.2.1; rwa [ofBitVec_toBitVec] at h

theorem toNat_window_l3 (x : UInt256) : x.toNat % 2 ^ 64 = x.l3.toNat := by
  have h := (window_ofBitVec x.toBitVec).2.2.2; rwa [ofBitVec_toBitVec] at h

/-! ## Byte codec (`byteSize` bytes) -/

/-- `UInt256` → `byteSize` big-endian bytes. -/
def toBEBytes (x : UInt256) : List UInt8 := encodeBEU byteSize x.toNat

/-- `UInt256` → `byteSize` little-endian bytes. -/
def toLEBytes (x : UInt256) : List UInt8 := encodeLEU byteSize x.toNat

/-- Big-endian bytes → `UInt256` (the decoded value modulo `2^256`). -/
def ofBEBytes (bs : List UInt8) : UInt256 := ofNat (decodeBEU bs)

/-- Little-endian bytes → `UInt256`. -/
def ofLEBytes (bs : List UInt8) : UInt256 := ofNat (decodeLEU bs)

@[simp] theorem length_toBEBytes (x : UInt256) : (toBEBytes x).length = byteSize := by
  simp [toBEBytes]

@[simp] theorem length_toLEBytes (x : UInt256) : (toLEBytes x).length = byteSize := by
  simp [toLEBytes]

/-- **Roundtrip**: encoding a `UInt256` to big-endian bytes and decoding is the identity. -/
theorem ofBEBytes_toBEBytes (x : UInt256) : ofBEBytes (toBEBytes x) = x := by
  have h := decodeBEU_encodeBEU (UInt256.toNat_lt_256 x)
  show ofNat (decodeBEU (encodeBEU byteSize x.toNat)) = x
  rw [h, ofNat_toNat]

/-- **Roundtrip**: encoding a `UInt256` to little-endian bytes and decoding is the identity. -/
theorem ofLEBytes_toLEBytes (x : UInt256) : ofLEBytes (toLEBytes x) = x := by
  have h := decodeLEU_encodeLEU (UInt256.toNat_lt_256 x)
  show ofNat (decodeLEU (encodeLEU byteSize x.toNat)) = x
  rw [h, ofNat_toNat]

/-- Exactly `byteSize` bytes fit, so no truncation happens on the way in:
the decoded word's `toNat` is the byte string's value on the nose. -/
theorem toNat_ofBEBytes_of_length {bs : List UInt8} (h : bs.length = byteSize) :
    (ofBEBytes bs).toNat = decodeBEU bs := by
  show (ofNat (decodeBEU bs)).toNat = decodeBEU bs
  rw [toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hb := decodeBEU_lt bs
  rwa [h] at hb

/-- **Roundtrip**: decoding exactly `byteSize` big-endian bytes and re-encoding is the identity. -/
theorem toBEBytes_ofBEBytes {bs : List UInt8} (h : bs.length = byteSize) :
    toBEBytes (ofBEBytes bs) = bs := by
  show encodeBEU byteSize (ofBEBytes bs).toNat = bs
  rw [toNat_ofBEBytes_of_length h, ← h]
  exact encodeBEU_decodeBEU bs

/-- **Roundtrip**: decoding exactly `byteSize` little-endian bytes and re-encoding is the identity. -/
theorem toLEBytes_ofLEBytes {bs : List UInt8} (h : bs.length = byteSize) :
    toLEBytes (ofLEBytes bs) = bs := by
  have e : (ofLEBytes bs).toNat = decodeLEU bs := by
    show (ofNat (decodeLEU bs)).toNat = decodeLEU bs
    rw [toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have hb := decodeLEU_lt bs
    rwa [h] at hb
  show encodeLEU byteSize (ofLEBytes bs).toNat = bs
  rw [e, ← h]
  exact encodeLEU_decodeLEU bs

/-! ## `ByteArray` codec (`byteSize` bytes, runtime I/O layer) -/

/-- `UInt256` → `byteSize` big-endian bytes as a `ByteArray`. -/
def toBEByteArray (x : UInt256) : ByteArray := encodeBEBytes byteSize x.toNat

/-- `UInt256` → `byteSize` little-endian bytes as a `ByteArray`. -/
def toLEByteArray (x : UInt256) : ByteArray := encodeLEBytes byteSize x.toNat

/-- Big-endian `ByteArray` → `UInt256` (the decoded value modulo `2^256`). -/
def ofBEByteArray (ba : ByteArray) : UInt256 := ofNat (decodeBEBytes ba)

/-- Little-endian `ByteArray` → `UInt256`. -/
def ofLEByteArray (ba : ByteArray) : UInt256 := ofNat (decodeLEBytes ba)

/-! ### the encoder, limb-direct

`toBEByteArray` above goes through `toNat`, which builds the bit vector and so
the bignum — exactly the cost the limbs exist to avoid.  `toBEByteArrayFast`
writes the four limbs straight into a pre-sized zero buffer, and `@[csimp]`
swaps it in at code generation, so the definition above stays the one every
theorem is about.  It is defined after the in-place writers it uses. -/

/-- The width-32 encoding is the four limb encodings in order.  Each step
splits eight bytes off the bottom with `encodeBEU_add`; each limb is then the
matching window of the value, which is what `toNat_window_*` says. -/
private theorem encodeBEU_byteSize_limbs (x : UInt256) :
    encodeBEU byteSize x.toNat =
      encodeBEU 8 x.l0.toNat ++ encodeBEU 8 x.l1.toNat ++ encodeBEU 8 x.l2.toNat
        ++ encodeBEU 8 x.l3.toNat := by
  have hdvd : (256 : Nat) ^ 8 ∣ 2 ^ 64 := by omega
  -- one limb: the quotient's low 64 bits are the window, and a width-8
  -- encoding only reads that far, so the `% 2 ^ 64` can be dropped
  have step : ∀ {e s k : Nat}, (256 : Nat) ^ e = 2 ^ s → x.toNat >>> s % 2 ^ 64 = k →
      encodeBEU 8 (x.toNat / 256 ^ e) = encodeBEU 8 k := by
    intro e s k he hw
    rw [← hw, Nat.shiftRight_eq_div_pow, encodeBEU_mod_of_dvd hdvd, he]
  have hl0 := step (by omega : (256 : Nat) ^ 24 = 2 ^ 192) (toNat_window_l0 x)
  have hl1 := step (by omega : (256 : Nat) ^ 16 = 2 ^ 128) (toNat_window_l1 x)
  have hl2 := step (by omega : (256 : Nat) ^ 8 = 2 ^ 64) (toNat_window_l2 x)
  have hl3 : encodeBEU 8 x.toNat = encodeBEU 8 x.l3.toNat := by
    rw [← toNat_window_l3 x, encodeBEU_mod_of_dvd hdvd]
  have d1 : x.toNat / 256 ^ 8 / 256 ^ 8 = x.toNat / 256 ^ 16 := by
    rw [Nat.div_div_eq_div_mul]
  have d2 : x.toNat / 256 ^ 16 / 256 ^ 8 = x.toNat / 256 ^ 24 := by
    rw [Nat.div_div_eq_div_mul]
  show encodeBEU (8 + 24) x.toNat = _
  rw [encodeBEU_add 8 24 x.toNat, show (24 : Nat) = 8 + 16 from rfl,
    encodeBEU_add 8 16 (x.toNat / 256 ^ 8), show (16 : Nat) = 8 + 8 from rfl,
    encodeBEU_add 8 8 (x.toNat / 256 ^ 8 / 256 ^ 8), d1, d2, hl0, hl1, hl2, hl3]

/-- The width-32 little-endian encoding is the four limb encodings in order,
least significant limb first. -/
private theorem encodeLEU_byteSize_limbs (x : UInt256) :
    encodeLEU byteSize x.toNat =
      encodeLEU 8 x.l3.toNat ++ encodeLEU 8 x.l2.toNat ++ encodeLEU 8 x.l1.toNat
        ++ encodeLEU 8 x.l0.toNat := by
  have hdvd : (256 : Nat) ^ 8 ∣ 2 ^ 64 := pow256_dvd_two_pow_64 (by omega)
  have step : ∀ {e s k : Nat}, (256 : Nat) ^ e = 2 ^ s → x.toNat >>> s % 2 ^ 64 = k →
      encodeLEU 8 (x.toNat / 256 ^ e) = encodeLEU 8 k := by
    intro e s k he hw
    rw [← hw, Nat.shiftRight_eq_div_pow, encodeLEU_mod_of_dvd hdvd, he]
  have hl0 := step (by omega : (256 : Nat) ^ 24 = 2 ^ 192) (toNat_window_l0 x)
  have hl1 := step (by omega : (256 : Nat) ^ 16 = 2 ^ 128) (toNat_window_l1 x)
  have hl2 := step (by omega : (256 : Nat) ^ 8 = 2 ^ 64) (toNat_window_l2 x)
  have hl3 : encodeLEU 8 x.toNat = encodeLEU 8 x.l3.toNat := by
    rw [← toNat_window_l3 x, encodeLEU_mod_of_dvd hdvd]
  have d1 : x.toNat / 256 ^ 8 / 256 ^ 8 = x.toNat / 256 ^ 16 := by
    rw [Nat.div_div_eq_div_mul]
  have d2 : x.toNat / 256 ^ 16 / 256 ^ 8 = x.toNat / 256 ^ 24 := by
    rw [Nat.div_div_eq_div_mul]
  show encodeLEU (8 + 24) x.toNat = _
  rw [encodeLEU_add 8 24 x.toNat, show (24 : Nat) = 8 + 16 from rfl,
    encodeLEU_add 8 16 (x.toNat / 256 ^ 8), show (16 : Nat) = 8 + 8 from rfl,
    encodeLEU_add 8 8 (x.toNat / 256 ^ 8 / 256 ^ 8), d1, d2, hl3, hl2, hl1, hl0]
  simp [List.append_assoc]


private theorem byteArray_size_set (ba : ByteArray) (i : Nat) (v : UInt8) (h : i < ba.size) :
    (ba.set i v h).size = ba.size := by
  cases ba with
  | mk data =>
    simp [ByteArray.set, ByteArray.size, Array.size_set h]

private theorem byteArray_size_uset (ba : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < ba.size) :
    (ba.uset i v h).size = ba.size := by
  cases ba with
  | mk data =>
    simp [ByteArray.uset, ByteArray.size]

/-- The byte at `off + k` is in bounds whenever the whole eight-byte span is. -/
private theorem uset_lt_of_le {ba : ByteArray} {off : USize} {k : Nat} (hk : k < 8)
    (h : off.toNat + 8 ≤ ba.size) :
    (off + USize.ofNat k).toNat < ba.size := by
  rw [USize.toNat_add, USize.toNat_ofNat']
  have hkmod : k % 2 ^ System.Platform.numBits ≤ k := Nat.mod_le _ _
  have hk' : k % 2 ^ System.Platform.numBits < 8 := Nat.lt_of_le_of_lt hkmod hk
  have hlt : off.toNat + k % 2 ^ System.Platform.numBits < ba.size := by omega
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

/-- The limb at `off + 8*k` stays in bounds whenever the whole word span does. -/
private theorem usize_add8_ok {ba : ByteArray} {off : USize} {k : Nat} (hk : k < 4)
    (h : off.toNat + 32 ≤ ba.size) :
    (off + USize.ofNat (8 * k)).toNat + 8 ≤ ba.size := by
  rw [USize.toNat_add, USize.toNat_ofNat']
  have hmod : (off.toNat + (8 * k) % 2 ^ System.Platform.numBits)
      % 2 ^ System.Platform.numBits ≤ off.toNat + (8 * k) % 2 ^ System.Platform.numBits :=
    Nat.mod_le _ _
  have hk' : (8 * k) % 2 ^ System.Platform.numBits ≤ 8 * k := Nat.mod_le _ _
  omega

/-- One unchecked `uset` inside an eight-byte span, carrying the size proof
forward so the next store does not have to re-prove it. -/
@[inline]
private def usetSpan (ba ba0 : ByteArray) (off : USize) (k : Nat) (hk : k < 8) (v : UInt8)
    (h0 : off.toNat + 8 ≤ ba0.size) (h : ba.size = ba0.size) :
    { ba' : ByteArray // ba'.size = ba0.size } :=
  ⟨ba.uset (off + USize.ofNat k) v
      (by rw [h]; simpa using uset_lt_of_le hk h0),
   by rw [byteArray_size_uset ba (off + USize.ofNat k) v
      (by rw [h]; simpa using uset_lt_of_le hk h0), h]⟩

@[simp] private theorem usetSpan_size (ba ba0 : ByteArray) (off : USize) (k : Nat) (hk : k < 8)
    (v : UInt8) (h0 : off.toNat + 8 ≤ ba0.size) (h : ba.size = ba0.size) :
    (usetSpan ba ba0 off k hk v h0 h).1.size = ba0.size :=
  (usetSpan ba ba0 off k hk v h0 h).2

private def write8At (ba : ByteArray) (off : USize) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (h : off.toNat + 8 ≤ ba.size) : ByteArray :=
  let s1 := usetSpan ba ba off 0 (by omega) b0 h (by rfl)
  let s2 := usetSpan s1.1 ba off 1 (by omega) b1 h s1.2
  let s3 := usetSpan s2.1 ba off 2 (by omega) b2 h s2.2
  let s4 := usetSpan s3.1 ba off 3 (by omega) b3 h s3.2
  let s5 := usetSpan s4.1 ba off 4 (by omega) b4 h s4.2
  let s6 := usetSpan s5.1 ba off 5 (by omega) b5 h s5.2
  let s7 := usetSpan s6.1 ba off 6 (by omega) b6 h s6.2
  (usetSpan s7.1 ba off 7 (by omega) b7 h s7.2).1

private theorem write8At_size (ba : ByteArray) (off : USize) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (h : off.toNat + 8 ≤ ba.size) : (write8At ba off b0 b1 b2 b3 b4 b5 b6 b7 h).size = ba.size := by
  unfold write8At
  simp [usetSpan_size]

def writeBELimbAt (x : UInt64) (ba : ByteArray) (off : USize) (h : off.toNat + 8 ≤ ba.size) : ByteArray :=
  write8At ba off (x >>> 56).toUInt8 (x >>> 48).toUInt8 (x >>> 40).toUInt8
    (x >>> 32).toUInt8 (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 (x >>> 0).toUInt8 h

private theorem writeBELimbAt_size (x : UInt64) (ba : ByteArray) (off : USize) (h : off.toNat + 8 ≤ ba.size) :
    (writeBELimbAt x ba off h).size = ba.size := by
  unfold writeBELimbAt
  exact write8At_size ba off (x >>> 56).toUInt8 (x >>> 48).toUInt8 (x >>> 40).toUInt8
    (x >>> 32).toUInt8 (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 (x >>> 0).toUInt8 h

def writeLELimbAt (x : UInt64) (ba : ByteArray) (off : USize) (h : off.toNat + 8 ≤ ba.size) : ByteArray :=
  write8At ba off (x >>> 0).toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8
    (x >>> 24).toUInt8 (x >>> 32).toUInt8 (x >>> 40).toUInt8 (x >>> 48).toUInt8 (x >>> 56).toUInt8 h

private theorem writeLELimbAt_size (x : UInt64) (ba : ByteArray) (off : USize) (h : off.toNat + 8 ≤ ba.size) :
    (writeLELimbAt x ba off h).size = ba.size := by
  unfold writeLELimbAt
  exact write8At_size ba off (x >>> 0).toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8
    (x >>> 24).toUInt8 (x >>> 32).toUInt8 (x >>> 40).toUInt8 (x >>> 48).toUInt8 (x >>> 56).toUInt8 h

/-- Write the big-endian encoding of `x` into `ba` at offset `off`.  The proof
`off.toNat + 32 ≤ ba.size` is erased at runtime, so the writes are unchecked
and, on a uniquely-referenced buffer, land in place.  `off` is a `USize` so
the stores are `ByteArray.uset`s and the generated C never boxes an offset
as a `Nat`. -/
def writeBEAt (x : UInt256) (ba : ByteArray) (off : USize) (h : off.toNat + 32 ≤ ba.size) : ByteArray :=
  let ba1 := writeBELimbAt x.l0 ba off (by omega)
  have h1 : ba1.size = ba.size := writeBELimbAt_size x.l0 ba off (by omega)
  let ba2 := writeBELimbAt x.l1 ba1 (off + 8) (by
    rw [h1]; simpa using usize_add8_ok (by omega : 1 < 4) h)
  have h2 : ba2.size = ba.size := by
    rw [show ba2.size = ba1.size from writeBELimbAt_size x.l1 ba1 (off + 8)
      (by rw [h1]; simpa using usize_add8_ok (by omega : 1 < 4) h), h1]
  let ba3 := writeBELimbAt x.l2 ba2 (off + 16) (by
    rw [h2]; simpa using usize_add8_ok (by omega : 2 < 4) h)
  have h3 : ba3.size = ba.size := by
    rw [show ba3.size = ba2.size from writeBELimbAt_size x.l2 ba2 (off + 16)
      (by rw [h2]; simpa using usize_add8_ok (by omega : 2 < 4) h), h2]
  writeBELimbAt x.l3 ba3 (off + 24) (by
    rw [h3]; simpa using usize_add8_ok (by omega : 3 < 4) h)

/-- Write the little-endian encoding of `x` into `ba` at offset `off`.  Same
`USize`-offset contract as `writeBEAt`. -/
def writeLEAt (x : UInt256) (ba : ByteArray) (off : USize) (h : off.toNat + 32 ≤ ba.size) : ByteArray :=
  let ba1 := writeLELimbAt x.l3 ba off (by omega)
  have h1 : ba1.size = ba.size := writeLELimbAt_size x.l3 ba off (by omega)
  let ba2 := writeLELimbAt x.l2 ba1 (off + 8) (by
    rw [h1]; simpa using usize_add8_ok (by omega : 1 < 4) h)
  have h2 : ba2.size = ba.size := by
    rw [show ba2.size = ba1.size from writeLELimbAt_size x.l2 ba1 (off + 8)
      (by rw [h1]; simpa using usize_add8_ok (by omega : 1 < 4) h), h1]
  let ba3 := writeLELimbAt x.l1 ba2 (off + 16) (by
    rw [h2]; simpa using usize_add8_ok (by omega : 2 < 4) h)
  have h3 : ba3.size = ba.size := by
    rw [show ba3.size = ba2.size from writeLELimbAt_size x.l1 ba2 (off + 16)
      (by rw [h2]; simpa using usize_add8_ok (by omega : 2 < 4) h), h2]
  writeLELimbAt x.l0 ba3 (off + 24) (by
    rw [h3]; simpa using usize_add8_ok (by omega : 3 < 4) h)

/-- `writeBEAt` preserves the buffer size. -/
theorem size_writeBEAt (x : UInt256) (ba : ByteArray) (off : USize) (h : off.toNat + 32 ≤ ba.size) :
    (writeBEAt x ba off h).size = ba.size := by
  unfold writeBEAt
  simp [writeBELimbAt_size]

/-- `writeLEAt` preserves the buffer size. -/
theorem size_writeLEAt (x : UInt256) (ba : ByteArray) (off : USize) (h : off.toNat + 32 ≤ ba.size) :
    (writeLEAt x ba off h).size = ba.size := by
  unfold writeLEAt
  simp [writeLELimbAt_size]

/-! ### spec equivalence for the in-place writers

`write8At` is a chain of eight `ByteArray.set`s, so its law is proved at the
`List` level: one `set` is one byte spliced into the list (`Array.toList_set`
takes `ByteArray.set` down to `List.set`, and
`List.set_eq_take_append_cons_drop` is the splice), and the chain is folded
by `spliceFrom` below, whose law is a one-step induction.  The limb writers
and the four-limb writers are then that law four times over, plus `take` /
`drop` algebra: every rewrite is one of the same two facts — a `take` into
the middle of a splice stops after the spliced bytes, a `drop` past it lands
in the tail. -/

/-- One `ByteArray.set`, as one `List.set` on the data. -/
private theorem byteArray_set_toList (ba : ByteArray) (i : Nat) (v : UInt8)
    (h : i < ba.size) :
    (ba.set i v h).data.toList = ba.data.toList.set i v := by
  cases ba; rfl

/-- One `ByteArray.uset`, as one `List.set` on the data. -/
private theorem byteArray_uset_toList (ba : ByteArray) (i : USize) (v : UInt8)
    (h : i.toNat < ba.size) :
    (ba.uset i v h).data.toList = ba.data.toList.set i.toNat v := by
  cases ba with
  | mk data =>
    simp [ByteArray.uset, Array.uset]

/-- Under the writer's no-overflow contract, a `USize` byte index is the
corresponding `Nat` index. -/
private theorem usize_toNat_add_of_lt {off : USize} {k : Nat}
    (hk : off.toNat + k < USize.size) :
    (off + USize.ofNat k).toNat = off.toNat + k := by
  rw [USize.toNat_add, USize.toNat_ofNat']
  rw [USize.size_eq_two_pow] at hk
  have hk' : k < 2 ^ System.Platform.numBits := by omega
  rw [Nat.mod_eq_of_lt hk']
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The list-level writer `write8At` denotes: set the given bytes at
consecutive indices starting at `off`. -/
private def spliceFrom (l : List UInt8) (off : Nat) : List UInt8 → List UInt8
  | [] => l
  | b :: bs => spliceFrom (l.set off b) (off + 1) bs

/-- The general law of `write8At`, at any width: keep the first `off` bytes,
write the given bytes, leave the rest. -/
private theorem spliceFrom_eq : ∀ (bs : List UInt8) (l : List UInt8) (off : Nat),
    off + bs.length ≤ l.length →
    spliceFrom l off bs = l.take off ++ bs ++ l.drop (off + bs.length)
  | [], l, off, _ => by simp [spliceFrom]
  | b :: bs, l, off, h => by
      simp only [List.length_cons] at h
      have hoff : (l.take off).length = off := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      rw [spliceFrom,
        spliceFrom_eq bs (l.set off b) (off + 1) (by simp only [List.length_set]; omega),
        List.take_set, List.set_eq_take_append_cons_drop,
        ite_eq_left (by rw [List.length_take]; omega),
        List.take_take, Nat.min_eq_left (by omega : off ≤ off + 1),
        List.drop_take, show off + 1 - (off + 1) = 0 from by omega, List.take_zero,
        List.drop_set, ite_eq_left (by omega),
        List.length_cons, show off + (bs.length + 1) = off + 1 + bs.length from by omega]
      simp

/-- `write8At` is the splice: `off.toNat` bytes, the eight written, the rest. -/
private theorem write8At_toList (ba : ByteArray) (off : USize)
    (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (h : off.toNat + 8 ≤ ba.size)
    (h' : off.toNat + 8 < USize.size) :
    (write8At ba off b0 b1 b2 b3 b4 b5 b6 b7 h).data.toList =
      ba.data.toList.take off.toNat ++ [b0, b1, b2, b3, b4, b5, b6, b7]
        ++ ba.data.toList.drop (off.toNat + 8) := by
  have hlen : off.toNat + [b0, b1, b2, b3, b4, b5, b6, b7].length ≤ ba.data.toList.length := by
    rw [← ByteArray.size_eq_toList_length]; simpa using h
  have e : (write8At ba off b0 b1 b2 b3 b4 b5 b6 b7 h).data.toList
      = spliceFrom ba.data.toList off.toNat [b0, b1, b2, b3, b4, b5, b6, b7] := by
    unfold write8At
    simp only [usetSpan, byteArray_uset_toList]
    rw [show (off + USize.ofNat 0).toNat = off.toNat + 0 from by
          exact usize_toNat_add_of_lt (by omega : off.toNat + 0 < USize.size),
      show (off + USize.ofNat 1).toNat = off.toNat + 1 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 1 < USize.size),
      show (off + USize.ofNat 2).toNat = off.toNat + 2 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 2 < USize.size),
      show (off + USize.ofNat 3).toNat = off.toNat + 3 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 3 < USize.size),
      show (off + USize.ofNat 4).toNat = off.toNat + 4 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 4 < USize.size),
      show (off + USize.ofNat 5).toNat = off.toNat + 5 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 5 < USize.size),
      show (off + USize.ofNat 6).toNat = off.toNat + 6 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 6 < USize.size),
      show (off + USize.ofNat 7).toNat = off.toNat + 7 from by
          simpa using usize_toNat_add_of_lt (by omega : off.toNat + 7 < USize.size)]
    rfl
  rw [e, spliceFrom_eq _ _ _ hlen]
  simp

/-- A `take` into the middle of a splice takes the prefix and the spliced
bytes. -/
private theorem take_append_splice (P D B : List UInt8) (k : Nat)
    (hP : P.length + B.length = k) :
    (P ++ B ++ D).take k = P ++ B := by
  rw [List.append_assoc, List.take_append,
    List.take_of_length_le (by omega), show k - P.length = B.length from by omega,
    List.take_left' rfl]

/-- A `drop` past a splice lands in the tail. -/
private theorem drop_append_splice (P D B : List UInt8) (k j : Nat)
    (hP : P.length + B.length = k) :
    (P ++ B ++ D).drop (k + j) = D.drop j := by
  rw [List.append_assoc, List.drop_append,
    List.drop_eq_nil_of_le (by omega : P.length ≤ k + j),
    show k + j - P.length = B.length + j from by omega, List.nil_append,
    List.drop_length_add_append]

/-- Splice one 8-byte chunk into a list at an offset. -/
private def spliceLimb (l : List UInt8) (off : Nat) (B : List UInt8) : List UInt8 :=
  l.take off ++ B ++ l.drop (off + 8)

/-- Splice a list of 8-byte chunks at successive offsets. -/
private def spliceLimbs : List UInt8 → Nat → List (List UInt8) → List UInt8
  | l, _, [] => l
  | l, off, B :: Bs => spliceLimbs (spliceLimb l off B) (off + 8) Bs

/-- The law of `spliceLimbs`: the prefix, all chunks, then the tail. -/
private theorem spliceLimbs_eq : ∀ (Bs : List (List UInt8)) (l : List UInt8) (off : Nat),
    off + 8 * Bs.length ≤ l.length → (∀ B ∈ Bs, B.length = 8) →
    spliceLimbs l off Bs = l.take off ++ Bs.foldr (· ++ ·) [] ++ l.drop (off + 8 * Bs.length)
  | [], l, off, _, _ => by simp [spliceLimbs]
  | B :: Bs, l, off, h, hB => by
      have hB8 : B.length = 8 := hB B (by simp)
      have hoff : (l.take off).length = off := by
        rw [List.length_take, Nat.min_eq_left (by omega)]
      have hlimb : spliceLimb l off B = l.take off ++ B ++ l.drop (off + 8) := rfl
      have hlen_splice : (spliceLimb l off B).length = l.length := by
        rw [hlimb]
        have hlen_take : (l.take off).length = off := by
          rw [List.length_take, Nat.min_eq_left (by omega)]
        have hlen_drop : (l.drop (off + 8)).length = l.length - (off + 8) := by simp
        calc
          (l.take off ++ B ++ l.drop (off + 8)).length
              = (l.take off).length + B.length + (l.drop (off + 8)).length := by
                  rw [List.length_append, List.length_append]
          _ = off + 8 + (l.length - (off + 8)) := by rw [hlen_take, hB8, hlen_drop]
          _ = l.length := by
            have hb : 1 ≤ (B :: Bs).length := by simp
            omega
      have ih := spliceLimbs_eq Bs (spliceLimb l off B) (off + 8)
        (by
          rw [hlen_splice]
          have h' : off + 8 * (Bs.length + 1) ≤ l.length := by
            simpa [List.length_cons] using h
          omega)
        (fun B' hB' => hB B' (List.mem_cons_of_mem B hB'))
      rw [spliceLimbs, ih, hlimb,
        take_append_splice (l.take off) (l.drop (off + 8)) B (off + 8)
          (by rw [hoff, hB8]),
        drop_append_splice (l.take off) (l.drop (off + 8)) B (off + 8) (8 * Bs.length)
          (by rw [hoff, hB8]),
        List.drop_drop,
        List.length_cons, show off + 8 * (Bs.length + 1) = off + 8 + 8 * Bs.length from by omega]
      simp [List.append_assoc]

/-- A width-8 big-endian encoding is the eight shifted-out bytes, most
significant first. -/
private theorem encodeBEU_8_bytes (x : UInt64) :
    encodeBEU 8 x.toNat =
      [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
       (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, (x >>> 0).toUInt8] := by
  have e0 : (x >>> 0).toUInt8 = UInt8.ofNat (x.toNat % 256) := toUInt8_eq_ofNat_mod x
  have e1 : (x >>> 8).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 1 % 256) :=
    toUInt8_shiftRight_digit x (l := 1) (by omega)
  have e2 : (x >>> 16).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 2 % 256) :=
    toUInt8_shiftRight_digit x (l := 2) (by omega)
  have e3 : (x >>> 24).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 3 % 256) :=
    toUInt8_shiftRight_digit x (l := 3) (by omega)
  have e4 : (x >>> 32).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 4 % 256) :=
    toUInt8_shiftRight_digit x (l := 4) (by omega)
  have e5 : (x >>> 40).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 5 % 256) :=
    toUInt8_shiftRight_digit x (l := 5) (by omega)
  have e6 : (x >>> 48).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 6 % 256) :=
    toUInt8_shiftRight_digit x (l := 6) (by omega)
  have e7 : (x >>> 56).toUInt8 = UInt8.ofNat (x.toNat / 256 ^ 7 % 256) :=
    toUInt8_shiftRight_digit x (l := 7) (by omega)
  rw [show (8 : Nat) = 7 + 1 from rfl, encodeBEU_cons 7 x.toNat,
    show encodeBEU 7 x.toNat = encodeBEU (6 + 1) x.toNat from rfl, encodeBEU_cons 6 x.toNat,
    show encodeBEU 6 x.toNat = encodeBEU (5 + 1) x.toNat from rfl, encodeBEU_cons 5 x.toNat,
    show encodeBEU 5 x.toNat = encodeBEU (4 + 1) x.toNat from rfl, encodeBEU_cons 4 x.toNat,
    show encodeBEU 4 x.toNat = encodeBEU (3 + 1) x.toNat from rfl, encodeBEU_cons 3 x.toNat,
    show encodeBEU 3 x.toNat = encodeBEU (2 + 1) x.toNat from rfl, encodeBEU_cons 2 x.toNat,
    show encodeBEU 2 x.toNat = encodeBEU (1 + 1) x.toNat from rfl, encodeBEU_cons 1 x.toNat,
    show encodeBEU 1 x.toNat = encodeBEU (0 + 1) x.toNat from rfl, encodeBEU_cons 0 x.toNat,
    Nat.pow_zero, Nat.div_one, e7, e6, e5, e4, e3, e2, e1, e0]
  rfl

/-- A width-8 little-endian encoding is the same bytes, least significant
first — the big-endian one reversed. -/
private theorem encodeLEU_8_bytes (x : UInt64) :
    encodeLEU 8 x.toNat =
      [(x >>> 0).toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8,
       (x >>> 32).toUInt8, (x >>> 40).toUInt8, (x >>> 48).toUInt8, (x >>> 56).toUInt8] := by
  have h : encodeLEU 8 x.toNat = (encodeBEU 8 x.toNat).reverse := by
    simp [encodeLEU, encodeBEU, encodeBE, natsToUInt8, List.map_reverse,
      List.reverse_reverse]
  rw [h, encodeBEU_8_bytes]
  rfl

/-- `writeBELimbAt` splices the limb's big-endian eight bytes in. -/
private theorem writeBELimbAt_toList (x : UInt64) (ba : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ ba.size) (h' : off.toNat + 8 < USize.size) :
    (writeBELimbAt x ba off h).data.toList =
      ba.data.toList.take off.toNat ++ encodeBEU 8 x.toNat
        ++ ba.data.toList.drop (off.toNat + 8) := by
  unfold writeBELimbAt
  rw [write8At_toList ba off (x >>> 56).toUInt8 (x >>> 48).toUInt8
    (x >>> 40).toUInt8 (x >>> 32).toUInt8 (x >>> 24).toUInt8 (x >>> 16).toUInt8
    (x >>> 8).toUInt8 (x >>> 0).toUInt8 h h', ← encodeBEU_8_bytes x]

/-- `writeLELimbAt` splices the limb's little-endian eight bytes in. -/
private theorem writeLELimbAt_toList (x : UInt64) (ba : ByteArray) (off : USize)
    (h : off.toNat + 8 ≤ ba.size) (h' : off.toNat + 8 < USize.size) :
    (writeLELimbAt x ba off h).data.toList =
      ba.data.toList.take off.toNat ++ encodeLEU 8 x.toNat
        ++ ba.data.toList.drop (off.toNat + 8) := by
  unfold writeLELimbAt
  rw [write8At_toList ba off (x >>> 0).toUInt8 (x >>> 8).toUInt8
    (x >>> 16).toUInt8 (x >>> 24).toUInt8 (x >>> 32).toUInt8 (x >>> 40).toUInt8
    (x >>> 48).toUInt8 (x >>> 56).toUInt8 h h', ← encodeLEU_8_bytes x]

/-- The four limb writes are exactly the list-level `spliceLimbs`. -/
private theorem writeBEAt_to_spliceLimbs (x : UInt256) (ba : ByteArray) (off : USize)
    (h : off.toNat + 32 ≤ ba.size) (h' : off.toNat + 32 < USize.size) :
    (writeBEAt x ba off h).data.toList =
      spliceLimbs ba.data.toList off.toNat
        [encodeBEU 8 x.l0.toNat, encodeBEU 8 x.l1.toNat, encodeBEU 8 x.l2.toNat,
          encodeBEU 8 x.l3.toNat] := by
  have h8 : (off + 8).toNat = off.toNat + 8 := by
    simpa using usize_toNat_add_of_lt (by omega : off.toNat + 8 < USize.size)
  have h16 : (off + 16).toNat = off.toNat + 16 := by
    simpa using usize_toNat_add_of_lt (by omega : off.toNat + 16 < USize.size)
  have h24 : (off + 24).toNat = off.toNat + 24 := by
    simpa using usize_toNat_add_of_lt (by omega : off.toNat + 24 < USize.size)
  -- the `have`s in the definition are size bookkeeping, not value
  show (writeBELimbAt x.l3
      (writeBELimbAt x.l2
        (writeBELimbAt x.l1 (writeBELimbAt x.l0 ba off (by omega)) (off + 8)
          (by simp only [writeBELimbAt_size]; rw [h8]; omega))
        (off + 16) (by simp only [writeBELimbAt_size]; rw [h16]; omega))
      (off + 24) (by simp only [writeBELimbAt_size]; rw [h24]; omega)).data.toList = _
  have hw0 := writeBELimbAt_toList x.l0 ba off (by omega) (by omega)
  have hw1 := writeBELimbAt_toList x.l1 (writeBELimbAt x.l0 ba off (by omega)) (off + 8)
      (by simp only [writeBELimbAt_size]; rw [h8]; omega) (by rw [h8]; omega)
  have hw2 := writeBELimbAt_toList x.l2 (writeBELimbAt x.l1 (writeBELimbAt x.l0 ba off (by omega)) (off + 8)
      (by simp only [writeBELimbAt_size]; rw [h8]; omega)) (off + 16)
      (by simp only [writeBELimbAt_size]; rw [h16]; omega) (by rw [h16]; omega)
  have hw3 := writeBELimbAt_toList x.l3 (writeBELimbAt x.l2 (writeBELimbAt x.l1 (writeBELimbAt x.l0 ba off (by omega)) (off + 8)
      (by simp only [writeBELimbAt_size]; rw [h8]; omega)) (off + 16)
      (by simp only [writeBELimbAt_size]; rw [h16]; omega)) (off + 24)
      (by simp only [writeBELimbAt_size]; rw [h24]; omega) (by rw [h24]; omega)
  simp only [hw0, hw1, hw2, hw3, h8, h16, h24]
  change spliceLimbs ba.data.toList off.toNat
      [encodeBEU 8 x.l0.toNat, encodeBEU 8 x.l1.toNat, encodeBEU 8 x.l2.toNat,
        encodeBEU 8 x.l3.toNat] = _
  rfl

/-- Spec equivalence for `writeBEAt`: it splices the big-endian encoding into
`ba` at `off`, leaving all other bytes unchanged.  The overflow hypothesis is
the runtime invariant behind the `USize` offset: the word and the bytes it
writes fit in the machine word. -/
theorem writeBEAt_eq (x : UInt256) (ba : ByteArray) (off : USize)
    (h : off.toNat + 32 ≤ ba.size) (h' : off.toNat + 32 < USize.size) :
    (writeBEAt x ba off h).data.toList =
      ba.data.toList.take off.toNat ++ toBEBytes x ++ ba.data.toList.drop (off.toNat + 32) := by
  have hlen : off.toNat + 32 ≤ ba.data.toList.length := by
    rw [← ByteArray.size_eq_toList_length]; exact h
  have hE : ∀ y : UInt64, (encodeBEU 8 y.toNat).length = 8 :=
    fun y => length_encodeBEU 8 y.toNat
  rw [writeBEAt_to_spliceLimbs x ba off h h',
    spliceLimbs_eq _ _ _ hlen (by simp [hE])]
  simp [toBEBytes, encodeBEU_byteSize_limbs]

/-- The four limb writes are exactly the list-level `spliceLimbs`. -/
private theorem writeLEAt_to_spliceLimbs (x : UInt256) (ba : ByteArray) (off : USize)
    (h : off.toNat + 32 ≤ ba.size) (h' : off.toNat + 32 < USize.size) :
    (writeLEAt x ba off h).data.toList =
      spliceLimbs ba.data.toList off.toNat
        [encodeLEU 8 x.l3.toNat, encodeLEU 8 x.l2.toNat, encodeLEU 8 x.l1.toNat,
          encodeLEU 8 x.l0.toNat] := by
  have h8 : (off + 8).toNat = off.toNat + 8 := by
    simpa using usize_toNat_add_of_lt (by omega : off.toNat + 8 < USize.size)
  have h16 : (off + 16).toNat = off.toNat + 16 := by
    simpa using usize_toNat_add_of_lt (by omega : off.toNat + 16 < USize.size)
  have h24 : (off + 24).toNat = off.toNat + 24 := by
    simpa using usize_toNat_add_of_lt (by omega : off.toNat + 24 < USize.size)
  -- the `have`s in the definition are size bookkeeping, not value
  show (writeLELimbAt x.l0
      (writeLELimbAt x.l1
        (writeLELimbAt x.l2 (writeLELimbAt x.l3 ba off (by omega)) (off + 8)
          (by simp only [writeLELimbAt_size]; rw [h8]; omega))
        (off + 16) (by simp only [writeLELimbAt_size]; rw [h16]; omega))
      (off + 24) (by simp only [writeLELimbAt_size]; rw [h24]; omega)).data.toList = _
  have hw0 := writeLELimbAt_toList x.l3 ba off (by omega) (by omega)
  have hw1 := writeLELimbAt_toList x.l2 (writeLELimbAt x.l3 ba off (by omega)) (off + 8)
      (by simp only [writeLELimbAt_size]; rw [h8]; omega) (by rw [h8]; omega)
  have hw2 := writeLELimbAt_toList x.l1 (writeLELimbAt x.l2 (writeLELimbAt x.l3 ba off (by omega)) (off + 8)
      (by simp only [writeLELimbAt_size]; rw [h8]; omega)) (off + 16)
      (by simp only [writeLELimbAt_size]; rw [h16]; omega) (by rw [h16]; omega)
  have hw3 := writeLELimbAt_toList x.l0 (writeLELimbAt x.l1 (writeLELimbAt x.l2 (writeLELimbAt x.l3 ba off (by omega)) (off + 8)
      (by simp only [writeLELimbAt_size]; rw [h8]; omega)) (off + 16)
      (by simp only [writeLELimbAt_size]; rw [h16]; omega)) (off + 24)
      (by simp only [writeLELimbAt_size]; rw [h24]; omega) (by rw [h24]; omega)
  simp only [hw0, hw1, hw2, hw3, h8, h16, h24]
  change spliceLimbs ba.data.toList off.toNat
      [encodeLEU 8 x.l3.toNat, encodeLEU 8 x.l2.toNat, encodeLEU 8 x.l1.toNat,
        encodeLEU 8 x.l0.toNat] = _
  rfl

/-- Spec equivalence for `writeLEAt`: it splices the little-endian encoding
into `ba` at `off`, leaving all other bytes unchanged.  Same `USize`-offset
contract as `writeBEAt_eq`. -/
theorem writeLEAt_eq (x : UInt256) (ba : ByteArray) (off : USize)
    (h : off.toNat + 32 ≤ ba.size) (h' : off.toNat + 32 < USize.size) :
    (writeLEAt x ba off h).data.toList =
      ba.data.toList.take off.toNat ++ toLEBytes x ++ ba.data.toList.drop (off.toNat + 32) := by
  have hlen : off.toNat + 32 ≤ ba.data.toList.length := by
    rw [← ByteArray.size_eq_toList_length]; exact h
  have hE : ∀ y : UInt64, (encodeLEU 8 y.toNat).length = 8 :=
    fun y => length_encodeLEU 8 y.toNat
  rw [writeLEAt_to_spliceLimbs x ba off h h',
    spliceLimbs_eq _ _ _ hlen (by simp [hE])]
  simp [toLEBytes, encodeLEU_byteSize_limbs]

/-- The grown buffer is large enough for the word at `USize.ofNat acc.size`. -/
private theorem push_grow_ok (acc : ByteArray) :
    (USize.ofNat acc.size).toNat + 32 ≤ (acc ++ ByteArray.mk (Array.replicate byteSize 0)).size := by
  rw [USize.toNat_ofNat', ← USize.size_eq_two_pow, ByteArray.size_append]
  have hmod : acc.size % USize.size ≤ acc.size := Nat.mod_le _ _
  have hmk : (ByteArray.mk (Array.replicate byteSize 0)).size = 32 := by
    simp [ByteArray.size, byteSize]
  rw [hmk]; omega

/-- A buffer size below which `USize.ofNat` cannot wrap, on any platform.
`USize.size` is the honest bound but is platform-opaque, and `2 ^ 32` is
emitted as a string parsed on every call, being wider than a C `unsigned`. -/
abbrev noWrapLimit : Nat := 2147483648

theorem noWrapLimit_le_usize_size : noWrapLimit ≤ USize.size := by
  rcases System.Platform.numBits_eq with h | h <;> simp [noWrapLimit, USize.size, h]

/-- The four-limb big-endian chain, as a standalone helper.  Both `pushBE`
(the kernel-reducible spec) and `pushBEFast` (the compiled fallback) call
this, so the `@[csimp]` rewrite of `pushBE` to `pushBEFast` can never turn
`pushBEFast`'s own fallback into a self-call. -/
private def pushBELimbs (x : UInt256) (acc : ByteArray) : ByteArray :=
  pushBELimb x.l3 (pushBELimb x.l2 (pushBELimb x.l1 (pushBELimb x.l0 acc)))

/-- The four-limb little-endian chain, as a standalone helper.  Same rationale
as `pushBELimbs`. -/
private def pushLELimbs (x : UInt256) (acc : ByteArray) : ByteArray :=
  pushLELimb x.l0 (pushLELimb x.l1 (pushLELimb x.l2 (pushLELimb x.l3 acc)))

/-- Append the big-endian encoding of `x` to an existing `ByteArray`.  The
limb chain, so `decide +kernel` can evaluate encoders built on this; the
offset write is `pushBEFast`, swapped in at code generation. -/
def pushBE (x : UInt256) (acc : ByteArray) : ByteArray :=
  pushBELimbs x acc

/-- Append the little-endian encoding of `x`.  Same shape as `pushBE`. -/
def pushLE (x : UInt256) (acc : ByteArray) : ByteArray :=
  pushLELimbs x acc

/-- What `pushBE` runs as: grow by a zero word, then write into it.  A buffer
too large for the offset falls back to the limb chain via `pushBELimbs`,
not through `pushBE`, so `@[csimp]` cannot rewrite the fallback into a
self-call. -/
def pushBEFast (x : UInt256) (acc : ByteArray) : ByteArray :=
  if acc.size + 32 < noWrapLimit then
    writeBEAt x (acc ++ ByteArray.mk (Array.replicate byteSize 0)) (USize.ofNat acc.size)
      (push_grow_ok acc)
  else pushBELimbs x acc

/-- What `pushLE` runs as.  Same shape as `pushBEFast`. -/
def pushLEFast (x : UInt256) (acc : ByteArray) : ByteArray :=
  if acc.size + 32 < noWrapLimit then
    writeLEAt x (acc ++ ByteArray.mk (Array.replicate byteSize 0)) (USize.ofNat acc.size)
      (push_grow_ok acc)
  else pushLELimbs x acc

/-- Writing a word into the grown buffer leaves `acc`, then the word. -/
private theorem splice_grown (acc : ByteArray) (w : List UInt8) :
    (acc ++ ByteArray.mk (Array.replicate byteSize 0)).data.toList.take acc.size ++ w
        ++ (acc ++ ByteArray.mk (Array.replicate byteSize 0)).data.toList.drop (acc.size + 32)
      = acc.data.toList ++ w := by
  have hlen : acc.data.toList.length = acc.size := by rw [ByteArray.size_eq_toList_length]
  simp only [ByteArray.toList_data_append, Array.toList_replicate, byteSize]
  rw [List.take_append, hlen, List.take_of_length_le (by omega), Nat.sub_self,
    List.take_zero, List.append_nil, List.drop_append, hlen,
    List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
  simp

/-- `pushBE` appends the big-endian encoding. -/
theorem pushBE_eq (x : UInt256) (acc : ByteArray) :
    (pushBE x acc).data.toList = acc.data.toList ++ encodeBEU byteSize x.toNat := by
  unfold pushBE pushBELimbs
  simp only [pushBELimb_eq, List.append_assoc]
  rw [encodeBEU_byteSize_limbs x]
  simp [List.append_assoc]

/-- The offset write agrees with the limb chain, so it is what the compiler
runs: both denote the same bytes, and `ByteArray.data_inj` lifts that to the
buffers. -/
@[csimp] theorem pushBE_eq_fast : @pushBE = @pushBEFast := by
  funext x acc
  rw [pushBEFast]
  split
  case isFalse => rfl
  case isTrue h =>
    have hu := noWrapLimit_le_usize_size
    apply ByteArray.data_inj
    rw [← Array.toList_inj, pushBE_eq]
    have hoff : (USize.ofNat acc.size).toNat = acc.size :=
      USize.toNat_ofNat_of_lt' (by omega)
    rw [writeBEAt_eq x (acc ++ ByteArray.mk (Array.replicate byteSize 0)) (USize.ofNat acc.size)
        (push_grow_ok acc) (by rw [hoff]; omega), hoff, splice_grown, toBEBytes]

/-- `pushLE` appends the little-endian encoding. -/
theorem pushLE_eq (x : UInt256) (acc : ByteArray) :
    (pushLE x acc).data.toList = acc.data.toList ++ encodeLEU byteSize x.toNat := by
  unfold pushLE pushLELimbs
  simp only [pushLELimb_eq, List.append_assoc]
  rw [encodeLEU_byteSize_limbs x]
  simp [List.append_assoc]

/-- The offset write agrees with the limb chain, so it is what the compiler
runs: both denote the same bytes, and `ByteArray.data_inj` lifts that to the
buffers. -/
@[csimp] theorem pushLE_eq_fast : @pushLE = @pushLEFast := by
  funext x acc
  rw [pushLEFast]
  split
  case isFalse => rfl
  case isTrue h =>
    have hu := noWrapLimit_le_usize_size
    apply ByteArray.data_inj
    rw [← Array.toList_inj, pushLE_eq]
    have hoff : (USize.ofNat acc.size).toNat = acc.size :=
      USize.toNat_ofNat_of_lt' (by omega)
    rw [writeLEAt_eq x (acc ++ ByteArray.mk (Array.replicate byteSize 0)) (USize.ofNat acc.size)
        (push_grow_ok acc) (by rw [hoff]; omega), hoff, splice_grown, toLEBytes]

def toBEByteArrayFast (x : UInt256) : ByteArray :=
  writeBEAt x (ByteArray.mk (Array.replicate byteSize 0)) (0 : USize)
    (by
      have hmk : (ByteArray.mk (Array.replicate byteSize 0)).size = 32 := by
        simp [ByteArray.size, byteSize]
      rw [hmk]
      simp)

/-- The fast encoder's data is the width-32 encoding. -/
private theorem toBEByteArrayFast_data (x : UInt256) :
    (toBEByteArrayFast x).data.toList = encodeBEU byteSize x.toNat := by
  unfold toBEByteArrayFast
  have hoff : (0 : USize).toNat = 0 := by simp
  have hoff' : (0 : USize).toNat + 32 < USize.size := by
    rw [hoff]
    rw [USize.size_eq_two_pow]
    cases System.Platform.numBits_eq with
    | inl h => simp [h]
    | inr h => simp [h]
  rw [writeBEAt_eq x (ByteArray.mk (Array.replicate byteSize 0)) (0 : USize)
      (by
        have hmk : (ByteArray.mk (Array.replicate byteSize 0)).size = byteSize := by
          simp only [ByteArray.size, Array.size_replicate]
        rw [hmk]; simp)
      hoff', hoff]
  simp [toBEBytes, Array.toList_replicate]

/-- The swap the compiler acts on. -/
@[csimp] theorem toBEByteArray_eq_fast : @toBEByteArray = @toBEByteArrayFast := by
  funext x
  apply ByteArray.data_inj
  rw [← Array.toList_inj]
  simp only [toBEByteArray, encodeBEBytes, List.data_toByteArray, List.toList_toArray,
    toBEByteArrayFast_data]

/-- The four limbs written straight into a pre-sized zero buffer, least
significant limb first.  One allocation, then 32 unchecked `ByteArray.uset`s. -/
def toLEByteArrayFast (x : UInt256) : ByteArray :=
  writeLEAt x (ByteArray.mk (Array.replicate byteSize 0)) (0 : USize)
    (by
      have hmk : (ByteArray.mk (Array.replicate byteSize 0)).size = 32 := by
        simp [ByteArray.size, byteSize]
      rw [hmk]
      simp)

/-- The fast encoder's data is the width-32 encoding. -/
private theorem toLEByteArrayFast_data (x : UInt256) :
    (toLEByteArrayFast x).data.toList = encodeLEU byteSize x.toNat := by
  unfold toLEByteArrayFast
  have hoff : (0 : USize).toNat = 0 := by simp
  have hoff' : (0 : USize).toNat + 32 < USize.size := by
    rw [hoff]
    rw [USize.size_eq_two_pow]
    cases System.Platform.numBits_eq with
    | inl h => simp [h]
    | inr h => simp [h]
  rw [writeLEAt_eq x (ByteArray.mk (Array.replicate byteSize 0)) (0 : USize)
      (by
        have hmk : (ByteArray.mk (Array.replicate byteSize 0)).size = byteSize := by
          simp only [ByteArray.size, Array.size_replicate]
        rw [hmk]; simp)
      hoff', hoff]
  simp [toLEBytes, Array.toList_replicate]

/-- The swap the compiler acts on for the little-endian encoder. -/
@[csimp] theorem toLEByteArray_eq_fast : @toLEByteArray = @toLEByteArrayFast := by
  funext x
  apply ByteArray.data_inj
  rw [← Array.toList_inj]
  simp only [toLEByteArray, encodeLEBytes, List.data_toByteArray, List.toList_toArray,
    toLEByteArrayFast_data]

/-- **Refinement**: the `ByteArray` encoder agrees with the `List UInt8` encoder. -/
theorem toList_toBEByteArray (x : UInt256) :
    (toBEByteArray x).data.toList = toBEBytes x := by
  simp only [toBEByteArray, encodeBEBytes, toBEBytes, List.data_toByteArray,
    List.toList_toArray]

/-- **Refinement**: the `ByteArray` encoder agrees with the `List UInt8` encoder
    (little-endian). -/
theorem toList_toLEByteArray (x : UInt256) :
    (toLEByteArray x).data.toList = toLEBytes x := by
  simp only [toLEByteArray, encodeLEBytes, toLEBytes, List.data_toByteArray,
    List.toList_toArray]

/-! ### the reader, limb-direct

`ofBEByteArray` takes a buffer of any length and goes through `decodeBEBytes`,
so it builds the `Nat`.  A word read at a known offset does not have to:
`ofBEByteArrayAt` is four `beWord8At`s straight into limbs.  The bound is an
argument rather than a `!`, so the thirty-two reads are unchecked — a caller
reading a word has already established it to know the word is there. -/

/-- Read the 32-byte big-endian word at `off`, straight into limbs. -/
def ofBEByteArrayAt (ba : ByteArray) (off : Nat) (h : off + 32 ≤ ba.size) : UInt256 :=
  ⟨beWord8At ba off        (by omega),
   beWord8At ba (off + 8)  (by omega),
   beWord8At ba (off + 16) (by omega),
   beWord8At ba (off + 24) (by omega)⟩

/-- **Agreement**: the limb read denotes the windowed `Nat` read.  Four
unfoldings of the chunked loop, which under the bound takes its eight-byte
branch every time, then stops on an empty tail. -/
theorem toNat_ofBEByteArrayAt (ba : ByteArray) (off : Nat) (h : off + 32 ≤ ba.size) :
    (ofBEByteArrayAt ba off h).toNat = decodeBEBytesFrom ba off 32 := by
  rw [decodeBEBytesFrom_eq_fast]
  show _ = decodeBEFromFast.loop ba 0 off (min (off + 32) ba.size)
  rw [show min (off + 32) ba.size = off + 32 from by omega,
    decodeBEFromFast.loop, ite_eq_left (by omega), decodeBEFromFast.loop, ite_eq_left (by omega),
    decodeBEFromFast.loop, ite_eq_left (by omega), decodeBEFromFast.loop, ite_eq_left (by omega),
    decodeBEFromFast.loop, ite_eq_right (by omega), decodeBEFromFast.byteLoop, ite_eq_right (by omega),
    toNat_eq_limbs, ofBEByteArrayAt]
  simp only [beWord8At_eq, Nat.shiftLeft_eq, Nat.zero_mul, Nat.zero_add]

/-- **Refinement**: the `ByteArray` decoder agrees with the `List UInt8` decoder. -/
theorem ofBEByteArray_eq_ofBEBytes (ba : ByteArray) :
    ofBEByteArray ba = ofBEBytes ba.data.toList := rfl

/-- **Refinement**: the `ByteArray` decoder agrees with the `List UInt8` decoder
    (little-endian). -/
theorem ofLEByteArray_eq_ofLEBytes (ba : ByteArray) :
    ofLEByteArray ba = ofLEBytes ba.data.toList := rfl

@[simp] theorem size_toBEByteArray (x : UInt256) : (toBEByteArray x).size = byteSize := by
  simp only [toBEByteArray, size_encodeBEBytes]

@[simp] theorem size_toLEByteArray (x : UInt256) : (toLEByteArray x).size = byteSize := by
  simp only [toLEByteArray, size_encodeLEBytes]

/-- The value decoded from a `byteSize`-wide big-endian `ByteArray`, as a natural. -/
theorem toNat_ofBEByteArray_of_size {ba : ByteArray} (h : ba.size = byteSize) :
    (ofBEByteArray ba).toNat = decodeBEBytes ba := by
  have hlen : ba.data.toList.length = byteSize := by
    rw [← ByteArray.size_eq_toList_length]; exact h
  exact toNat_ofBEBytes_of_length hlen

/-- The value decoded from a `byteSize`-wide little-endian `ByteArray`, as a natural. -/
theorem toNat_ofLEByteArray_of_size {ba : ByteArray} (h : ba.size = byteSize) :
    (ofLEByteArray ba).toNat = decodeLEBytes ba := by
  have hlen : ba.data.toList.length = byteSize := by
    rw [← ByteArray.size_eq_toList_length]; exact h
  have hb := decodeLEU_lt ba.data.toList
  rw [hlen] at hb
  have e : 256 ^ byteSize = size := by decide
  rw [e] at hb
  show (ofNat (decodeLEU ba.data.toList)).toNat = decodeLEU ba.data.toList
  rw [toNat_ofNat, Nat.mod_eq_of_lt hb]

/-- **Roundtrip**: encoding a `UInt256` to a big-endian `ByteArray` and decoding
    is the identity. -/
theorem ofBEByteArray_toBEByteArray (x : UInt256) :
    ofBEByteArray (toBEByteArray x) = x := by
  rw [ofBEByteArray_eq_ofBEBytes, toList_toBEByteArray, ofBEBytes_toBEBytes]

/-- **Roundtrip**: encoding a `UInt256` to a little-endian `ByteArray` and decoding
    is the identity. -/
theorem ofLEByteArray_toLEByteArray (x : UInt256) :
    ofLEByteArray (toLEByteArray x) = x := by
  rw [ofLEByteArray_eq_ofLEBytes, toList_toLEByteArray, ofLEBytes_toLEBytes]

/-- **Roundtrip**: decoding a `byteSize`-wide big-endian `ByteArray` and re-encoding
    is the identity. -/
theorem toBEByteArray_ofBEByteArray {ba : ByteArray} (h : ba.size = byteSize) :
    toBEByteArray (ofBEByteArray ba) = ba := by
  show encodeBEBytes byteSize (ofBEByteArray ba).toNat = ba
  rw [toNat_ofBEByteArray_of_size h, ← h]
  exact encodeBEBytes_decodeBEBytes_size ba

/-- **Roundtrip**: decoding a `byteSize`-wide little-endian `ByteArray` and
    re-encoding is the identity. -/
theorem toLEByteArray_ofLEByteArray {ba : ByteArray} (h : ba.size = byteSize) :
    toLEByteArray (ofLEByteArray ba) = ba := by
  show encodeLEBytes byteSize (ofLEByteArray ba).toNat = ba
  rw [toNat_ofLEByteArray_of_size h, ← h]
  exact encodeLEBytes_decodeLEBytes_size ba

end UInt256

end Binary
