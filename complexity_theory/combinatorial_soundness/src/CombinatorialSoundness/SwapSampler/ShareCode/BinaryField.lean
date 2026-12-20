/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Nat.BitIndices
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.PrimitiveElement

/-!
# Binary-field arithmetic and deterministic irreducible modulus selection

This module formalizes the little-endian `GF(2^d)` arithmetic used by the swap-sampler share code
and its wire-level decoder (`CombinatorialSoundness.decodeSwapSampler`).

## Role in the argument

Each logical qubit of the swap-sampler host is encoded by a polynomial over `GF(2^d)` whose
elements are stored as `d`-bit little-endian natural-number masks. To ensure that the check
generator and the decoder agree on an exact concrete field without external advice, the reduction
deterministically selects the least monic degree-`d` irreducible binary polynomial via trial
division (`leastModulus`) and implements addition (`^^^`), multiplication (`gfTimes`), and
exponentiation (`gfPower`) directly on bit masks. Downstream modules
(`SwapSampler.ShareCode.Interpolation`, `SwapSampler.ShareCode.ReversibleCircuit`,
`SwapSampler.ShareCode.ErasureReadout`, and the host completeness/soundness proofs) rely on the
field isomorphism `gfEquiv` constructed here.

## Mathematical objects and invariants

- **Mask-to-polynomial bijection (`natToPoly`, `polyToNat`, `binaryPolyEquiv`)**: bit `i` of a
  natural number `x` represents the coefficient of `X^i` in `Polynomial (ZMod 2)`. Bitwise XOR
  corresponds to polynomial addition (`natToPoly_xor`), left shift corresponds to multiplication
  by `X^j` (`natToPoly_shiftLeft`), and every positive mask represents a monic polynomial of
  degree `x.log2` (`monic_natToPoly`, `natDegree_natToPoly`).
- **Deterministic modulus search (`polyRem`, `leastModulus`)**: for `m > 0`, polynomial long
  division modulo `natToPoly m` yields a remainder below `2^m.log2` (`natToPoly_polyRem`,
  `polyRem_lt`). For `d > 0`, a monic degree-`d` polynomial is irreducible iff no monic divisor
  of degree in `1 .. d / 2` exists. The minimal polynomial of a primitive element of
  `GaloisField 2 d` supplies an irreducible candidate (`exists_binary_irreducible`), so the
  search succeeds (`exists_leastModulus`).
- **Concrete quotient field (`GF`, `gfValue`, `gfEquiv`)**: given a certificate
  `h : leastModulus d = some m`, `GF hd h := AdjoinRoot (natToPoly m)` carries `Field`,
  `CharP ... 2`, and `Fintype` instances of cardinality `2^d` (`card_GF`). `gfValue` maps any
  mask into `GF hd h` without truncation, and `gfEquiv : Fin (2^d) ≃ GF hd h` identifies
  canonical `d`-bit masks with field elements, intertwining `^^^`, `gfTimes`, and `gfPower` with
  field addition, multiplication, and exponentiation.

## Main declarations

- `polyRem`, `leastModulus`, `gfTimes`, `gfPower`: executable bit-mask field operations matching
  `CombinatorialSoundness.decodeSwapSampler`.
- `natToPoly`, `polyToNat`, `binaryPolyEquiv`, `boundedPolyEquiv`: little-endian encoding of
  binary polynomials as natural-number bit masks.
- `exists_binary_irreducible`, `polyRem_lt`, `natToPoly_polyRem`, `polyRem_ne_zero_iff`,
  `leastModulus_spec`, `exists_leastModulus`: correctness and termination of modulus selection.
- `GF`, `gfValue`, `gfEquiv`, `card_GF`, `gfTimes_lt`, `gfValue_times`, `gfEquiv_times`,
  `gfPower_spec`, `gfEquiv_power`: quotient field structure and correctness of mask arithmetic.
-/

public section

namespace CombinatorialSoundness.SwapSampler

/-- Binary polynomial remainder of mask `x` modulo positive mask `modulus`, computed by
MSB-to-LSB long division. Bit `i` stores the coefficient of `X^i` over `ZMod 2`. -/
@[expose] def polyRem (x modulus : Nat) := ((List.range (x.log2+1)).reverse).foldl
  (fun v i ↦ if i ≥ modulus.log2 && v.testBit i then
    v ^^^ (modulus <<< (i-modulus.log2)) else v) x

-- Mask bit i is the X^i coefficient. A reducible degree-d monic polynomial has a monic factor of
-- degree at most d / 2, and every positive binary mask is monic at its highest set bit.

/-- For `d > 0`, find the least mask in `2^d .. 2^(d+1) - 1` representing an irreducible
binary polynomial of degree `d`. The trial divisors have degree `1 .. d / 2`. At `d = 0`
this test is vacuous and returns `some 1`, which is not an irreducible modulus. -/
@[expose] def leastModulus (d : Nat) :=
  let ds := List.range' 2 (2^(d/2+1)-2)
  (List.range' (2^d) (2^d)).find? fun m ↦ ds.all fun t ↦ polyRem m t != 0

/-- Bit-mask multiplication in `GF(2^d)` modulo `modulus`: schoolbook shift-and-XOR product of
`x` with the low `d` bits of `y`, followed by `polyRem`. -/
@[expose] def gfTimes (d modulus x y : Nat) := polyRem ((List.range d).foldl
  (fun acc i ↦ if y.testBit i then acc ^^^ (x <<< i) else acc) 0) modulus

/-- Repeated squaring from MSB to LSB for an associative binary operation `mul` with unit `1`,
computing `x^n` over bit masks. -/
@[expose] def gfPower (mul : Nat → Nat → Nat) (x n : Nat) := ((List.range (n.log2+1)).reverse).foldl
  (fun acc i ↦ let z := mul acc acc; if n.testBit i then mul z x else z) 1

open Polynomial

/-- Little-endian binary polynomial, with bit position equal to monomial degree. -/
@[expose] noncomputable def natToPoly (x : ℕ) : Polynomial (ZMod 2) :=
  ∑ i ∈ x.bitIndices.toFinset, X ^ i

/-- Binary mask of the nonzero coefficients; over the prime field these are exactly ones. -/
@[expose] def polyToNat (p : Polynomial (ZMod 2)) : ℕ :=
  (p.support.sort.map (2 ^ ·)).sum

/-- The degree-`i` coefficient of `natToPoly x` is `1` iff bit `i` of `x` is set. -/
theorem coeff_natToPoly (x i : ℕ) : (natToPoly x).coeff i = if x.testBit i then 1 else 0 := by
  simp [natToPoly, coeff_X_pow, Nat.mem_bitIndices]

/-- Bit `i` of `polyToNat p` is set iff the degree-`i` coefficient of `p` is nonzero. -/
theorem testBit_polyToNat (p : Polynomial (ZMod 2)) (i : ℕ) :
    (polyToNat p).testBit i = decide (p.coeff i ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [← Nat.mem_bitIndices]
  simp [polyToNat, Nat.bitIndices_sum_map_two_pow p.support.sortedLT_sort]

/-- Converting a bit mask to a binary polynomial and back recovers the original mask. -/
@[simp] theorem polyToNat_natToPoly (x : ℕ) : polyToNat (natToPoly x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_polyToNat, coeff_natToPoly]
  cases x.testBit i <;> decide

/-- Converting a binary polynomial to its bit mask and back recovers the original polynomial. -/
@[simp] theorem natToPoly_polyToNat (p : Polynomial (ZMod 2)) : natToPoly (polyToNat p) = p := by
  ext i
  rw [coeff_natToPoly, testBit_polyToNat]
  exact (by decide : ∀ a : ZMod 2, (if decide (a ≠ 0) then 1 else 0) = a) _

/-- All binary polynomials, including zero, have exactly one natural-number bit mask. -/
@[expose] noncomputable def binaryPolyEquiv : ℕ ≃ Polynomial (ZMod 2) :=
  ⟨natToPoly, polyToNat, polyToNat_natToPoly, natToPoly_polyToNat⟩

/-- The mask `0` encodes the zero polynomial. -/
@[simp] theorem natToPoly_zero : natToPoly 0 = 0 := by simp [natToPoly]

/-- The mask `1` encodes the constant polynomial `1`. -/
@[simp] theorem natToPoly_one : natToPoly 1 = 1 := by simp [natToPoly]

/-- Bitwise XOR of masks corresponds to polynomial addition over `ZMod 2`. -/
theorem natToPoly_xor (x y : ℕ) : natToPoly (x ^^^ y) = natToPoly x + natToPoly y := by
  ext i
  simp only [coeff_add, coeff_natToPoly, Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

/-- Left shifting a mask by `j` corresponds to multiplying its polynomial by `X^j`. -/
theorem natToPoly_shiftLeft (x j : ℕ) : natToPoly (x <<< j) = natToPoly x * X ^ j := by
  ext i
  simp only [coeff_mul_X_pow', coeff_natToPoly, Nat.testBit_shiftLeft]
  by_cases h : j ≤ i <;> simp [h]

/-- For every positive mask `x`, the degree of `natToPoly x` equals the position `x.log2` of its
highest set bit. -/
theorem natDegree_natToPoly {x : ℕ} (hx : 0 < x) : (natToPoly x).natDegree = x.log2 := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_natToPoly, Nat.testBit_lt_two_pow ((Nat.log2_lt hx.ne').mp hi)]
  · apply le_natDegree_of_ne_zero
    simp [coeff_natToPoly, Nat.testBit_log2 hx.ne']

/-- Every positive mask encodes a monic polynomial over `ZMod 2` because the only nonzero scalar is
`1`. -/
theorem monic_natToPoly {x : ℕ} (hx : 0 < x) : (natToPoly x).Monic := by
  rw [Monic, ← coeff_natDegree, natDegree_natToPoly hx, coeff_natToPoly, Nat.testBit_log2 hx.ne']
  rfl

/-- A mask `x` encodes a monic polynomial of degree `d` iff `x` lies in `2^d .. 2^(d+1) - 1`. -/
theorem monic_natDegree_iff_mask (x d : ℕ) :
    (natToPoly x).Monic ∧ (natToPoly x).natDegree = d ↔ 2 ^ d ≤ x ∧ x < 2 ^ (d + 1) := by
  obtain rfl | hx := Nat.eq_zero_or_pos x
  · simp
  · simp [monic_natToPoly hx, natDegree_natToPoly hx, Nat.log2_eq_iff hx.ne']

/-- A mask `x` encodes a polynomial of degree strictly below `k` iff `x < 2^k`. -/
theorem degree_natToPoly_lt_iff (x k : ℕ) : (natToPoly x).degree < k ↔ x < 2 ^ k := by
  obtain rfl | hx := Nat.eq_zero_or_pos x
  · simp
  · rw [degree_eq_natDegree (monic_natToPoly hx).ne_zero, Nat.cast_lt,
      natDegree_natToPoly hx, Nat.log2_lt hx.ne']

/-- Exactly the `k`-bit masks represent binary polynomials of degree strictly below `k`. -/
@[expose] noncomputable def boundedPolyEquiv (k : ℕ) :
    Fin (2 ^ k) ≃ {p : Polynomial (ZMod 2) // p.degree < k} where
  toFun x := ⟨natToPoly x, (degree_natToPoly_lt_iff _ _).mpr x.isLt⟩
  invFun p := ⟨polyToNat p, (degree_natToPoly_lt_iff _ _).mp (by simpa using p.property)⟩
  left_inv x := Fin.ext (polyToNat_natToPoly _)
  right_inv p := Subtype.ext (natToPoly_polyToNat _)

/-- For every positive degree `d`, there exists a monic irreducible degree-`d` polynomial over
`ZMod 2`, obtained as the minimal polynomial of a primitive element of `GaloisField 2 d`. -/
theorem exists_binary_irreducible (d : ℕ) (hd : 0 < d) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ p.natDegree = d ∧ Irreducible p := by
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a, ha⟩ := Field.exists_primitive_element (ZMod 2) (GaloisField 2 d)
  have hi := Algebra.IsIntegral.isIntegral (R := ZMod 2) a
  refine ⟨minpoly (ZMod 2) a, minpoly.monic hi, ?_, minpoly.irreducible hi⟩
  rw [← IntermediateField.adjoin.finrank hi, ha, IntermediateField.finrank_top',
    GaloisField.finrank 2 hd.ne']

-- Single elimination step of binary polynomial long division at bit position `i`.
private def remStep (m v i : ℕ) : ℕ :=
  if i ≥ m.log2 && v.testBit i then v ^^^ (m <<< (i - m.log2)) else v

-- Each elimination step lowers the upper bit bound by one while `i ≥ m.log2`.
private theorem remStep_bound {m v i : ℕ} (hm : 0 < m)
    (hv : v < 2 ^ max (i + 1) m.log2) : remStep m v i < 2 ^ max i m.log2 := by
  by_cases hi : m.log2 ≤ i
  · rw [max_eq_left (by omega)] at hv
    rw [max_eq_left hi]
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_cases h : i = j
    · subst j
      unfold remStep
      have he : i - (i - m.log2) = m.log2 := by omega
      cases hb : v.testBit i <;> simp [hi, hb, he, Nat.testBit_log2 hm.ne']
    · have h₁ := Nat.testBit_lt_two_pow (hv.trans_le
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i + 1 ≤ j)))
      have h₂ : m.testBit (j - (i - m.log2)) = false :=
        Nat.testBit_lt_two_pow ((Nat.log2_lt hm.ne').mp (by omega))
      simp only [remStep]
      split <;> simp [Nat.testBit_xor, Nat.testBit_shiftLeft, h₁, h₂]
  · simpa [remStep, hi, max_eq_right (by omega : i ≤ m.log2),
      max_eq_right (by omega : i + 1 ≤ m.log2)] using hv

-- Subtracting a shifted multiple of `m` leaves the polynomial remainder modulo `natToPoly m`
-- unchanged.
private theorem remStep_mod {m : ℕ} (hm : 0 < m) (v i : ℕ) :
    (natToPoly (remStep m v i)) %ₘ natToPoly m = (natToPoly v) %ₘ natToPoly m := by
  unfold remStep
  split
  · rw [natToPoly_xor, natToPoly_shiftLeft]
    apply modByMonic_eq_of_dvd_sub
    · exact monic_natToPoly hm
    · simp
  · rfl

-- Loop invariant for `polyRem`: descending from bit `n - 1` down to `0` reduces any `v` below
-- `2 ^ max n m.log2` to a congruent mask strictly below `2 ^ m.log2`.
private theorem remLoop_spec {m : ℕ} (hm : 0 < m) (n v : ℕ) (hv : v < 2 ^ max n m.log2) :
    let r := (List.range n).reverse.foldl (remStep m) v
    r < 2 ^ m.log2 ∧ natToPoly r %ₘ natToPoly m = natToPoly v %ₘ natToPoly m := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    rw [List.range_succ, List.reverse_append]
    change _ ∧ _
    exact (ih _ (remStep_bound hm hv)).imp_right fun h ↦ h.trans (remStep_mod hm v n)

/-- The remainder returned by `polyRem x m` fits strictly below `2 ^ m.log2`. -/
theorem polyRem_lt (x : ℕ) {m : ℕ} (hm : 0 < m) : polyRem x m < 2 ^ m.log2 :=
  (remLoop_spec hm _ x (Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))).1

/-- `polyRem x m` computes the exact Euclidean remainder of `natToPoly x` modulo `natToPoly m`. -/
theorem natToPoly_polyRem (x : ℕ) {m : ℕ} (hm : 0 < m) :
    natToPoly (polyRem x m) = natToPoly x % natToPoly m := by
  have h := (remLoop_spec hm _ x (Nat.lt_log2_self.trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))).2
  change natToPoly (polyRem x m) %ₘ natToPoly m = _ at h
  have hr := (degree_natToPoly_lt_iff _ _).mpr (polyRem_lt x hm)
  rw [← natDegree_natToPoly hm, ← degree_eq_natDegree (monic_natToPoly hm).ne_zero] at hr
  rwa [(modByMonic_eq_self_iff (monic_natToPoly hm)).mpr hr,
    modByMonic_eq_mod _ (monic_natToPoly hm)] at h

-- The trial-divisor list `2 .. 2^(d/2 + 1) - 1` enumerates exactly the monic polynomials of
-- degree in `1 .. d / 2`.
private theorem mem_divisor_masks (t d : ℕ) :
    t ∈ List.range' 2 (2 ^ (d / 2 + 1) - 2) ↔
      (natToPoly t).Monic ∧ (natToPoly t).natDegree ∈ Finset.Ioc 0 (d / 2) := by
  have h := Nat.one_lt_two_pow' (d / 2)
  rw [List.mem_range'_1, Finset.mem_Ioc]
  obtain rfl | ht := Nat.eq_zero_or_pos t
  · simp
  rw [natDegree_natToPoly ht, and_iff_right (monic_natToPoly ht)]
  have h₁ := Nat.le_log2 (k := 1) ht.ne'
  have h₂ := Nat.log2_lt (k := d / 2 + 1) ht.ne'
  simp only [pow_one] at h₁
  omega

-- The candidate list `2^d .. 2^(d+1) - 1` enumerates all monic degree-`d` polynomial masks.
private theorem mem_candidate_masks (m d : ℕ) :
    m ∈ List.range' (2 ^ d) (2 ^ d) ↔ 2 ^ d ≤ m ∧ m < 2 ^ (d + 1) := by
  rw [List.mem_range'_1, pow_succ, Nat.mul_two]

/-- A remainder `polyRem x m` is nonzero iff `natToPoly m` does not divide `natToPoly x`. -/
theorem polyRem_ne_zero_iff (x : ℕ) {m : ℕ} (hm : 0 < m) :
    polyRem x m ≠ 0 ↔ ¬ natToPoly m ∣ natToPoly x := by
  rw [← EuclideanDomain.mod_eq_zero, ← natToPoly_polyRem x hm]
  exact not_congr (binaryPolyEquiv.injective.eq_iff (b := 0)).symm

-- For a monic candidate of positive degree `d`, surviving trial division up to degree `d / 2`
-- is equivalent to irreducibility of `natToPoly m`.
private theorem divisor_test_iff {d m : ℕ} (hd : 0 < d)
    (hm : 2 ^ d ≤ m ∧ m < 2 ^ (d + 1)) :
    ((List.range' 2 (2 ^ (d / 2 + 1) - 2)).all fun t ↦ polyRem m t != 0) = true ↔
      Irreducible (natToPoly m) := by
  obtain ⟨hm₀,hm₁⟩ := (monic_natDegree_iff_mask m d).mpr hm
  have h1 : natToPoly m ≠ 1 := fun e ↦ by simp [e] at hm₁; omega
  rw [hm₀.irreducible_iff_lt_natDegree_lt h1, hm₁, List.all_eq_true]
  constructor
  · intro h p hp hn
    obtain ⟨t, rfl⟩ := binaryPolyEquiv.surjective p
    change (natToPoly t).Monic at hp
    change (natToPoly t).natDegree ∈ _ at hn
    have ht := (mem_divisor_masks t d).mpr ⟨hp, hn⟩
    have hpos := (List.mem_range'_1.mp ht).1
    apply (polyRem_ne_zero_iff m (by omega : 0 < t)).mp
    simpa using h t ht
  · intro h t ht
    have hpos := (List.mem_range'_1.mp ht).1
    obtain ⟨hmo, hde⟩ := (mem_divisor_masks t d).mp ht
    simpa using (polyRem_ne_zero_iff m (by omega : 0 < t)).mpr (h _ hmo hde)

/-- For `d > 0`, any result of `leastModulus d` lies in `2^d .. 2^(d+1) - 1` and encodes an
irreducible polynomial over `ZMod 2`. -/
theorem leastModulus_spec {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m) :
    2 ^ d ≤ m ∧ m < 2 ^ (d + 1) ∧ Irreducible (natToPoly m) := by
  unfold leastModulus at h
  have ht := List.find?_some h
  have hm := (mem_candidate_masks m d).mp (List.mem_of_find?_eq_some h)
  exact ⟨hm.1, hm.2, (divisor_test_iff hd hm).mp ht⟩

/-- For every positive degree `d`, `leastModulus d` succeeds with a degree-`d` monic irreducible
modulus mask. -/
theorem exists_leastModulus (d : ℕ) (hd : 0 < d) :
    ∃ m, leastModulus d = some m ∧ 2 ^ d ≤ m ∧ m < 2 ^ (d + 1) ∧
      Irreducible (natToPoly m) := by
  obtain ⟨p, hp, hn, hi⟩ := exists_binary_irreducible d hd
  obtain ⟨m, rfl⟩ := binaryPolyEquiv.surjective p
  have hm := (monic_natDegree_iff_mask m d).mp ⟨hp, hn⟩
  have h : (leastModulus d).isSome := List.find?_isSome.mpr
    ⟨m, (mem_candidate_masks m d).mpr hm, (divisor_test_iff hd hm).mpr hi⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h
  exact ⟨r, hr, leastModulus_spec hd hr⟩

/-- The selected quotient field `ZMod 2[X] / (natToPoly m)`, indexed by the certificate that
supplies its irreducibility and field structure. -/
@[expose] def GF {d m : ℕ} (_hd : 0 < d) (_h : leastModulus d = some m) : Type :=
  AdjoinRoot (natToPoly m)

/-- Field structure on `GF hd h`, induced by the irreducibility of `natToPoly m`. -/
noncomputable instance {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m) :
    Field (GF hd h) :=
  letI : Fact (Irreducible (natToPoly m)) := ⟨(leastModulus_spec hd h).2.2⟩
  AdjoinRoot.instField

/-- `GF hd h` has characteristic `2`, inherited from the base field `ZMod 2`. -/
instance {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m) : CharP (GF hd h) 2 := by
  let : Fact (Irreducible (natToPoly m)) := ⟨(leastModulus_spec hd h).2.2⟩
  exact Algebra.charP_iff (ZMod 2) (AdjoinRoot (natToPoly m)) 2 |>.mp inferInstance

section FieldArithmetic

variable {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m)

include hd h

/-- The polynomial selected by `leastModulus d = some m` is monic of exact degree `d`. -/
theorem leastModulus_monic_degree :
    (natToPoly m).Monic ∧ (natToPoly m).natDegree = d :=
  (monic_natDegree_iff_mask m d).mpr ⟨(leastModulus_spec hd h).1, (leastModulus_spec hd h).2.1⟩

private theorem selected_pos : 0 < m := (Nat.two_pow_pos d).trans_le (leastModulus_spec hd h).1

private theorem selected_log2 : m.log2 = d :=
  (natDegree_natToPoly (selected_pos hd h)).symm.trans (leastModulus_monic_degree hd h).2

/-- Quotient interpretation of an arbitrary mask, without truncating its high bits. -/
@[expose] noncomputable def gfValue (x : ℕ) : GF hd h := AdjoinRoot.mk (natToPoly m) (natToPoly x)

/-- Mask `0` maps to the additive identity `0` in `GF hd h`. -/
@[simp] theorem gfValue_zero : gfValue hd h 0 = 0 := by
  change AdjoinRoot.mk _ _ = 0
  simp
  rfl

/-- Mask `1` maps to the multiplicative identity `1` in `GF hd h`. -/
@[simp] theorem gfValue_one : gfValue hd h 1 = 1 := by
  change AdjoinRoot.mk _ _ = 1
  simp
  rfl

/-- Bitwise XOR of arbitrary masks maps to addition in `GF hd h`. -/
theorem gfValue_xor (x y : ℕ) : gfValue hd h (x ^^^ y) = gfValue hd h x + gfValue hd h y := by
  exact (congrArg (AdjoinRoot.mk _) (natToPoly_xor x y)).trans (map_add _ _ _)

/-- The selected modulus polynomial has `WithBot ℕ`-valued degree `d`. -/
theorem leastModulus_degree : (natToPoly m).degree = d := by
  rw [degree_eq_natDegree (leastModulus_monic_degree hd h).1.ne_zero,
    (leastModulus_monic_degree hd h).2]

/-- Every residue in `GF hd h` has a unique canonical representative strictly below `2^d`, giving
a bijection between `Fin (2^d)` and `GF hd h`. -/
@[expose] noncomputable def gfEquiv : Fin (2 ^ d) ≃ GF hd h := by
  let pm := natToPoly m
  have hm := (leastModulus_monic_degree hd h).1
  let toPoly := AdjoinRoot.modByMonicHom hm
  let rep (x : AdjoinRoot pm) : {p : Polynomial (ZMod 2) // p.degree < d} := ⟨toPoly x, by
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
    rw [← leastModulus_degree hd h]
    exact degree_modByMonic_lt _ hm⟩
  refine (boundedPolyEquiv d).trans
    { toFun := fun p ↦ AdjoinRoot.mk pm p.val, invFun := rep, left_inv := ?_, right_inv := ?_ }
  · intro p
    apply Subtype.ext
    apply (modByMonic_eq_self_iff hm).mpr
    rw [leastModulus_degree hd h]
    exact p.property
  · exact AdjoinRoot.mk_leftInverse hm

/-- Unfolding lemma: `gfEquiv` acts on a canonical `d`-bit mask as `gfValue`. -/
theorem gfEquiv_apply (x : Fin (2 ^ d)) : gfEquiv hd h x = gfValue hd h x := rfl

/-- Finite enumeration of `GF hd h` transported along `gfEquiv`. -/
noncomputable instance : Fintype (GF hd h) := Fintype.ofEquiv _ (gfEquiv hd h)

/-- The concrete quotient field `GF hd h` has cardinality `2^d`. -/
theorem card_GF : Fintype.card (GF hd h) = 2 ^ d := by
  rw [← Fintype.card_congr (gfEquiv hd h), Fintype.card_fin]

/-- Canonical mask `0` corresponds to `0 : GF hd h`. -/
@[simp] theorem gfEquiv_zero : gfEquiv hd h 0 = 0 := gfValue_zero hd h

/-- Canonical mask `1` corresponds to `1 : GF hd h`. -/
@[simp] theorem gfEquiv_one : gfEquiv hd h 1 = 1 := by
  rw [gfEquiv_apply, Fin.val_one']
  simp [Nat.mod_eq_of_lt (Nat.one_lt_two_pow hd.ne')]

/-- Bitwise XOR on canonical `d`-bit masks corresponds to addition in `GF hd h`. -/
theorem gfEquiv_xor (x y : Fin (2 ^ d)) :
    gfEquiv hd h ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩ =
      gfEquiv hd h x + gfEquiv hd h y := gfValue_xor hd h x y

-- Shift-and-XOR accumulator invariant: folding the lowest `n` bits of `y` adds `x` times the
-- degree-`< n` truncation of `natToPoly y`.
omit hd h in
private theorem product_loop (x y n a : ℕ) :
    natToPoly ((List.range n).foldl
      (fun z i ↦ if y.testBit i then z ^^^ (x <<< i) else z) a) =
      natToPoly a + natToPoly x *
        ∑ i ∈ Finset.range n, C ((natToPoly y).coeff i) * X ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil, mul_add]
    rw [coeff_natToPoly y n]
    cases y.testBit n <;> simp [ih, natToPoly_xor, natToPoly_shiftLeft, add_assoc]

/-- The result of `gfTimes d m x y` is always a canonical `d`-bit mask strictly below `2^d`. -/
theorem gfTimes_lt (x y : ℕ) : gfTimes d m x y < 2 ^ d := by
  exact (polyRem_lt _ (selected_pos hd h)).trans_eq (congrArg (2 ^ ·) (selected_log2 hd h))

/-- When the multiplier `y` fits in `d` bits, `gfTimes d m x y` computes the exact field product
of `gfValue hd h x` and `gfValue hd h y`. -/
theorem gfValue_times (x : ℕ) {y : ℕ} (hy : y < 2 ^ d) :
    gfValue hd h (gfTimes d m x y) = gfValue hd h x * gfValue hd h y := by
  have hdeg : (natToPoly y).natDegree < d := by
    obtain rfl | hy₀ := Nat.eq_zero_or_pos y
    · simpa using hd
    rwa [natDegree_natToPoly hy₀, Nat.log2_lt hy₀.ne']
  change AdjoinRoot.mk _ _ = AdjoinRoot.mk _ _ * AdjoinRoot.mk _ _
  rw [gfTimes, natToPoly_polyRem _ (selected_pos hd h), product_loop,
    ← (natToPoly y).as_sum_range_C_mul_X_pow' hdeg, natToPoly_zero, zero_add,
    ← modByMonic_eq_mod _ (leastModulus_monic_degree hd h).1]
  exact (AdjoinRoot.mk_leftInverse (leastModulus_monic_degree hd h).1
    (AdjoinRoot.mk _ _)).trans (map_mul _ _ _)

/-- `gfTimes d m` intertwines `gfEquiv` with multiplication in `GF hd h`. -/
theorem gfEquiv_times (x y : Fin (2 ^ d)) :
    gfEquiv hd h ⟨gfTimes d m x y, gfTimes_lt hd h _ _⟩ = gfEquiv hd h x * gfEquiv hd h y :=
  gfValue_times hd h x y.isLt

-- Binary-exponentiation loop invariant: processing the low `i` bits of `n` from MSB to LSB turns
-- `x^(n / 2^i)` into `x^n` while staying inside canonical `d`-bit masks.
private theorem power_loop (x n : ℕ) (hx : x < 2 ^ d) (i a : ℕ)
    (ha : a < 2 ^ d) (he : gfValue hd h a = gfValue hd h x ^ (n / 2 ^ i)) :
    let mul := gfTimes d m
    let r := (List.range i).reverse.foldl
      (fun z j ↦ let sq := mul z z; if n.testBit j then mul sq x else sq) a
    r < 2 ^ d ∧ gfValue hd h r = gfValue hd h x ^ n := by
  induction i generalizing a with
  | zero => simpa using And.intro ha he
  | succ i ih =>
    rw [List.range_succ, List.reverse_append]
    apply ih
    · dsimp only
      split <;> apply gfTimes_lt hd h
    · have hdiv : n / 2 ^ (i + 1) = n / 2 ^ i / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
      simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      split
      · rename_i hb
        rw [gfValue_times hd h _ hx, gfValue_times hd h _ ha, he, ← pow_add, ← pow_succ, hdiv]
        congr 1
        omega
      · rename_i hb
        rw [gfValue_times hd h _ ha, he, ← pow_add, hdiv]
        congr 1
        omega

/-- For any canonical `d`-bit base `x` and exponent `n`, `gfPower (gfTimes d m) x n` stays below
`2^d` and represents `(gfValue hd h x)^n`. -/
theorem gfPower_spec {x : ℕ} (hx : x < 2 ^ d) (n : ℕ) :
    gfPower (gfTimes d m) x n < 2 ^ d ∧
      gfValue hd h (gfPower (gfTimes d m) x n) = gfValue hd h x ^ n :=
  power_loop hd h x n hx _ 1 (Nat.one_lt_two_pow hd.ne') (by
    simp [Nat.div_eq_of_lt (Nat.lt_log2_self (n := n))])

/-- `gfPower (gfTimes d m)` intertwines `gfEquiv` with exponentiation in `GF hd h`. -/
theorem gfEquiv_power (x : Fin (2 ^ d)) (n : ℕ) :
    gfEquiv hd h ⟨gfPower (gfTimes d m) x n, (gfPower_spec hd h x.isLt n).1⟩ =
      gfEquiv hd h x ^ n := (gfPower_spec hd h x.isLt n).2

end FieldArithmetic

end CombinatorialSoundness.SwapSampler
