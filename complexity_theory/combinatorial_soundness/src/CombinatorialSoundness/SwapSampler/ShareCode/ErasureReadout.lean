/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.ShareCode.ReversibleCircuit
import Mathlib.Tactic.FinCases

/-!
# Shamir-style binary-field share encoding and erasure readout decoupling

This module formalizes the polynomial erasure code used to encode each logical qubit across `L`
field-valued shares over `GF(2^d)` and proves that the reversible wire permutation
`decodeLanesPerm` decouples the secret bit `z` from a common environment coordinate `u` across
both retained and omitted shares (`decodeLanesPerm_decouples`).

## Role in the argument

In `SwapSampler.Host.Completeness`, a logical basis bit `z` is encoded by varying the higher
coefficients of a polynomial of degree at most `(L - 1) / 2` with constant term `z`. This gives
`2^(d * ((L - 1) / 2))` codewords with equal amplitude. For an active readout the selector
chooses exactly `L - L / 4` lanes per operand and each requested share must be uniquely
located. The check applies `decodeLanesPerm` to those wires and tests the input projector on
the first decoded bit of each operand. With the environment reindexed by `targetEquiv`,
`decodeLanesPerm_decouples` shows that:

1. every omitted share depends only on the environment coordinate `u`, independent of `z`;
2. on the retained register `first :: rest`, `decodeLanesPerm` writes `z` onto `first`, writes the
   `z`-independent string `environmentBit u` onto `rest`, and leaves every external wire untouched.

This decoupling allows the honest encoded ground state to factor across the readout projector as
the logical state tensored with a shared environment state, establishing exact zero energy.

## Mathematical objects and invariants

- **Readout mask (`ErasureMask`)**: records a duplicate-free list `kept` of `L - L / 4` lane
  indices in `0 .. L - 1`. Shifting by `+1` yields the nonzero evaluation points `mask.points` in
  `1 .. L`, with complement `mask.omitted` of length `L / 4`. For `4 ≤ L` this is at most
  `(L - 1) / 2`, so every omitted point occurs in `decoderTargets L mask.points` after the
  initial zero (`omitted_mem_target`).
- **Share code (`codePolynomial`, `symbolBits`, `encodeCodeword`)**: places `z` in the constant
  coefficient and `c : Fin ((L - 1) / 2) → Fin (2^d)` in degrees `1 .. (L - 1) / 2`, then
  evaluates at `1 .. L` and expands each `GF hd h` symbol into `d` little-endian bits.
- **Environment reindexing (`targetValues`, `targetEquiv`)**: because `decoderTargets L mask.points`
  has `(L - 1) / 2 + 1` distinct `d`-bit points starting with `0`, fixing the constant term `z`
  makes the map from higher coefficients `c` to the `(L - 1) / 2` non-zero target evaluations a
  bijection (`targetValues_injective`, `targetEquiv`). Every omitted lane is one of these targets
  (`encodeCodeword_omitted`).
- **Bit-level linear decoding (`expandEquiv`, `evalBitsMap`, `decodeLanesPerm_on_polynomial`)**:
  expands symbol vectors via the `ZMod 2`-linear isomorphism `expandEquiv` and verifies that
  `evalPacked` computes the exact binary matrix of interpolation-then-evaluation
  (`evalPacked_basis`). Combining `shearFold_exact` (which zeroes every residual tail wire on
  codewords) with `synthPerm_exact` (which inverts `targets → pivots` on the pivot register) yields
  `decodeLanesPerm_on_polynomial`, `decodeLanesPerm_codeword`, and `decodeLanesPerm_decouples`.

## Main declarations

- `ErasureMask`, `ErasureMask.points`, `ErasureMask.omitted`, `ErasureMask.targetNode`,
  `ErasureMask.keptLane`, and their cardinality/membership lemmas (`ordered_perm`,
  `omitted_length`, `target_length`, `target_nodup`, `target_range`, `omitted_mem_target`).
- `codePolynomial`, `symbolBits`, `encodeCodeword`, `targetValues`, `targetEquiv`,
  `targetEquiv_decode_eval`, `encodeCodeword_omitted`: polynomial share encoding and bijective
  environment reindexing.
- `expandSymbols`, `expandHom`, `expandEquiv`, `evalNodes`, `HoldsSymbols`, `HoldsCodeword`,
  `environmentBit`, `environmentBit_target`, `environmentBit_residual`: bit-register layout and
  decoded environment bit pattern.
- `decodeLanesPerm_on_polynomial`, `decodeLanesPerm_codeword`, `decodeLanesPerm_decouples`:
  exact codeword decoding and secret/environment decoupling theorem.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Polynomial

/-- A legal readout mask for `L` share lanes, recording the `L - L / 4` retained lane indices in
the order used to lay out their wires. -/
structure ErasureMask (L : ℕ) where
  /-- Distinct lane indices retained by the local host site, in wire-layout order. -/
  kept : List ℕ
  /-- No lane index appears twice in `kept`. -/
  nodup : kept.Nodup
  /-- Exactly `L - L / 4` lanes are retained; the mask omits exactly `L / 4`. -/
  size_eq : kept.length = L - L / 4
  /-- Every retained lane index lies strictly below `L`. -/
  lt_lanes : ∀ i ∈ kept, i < L

variable {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m)
variable {L : ℕ} (mask : ErasureMask L)

/-- Retained lane numbers shifted by `+1` to the nonzero evaluation domain `1 .. L`. -/
@[expose] def ErasureMask.points := mask.kept.map (· + 1)

/-- The `L / 4` omitted evaluation points in `1 .. L`, listed in increasing order. -/
@[expose] def ErasureMask.omitted := (List.range' 1 L).filter fun j ↦ !mask.points.contains j

/-- Every retained evaluation point lies in the nonzero lane domain `1 .. L`. -/
theorem ErasureMask.points_range {i : ℕ} (hi : i ∈ mask.points) : i ∈ List.range' 1 L := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  have := mask.lt_lanes j hj
  rw [List.mem_range'_1]
  omega

/-- Concatenating `mask.omitted` and `mask.points` is a permutation of `1 .. L`. -/
theorem ErasureMask.ordered_perm : (mask.omitted ++ mask.points).Perm (List.range' 1 L) := by
  have ho : mask.omitted.Nodup := (List.nodup_range' (s := 1) (n := L) 1).filter _
  have hp : mask.points.Nodup := mask.nodup.map Nat.succ_injective
  have hdis : mask.omitted.Disjoint mask.points := by
    intro i hi
    simpa [ErasureMask.omitted] using (List.mem_filter.mp hi).2
  apply (List.perm_ext_iff_of_nodup (List.nodup_append'.mpr ⟨ho, hp, hdis⟩)
    (List.nodup_range' 1)).mpr
  intro i
  by_cases hi : i ∈ mask.points
  · simp [hi, mask.points_range hi]
  · simp [ErasureMask.omitted, hi]

/-- Exactly `L / 4` evaluation points are omitted by a legal `ErasureMask L`. -/
theorem ErasureMask.omitted_length : mask.omitted.length = L / 4 := by
  have hh := mask.ordered_perm.length_eq
  simp [ErasureMask.points, mask.size_eq] at hh
  omega

/-- The non-secret tail of `decoderTargets L mask.points` has exact length `(L - 1) / 2`. -/
theorem ErasureMask.target_length : (decoderTargets L mask.points).tail.length = (L - 1) / 2 := by
  have hh := mask.ordered_perm.length_eq
  change (List.take _ (mask.omitted ++ mask.points)).length = _
  rw [List.length_take, hh, List.length_range']
  omega

/-- The canonical decoder target list `decoderTargets L mask.points` has no duplicate points. -/
theorem ErasureMask.target_nodup : (decoderTargets L mask.points).Nodup := by
  have hn := mask.ordered_perm.nodup_iff.mpr (List.nodup_range' 1)
  apply List.nodup_cons.mpr
  refine ⟨fun hz ↦ ?_, hn.sublist (List.take_sublist ..)⟩
  have hm := mask.ordered_perm.mem_iff.mp (List.take_subset _ _ hz)
  simp [List.mem_range'_1] at hm

/-- Every point in `decoderTargets L mask.points` lies in `0 .. L`. -/
theorem ErasureMask.target_range {j : ℕ} (hj : j ∈ decoderTargets L mask.points) : j ≤ L := by
  rcases List.mem_cons.mp hj with rfl | ht
  · omega
  · have hh := List.mem_range'_1.mp (mask.ordered_perm.mem_iff.mp (List.take_subset _ _ ht))
    omega

/-- Because at most `L / 4 ≤ (L - 1) / 2` points are omitted, every omitted lane's shifted label
`w + 1` appears in the environment tail of `decoderTargets L mask.points`. -/
theorem ErasureMask.omitted_mem_target {w : Fin L} (hw : w.val ∉ mask.kept) :
    w.val + 1 ∈ (decoderTargets L mask.points).tail := by
  have hmem : w.val + 1 ∈ mask.omitted := by
    simp [ErasureMask.omitted, ErasureMask.points, List.mem_range'_1, w.isLt, hw, Nat.add_comm]
  change _ ∈ List.take _ (mask.omitted ++ mask.points)
  rw [List.take_append, List.take_of_length_le (by rw [mask.omitted_length]; omega)]
  exact List.mem_append_left _ hmem

/-- Share polynomial with logical bit `z` in its constant coefficient and unrestricted higher
coefficients `c` in degrees `1 .. k`. -/
@[expose] noncomputable def codePolynomial {d m : ℕ} (hd : 0 < d) (h : leastModulus d = some m)
    {k : ℕ} (z : Fin 2) (c : Fin k → Fin (2 ^ d)) : Polynomial (GF hd h) :=
  C (gfValue hd h z) + ∑ j : Fin k, monomial (j.val + 1) (gfEquiv hd h (c j))

/-- The degree-`(j + 1)` coefficient of `codePolynomial hd h z c` is `gfEquiv hd h (c j)`. -/
theorem codePolynomial_coeff_succ {k : ℕ} (z : Fin 2) (c : Fin k → Fin (2 ^ d)) (j : Fin k) :
    (codePolynomial hd h z c).coeff (j.val + 1) = gfEquiv hd h (c j) := by
  simp [codePolynomial, coeff_monomial, Finsupp.single_apply, Fin.val_inj]

/-- Evaluating `codePolynomial hd h z c` at `0` recovers the logical bit `gfValue hd h z`. -/
theorem codePolynomial_zero {k : ℕ} (z : Fin 2) (c : Fin k → Fin (2 ^ d)) :
    (codePolynomial hd h z c).eval 0 = gfValue hd h z := by
  simp [codePolynomial, eval_finsetSum, eval_monomial]

/-- `codePolynomial hd h z c` has degree strictly below `k + 1`. -/
theorem codePolynomial_degree {k : ℕ} (z : Fin 2) (c : Fin k → Fin (2 ^ d)) :
    (codePolynomial hd h z c).degree < (k + 1 : ℕ) := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  have hn : i ≠ 0 := by omega
  simp only [codePolynomial, coeff_add, coeff_C, finsetSum_coeff, coeff_monomial,
    Finsupp.single_apply, ite_eq_right hn, zero_add]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by have := j.isLt; omega)

/-- Read a field element `v : GF hd h` as a little-endian `d`-bit string using its canonical
polynomial mask under `gfEquiv`. -/
@[expose] noncomputable def symbolBits (v : GF hd h) (i : Fin d) : Fin 2 :=
  if ((gfEquiv hd h).symm v).val.testBit i then 1 else 0

/-- Logical share codeword obtained by evaluating `codePolynomial hd h z c` on all `L` nonzero
lane labels `1 .. L` and expanding each symbol into `d` little-endian bits. -/
@[expose] noncomputable def encodeCodeword (L : ℕ) (z : Fin 2)
    (c : Fin ((L - 1) / 2) → Fin (2 ^ d)) (w : Fin L) : Fin d → Fin 2 :=
  symbolBits hd h ((codePolynomial hd h z c).eval (gfValue hd h (w.val + 1)))

/-- Evaluation-domain label of the `j`-th non-secret environment coordinate in decoder target
order. -/
@[expose] def ErasureMask.targetNode (j : Fin ((L - 1) / 2)) : ℕ :=
  (decoderTargets L mask.points).tail.get (Fin.cast mask.target_length.symm j)

/-- Every point in the tail of `decoderTargets L mask.points` is `mask.targetNode j` for some
environment index `j`. -/
theorem ErasureMask.exists_targetNode {i : ℕ} (hi : i ∈ (decoderTargets L mask.points).tail) :
    ∃ j, mask.targetNode j = i := by
  obtain ⟨j, rfl⟩ := List.get_of_mem hi
  exact ⟨Fin.cast mask.target_length j, rfl⟩

/-- Canonical masks of the `(L - 1) / 2` non-secret environment evaluations (in canonical decoder
target order), before expanding them into little-endian bits. -/
@[expose] noncomputable def targetValues (z : Fin 2) (c : Fin ((L - 1) / 2) → Fin (2 ^ d))
    (j : Fin ((L - 1) / 2)) : Fin (2 ^ d) :=
  (gfEquiv hd h).symm ((codePolynomial hd h z c).eval (gfValue hd h (mask.targetNode j)))

/-- With the secret bit `z` fixed and `L < 2^d`, the map from higher polynomial coefficients `c`
to the `(L - 1) / 2` environment evaluations `targetValues` is injective by polynomial
interpolation uniqueness. -/
theorem targetValues_injective (hq : L < 2 ^ d) (z : Fin 2) :
    Function.Injective (targetValues hd h mask z) := by
  intro c u he
  let ts := decoderTargets L mask.points
  have hc : ts.toFinset.card = (L - 1) / 2 + 1 := by
    rw [List.toFinset_card_of_nodup mask.target_nodup]
    exact congrArg (· + 1) mask.target_length
  have hs : ∀ i ∈ ts, i < 2 ^ d := fun _ hi ↦ (mask.target_range hi).trans_lt hq
  have hp : codePolynomial hd h z c = codePolynomial hd h z u := by
    apply eq_of_degrees_lt_of_eval_index_eq ts.toFinset (gfValue_injOn hd h ts hs)
    · rw [hc]; exact codePolynomial_degree ..
    · rw [hc]; exact codePolynomial_degree ..
    · intro i hi
      obtain rfl | hm := List.mem_cons.mp (List.mem_toFinset.mp hi)
      · simp [codePolynomial_zero]
      · obtain ⟨j, rfl⟩ := mask.exists_targetNode hm
        exact (gfEquiv hd h).symm.injective (congrFun he j)
  funext j
  apply (gfEquiv hd h).injective
  simpa only [codePolynomial_coeff_succ] using
    congrArg (fun p : Polynomial (GF hd h) ↦ p.coeff (j.val + 1)) hp

/-- For either logical value `z`, assigning all `(L - 1) / 2` environment target evaluations is
bijective on the coefficient array `Fin ((L - 1) / 2) → Fin (2^d)`. -/
@[expose] noncomputable def targetEquiv (hq : L < 2 ^ d) (z : Fin 2) :
    (Fin ((L - 1) / 2) → Fin (2 ^ d)) ≃ (Fin ((L - 1) / 2) → Fin (2 ^ d)) :=
  Equiv.ofBijective _ ⟨targetValues_injective hd h mask hq z,
    Finite.injective_iff_surjective.mp (targetValues_injective hd h mask hq z)⟩

/-- Under `targetEquiv.symm u`, the code polynomial evaluates to `gfEquiv hd h (u j)` at the
`j`-th target node regardless of the secret bit `z`. -/
theorem targetEquiv_decode_eval (hq : L < 2 ^ d) (z : Fin 2)
    (u : Fin ((L - 1) / 2) → Fin (2 ^ d)) (j : Fin ((L - 1) / 2)) :
    (codePolynomial hd h z ((targetEquiv hd h mask hq z).symm u)).eval
      (gfValue hd h (mask.targetNode j)) = gfEquiv hd h (u j) := by
  apply (gfEquiv hd h).symm.injective
  rw [Equiv.symm_apply_apply]
  exact congrFun ((targetEquiv hd h mask hq z).apply_symm_apply u) j

/-- Every omitted share `w ∉ mask.kept` equals a fixed environment coordinate `u j` for *all*
secrets `z` and environment vectors `u`, showing that omitted shares carry zero information about
`z`. -/
theorem encodeCodeword_omitted (hq : L < 2 ^ d) {w : Fin L} (hw : w.val ∉ mask.kept) :
    ∃ j : Fin ((L - 1) / 2), ∀ z u,
      encodeCodeword hd h L z ((targetEquiv hd h mask hq z).symm u) w =
        symbolBits hd h (gfEquiv hd h (u j)) := by
  obtain ⟨j, hj⟩ := mask.exists_targetNode (mask.omitted_mem_target hw)
  refine ⟨j, fun z u ↦ ?_⟩
  unfold encodeCodeword
  rw [← hj, targetEquiv_decode_eval]

/-- Little-endian bit expansion of a length-`k` vector of `GF hd h` symbols into a flat
`ZMod 2`-valued vector of length `n = k * d`. -/
@[expose] noncomputable def expandSymbols {k n : ℕ} (hn : n = k * d)
    (v : Fin k → GF hd h) (a : Fin n) : ZMod 2 :=
  let ij := finProdFinEquiv.symm (Fin.cast hn a)
  symbolBits hd h (v ij.1) ij.2

/-- Bit expansion `symbolBits` is additive with respect to `GF hd h` and `ZMod 2`. -/
theorem symbolBits_add (x y : GF hd h) (i : Fin d) :
    (show ZMod 2 from symbolBits hd h (x + y) i) =
      (show ZMod 2 from symbolBits hd h x i) + (show ZMod 2 from symbolBits hd h y i) := by
  obtain ⟨a, rfl⟩ := (gfEquiv hd h).surjective x
  obtain ⟨b, rfl⟩ := (gfEquiv hd h).surjective y
  rw [← gfEquiv_xor]
  simp only [symbolBits, Equiv.symm_apply_apply]
  exact bitField_xor a b i

/-- Distinct elements of `GF hd h` have distinct `d`-bit strings under `symbolBits`. -/
theorem symbolBits_inj {x y : GF hd h} (he : symbolBits hd h x = symbolBits hd h y) :
    x = y := by
  apply (gfEquiv hd h).symm.injective
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < d
  · have hh := congrFun he ⟨i, hi⟩
    change (if _ then (1 : Fin 2) else 0) = (if _ then 1 else 0) at hh
    split at hh <;> split at hh <;> simp_all
  · have hb (x : GF hd h) : (((gfEquiv hd h).symm x).val).testBit i = false :=
      Nat.testBit_lt_two_pow (((gfEquiv hd h).symm x).isLt.trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hb, hb]

/-- Reading `expandSymbols` at block `i`, bit `j` yields `symbolBits hd h (v i) j`. -/
theorem expandSymbols_at {k n : ℕ} (hn : n = k * d) (v : Fin k → GF hd h) (i : Fin k)
    (j : Fin d) : expandSymbols hd h hn v (Fin.cast hn.symm (finProdFinEquiv (i, j))) =
      (show ZMod 2 from symbolBits hd h (v i) j) := by
  simp [expandSymbols]
  rfl

/-- Additive homomorphism packaging `expandSymbols` from `Fin k → GF hd h` to `Fin n → ZMod 2`. -/
@[expose] noncomputable def expandHom {k n : ℕ} (hn : n = k * d) :
    (Fin k → GF hd h) →+ (Fin n → ZMod 2) where
  toFun := expandSymbols hd h hn
  map_zero' := by
    funext a
    change (if ((gfEquiv hd h).symm 0).val.testBit _ then (1 : Fin 2) else 0) = 0
    rw [← gfEquiv_zero hd h, Equiv.symm_apply_apply]
    simp
  map_add' x y := funext fun _ ↦ symbolBits_add hd h _ _ _

/-- Additive isomorphism between `k`-symbol vectors over `GF hd h` and flat `n`-bit vectors over
`ZMod 2` in the decoder's little-endian polynomial basis. -/
@[expose] noncomputable def expandEquiv {k n : ℕ} (hn : n = k * d) :
    (Fin k → GF hd h) ≃+ (Fin n → ZMod 2) :=
  AddEquiv.ofBijective (expandHom hd h hn) <| (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro x y he
    funext i
    apply symbolBits_inj hd h
    funext j
    have hh := congrFun he (Fin.cast hn.symm (finProdFinEquiv (i, j)))
    change expandSymbols hd h hn x _ = expandSymbols hd h hn y _ at hh
    rw [expandSymbols_at, expandSymbols_at] at hh
    exact hh, by simp [card_GF, hn, pow_mul, Nat.mul_comm]⟩

/-- Evaluate a polynomial over `GF hd h` at the list of field labels `pts`, preserving list
order. -/
@[expose] noncomputable def evalNodes (pts : List ℕ) :
    Polynomial (GF hd h) →ₗ[GF hd h] (Fin pts.length → GF hd h) :=
  LinearMap.pi fun i ↦ leval (gfValue hd h (pts.get i))

-- Lagrange interpolation inverse to `evalNodes` on ordered node lists.
private noncomputable def interpolateNodes (src : List ℕ) :
    (Fin src.length → GF hd h) →ₗ[GF hd h] Polynomial (GF hd h) :=
  Lagrange.interpolate Finset.univ fun i ↦ gfValue hd h (src.get i)

private theorem nodesInj {src : List ℕ} (hn : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d) :
    Set.InjOn (fun i : Fin src.length ↦ gfValue hd h (src.get i))
      (Finset.univ : Finset (Fin src.length)) := by
  intro i _ j _ he
  exact hn.get_inj_iff.mp (gfValue_injOn hd h src hb (by simp) (by simp) he)

private theorem interp_evalNodes {src : List ℕ} (hn : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d)
    (f : Polynomial (GF hd h)) (hf : f.degree < src.length) :
    interpolateNodes hd h src (evalNodes hd h src f) = f := by
  exact (Lagrange.eq_interpolate (nodesInj hd h hn hb) (by simpa using hf)).symm

private theorem eval_interpNodes {src : List ℕ} (hn : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d)
    (v : Fin src.length → GF hd h) :
    evalNodes hd h src (interpolateNodes hd h src v) = v := by
  exact funext fun i ↦ Lagrange.eval_interpolate_at_node v (nodesInj hd h hn hb) (Finset.mem_univ i)

private theorem degree_interpNodes {src : List ℕ} (hn : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d)
    (v : Fin src.length → GF hd h) : (interpolateNodes hd h src v).degree < src.length := by
  simpa [interpolateNodes] using Lagrange.degree_interpolate_lt v (nodesInj hd h hn hb)

-- Every additive homomorphism between `ZMod 2`-vector spaces is automatically `ZMod 2`-linear.
private def asBinaryLinear {n k : ℕ} (f : (Fin n → ZMod 2) →+ (Fin k → ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) where
  __ := f
  map_smul' r x := by
    obtain rfl | rfl := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) r <;> simp

-- `ZMod 2`-linear map corresponding to interpolating from `src` and evaluating at `dst` on flat
-- bit vectors.
private noncomputable def evalBitsMap (src dst : List ℕ) {n k : ℕ}
    (hn : n = src.length * d) (hk : k = dst.length * d) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
  asBinaryLinear <| (expandEquiv hd h hk).toAddMonoidHom.comp <|
    ((evalNodes hd h dst).comp (interpolateNodes hd h src)).toAddMonoidHom.comp
      (expandEquiv hd h hn).symm.toAddMonoidHom

private theorem evalBitsMap_apply (src dst : List ℕ) {n k : ℕ} (hn : n = src.length * d)
    (hk : k = dst.length * d) (x : Fin n → ZMod 2) :
    evalBitsMap hd h src dst hn hk x = expandEquiv hd h hk (evalNodes hd h dst
      (interpolateNodes hd h src ((expandEquiv hd h hn).symm x))) := rfl

private def readWord (d packed i : ℕ) : ℕ := (packed >>> (i * d)) % 2 ^ d

private def wordList (d packed k : ℕ) : List ℕ := (List.range k).map (readWord d packed)

private noncomputable def readVector (k packed : ℕ) (i : Fin k) : GF hd h :=
  gfValue hd h (readWord d packed i)

private theorem block_index {k n : ℕ} (hn : n = k * d) (a : Fin n) :
    ∃ (i : Fin k) (j : Fin d), a = Fin.cast hn.symm (finProdFinEquiv (i, j)) := by
  obtain ⟨⟨i, j⟩, he⟩ := finProdFinEquiv.surjective (Fin.cast hn a)
  exact ⟨i, j, by rw [he]; rfl⟩

private theorem readVector_bits {k n : ℕ} (hn : n = k * d) (packed : ℕ) :
    expandEquiv hd h hn (readVector hd h k packed) = fun i : Fin n ↦ bitField packed i := by
  funext a
  obtain ⟨i, j, rfl⟩ := block_index hn a
  change expandSymbols hd h hn _ _ = _
  rw [expandSymbols_at]
  let w : Fin (2 ^ d) := ⟨readWord d packed i, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  change (if ((gfEquiv hd h).symm (gfEquiv hd h w)).val.testBit j then _ else _) = _
  rw [Equiv.symm_apply_apply]
  have hb : (readWord d packed i).testBit j = packed.testBit (j.val + d * i.val) := by
    simp [readWord, Nat.testBit_shiftRight, j.isLt, Nat.add_comm, Nat.mul_comm]
  change (if (readWord d packed i).testBit j then _ else _) =
    bitField packed (j.val + d * i.val)
  rw [hb]
  unfold bitField
  cases packed.testBit (j.val + d * i.val) <;> rfl

-- Executable `gfLagrange` on unpacked words agrees with `interpolateNodes` evaluated at `z`.
private theorem rawInterpolation {src : List ℕ} (hn : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d)
    (hd₂ : 2 ≤ d) (packed : ℕ) {z : ℕ} (hz : z < 2 ^ d) :
    let r := gfLagrange (gfTimes d m) (2 ^ d) src z (wordList d packed src.length)
    r < 2 ^ d ∧ gfValue hd h r = (interpolateNodes hd h src
      (readVector hd h src.length packed)).eval (gfValue hd h z) := by
  have hl : (wordList d packed src.length).length = src.length := by simp [wordList]
  refine ⟨(gfLagrange_spec hd h hd₂ _ _ hn hb hl hz).1, ?_⟩
  apply gfLagrange_recovers hd h hd₂ _ _ hn hb hl _ (degree_interpNodes hd h hn hb _) _ hz
  intro i hi
  obtain ⟨j, rfl⟩ := List.get_of_mem hi
  have he := congrFun (eval_interpNodes hd h hn hb (readVector hd h src.length packed)) j
  change (interpolateNodes hd h src _).eval (gfValue hd h (src.get j)) = _ at he
  rw [he]
  simp [sampleAt, wordList, readVector, hn.idxOf_getElem]

private def packWords (d : ℕ) (xs : List ℕ) : ℕ := xs.foldr (fun x z ↦ x + 2 ^ d * z) 0

private theorem packWords_bit {d : ℕ} (xs : List ℕ) (hb : ∀ x ∈ xs, x < 2 ^ d)
    (i : ℕ) (hi : i < xs.length) (j : Fin d) :
    bitField (packWords d xs) (i * d + j.val) = bitField xs[i] j := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    have he := Nat.testBit_two_pow_mul_add (packWords d xs) (hb a (List.mem_cons_self ..))
    change (if (a + 2 ^ d * packWords d xs).testBit _ then _ else _) = _
    rw [Nat.add_comm a, he]
    cases i with
    | zero => simp [j.isLt, bitField]
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have hh : ¬ (i + 1) * d + j.val < d := by rw [Nat.succ_mul]; omega
      have hs : (i + 1) * d + j.val - d = i * d + j.val := by rw [Nat.succ_mul]; omega
      simp only [hh, ite_false, hs, List.getElem_cons_succ]
      exact ih (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)) i hi'

-- Packed evaluation `evalPacked` acts bit-for-bit as the linear operator `evalBitsMap`.
private theorem evalPacked_bits (src dst : List ℕ) (hn : src.Nodup) (hs : ∀ i ∈ src, i < 2 ^ d)
    (ht : ∀ i ∈ dst, i < 2 ^ d) (hd₂ : 2 ≤ d) {n k : ℕ} (hn' : n = src.length * d)
    (hk : k = dst.length * d) (packed : ℕ) :
    (fun i : Fin k ↦ bitField (evalPacked d m src dst packed) i) =
      evalBitsMap hd h src dst hn' hk (fun i ↦ bitField packed i) := by
  rw [evalBitsMap_apply, ← readVector_bits hd h hn', AddEquiv.symm_apply_apply]
  let word (z : ℕ) := gfLagrange (gfTimes d m) (2 ^ d) src z (wordList d packed src.length)
  have hb : ∀ x ∈ dst.map word, x < 2 ^ d := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact (rawInterpolation hd h hn hs hd₂ packed (ht z hz)).1
  funext a
  obtain ⟨i, j, rfl⟩ := block_index hk a
  change bitField (packWords d (dst.map word)) _ = expandSymbols hd h hk _ _
  rw [expandSymbols_at]
  have hi : i.val < (dst.map word).length := by simp
  rw [show (Fin.cast hk.symm (finProdFinEquiv (i,j))).val = i.val * d + j.val by
    simp [Nat.add_comm, Nat.mul_comm], packWords_bit _ hb _ hi, List.getElem_map]
  have he := rawInterpolation hd h hn hs hd₂ packed (ht (dst.get i) (List.get_mem ..))
  let a' : Fin (2 ^ d) := ⟨word (dst.get i), he.1⟩
  change bitField a'.val j.val = symbolBits hd h
    ((interpolateNodes hd h src _).eval (gfValue hd h (dst.get i))) j
  rw [← he.2]
  change bitField a'.val j.val = (if ((gfEquiv hd h).symm (gfEquiv hd h a')).val.testBit j
    then (1 : Fin 2) else 0)
  rw [Equiv.symm_apply_apply]
  rfl

-- Specializing `evalPacked_bits` to powers of two extracts the matrix columns of `evalBitsMap`.
private theorem evalPacked_basis (src dst : List ℕ) (hn : src.Nodup) (hs : ∀ i ∈ src, i < 2 ^ d)
    (ht : ∀ i ∈ dst, i < 2 ^ d) (hd₂ : 2 ≤ d) {n k : ℕ} (hn' : n = src.length * d)
    (hk : k = dst.length * d) (i : Fin k) (j : Fin n) :
    bitField (evalPacked d m src dst (2 ^ j.val)) i =
      evalBitsMap hd h src dst hn' hk (Pi.single j 1) i := by
  rw [← show (fun l : Fin n ↦ bitField (2 ^ j.val) l) = Pi.single j 1 by
    funext l; simp [bitField, Nat.testBit_two_pow, Pi.single_apply, Fin.val_inj, eq_comm]]
  exact congrFun (evalPacked_bits hd h _ _ hn hs ht hd₂ hn' hk _) i

private theorem evalBits_on_code (src dst : List ℕ) {n k : ℕ} (hn : n = src.length * d)
    (hk : k = dst.length * d) (hs : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d)
    (f : Polynomial (GF hd h)) (hf : f.degree < src.length) :
    evalBitsMap hd h src dst hn hk (expandEquiv hd h hn (evalNodes hd h src f)) =
      expandEquiv hd h hk (evalNodes hd h dst f) := by
  rw [evalBitsMap_apply, AddEquiv.symm_apply_apply, interp_evalNodes hd h hs hb _ hf]

-- When `src` and `dst` are both duplicate-free `d`-bit lists of equal length, `evalBitsMap` has
-- two-sided inverse `evalBitsMap dst src` and is therefore injective.
private theorem evalBitsMap_inj (src dst : List ℕ) {n : ℕ} (hn : n = src.length * d)
    (hk : n = dst.length * d) (hs : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d)
    (ht : dst.Nodup) (hbt : ∀ i ∈ dst, i < 2 ^ d) (hlen : src.length = dst.length) :
    Function.Injective (evalBitsMap hd h src dst hn hk) := by
  apply Function.LeftInverse.injective (g := evalBitsMap hd h dst src hk hn)
  intro x
  rw [evalBitsMap_apply hd h src dst, evalBits_on_code hd h _ _ _ _ ht hbt,
    eval_interpNodes hd h hs hb, AddEquiv.apply_symm_apply]
  rw [← hlen]
  exact degree_interpNodes hd h hs hb _

private theorem binary_superposition {n k : ℕ} (A : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2))
    (v : Fin n → ZMod 2) (b : Fin k) :
    ∑ i, A (Pi.single i 1) b * v i = A v b := by
  calc
    _ = ∑ i, A (Pi.single i (v i)) b := by
      apply Finset.sum_congr rfl
      intro i _
      obtain he | he := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (v i) <;> simp [he]
    _ = A (∑ i, Pi.single i (v i)) b := by simp [map_sum, Finset.sum_apply]
    _ = _ := by rw [Finset.univ_sum_single]

/-- Wire-register predicate asserting that symbol `i` of `v` occupies wires `i * d` through
`i * d + d - 1` of `ws`, least significant bit first. -/
@[expose] def HoldsSymbols {W : Type} {k : ℕ} (ws : List W) (hw : ws.length = k * d)
    (x : W → Fin 2) (v : Fin k → GF hd h) : Prop :=
  ∀ (i : Fin k) (b : Fin d), x (ws.get (Fin.cast hw.symm (finProdFinEquiv (i, b)))) =
    symbolBits hd h (v i) b

-- Equivalence between blockwise `HoldsSymbols` and the flat vector equation `restrict = expand v`.
private theorem holds_flat {W : Type} {k : ℕ} (ws : List W) (hw : ws.length = k * d)
    (x : W → Fin 2) (v : Fin k → GF hd h) :
    HoldsSymbols hd h ws hw x v ↔ restrictBits ws.get x = expandEquiv hd h hw v := by
  constructor
  · intro he
    funext a
    obtain ⟨i, j, rfl⟩ := block_index hw a
    change _ = expandSymbols hd h hw _ _
    rw [expandSymbols_at]
    exact he i j
  · intro he i j
    have hh := congrFun he (Fin.cast hw.symm (finProdFinEquiv (i, j)))
    change _ = expandSymbols hd h hw _ _ at hh
    rw [expandSymbols_at] at hh
    exact hh

-- Stage 1 of codeword decoding: on any degree-`< src.length` polynomial, `shearFold` preserves
-- the pivot symbols and cancels every residual tail bit to `0`.
private theorem shear_on_code {W : Type} [DecidableEq W] (src dst : List ℕ) (ps ts : List W)
    (hp : ps.length = src.length * d) (ht : ts.length = dst.length * d)
    (hs : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d) (hb' : ∀ i ∈ dst, i < 2 ^ d) (hd₂ : 2 ≤ d)
    (hn : ts.Nodup) (hdj : ps.Disjoint ts) (f : Polynomial (GF hd h)) (hf : f.degree < src.length)
    (x : W → Fin 2) (hx : HoldsSymbols hd h ps hp x (evalNodes hd h src f))
    (hy : HoldsSymbols hd h ts ht x (evalNodes hd h dst f)) :
    let a := shearFold ps.get ts.get (evalPacked d m src dst) x
    HoldsSymbols hd h ps hp a (evalNodes hd h src f) ∧ ∀ w ∈ ts, a w = 0 := by
  have he := shearFold_exact ps.get ts.get (fun _ _ h ↦ hn.get_inj_iff.mp h)
    (fun i j e ↦ hdj (ps.get_mem i) (e.symm ▸ ts.get_mem j)) (evalPacked d m src dst) x
  have hx' := (holds_flat hd h _ _ _ _).mp hx
  have hy' := (holds_flat hd h _ _ _ _).mp hy
  refine ⟨fun i j ↦ (he.1 _).trans (hx i j), fun w hw ↦ ?_⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hw
  have hh := he.2 j
  simp_rw [evalPacked_basis hd h _ _ hs hb hb' hd₂ hp ht j] at hh
  change _ = restrictBits ts.get x j + ∑ i, _ * restrictBits ps.get x i at hh
  rw [binary_superposition, hx', hy', evalBits_on_code hd h _ _ hp ht hs hb _ hf,
    CharTwo.add_self_eq_zero] at hh
  exact hh

-- Stage 2 of codeword decoding: applying `(synthPerm ws (evalPacked d m src dst)).symm` maps
-- polynomial evaluations at `dst` to evaluations at `src`.
private theorem inverse_synth_on_code {W : Type} [DecidableEq W] (src dst : List ℕ) (ws : List W)
    (hn : ws.length = src.length * d) (hk : ws.length = dst.length * d) (hw : ws.Nodup)
    (hs : src.Nodup) (hb : ∀ i ∈ src, i < 2 ^ d) (ht : dst.Nodup) (hbt : ∀ i ∈ dst, i < 2 ^ d)
    (hlen : src.length = dst.length) (hd₂ : 2 ≤ d)
    (f : Polynomial (GF hd h)) (hf : f.degree < src.length) (x : W → Fin 2)
    (hx : HoldsSymbols hd h ws hk x (evalNodes hd h dst f)) :
    HoldsSymbols hd h ws hn ((synthPerm ws (evalPacked d m src dst)).symm x)
      (evalNodes hd h src f) := by
  let A := evalBitsMap hd h src dst hn hk
  have hj : Function.Injective A := evalBitsMap_inj hd h _ _ hn hk hs hb ht hbt hlen
  let M := LinearEquiv.ofBijective A ⟨hj, Finite.surjective_of_injective hj⟩
  let E := synthPerm ws (evalPacked d m src dst)
  have he := synthPerm_exact ws hw _ M (fun i j ↦ evalPacked_basis hd h _ _ hs hb hbt hd₂ hn hk i j)
    (E.symm x)
  change restrictBits ws.get (E (E.symm x)) = A (restrictBits ws.get (E.symm x)) at he
  rw [Equiv.apply_symm_apply] at he
  apply (holds_flat hd h _ _ _ _).mpr
  apply hj
  rw [← he, evalBits_on_code hd h _ _ hn hk hs hb _ hf]
  exact (holds_flat hd h _ _ _ _).mp hx

private theorem split_widths {W : Type} (ws : List W) (pts : List ℕ) {k : ℕ} (hk : k ≤ pts.length)
    (hw : ws.length = pts.length * d) :
    (ws.take (k * d)).length = (pts.take k).length * d ∧
      (ws.drop (k * d)).length = (pts.drop k).length * d := by
  simp [hw, min_eq_left hk, min_eq_left (Nat.mul_le_mul_right d hk), Nat.sub_mul]

private theorem split_holds {W : Type} (ws : List W) (pts : List ℕ) {k : ℕ} (hk : k ≤ pts.length)
    (hw : ws.length = pts.length * d) (x : W → Fin 2) (f : Polynomial (GF hd h))
    (hx : HoldsSymbols hd h ws hw x (evalNodes hd h pts f)) :
    HoldsSymbols hd h (ws.take (k * d)) (split_widths ws pts hk hw).1 x
      (evalNodes hd h (pts.take k) f) ∧
    HoldsSymbols hd h (ws.drop (k * d)) (split_widths ws pts hk hw).2 x
      (evalNodes hd h (pts.drop k) f) := by
  constructor <;> intro i b
  · have hi : i.val < pts.length := by have := i.isLt; simp at this; omega
    have hh := hx ⟨i.val, hi⟩ b
    simpa [evalNodes, List.get_eq_getElem] using hh
  · have hi : k + i.val < pts.length := by have := i.isLt; simp at this; omega
    have hh := hx ⟨k + i.val, hi⟩ b
    simpa [evalNodes, List.get_eq_getElem, Nat.mul_add, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc, Nat.mul_comm] using hh

/-- On evaluations of any polynomial of degree strictly below `(L - 1) / 2 + 1`, `decodeLanesPerm`
places the target evaluations `decoderTargets L mask.points` on the pivot wires and zeroes every
residual tail wire. No ordering assumption on the retained points is needed. -/
theorem decodeLanesPerm_on_polynomial {W : Type} [DecidableEq W] (hd₂ : 2 ≤ d) (hL : 4 ≤ L)
    (hq : L < 2 ^ d) (ws : List W) (hn : ws.Nodup) (hw : ws.length = mask.points.length * d)
    (x : W → Fin 2) (f : Polynomial (GF hd h)) (hf : f.degree < ((L - 1) / 2 + 1 : ℕ))
    (hx : HoldsSymbols hd h ws hw x (evalNodes hd h mask.points f)) :
    let k := (L - 1) / 2 + 1
    let y := decodeLanesPerm d L m mask.kept ws x
    ∃ hp : (ws.take (k * d)).length = (decoderTargets L mask.points).length * d,
      HoldsSymbols hd h (ws.take (k * d)) hp y (evalNodes hd h (decoderTargets L mask.points) f) ∧
      ∀ w ∈ ws.drop (k * d), y w = 0 := by
  let k := (L - 1) / 2 + 1
  let P := mask.points.take k
  let U := mask.points.drop k
  let T := decoderTargets L mask.points
  let ps := ws.take (k * d)
  let ts := ws.drop (k * d)
  have hk : k ≤ mask.points.length := by simp [k, ErasureMask.points, mask.size_eq]; omega
  have hp := split_widths ws mask.points hk hw
  have hP : P.length = k := by simp [P, hk]
  have hT : T.length = k := congrArg (· + 1) mask.target_length
  have hlen : T.length = P.length := hT.trans hP.symm
  have hp' : ps.length = T.length * d := hp.1.trans (congrArg (· * d) hlen.symm)
  have hpn : ps.Nodup := hn.sublist (List.take_sublist ..)
  have htn : ts.Nodup := hn.sublist (List.drop_sublist ..)
  have hdis : ps.Disjoint ts :=
    List.disjoint_of_nodup_append (List.take_append_drop _ _ ▸ hn)
  have hn₀ : mask.points.Nodup := mask.nodup.map Nat.succ_injective
  have hnP : P.Nodup := hn₀.sublist (List.take_sublist ..)
  have hb₀ (i : ℕ) (hi : i ∈ mask.points) : i < 2 ^ d := by
    have hh := List.mem_range'_1.mp (mask.points_range hi)
    omega
  have hbP := fun i (hi : i ∈ P) ↦ hb₀ i (List.take_subset _ _ hi)
  have hbU := fun i (hi : i ∈ U) ↦ hb₀ i (List.drop_subset _ _ hi)
  have hbT := fun i (hi : i ∈ T) ↦ (mask.target_range hi).trans_lt hq
  have hp₀ := split_holds hd h ws mask.points hk hw x f hx
  let s := shearFold ps.get ts.get (evalPacked d m P U)
  let e := synthPerm ps (evalPacked d m T P)
  have ha := shear_on_code hd h P U ps ts hp.1 hp.2 hnP hbP hbU hd₂ htn hdis f
    (by simpa only [hP] using hf) x hp₀.1 hp₀.2
  have he := inverse_synth_on_code hd h T P ps hp' hp.1 hpn mask.target_nodup hbT hnP hbP hlen hd₂
    f (by simpa only [hT] using hf) (s x) ha.1
  have heq : decodeLanesPerm d L m mask.kept ws = s.trans e.symm := decodeLanesPerm_fold ..
  refine ⟨hp', heq ▸ he, fun w hw' ↦ ?_⟩
  have hfix := synthPerm_of_notMem ps (evalPacked d m T P) (fun hps ↦ hdis hps hw')
    (e.symm (s x))
  change e (e.symm (s x)) w = _ at hfix
  rw [Equiv.apply_symm_apply] at hfix
  rw [heq]
  exact hfix.symm.trans (ha.2 _ hw')

/-- Lane index of the `i`-th retained share in the mask's layout order. -/
@[expose] def ErasureMask.keptLane (i : Fin mask.kept.length) : Fin L :=
  ⟨mask.kept.get i, mask.lt_lanes _ (mask.kept.get_mem i)⟩

/-- Wire-register predicate asserting that the listed wires `ws` hold the retained shares of
`encodeCodeword hd h L z c` in `mask` order. Other wires can carry arbitrary payloads. -/
@[expose] def HoldsCodeword {W : Type} (ws : List W) (hw : ws.length = mask.kept.length * d)
    (x : W → Fin 2) (z : Fin 2) (c : Fin ((L - 1) / 2) → Fin (2 ^ d)) : Prop :=
  ∀ (i : Fin mask.kept.length) (b : Fin d), x (ws.get (Fin.cast hw.symm (finProdFinEquiv (i, b)))) =
    encodeCodeword hd h L z c (mask.keptLane i) b

/-- The non-secret bit at a flat retained-wire index: high bits of the secret block (`pos < d`)
and residual tail wires vanish, while symbol blocks `1 .. k` contain the target environment vector
`u` in little-endian order. -/
@[expose] def environmentBit {d k : ℕ} (u : Fin k → Fin (2 ^ d)) (pos : ℕ) : Fin 2 :=
  if pos < d then 0 else
    if hi : pos / d - 1 < k then if (u ⟨pos / d - 1, hi⟩).val.testBit (pos % d) then 1 else 0
    else 0

private theorem codeword_input {W : Type} (ws : List W) (hw : ws.length = mask.kept.length * d)
    (x : W → Fin 2) (z : Fin 2) (c : Fin ((L - 1) / 2) → Fin (2 ^ d))
    (hx : HoldsCodeword hd h mask ws hw x z c) :
    ∃ hp : ws.length = mask.points.length * d,
      HoldsSymbols hd h ws hp x (evalNodes hd h mask.points (codePolynomial hd h z c)) := by
  have hp : mask.points.length = mask.kept.length := List.length_map _
  refine ⟨hw.trans (congrArg (· * d) hp.symm), fun i b ↦ ?_⟩
  have hh := hx (Fin.cast hp i) b
  change _ = symbolBits hd h ((codePolynomial hd h z c).eval (gfValue hd h (mask.points.get i))) b
  have he : mask.points.get i = mask.kept.get (Fin.cast hp i) + 1 := by
    change (mask.kept.map (· + 1))[i.val]'i.isLt = mask.kept[i.val] + 1
    exact List.getElem_map (· + 1) (l := mask.kept) (h := i.isLt)
  rw [he]
  exact hh

-- Encoding a bit `z : Fin 2` in `GF hd h` places `z` in bit `0` and `0` in all higher bits.
private theorem logical_bits (z : Fin 2) (b : Fin d) :
    symbolBits hd h (gfValue hd h z) b = if b.val = 0 then z else 0 := by
  have hz : z.val < 2 ^ d := z.isLt.trans_le (Nat.one_lt_two_pow hd.ne')
  change (if ((gfEquiv hd h).symm (gfEquiv hd h ⟨z.val, hz⟩)).val.testBit b then 1 else 0) = _
  rw [Equiv.symm_apply_apply]
  have h1 : (1 : ℕ).testBit b.val = decide (b.val = 0) := by
    simpa [eq_comm] using Nat.testBit_two_pow (n := 0) (m := b.val)
  fin_cases z <;> simp [h1]

include hd in
/-- Inside environment block `j + 1`, `environmentBit u` extracts bit `b` of `u j`. -/
theorem environmentBit_target {k : ℕ} (u : Fin k → Fin (2 ^ d)) (j : Fin k) (b : Fin d) :
    environmentBit u ((j.val + 1) * d + b.val) =
      (if (u j).val.testBit b.val then 1 else 0) := by
  have hdiv : ((j.val + 1) * d + b.val) / d = j.val + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hmod : ((j.val + 1) * d + b.val) % d = b.val := by simp [Nat.mod_eq_of_lt b.isLt]
  have hn : ¬ (j.val + 1) * d + b.val < d := by rw [Nat.succ_mul]; omega
  simp [environmentBit, hdiv, hmod, hn, j.isLt]

include hd in
/-- Beyond the `k + 1` decoded target blocks, every residual wire bit of `environmentBit u` is
`0`. -/
theorem environmentBit_residual {k : ℕ} (u : Fin k → Fin (2 ^ d)) {pos : ℕ}
    (hp : (k + 1) * d ≤ pos) : environmentBit u pos = 0 := by
  have hdiv := (Nat.le_div_iff_mul_le hd).mpr hp
  have hle : d ≤ (k + 1) * d := by rw [Nat.succ_mul]; omega
  simp [environmentBit, show ¬ pos < d by omega, show ¬ pos / d - 1 < k by omega]

-- Identify every decoded target-block bit (block `0` holds `z` at bit `0` and `0` above; blocks
-- `1 .. (L - 1) / 2` hold `u`).
private theorem decoded_target_bit (hq : L < 2 ^ d) (z : Fin 2)
    (u : Fin ((L - 1) / 2) → Fin (2 ^ d))
    (i : Fin (decoderTargets L mask.points).length) (b : Fin d) :
    let f := codePolynomial hd h z ((targetEquiv hd h mask hq z).symm u)
    let pos := i.val * d + b.val
    symbolBits hd h ((evalNodes hd h (decoderTargets L mask.points) f) i) b =
      if pos = 0 then z else environmentBit u pos := by
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    change symbolBits hd h ((codePolynomial hd h z _).eval (gfValue hd h 0)) b = _
    rw [gfValue_zero, codePolynomial_zero, logical_bits]
    simp [environmentBit, b.isLt]
  | succ j =>
    have hj : j < (L - 1) / 2 := by
      have hh := congrArg (· + 1) mask.target_length
      change j + 1 < (decoderTargets L mask.points).tail.length + 1 at hi
      omega
    let a : Fin ((L - 1) / 2) := ⟨j, hj⟩
    change symbolBits hd h ((codePolynomial hd h z _).eval (gfValue hd h (mask.targetNode a))) b =
      if (j + 1) * d + b.val = 0 then z else _
    have hn : (j + 1) * d + b.val ≠ 0 := by rw [Nat.succ_mul]; omega
    rw [targetEquiv_decode_eval, ite_eq_right hn, environmentBit_target hd u a b]
    simp [symbolBits]

/-- Exact output bit pattern of the wire decoder `decodeLanesPerm` on an honest codeword reindexed
via `targetEquiv`: bit `0` carries the secret `z`, every other retained wire carries the
`z`-independent bit `environmentBit u i`, and every wire outside `ws` is unchanged. -/
theorem decodeLanesPerm_codeword {W : Type} [DecidableEq W] (hd₂ : 2 ≤ d) (hL : 4 ≤ L)
    (hq : L < 2 ^ d) (ws : List W) (hn : ws.Nodup) (hw : ws.length = mask.kept.length * d)
    (z : Fin 2) (u : Fin ((L - 1) / 2) → Fin (2 ^ d)) (x : W → Fin 2)
    (hx : HoldsCodeword hd h mask ws hw x z ((targetEquiv hd h mask hq z).symm u)) :
    let y := decodeLanesPerm d L m mask.kept ws x
    (∀ i : Fin ws.length, y (ws.get i) = if i.val = 0 then z else environmentBit u i.val) ∧
      ∀ w ∉ ws, y w = x w := by
  obtain ⟨hp, hin⟩ := codeword_input hd h mask ws hw x z _ hx
  obtain ⟨ht, hout, hzero⟩ := decodeLanesPerm_on_polynomial hd h mask hd₂ hL hq ws hn hp x _
    (codePolynomial_degree ..) hin
  refine ⟨fun i ↦ ?_, fun w hmem ↦ decodeLanesPerm_of_notMem _ _ _ _ _ hmem _⟩
  let k := (L - 1) / 2
  by_cases hi : i.val < (k + 1) * d
  · have hh : i.val < (ws.take ((k + 1) * d)).length := by simp [hi, i.isLt]
    obtain ⟨j, b, he⟩ := block_index ht (⟨i.val, hh⟩ : Fin (ws.take ((k + 1) * d)).length)
    have hpos : i.val = j.val * d + b.val := by
      simpa [Nat.add_comm, Nat.mul_comm] using congrArg Fin.val he
    have hg := hout j b
    change decodeLanesPerm d L m mask.kept ws x
      ((ws.take ((k + 1) * d)).get (Fin.cast ht.symm (finProdFinEquiv (j, b)))) = _ at hg
    rw [← he] at hg
    simpa [hpos] using hg.trans (decoded_target_bit hd h mask hq z u j b)
  · have hge : (k + 1) * d ≤ i.val := by omega
    have hmem : ws.get i ∈ ws.drop ((k + 1) * d) := by
      have hidx : i.val - (k + 1) * d < (ws.drop ((k + 1) * d)).length := by
        have := i.isLt
        simp; omega
      have he := List.getElem_mem (l := ws.drop ((k + 1) * d)) hidx
      simpa [Nat.add_sub_of_le hge] using he
    have hnz : i.val ≠ 0 := by rw [Nat.succ_mul] at hge; omega
    simpa [hnz, environmentBit_residual hd u hge] using hzero _ hmem

/-- Host readout decoupling interface for the decoder's `first :: rest` wire layout. Using the same
environment index `u` for both logical values `z ∈ Fin 2`, this simultaneously identifies:
1. every omitted share as a fixed coordinate of `u` (independent of `z`);
2. the decoded output on `first` as `z`, on `rest` as `environmentBit u`, and on every external
   wire as unchanged. -/
theorem decodeLanesPerm_decouples {W : Type} [DecidableEq W] (hd₂ : 2 ≤ d) (hL : 4 ≤ L)
    (hq : L < 2 ^ d) (first : W) (rest : List W) (hn : (first :: rest).Nodup)
    (hw : (first :: rest).length = mask.kept.length * d) :
    (∀ w : Fin L, w.val ∉ mask.kept → ∃ j : Fin ((L - 1) / 2), ∀ z u,
      encodeCodeword hd h L z ((targetEquiv hd h mask hq z).symm u) w =
        symbolBits hd h (gfEquiv hd h (u j))) ∧
    ∀ z u x, HoldsCodeword hd h mask (first :: rest) hw x z ((targetEquiv hd h mask hq z).symm u) →
      let y := decodeLanesPerm d L m mask.kept (first :: rest) x
      y first = z ∧ (∀ w ∈ rest, y w = environmentBit u ((first :: rest).idxOf w)) ∧
        ∀ w ∉ first :: rest, y w = x w := by
  refine ⟨fun _ hw' ↦ encodeCodeword_omitted hd h mask hq hw', fun z u x hx ↦ ?_⟩
  obtain ⟨hy, hfix⟩ := decodeLanesPerm_codeword hd h mask hd₂ hL hq (first :: rest) hn hw z u x hx
  refine ⟨by simpa using hy ⟨0, by simp⟩, ?_, hfix⟩
  intro w hwr
  have hwf : w ≠ first := fun he ↦ (List.nodup_cons.mp hn).1 (he ▸ hwr)
  have he := List.idxOf_lt_length_of_mem (List.mem_cons_of_mem first hwr)
  have hi := hy ⟨(first :: rest).idxOf w, he⟩
  have hpos : (first :: rest).idxOf w ≠ 0 := by simp [List.idxOf_cons_ne _ hwf.symm]
  simpa only [List.get_eq_getElem, List.getElem_idxOf he, ite_eq_right hpos] using hi

end CombinatorialSoundness.SwapSampler
