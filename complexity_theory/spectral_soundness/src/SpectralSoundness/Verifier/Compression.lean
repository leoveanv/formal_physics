/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Tuple
import SpectralSoundness.Verifier.Classical
import SpectralSoundness.Verifier.Disjoint
import SpectralSoundness.Verifier.Evolution
import SpectralSoundness.Verifier.Threshold

/-!
# Compressing the physical majority measurement

The reversible vote sends each basis column to its updated word. Pulling back the output
projection therefore tests a diagonal predicate. The disjoint copy computation only
reaches words with zero scratch, on which the predicate reads the majority of the flags.

* `compress` identifies both measured effects on the full joint witness space. In each
  work row precisely one pattern records which flags match the requested bit. Oddness
  rules out ties for the zero outcome. Compressing each pattern separately gives a
  tensor of one-copy effects, as needed for both the product and joint tail estimates.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix State
open scoped Matrix

variable {m d : ℕ}

-- On every column, the output measurement tests the updated word. Moving the test
-- through the gates lets us cancel the network before considering initialized inputs.
private theorem pullback (hm : 0 < m) (q : Fin d) (bit : Fin 2) :
    (product (gates m hm q))ᴴ * measure (output m d) bit * product (gates m hm q) =
      diagonal fun w ↦ if resultWord m hm q w (output m d) = bit then 1 else 0 := by
  let test := diagonal fun w ↦ if resultWord m hm q w (output m d) = bit then (1 : ℂ) else 0
  have move : measure (output m d) bit * product (gates m hm q) =
      product (gates m hm q) * test := by
    ext u v
    unfold test
    rw [measure, diagonal_mul, mul_diagonal, result_matrix]
    by_cases h : u = resultWord m hm q v
    · simp only [h, ite_true, mul_one, one_mul]
    · simp only [h, ite_false, mul_zero, zero_mul]
  rw [Matrix.mul_assoc, move, ← Matrix.mul_assoc, product_isometry, Matrix.one_mul]

-- The scratch sum has exactly one contributing word. Its diagonal test depends
-- only on the tuple of copy outputs, not on the retained internal workspace.
private theorem clean_compression (hm : 0 < m) (V : Circuit) (b : Bool) :
    let W := wireTensor (A := fun _ : Fin m ↦ Work V.witness)
      (B := fun _ ↦ Work V.wires) (fun _ ↦ V.evolve)
    (evolved m hm V)ᴴ * measure (output m V.wires) (if b then 1 else 0) *
        evolved m hm V =
      Wᴴ * diagonal (fun z : Fin m → Work V.wires ↦
        if wins (flags V.output z) = b then (1 : ℂ) else 0) * W := by
  dsimp only
  rw [evolved, program, product_append, Matrix.mul_assoc (product (gates _ _ _)),
    conjTranspose_mul, Matrix.mul_assoc _ _ (measure _ _), Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (product (gates _ _ _)) _, pullback, ← Matrix.mul_assoc]
  ext x y
  rw [Matrix.mul_apply, ← (tupleEquiv m V.wires).sum_comp, Fintype.sum_prod_type,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_eq_single (0 : Work (scratch m))]
  · have bit : ∀ a b : Bool, (if a then (1 : Fin 2) else 0) =
        (if b then 1 else 0) ↔ a = b := by decide
    simp only [mul_diagonal, conjTranspose_apply, tupleEquiv_apply,
      copies_matrix_of_place product_place product_append, ite_true, result_majority,
      bit, wireTensor_apply]
  · intro s _ hs
    rw [tupleEquiv_apply, copies_matrix_of_place product_place product_append,
      ite_eq_right hs, mul_zero]
  · simp

-- With no ties, voting for zero is the same as winning on complemented flags.
private theorem wins_match (odd : Odd m) (z : Fin m → Bool) (b : Bool) :
    wins z = b ↔ wins (fun i ↦ z i == b) = true := by
  cases b with
  | true => simp
  | false =>
    have total : (∑ i, (z i).toNat) + (∑ i, (!z i).toNat) = m := by
      have count (a : Bool) : a.toNat + (!a).toNat = 1 := by cases a <;> rfl
      rw [← Finset.sum_add_distrib]
      simp [count]
    obtain ⟨k, hk⟩ := odd
    simp [wins]
    omega

-- Patterns use true for agreement with the requested bit. On a given work row
-- the unique compatible pattern is the coordinatewise agreement test.
private theorem pattern_entry (q : Fin d) (b : Bool) (z : Fin m → Bool)
    (x y : Fin m → Work d) :
    wireTensor (A := fun _ : Fin m ↦ Work d) (B := fun _ ↦ Work d)
        (fun i ↦ measure q (if z i == b then 1 else 0)) x y =
      if x = y then
        if z = (fun i ↦ flags q x i == b) then 1 else 0
      else 0 := by
  have match_bit : ∀ (u : Fin 2) (a b : Bool),
      u = (if a == b then 1 else 0) ↔ a = (decide (u = 1) == b) := by decide
  simp only [wireTensor_apply, measure, diagonal_apply, Fintype.prod_ite_zero, match_bit,
    Finset.prod_const_one, flags, ← funext_iff]
  rfl

-- Only the matching pattern can contribute; its coefficient is the strict vote.
private theorem test_sum (odd : Odd m) (q : Fin d) (b : Bool) :
    diagonal (fun x : Fin m → Work d ↦ if wins (flags q x) = b then (1 : ℂ) else 0) =
      ∑ z : Fin m → Bool, if wins z then
        wireTensor (A := fun _ : Fin m ↦ Work d) (B := fun _ ↦ Work d)
          (fun i ↦ measure q (if z i == b then 1 else 0)) else 0 := by
  ext x y
  rw [Matrix.sum_apply, Finset.sum_eq_single (fun i ↦ flags q x i == b)]
  · rw [Matrix.ite_apply, Matrix.zero_apply, pattern_entry, diagonal_apply, ite_eq_left rfl]
    by_cases h : x = y
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [wins_match odd (flags q x) b]
    · rw [ite_eq_right h, ite_eq_right h, ite_self]
  · intro z _ hz
    rw [Matrix.ite_apply, Matrix.zero_apply, pattern_entry, ite_eq_right hz, ite_self, ite_self]
  · simp

-- Re-express a specified outcome as the effect of agreement or its complement.
private theorem effect_match (V : Circuit) (zero : V.effect false = 1 - V.effect true)
    (b a : Bool) :
    V.effect (a == b) = if a then V.effect b else 1 - V.effect b := by
  cases b <;> cases a <;> simp [zero]

/-- The measured physical program implements the majority effect for either outcome.
This is an operator identity, so it also governs entangled joint witnesses. -/
theorem compress (m : ℕ) (hm : 0 < m) (odd : Odd m) (V : Circuit)
    (zero : V.effect false = 1 - V.effect true) (b : Bool) :
    (evolved m hm V)ᴴ * measure (output m V.wires) (if b then 1 else 0) *
        evolved m hm V =
      majority m (V.effect b) := by
  rw [clean_compression hm V b, test_sum odd, Matrix.mul_sum, Matrix.sum_mul, majority]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : wins z = true
  · rw [ite_eq_left h, ite_eq_left h, wireTensor_conjTranspose, wireTensor_mul, wireTensor_mul]
    exact congrArg wireTensor (funext fun i ↦ effect_match V zero b (z i))
  · rw [ite_eq_right h, ite_eq_right h, Matrix.mul_zero, Matrix.zero_mul]

end SpectralSoundness.Verifier.Vote

end
