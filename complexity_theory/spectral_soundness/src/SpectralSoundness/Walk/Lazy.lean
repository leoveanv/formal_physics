/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic forms for lazy symmetric walks

For a symmetric stochastic matrix the two endpoints of a step have the same counting
measure. Expanding a square with these two marginals gives both bounds needed for a
norm estimate, without diagonalizing the matrix.

* `energy_eq_sub_dotProduct` identifies the weighted sum of squared differences with
  the loss in the quadratic form, so an edge gap gives its upper bound.
* `dotProduct_mulVec_nonneg_of_lazy` uses squared sums instead: the holding steps
  alone account for both marginal square terms if each row holds with probability
  at least one half. This rules out a negative part of the spectrum.
-/

public section

namespace SpectralSoundness.Walk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}

/-- Symmetry makes counting measure stationary, so a walk step preserves centering. -/
theorem colStochastic_of_isSymm (hP : P ∈ rowStochastic ℝ V) (hs : P.IsSymm) :
    P ∈ colStochastic ℝ V := by
  rw [← transpose_mem_rowStochastic_iff_mem_colStochastic, hs.eq]
  exact hP

-- Keeping the endpoint functions separate lets one identity treat sums and differences.
private lemma weighted_sub_sq_eq (hP : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    (f g : V → ℝ) :
    ∑ x, ∑ y, P x y * (f y - g x) ^ 2 =
      (∑ y, f y ^ 2) + (∑ x, g x ^ 2) - 2 * (g ⬝ᵥ (P *ᵥ f)) := by
  have h (x y : V) : P x y * (f y - g x) ^ 2 =
      P x y * f y ^ 2 + P x y * g x ^ 2 - 2 * (g x * (P x y * f y)) := by ring
  simp only [h, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_row_of_mem_rowStochastic hP,
    one_mul, ← mul_sum]
  rw [show (∑ x, ∑ y, P x y * f y ^ 2) = ∑ y, f y ^ 2 from
    sum_mulVec_of_mem_colStochastic (x := fun y ↦ f y ^ 2) (colStochastic_of_isSymm hP hs)]
  rfl

/-- A directed sum counts both orientations. Dividing by two gives exactly the
quadratic form of the normalized Laplacian. -/
theorem energy_eq_sub_dotProduct (hP : P ∈ rowStochastic ℝ V) (hs : P.IsSymm) (f : V → ℝ) :
    (∑ x, ∑ y, P x y * (f y - f x) ^ 2) / 2 = (∑ x, f x ^ 2) - f ⬝ᵥ (P *ᵥ f) := by
  rw [weighted_sub_sq_eq hP hs]
  ring

-- On holding steps the sum of endpoint values is twice the original value.
private lemma diagonal_le_weighted_add_sq (hP : P ∈ rowStochastic ℝ V)
    (hl : ∀ x, 1 / 2 ≤ P x x) (f : V → ℝ) :
    2 * (∑ x, f x ^ 2) ≤ ∑ x, ∑ y, P x y * (f y + f x) ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  calc
    _ = 1 / 2 * (f x + f x) ^ 2 := by ring
    _ ≤ P x x * (f x + f x) ^ 2 := mul_le_mul_of_nonneg_right (hl x) (sq_nonneg _)
    _ ≤ ∑ y, P x y * (f y + f x) ^ 2 :=
      single_le_sum (fun y _ ↦ mul_nonneg (hP.1 x y) (sq_nonneg (f y + f x))) (mem_univ x)

/-- Half-laziness makes the full quadratic form nonnegative, not just its restriction
to mean-zero functions. -/
theorem dotProduct_mulVec_nonneg_of_lazy (hP : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    (hl : ∀ x, 1 / 2 ≤ P x x) (f : V → ℝ) : 0 ≤ f ⬝ᵥ (P *ᵥ f) := by
  have h := weighted_sub_sq_eq hP hs f (-f)
  simp only [Pi.neg_apply, sub_neg_eq_add, neg_sq, neg_dotProduct] at h
  linarith only [h, diagonal_le_weighted_add_sq hP hl f]

end SpectralSoundness.Walk

end
