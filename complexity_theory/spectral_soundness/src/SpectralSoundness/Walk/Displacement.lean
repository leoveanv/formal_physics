/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing finite permutation walks

For a permutation `p`, the counting norm of the change in a real function is the square
root of `moveEnergy f p`. Composing moves concatenates paths, and reindexing at a path's
intermediate vertex preserves this norm. No regularity or distinctness of the moves is
needed beyond each being a permutation.

* `moveEnergy_pair_le` compares a double step and a translated double step with the
  original step and translation. The factor nine is uniform over both coordinate axes.
* `four_moveEnergy_eq` identifies the four forward energies with eight times the
  normalized Laplacian form of the walk that also includes the four reverse moves.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {V : Type*} [Fintype V]

/-- Squared counting norm of the displacement due to one labelled forward move.
Repeated labels in a walk contribute separate summands. -/
@[expose] noncomputable def moveEnergy (f : V → ℝ) (p : V ≃ V) : ℝ :=
  ∑ v, (f (p v) - f v) ^ 2

-- Cauchy–Schwarz bounds the cross term in the counting norm triangle inequality.
private lemma sqrt_sum_add_sq_le (a b : V → ℝ) :
    √(∑ v, (a v + b v) ^ 2) ≤ √(∑ v, a v ^ 2) + √(∑ v, b v ^ 2) := by
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [add_sq, mul_assoc, sum_add_distrib, ← mul_sum]
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ a b) (by norm_num)) _) _

-- The second change is sampled at the images of the first permutation.
private lemma sqrt_moveEnergy_trans_le (f : V → ℝ) (p q : V ≃ V) :
    √(moveEnergy f (p.trans q)) ≤ √(moveEnergy f p) + √(moveEnergy f q) := by
  have h := sqrt_sum_add_sq_le (fun v ↦ f (p v) - f v) (fun v ↦ f (q (p v)) - f (p v))
  rw [p.sum_comp (fun v ↦ (f (q v) - f v) ^ 2)] at h
  simpa only [moveEnergy, Equiv.trans_apply, sub_add_sub_cancel'] using h

-- The slack between the two sides is the sum of (a - 2b)² and 4b².
private lemma pair_cost_le (a b : ℝ) :
    4 * a ^ 2 + (2 * a + b) ^ 2 ≤ 9 * (a ^ 2 + b ^ 2) := by
  nlinarith only [sq_nonneg (a - 2 * b), sq_nonneg b]

/-- Compare `S²` and `TS²` with `S` and `T`. The two path lengths in counting norm are
at most `2a` and `2a + b`, where `a` and `b` are the original displacement norms. -/
theorem moveEnergy_pair_le (f : V → ℝ) (S T : V ≃ V) :
    moveEnergy f (S.trans S) + moveEnergy f ((S.trans S).trans T) ≤
      9 * (moveEnergy f S + moveEnergy f T) := by
  have hS := sqrt_moveEnergy_trans_le f S S
  rw [← two_mul] at hS
  have hT := (sqrt_moveEnergy_trans_le f (S.trans S) T).trans (add_le_add_left hS _)
  calc
    _ ≤ (2 * √(moveEnergy f S)) ^ 2 + (2 * √(moveEnergy f S) + √(moveEnergy f T)) ^ 2 :=
      add_le_add (Real.sqrt_le_iff.mp hS).2 (Real.sqrt_le_iff.mp hT).2
    _ = 4 * (√(moveEnergy f S)) ^ 2 + (2 * √(moveEnergy f S) + √(moveEnergy f T)) ^ 2 := by
      ring
    _ ≤ 9 * ((√(moveEnergy f S)) ^ 2 + (√(moveEnergy f T)) ^ 2) := pair_cost_le ..
    _ = _ := by
      unfold moveEnergy
      rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

-- In the cross term, reindex one copy at the opposite end of the edge.
private lemma moveEnergy_eq (f : V → ℝ) (p : V ≃ V) :
    moveEnergy f p = 2 * (∑ v, f v ^ 2) -
      (∑ v, f v * f (p v)) - ∑ v, f v * f (p.symm v) := by
  have hinv : ∑ v, f v * f (p.symm v) = ∑ v, f v * f (p v) := by
    exact Fintype.sum_equiv p.symm _ _ fun v ↦ by rw [p.apply_symm_apply, mul_comm]
  rw [hinv]
  simp only [moveEnergy, sub_sq, mul_assoc, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    p.sum_comp (fun v ↦ f v ^ 2), mul_comm (f (p _)) (f _)]
  ring

/-- Four forward energies give the unnormalized eight-move Laplacian form. The inverse
of each label occurs separately, even for an involution or an identity move. -/
theorem four_moveEnergy_eq (f : V → ℝ) (p q r s : V ≃ V) :
    moveEnergy f p + moveEnergy f q + moveEnergy f r + moveEnergy f s =
      8 * ((∑ v, f v ^ 2) - ∑ v, f v *
        ((f (p v) + f (q v) + f (r v) + f (s v) +
          f (p.symm v) + f (q.symm v) + f (r.symm v) + f (s.symm v)) / 8)) := by
  simp only [moveEnergy_eq, ← mul_div_assoc, ← sum_div, mul_add, sum_add_distrib]
  ring

end SpectralSoundness.Walk

end
