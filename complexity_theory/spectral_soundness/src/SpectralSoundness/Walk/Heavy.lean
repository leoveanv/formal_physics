/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting heavy wires

The variance estimate is a bound on a uniform average, whereas deletion charges whole
wires. Every wire strictly above the light threshold contributes at least the square of
half that threshold to the sum of deviations once the mean is small enough.

* `heavy_card_mul_sq_le` gives the counting inequality without division.
* `heavy_fraction_le` uses the variance and deletion bounds to retain the inverse walk
  length in the fraction of heavy wires.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {V : Type} [Fintype V] {η q : ℝ}

/-- Count only strict threshold violations: equality remains on the light side.
The center need not be the exact mean for the counting argument. -/
theorem heavy_card_mul_sq_le (f : V → ℝ) (hη : 0 ≤ η) (hq : q ≤ η / 2) :
    ((univ.filter fun x ↦ η < f x).card : ℝ) * (η / 2) ^ 2 ≤ ∑ x, (f x - q) ^ 2 := by
  let s := univ.filter fun x ↦ η < f x
  calc
    _ = ∑ _x ∈ s, (η / 2) ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ s, (f x - q) ^ 2 := by
      apply sum_le_sum
      intro x hx
      have h := (mem_filter.mp hx).2
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hq, h]) _
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _

/-- Under the small-deletion cutoff, a normalized second moment of at most `Cᵥ q / G`
costs at most `4 Cᵥ q / (η² G)` in heavy wires. -/
theorem heavy_fraction_le {f : V → ℝ} {C₀ Cᵥ δ : ℝ} {G : ℕ}
    (hη : 0 < η) (hC : 0 < C₀) (hδ : δ ≤ η / (2 * C₀)) (hq : q ≤ C₀ * δ)
    (hvar : (∑ x, (f x - q) ^ 2) / Fintype.card V ≤ Cᵥ * q / G) :
    ((univ.filter fun x ↦ η < f x).card : ℝ) / Fintype.card V ≤
      4 * Cᵥ * q / (η ^ 2 * G) := by
  have hsmall : q ≤ η / 2 := by
    linarith only [hq, (le_div_iff₀ (by positivity)).mp hδ]
  have hcount := heavy_card_mul_sq_le f hη.le hsmall
  -- Apply the same uniform normalization to both sides of the counting inequality.
  calc
    _ ≤ Cᵥ * q / G / (η / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity), div_mul_eq_mul_div]
      exact (div_le_div_of_nonneg_right hcount (Nat.cast_nonneg _)).trans hvar
    _ = _ := by
      simp only [div_eq_mul_inv, mul_inv_rev, ← inv_pow, inv_inv]
      ring

end SpectralSoundness.Walk

end
