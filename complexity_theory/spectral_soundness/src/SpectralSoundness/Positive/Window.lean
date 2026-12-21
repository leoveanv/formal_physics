/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Amplification.Budget
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

/-!
# Choosing one schedule for all inverse-power promises

The ceiling is fixed before the gain. Only after choosing the exponent do we ask
how large the input must be to absorb the honest cost. One extra inverse power
suffices, so the cutoff is independent of the exponent of the YES promise.

* `exists_factor_schedule` fixes the gain and the size cutoff in that order.
* `inverse_power_window` prices both endpoints and compares normalized gaps.
* `transfer_window` uses saturation only at the NO threshold, never at the
  actual energy of a NO instance.
-/

public section

namespace SpectralSoundness.Schedule

/-- The ceiling is a reciprocal of a positive integer. -/
theorem cap_le_one (k Δ : ℕ) : (cap k Δ : ℝ) ≤ 1 := by
  rw [cap_real]
  exact (div_le_one (by exact_mod_cast capDenominator_pos k Δ :
    0 < (capDenominator k Δ : ℝ))).mpr (by exact_mod_cast capDenominator_pos k Δ)

/-- The honest energy multiplier is independent of the input and strictly positive. -/
theorem trial_price_pos (k Δ j : ℕ) :
    0 < (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2 := by
  have ht := copies_pos k Δ j
  have hF : 0 < fieldSize k Δ j := Nat.two_pow_pos _
  positivity

/-- Select a dyadic gain for a prescribed real factor, then absorb the cost of
that very schedule into one cutoff. Neither choice uses the list or YES exponent. -/
theorem exists_factor_schedule (k Δ : ℕ) (R : ℝ) :
    ∃ j : ℕ, 0 < j ∧ R + 1 ≤ (cap k Δ : ℝ) * (↑(2 ^ j : ℕ) : ℝ) ∧
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ 2 ^ j ≤ n₀ ∧
        (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2 ≤ n₀ := by
  have hc := cap_pos k Δ
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((R + 1) / (cap k Δ : ℝ))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨j + 1, Nat.succ_pos _, ?_, ?_⟩
  · rw [mul_comm, ← div_le_iff₀ hc, Nat.cast_pow, Nat.cast_ofNat]
    exact hj.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  · obtain ⟨m, hm⟩ := exists_nat_gt
      ((copies k Δ (j + 1) : ℝ) * (fieldSize k Δ (j + 1) : ℝ) ^ 2 / 2)
    exact ⟨max (max 3 (2 ^ (j + 1))) m, (le_max_left ..).trans (le_max_left ..),
      (le_max_right ..).trans (le_max_left ..), hm.le.trans (Nat.cast_le.mpr (le_max_right ..))⟩

-- The extra inverse power pays for the whole YES multiplier, however large.
private theorem small_yes {U : ℝ} {n s : ℕ} (hn : 1 < (n : ℝ)) (hs : 3 < s)
    (hU : U ≤ n) : U * (1 / (n : ℝ) ^ s) ≤ 1 / (n : ℝ) ^ 3 := by
  have hn' := zero_lt_one.trans hn
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ ≤ (n : ℝ) * n ^ 3 := mul_le_mul_of_nonneg_right hU (by positivity)
    _ = (n : ℝ) ^ (3 + 1 : ℕ) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hn.le hs

/-- At sufficiently large size, the scheduled NO threshold is unsaturated.
Subtracting the full YES cost still leaves the requested factor. -/
theorem inverse_power_window {c G U R : ℝ} {s n : ℕ} (hc₁ : c ≤ 1)
    (hG : 0 ≤ G) (hU : 0 < U) (hR : 1 < R) (hslope : R + 1 ≤ c * G)
    (hs : 3 < s) (hn : 3 ≤ n) (hGn : G ≤ n) (hUn : U ≤ n) :
    let a := 1 / (n : ℝ) ^ s
    let b := 1 / (n : ℝ) ^ 3
    let A := U * a
    let B := c * (G * b)
    0 < a ∧ a < b ∧ G * b ≤ 1 ∧ 0 < A ∧ A ≤ b ∧ A < B ∧ B ≤ 1 ∧
      R * (b - a) ≤ B - A := by
  intro a b A B
  have hn₁ : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from le_trans (by decide : 2 ≤ 3) hn)
  have hn' := zero_lt_one.trans hn₁
  have ha : 0 < a := one_div_pos.mpr (pow_pos hn' _)
  have hb : 0 < b := one_div_pos.mpr (pow_pos hn' _)
  have hA : A ≤ b := small_yes hn₁ hs hUn
  have hgb : G * b ≤ 1 := by
    rw [show b = 1 / (n : ℝ) ^ 3 from rfl, mul_one_div, div_le_one (by positivity)]
    apply hGn.trans
    simpa only [pow_one] using pow_le_pow_right₀ hn₁.le (by decide : 1 ≤ 3)
  have hB : R * b + b ≤ B := by
    rw [← add_one_mul]
    exact (mul_le_mul_of_nonneg_right hslope hb.le).trans_eq (mul_assoc ..)
  have hr := zero_lt_one.trans hR
  refine ⟨ha, one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ hn₁ hs),
    hgb, mul_pos hU ha, hA, ?_, ?_, ?_⟩
  · exact hA.trans_lt ((lt_add_of_pos_left _ (mul_pos hr hb)).trans_le hB)
  · exact (mul_le_of_le_one_left (mul_nonneg hG hb.le) hc₁).trans hgb
  · exact (mul_le_mul_of_nonneg_left (sub_le_self b ha.le) hr.le).trans
      (le_sub_iff_add_le.mpr ((add_le_add_right hA _).trans hB))

/-- The upper implication uses a trial bound; the lower implication applies
monotonicity before evaluating the cap, even when the true energy saturates. -/
theorem transfer_window {c G U u v a b : ℝ} (hc : 0 ≤ c) (hG : 0 ≤ G) (hU : 0 ≤ U)
    (hgb : G * b ≤ 1) (lower : c * min (G * u) 1 ≤ v) (upper : v ≤ U * u) :
    (u ≤ a → v ≤ U * a) ∧ (b ≤ u → c * (G * b) ≤ v) := by
  refine ⟨fun h ↦ upper.trans (mul_le_mul_of_nonneg_left h hU), fun h ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (le_min (mul_le_mul_of_nonneg_left h hG) hgb) hc).trans lower

end SpectralSoundness.Schedule

end
