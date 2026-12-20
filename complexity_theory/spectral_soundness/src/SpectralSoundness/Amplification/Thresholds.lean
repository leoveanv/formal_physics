/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Paying for residual energy before applying the ceiling

A deletion has two prices. The first is its mass, charged once. The second is the
remaining energy at the original prices, multiplied by the number of probes per color.
The probe count can absorb the entire gain-dependent coefficient in the second price.
The ceiling must instead be fixed before the gain is chosen.

* `cap_of_charges` is the scalar comparison after both physical estimates are available.
  It neither constructs a decoder nor selects a reserve.
* `dyadic_gain` chooses an integer power of two using only the reciprocal ceiling.
* `double_le_capped` keeps the constant branch of the minimum, including the endpoint.
-/

public section

namespace SpectralSoundness.Thresholds

-- The two prices are controlled for the same deletion. Multiplication by G cancels
-- its hard denominator, whereas the soft term is covered by the probes.
private theorem scale_charges {G s A C δ ε u p : ℝ} (hG : 0 < G)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hprobes : G * C ≤ s) (hcost : δ + s * ε ≤ 2 * p)
    (hsmall : u ≤ A * δ / G + C * ε) :
    G * u ≤ 2 * (A + 1) * p := by
  have hd := (le_add_of_nonneg_right (mul_nonneg hs hε)).trans hcost
  have he := (le_add_of_nonneg_left hδ).trans hcost
  calc
    G * u ≤ G * (A * δ / G + C * ε) := mul_le_mul_of_nonneg_left hsmall hG.le
    _ = A * δ + G * C * ε := by rw [mul_add, mul_div_cancel₀ _ hG.ne', mul_assoc G C]
    _ ≤ A * (2 * p) + 2 * p := add_le_add (mul_le_mul_of_nonneg_left hd hA)
      ((mul_le_mul_of_nonneg_right hprobes hε).trans he)
    _ = 2 * (A + 1) * p := by
      rw [← mul_assoc, mul_comm A (2 : ℝ), mul_add, mul_one, add_mul]

/-- Scalar implication for one jointly priced deletion and survivor. The repair estimate
is required only through the deletion threshold. The two restrictions on c permit it
to be chosen without knowing G, C or s. -/
theorem cap_of_charges {G s A C δ₀ δ ε u p c : ℝ}
    (hG : 0 < G) (hs : 0 ≤ s) (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hc : 0 ≤ c) (hcut : c ≤ δ₀ / 2) (hslope : c ≤ 1 / (2 * (A + 1)))
    (hprobes : G * C ≤ s) (hcost : δ + s * ε ≤ 2 * p)
    (hrepair : δ ≤ δ₀ → u ≤ A * δ / G + C * ε) :
    c * min (G * u) 1 ≤ p := by
  have hd := (le_add_of_nonneg_right (mul_nonneg hs hε)).trans hcost
  rcases le_total δ δ₀ with h | h
  · have hp : 0 ≤ p := by linarith only [hδ, hd]
    have hscale := scale_charges hG hs hA hδ hε hprobes hcost (hrepair h)
    have hfactor := (le_div_iff₀ (by positivity : 0 < 2 * (A + 1))).mp hslope
    calc
      c * min (G * u) 1 ≤ c * (2 * (A + 1) * p) :=
        mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hscale) hc
      _ = c * (2 * (A + 1)) * p := (mul_assoc _ _ _).symm
      _ ≤ p := mul_le_of_le_one_left hp hfactor
  · exact (mul_le_of_le_one_right hc (min_le_right _ _)).trans
      (by linarith only [hcut, h, hd])

/-- When the ceiling is the reciprocal of a positive integer D, the smallest power
of two at least twice D has gain at least two after rescaling. -/
theorem dyadic_gain (D : ℕ) (hD : 0 < D) :
    let j := Nat.clog 2 (2 * D)
    2 ≤ 2 ^ j ∧ (∀ i < j, 2 ^ i < 2 * D) ∧
      2 ≤ (1 / (D : ℝ)) * (↑(2 ^ j : ℕ) : ℝ) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (2 * D)
  refine ⟨le_trans (by omega : 2 ≤ 2 * D) h, fun _ hi ↦ Nat.pow_lt_of_lt_clog hi, ?_⟩
  rw [one_div, inv_mul_eq_div]
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < D)).mpr
  exact_mod_cast h

/-- The factor-two promise holds even if the actual input exceeds the linear regime.
Only the promised lower threshold b, not the actual energy u, is restricted by c / 2. -/
theorem double_le_capped {c G b u : ℝ} (hc : 0 ≤ c) (hG : 0 ≤ G)
    (hgain : 2 ≤ c * G) (hb : 0 ≤ b) (hcut : b ≤ c / 2) (hu : b ≤ u) :
    2 * b ≤ c * min (G * u) 1 := by
  rw [mul_min_of_nonneg _ _ hc, mul_one, ← mul_assoc]
  exact le_min (mul_le_mul hgain hu hb (mul_nonneg hc hG)) (by linarith only [hcut])

end SpectralSoundness.Thresholds

end
