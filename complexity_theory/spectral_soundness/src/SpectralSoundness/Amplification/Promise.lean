/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Amplification.Budget
public import SpectralSoundness.Reduction.Output
import SpectralSoundness.Hamiltonian.EnergyBounds
import SpectralSoundness.Amplification.Thresholds
import Mathlib.Tactic.NormNum

/-!
# Rational endpoints for one amplification step

The output promise is a minimum of two explicit rational numbers. The exponent is
set by the input bounds alone. Only the lower threshold is restricted to the small-gap
window. The actual input energy can be anywhere above it.

* `threshold` computes the lower endpoint without reading a Hamiltonian.
* `threshold_bounds` compares that endpoint both to twice the input promise and to
  the real-valued spectral estimate at the actual energy.
* `threshold_order` turns the scalar minimum bound into an operator inequality
  on the entire output space, with no restriction to encoded states.
-/

public section

namespace SpectralSoundness.Schedule

/-- Rational lower endpoint at the prescribed exponent. Keep the cap even at the
right endpoint of the allowed interval. -/
@[expose] def threshold (k Δ : ℕ) (b : ℚ) : ℚ :=
  cap k Δ * min ((↑(2 ^ doublingExponent k Δ : ℕ) : ℚ) * b) 1

/-- The ceiling is strictly positive in the rational representation. -/
theorem cap_rat_pos (k Δ : ℕ) : 0 < cap k Δ := by
  exact_mod_cast cap_pos k Δ

/-- The gain at the chosen exponent pays the full factor of two below saturation. -/
theorem selected_gain (k Δ : ℕ) :
    2 ≤ (cap k Δ : ℝ) * (↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) := by
  rw [cap_real]
  exact (Thresholds.dyadic_gain _ (capDenominator_pos k Δ)).2.2

/-- Compare the exact rational threshold with the true input minimum. The upper
inequality is monotonicity of the capped function, without a linear-regime assumption. -/
theorem threshold_bounds (k Δ : ℕ) {b : ℚ} (hb : 0 < b) (hcut : b ≤ cap k Δ / 2)
    {u : ℝ} (hu : (b : ℝ) ≤ u) :
    2 * (b : ℝ) ≤ (threshold k Δ b : ℝ) ∧
      (threshold k Δ b : ℝ) ≤
        (cap k Δ : ℝ) * min ((↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) * u) 1 := by
  rw [threshold, Rat.cast_mul, Rat.cast_min, Rat.cast_mul, Rat.cast_natCast, Rat.cast_one]
  constructor
  · exact promise_double k Δ (by exact_mod_cast hb.le) (by exact_mod_cast hcut) le_rfl
  · exact mul_le_mul_of_nonneg_left
      (min_le_min (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)) le_rfl)
      (cap_pos k Δ).le

open scoped ComplexOrder in
/-- At the doubling exponent, the rational target is a lower bound in the positive
semidefinite order. The premise is the scalar comparison at the actual input energy. -/
theorem threshold_order {k Δ : ℕ} (o : Output) {b : ℚ} (hb : 0 < b)
    (hcut : b ≤ cap k Δ / 2) {u : ℝ} (hu : (b : ℝ) ≤ u)
    (h : (cap k Δ : ℝ) * min ((↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) * u) 1 ≤ o.energy) :
    2 * b ≤ threshold k Δ b ∧
      ((sampledHamiltonian o.checks).1 - (threshold k Δ b : ℝ) • 1).PosSemidef := by
  let _ : NeZero o.dim := ⟨by have := o.checks.dim_ge_two; omega⟩
  obtain ⟨lower, upper⟩ := threshold_bounds k Δ hb hcut hu
  exact ⟨by exact_mod_cast lower,
    (Hamiltonian.le_groundEnergy_iff (sampledHamiltonian o.checks) _).mp (upper.trans h)⟩

end SpectralSoundness.Schedule

end
