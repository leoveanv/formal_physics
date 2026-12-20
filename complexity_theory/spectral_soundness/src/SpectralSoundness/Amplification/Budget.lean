/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Amplification.Parameters
public import SpectralSoundness.Repetition.Transfer
import SpectralSoundness.Amplification.Thresholds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Verifying the two prices and the fixed-gain promise

All integer schedules are kept symbolic. In particular the probe count is exactly the
gain parameter times the price of residual energy. The other price, for a deletion, is
independent of the gain. Taking a maximum before reciprocating bounds the ceiling by
both half the deletion radius and the reciprocal of twice the total hard cost.

* `fieldSize_eq` identifies the number of labels with the common walk denominator.
* `scheduled_bound_of_repair` specializes the reserve argument to these integer prices.
* `promise_double` checks the actual capped threshold at the chosen exponent. It does
  not require that the true input energy stays below the promise threshold.
-/

public section

namespace SpectralSoundness.Schedule

/-- Loop padding leaves at least half the total transition weight at the source. -/
theorem degree_bound (k Δ : ℕ) :
    2 * (8 + (k - 1) * (Δ + 1)) ≤ degree k Δ :=
  Nat.le_pow_clog (by decide : 1 < 2) _

/-- The base graph alone requires room for eight moves and eight lazy steps. -/
theorem degree_ge (k Δ : ℕ) : 16 ≤ degree k Δ := by
  have := degree_bound k Δ
  omega

/-- Each field symbol is represented by a full binary word, with exactly as many
labels as the length-averaged denominator requires. -/
theorem fieldSize_eq (k Δ j : ℕ) :
    fieldSize k Δ j = 2 ^ j * degree k Δ ^ (2 ^ j) := by
  rw [fieldSize, fieldBits, degree, Nat.mul_comm (2 ^ j) (stepBits k Δ), pow_add, pow_mul]

/-- There are enough distinct labels for the polynomial evaluation slopes. -/
theorem roles_le_fieldSize (k Δ j : ℕ) : roles j ≤ fieldSize k Δ j := by
  have hd : 2 ≤ degree k Δ := le_trans (by decide : 2 ≤ 16) (degree_ge k Δ)
  have he := hd.trans (Nat.le_self_pow (by positivity : 2 ^ j ≠ 0) (degree k Δ))
  rw [roles, fieldSize_eq]
  exact (Nat.sub_le _ _).trans ((Nat.mul_comm _ _).le.trans (Nat.mul_le_mul_left _ he))

/-- The deletion threshold has strictly positive denominator whenever the locality
bound is positive. -/
theorem deletionDenominator_pos {k : ℕ} (hk : 0 < k) (Δ : ℕ) :
    0 < deletionDenominator k Δ := by
  unfold deletionDenominator damageFactor lightDenominator degree
  positivity

/-- The ceiling is never zero because its integer denominator is at least two. -/
theorem capDenominator_pos (k Δ : ℕ) : 0 < capDenominator k Δ := by
  unfold capDenominator
  exact lt_of_lt_of_le (by positivity : 0 < 2 * (hardPrice k Δ + 1)) (le_max_right _ _)

/-- The rational endpoint and the real spectral comparison use the same reciprocal. -/
theorem cap_real (k Δ : ℕ) : (cap k Δ : ℝ) = 1 / (capDenominator k Δ : ℝ) := by
  rw [cap, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]

/-- Positivity is uniform in the exponent, which does not enter the denominator. -/
theorem cap_pos (k Δ : ℕ) : 0 < (cap k Δ : ℝ) := by
  rw [cap_real]
  exact one_div_pos.mpr (Nat.cast_pos.mpr (capDenominator_pos k Δ))

/-- Even when a deletion exceeds the repair radius, its mass pays for the ceiling. -/
theorem cap_le_half_radius {k : ℕ} (hk : 0 < k) (Δ : ℕ) :
    (cap k Δ : ℝ) ≤ 1 / (deletionDenominator k Δ : ℝ) / 2 := by
  have hr : (0 : ℝ) < deletionDenominator k Δ := Nat.cast_pos.mpr (deletionDenominator_pos hk Δ)
  rw [cap_real, div_div, mul_comm (deletionDenominator k Δ : ℝ)]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast (le_max_left (2 * deletionDenominator k Δ) (2 * (hardPrice k Δ + 1))))

/-- In the small-deletion branch the cap also bounds the slope loss. -/
theorem cap_le_slope (k Δ : ℕ) :
    (cap k Δ : ℝ) ≤ 1 / (2 * ((hardPrice k Δ : ℝ) + 1)) := by
  rw [cap_real]
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (le_max_right (2 * deletionDenominator k Δ) (2 * (hardPrice k Δ + 1)))

/-- At least one probe is allocated for each color. -/
theorem probes_pos {k : ℕ} (hk : 0 < k) (Δ j : ℕ) :
    1 ≤ 2 ^ j * softPrice k Δ j := by
  have hr : 0 < roles j := by
    have := Nat.two_pow_pos j
    unfold roles
    omega
  unfold softPrice fieldSize
  change 0 < _
  positivity

/-- Probe blocks plus the reserved copy always supply a nonempty repetition. -/
theorem copies_pos (k Δ j : ℕ) : 0 < copies k Δ j :=
  Nat.add_pos_left Nat.one_pos _

/-- Given the explicit one-block inequality for every deletion and survivor, no
additional volume or color factor occurs in the lower bound for the repeated list. -/
theorem scheduled_bound_of_repair {k Δ j n q M : ℕ} [NeZero q] (hk : 2 ≤ k)
    (H : ProjectorEnsemble n q 2 (overlap k Δ j) M) (u : ℝ)
    (hrepair : ∀ (D : Finset (Fin M)) (β : Type) [Fintype β]
        (ψ : Matrix (Fin n → Fin q) β ℂ), mass ψ = 1 →
        (∑ i ∈ D, H.weight i) ≤ 1 / (deletionDenominator k Δ : ℝ) →
      u ≤ (hardPrice k Δ : ℝ) * (∑ i ∈ D, H.weight i) / (↑(2 ^ j : ℕ) : ℝ) +
        (softPrice k Δ j : ℝ) * ∑ i ∈ Dᶜ, H.weight i *
          mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ)) :
    (cap k Δ : ℝ) * min ((↑(2 ^ j : ℕ) : ℝ) * u) 1 ≤
      groundEnergy (sampledHamiltonian (Repetition.repeatedEnsemble H (copies_pos k Δ j))) := by
  have hk' : 0 < k := by omega
  exact Repetition.spectral_bound_of_repair H (probes_pos hk' Δ j) (by positivity)
    (Nat.cast_nonneg _) (cap_pos k Δ).le (cap_le_half_radius hk' Δ) (cap_le_slope k Δ)
    (by rw [Nat.cast_mul]) hrepair

/-- The first dyadic parameter that pays twice the reciprocal cap is at least two. -/
theorem doublingExponent_pos (k Δ : ℕ) : 0 < doublingExponent k Δ := by
  have := capDenominator_pos k Δ
  exact Nat.clog_pos (by decide : 1 < 2) (by omega)

/-- For every promised lower endpoint at most half the cap, doubling survives clipping,
including when the true energy is already in the saturated regime. -/
theorem promise_double (k Δ : ℕ) {b u : ℝ} (hb : 0 ≤ b) (hcut : b ≤ (cap k Δ : ℝ) / 2)
    (hu : b ≤ u) :
    2 * b ≤ (cap k Δ : ℝ) * min ((↑(2 ^ doublingExponent k Δ : ℕ) : ℝ) * u) 1 := by
  refine Thresholds.double_le_capped (cap_pos k Δ).le (by positivity) ?_ hb hcut hu
  rw [cap_real]
  exact (Thresholds.dyadic_gain _ (capDenominator_pos k Δ)).2.2

end SpectralSoundness.Schedule

end
