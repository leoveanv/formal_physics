/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Amplification.Alphabet
import SpectralSoundness.PositiveCompleteness
import SpectralSoundness.Positive.Window

/-!
# Transferring both inverse-power promises

Choose the gain before the threshold exponent or the size of the list. The cutoff
absorbs the full price of the same gain. Apply both halves of the comparison to
the output selected by the compiler, including NO inputs above saturation.
-/

public section

namespace SpectralSoundness.Proofs

open Generator Schedule

/-- All sufficiently large inputs with nonempty declared supports satisfy the
two promises at the same parameters, uniformly in the YES exponent. -/
theorem fixed_factor_amplification (k Δ : ℕ) (hk : 2 ≤ k) (R : ℝ) (hR : 1 < R) :
    ∃ (j : ℕ) (hj : 0 < j) (n₀ : ℕ), 3 ≤ n₀ ∧
      R + 1 ≤ (cap k Δ : ℝ) * (↑(2 ^ j : ℕ) : ℝ) ∧
      ∀ (s n : ℕ), 3 < s → n₀ ≤ n →
        let a := 1 / (n : ℝ) ^ s
        let b := 1 / (n : ℝ) ^ 3
        let G := (↑(2 ^ j : ℕ) : ℝ)
        let U := (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2
        let A := U * a
        let B := (cap k Δ : ℝ) * (G * b)
        0 < a ∧ a < b ∧ G * b ≤ 1 ∧ 0 < A ∧ A ≤ b ∧ A < B ∧ B ≤ 1 ∧
        R * (b - a) ≤ B - A ∧
        ∀ (Γ : LocalLiteralLanguage) (H : InputHamiltonianSpec Γ k Δ n),
          (∀ i, 0 < (H.arity i).val) →
          let u := groundEnergy (inputHamiltonian H) / H.M
          let v := (generated H hj).energy
          (u ≤ a → v ≤ A) ∧ (b ≤ u → B ≤ v) := by
  obtain ⟨j, hj, slope, n₀, h₀, small, paid⟩ := exists_factor_schedule k Δ R
  refine ⟨j, hj, n₀, h₀, slope, ?_⟩
  intro s n hs hn a b G U A B
  have hn₃ := h₀.trans hn
  have hG : 0 ≤ G := Nat.cast_nonneg _
  have hU : 0 < U := trial_price_pos k Δ j
  obtain ⟨ha, hab, hgb, hA, hAb, hAB, hB, gap⟩ :=
    inverse_power_window (cap_le_one k Δ) hG hU hR slope hs hn₃
      (Nat.cast_le.mpr (small.trans hn)) (paid.trans (Nat.cast_le.mpr hn))
  refine ⟨ha, hab, hgb, hA, hAb, hAB, hB, gap, ?_⟩
  intro Γ H ports u v
  obtain ⟨_, _, _, _, _, _, _, _, _, lower, upper⟩ :=
    SpectralSoundness.positive_packet_amplification hk hn₃ hj H ports
  exact transfer_window (cap_pos k Δ).le hG hU.le hgb lower upper

end SpectralSoundness.Proofs

end
