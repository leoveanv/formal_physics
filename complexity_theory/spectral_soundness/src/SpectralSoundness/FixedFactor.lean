/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Amplification.Alphabet
import SpectralSoundness.Proofs.FixedFactor

/-!
# Any fixed amplification factor for inverse-power thresholds

Choose one positive exponent after fixing the input bounds and desired gain.
Its upper cost can be very large, but is independent of the number of input
qubits. Above a single cutoff the YES cost fits below the old NO threshold
while the amplified NO threshold has not yet reached saturation.

The actual input and interpreted output are those of positive_packet_amplification.
The exponent of the YES promise may be chosen after the size cutoff. This is
a one-step statement, not an iteration or a claim about circuit hardness.
-/

public section

namespace SpectralSoundness

open Generator Schedule

/-- One gain and one cutoff work for every integer YES exponent above three.
All thresholds are specified independently of the input energy and witness. -/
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
          (u ≤ a → v ≤ A) ∧ (b ≤ u → B ≤ v) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.fixed_factor_amplification k Δ hk R hR
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
