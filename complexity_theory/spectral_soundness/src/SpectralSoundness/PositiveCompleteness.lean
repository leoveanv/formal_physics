/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Amplification.Alphabet
import SpectralSoundness.Proofs.PositiveCompleteness

/-!
# The two energy estimates for the generated packet ensemble

Every occurrence in the input has a nonempty declared support. Encode the same
ground vector once per seed. The charged vector for one row at one seed controls
all of its active sectors: two distinct sites cannot both contain a majority of
the requested roles of one port. Summing these costs first over colors and then
over the copies of the repeated check bounds the output minimum from above.

The lower estimate uses the repair analysis on the same canonical output. In
particular, the two sides do not refer to different descriptions of the input.
An empty support must be promoted before using this theorem: the scalar shortcut
of the original generator preserves zero but not a small positive energy.
-/

public section

namespace SpectralSoundness

open Generator Schedule

/-- The fixed compiler produces an ensemble with both a capped spectral lower bound
and a linear upper bound. The upper multiplier can depend on the gain, not the input. -/
theorem positive_packet_amplification {k Δ n j : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) (hj : 0 < j)
    {Γ : LocalLiteralLanguage} (H : InputHamiltonianSpec Γ k Δ n)
    (ports : ∀ i, 0 < (H.arity i).val) :
    let A := tableCompiler k
    let x := encodeInput H
    let o := generated H hj
    let u := groundEnergy (inputHamiltonian H) / H.M
    let G := (↑(2 ^ j : ℕ) : ℝ)
    let U := (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2
    ∃ (out : List Bool) (t : InputTables),
      runBitRam A.prog x (A.C * (x.length + 1) ^ A.d) = some out ∧
      parseTables out = some t ∧ interpret Γ k Δ hj t = Part.some o ∧
      o.sites ≤ 4 * n ∧ o.degree ≤ overlap k Δ j ∧
      o.dim ≤ 2 ^ dataWidth k Δ j ∧ (∀ i, 0 < o.checks.weight i) ∧
      (cap k Δ : ℝ) * min (G * u) 1 ≤ o.energy ∧ o.energy ≤ U * u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.positive_packet_amplification hk hn hj H ports
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
