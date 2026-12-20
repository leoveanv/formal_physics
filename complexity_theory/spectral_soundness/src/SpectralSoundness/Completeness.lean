/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Physical.Padding
public import SpectralSoundness.Physical.Encoding
import SpectralSoundness.Proofs.Completeness

/-!
# An exact zero witness

A common input zero is padded and tensored over all pairs of field elements. Polynomial
sharing preserves its superpositions because the recovered logical symbol factors from
one fixed entangled remainder. Equal-amplitude placements move labels and payloads
together. All symmetry tests and every activated color test accept the same state.

* `packet_completeness` proves exact zero for the repeated packet output. No preparation
  procedure for the input zero and no commutation between different colors is required.
-/

public section

namespace SpectralSoundness

open Input

/-- A common zero has a common encoded zero, also for a noncommuting input.
The existence claim is about the final weighted list, not a particular successful sector. -/
theorem packet_completeness {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j)
    (hzero : groundEnergy (inputHamiltonian H) = 0) :
    (packetOutput H hj).energy = 0 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.packet_completeness H hj hzero
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
