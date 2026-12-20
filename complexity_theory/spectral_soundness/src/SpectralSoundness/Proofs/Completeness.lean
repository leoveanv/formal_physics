/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Block
public import SpectralSoundness.Physical.Padding
public import SpectralSoundness.Physical.Encoding
import SpectralSoundness.Physical.Acceptance
import Mathlib.Tactic.Linarith

/-!
# Passing every physical check with one encoded state

A scalar identity costs at least one in the raw sum, so it cannot occur under the
zero hypothesis. Compressing and padding therefore preserves zero. Take a nonzero
vector in the common kernel and encode it once for all occurrences. Nonvanishing
and acceptance are separate properties: the latter alone would allow the zero vector.

* `packet_completeness` applies the actual encoded-kernel calculation and then
  transports it through repetition at the original sites.
-/

public section

namespace SpectralSoundness.Proofs

open Input

/-- A common zero has a common encoded zero, also for a noncommuting input.
The existence claim is about the final weighted list, not a particular successful sector. -/
theorem packet_completeness {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (hj : 0 < j)
    (hzero : groundEnergy (inputHamiltonian H) = 0) :
    (packetOutput H hj).energy = 0 := by
  classical
  have hc : hasScalarOne H = false := by
    by_contra! h
    have hpos := scalarOne_le_input H (by simpa using h)
    linarith only [hpos, hzero]
  obtain ⟨v, hv, hrows⟩ := (input_groundEnergy_zero_iff_logical H j hc).mp hzero
  let p := plan H j
  have hG := Schedule.gain_ge_two hj
  refine amplify_zero_of_common_kernel H j (packetCheck H hj) (p.encoded v)
    (p.encoded_ne_zero hG hv) ?_
  intro r
  exact p.encoded_kernel hG (plan_proper H j) v hrows (walkLaw H j) r

end SpectralSoundness.Proofs

end
