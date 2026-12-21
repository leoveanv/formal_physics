/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Positive.Adapted
public import SpectralSoundness.Generator.LinearInput
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Reduction.LiteralClock
import SpectralSoundness.Proofs.ClockedPromotion

/-!
# Scalar promotion from the original tape

The first machine reads the original bit string, tags every literal and
adds a private unary port precisely on empty supports. The literal payloads
remain raw bits. The second machine is the unchanged table compiler running
on the first machine's exact answer. A common polynomial bounds both clocks
together in the length of the original explicit tape.

This is a sequence of two programs, not a claim about a compiler for arbitrary
composition of bit-RAM programs.
-/

public section

namespace SpectralSoundness

open Generator Input Polynomial

/-- One total bit-RAM emits the exact promoted input for all valid lists.
The two sequential clock budgets are bounded by one original-length polynomial. -/
theorem clocked_scalar_promotion (k : ℕ) (hk : 2 ≤ k) :
    ∃ (S : PolyTime) (P : ℕ[X]), ∀ (Γ : LocalLiteralLanguage) (Δ n : ℕ)
      (H : InputHamiltonianSpec Γ k Δ n),
      let x := encodeInput H
      let K := promoteScalars H hk
      let y := encodeInput K
      let cost := S.C * (x.length + 1) ^ S.d
      runBitRam S.prog x cost = some y ∧
      y.length ≤ cost ∧ cost + dictionaryClock k y.length ≤ P.eval x.length ∧
      runBitRam (tableCompiler k).prog y (dictionaryClock k y.length) =
        some (inputTables K).encode ∧
      groundEnergy (inputHamiltonian K) / K.M = groundEnergy (inputHamiltonian H) / H.M :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.clocked_scalar_promotion k hk
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
