/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Positive.PromotionLayout
public import SpectralSoundness.Reduction.LiteralClock
import SpectralSoundness.Proofs.TaggedReader

/-!
# Entry queries after scalar promotion

The promoted language uses an extra tag to distinguish an original
nonempty occurrence from a scalar moved to its own wire. A reader must
handle both cases. It cannot simply forward the tagged payload to the
original machine.
-/

public section

namespace SpectralSoundness

open Input

/-- The original entry promise yields a total reader for all promised positive
arities of the tagged language up to the same locality bound. -/
theorem promoted_reader {Γ : LocalLiteralLanguage} {k : ℕ} (reader : Γ.Reader k) :
    Nonempty ((promotedLanguage Γ).Reader k) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.promoted_reader reader
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
