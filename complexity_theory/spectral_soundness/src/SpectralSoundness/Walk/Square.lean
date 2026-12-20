/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import SpectralSoundness.Proofs.Walk.Square

/-!
# The unit-shear walk before adding support edges

One unit shear used twice, optionally followed by a translation, gives each forward
move of the affine-square expander. The squared displacements of the two resulting
moves are bounded by nine times the sum for the original shear and translation.
This compares the walks without identifying their different generators.

* `square_gap` bounds the unnormalized Laplacian energy. Each of the four forward
  moves is paired with its inverse, including repeated neighbors on small squares.
-/

public section

namespace SpectralSoundness.Walk

/-- Uniform energy lower bound on mean-zero real functions on squares of side at
least two, with the multiplicities of the two translations and the two unit shears. -/
theorem square_gap (m : ℕ) (f : ZMod (m + 2) × ZMod (m + 2) → ℝ)
    (hf : ∑ v, f v = 0) :
    (1 / 10000 : ℝ) * ∑ v, f v ^ 2 ≤
      ∑ v : ZMod (m + 2) × ZMod (m + 2),
        ((f (v.1 + 1, v.2) - f v) ^ 2 + (f (v.1, v.2 + 1) - f v) ^ 2 +
          (f (v.1 + v.2, v.2) - f v) ^ 2 + (f (v.1, v.2 + v.1) - f v) ^ 2) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.square_gap m f hf
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness.Walk

end
-- FROZEN_ANCHOR_SUFFIX_END
