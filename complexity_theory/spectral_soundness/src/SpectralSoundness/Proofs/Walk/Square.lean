/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import SpectralSoundness.Walk.AffineEnergy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Gap for translations and unit shears

The affine-square Fourier estimate gives an unnormalized gap of one half for the
doubled shears and their translates. Each axis costs at most nine times the energy
of the unit shear and translation. Together these bounds give a gap of at least
`1 / 18` without normalizing the input function.

* `square_gap` weakens this to the uniform constant `1 / 10000` for the base walk,
  before adding support edges or padding the degree.
-/

public section

namespace SpectralSoundness.Proofs

/-- The four forward unit moves control the squared counting norm of every mean-zero
function. The side starts at two, with multiplicities retained even on that square. -/
theorem square_gap (m : ℕ) (f : ZMod (m + 2) × ZMod (m + 2) → ℝ)
    (hf : ∑ v, f v = 0) :
    (1 / 10000 : ℝ) * ∑ v, f v ^ 2 ≤
      ∑ v : ZMod (m + 2) × ZMod (m + 2),
        ((f (v.1 + 1, v.2) - f v) ^ 2 + (f (v.1, v.2 + 1) - f v) ^ 2 +
          (f (v.1 + v.2, v.2) - f v) ^ 2 + (f (v.1, v.2 + v.1) - f v) ^ 2) := by
  calc
    _ ≤ (1 / 18 : ℝ) * ∑ v, f v ^ 2 :=
      mul_le_mul_of_nonneg_right (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ ≤ _ := by linarith only [Walk.le_affineEnergy m f hf, Walk.affineEnergy_le f]

end SpectralSoundness.Proofs

end
