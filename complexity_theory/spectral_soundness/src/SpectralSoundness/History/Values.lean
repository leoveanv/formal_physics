/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Catalog
public import SpectralSoundness.Compute.Numbers

/-!
# Entry alphabet of the unary-history tests

A projector entry from a propagation row is one half of an identity
or signed gate entry. The algebraic non-rational magnitude is therefore
the square root of two divided by four. A dyadic midpoint bracket
provides a particularly simple approximation: its numerator is odd, even
at precision zero. No real-number comparison is needed by the reader
when the finite catalog has already selected a component.

* `allowed` lists the possible real and imaginary component values.
* `midpoint` selects the rational approximation used for a requested precision.
-/

@[expose] public section

namespace SpectralSoundness.History

/-- All possible real or imaginary component values in the finite catalog. -/
def allowed (x : ℝ) : Prop :=
  x = 0 ∨ x = 1 ∨ x = -1 ∨ x = 1 / 2 ∨ x = -(1 / 2) ∨
    x = Real.sqrt 2 / 4 ∨ x = -(Real.sqrt 2 / 4)

/-- Approximation to the only positive irrational component in the catalog.
The two endpoints are consecutive integers in the scaled square-root problem. -/
def midpoint (p : ℕ) : ℚ :=
  let r := Complexity.ceilRoot (2 * 4 ^ p)
  ((2 * r - 1 : ℕ) : ℚ) / 2 ^ (p + 3)

end SpectralSoundness.History

end
