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

/-!
# Degree-8 affine-square expander spectral bound

This module states the uniform mean-zero Rayleigh-quotient spectral bound for the explicit degree-8
affine-square expander multigraph on `ZMod (t + 1) × ZMod (t + 1)`.

## Role in the argument

`HLWAffineExpander` supplies the explicit constant-degree expander family used by the swap-sampler
host graph and walk schedule. In this library, the bound is proved internally and unconditionally
via 2D discrete Fourier analysis (see `CombinatorialSoundness/Expanders/AffineSquare/`), using only
Lean's standard foundational axioms.

## Mathematical model

In the Margulis graph as presented by Hoory, Linial, and Wigderson (*Expander Graphs and Their
Applications*, Section 8, Construction 8.1), each vertex of `ZMod (t + 1) × ZMod (t + 1)` has
four horizontal moves `x ↦ x ± 2y` and `x ↦ x ± (2y + 1)`, and four vertical moves obtained by
exchanging the coordinates. Distinct labels count separately even if their endpoints coincide.
For every mean-zero real function `f`, the normalized adjacency quadratic form is bounded above
by `(15 / 16) * ∑ v, (f v)^2`. This is a one-sided gap of at least `1 / 16`; the norm estimate
used for sampling is for the lazy walk.

## Main declarations

- `HLWAffineExpander`: uniform `15 / 16` mean-zero Rayleigh bound for all `t`.
-/

public section

namespace CombinatorialSoundness

/-- Uniform mean-zero Rayleigh-quotient upper bound `15 / 16` for the normalized adjacency
operator of the degree-8 affine-square multigraph (Hoory–Linial–Wigderson, Construction 8.1) on
`ZMod (t + 1) × ZMod (t + 1)` for every `t : ℕ`. -/
@[expose] def HLWAffineExpander : Prop :=
  ∀ t : ℕ,
    let V := ZMod (t + 1) × ZMod (t + 1)
    let step : Fin 8 → V → V := fun i v ↦
      let x := v.1
      let y := v.2
      match i.val with
      | 0 => (x + 2*y, y)
      | 1 => (x, y + 2*x)
      | 2 => (x + 2*y + 1, y)
      | 3 => (x, y + 2*x + 1)
      | 4 => (x - 2*y, y)
      | 5 => (x, y - 2*x)
      | 6 => (x - 2*y - 1, y)
      | _ => (x, y - 2*x - 1)
    ∀ f : V → ℝ, (∑ v, f v) = 0 →
      (∑ v, f v * ((∑ i : Fin 8, f (step i v)) / 8)) ≤
        (15 / 16 : ℝ) * ∑ v, (f v)^2

end CombinatorialSoundness

end
