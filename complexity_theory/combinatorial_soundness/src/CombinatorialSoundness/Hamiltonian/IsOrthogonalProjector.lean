/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Orthogonal projectors

This module defines the algebraic predicate for orthogonal projection matrices used to model local
quantum constraints.

## Role in the argument

Both input Hamiltonians and output swap-sampler ensembles are built from orthogonal projectors.
Downstream embedding (`EmbedProjector`), ensemble (`ProjectorEnsemble`), and decoder
(`SwapSampler.Decode`) modules certify this predicate on every local check term.

## Mathematical model

For complex matrices we require both Hermiticity (`Pᴴ = P`) and idempotence (`P * P = P`).
These laws give `⟨ψ, P ψ⟩ = ‖P ψ‖²`, so a check has zero rejection probability precisely when
`P ψ = 0`. The separate definition `violatedWeight` counts the full weight of every check
with `P ψ ≠ 0`, however small its rejection probability.

## Main declarations

- `CombinatorialSoundness.IsOrthogonalProjector`: Hermitian and idempotent matrix predicate.
-/

public section

namespace CombinatorialSoundness

/-- A self-adjoint idempotent over a ring with involution. For the complex matrices used in
this library, this is the orthogonal projection onto the range of `P`; its only possible
eigenvalues are `0` and `1`. -/
@[expose] def IsOrthogonalProjector {ι : Type} [Fintype ι] {R : Type} [Ring R]
    [StarRing R] (P : Matrix ι ι R) : Prop :=
  P.IsHermitian ∧ P * P = P

end CombinatorialSoundness

end
