/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Orthogonal rejection projectors

Both a local check and its embedding must be orthogonal projectors. For complex matrices,
self-adjointness and idempotence turn the expectation on a unit vector into the squared norm
of the rejected component. Thus the energy records the probability of rejection.

* `IsOrthogonalProjector` states the two matrix identities used by `embedProjector` and
  `projector_expectation`. It imposes no commutation condition between checks.

The predicate is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

public section

namespace SpectralSoundness

/-- A self-adjoint idempotent over a ring with involution. For the complex matrices used in
this library, this is the orthogonal projection onto the range of `P`; its only possible
eigenvalues are `0` and `1`. -/
@[expose] def IsOrthogonalProjector {ι : Type} [Fintype ι] {R : Type} [Ring R]
    [StarRing R] (P : Matrix ι ι R) : Prop :=
  P.IsHermitian ∧ P * P = P

end SpectralSoundness

end
