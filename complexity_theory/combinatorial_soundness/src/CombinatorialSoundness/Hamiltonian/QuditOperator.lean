/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

/-!
# Local and global qudit operators

This module defines the matrix representation of linear operators acting on finite registers of
`q`-dimensional qudits in the product computational basis.

## Role in the argument

Every local check, embedded projector, unitary circuit, Pauli operator, and Hamiltonian throughout
the library lives in `QuditOperator q ι`. Downstream modules in `Hamiltonian/`, `Circuits/`,
`Codes/`, `Reduction/`, and `SwapSampler/` build all operator algebra on top of this type.

## Mathematical model

A register indexed by a wire type `ι` with local dimension `q` has computational basis
`ι → Fin q`, and operators on it are complex square matrices indexed by this function space. Using
an arbitrary wire index type `ι` allows the same abbreviation to describe both local `k`-wire
check terms (`ι = Fin k`) and global `n`-site Hamiltonians (`ι = Fin n`).

## Main declarations

- `QuditOperator`: complex matrix on the product computational basis `ι → Fin q`.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Linear operator on a register of wires `ι` with `q` computational basis states per wire,
represented as a complex matrix in the product basis `ι → Fin q`. -/
abbrev QuditOperator (q : ℕ) (ι : Type) :=
  Matrix (ι → Fin q) (ι → Fin q) ℂ

end CombinatorialSoundness

end
