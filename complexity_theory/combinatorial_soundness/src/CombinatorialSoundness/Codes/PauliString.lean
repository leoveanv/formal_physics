/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.QuditOperator
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Unsigned tensor products of single-qubit Pauli operators

This module constructs the matrix of an `arity`-qubit Pauli string indexed by `Fin 4` labels.

## Role in the argument

`pauliString` is the basis building block for `signedPauli`, `StabilizerCode`,
`CliffordEncoder`, `CSSCode`, and `NiceQLTC`.

## Mathematical model

Labels `0, 1, 2, 3 : Fin 4` correspond to the standard single-qubit Pauli matrices `I, X, Y, Z`
respectively. The matrix entry at computational basis states `row, col : Fin arity → Fin 2` is
the tensor product `∏ j, basis (p j) (row j) (col j)`. Global phase factors (`±1, ±i`) are
handled separately by `signedPauli`.

## Main declarations

- `CombinatorialSoundness.pauliString`: unsigned `arity`-qubit Pauli tensor product operator.
-/

public section

namespace CombinatorialSoundness

/-- Unsigned `arity`-qubit Pauli tensor product indexed by `p : Fin arity → Fin 4`, where
`0, 1, 2, 3` denote `I, X, Y, Z` respectively. Global phases are represented separately via
`signedPauli`. -/
@[expose] noncomputable def pauliString {arity : ℕ} (p : Fin arity → Fin 4) :
    QuditOperator 2 (Fin arity) :=
  let basis : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
  Matrix.of fun row col ↦ ∏ j, basis (p j) (row j) (col j)

end CombinatorialSoundness

end
