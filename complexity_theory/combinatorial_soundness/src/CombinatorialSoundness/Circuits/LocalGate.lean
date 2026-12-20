/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Local unitary quantum gate

This module defines a single local unitary gate acting on an ordered tuple of distinct qubit wires.

## Role in the argument

`LocalGate` is the instruction unit of quantum circuits evaluated by `circuitMatrix` and used
in the Clifford encoder (`CliffordEncoder`) and constant-depth decoder layer specifications of
`NiceQLTC`.

## Mathematical model

A gate specifies its port count `arity`, an injective wire embedding `ports : Fin arity ↪ wire`
preserving operand order while forbidding duplicate wires, and a unitary matrix in
`Matrix.unitaryGroup (Fin arity → Fin 2) ℂ`. Recording the exact port embedding makes each gate's
active support explicit for parallelism and locality checks.

## Main declarations

- `CombinatorialSoundness.LocalGate`: ordered local qubit unitary gate at specified ports.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- A local unitary gate acting on `arity` distinct qubit wires selected by the ordered
injection `ports`, with unitary action `unitary` on `Fin arity → Fin 2`. -/
structure LocalGate (wire : Type) where
  arity : ℕ
  ports : Fin arity ↪ wire
  unitary : Matrix.unitaryGroup (Fin arity → Fin 2) ℂ

end CombinatorialSoundness

end
