/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.QuditOperator
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Logic.Equiv.Set

/-!
# Ordered subsystem embedding

This module lifts a local operator acting on a subset of wires to the full global register by
tensoring with the identity on all complementary wires.

## Role in the argument

`embedOperator` is the canonical bridge from local check operators and local gates to global
operators in `EmbedProjector`, `ViolatedWeight`, `CircuitMatrix`, and the swap-sampler
completeness and soundness proofs.

## Mathematical model

Given an injective placement `place : localWire ↪ wire`, the global computational basis
`wire → Fin q` splits via `Equiv.piEquivPiSubtypeProd` into assignments on the range of
`place` (reindexed back to `localWire` by `place`) and assignments on the complement. The
embedded operator is then `A ⊗ₖ 1` reindexed back to global coordinates. Because the identity
acts strictly on complementary wires, the order of active ports in `place` is faithfully
preserved.

## Main declarations

- `embedOperator`: lift a local `QuditOperator` to a global register via `place`.
-/

public section

open scoped Kronecker

namespace CombinatorialSoundness

/-- Lift a local operator `A` on `localWire` to the global register `wire` along the ordered
injection `place`, acting as `A` on the active ports and as the identity on all complementary
wires. -/
@[expose] noncomputable def embedOperator {q : ℕ} {localWire wire : Type}
    (place : localWire ↪ wire) (A : QuditOperator q localWire) : QuditOperator q wire := by
  classical
  -- Split global basis assignments into active wires (range of `place`) and complement.
  let split := Equiv.piEquivPiSubtypeProd (· ∈ Set.range place) (fun _ ↦ Fin q)
  let active := (Equiv.ofInjective place place.injective).symm.arrowCongr (Equiv.refl (Fin q))
  let basis := split.trans (active.prodCongr (Equiv.refl _))
  exact (A ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix basis basis

end CombinatorialSoundness

end
