/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.ViolatedWeight

/-!
# Combinatorial energy lower bound

This module defines the predicate asserting that every unit quantum state violates at least an
`ε`-fraction (by weight) of the checks in a `ProjectorEnsemble`.

## Role in the argument

`HasCombinatorialEnergy` is the soundness predicate in the main combinatorial gap-amplification
theorem: on NO instances of the input local Hamiltonian problem, the swap-sampler output ensemble
satisfies `HasCombinatorialEnergy` with an amplified lower bound `ε`.

## Mathematical model

For every unit vector `ψ`, the checks that annihilate `ψ` have total weight at most `1 - ε`.
Equivalently, `ε ≤ violatedWeight H ψ`. Passing means lying in the kernel of the embedded
projector, not merely in its ground space: the identity has every vector in its ground space
but annihilates no unit vector.

## Main declarations

- `CombinatorialSoundness.HasCombinatorialEnergy`: uniform lower bound `ε` on `violatedWeight H ψ`.
-/

public section

namespace CombinatorialSoundness

/-- Predicate asserting that every unit state `ψ` in `EuclideanSpace ℂ (Fin n → Fin q)`
violates checks of `H` with total probability weight at least `ε`. -/
@[expose] def HasCombinatorialEnergy {n q k g M : ℕ}
    (H : ProjectorEnsemble n q k g M) (ε : ℝ) : Prop :=
  ∀ ψ : EuclideanSpace ℂ (Fin n → Fin q), ‖ψ‖ = 1 → ε ≤ violatedWeight H ψ

end CombinatorialSoundness

end
