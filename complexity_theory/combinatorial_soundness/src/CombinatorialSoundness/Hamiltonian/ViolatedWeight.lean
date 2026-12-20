/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.ProjectorEnsemble
public import CombinatorialSoundness.Hamiltonian.EmbedOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Combinatorial violated weight of a quantum state

This module defines the total probability mass of checks in a `ProjectorEnsemble` that do not
annihilate a given state vector `ψ`.

## Role in the argument

`violatedWeight` is the core metric for combinatorial soundness (`HasCombinatorialEnergy`),
quantifying the fraction of local checks violated by an arbitrary unit state `ψ`.

## Mathematical model

Unlike average spectral energy `⟨ψ, H ψ⟩ = ∑ i, wᵢ ‖Pᵢ ψ‖²`, combinatorial violated weight counts
the full sampling weight `H.weight i` of every check `i` for which `Pᵢ ψ ≠ 0`, regardless of
how small the nonzero amplitude `‖Pᵢ ψ‖` may be. This captures the quantum analogue of the
fraction of unsatisfied constraints in classical PCPs.

## Main declarations

- `CombinatorialSoundness.violatedWeight`: total weight of checks with nonzero action on `ψ`.
-/

public section

namespace CombinatorialSoundness

/-- Total probability weight of checks in `H` that act nontrivially on `ψ` (i.e., where
`embedOperator (H.layout.wires j) (H.term j).1` does not annihilate `ψ`). This measures the
probability of a violated check rather than expected spectral energy. -/
@[expose] noncomputable def violatedWeight {n q k g M : ℕ}
    (H : ProjectorEnsemble n q k g M) (ψ : EuclideanSpace ℂ (Fin n → Fin q)) : ℝ := by
  classical
  exact ∑ i ∈ Finset.univ.filter (fun j ↦
    (embedOperator (H.layout.wires j) (H.term j).1).mulVec ψ ≠ 0), H.weight i

end CombinatorialSoundness

end
