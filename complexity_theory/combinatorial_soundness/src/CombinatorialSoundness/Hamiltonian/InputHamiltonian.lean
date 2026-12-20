/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.InputProjector
public import Mathlib.Algebra.Star.BigOperators

/-!
# Unweighted input local Hamiltonian

This module sums the global orthogonal projectors of an `InputHamiltonianSpec` into a single
Hermitian operator on `n` qubits.

## Role in the argument

`inputHamiltonian H` is the semantic input Hamiltonian whose ground energy is bounded in the YES
and NO promises of the combinatorial gap-amplification theorem.

## Mathematical model

The operator is the *unweighted* sum `∑ i, inputProjector H i` (not divided by `H.M`), matching
the convention that the combinatorial gap-amplification guarantee tests exact frustration-freeness
`Ein = 0` against normalized energy density `Ein / H.M = u` (with `Ein = groundEnergy
(inputHamiltonian H)`) before normalization into an output `ProjectorEnsemble`.

## Main declarations

- `CombinatorialSoundness.inputHamiltonian`: unweighted Hermitian sum of all projectors in `H`.
-/

public section

namespace CombinatorialSoundness

/-- Unweighted Hermitian sum `∑ i, (inputProjector H i).1` of the local projectors specified by
`H`. Energies of this operator are raw sums rather than normalized energy densities. -/
@[expose] noncomputable def inputHamiltonian {Γ : LocalLiteralLanguage} {k din n : Nat}
    (H : InputHamiltonianSpec Γ k din n) : {A : QuditOperator 2 (Fin n) // A.IsHermitian} :=
  ⟨∑ i, (inputProjector H i).1,
    isSelfAdjoint_sum Finset.univ (fun i _ ↦ (inputProjector H i).2.1)⟩

end CombinatorialSoundness

end
