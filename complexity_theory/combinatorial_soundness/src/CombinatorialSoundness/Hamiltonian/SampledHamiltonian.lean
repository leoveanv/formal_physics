/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.ProjectorEnsemble
public import CombinatorialSoundness.Hamiltonian.EmbedProjector
public import Mathlib.Algebra.Star.BigOperators

/-!
# Sampled local Hamiltonian

This module forms the Hermitian expectation operator associated with a normalized
`ProjectorEnsemble`.

## Role in the argument

`sampledHamiltonian` forms the weighted operator whose ground energy appears in the output
completeness clause. `DecodedHamiltonian` stores the ensemble, not a second, unweighted sum.

## Mathematical model

Given `H : ProjectorEnsemble n q k g M`, `sampledHamiltonian H` embeds each local projector
onto its declared ports and takes the real convex combination weighted by `H.weight`. Because
each weight is real and each embedded term is Hermitian, the sum is canonically Hermitian. No
extra rescaling factor is introduced on top of the already normalized weights.

## Main declarations

- `sampledHamiltonian`: Hermitian expectation operator of a `ProjectorEnsemble`.
-/

public section

namespace CombinatorialSoundness

/-- The Hermitian expectation operator `∑ i, H.weight i • embedProjector (H.layout.wires i)
(H.term i)` of a normalized projective check ensemble `H`, with no extra rescaling beyond the
ensemble's probability weights. -/
@[expose] noncomputable def sampledHamiltonian {n q k g M : ℕ}
    (H : ProjectorEnsemble n q k g M) : {A : QuditOperator q (Fin n) // A.IsHermitian} :=
  let P := fun i ↦ embedProjector (H.layout.wires i) (H.term i)
  ⟨∑ i, H.weight i • (P i).1, isSelfAdjoint_sum Finset.univ fun i _ ↦
    (P i).2.1.smul (IsSelfAdjoint.all (H.weight i))⟩

end CombinatorialSoundness

end
