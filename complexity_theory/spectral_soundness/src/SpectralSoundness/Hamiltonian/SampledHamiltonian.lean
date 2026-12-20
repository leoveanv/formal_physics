/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.ProjectorEnsemble
public import SpectralSoundness.Hamiltonian.EmbedProjector
public import Mathlib.Algebra.Star.BigOperators

/-!
# Hamiltonian of a normalized check list

On a unit vector the energy is the mean rejection probability, with each check embedded
on its declared sites. The weights already sum to one, so there is no further division by
the number of checks. This convention applies both to a single block of packet checks and
to checks that reject if any aligned copy rejects the same row.

* `sampledHamiltonian` takes the real weighted sum of embedded projectors. Each summand is
  Hermitian, so the result can be passed directly to `groundEnergy`.

The construction is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

public section

namespace SpectralSoundness

/-- The Hermitian expectation operator `∑ i, H.weight i • embedProjector (H.layout.wires i)
(H.term i)` of a normalized projective check ensemble `H`, with no extra rescaling beyond the
ensemble's probability weights. -/
@[expose] noncomputable def sampledHamiltonian {n q k g M : ℕ}
    (H : ProjectorEnsemble n q k g M) : {A : QuditOperator q (Fin n) // A.IsHermitian} :=
  let P := fun i ↦ embedProjector (H.layout.wires i) (H.term i)
  ⟨∑ i, H.weight i • (P i).1, isSelfAdjoint_sum Finset.univ fun i _ ↦
    (P i).2.1.smul (IsSelfAdjoint.all (H.weight i))⟩

end SpectralSoundness

end
