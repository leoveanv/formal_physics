/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.ProjectorEnsemble
public import SpectralSoundness.Hamiltonian.SampledHamiltonian
public import SpectralSoundness.Hamiltonian.GroundEnergy

/-!
# The Hamiltonian denoted by an output description

The support and local matrix of each check live in the same ensemble. The index of an
occurrence determines its price, so two equal projectors still count separately. The
locality index is fixed at two sites, not two qubits.

* `Output` packages the actual register and check counts with the ensemble.
* `Output.energy` minimizes the weighted mean rejection over the full register.
-/

@[expose] public section

namespace SpectralSoundness

/-- A two-site check list together with its resource indices. These indices are a
description of a finite register, not a certificate of any amplification bound. -/
structure Output where
  /-- Number of physical sites. -/
  sites : ℕ
  /-- Local Hilbert-space dimension, not its base-two logarithm. -/
  dim : ℕ
  /-- Upper bound on the number of other checks meeting one occurrence. -/
  degree : ℕ
  /-- Number of weighted occurrences, including the auxiliary checks. -/
  count : ℕ
  /-- The actual local projectors, ordered ports and normalized prices. -/
  checks : ProjectorEnsemble sites dim 2 degree count

/-- No additional division by the check count: all terms already carry their prices. -/
noncomputable def Output.energy (o : Output) : ℝ :=
  letI : NeZero o.dim := ⟨by have := o.checks.dim_ge_two; omega⟩
  groundEnergy (sampledHamiltonian o.checks)

end SpectralSoundness

end
