/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.QuditOperator
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Ground-state energy of a Hermitian qudit operator

This module defines the minimum eigenvalue of a Hermitian operator on an `n`-qudit register.

## Role in the argument

`groundEnergy` appears in both branches of the combinatorial gap-amplification guarantee: it
measures the input ground energy `Ein = groundEnergy (inputHamiltonian H)` — exact
frustration-freeness `Ein = 0` in the completeness branch versus normalized energy density
`Ein / H.M = u` in the soundness branch — as well as the output completeness condition
`groundEnergy (sampledHamiltonian o.checks) = 0`.

## Mathematical model

Using Mathlib's spectral theorem for Hermitian matrices (`Matrix.IsHermitian.eigenvalues`),
`groundEnergy H` takes the finite minimum over all eigenvalues. Requiring `[NeZero q]` ensures
the computational basis `Fin n → Fin q` is nonempty even when `n = 0` (where it contains the
unique empty assignment), so `Finset.univ.inf'` is always well-defined.

## Main declarations

- `CombinatorialSoundness.groundEnergy`: minimum eigenvalue of a Hermitian `QuditOperator`.
-/

public section

namespace CombinatorialSoundness

/-- Minimum eigenvalue of a Hermitian operator `H` on `n` qudits of nonzero local dimension
`q`. The `[NeZero q]` constraint guarantees a nonempty basis even for `n = 0`. -/
@[expose] noncomputable def groundEnergy {q n : ℕ} [NeZero q]
    (H : {A : QuditOperator q (Fin n) // A.IsHermitian}) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty H.2.eigenvalues

end CombinatorialSoundness

end
