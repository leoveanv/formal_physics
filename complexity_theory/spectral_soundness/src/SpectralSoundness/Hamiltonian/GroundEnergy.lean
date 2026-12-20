/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.QuditOperator
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Ground energy of a Hermitian qudit operator

The input energy density divides the minimum eigenvalue of the unweighted sum by the
original number of rows. The output Hamiltonian already includes its probability weights.
Taking a minimum without rescaling here keeps these two normalization conventions distinct.

* `groundEnergy` minimizes the real eigenvalue list of a Hermitian matrix. Nonzero local
  dimension ensures that the basis is nonempty. With no sites the empty assignment is its
  sole element.

This definition is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

public section

namespace SpectralSoundness

/-- Minimum eigenvalue of a Hermitian operator `H` on `n` qudits of nonzero local dimension
`q`. The `[NeZero q]` constraint guarantees a nonempty basis even for `n = 0`. -/
@[expose] noncomputable def groundEnergy {q n : ℕ} [NeZero q]
    (H : {A : QuditOperator q (Fin n) // A.IsHermitian}) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty H.2.eigenvalues

end SpectralSoundness

end
