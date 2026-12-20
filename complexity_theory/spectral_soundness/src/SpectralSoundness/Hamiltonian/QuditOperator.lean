/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

/-!
# Local and global qudit operators

A basis vector assigns one of `q` symbols to each wire. The same matrix type describes an
input projector on ordered qubit ports and a check on sites whose basis symbols encode whole
packets. Choosing the site alphabet and grouping registers into sites are separate operations.

* `QuditOperator q ι` indexes both axes by `ι → Fin q`. For an empty port type there is one
  assignment, so a scalar check is a one-by-one matrix.

This product-basis convention comes from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

@[expose] public section

namespace SpectralSoundness

/-- Linear operator on a register of wires `ι` with `q` computational basis states per wire,
represented as a complex matrix in the product basis `ι → Fin q`. -/
abbrev QuditOperator (q : ℕ) (ι : Type) :=
  Matrix (ι → Fin q) (ι → Fin q) ℂ

end SpectralSoundness

end
