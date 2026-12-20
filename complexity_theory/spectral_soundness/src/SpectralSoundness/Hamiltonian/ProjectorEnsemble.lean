/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.QuditOperator
public import SpectralSoundness.Hamiltonian.LocalLayout
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Normalized lists of local rejection projectors

The packet walk assigns different weights to vertex and pair checks. A weight scales the
contribution to the Hamiltonian, not the projector itself. When copies are grouped at each
site, the same-row rejection test can replace each local term at unchanged weight.

* `ProjectorEnsemble` records a common site dimension, ordered supports of arity at most `k`,
  local projectors and nonnegative real weights summing to one. It describes the full list,
  not a residual sum after deletion. It does not construct the checks or encode the weights.

This representation is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

@[expose] public section

namespace SpectralSoundness

/-- Normalized ensemble of M local reject projectors Pᵢ on n sites of local dimension
q at least two, with arity at most k and overlap at most g. The term field gives Pᵢ
on its declared ports. Prices sum to one over the whole list.
-/
structure ProjectorEnsemble (n q k g M : ℕ) where
  /-- At least two basis symbols per site. -/ dim_ge_two : 2 ≤ q
  /-- Number of ports of each check. -/ arity : Fin M → Fin (k + 1)
  /-- Ordered supports and overlap. -/ layout : LocalLayout n M g (fun i ↦ (arity i).val)
  /-- Pᵢ. -/ term (i : Fin M) : {P : QuditOperator q (Fin (arity i).val) // IsOrthogonalProjector P}
  /-- Probability of each occurrence. -/ weight : Fin M → ℝ
  /-- An occurrence can have zero price. -/ weight_nonneg (i : Fin M) : 0 ≤ weight i
  /-- Weights form a probability distribution. Combine check families
  by changing prices, not by scaling projectors. -/
  weight_sum : ∑ i, weight i = 1

end SpectralSoundness

end
