/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.QuditOperator
public import CombinatorialSoundness.Hamiltonian.LocalLayout
public import CombinatorialSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Normalized ensembles of local projectors

This module defines a probability distribution over variable-arity local orthogonal projectors on
an `n`-qudit register of bounded locality `k` and interaction degree `g`.

## Role in the argument

`ProjectorEnsemble` is the primary semantic object for the output Hamiltonian of the swap-sampler
reduction. It underpins `sampledHamiltonian`, `violatedWeight`, `HasCombinatorialEnergy`, and
`DecodedHamiltonian`.

## Mathematical model

An ensemble fixes a local dimension `q ≥ 2`, `M` checks whose individual arities lie in
`0, ..., k`, an ordered `LocalLayout` of degree at most `g`, a local orthogonal projector for
each check on its exact declared port count, and a probability distribution `weight : Fin M → ℝ`
summing to `1`. The weights belong to the distribution, not the projectors. For example,
the host assigns weight `1 / (12 * V)` to each of its `12 * V` checks. No extra factor enters
when passing from the ensemble to `sampledHamiltonian`.

## Main declarations

- `CombinatorialSoundness.ProjectorEnsemble`: normalized probability ensemble of local projectors.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Normalized ensemble of `M` local orthogonal projectors on `n` sites of local dimension
`q ≥ 2`, with check arities at most `k` and interaction degree at most `g`. Each check acts
on its declared ports. The weights are nonnegative and sum to `1` over all checks.
-/
structure ProjectorEnsemble (n q k g M : ℕ) where
  dim_ge_two : 2 ≤ q
  arity : Fin M → Fin (k + 1)
  layout : LocalLayout n M g (fun i ↦ (arity i).val)
  term (i : Fin M) : {P : QuditOperator q (Fin (arity i).val) // IsOrthogonalProjector P}
  weight : Fin M → ℝ
  weight_nonneg (i : Fin M) : 0 ≤ weight i
  -- Weights form a probability distribution; sampling combines families by reweighting, not
  -- by scaling projectors.
  weight_sum : ∑ i, weight i = 1

end CombinatorialSoundness

end
