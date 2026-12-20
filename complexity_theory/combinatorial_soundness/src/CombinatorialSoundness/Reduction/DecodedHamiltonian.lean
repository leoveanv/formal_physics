/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.ProjectorEnsemble

/-!
# Decoded 2-local output Hamiltonian

This module packages the semantic output of decoding a compact `HamiltonianSpec`: a 2-local
`ProjectorEnsemble` with its site count, local dimension, overlap bound and check count.
The scalar output stores degree bound `1` although its lone check overlaps no other check.

## Role in the argument

`decodeSwapSampler` returns `some o` for a valid specification and `none` on failure. Resource
bounds concern the fields of `o : DecodedHamiltonian`; completeness and soundness concern its
ensemble `o.checks` and the associated `sampledHamiltonian`.

## Mathematical model

A `DecodedHamiltonian` existentially bundles the output dimensions `(sites, dim, degree, count)`
alongside a normalized 2-local `ProjectorEnsemble sites dim 2 degree count`. Both ground-state
completeness (`groundEnergy (sampledHamiltonian o.checks) = 0`) and combinatorial soundness
(`HasCombinatorialEnergy o.checks γ`) refer directly to `o.checks`.

## Main declarations

- `DecodedHamiltonian`: decoded 2-local check ensemble with its resource dimensions.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Semantic output decoded from a compact specification: a 2-local `ProjectorEnsemble` of
`count` checks on `sites` qudits of dimension `dim` and interaction degree at most `degree`. -/
structure DecodedHamiltonian where
  sites : Nat
  dim : Nat
  degree : Nat
  count : Nat
  checks : ProjectorEnsemble sites dim 2 degree count

end CombinatorialSoundness

end
