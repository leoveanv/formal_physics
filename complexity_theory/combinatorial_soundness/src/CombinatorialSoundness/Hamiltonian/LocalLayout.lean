/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

/-!
# Ordered local supports and interaction degree

This module specifies the hypergraph geometry of a local Hamiltonian: how each check attaches to an
ordered tuple of distinct sites and how many other checks share a site with it.

## Role in the argument

`LocalLayout` is carried by both `InputHamiltonianSpec` (describing the input `k`-local
instance of degree at most `din`) and `ProjectorEnsemble` (describing the output `2`-local
swap-sampler ensemble of bounded degree).

## Mathematical model

Each check `i : Fin M` carries an injective map `wires i : Fin (arity i) ↪ Fin n`, preserving
operand order even for non-symmetric projectors and forbidding duplicate ports. We count
*other* checks `j ≠ i` whose declared supports intersect the support of `i`. The number `g`
bounds this count for every check; it need not be the smallest such bound.

## Main declarations

- `LocalLayout`: ordered local port embeddings with bounded interaction degree.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Ordered local wire assignments for `M` checks on `n` sites with interaction degree at most
`g`. Each check `i` acts on `arity i` distinct wires via `wires i`, and at most `g`
other checks share a wire with check `i`. -/
structure LocalLayout (n M g : ℕ) (arity : Fin M → ℕ) where
  -- Ordered injective placement of check `i`'s local ports into the `n` global sites.
  wires (i : Fin M) : Fin (arity i) ↪ Fin n
  -- At most `g` other checks `j ≠ i` intersect check `i`'s support.
  degree_le (i : Fin M) :
    ((Finset.univ.erase i).filter fun j ↦
      ¬ Disjoint (Finset.univ.map (wires i)) (Finset.univ.map (wires j))).card ≤ g

end CombinatorialSoundness

end
