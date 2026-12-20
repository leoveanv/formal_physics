/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Init

/-!
# Compact wire-format Hamiltonian specification

This module defines the parsed structural envelope emitted by a polynomial-time reduction before
semantic decoding into a `DecodedHamiltonian`.

## Role in the argument

`parseHamiltonianSpec` parses bit strings emitted by the bit-RAM generator into
`HamiltonianSpec`, which `decodeSwapSampler` then interprets as a 2-local swap-sampler
Hamiltonian.

## Mathematical model

A `HamiltonianSpec` is purely syntactic: a four-way `mode : Fin 4` selector (host,
small-instance fallback, scalar zero, or scalar identity), and three nested lists of natural
numbers `blocks` carrying compact graph, field, walk, and check descriptions without
exponentially large dense matrices. Validity of the payload is checked separately during
decoding.

## Main declarations

- `CombinatorialSoundness.HamiltonianSpec`: compact version-one envelope of mode and numeric blocks.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Compact version-one syntactic envelope parsed from a bit-RAM output stream: a four-way `mode`
selector and nested natural-number `blocks` describing compact graph, field, and check records
(never dense matrices or witness bits). Semantic validity is checked during decoding. -/
structure HamiltonianSpec where
  mode : Fin 4
  blocks : List (List (List Nat))

end CombinatorialSoundness

end
