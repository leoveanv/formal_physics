/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.InputHamiltonianSpec
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.List.OfFn

/-!
# Canonical bit-string encoding of input Hamiltonians

This module serializes an `InputHamiltonianSpec` into the canonical bit string consumed by the
polynomial-time bit-RAM reduction.

## Role in the argument

`encodeInput` turns a syntactic `InputHamiltonianSpec` into a `List Bool` passed to the
bit-RAM generator program. Downstream input-pass proofs parse this exact encoding back into site
counts, check arities, ordered port lists, and literal bit words.

## Mathematical model

Natural-number indices and lengths are serialized using Elias-gamma coding: for `a : Nat`, let
`v = (a + 1).bits.reverse` (MSB-first binary representation starting with `true`) preceded by
`v.length - 1` copies of `false`. The encoding emits `n`, `H.M`, and then for each check
`i : Fin H.M` its arity, its ordered port indices `H.layout.wires i j`, its literal word
length, and its raw literal bits `H.word i`.

## Main declarations

- `encodeInput`: serialize an `InputHamiltonianSpec` into a canonical bit string.
-/

public section

namespace CombinatorialSoundness

/-- Write gamma-coded `n` and `H.M`, then one row per occurrence in input order. Each row
contains gamma-coded arity, ordered port indices and word length, immediately followed by
that occurrence's raw literal bits. -/
@[expose] def encodeInput {Γ : LocalLiteralLanguage} {k din n : Nat}
    (H : InputHamiltonianSpec Γ k din n) : List Bool :=
  -- Elias-gamma code for a natural number `a`: `len - 1` zeros followed by MSB-first `a + 1`.
  let g := fun a : Nat ↦
    let v := (a + 1).bits.reverse
    List.replicate (v.length - 1) false ++ v
  let row := fun i : Fin H.M ↦
    g (H.arity i).val ++
      (List.ofFn (fun j : Fin (H.arity i).val ↦ g (H.layout.wires i j).val)).flatten ++
      g (H.word i).length ++ H.word i
  g n ++ g H.M ++ (List.ofFn row).flatten

end CombinatorialSoundness

end
