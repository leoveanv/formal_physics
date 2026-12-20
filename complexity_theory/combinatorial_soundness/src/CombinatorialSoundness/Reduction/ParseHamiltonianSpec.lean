/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Reduction.HamiltonianSpec
public import Mathlib.Data.Nat.Bits

/-!
# Elias-gamma parser for compact Hamiltonian specifications

This module parses a raw bit string emitted by a bit-RAM reduction into a `HamiltonianSpec` using
canonical Elias-gamma coding and length-prefixed framing.

## Role in the argument

`parseHamiltonianSpec` is the first decoding stage applied to the bit-RAM generator's output
before `decodeSwapSampler` interprets the resulting `HamiltonianSpec`. The generator's framing
proofs show that emitted streams invert `parseHamiltonianSpec` exactly.

## Mathematical model

Each natural number `a` is encoded as `z` leading `false` bits followed by the `(z + 1)`-bit
MSB-first binary representation of `a + 1` (whose leading bit is `true`). The wire format
contains a version number (which must equal `1`), a `mode < 4`, and three nested length-prefixed
list levels of gamma-coded naturals, with exact end-of-file enforcement (`rest = []`). A frame
is rejected if its count exceeds the remaining bit length: each encoded item needs at least one bit.

## Main declarations

- `parseHamiltonianSpec`: parse a canonical bit string into `Option HamiltonianSpec`.
-/

public section

namespace CombinatorialSoundness

/-- Parse a canonical Elias-gamma-coded bit string into a version-one `HamiltonianSpec`,
reading `version = 1`, `mode < 4`, and three length-prefixed list levels of natural numbers with
exact end-of-file validation. -/
@[expose] def parseHamiltonianSpec (w : List Bool) : Option HamiltonianSpec :=
  -- Decode one Elias-gamma natural: `z` false bits followed by `true` and `z` payload bits.
  let readNat := fun bs : List Bool ↦
    let z := (bs.takeWhile (· == false)).length
    match bs.drop z with
    | true :: rest =>
        if z ≤ rest.length then
          let a := (rest.take z).foldl (fun v t ↦ 2*v + (if t then 1 else 0)) 1
          some (a-1, rest.drop z)
        else none
    | _ => none
  let rec many {α : Type} (p : List Bool → Option (α × List Bool)) :
      Nat → List Bool → Option (List α × List Bool)
    | 0, x => some ([], x)
    | n+1, x => do
      let (v, rest) ← p x
      let (vs, tail) ← many p n rest
      return (v :: vs, tail)
  let frame {α : Type} (p : List Bool → Option (α × List Bool)) (x : List Bool) :
      Option (List α × List Bool) := do
    let (n, rest) ← readNat x
    if n ≤ rest.length then many (α := α) p n rest else none
  do
    let (version, w₁) ← readNat w
    let (mode, w₂) ← readNat w₁
    let (sections, rest) ← frame (frame (frame readNat)) w₂
    if version = 1 ∧ rest = [] then
      if hm : mode < 4 then some ⟨⟨mode, hm⟩, sections⟩ else none
    else none

end CombinatorialSoundness

end
