/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Complexity.BitRAM.RunBitRam

/-!
# Uniform polynomial-time bit-RAM functions

This module packages a single finite bit-RAM program together with a uniform polynomial bit-cost
clock and totality proof across all finite bit strings.

## Role in the argument

`PolyTime` is the complexity carrier used everywhere a uniform polynomial-time algorithm is
required: the literal recognizer in `LocalLiteralLanguage`, the swap-sampler check generator in
the main theorem, and the classical check/decoder procedures in `NiceQLTC`.

## Mathematical model

A value of `PolyTime` fixes one finite instruction list `prog`, a positive constant `C`, and
a degree `d` such that on *every* bit string `x`, `runBitRam prog x (C * (x.length + 1)^d)`
halts with `some y`. Because `runBitRam` charges full bit-width per step (including instruction
fetch, registers, heap, and emitted output), this captures true uniform polynomial time rather than
merely a circuit-size or output-size bound.

## Main declarations

- `PolyTime`: finite bit-RAM program with uniform polynomial clock and totality.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- A uniform polynomial-time bit-RAM algorithm: one finite program `prog` with positive clock
constant `C` and exponent `d` that halts on every bit string `x` within bit-work budget
`C * (x.length + 1) ^ d`. -/
structure PolyTime where
  prog : List BitRamInstruction
  C : Nat
  d : Nat
  C_pos : 0 < C
  total (x : List Bool) : ∃ y : List Bool,
    runBitRam prog x (C * (x.length + 1) ^ d) = some y

end CombinatorialSoundness

end
