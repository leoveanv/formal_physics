/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Init

/-!
# Bit-RAM machine state

This module defines the instantaneous configuration of the clocked bit-RAM machine during execution.

## Role in the argument

`BitRamState` is the state threaded by the step loop inside `runBitRam` and analyzed in the
swap-sampler generator's correctness and runtime proofs.

## Mathematical model

The machine state consists of a program counter `pc`, four binary natural registers `reg`, a
sparse list `ones` recording heap addresses currently storing bit `1` (all other addresses are
implicitly `0`), and a write-only output buffer `revOut` stored in reverse order so emitting a
bit is an `O(1)` cons and halting returns `revOut.reverse`.

## Main declarations

- `BitRamState`: program counter, four registers, sparse heap, and output buffer.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Instantaneous configuration of the clocked bit-RAM machine: program counter `pc`, four
natural-number registers `reg`, sparse list `ones` of set bit addresses in the initially zero
heap, and reverse write-only output buffer `revOut`. -/
structure BitRamState where
  pc : Nat
  reg : Fin 4 → Nat
  ones : List Nat
  revOut : List Bool

end CombinatorialSoundness

end
