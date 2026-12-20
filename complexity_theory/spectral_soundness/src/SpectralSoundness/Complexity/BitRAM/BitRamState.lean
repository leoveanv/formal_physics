/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Init

/-!
# What the bit-RAM stores between instructions

* `BitRamState` holds the program counter, four natural numbers, the addresses of set heap
  bits and the output so far. The program and read-only input stay fixed throughout a run.

The empty list represents an all-zero heap. `runBitRam` avoids inserting an address twice,
so the compiler can bound the number of entries by an exclusive address limit. Output bits
are stored in reverse order until halt. Each emitted bit counts toward the width charged
on every later step, including halt.

Source: `combinatorial_soundness` version 0.1.0, `Complexity/BitRAM/BitRamState.lean`.
-/

@[expose] public section

namespace SpectralSoundness

/-- Instantaneous configuration of the clocked bit-RAM machine: program counter `pc`, four
natural-number registers `reg`, sparse list `ones` of set bit addresses in the initially zero
heap, and reverse write-only output buffer `revOut`. -/
structure BitRamState where
  pc : Nat
  reg : Fin 4 → Nat
  ones : List Nat
  revOut : List Bool

end SpectralSoundness

end
