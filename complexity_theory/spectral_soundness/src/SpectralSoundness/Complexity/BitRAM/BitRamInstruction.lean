/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Init

/-!
# Instructions of the clocked bit-RAM

* `BitRamInstruction` selects one of twelve operations and names two of four registers.
  The operands are register indices, not arbitrary integer constants.

A program for `runBitRam` is a finite list of these records. The clock counts eight bits for
the opcode and register indices together, plus `1 + target.size` for the branch target of
each instruction, even when the operation does not branch.

Source: `combinatorial_soundness` version 0.1.0, `Complexity/BitRAM/BitRamInstruction.lean`.
-/

@[expose] public section

namespace SpectralSoundness

/-- Single instruction of the clocked bit-RAM machine: one of 12 opcodes, destination and source
registers among four binary registers, and a natural-number branch target. -/
structure BitRamInstruction where
  op : Fin 12
  dst : Fin 4
  src : Fin 4
  target : Nat

end SpectralSoundness

end
