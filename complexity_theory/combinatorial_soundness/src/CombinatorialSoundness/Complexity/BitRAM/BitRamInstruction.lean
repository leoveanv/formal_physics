/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Init

/-!
# Bit-RAM instruction format

This module defines the finite instruction record executed by the clocked bit-RAM machine used to
formalize polynomial-time reductions and literal recognizers.

## Role in the argument

`BitRamInstruction` is the instruction unit of programs executed by `runBitRam` and packaged in
`PolyTime`, which in turn defines both the literal recognizer of `LocalLiteralLanguage` and the
swap-sampler check generator.

## Mathematical model

The machine has 12 opcodes (`op : Fin 12`), four binary natural-number registers (`dst`,
`src : Fin 4`), and an unsigned natural branch target (`target : Nat`). Keeping the opcode set
fixed and finite while charging binary bit-length for `target` ensures a clean, uniform bit-cost
model with no hidden constant-time huge-word operations.

## Main declarations

- `BitRamInstruction`: single instruction with opcode, register operands, and target.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Single instruction of the clocked bit-RAM machine: one of 12 opcodes, destination and source
registers among four binary registers, and a natural-number branch target. -/
structure BitRamInstruction where
  op : Fin 12
  dst : Fin 4
  src : Fin 4
  target : Nat

end CombinatorialSoundness

end
