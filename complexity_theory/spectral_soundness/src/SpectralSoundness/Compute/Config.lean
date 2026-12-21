/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words
public import SpectralSoundness.Complexity.BitRAM.IR

/-!
# Reentrant encodings of bit-RAM computations

The subprogram, including its finite jump table, is fixed. A simulated
configuration carries the input of that call, the counter, all four
registers, the sparse set-bit addresses and the output in reverse order.
Binary addresses are never used as lengths of dense scratch arrays.

The sequence of states below is just the projection of the instruction
semantics ignoring the budget. It is only compared to a real execution
through its first successful halt.

* `registers` and `config` preserve the ordering of the simulated state.
* `follow` starts at `blank` and records the successive states.
-/

@[expose] public section

namespace SpectralSoundness.Compute

open Complexity.BitRAM

/-- Four registers in physical order. The enclosing configuration frames
this tuple as a unit before the sparse memory and reversed output. -/
def registers (s : BitRamState) : Bits :=
  pack (s.reg 0).bits (pack (s.reg 1).bits (pack (s.reg 2).bits (s.reg 3).bits))

/-- The subprogram tape and current state, including the answer accumulated so far. -/
def config (x : Bits) (s : BitRamState) : Bits :=
  pack x (pack s.pc.bits (pack (registers s) (pack (series Nat.bits s.ones) s.revOut)))

/-- The standard blank bit-RAM state. -/
def blank : BitRamState := ⟨0, fun _ ↦ 0, [], []⟩

/-- Follow instruction transitions until halt, leaving the state stationary
at a halt or missing instruction. Only successful traces supply correctness. -/
def follow (p : List BitRamInstruction) (x : Bits) : ℕ → BitRamState
  | 0 => blank
  | j + 1 =>
    let s := follow p x j
    match p[s.pc]? with
    | none => s
    | some a => if a.op.val = 0 then s else ramNext x a s

end SpectralSoundness.Compute

end
