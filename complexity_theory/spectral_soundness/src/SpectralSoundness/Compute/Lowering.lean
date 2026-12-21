/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Machine
public import SpectralSoundness.Generator.Program

/-!
# Data representation and a finite instruction allowance

Represent the three stacks in three natural registers with the top bit
least significant. Trailing zero bits may be erased: observing an empty
stack reads zero and dropping another bit still gives the empty stack.
The fourth register contains a string of ones. It cannot be written by
a data instruction. Every primitive and branch shifts it once, as does
each loop test. A zero allowance forces an actual halt.

The source-level input and output are one frame each. No claim is made
about the shape of the result if a computation exhausts its allowance.

* `digits`, `fuel` and `state` represent the stacks and their work allowance.
* `Cmd.lower` translates commands and uses `tick` to enforce the allowance.
-/

@[expose] public section

namespace SpectralSoundness.Compute

open Complexity.BitRAM

/-- The low-order encoding of an unbounded zero-extended stack. -/
def digits : Bits → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (digits bs)

/-- A unary allowance in one binary register. -/
def fuel : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * fuel n + 1

/-- The output tape and heap are initially empty and untouched by data operations. -/
def state (s : Deck) (n : ℕ) : RamData :=
  (RamTape.mk [] []).bank (digits s.main) (digits s.left) (digits s.right) (fuel n)

/-- An otherwise empty deck with the input on top. -/
def initial (x : Bits) : Deck := onTop x ⟨[], [], []⟩

/-- Physical register assignment. Only the compiler accesses register three. -/
def Slot.reg : Slot → Fin 4
  | .main => 0
  | .left => 1
  | .right => 2

/-- One step of the countdown, or an immediate halt. -/
def tick : Stmt := .ifZero 3 .halt (.emit (.shr 3))

/-- Lower a control tree to structured bit-RAM code. In a loop a true
test is paid for at entry to the body, a false test after exiting. -/
def Cmd.lower : Cmd → Stmt
  | .skip => .skip
  | .push i b => .seq tick (stmtDigit i.reg b)
  | .pop i => .seq tick (.emit (.shr i.reg))
  | .seq p q => .seq p.lower q.lower
  | .branch i p q => .seq tick (.ifOdd i.reg p.lower q.lower)
  | .loop i p => .seq (.whileOdd i.reg (.seq tick p.lower)) tick

end SpectralSoundness.Compute

end
