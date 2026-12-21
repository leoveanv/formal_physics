/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Config

/-!
# Projections of a reentrant call

Every operand of the simulated instruction is obtained by splitting
framed words. The four physical register numbers are fixed, while the
lengths of their contents are arbitrary. Building the next state also
uses only pairing. No bound on a numerical address is needed for either
direction.

* `bank` and `assemble` form a framed state; `enter` initializes it.
* `reg`, `heap` and `output` read the stored data fields.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x w : I → Bits} {s : I → BitRamState}

/-- Assemble the four registers in the order read by a subprogram. -/
theorem bank (regs : ∀ r : Fin 4, Feasible x (fun i ↦ ((s i).reg r).bits)) :
    Feasible x (fun i ↦ registers (s i)) :=
  (regs 0).pair ((regs 1).pair ((regs 2).pair (regs 3)))

/-- A new configuration consists of independently computed component strings. -/
theorem assemble (tape : Feasible x w) (pc : Feasible x (fun i ↦ (s i).pc.bits))
    (regs : ∀ r : Fin 4, Feasible x (fun i ↦ ((s i).reg r).bits))
    (heap : Feasible x (fun i ↦ series Nat.bits (s i).ones))
    (out : Feasible x (fun i ↦ (s i).revOut)) :
    Feasible x (fun i ↦ config (w i) (s i)) :=
  tape.pair (pc.pair ((bank regs).pair (heap.pair out)))

/-- The subprogram starts with a raw input, zero registers and no memory bits. -/
theorem enter (x : I → Bits) : Feasible x (fun i ↦ config (x i) blank) :=
  assemble (id x) (nil x) (fun _ ↦ nil x) (nil x) (nil x)

variable (h : Feasible x (fun i ↦ config (w i) (s i)))

include h

/-- Recover exactly the subprogram input tape. -/
theorem tape : Feasible x w := by
  unfold config at h
  exact h.fst

/-- The program counter is a binary word, not a unary skip count. -/
theorem counter : Feasible x (fun i ↦ (s i).pc.bits) := by
  unfold config at h
  exact h.snd.fst

/-- Inspect the content of one of the statically specified registers. -/
theorem reg (r : Fin 4) : Feasible x (fun i ↦ ((s i).reg r).bits) := by
  unfold config registers at h
  have b := h.snd.snd.fst
  match r with
  | 0 => exact b.fst
  | 1 => exact b.snd.fst
  | 2 => exact b.snd.snd.fst
  | 3 => exact b.snd.snd.snd

/-- Sparse memory is a list of set addresses. -/
theorem heap : Feasible x (fun i ↦ series Nat.bits (s i).ones) := by
  unfold config at h
  exact h.snd.snd.snd.fst

/-- The output is stored most-recent bit first. -/
theorem output : Feasible x (fun i ↦ (s i).revOut) := by
  unfold config at h
  exact h.snd.snd.snd.snd

end SpectralSoundness.Compute.Feasible

end
