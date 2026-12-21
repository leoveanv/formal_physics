/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats

/-!
# One reentrant step of an arbitrary bit program

The instruction itself is fixed on each fiber of the program counter.
All variable operands, including an input address, are recovered from
the configuration bits. Read-only input access uses the suffix after a
capped binary skip. The two sparse heap operations are implemented by
membership and update on the list of set addresses.

* `transition` simulates one instruction on the encoded configuration.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Complexity.BitRAM

variable {I : Type} {x w : I → Bits} {s : I → BitRamState}

-- A very large input address simply reaches the empty suffix.
private theorem trit {a : I → ℕ} (u : Feasible x w) (addr : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ (match (w i)[a i]? with
      | none => 2 | some true => 1 | some false => 0 : ℕ).bits) := by
  have suf := u.drop_bits addr
  refine (suf.is_empty.ite (const _ (2 : ℕ).bits)
    (suf.head.bit_map (fun b ↦ b.toNat.bits))).congr ?_
  intro i
  rw [← List.head?_drop]
  cases (w i).drop (a i) with
  | nil => rfl
  | cons b => cases b <;> rfl

variable (h : Feasible x (fun i ↦ config (w i) (s i)))

include h

-- The destination is static at this instruction, even when the value is a data word.
private theorem put (r : Fin 4) {v : I → ℕ} (out : Feasible x (fun i ↦ (v i).bits)) :
    Feasible x (fun i ↦ config (w i)
      { s i with pc := (s i).pc + 1, reg := fun j ↦ if j = r then v i else (s i).reg j }) := by
  refine assemble h.tape h.counter.increment ?_ h.heap h.output
  intro j
  by_cases eq : j = r
  · exact out.congr fun i ↦ by simp [eq]
  · exact (h.reg j).congr fun i ↦ by simp [eq]

private theorem jump {p : I → Prop} [DecidablePred p]
    (flag : Feasible x (fun i ↦ [decide (p i)])) (target : ℕ) :
    Feasible x (fun i ↦ config (w i) (if p i then {s i with pc := target}
      else {s i with pc := (s i).pc + 1})) := by
  have taken := assemble (s := fun i ↦ {s i with pc := target}) h.tape
    (const _ target.bits) h.reg h.heap h.output
  have pass := assemble (s := fun i ↦ {s i with pc := (s i).pc + 1}) h.tape
    h.counter.increment h.reg h.heap h.output
  exact (flag.select taken pass).congr fun i ↦ by split <;> rfl

-- Output writes a single low bit and advances; this is also the default dispatch
-- case of the transition function, which is not executed when the program halts.
private theorem emit (r : Fin 4) :
    Feasible x (fun i ↦ config (w i)
      {s i with pc := (s i).pc + 1, revOut := ((s i).reg r % 2 == 1) :: (s i).revOut}) := by
  refine assemble h.tape h.counter.increment h.reg h.heap ?_
  refine ((h.reg r).odd.cons_bit h.output).congr fun i ↦ ?_
  congr 1

/-- Implement a transition with any fixed instruction. Its operands can alias,
and its source register can contain an address of arbitrary numerical size. -/
theorem transition (clean : ∀ i, (s i).ones.Nodup) (a : BitRamInstruction) :
    Feasible x (fun i ↦ config (w i) (ramNext (w i) a (s i))) := by
  have src := h.reg a.src
  have dst := h.reg a.dst
  unfold ramNext
  dsimp only
  generalize a.op.val = op
  match op with
  | 0 => exact emit h a.src
  | 1 => exact put h a.dst (v := fun _ ↦ 0) (nil _)
  | 2 => exact put h a.dst src
  | 3 => exact put h a.dst dst.increment
  | 4 => exact put h a.dst dst.half
  | 5 => exact put h a.dst dst.twice
  | 6 => exact jump h src.is_zero a.target
  | 7 => exact jump h src.odd a.target
  | 8 =>
    refine (put h a.dst (v := fun i ↦ match (w i)[(s i).reg a.src]? with
      | none => 2 | some true => 1 | some false => 0) (trit h.tape src)).congr ?_
    intro i
    cases (w i)[(s i).reg a.src]? with
    | none => rfl
    | some b => cases b <;> rfl
  | 9 =>
    refine put h a.dst (v := fun i ↦ if (s i).reg a.src ∈ (s i).ones then 1 else 0) ?_
    exact ((h.heap.present src).select (const _ (1 : ℕ).bits) (nil _)).congr
      fun _ ↦ by split <;> rfl
  | 10 => exact assemble h.tape h.counter.increment h.reg (h.heap.write src dst clean) h.output
  | _ + 11 => exact emit h a.src

end SpectralSoundness.Compute.Feasible

end
