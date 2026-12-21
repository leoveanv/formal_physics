/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Instruction

/-!
# Calling an existing clocked bit-RAM

A supplied reader can jump, read beyond its input and touch numerically
large heap addresses. Simulate it on its serialized configuration instead
of inlining a restricted class of programs. The counter selects one of the
fixed instruction positions by a finite comparison. At the first halt,
return the accumulated answer in forward order.

The successful physical trace bounds both the number of visits and the
length of every intermediate configuration, including the halt state.
Thus the framed simulation can itself occur inside a larger bounded loop.

* `of_machine` makes a total bit program callable inside a framed computation.
-/

public section

namespace SpectralSoundness.Compute

open Complexity.BitRAM

-- An arbitrary prefix of the projected computation still has a duplicate-free heap.
private theorem follow_nodup (p : List BitRamInstruction) (x : Bits) (j : ℕ) :
    (follow p x j).ones.Nodup := by
  induction j with
  | zero => exact List.nodup_nil
  | succ j ih =>
    rw [follow]
    split
    · exact ih
    · split
      · exact ih
      · exact ramNext_nodup ih _ _

-- The zero opcode reads out rather than executing the fall-through transition.
private def tickReply (a : BitRamInstruction) (x : Bits) (s : BitRamState) : Bits :=
  if a.op.val = 0 then false :: s.revOut.reverse else true :: config x (ramNext x a s)

namespace Feasible

variable {I : Type} {x y : I → Bits}

private theorem tick_fixed (a : BitRamInstruction) (w : I → Bits) (s : I → BitRamState)
    (clean : ∀ i, (s i).ones.Nodup) :
    Feasible (fun i ↦ config (w i) (s i)) (fun i ↦ tickReply a (w i) (s i)) := by
  have h := id fun i ↦ config (w i) (s i)
  by_cases halt : a.op.val = 0
  · exact (h.output.reverse.cons false).congr fun _ ↦ by rw [tickReply, ite_eq_left halt]
  · exact ((h.transition clean a).cons true).congr fun _ ↦ by rw [tickReply, ite_eq_right halt]

-- There is no variable lookup into the code store: the set of counters is fixed.
private theorem tick_selected (p : List BitRamInstruction) (w : I → Bits)
    (s : I → BitRamState) (clean : ∀ i, (s i).ones.Nodup)
    (a : I → BitRamInstruction) (fetch : ∀ i, p[(s i).pc]? = some (a i)) :
    Feasible (fun i ↦ config (w i) (s i)) (fun i ↦ tickReply (a i) (w i) (s i)) := by
  let key : I → Fin p.length := fun i ↦ ⟨(s i).pc, (List.getElem?_eq_some_iff.mp (fetch i)).choose⟩
  have inj : Function.Injective (fun i : Fin p.length ↦ i.val.bits) :=
    fun _ _ h ↦ Fin.ext (bits_injective h)
  refine finite key inj (id (fun i ↦ config (w i) (s i))).counter ?_
  intro k
  refine ((tick_fixed (p.get k) w s clean).reindex
    (fun z : {i // key i = k} ↦ z.val)).congr ?_
  intro z
  have eq : p.get k = a z.val := by
    exact (congrArg p.get z.property.symm).trans
      (List.getElem?_eq_some_iff.mp (fetch z.val)).choose_spec
  rw [eq]

private theorem ticks (p : List BitRamInstruction) (t : I → ℕ)
    (out : ∀ i, (follow p (x i) (t i)).revOut.reverse = y i)
    (ok : ∀ i j, j ≤ t i → ∃ a : BitRamInstruction,
      p[(follow p (x i) j).pc]? = some a ∧ (a.op.val = 0 ↔ j = t i)) :
    Feasible (fun v : Visit t ↦ config (x v.1) (follow p (x v.1) v.2.val))
      (reply t (fun i j ↦ config (x i) (follow p (x i) j)) y) := by
  choose a ha using fun v : Visit t ↦ ok v.1 v.2.val (Nat.le_of_lt_succ v.2.isLt)
  refine (tick_selected p (fun v : Visit t ↦ x v.1)
    (fun v ↦ follow p (x v.1) v.2.val) (fun _ ↦ follow_nodup ..)
    a (fun v ↦ (ha v).1)).congr ?_
  intro v
  obtain ⟨fetch, flag⟩ := ha v
  by_cases lt : v.2.val < t v.1
  · rw [tickReply, ite_eq_right (flag.not.mpr lt.ne), reply, decide_eq_true lt,
      ite_eq_left lt, follow]
    rw [fetch]
    exact (congrArg (fun s ↦ true :: config (x v.1) s)
      (ite_eq_right (flag.not.mpr lt.ne))).symm
  · have eq : v.2.val = t v.1 := by omega
    rw [tickReply, ite_eq_left (flag.mpr eq), reply, decide_eq_false lt, ite_eq_right lt, eq, out]

/-- Every promised execution of a fixed bit machine is a reusable subroutine.
Only the values printed by the given machine at its actual clock are allowed. -/
theorem of_machine (S : PolyTime)
    (run : ∀ i, runBitRam S.prog (x i) (S.C * ((x i).length + 1) ^ S.d) = some (y i)) :
    Feasible x y := by
  choose t h using fun i ↦ reached_halt (run i)
  let cfg := fun i j ↦ config (x i) (follow S.prog (x i) j)
  have clock := (Small.self (width x)).clock S.C S.d
  refine iterate t cfg (enter x) (clock.of_le fun i ↦ (h i).1.le) ?_
    (ticks S.prog t (fun i ↦ (h i).2.1) (fun i j hj ↦ ((h i).2.2 j hj).2))
  refine ((Small.const _ 100).mul
    ((clock.reindex (fun v : Visit t ↦ v.1)).add (.const _ 1))).of_le ?_
  intro v
  have paid := ((h v.1).2.2 v.2.val (Nat.le_of_lt_succ v.2.isLt)).1
  exact (config_length_le _ _ S.prog).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ paid))

end Feasible

end SpectralSoundness.Compute

end
