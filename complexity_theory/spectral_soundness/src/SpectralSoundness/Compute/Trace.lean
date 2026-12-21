/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Config

/-!
# Traces of successful bit-RAM calls

A simulator follows the instruction stream without copying the clock into its state.
The actual two-clock execution bounds both the number of visits and their sizes.

* `reached_halt` projects a successful run onto `follow`. The last visit fetches the
  first halt instruction and pays for it, so even the final state fits the budget.
* `config_length_le` bounds the framed state by the width billed before squaring.
  Each sparse address pays for its own binary digits and delimiter, even at zero.
-/

public section

namespace SpectralSoundness.Compute

open Complexity.BitRAM

-- A successful fetch pays the square before inspecting the opcode, including at the last tick.
private theorem paid_fetch {p : List BitRamInstruction} {x y : Bits} {ticks fuel : ℕ}
    {s : BitRamState} (run : runFrom p x (ticks + 1) fuel s = some y) :
    ∃ a : BitRamInstruction, p[s.pc]? = some a ∧ ramWork p x.length s ≤ fuel ∧
      (if a.op.val = 0 then some s.revOut.reverse else
        runFrom p x ticks (fuel - (ramWork p x.length s + 1) ^ 2) (ramNext x a s)) = some y := by
  let w := ramWork p x.length s
  change (do
    let a ← p[s.pc]?
    if fuel < (w + 1) ^ 2 then none else
      if a.op.val = 0 then some s.revOut.reverse else
        runFrom p x ticks (fuel - (w + 1) ^ 2) (ramNext x a s)) = some y at run
  cases fetch : p[s.pc]? with
  | none => rw [fetch] at run; contradiction
  | some a =>
    rw [fetch, Option.bind_eq_bind, Option.bind_some] at run
    split at run
    · contradiction
    · rename_i paid
      exact ⟨a, rfl, (Nat.le_succ w).trans
        ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_of_not_gt paid)), run⟩

-- Keep absolute visit indices while the recursive call spends a tick and decreases its fuel.
private theorem halt_from {p : List BitRamInstruction} {x y : Bits} {ticks fuel start : ℕ}
    (run : runFrom p x ticks fuel (follow p x start) = some y) :
    ∃ t : ℕ, start ≤ t ∧ t < start + ticks ∧ (follow p x t).revOut.reverse = y ∧
      ∀ j, start ≤ j → j ≤ t → let s := follow p x j
        ramWork p x.length s ≤ fuel ∧
        ∃ a : BitRamInstruction, p[s.pc]? = some a ∧ (a.op.val = 0 ↔ j = t) := by
  induction ticks generalizing fuel start with
  | zero => change none = some y at run; contradiction
  | succ ticks ih =>
    obtain ⟨a, fetch, paid, next⟩ := paid_fetch run
    by_cases stop : a.op.val = 0
    · rw [ite_eq_left stop] at next
      refine ⟨start, le_rfl, by omega, Option.some.inj next, ?_⟩
      intro j lo hi
      obtain rfl := Nat.le_antisymm lo hi
      exact ⟨paid, a, fetch, iff_of_true stop rfl⟩
    · rw [ite_eq_right stop] at next
      have step : follow p x (start + 1) = ramNext x a (follow p x start) := by
        simp only [follow, fetch, ite_eq_right stop]
      rw [← step] at next
      obtain ⟨t, lt, bound, out, visits⟩ := ih next
      refine ⟨t, by omega, by omega, out, ?_⟩
      intro j lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl | later
      · exact ⟨paid, a, fetch, iff_of_false stop (Nat.ne_of_lt lt)⟩
      · obtain ⟨work, h⟩ := visits j later hi
        exact ⟨work.trans (Nat.sub_le ..), h⟩

/-- A successful run gives a bounded prefix of the unclocked trace, with a valid fetch at
all visits, a halt exactly at its endpoint and the returned bits in emission order. -/
theorem reached_halt {p : List BitRamInstruction} {x y : Bits} {fuel : ℕ}
    (run : runBitRam p x fuel = some y) :
    ∃ t : ℕ, t < fuel ∧ (follow p x t).revOut.reverse = y ∧
      ∀ j ≤ t, let s := follow p x j
        ramWork p x.length s ≤ fuel ∧
        ∃ a : BitRamInstruction, p[s.pc]? = some a ∧ (a.op.val = 0 ↔ j = t) := by
  change runFrom p x fuel fuel (follow p x 0) = some y at run
  obtain ⟨t, _, bound, out, visits⟩ := halt_from run
  exact ⟨t, by simpa only [Nat.zero_add] using bound, out, fun j ↦ visits j (Nat.zero_le j)⟩

-- Each address is charged independently, with no bound on the numerical address space.
private theorem heap_length_le (xs : List ℕ) :
    (series Nat.bits xs).length ≤ 2 * (xs.map (fun a ↦ 1 + (1 + a.size))).sum := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [series_cons, pack_length, Nat.size_eq_bits_len, List.map_cons, List.sum_cons]
    omega

/-- Framing the input and state costs at most a constant times the pre-square charge.
The estimate applies to arbitrary states, without a reachability or heap invariant. -/
theorem config_length_le (x : Bits) (s : BitRamState) (p : List BitRamInstruction) :
    (config x s).length ≤ 100 * (ramWork p x.length s + 1) := by
  have heap := heap_length_le s.ones
  have bank (f : Fin 4 → ℕ) : List.ofFn f = [f 0, f 1, f 2, f 3] := rfl
  simp only [config, registers, pack_length, Nat.size_eq_bits_len, ramWork, bank,
    List.sum_cons, List.sum_nil]
  omega

end SpectralSoundness.Compute

end
