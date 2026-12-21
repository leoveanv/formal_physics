/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words

/-!
# Repetition with an explicit input and step number

`Feasible.repeat_with` runs a word transformation a computed number of times.
The state pairs a countdown with the exact argument of the step program:
the original input, the elapsed tally and the current configuration. The
machine tests the countdown, so the step program is needed only at indices
strictly below the limit. At the final visit it returns the configuration
without another call, including when the initial countdown is empty.

The two tallies together always contain as many bits as the initial tally.
Its construction pays for the visit bound, and the three pair delimiters
add constant space. Thus `Feasible.iterate` prices every call in terms of
the original input length.

* `repeat_with` iterates a state transformation for a computed number of visits.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x : I → Bits} {time j : I → ℕ}

-- The program tests the frame marker, not a comparison supplied by the index.
private theorem countdown_flag (h : Feasible x (fun i ↦ tally (time i - j i))) :
    Feasible x (fun i ↦ [decide (j i < time i)]) := by
  have empty (i : I) : tally (time i - j i) = [] ↔ time i ≤ j i :=
    (List.replicate_eq_nil_iff true).trans Nat.sub_eq_zero_iff_le
  refine h.trans (by_empty ?_ ?_)
  · refine (const _ [false]).congr fun i ↦ ?_
    rw [decide_eq_false (Nat.not_lt.mpr ((empty i.val).mp i.property))]
  · refine (const _ [true]).congr fun i ↦ ?_
    rw [decide_eq_true (Nat.lt_of_not_ge (mt (empty i.val).mpr i.property))]

-- Only the continuing branch has a bit to discard.
private theorem countdown_tail (h : Feasible x (fun i ↦ tally (time i - j i)))
    (lt : ∀ i, j i < time i) :
    Feasible x (fun i ↦ tally (time i - (j i + 1))) := by
  refine (h.congr ?_).trans (uncons (fun _ ↦ true) _)
  intro i
  have := lt i
  rw [show time i - j i = time i - (j i + 1) + 1 by omega, tally_succ]

/-- Run one uniform step on the original input, the elapsed tally and the current
configuration. Only visited configurations need a polynomial length bound, and
the terminal configuration need not support another transition. -/
theorem repeat_with (cfg : I → ℕ → Bits)
    (ht : Feasible x (fun i ↦ tally (time i)))
    (init : Feasible x (fun i ↦ cfg i 0))
    (sizes : Small (fun v : Visit time ↦ (x v.1).length) (fun v ↦ (cfg v.1 v.2.val).length))
    (step : Feasible (fun v : (i : I) × Fin (time i) ↦
         pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val)))
       (fun v ↦ cfg v.1 (v.2.val + 1))) :
    Feasible x (fun i ↦ cfg i (time i)) := by
  let state (i : I) (k : ℕ) :=
    pack (tally (time i - k)) (pack (x i) (pack (tally k) (cfg i k)))
  have steps : Small (width x) time := ht.growth.of_le fun i ↦ (tally_length (time i)).ge
  refine iterate time state (ht.pair ((id x).pair ((nil x).pair init))) steps ?_ ?_
  · -- The framed tallies contribute exactly twice the initial count plus two markers.
    have times := steps.reindex (fun v : Visit time ↦ v.1)
    have inputs := Small.self (fun v : Visit time ↦ (x v.1).length)
    refine (((times.add inputs).clock 2 1).add ((Small.const _ 1).add sizes)).of_le ?_
    intro v
    have := v.2.is_le
    simp only [state, pack_length, tally_length, pow_one]
    omega
  · have current := id (fun v : Visit time ↦ state v.1 v.2.val)
    refine branch (countdown_flag current.fst) ?_ ?_
    · -- Reindex the one step program on precisely the visits selected by the marker.
      let Active := {v : Visit time // decide (v.2.val < time v.1) = true}
      have lt (i : Active) := of_decide_eq_true i.property
      have live := current.reindex (fun i : Active ↦ i.val)
      have next := live.snd.trans (step.reindex fun i : Active ↦
        ⟨i.val.1, ⟨i.val.2.val, lt i⟩⟩)
      have rest := countdown_tail live.fst lt
      have index := live.snd.snd.fst.cons true
      refine ((rest.pair (live.snd.fst.pair (index.pair next))).cons true).congr fun i ↦ ?_
      simp only [reply, i.property, ite_eq_left (lt i), state, tally_succ]
    · -- The final visit already holds the required output.
      refine ((current.snd.snd.snd.reindex Subtype.val).cons false).congr fun i ↦ ?_
      have last := of_decide_eq_false i.property
      have eq := Nat.le_antisymm i.val.2.is_le (Nat.not_lt.mp last)
      rw [reply, i.property, ite_eq_right last, eq]

end SpectralSoundness.Compute.Feasible

end
