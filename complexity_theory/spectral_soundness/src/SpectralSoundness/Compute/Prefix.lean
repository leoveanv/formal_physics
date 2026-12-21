/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words

/-!
# Reading unary lengths and cutting words

A run of ones followed by zero gives a count without a separate length argument.
The first scan pairs the ones already read with the remaining input. The first
zero ends that scan, leaving the following bits untouched.

* `unary_fst` and `unary_snd` project the count and the suffix of this field.
* `take` and `drop` spend one tally mark per step, moving at most one bit from
  the unread suffix into the prefix. Both words stay fixed past the end of input.
* `unary_block` reads a length and repacks the indicated block with its suffix.

Both iterations pay for their counts and every intermediate word using the
lengths of computed data. Only the programs' bit tests control termination.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x u v : I → Bits} {n : I → ℕ}

-- A nonempty word supplies its own branch bit, even when its tail is empty.
private theorem first_bit {b : I → Bool} (h : Feasible x (fun i ↦ b i :: v i)) :
    Feasible x (fun i ↦ [b i]) := by
  refine h.trans (by_flag b ?_ ?_)
  · exact (const _ [true]).congr fun i ↦ by rw [i.property]
  · exact (const _ [false]).congr fun i ↦ by rw [i.property]

-- The zero is consumed on the terminal visit, not on the last positive visit.
private theorem unary_view (m j : ℕ) (w : Bits) :
    tally (m - j) ++ false :: w = decide (j < m) ::
      (if j < m then tally (m - (j + 1)) ++ false :: w else w) := by
  by_cases hj : j < m
  · rw [show m - j = m - (j + 1) + 1 by omega, tally_succ, decide_eq_true hj, ite_eq_left hj]
    rfl
  · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hj), decide_eq_false hj, ite_eq_right hj]
    rfl

-- At visit j, the accumulator and the remaining tally together contain n ones.
private theorem unary_pair (h : Feasible x (fun i ↦ tally (n i) ++ false :: v i)) :
    Feasible x (fun i ↦ pack (tally (n i)) (v i)) := by
  let cfg := fun i j ↦ pack (tally j) (tally (n i - j) ++ false :: v i)
  refine iterate n cfg ((nil x).pair h) (h.growth.of_le ?_) ?_ ?_
  · intro i
    rw [width, List.length_append, tally_length]
    exact Nat.le_add_right ..
  · have bound := h.growth.reindex (fun t : Visit n ↦ t.1)
    refine (bound.add bound).of_le ?_
    rintro ⟨i, j, hj⟩
    simp only [cfg, pack_length, width, List.length_append, List.length_cons, tally_length]
    omega
  · have state := id (fun t : Visit n ↦ cfg t.1 t.2.val)
    have scan := state.snd.congr fun t ↦ unary_view (n t.1) t.2.val (v t.1)
    have bit := first_bit scan
    have rest := scan.trans (uncons _ _)
    have count := bit.ite (state.fst.cons true) state.fst
    refine (bit.append (count.pair rest)).congr ?_
    rintro ⟨i, j, hj⟩
    by_cases lt : j < n i
    · simp only [reply, cfg, List.singleton_append, lt, decide_true, ite_true, tally_succ]
    · have eq : j = n i := by omega
      simp only [reply, List.singleton_append, eq, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ite_false]

/-- Read the unary count without its terminating zero or any of the following data. -/
theorem unary_fst (h : Feasible x (fun i ↦ tally (n i) ++ false :: v i)) :
    Feasible x (fun i ↦ tally (n i)) :=
  (unary_pair h).fst

/-- Consume exactly the unary field, including its terminating zero. -/
theorem unary_snd (h : Feasible x (fun i ↦ tally (n i) ++ false :: v i)) :
    Feasible x v :=
  (unary_pair h).snd

-- A missing bit contributes the empty word, rather than a synthetic zero.
private theorem split_first (u : I → Bits) :
    Feasible u (fun i ↦ pack ((u i).take 1) ((u i).drop 1)) := by
  refine by_empty ?_ ?_
  · exact (const _ (pack [] [])).congr fun i ↦ by rw [i.property]; rfl
  · have word := (id (fun i : {i // u i ≠ []} ↦ u i.val)).congr fun i ↦
      (List.cons_head_tail i.property).symm
    exact ((first_bit word).pair (word.trans (uncons _ _))).congr fun i ↦
      congrArg (fun w : Bits ↦ pack (w.take 1) (w.drop 1)) (List.cons_head_tail i.property)

-- Keep the countdown separate from both data words so each visit sees its next flag.
private theorem cut_pair (h : Feasible x u) (k : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ pack ((u i).take (n i)) ((u i).drop (n i))) := by
  let parts := fun i j ↦ pack ((u i).take j) ((u i).drop j)
  let cfg := fun i j ↦ pack (tally (n i - j) ++ [false]) (parts i j)
  have init := (k.append (const x [false])).pair ((nil x).pair h)
  have steps : Small (width x) n := k.growth.of_le fun i ↦ (tally_length (n i)).ge
  refine iterate n cfg init steps ?_ ?_
  · have bound := (steps.add h.growth).reindex (fun t : Visit n ↦ t.1)
    refine ((bound.add bound).add (.const _ 4)).of_le ?_
    intro t
    simp only [cfg, parts, pack_length, List.length_append, List.length_singleton,
      tally_length, List.length_take, List.length_drop, width]
    omega
  · have state := id (fun t : Visit n ↦ cfg t.1 t.2.val)
    have scan := state.fst.congr fun t ↦ unary_view (n t.1) t.2.val []
    have bit := first_bit scan
    have cut := state.snd.snd.trans (split_first _)
    have moved := (state.snd.fst.append cut.fst).pair cut.snd
    have next := (scan.trans (uncons _ _)).pair moved
    refine (bit.append (bit.ite next state.snd)).congr ?_
    rintro ⟨i, j, hj⟩
    by_cases lt : j < n i
    · simp only [reply, cfg, parts, List.singleton_append, lt, decide_true, ite_true,
        List.take_add, List.drop_drop]
    · have eq : j = n i := by omega
      simp only [reply, parts, List.singleton_append, eq, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ite_false]

/-- Keep the requested prefix, or the whole word if the tally exceeds its length. -/
theorem take (h : Feasible x u) (k : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ (u i).take (n i)) :=
  (cut_pair h k).fst

/-- Remove the requested prefix, returning the empty word at or beyond its end. -/
theorem drop (h : Feasible x u) (k : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ (u i).drop (n i)) :=
  (cut_pair h k).snd

/-- Read a unary length from the tape and separate exactly that block from the suffix. -/
theorem unary_block (h : Feasible x (fun i ↦ tally (u i).length ++ false :: (u i ++ v i))) :
    Feasible x (fun i ↦ pack (u i) (v i)) :=
  (cut_pair h.unary_snd h.unary_fst).congr fun _ ↦ by rw [List.take_left, List.drop_left]

end SpectralSoundness.Compute.Feasible

end
