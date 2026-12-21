/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words

/-!
# Feasible bit tests and exact word comparison

A data bit may be zero, so a reader cannot infer the end of a word from
its head alone. The tests below use the frame marker separately.

* `is_empty`, `head` and `tail` inspect an operand even when it is empty.
* `not_bit` and `cons_bit` manipulate single-bit flags.
* `equal` strips matching heads from a packed pair. It accepts only when
  both words end at once, and rejects a mismatch or a strict prefix.

The length of the common prefix bounds the number of continuing steps.
Only the two unread suffixes are passed to the step program, not this bound.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x y z : I → Bits}

/-- Test the frame marker, distinguishing an empty word from one headed by zero. -/
theorem is_empty (h : Feasible x y) :
    Feasible x (fun i ↦ [(y i).isEmpty]) := by
  apply h.trans
  apply by_empty
  · exact (const _ [true]).congr fun i ↦ by rw [i.property]; rfl
  · exact (const _ [false]).congr fun i ↦ by simp [i.property]

-- Only after the marker test is a payload bit guaranteed to exist.
private theorem nonempty_view (y : I → Bits) :
    Feasible (fun i : {i // y i ≠ []} ↦ y i.val)
      (fun i ↦ (y i.val).headD false :: (y i.val).tail) := by
  refine (id _).congr fun i ↦ ?_
  cases e : y i.val with
  | nil => exact (i.property e).elim
  | cons => rfl

/-- Return one bit even at end of input, using zero there. -/
theorem head (h : Feasible x y) :
    Feasible x (fun i ↦ [(y i).headD false]) := by
  apply h.trans
  apply by_empty
  · exact (const _ [false]).congr fun i ↦ by rw [i.property]; rfl
  · apply (nonempty_view y).trans
    apply by_flag
    · exact (const _ [true]).congr fun i ↦ by rw [i.property]
    · exact (const _ [false]).congr fun i ↦ by rw [i.property]

/-- Discard one data bit when present and preserve the empty word otherwise. -/
theorem tail (h : Feasible x y) :
    Feasible x (fun i ↦ (y i).tail) := by
  apply h.trans
  apply by_empty
  · exact (nil _).congr fun i ↦ by rw [i.property]; rfl
  · exact (nonempty_view y).trans (uncons _ _)

/-- Complement a computed flag, keeping its single-bit representation. -/
theorem not_bit {b : I → Bool} (h : Feasible x (fun i ↦ [b i])) :
    Feasible x (fun i ↦ [!(b i)]) :=
  (h.ite (const _ [false]) (const _ [true])).congr fun i ↦ by cases b i <;> rfl

/-- Prefix a computed bit without putting a delimiter before the remaining word. -/
theorem cons_bit {b : I → Bool} (h : Feasible x (fun i ↦ [b i])) (g : Feasible x y) :
    Feasible x (fun i ↦ b i :: y i) :=
  h.append g

-- The common prefix counts continuing steps only; even two empty inputs need a final test.
private def common : Bits → Bits → ℕ
  | a :: u, b :: v => if a = b then common u v + 1 else 0
  | _, _ => 0

private theorem common_le (u v : Bits) : common u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [common]
  | cons a u ih =>
    cases v with
    | nil => exact Nat.zero_le _
    | cons b v =>
      rw [common, List.length_cons]
      split
      · exact Nat.succ_le_succ (ih v)
      · exact Nat.zero_le _

-- The leading bit requests another step. A stopping reply carries the answer instead.
private def compareStep (u v : Bits) : Bits :=
  if u.isEmpty then [false, v.isEmpty]
  else if v.isEmpty then [false, false]
  else if u.headD false = v.headD false then true :: pack u.tail v.tail
  else [false, false]

private theorem compare_step_feasible (h : Feasible x y) (g : Feasible x z) :
    Feasible x (fun i ↦ compareStep (y i) (z i)) := by
  have same : Feasible x (fun i ↦ [decide ((y i).headD false = (z i).headD false)]) := by
    refine (h.head.ite g.head g.head.not_bit).congr fun i ↦ ?_
    cases (y i).headD false <;> cases (z i).headD false <;> rfl
  have next := (h.tail.pair g.tail).cons true
  have reject := const x [false, false]
  refine (h.is_empty.ite (g.is_empty.cons false)
    (g.is_empty.ite reject (same.ite next reject))).congr fun i ↦ ?_
  simp only [compareStep, decide_eq_true_eq]

-- Removing one matched bit preserves the answer and subtracts one from the clock.
private theorem compare_step_reply (u v : Bits) (j : ℕ) (hj : j ≤ common u v) :
    compareStep (u.drop j) (v.drop j) = decide (j < common u v) ::
      (if j < common u v then pack (u.drop (j + 1)) (v.drop (j + 1)) else [decide (u = v)]) := by
  induction j generalizing u v with
  | zero =>
    cases u <;> cases v
    · rfl
    · rfl
    · rfl
    · rename_i a u b v
      by_cases e : a = b <;> simp [compareStep, common, e]
  | succ j ih =>
    cases u with
    | nil => simp [common] at hj
    | cons a u =>
      cases v with
      | nil => simp [common] at hj
      | cons b v =>
        by_cases e : a = b
        · subst b
          simp only [common, ite_true, Nat.succ_le_succ_iff] at hj
          simpa [common] using ih u v hj
        · simp [common, e] at hj

/-- Compare all payload bits and both endpoints, so no proper prefix compares equal. -/
theorem equal (h : Feasible x y) (g : Feasible x z) :
    Feasible x (fun i ↦ [decide (y i = z i)]) := by
  let time := fun i ↦ common (y i) (z i)
  let cfg := fun i j ↦ pack ((y i).drop j) ((z i).drop j)
  have init := h.pair g
  refine iterate time cfg init (h.growth.of_le fun i ↦ common_le (y i) (z i)) ?_ ?_
  · -- Every packed suffix pair fits inside the original pair.
    refine (init.growth.reindex (fun v : Visit time ↦ v.1)).of_le fun v ↦ ?_
    simp only [cfg, width, pack_length, List.length_drop]
    omega
  · have state := id (fun v : Visit time ↦ cfg v.1 v.2.val)
    exact (compare_step_feasible state.fst state.snd).congr fun v ↦
      compare_step_reply (y v.1) (z v.1) v.2.val (Nat.le_of_lt_succ v.2.isLt)

end SpectralSoundness.Compute.Feasible

end
