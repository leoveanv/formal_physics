/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words

/-!
# Traversal of serialized lists

Each step of a scan receives the original input and just one element.
The machine keeps the unread series, the input and the output accumulated
in list order. It stops on the empty series, even if some individual
payloads are empty. Neither the list length nor the position is advice.

* `Feasible.flat_map_list` concatenates the step answers. Their total size
  is bounded by the record count times a uniform bound from step growth.
* `Feasible.count_list` emits one bit for each occurrence.
* `Feasible.map_list` frames each answer to preserve the record boundaries.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I A : Type} {x : I → Bits} {xs : I → List A} {e : A → Bits}

-- The bound counts occurrences, not distinct elements.
private theorem flat_map_length {l : List A} {f : A → Bits} {b : ℕ}
    (bound : ∀ a ∈ l, (f a).length ≤ b) :
    (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm _ b]
    exact Nat.add_le_add (bound a List.mem_cons_self)
      (ih fun z hz ↦ bound z (List.mem_cons_of_mem _ hz))

-- The whole series dominates each payload, giving a common output bound on each input.
private theorem output_bound {f : I → A → Bits}
    (h : Feasible x (fun i ↦ series e (xs i)))
    (step : Feasible (fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val))
      (fun v ↦ f v.1 v.2.val)) :
    Small (width x) (fun i ↦ ((xs i).flatMap (f i)).length) := by
  obtain ⟨K, d, cap⟩ := step.growth
  have count := h.growth.of_le fun i ↦ count_le_series e (xs i)
  refine (count.mul (((id x).pair h).growth.clock K d)).of_le fun i ↦ ?_
  refine flat_map_length fun a ha ↦ (cap ⟨i, ⟨a, ha⟩⟩).trans ?_
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp only [width]
  obtain ⟨s, t, eq⟩ := List.mem_iff_append.mp ha
  rw [eq, series_append, series_cons, pack_length, pack_length, List.length_append, pack_length]
  omega

-- The position describes the invariant but is not a field of the machine state.
private def cursor (e : A → Bits) (x : Bits) (l : List A) (f : A → Bits) (j : ℕ) : Bits :=
  pack (series e (l.drop j)) (pack x ((l.take j).flatMap f))

-- The two changing fields are bounded by the full serialized input and full output.
private theorem cursor_length (e : A → Bits) (x : Bits) (l : List A) (f : A → Bits) (j : ℕ) :
    (cursor e x l f j).length ≤ (pack (series e l) (frame x)).length + (l.flatMap f).length := by
  have unread := congrArg List.length (series_append e (l.take j) (l.drop j))
  have written := congrArg List.length
    (List.flatMap_append (xs := l.take j) (ys := l.drop j) (f := f))
  rw [List.take_append_drop, List.length_append] at unread written
  rw [cursor, pack_length, pack_length, pack_length, frame_length]
  omega

-- A delimiter remains even for an empty payload, so only the empty suffix stops the scan.
private theorem has_next {n : I → ℕ}
    (h : Feasible x (fun i ↦ series e ((xs i).drop (n i)))) :
    Feasible x (fun i ↦ [decide (n i < (xs i).length)]) := by
  refine h.trans (by_empty ?_ ?_)
  · refine (const _ [false]).congr fun i ↦ ?_
    have le := count_le_series e ((xs i.val).drop (n i.val))
    rw [i.property, List.length_nil, List.length_drop] at le
    rw [decide_eq_false (show ¬n i.val < (xs i.val).length by omega)]
  · refine (const _ [true]).congr fun i ↦ ?_
    have lt : n i.val < (xs i.val).length := by
      apply Nat.lt_of_not_ge
      intro le
      apply i.property
      rw [List.drop_eq_nil_of_le le]
      rfl
    rw [decide_eq_true lt]

-- Membership justifies calling the step on the leading frame of the unread suffix.
private theorem advance {J : Type} {f : I → A → Bits}
    (step : Feasible (fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val))
      (fun v ↦ f v.1 v.2.val))
    (i : J → I) (j : J → ℕ) (lt : ∀ v, j v < (xs (i v)).length) :
    Feasible (fun v ↦ cursor e (x (i v)) (xs (i v)) (f (i v)) (j v))
      (fun v ↦ cursor e (x (i v)) (xs (i v)) (f (i v)) (j v + 1)) := by
  let src v := cursor e (x (i v)) (xs (i v)) (f (i v)) (j v)
  let a v := (xs (i v))[j v]'(lt v)
  have split : Feasible src
      (fun v ↦ pack (e (a v)) (series e ((xs (i v)).drop (j v + 1)))) := by
    refine (id src).fst.congr fun v ↦ ?_
    rw [List.drop_eq_getElem_cons (lt v), series_cons]
  have saved := (id src).snd
  have call := (saved.fst.pair split.fst).trans
    (step.reindex fun v ↦ ⟨i v, a v, List.getElem_mem (lt v)⟩)
  refine split.snd.pair (saved.fst.pair ((saved.snd.append call).congr fun v ↦ ?_))
  rw [List.take_succ_eq_append_getElem (lt v), List.flatMap_append, List.flatMap_singleton]

/-- Concatenate the outputs of a uniform step on the original input paired with each
record. No bound on intermediate strings is required of the caller. -/
theorem flat_map_list {f : I → A → Bits}
    (h : Feasible x (fun i ↦ series e (xs i)))
    (step : Feasible (fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val))
      (fun v ↦ f v.1 v.2.val)) :
    Feasible x (fun i ↦ (xs i).flatMap (f i)) := by
  let time i := (xs i).length
  let cfg i := cursor e (x i) (xs i) (f i)
  refine iterate time cfg ?_ (h.growth.of_le fun i ↦ count_le_series e (xs i)) ?_ ?_
  · exact h.pair ((id x).pair (nil x))
  · have total := (h.pair (id x).framed).growth.add (output_bound h step)
    exact (total.reindex fun v : Visit time ↦ v.1).of_le fun v ↦
      cursor_length e (x v.1) (xs v.1) (f v.1) v.2.val
  · have state := id fun v : Visit time ↦ cfg v.1 v.2.val
    refine branch (has_next state.fst) ?_ ?_
    · let Active := {v : Visit time // decide (v.2.val < time v.1) = true}
      have next := advance step (fun v : Active ↦ v.val.1) (fun v ↦ v.val.2.val)
        (fun v ↦ of_decide_eq_true v.property)
      refine (next.cons true).congr fun v ↦ ?_
      have lt := of_decide_eq_true v.property
      simp only [reply, cfg, decide_eq_true lt, ite_eq_left lt]
    · refine ((state.snd.snd.reindex Subtype.val).cons false).congr fun v ↦ ?_
      have last := of_decide_eq_false v.property
      simp only [reply, time, decide_eq_false last, ite_eq_right last,
        List.take_of_length_le (Nat.not_lt.mp last)]

/-- Count occurrences rather than payload bits, including empty and duplicate records. -/
theorem count_list (h : Feasible x (fun i ↦ series e (xs i))) :
    Feasible x (fun i ↦ tally (xs i).length) := by
  refine (h.flat_map_list (f := fun _ _ ↦ [true]) (const _ [true])).congr fun i ↦ ?_
  exact (List.flatMap_pure_eq_map (fun _ ↦ true) (xs i)).trans List.map_const'

/-- Frame each result of the step to obtain a serialized list in the original order. -/
theorem map_list {B : Type} {out : B → Bits} {f : I → A → B}
    (h : Feasible x (fun i ↦ series e (xs i)))
    (step : Feasible (fun v : (i : I) × {a // a ∈ xs i} ↦ pack (x v.1) (e v.2.val))
      (fun v ↦ out (f v.1 v.2.val))) :
    Feasible x (fun i ↦ series out ((xs i).map (f i))) := by
  refine (h.flat_map_list (f := fun i a ↦ frame (out (f i a))) step.framed).congr fun i ↦ ?_
  exact (List.flatMap_map (f i) (fun b ↦ frame (out b)) (xs i)).symm

end SpectralSoundness.Compute.Feasible

end
