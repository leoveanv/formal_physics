/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats

/-!
# Indexing serialized lists

* `Feasible.drop_list` discards one frame per step, stopping at the record count
  even if the requested index is larger. Each suffix fits in the original series.
* `Feasible.get_list` reads the first payload of a nonempty suffix.
* `Feasible.take_list` subtracts the suffix length in bits to locate the cut.

The frame delimiters, not the contents of the payloads, determine all boundaries.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I A : Type} {x : I → Bits} {n : I → ℕ} {e : A → Bits} {xs : I → List A}

private theorem series_cut (e : A → Bits) (l : List A) (j : ℕ) :
    series e l = series e (l.take j) ++ series e (l.drop j) := by
  rw [← series_append, List.take_append_drop]

private theorem unpack_drop (h : Feasible x (fun i ↦ series e ((xs i).drop (n i))))
    (hn : ∀ i, n i < (xs i).length) :
    Feasible x (fun i ↦ pack (e ((xs i)[n i]'(hn i))) (series e ((xs i).drop (n i + 1)))) := by
  refine h.congr fun i ↦ ?_
  rw [List.drop_eq_getElem_cons (hn i), series_cons]

/-- Discard the requested number of frames, returning the empty series past the end. -/
theorem drop_list (h : Feasible x (fun i ↦ series e (xs i)))
    (k : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ series e ((xs i).drop (n i))) := by
  let time i := min (n i) (xs i).length
  let cfg i j := series e ((xs i).drop j)
  refine (repeat_with cfg (k.binary.tally_min h.count_list) h ?_ ?_).congr ?_
  · refine (h.growth.reindex (fun v : Visit time ↦ v.1)).of_le ?_
    intro v
    dsimp only [width, cfg]
    rw [series_cut e (xs v.1) v.2.val, List.length_append]
    exact Nat.le_add_left ..
  · let arg := fun v : (i : I) × Fin (time i) ↦
      pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val))
    have lt (v : (i : I) × Fin (time i)) : v.2.val < (xs v.1).length :=
      Nat.lt_of_lt_of_le v.2.isLt (Nat.min_le_right ..)
    exact (unpack_drop (id arg).snd.snd lt).snd
  · intro i
    dsimp only [cfg]
    rcases Nat.le_total (n i) (xs i).length with le | le
    · rw [Nat.min_eq_left le]
    · rw [Nat.min_eq_right le, List.drop_length, List.drop_eq_nil_of_le le]

/-- Read the payload at a valid zero-based index, including an empty payload. -/
theorem get_list (h : Feasible x (fun i ↦ series e (xs i)))
    (k : Feasible x (fun i ↦ tally (n i))) (hn : ∀ i, n i < (xs i).length) :
    Feasible x (fun i ↦ e ((xs i)[n i]'(hn i))) :=
  (unpack_drop (h.drop_list k) hn).fst

/-- Keep the requested number of frames, or the whole series if the tally is larger. -/
theorem take_list (h : Feasible x (fun i ↦ series e (xs i)))
    (k : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ series e ((xs i).take (n i))) := by
  have bits := h.length.tally_sub (h.drop_list k).length
  refine (h.take bits).congr fun i ↦ ?_
  rw [series_cut e (xs i) (n i), List.length_append, Nat.add_sub_cancel, List.take_left]

end SpectralSoundness.Compute.Feasible

end
