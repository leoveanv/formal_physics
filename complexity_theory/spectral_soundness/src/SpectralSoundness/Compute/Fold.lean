/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats

/-!
# Left folds over serialized lists

`Feasible.fold_list` passes the count from `Feasible.count_list` to
`Feasible.repeat_with`, which runs one update per record. After each
prefix the state pairs the unread series with the encoded accumulator.
The unread series fits in the original series, so only the accumulator
needs a separate size bound.

Each step sees the original input, the accumulator and the next payload.
The frame boundary identifies that payload even when it is empty. The
terminal visit returns the accumulator without requiring another step.

* `fold_list` carries the state across the ordered entries of a computed list.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I A : Type} {x : I → Bits} {e : A → Bits} {xs : I → List A}

/-- Fold in list order using a uniform update on reachable prefix accumulators.
The size bound includes the terminal value, but the update need only handle
positions with a record left to consume. -/
theorem fold_list {B : Type} {out : B → Bits} {f : I → B → A → B} {z : I → B}
    (h : Feasible x (fun i ↦ series e (xs i)))
    (start : Feasible x (fun i ↦ out (z i)))
    (sizes : Small (fun v : Visit (fun i ↦ (xs i).length) ↦ (x v.1).length)
      (fun v ↦ (out (((xs v.1).take v.2.val).foldl (f v.1) (z v.1))).length))
    (step : Feasible (fun v : (i : I) × Fin (xs i).length ↦
        pack (x v.1) (pack (out (((xs v.1).take v.2.val).foldl (f v.1) (z v.1)))
          (e ((xs v.1).get v.2))))
      (fun v ↦ out (((xs v.1).take (v.2.val + 1)).foldl (f v.1) (z v.1)))) :
    Feasible x (fun i ↦ out ((xs i).foldl (f i) (z i))) := by
  let time i := (xs i).length
  let cfg (i : I) (j : ℕ) :=
    pack (series e ((xs i).drop j)) (out (((xs i).take j).foldl (f i) (z i)))
  suffices done : Feasible x (fun i ↦ cfg i (time i)) by
    refine done.snd.congr fun i ↦ ?_
    simp only [time, List.take_length]
  refine repeat_with cfg h.count_list (h.pair start) ?_ ?_
  · -- The full framed series pays for the suffix and its outer delimiter.
    have full := h.framed.growth.reindex (fun v : Visit time ↦ v.1)
    refine (full.add sizes).of_le fun v ↦ ?_
    have split := congrArg List.length
      (series_append e ((xs v.1).take v.2.val) ((xs v.1).drop v.2.val))
    rw [List.take_append_drop, List.length_append] at split
    simp only [cfg, width, pack_length, frame_length]
    omega
  · -- The update sees the leading payload but not the remaining series.
    let arg (v : (i : I) × Fin (xs i).length) :=
      pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val))
    have current := (id arg).snd.snd
    have split : Feasible arg (fun v ↦ pack (e ((xs v.1).get v.2))
        (series e ((xs v.1).drop (v.2.val + 1)))) := by
      refine current.fst.congr fun v ↦ ?_
      rw [List.drop_eq_getElem_cons v.2.isLt, series_cons, List.get_eq_getElem]
    have call := ((id arg).fst.pair (current.snd.pair split.fst)).trans step
    exact split.snd.pair call

end SpectralSoundness.Compute.Feasible

end
