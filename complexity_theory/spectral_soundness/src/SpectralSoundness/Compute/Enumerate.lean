/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats

/-!
# Uniform enumeration from a computed count

A tally pays for the number of calls. The list of call indices is built
by appending the framed elapsed tally at each visit. The first `k` frames
cost exactly `k ^ 2` bits. In the subsequent scan, each record carries
only its index; the original input is supplied separately by the scan.

* `Feasible.range` builds the framed indices in increasing order.
* `Feasible.concatenate` runs one program at every index and joins its replies.
* `Feasible.tabulate` frames each reply to retain even empty records.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x : I → Bits} {n : I → ℕ}

-- Each new index adds its own frame without changing the existing prefix.
private theorem range_succ (k : ℕ) :
    series tally (List.range (k + 1)) = series tally (List.range k) ++ frame (tally k) := by
  simp only [List.range_succ, series, List.flatMap_append, List.flatMap_singleton]

-- The successive frame lengths are the odd numbers starting at one.
private theorem range_length (k : ℕ) : (series tally (List.range k)).length = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [range_succ, List.length_append, ih, frame_length, tally_length, Nat.pow_two,
      Nat.pow_two, Nat.succ_mul k, Nat.mul_succ]
    omega

/-- Produce a delimited tally for each index strictly below the computed count. -/
theorem range (h : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ series tally (List.range (n i))) := by
  refine repeat_with (fun _ k ↦ series tally (List.range k)) h (nil x) ?_ ?_
  · refine ((h.tally_bound.pow 2).reindex fun v : Visit n ↦ v.1).of_le fun v ↦ ?_
    rw [range_length]
    exact Nat.pow_le_pow_left v.2.is_le 2
  · have state := (id (fun v : (i : I) × Fin (n i) ↦
      pack (x v.1) (pack (tally v.2.val) (series tally (List.range v.2.val))))).snd
    exact (state.snd.append state.fst.framed).congr fun v ↦ (range_succ v.2.val).symm

/-- Concatenate the unframed answers of a single program on all valid indices in order. -/
theorem concatenate {f : (i : I) → Fin (n i) → Bits}
    (h : Feasible x (fun i ↦ tally (n i)))
    (step : Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ f v.1 v.2)) :
    Feasible x (fun i ↦ (List.ofFn (f i)).flatten) := by
  -- The dependent pair records the domain of each call in the proof, not on the tape.
  let calls (i : I) := List.ofFn fun j : Fin (n i) ↦ (⟨i, j⟩ : (i : I) × Fin (n i))
  let encode (v : (i : I) × Fin (n i)) := tally v.2.val
  have indices : Feasible x (fun i ↦ series encode (calls i)) := by
    refine h.range.congr fun i ↦ ?_
    have eq : List.range (n i) = (calls i).map (fun v ↦ v.2.val) := by
      apply List.ext_getElem
      · rw [List.length_range, List.length_map, List.length_ofFn]
      · intro j hj hk
        rw [List.getElem_range, List.getElem_map, List.getElem_ofFn]
    rw [eq, series, List.flatMap_map]
    rfl
  refine (indices.flat_map_list (f := fun _ v ↦ f v.1 v.2) ?_).congr ?_
  · -- Membership identifies the saved input with the first component of the call.
    refine ((id _).congr ?_).trans
      (step.reindex fun v : (i : I) × {a // a ∈ calls i} ↦ v.2.val)
    intro v
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp v.2.property
    rw [← hj]
  · intro i
    rw [List.flatMap_def, List.map_ofFn]
    rfl

/-- Preserve the record boundaries of an indexed family, including empty replies. -/
theorem tabulate {f : (i : I) → Fin (n i) → Bits}
    (h : Feasible x (fun i ↦ tally (n i)))
    (step : Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ f v.1 v.2)) :
    Feasible x (fun i ↦ words (List.ofFn (f i))) := by
  refine (h.concatenate (f := fun i j ↦ frame (f i j)) step.framed).congr fun i ↦ ?_
  rw [words, series, List.flatMap_def, List.map_ofFn]
  rfl

end SpectralSoundness.Compute.Feasible

end
