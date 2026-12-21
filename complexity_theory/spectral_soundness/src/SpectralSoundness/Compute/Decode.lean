/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers
public import SpectralSoundness.Generator.Frames

/-!
# Reading counted streams into framed tables

The reader keeps the decoded prefix in order and the unread tape, including the caller's
suffix. Each step invokes a single-record parser on that tape and frames its answer.
The parser's growth bound controls every answer in terms of the original tape length.

* `decode_many` uses a separate tally to pay for all occurrences, even empty codewords.
* `gamma_list` reads a gamma count and gamma-coded entries. Each entry pays at least
  one bit, so the count can be expanded into a tally without expanding the entries.
* `block` repeats this construction on rows. Even an empty row has a count field.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction Complexity Generator

variable {I A : Type} {x y : I → Bits}

-- A single occurrence followed by the caller's suffix fits inside the original tape.
private theorem decoded_size {xs : I → List A} {e out : A → Bits}
    (one : Feasible (fun v : A × Bits ↦ e v.1 ++ v.2) (fun v ↦ pack (out v.1) v.2))
    (count : Feasible x (fun i ↦ tally (xs i).length))
    (tape : Feasible x (fun i ↦ (xs i).flatMap e ++ y i)) :
    Small (width x) (width fun i ↦ series out (xs i)) := by
  have len := count.growth.of_le fun i ↦ (tally_length (xs i).length).ge
  refine Small.series (enc := fun _ ↦ out) len ?_
  let Occ := (i : I) × {a // a ∈ xs i}
  refine (one.fst.growth.reindex fun v : Occ ↦ (v.2.val, y v.1)).comp ?_
  refine (tape.growth.reindex fun v : Occ ↦ v.1).of_le fun v ↦ ?_
  have sub := ((List.singleton_sublist.mpr v.2.property).flatMap e).append_right (y v.1)
  rw [List.flatMap_singleton] at sub
  exact sub.length_le

-- Only the decoded side of the cursor is framed; the rest is ready for the next call.
private def cursor (e out : A → Bits) (xs : List A) (rest : Bits) (j : ℕ) : Bits :=
  pack (series out (xs.take j)) ((xs.drop j).flatMap e ++ rest)

-- The live index guarantees a next record, not necessarily a nonempty unread tape.
private theorem decode_step {xs : I → List A} {e out : A → Bits} {j : I → ℕ}
    (one : Feasible (fun v : A × Bits ↦ e v.1 ++ v.2) (fun v ↦ pack (out v.1) v.2))
    (h : Feasible x (fun i ↦ cursor e out (xs i) (y i) (j i)))
    (lt : ∀ i, j i < (xs i).length) :
    Feasible x (fun i ↦ cursor e out (xs i) (y i) (j i + 1)) := by
  let a i := (xs i)[j i]'(lt i)
  let rest i := ((xs i).drop (j i + 1)).flatMap e ++ y i
  have field : Feasible x (fun i ↦ e (a i) ++ rest i) := by
    refine h.snd.congr fun i ↦ ?_
    rw [List.drop_eq_getElem_cons (lt i), List.flatMap_cons, List.append_assoc]
  have next := field.trans (one.reindex fun i ↦ (a i, rest i))
  refine ((h.fst.append next.fst.framed).pair next.snd).congr fun i ↦ ?_
  rw [cursor, List.take_succ_eq_append_getElem (lt i), series_append]
  simp only [series, List.flatMap_singleton, a, rest]

/-- Parse exactly the supplied count of records and return the framed answers paired
with the untouched suffix. No lower bound on codeword length is required. -/
theorem decode_many {xs : I → List A} {e out : A → Bits}
    (one : Feasible (fun v : A × Bits ↦ e v.1 ++ v.2)
      (fun v ↦ pack (out v.1) v.2))
    (count : Feasible x (fun i ↦ tally (xs i).length))
    (tape : Feasible x (fun i ↦ (xs i).flatMap e ++ y i)) :
    Feasible x (fun i ↦ pack (series out (xs i)) (y i)) := by
  let time i := (xs i).length
  let cfg i := cursor e out (xs i) (y i)
  have init : Feasible x (fun i ↦ cfg i 0) := (nil x).pair tape
  refine (repeat_with cfg count init ?_ ?_).congr fun i ↦ ?_
  · -- Every visit stores at most the full output table and the full input stream.
    have total := decoded_size one count tape
    refine Small.pack ?_ ?_
    · refine (total.reindex fun v : Visit time ↦ v.1).of_le fun v ↦ ?_
      exact ((List.take_sublist v.2.val (xs v.1)).flatMap fun a ↦ frame (out a)).length_le
    · refine (tape.growth.reindex fun v : Visit time ↦ v.1).of_le fun v ↦ ?_
      exact (((List.drop_sublist v.2.val (xs v.1)).flatMap e).append_right (y v.1)).length_le
  · exact decode_step one (id _).snd.snd fun v ↦ v.2.isLt
  · simp only [cfg, cursor, List.take_length, List.drop_length, List.flatMap_nil, List.nil_append]

-- A binary count can be expanded safely when every record pays for one bit of the tally.
private theorem count_le_body {e : A → Bits} (pos : ∀ a, 1 ≤ (e a).length) (xs : List A) :
    xs.length ≤ (xs.flatMap e).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [List.length_cons, List.flatMap_cons, List.length_append, Nat.add_comm _ 1]
    exact Nat.add_le_add (pos a) ih

-- Split the header once and charge only the count, never the numerical payloads.
private theorem decode_frame {xs : I → List A} {e out : A → Bits}
    (pos : ∀ a, 1 ≤ (e a).length)
    (one : Feasible (fun v : A × Bits ↦ e v.1 ++ v.2) (fun v ↦ pack (out v.1) v.2))
    (h : Feasible x (fun i ↦ encodeFrame e (xs i) ++ y i)) :
    Feasible x (fun i ↦ pack (series out (xs i)) (y i)) := by
  have parts : Feasible x (fun i ↦ pack (xs i).length.bits ((xs i).flatMap e ++ y i)) := by
    refine gamma_split (h.congr fun i ↦ ?_)
    rw [encodeFrame, List.append_assoc]
  refine decode_many one (parts.fst.to_tally (parts.snd.growth.of_le fun i ↦ ?_)) parts.snd
  rw [width, List.length_append]
  exact Nat.le_add_right_of_le (count_le_body pos (xs i))

/-- Read a counted list of shifted gamma codes as framed canonical binary words. -/
theorem gamma_list {xs : I → List ℕ}
    (h : Feasible x (fun i ↦ encodeFrame gammaEncode (xs i) ++ y i)) :
    Feasible x (fun i ↦ pack (series Nat.bits (xs i)) (y i)) :=
  decode_frame (fun a ↦ (gammaEncode_length a).1) (gamma_split (id _)) h

/-- Read a counted block of gamma lists, preserving row boundaries and empty rows. -/
theorem block {xs : I → List (List ℕ)}
    (h : Feasible x (fun i ↦ blockBits (xs i) ++ y i)) :
    Feasible x (fun i ↦ pack (series (series Nat.bits) (xs i)) (y i)) := by
  refine decode_frame (e := encodeFrame gammaEncode) ?_ (gamma_list (id _)) h
  intro row
  rw [encodeFrame, List.length_append]
  exact Nat.le_add_right_of_le (gammaEncode_length row.length).1

end SpectralSoundness.Compute.Feasible

end
