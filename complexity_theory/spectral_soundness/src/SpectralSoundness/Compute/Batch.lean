/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats

/-!
# Converting between framed tables and counted batches

The external stream prefixes each word with its unary length and a zero. The internal
representation instead frames each word. Both encodings spend two bits per payload bit
and one delimiter per word, even for empty words.

* `print_sizes` traverses the frames and emits the length-prefixed words in order.
* `print_batch` also emits the number of records, not the number of payload bits.
* `parse_batch` uses that count to move exactly one word per step from the unread stream
  into a framed table. The unread stream retains the caller's suffix at every step.
  Equal record lengths bound the packed state by one frame around the original stream.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x y : I → Bits}

/-- Emit the batch body without a record count, preserving empty words and duplicates. -/
theorem print_sizes {v : I → List Bits} (h : Feasible x (fun i ↦ words (v i))) :
    Feasible x (fun i ↦ (v i).flatMap sized) := by
  refine h.flat_map_list (f := fun _ ↦ sized) ?_
  exact (id _).snd.sized_word

/-- Prefix the length-delimited words by their terminated unary occurrence count. -/
theorem print_batch {v : I → List Bits} (h : Feasible x (fun i ↦ words (v i))) :
    Feasible x (fun i ↦ batch (v i)) :=
  h.count_list.append (h.print_sizes.cons false)

-- Changing the record format does not change the length of any prefix.
private theorem words_length (l : List Bits) : (words l).length = (l.flatMap sized).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (pack a (words l)).length = (sized a ++ l.flatMap sized).length
    rw [pack_length, ih, List.length_append, sized, List.length_append, tally_length,
      List.length_cons]
    omega

-- Only the prefix of converted words is framed as an operand; the rest is still raw.
private def scan (l : List Bits) (rest : Bits) (j : ℕ) : Bits :=
  pack (words (l.take j)) ((l.drop j).flatMap sized ++ rest)

-- The outer frame can at most double the stream length and add one delimiter.
private theorem scan_length (l : List Bits) (rest : Bits) (j : ℕ) :
    (scan l rest j).length ≤ (frame (l.flatMap sized ++ rest)).length := by
  have split := congrArg List.length
    (List.flatMap_append (xs := l.take j) (ys := l.drop j) (f := sized))
  rw [List.take_append_drop, List.length_append] at split
  rw [scan, pack_length, words_length, frame_length, List.length_append, List.length_append]
  omega

-- A live visit guarantees a leading length field, even when its payload is empty.
private theorem scan_step {v : I → List Bits} {j : I → ℕ}
    (h : Feasible x (fun i ↦ scan (v i) (y i) (j i))) (lt : ∀ i, j i < (v i).length) :
    Feasible x (fun i ↦ scan (v i) (y i) (j i + 1)) := by
  let a i := (v i)[j i]'(lt i)
  let rest i := ((v i).drop (j i + 1)).flatMap sized ++ y i
  have next : Feasible x (fun i ↦ pack (a i) (rest i)) := by
    refine unary_block (h.snd.congr fun i ↦ ?_)
    rw [List.drop_eq_getElem_cons (lt i), List.flatMap_cons, sized, List.append_assoc,
      List.append_assoc, List.cons_append]
  refine ((h.fst.append next.fst.framed).pair next.snd).congr fun i ↦ ?_
  rw [scan, List.take_succ_eq_append_getElem (lt i), words, words, series_append]
  simp only [series, List.flatMap_singleton, a, rest, id_eq]

/-- Parse exactly the advertised number of records and return the untouched trailing bits. -/
theorem parse_batch {v : I → List Bits} (h : Feasible x (fun i ↦ batch (v i) ++ y i)) :
    Feasible x (fun i ↦ pack (words (v i)) (y i)) := by
  have header := h.congr fun i ↦ show batch (v i) ++ y i =
      tally (v i).length ++ false :: ((v i).flatMap sized ++ y i) by
    rw [batch, List.append_assoc, List.cons_append]
  let time i := (v i).length
  let cfg i := scan (v i) (y i)
  have body := header.unary_snd
  have init : Feasible x (fun i ↦ cfg i 0) := (nil x).pair body
  have sizes : Small (fun t : Visit time ↦ (x t.1).length)
      (fun t ↦ (cfg t.1 t.2.val).length) :=
    (body.framed.growth.reindex fun t : Visit time ↦ t.1).of_le fun t ↦
      scan_length (v t.1) (y t.1) t.2.val
  refine (repeat_with cfg header.unary_fst init sizes ?_).congr fun i ↦ ?_
  · exact scan_step (id _).snd.snd fun t ↦ t.2.isLt
  · simp only [cfg, scan, List.take_length, List.drop_length, List.flatMap_nil, List.nil_append]

end SpectralSoundness.Compute.Feasible

end
