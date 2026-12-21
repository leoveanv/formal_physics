/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats

/-!
# Feasible shifted Elias-gamma fields

The internal binary words are low bit first, whereas a gamma field starts with zeros
and writes the successor most significant bit first. Complementing a word makes a run
of zeros followed by a one readable by the unary scanner. Only positions in computed
words are counted in unary, even if the represented integers are exponentially large.

* `predecessor` borrows across the low zeros and removes a spent high one.
* `gamma` prefixes the reversed successor with the required number of zeros.
* `gamma_split` uses that count to isolate the payload before undoing the shift,
  so another field can follow without an intervening separator.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Complexity

variable {I : Type} {x y : I → Bits} {n a : I → ℕ}

-- The elapsed tally addresses the next bit. Only the complemented prefix is accumulated.
private theorem complement (h : Feasible x y) :
    Feasible x (fun i ↦ (y i).map Bool.not) := by
  apply h.trans
  let cfg := fun i j ↦ ((y i).take j).map Bool.not
  refine (repeat_with cfg (id y).length (nil y) ?_ ?_).congr fun i ↦ ?_
  · refine (Small.self _).of_le fun v ↦ ?_
    rw [List.length_map, List.length_take]
    exact Nat.min_le_right ..
  · have state := id (fun v : (i : I) × Fin (y i).length ↦
      pack (y v.1) (pack (tally v.2.val) (cfg v.1 v.2.val)))
    have bit := (state.fst.drop state.snd.fst).head.not_bit
    refine (state.snd.snd.append bit).congr fun v ↦ ?_
    dsimp only [cfg]
    rw [List.take_succ_eq_append_getElem v.2.isLt, List.map_append,
      List.headD_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem v.2.isLt]
    rfl
  · simp only [cfg, List.take_length]

-- Complementing the input turns a run of zeros and its delimiter into a unary field.
-- Cut the original word, not the complemented copy, to recover the untouched suffix.
private theorem zero_field (h : Feasible x (fun i ↦
    List.replicate (n i) false ++ true :: y i)) :
    Feasible x (fun i ↦ pack (tally (n i)) (y i)) := by
  have inv : Feasible x (fun i ↦ tally (n i) ++ false :: (y i).map Bool.not) := by
    refine h.complement.congr fun i ↦ ?_
    rw [List.map_append, List.map_replicate, List.map_cons, Bool.not_false, Bool.not_true]
    rfl
  have count := inv.unary_fst
  refine (count.pair (h.drop count).tail).congr fun i ↦ ?_
  rw [List.drop_left' (List.length_replicate ..), List.tail_cons]

-- The borrowed digit disappears if no higher digit remains. Otherwise it becomes zero.
private theorem borrow_split (m : ℕ) (hm : m ≠ 0) :
    ∃ (k : ℕ) (u : Bits), m.bits = List.replicate k false ++ true :: u ∧
      (m - 1).bits = tally k ++ (if u.isEmpty then [] else false :: u) := by
  induction m using Nat.binaryRec' with
  | zero => contradiction
  | bit b m hb ih =>
    rw [Nat.bits_append_bit m b hb]
    cases b with
    | false =>
      have nz : m ≠ 0 := fun h ↦ Bool.false_ne_true (hb h)
      obtain ⟨k, u, hi, ho⟩ := ih nz
      refine ⟨k + 1, u, ?_, ?_⟩
      · rw [List.replicate_succ, List.cons_append, hi]
      · rw [Nat.bit_false, show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.bit1_bits,
          ho, tally_succ, List.cons_append]
    | true =>
      refine ⟨0, m.bits, rfl, ?_⟩
      rw [Nat.bit_true, Nat.add_sub_cancel]
      by_cases nz : m = 0
      · subst m
        rfl
      · have ne : m.bits ≠ [] := fun eq ↦ nz (bits_injective (eq.trans Nat.zero_bits.symm))
        rw [Nat.bit0_bits m nz, ite_eq_right (mt List.isEmpty_iff.mp ne)]
        rfl

/-- Subtract one from a binary word, saturating at zero and omitting redundant high zeros. -/
theorem predecessor (h : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ (a i - 1).bits) := by
  refine cases_on h.is_zero ?_ ?_
  · exact (nil _).congr fun i ↦ by rw [i.property]; rfl
  · choose k u hi ho using fun i : {i // a i ≠ 0} ↦ borrow_split (a i.val) i.property
    have parts := zero_field ((h.reindex Subtype.val).congr hi)
    have upper := parts.snd.is_empty.ite (nil _) (parts.snd.cons false)
    exact (parts.fst.append upper).congr fun i ↦ (ho i).symm

/-- Encode a natural number by prefixing the reversed successor digits with one zero
per digit after the leading one. The count is computed from the word, not its value. -/
theorem gamma (h : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ gammaEncode (a i)) := by
  have digits := h.increment.reverse
  refine (digits.tail.length.complement.append digits).congr fun i ↦ ?_
  simp only [gammaEncode, tally, List.length_tail, List.map_replicate, Bool.not_true]

-- Reversing a positive binary word puts the mandatory high one at the front.
private theorem leading_one (m : ℕ) (hm : m ≠ 0) : ∃ w : Bits, m.bits.reverse = true :: w := by
  induction m using Nat.binaryRec' with
  | zero => contradiction
  | bit b m hb ih =>
    rw [Nat.bits_append_bit m b hb, List.reverse_cons]
    by_cases hz : m = 0
    · rw [hb hz, hz, Nat.zero_bits]
      exact ⟨[], rfl⟩
    · obtain ⟨w, hw⟩ := ih hz
      exact ⟨w ++ [b], by rw [hw, List.cons_append]⟩

/-- Consume exactly one gamma codeword. Return its canonical binary value paired with
the untouched suffix, even when the value is zero or the suffix is empty. -/
theorem gamma_split (h : Feasible x (fun i ↦ gammaEncode (a i) ++ y i)) :
    Feasible x (fun i ↦ pack (a i).bits (y i)) := by
  choose w hw using fun i ↦ leading_one (a i + 1) (Nat.succ_ne_zero _)
  have parts := zero_field (n := fun i ↦ (w i).length) (y := fun i ↦ w i ++ y i)
    (h.congr fun i ↦ by
      simp only [gammaEncode, hw i, List.length_cons, Nat.add_sub_cancel,
        List.append_assoc, List.cons_append])
  -- Reuse the unary block reader for the digits following the leading one.
  have block := unary_block (parts.fst.append (parts.snd.cons false))
  have digits : Feasible x (fun i ↦ (a i + 1).bits) :=
    (block.fst.cons true).reverse.congr fun i ↦ by rw [← hw i, List.reverse_reverse]
  exact (digits.predecessor.pair block.snd).congr fun i ↦ by rw [Nat.add_sub_cancel]

end SpectralSoundness.Compute.Feasible

end
