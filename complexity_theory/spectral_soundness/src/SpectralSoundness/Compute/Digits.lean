/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words

/-!
# Feasible operations on binary registers

A natural number occupies a low-bit-first word, with the empty word for
zero. These operations let later programs update counters or inspect
digits without a clock proportional to the represented number.

* `increment` marks the initial ones on the left stack. It changes the
  first zero to one, supplying a new digit if necessary, then restores
  the marked positions as zeros. Scanning and restoring cost five and
  four actions per carried digit respectively, plus fixed overhead.
* `twice` and `half` shift the word while keeping zero canonical.
* `odd` and `is_zero` return single Boolean digits, not numeric words.
-/

public section

namespace SpectralSoundness.Compute.Feasible

-- The first uncarried suffix can be empty, in which case the new one extends the word.
private theorem carry_split (m : ℕ) :
    ∃ (k : ℕ) (u : Bits), m.bits = tally k ++ u ∧ u.headD false = false ∧
      (m + 1).bits = List.replicate k false ++ true :: u.tail := by
  induction m using Nat.binaryRec' with
  | zero => exact ⟨0, [], Nat.zero_bits, rfl, Nat.one_bits⟩
  | bit b m hb ih =>
    rw [Nat.bits_append_bit m b hb]
    cases b with
    | false =>
      refine ⟨0, false :: m.bits, rfl, rfl, ?_⟩
      rw [Nat.bit_false, Nat.bit1_bits]
      rfl
    | true =>
      obtain ⟨k, u, hm, hu, hs⟩ := ih
      refine ⟨k + 1, u, ?_, hu, ?_⟩
      · rw [tally_succ, hm, List.cons_append]
      · rw [Nat.bit_true, show 2 * m + 1 + 1 = 2 * (m + 1) by omega,
          Nat.bit0_bits _ (Nat.succ_ne_zero _), hs, List.replicate_succ, List.cons_append]

-- Expose a data bit over the framed tail. At the end marker supply a temporary zero.
private def unmark : Cmd := .branch .main (.pop .main) (.push .main false)

private def exposed (u : Bits) (s : Deck) : Deck :=
  (onTop u.tail s).push .main (u.headD false)

private theorem run_unmark (u : Bits) (s : Deck) :
    Run unmark (onTop u s) (exposed u s) 2 := by
  apply Run.branch (k := 1)
  cases u with
  | nil => exact Run.push _ .main false
  | cons _ _ => exact Run.pop _ .main

-- A zero marker protects the caller's left stack, even if it starts with ones.
private def marks (k : ℕ) (s : Deck) : Deck :=
  { s with left := tally k ++ false :: s.left }

private def scan : Cmd :=
  .loop .main (.seq (.pop .main) (.seq (.push .left true) unmark))

-- Each loop test sees an exposed digit, never a marker of the main frame.
private theorem run_scan (k j : ℕ) (u : Bits) (s : Deck) (stop : u.headD false = false) :
    Run scan (exposed (tally k ++ u) (marks j s)) (exposed u (marks (j + k) s))
      (5 * k + 1) := by
  induction k generalizing j with
  | zero =>
    apply Run.done
    exact stop
  | succ k ih =>
    rw [tally_succ, List.cons_append, show j + (k + 1) = j + 1 + k by omega]
    have body : Run (.seq (.pop .main) (.seq (.push .left true) unmark))
        (exposed (true :: (tally k ++ u)) (marks j s))
        (exposed (tally k ++ u) (marks (j + 1) s)) (1 + (1 + 2)) :=
      (Run.pop _ .main).seq ((Run.push _ .left true).seq
        (run_unmark (tally k ++ u) (marks (j + 1) s)))
    exact (Run.next rfl body (ih (j + 1))).weaken (by omega)

private def restore : Cmd :=
  .loop .left (.seq (.pop .left) (.seq (.push .main false) (.push .main true)))

-- Reinsert the carried digits as framed zeros and stop at the protected suffix.
private theorem run_restore (k : ℕ) (v : Bits) (s : Deck) :
    Run restore (onTop v (marks k s))
      (onTop (List.replicate k false ++ v) (marks 0 s)) (4 * k + 1) := by
  induction k generalizing v with
  | zero => exact Run.done rfl
  | succ k ih =>
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    have body : Run (.seq (.pop .left) (.seq (.push .main false) (.push .main true)))
        (onTop v (marks (k + 1) s)) (onTop (false :: v) (marks k s)) 3 :=
      (Run.pop _ .left).seq ((Run.push _ .main false).seq (.push _ .main true))
    exact (Run.next rfl body (ih (false :: v))).weaken (by omega)

-- The stop bit is always zero. Replacing it by a framed one handles overflow too.
private def flip : Cmd := .seq (.pop .main) (.seq (.push .main true) (.push .main true))

private theorem run_flip (u : Bits) (s : Deck) :
    Run flip (exposed u s) (onTop (true :: u.tail) s) 3 :=
  (Run.pop _ .main).seq ((Run.push _ .main true).seq (.push _ .main true))

private def carry : Cmd :=
  .seq (.seq (.push .left false) unmark) (.seq scan (.seq flip (.seq restore (.pop .left))))

private theorem run_carry (m : ℕ) (s : Deck) :
    Run carry (onTop m.bits s) (onTop (m + 1).bits s) (9 * (m.bits.length + 1)) := by
  obtain ⟨k, u, hm, stop, hs⟩ := carry_split m
  rw [hm, hs, List.length_append, tally_length]
  have sweep := run_scan k 0 u s stop
  rw [Nat.zero_add] at sweep
  have finish := (run_flip u (marks k s)).seq
    ((run_restore k (true :: u.tail) s).seq (Run.pop _ .left))
  have start := (Run.push (onTop (tally k ++ u) s) .left false).seq
    (run_unmark (tally k ++ u) (marks 0 s))
  exact (start.seq (sweep.seq finish)).weaken (by omega)

variable {I : Type} {x : I → Bits} {n : I → ℕ}

/-- Add one by propagating the carry only through the initial run of ones. -/
theorem increment (h : Feasible x (fun i ↦ (n i).bits)) :
    Feasible x (fun i ↦ (n i + 1).bits) :=
  h.trans ⟨carry, 9, 1, fun i s ↦ by rw [pow_one]; exact run_carry (n i) s⟩

private theorem bits_empty (m : ℕ) : m.bits = [] ↔ m = 0 := by
  rw [← List.length_eq_zero_iff, Nat.size_eq_bits_len, Nat.size_eq_zero]

private theorem low_bit (m : ℕ) : m.bits.headD false = decide (m % 2 = 1) := by
  rw [Nat.mod_two_of_bodd, Nat.bodd_eq_bits_head]
  cases m.bits with
  | nil => rfl
  | cons b _ => cases b <;> rfl

/-- Double a binary value, leaving zero empty instead of writing a redundant high zero. -/
theorem twice (h : Feasible x (fun i ↦ (n i).bits)) :
    Feasible x (fun i ↦ (2 * n i).bits) := by
  apply h.trans
  apply by_empty
  · refine (id _).congr fun i ↦ ?_
    rw [(bits_empty _).mp i.property, Nat.mul_zero]
  · refine ((id _).cons false).congr fun i ↦ ?_
    exact (Nat.bit0_bits _ (mt (bits_empty _).mpr i.property)).symm

/-- Drop the low digit, with an empty tail also for zero. -/
theorem half (h : Feasible x (fun i ↦ (n i).bits)) :
    Feasible x (fun i ↦ (n i / 2).bits) := by
  refine h.trans ⟨.seq unmark (.pop .main), 3, 0, ?_⟩
  intro i s
  dsimp only
  rw [← Nat.div2_val, Nat.div2_bits_eq_tail, pow_zero, Nat.mul_one]
  exact (run_unmark (n i).bits s).seq (.pop _ .main)

/-- Return the low digit as a Boolean word, supplying false at zero. -/
theorem odd (h : Feasible x (fun i ↦ (n i).bits)) :
    Feasible x (fun i ↦ [decide (n i % 2 = 1)]) := by
  have digit : Feasible x (fun i ↦ (n i).bits.headD false :: (n i).bits.tail) := by
    refine h.trans ⟨.seq unmark (.push .main true), 3, 0, ?_⟩
    intro i s
    rw [pow_zero, Nat.mul_one]
    exact (run_unmark (n i).bits s).seq (.push _ .main true)
  apply digit.trans
  apply by_flag
  · refine (const _ [true]).congr fun i ↦ ?_
    rw [← low_bit, i.property]
  · refine (const _ [false]).congr fun i ↦ ?_
    rw [← low_bit, i.property]

/-- Test the frame marker, since only zero has no binary digits. -/
theorem is_zero (h : Feasible x (fun i ↦ (n i).bits)) :
    Feasible x (fun i ↦ [decide (n i = 0)]) := by
  apply h.trans
  apply by_empty
  · refine (const _ [true]).congr fun i ↦ ?_
    rw [decide_eq_true ((bits_empty _).mp i.property)]
  · refine (const _ [false]).congr fun i ↦ ?_
    rw [decide_eq_false (mt (bits_empty _).mpr i.property)]

end SpectralSoundness.Compute.Feasible

end
