/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Words

/-!
# Arithmetic on explicit counters

A tally stores one bit per unit. To repeat a computation once per bit of a word,
carry its unprocessed suffix alongside an accumulator. The suffix itself controls
termination; the visit index is used only in the proof. Both the visit count and
all state sizes are bounded in terms of the original input length.

* `Feasible.length` counts every bit, including zeros.
* `Feasible.tally_add` concatenates counters and `Feasible.tally_sub` cancels units.
* `Feasible.tally_lt` tests whether cancellation leaves a positive remainder.
* `Feasible.tally_mul` keeps one operand and accumulates its successive multiples.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x y : I → Bits} {a b : I → ℕ}

-- A frame marker detects a positive count even when the first payload bit is zero.
private theorem has_unit (h : Feasible x y) :
    Feasible x (fun i ↦ [decide (0 < (y i).length)]) := by
  refine h.trans (by_empty ?_ ?_)
  · exact (const _ [false]).congr fun i ↦ by simp [i.property]
  · exact (const _ [true]).congr fun i ↦ by simp [List.length_pos_iff.mpr i.property]

-- Saturating removal works both for scanning a word and for truncated subtraction.
private theorem remove_unit (h : Feasible x y) : Feasible x (fun i ↦ (y i).tail) := by
  refine h.trans (by_empty ?_ ?_)
  · exact (nil _).congr fun i ↦ by simp [i.property]
  · let arg := fun i : {i // y i ≠ []} ↦ y i.val
    exact ((id arg).congr fun i ↦ (List.cons_head_tail i.property).symm).trans (uncons _ _)

-- A visit consumes one bit of the clock word, independently of its value. The last
-- visit returns the accumulator without applying the update again.
private theorem scan_width {bound : I → ℕ} (h : Feasible x y) (state : I → ℕ → Bits)
    (init : Feasible x (fun i ↦ state i 0)) (cap : Small (width x) bound)
    (limit : ∀ i j, j ≤ (y i).length → (state i j).length ≤ bound i)
    (step : Feasible (fun v : Visit (width y) ↦ state v.1 v.2.val)
      (fun v ↦ state v.1 (v.2.val + 1))) :
    Feasible x (fun i ↦ state i (y i).length) := by
  let cfg := fun i j ↦ pack ((y i).drop j) (state i j)
  refine iterate (width y) cfg (h.pair init) h.growth ?_ ?_
  · have total := (((Small.const _ 2).mul h.growth).add (.const _ 1)).add cap
    refine (total.reindex (fun v : Visit (width y) ↦ v.1)).of_le ?_
    intro v
    dsimp only [cfg, width]
    rw [pack_length, List.length_drop]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.sub_le ..)) 1)
      (limit _ _ (Nat.le_of_lt_succ v.2.isLt))
  · have cur := id (fun v : Visit (width y) ↦ cfg v.1 v.2.val)
    have next := (cur.fst.remove_unit.pair (cur.snd.trans step)).cons true
    refine (cur.fst.has_unit.ite next (cur.snd.cons false)).congr ?_
    intro v
    have le : v.2.val ≤ (y v.1).length := Nat.le_of_lt_succ v.2.isLt
    simp only [reply, cfg, width, List.length_drop, Nat.sub_pos_iff_lt, decide_eq_true_eq,
      List.tail_drop]
    by_cases lt : v.2.val < (y v.1).length
    · simp [lt]
    · simp [Nat.le_antisymm le (Nat.le_of_not_gt lt)]

-- The numerical value is paid for by the output bits of the counter program.
private theorem tally_bound (h : Feasible x (fun i ↦ tally (a i))) : Small (width x) a :=
  h.growth.of_le fun _ ↦ (tally_length _).ge

/-- Count bits by prefixing one unit for every bit scanned, regardless of its value. -/
theorem length (h : Feasible x y) : Feasible x (fun i ↦ tally (y i).length) := by
  refine scan_width h (fun _ j ↦ tally j) (nil x) h.growth ?_ ?_
  · exact fun _ j le ↦ (tally_length j).le.trans le
  · exact ((id _).cons true).congr fun _ ↦ (tally_succ _).symm

/-- Concatenation adds two unary counters without a carry or separator. -/
theorem tally_add (ha : Feasible x (fun i ↦ tally (a i))) (hb : Feasible x (fun i ↦ tally (b i))) :
    Feasible x (fun i ↦ tally (a i + b i)) :=
  (ha.append hb).congr fun _ ↦ List.replicate_append_replicate

/-- Cancel one unit per bit of the subtrahend, leaving zero unchanged on underflow. -/
theorem tally_sub (ha : Feasible x (fun i ↦ tally (a i))) (hb : Feasible x (fun i ↦ tally (b i))) :
    Feasible x (fun i ↦ tally (a i - b i)) := by
  refine (scan_width hb (fun i j ↦ tally (a i - j)) ha ha.tally_bound ?_ ?_).congr ?_
  · exact fun _ j _ ↦ (tally_length _).le.trans (Nat.sub_le _ j)
  · exact (id _).remove_unit.congr fun _ ↦ by rw [tally, List.tail_replicate, Nat.sub_sub, tally]
  · exact fun _ ↦ by rw [tally_length]

/-- Strict comparison detects a surviving unit of the second counter after cancellation. -/
theorem tally_lt (ha : Feasible x (fun i ↦ tally (a i))) (hb : Feasible x (fun i ↦ tally (b i))) :
    Feasible x (fun i ↦ [decide (a i < b i)]) :=
  (hb.tally_sub ha).has_unit.congr fun _ ↦ by simp only [tally_length, Nat.sub_pos_iff_lt]

/-- Repeated addition keeps the first factor paired with a partial product. Their
combined length never exceeds the initial pair length plus the full product. -/
theorem tally_mul (ha : Feasible x (fun i ↦ tally (a i))) (hb : Feasible x (fun i ↦ tally (b i))) :
    Feasible x (fun i ↦ tally (a i * b i)) := by
  let state := fun i j ↦ pack (tally (a i)) (tally (a i * j))
  have init := ha.pair (nil x)
  have cap := init.growth.add (ha.tally_bound.mul hb.tally_bound)
  refine (scan_width hb state init cap ?_ ?_).snd.congr ?_
  · intro i j le
    rw [tally_length] at le
    simp only [state, width, pack_length, tally_length, List.length_nil, Nat.add_zero]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _
  · have cur := id (fun v : Visit (width (fun i ↦ tally (b i))) ↦ state v.1 v.2.val)
    exact (cur.fst.pair (cur.snd.tally_add cur.fst)).congr fun _ ↦ by
      simp only [state, Nat.mul_succ]
  · exact fun _ ↦ by rw [tally_length]

end SpectralSoundness.Compute.Feasible

end
