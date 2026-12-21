/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin

/-!
# Unary clock words and guarded flips

The time j is represented by j ones followed by zeros. The virtual left
sentinel is one and the right sentinel is zero. Only adjacent zero-one
patterns cost energy. A guarded change to one clock bit preserves every such
pattern, not merely the property of having no violations.

* `cost_zero_iff` identifies the legal basis, including the empty clock.
* `guarded_update` keeps the legal and illegal sectors separate.
* `enabled_word` singles out the two legal times at one propagation step.
-/

@[expose] public section

namespace SpectralSoundness.History.Clock

open Finset

variable {T : ℕ}

/-- The clock word at time j, with zero-based bit indices. -/
def word (j : Fin (T + 1)) (i : Fin T) : Fin 2 :=
  if i.val < j.val then 1 else 0

/-- Zero extension past the rightmost clock bit. -/
def read (z : Fin T → Fin 2) (i : ℕ) : Fin 2 :=
  if h : i < T then z ⟨i, h⟩ else 0

/-- Count illegal transitions. The extra pair ending at the right sentinel
never contributes to this count. -/
def cost (z : Fin T → Fin 2) : ℕ :=
  #{i : Fin T | z i = 0 ∧ read z (i.val + 1) = 1}

/-- The left boundary condition is automatic at the first bit. -/
def enabled (z : Fin T → Fin 2) (i : Fin T) : Prop :=
  (i.val = 0 ∨ read z (i.val - 1) = 1) ∧ read z (i.val + 1) = 0

/-- At every natural index the padded legal word is a threshold function. -/
theorem read_word (j : Fin (T + 1)) (i : ℕ) :
    read (word j) i = if i < j.val then 1 else 0 := by
  by_cases h : i < T
  · rw [read, dite_eq_left h]
    rfl
  · simp only [read, dite_eq_right h, ite_eq_right (show ¬i < j.val by omega)]

/-- Distinct times have different unary clock words. -/
theorem word_injective (T : ℕ) : Function.Injective (word (T := T)) := by
  intro i j h
  have eq (b : ℕ) := congrArg (fun z ↦ read z b) h
  have a := eq i.val
  have b := eq j.val
  simp only [read_word, lt_self_iff_false, ite_false] at a b
  split at a <;> split at b <;> omega

/-- A zero-cost word cannot return to one after any zero, even a sentinel. -/
theorem zero_tail (z : Fin T → Fin 2) (hz : cost z = 0) {i : ℕ}
    (hi : read z i = 0) {k : ℕ} (hk : i ≤ k) : read z k = 0 := by
  have good := card_filter_eq_zero_iff.mp hz
  induction k, hk using Nat.le_induction with
  | base => exact hi
  | succ k _ ih =>
    by_cases h : k < T
    · rw [read, dite_eq_left h] at ih
      have ne : read z (k + 1) ≠ 1 :=
        fun he ↦ good ⟨k, h⟩ (mem_univ _) ⟨ih, he⟩
      omega
    · exact dite_eq_right (show ¬k + 1 < T by omega)

/-- Legal words are exactly the zero-cost strings. The first padded zero gives
the time even for the final all-ones word. -/
theorem cost_zero_iff (z : Fin T → Fin 2) :
    cost z = 0 ↔ ∃ j : Fin (T + 1), z = word j := by
  constructor
  · intro h
    have stop : ∃ i : ℕ, read z i = 0 := ⟨T, dite_eq_right (lt_irrefl T)⟩
    have le := Nat.find_min' stop (show read z T = 0 from dite_eq_right (lt_irrefl T))
    refine ⟨⟨Nat.find stop, Nat.lt_succ_of_le le⟩, ?_⟩
    funext i
    have hz : read z i.val = z i := dite_eq_left i.isLt
    change z i = if i.val < Nat.find stop then 1 else 0
    rw [← hz]
    split
    · rename_i hi
      have := Nat.find_min stop hi
      omega
    · rename_i hi
      exact zero_tail z h (Nat.find_spec stop) (le_of_not_gt hi)
  · rintro ⟨j, rfl⟩
    apply card_filter_eq_zero_iff.mpr
    intro i _ h
    obtain ⟨first, last⟩ := h
    rw [word] at first
    rw [read_word] at last
    split at first <;> split at last <;> omega

/-- A propagation guard on bit i is enabled precisely at the two times
joined by its edge. -/
theorem enabled_word (i : Fin T) (j : Fin (T + 1)) :
    enabled (word j) i ↔ j = i.castSucc ∨ j = i.succ := by
  simp only [enabled, read_word, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

-- Away from the changed index, both real clock bits and sentinels keep their values.
private theorem read_update (z : Fin T → Fin 2) (i : Fin T) (b : Fin 2)
    {k : ℕ} (hk : k ≠ i.val) : read (Function.update z i b) k = read z k := by
  unfold read
  split
  · rename_i h
    exact Function.update_of_ne (show (⟨k, h⟩ : Fin T) ≠ i from
      fun e ↦ hk (congrArg Fin.val e)) b z
  · rfl

/-- Under the propagation guard neither adjacent pair can be forbidden, before
or after the change. All other format checks see identical data. -/
theorem guarded_update (z : Fin T → Fin 2) (i : Fin T) (h : enabled z i) (b : Fin 2) :
    cost (Function.update z i b) = cost z := by
  unfold cost
  apply congrArg Finset.card
  ext j
  simp only [mem_filter, mem_univ, true_and]
  by_cases hj : j = i
  · subst j
    rw [read_update z i b (Nat.succ_ne_self _), h.2]
    simp
  rw [Function.update_of_ne hj]
  by_cases he : j.val + 1 = i.val
  · have left := h.1.resolve_left (by omega)
    rw [show i.val - 1 = j.val by omega, read, dite_eq_left j.isLt] at left
    change z j = 1 at left
    simp [left]
  · rw [read_update z i b he]

end SpectralSoundness.History.Clock

end
