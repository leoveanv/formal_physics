/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Input
import Mathlib.Tactic.NormNum.Ineq

/-!
# Surviving slots and a common site per light occurrence

Use the original padded support of each retained occurrence. The deletion set fixes the
same surviving part of a cloud in every role and every occurrence. Counting its offsets
recovers exactly the field size times the component mass, so the two-draw damage bounds
the missing fraction. For a light occurrence the common-site theorem makes one choice
cover all ports, independently of labels or a physical state.

* `SurvivingSlot` restricts the plan's actual cloud indices, without reindexing offsets.
* `card_survivingSlot_ge` and `card_survivingSlot_le` give both bounds for one role.
* `commonSite` selects a checked site, and `slotAt` designates one offset there.
-/

public section

namespace SpectralSoundness.Input

open Finset Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- Wires of a retained occurrence, indexed by its position, not by its matrix. -/
@[expose] noncomputable def retainedWires (i : Fin (nonemptyIndices H).length) :
    Finset (Fin (activeSide H ^ 2)) :=
  walkSupport H ((nonemptyIndices H).get i)

/-- The retained support consists exactly of the ordered ports of the plan row. -/
theorem mem_retainedWires_iff (j : ℕ) (i : Fin (nonemptyIndices H).length)
    (x : Fin (activeSide H ^ 2)) :
    x ∈ retainedWires H i ↔ x ∈ Set.range ((plan H j).row i).ports :=
  (mem_logicalRow_iff H i x).symm

/-- Scalar removal leaves between one and k distinct wires at every retained index. -/
theorem card_retainedWires (i : Fin (nonemptyIndices H).length) :
    0 < (retainedWires H i).card ∧ (retainedWires H i).card ≤ k := by
  rw [retainedWires, card_walkSupport]
  exact ⟨(logicalRow H i).positive, Nat.le_of_lt_succ (H.arity _).isLt⟩

variable {j : ℕ} (D : Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)))

/-- Light occurrences are a subtype of the retained list, as in packet accounting. -/
abbrev LightRow :=
  {i : Fin (nonemptyIndices H).length // Disjoint (retainedWires H i) (heavyWires H D)}

/-- Slots of one role that remain in the selected component of the source wire. -/
abbrev SurvivingSlot (x : Fin (activeSide H ^ 2)) :=
  {s : Packets.CloudSlots (plan H j).count x // s.1 ∈ walkComponent H D x}

/-- Offset zero exists at every component site, for every role. -/
@[expose] noncomputable def slotAt {x w : Fin (activeSide H ^ 2)}
    (hw : w ∈ walkComponent H D x) : SurvivingSlot H D x :=
  ⟨⟨w, ⟨0, slotCount_pos H (walkComponent_survives H D hw).1⟩⟩, hw⟩

/-- Counting by site preserves every offset, including all copies at a single site. -/
theorem card_survivingSlot_eq (x : Fin (activeSide H ^ 2)) :
    Fintype.card (SurvivingSlot H D x) = ∑ w ∈ walkComponent H D x, slotCount H j x w := by
  let e : SurvivingSlot H D x ≃ Σ w : walkComponent H D x, Fin (slotCount H j x w) :=
    { toFun := fun s ↦ ⟨⟨s.val.1, s.property⟩, s.val.2⟩
      invFun := fun s ↦ ⟨⟨s.1.val, s.2⟩, s.1.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, sum_coe_sort]

/-- The deletion-dependent restriction never exceeds a whole field of slots. -/
theorem card_survivingSlot_le (x : Fin (activeSide H ^ 2)) :
    Fintype.card (SurvivingSlot H D x) ≤ fieldSize k Δ j := by
  rw [card_survivingSlot_eq, ← sum_slotCount H j x]
  exact sum_le_sum_of_subset (subset_univ _)

/-- The loss of slots per role is at most the field size times the wire damage. -/
theorem card_survivingSlot_ge (x : Fin (activeSide H ^ 2)) :
    fieldSize k Δ j * (1 - wireDamage H D x) ≤ (Fintype.card (SurvivingSlot H D x) : ℝ) := by
  rw [card_survivingSlot_eq, Nat.cast_sum]
  simp only [slotCount_eq, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (walkComponent_mass_ge H D x) (Nat.cast_nonneg _)

/-- Light wires satisfy the quarter-loss hypothesis of the missing-role bound. -/
theorem wireDamage_le_quarter (hk : 2 ≤ k) {x : Fin (activeSide H ^ 2)}
    (hx : x ∉ heavyWires H D) : wireDamage H D x ≤ 1 / 4 := by
  have h : 4 ≤ lightDenominator k Δ :=
    (Nat.le_mul_of_pos_right 4 (show 0 < k by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  apply ((notMem_heavyWires_iff H D x).mp hx).trans
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h :
    (4 : ℝ) ≤ lightDenominator k Δ)

/-- In particular, even a light wire not incident to a row has a surviving slot. -/
theorem survivingSlot_nonempty (hk : 2 ≤ k) {x : Fin (activeSide H ^ 2)}
    (hx : x ∉ heavyWires H D) : Nonempty (SurvivingSlot H D x) := by
  apply Fintype.card_pos_iff.mp
  apply (Nat.cast_pos (α := ℝ)).mp
  refine lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.two_pow_pos _)) ?_)
    (card_survivingSlot_ge H D x)
  exact sub_pos.mpr ((wireDamage_le_quarter H D hk hx).trans_lt (by norm_num))

variable (hk : 2 ≤ k) (hj : 0 < j)

/-- One common site per light occurrence, chosen before seeing any packet labels. -/
@[expose] noncomputable def commonSite (i : LightRow H D) : Fin (activeSide H ^ 2) :=
  (exists_walk_common_site H D hk hj (logicalRow H i.val).positive i.property).choose

/-- The chosen site receives slots in every affected component. -/
theorem commonSite_mem (i : LightRow H D) {x : Fin (activeSide H ^ 2)}
    (hx : x ∈ retainedWires H i.val) : commonSite H D hk hj i ∈ walkComponent H D x :=
  (exists_walk_common_site H D hk hj (logicalRow H i.val).positive i.property).choose_spec.1 x hx

/-- All indices at the common site survive, including symmetry and the row's color. -/
theorem commonSite_survives (i : LightRow H D) (t : Fin (Δ + 2)) :
    Sum.inl (commonSite H D hk hj i, t) ∉ D :=
  (exists_walk_common_site H D hk hj (logicalRow H i.val).positive i.property).choose_spec.2 t

end SpectralSoundness.Input

end
