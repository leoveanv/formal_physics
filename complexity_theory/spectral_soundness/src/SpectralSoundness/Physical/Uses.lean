/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Charges

/-!
# Multiplicities of the actual light-row charges

A retained occurrence injects into the original list, so restricting to light rows
does not increase wire incidence. Every use of a vertex row has a participating wire
at its site. For a pair symmetry row even its first endpoint alone witnesses a wire,
since the two endpoints must belong to a common component. Thus the original incidence
bound and the walk's column bound suffice, without counting packet offsets or roles.

* `retainedWires_incident_le` supplies the logical degree in packet accounting.
* `vertexRow_uses_le` and `symmetryRows_uses_le` give its two check reuse bounds.
-/

public section

namespace SpectralSoundness.Input

open Finset Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- Keeping only positive arities preserves the original overlap-based incidence bound. -/
theorem retainedWires_incident_le (x : Fin (activeSide H ^ 2)) :
    #{i | x ∈ retainedWires H i} ≤ Δ + 1 := by
  refine le_trans ?_ (walk_incident_count_le H x)
  refine card_le_card_of_injOn (nonemptyIndices H).get ?_
    (List.nodup_iff_injective_get.mp (nonemptyIndices_nodup H)).injOn
  exact fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩

variable {j : ℕ} (D : Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)))

-- The first endpoint suffices for pairs: no symmetry row crosses between components.
private def chargeSite : Walk.PacketRow (walkLaw H j) (Δ + 2) → Fin (activeSide H ^ 2)
  | .inl v => v.1
  | .inr p => p.1.1

-- Compare directly with the set of original occurrences meeting the column support.
private theorem uses_at_site_le (w : Fin (activeSide H ^ 2)) (s : Finset (LightRow H D))
    (h : ∀ i ∈ s, ∃ x ∈ retainedWires H i.val, w ∈ walkComponent H D x) :
    s.card ≤ 2 * fieldSize k Δ j * (Δ + 1) := by
  let origins := univ.filter fun x ↦ 0 < walkLaw H j x w
  have hcard : origins.card ≤ 2 * fieldSize k Δ j :=
    (walkLaw_positive_column_le H j w).trans (Nat.le_mul_of_pos_left _ Nat.zero_lt_two)
  rw [Nat.mul_comm]
  refine le_trans ?_ ((card_rows_meeting_le H origins).trans (Nat.mul_le_mul_left _ hcard))
  refine card_le_card_of_injOn (fun i ↦ (nonemptyIndices H).get i.val) ?_ ?_
  · intro i hi
    obtain ⟨x, hx, hw⟩ := h i hi
    exact mem_filter.mpr ⟨mem_univ _, not_disjoint_iff.mpr
      ⟨x, hx, mem_filter.mpr ⟨mem_univ _, (walkComponent_survives H D hw).1⟩⟩⟩
  · intro i _ i' _ he
    exact Subtype.ext (List.nodup_iff_injective_get.mp (nonemptyIndices_nodup H) he)

/-- A color row is charged only by occurrences with a nonempty support at its site. -/
theorem vertexRow_uses_le (hk : 2 ≤ k) (hj : 0 < j) (r : Walk.PacketRow (walkLaw H j) (Δ + 2)) :
    #{i | vertexRow H D hk hj i = r} ≤ 2 * fieldSize k Δ j * (Δ + 1) := by
  apply uses_at_site_le H D (chargeSite H r)
  intro i hi
  rw [← (mem_filter.mp hi).2]
  obtain ⟨x, hx⟩ := card_pos.mp (card_retainedWires H i.val).1
  exact ⟨x, hx, commonSite_mem H D hk hj i hx⟩

/-- Symmetry reuse counts occurrences, never the number of blocks using the same check. -/
theorem symmetryRows_uses_le (r : Walk.PacketRow (walkLaw H j) (Δ + 2)) :
    #{i | r ∈ symmetryRows H D i} ≤ 2 * fieldSize k Δ j * (Δ + 1) := by
  apply uses_at_site_le H D (chargeSite H r)
  intro i hi
  replace hi := (mem_filter.mp hi).2
  rcases r with ⟨w, t⟩ | p
  · obtain ⟨x, hx, _, hw⟩ := (mem_symmetryRows_inl H D i w t).mp hi
    exact ⟨x, hx, hw⟩
  · obtain ⟨x, hx, hw, _⟩ := (mem_symmetryRows_inr H D i p).mp hi
    exact ⟨x, hx, hw⟩

end SpectralSoundness.Input

end
