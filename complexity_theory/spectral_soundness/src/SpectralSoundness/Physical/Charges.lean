/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Sites

/-!
# Surviving checks charged to a light occurrence

The common site's vertex index is the successor of the plan color. Index zero is
reserved for the symmetry of slots stored together. For each participating wire we
also use every undamaged pair internal to its own selected component. Taking a finite
union over wires counts a shared check just once and never joins sites from different
components merely because both sites occur in the union.

* `vertexRow_mem_survivingRows` places the selected color in the undeleted list.
* `mem_symmetryRows_inl` and `mem_symmetryRows_inr` describe the exact charge set.
* `symmetryRows_subset_survivingRows` allows pricing it against the original survivor.
-/

public section

namespace SpectralSoundness.Input

open Finset

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
variable {j : ℕ} (D : Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)))

/-- All undeleted packet rows, at their original indices and without repricing. -/
@[expose] noncomputable def survivingRows : Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)) :=
  univ \ D

/-- Deletion is the only reason for a check to leave the survivor set. -/
theorem mem_survivingRows (r : Walk.PacketRow (walkLaw H j) (Δ + 2)) :
    r ∈ survivingRows H D ↔ r ∉ D := by
  simp only [survivingRows, mem_sdiff, mem_univ, true_and]

/-- At the selected site, charge precisely the color of the original occurrence. -/
@[expose] noncomputable def vertexRow (hk : 2 ≤ k) (hj : 0 < j) (i : LightRow H D) :
    Walk.PacketRow (walkLaw H j) (Δ + 2) :=
  .inl (commonSite H D hk hj i, ((plan H j).color i.val).succ)

/-- Selecting the common site guarantees survival of this particular vertex row. -/
theorem vertexRow_mem_survivingRows (hk : 2 ≤ k) (hj : 0 < j) (i : LightRow H D) :
    vertexRow H D hk hj i ∈ survivingRows H D :=
  (mem_survivingRows H D _).mpr (commonSite_survives H D hk hj i _)

open Classical in
/-- Symmetry indices within a single wire's component, shared by every role. -/
@[expose] noncomputable def componentSymmetryRows (x : Fin (activeSide H ^ 2)) :
    Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)) :=
  univ.filter fun r ↦ match r with
    | .inl v => v.2 = 0 ∧ v.1 ∈ walkComponent H D x
    | .inr p => p.1.1 ∈ walkComponent H D x ∧ p.1.2 ∈ walkComponent H D x ∧
        ¬ Walk.damaged D p.1.1 p.1.2

/-- A set union avoids charging the same check twice within a light occurrence. -/
@[expose] noncomputable def symmetryRows (i : LightRow H D) :
    Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)) :=
  (retainedWires H i.val).biUnion (componentSymmetryRows H D)

/-- Exactly index zero at each participating component site is a vertex symmetry row. -/
theorem mem_symmetryRows_inl (i : LightRow H D) (w : Fin (activeSide H ^ 2))
    (t : Fin (Δ + 2)) :
    Sum.inl (w, t) ∈ symmetryRows H D i ↔
      ∃ x ∈ retainedWires H i.val, t = 0 ∧ w ∈ walkComponent H D x := by
  classical
  simp only [symmetryRows, mem_biUnion, componentSymmetryRows, mem_filter, mem_univ, true_and]

/-- Both endpoints must lie in the same wire's component; loops are included if intact. -/
theorem mem_symmetryRows_inr (i : LightRow H D) (p : Walk.SupportedPair (walkLaw H j)) :
    Sum.inr p ∈ symmetryRows H D i ↔
      ∃ x ∈ retainedWires H i.val, p.1.1 ∈ walkComponent H D x ∧
        p.1.2 ∈ walkComponent H D x ∧ ¬ Walk.damaged D p.1.1 p.1.2 := by
  classical
  simp only [symmetryRows, mem_biUnion, componentSymmetryRows, mem_filter, mem_univ, true_and]

/-- No color check can be counted in the symmetry sum, even at a shared site. -/
theorem vertexRow_notMem_symmetryRows (hk : 2 ≤ k) (hj : 0 < j) (i i' : LightRow H D) :
    vertexRow H D hk hj i ∉ symmetryRows H D i' := by
  intro h
  obtain ⟨_, _, he, _⟩ := (mem_symmetryRows_inl H D i' _ _).mp h
  exact Fin.succ_ne_zero _ he

/-- A component site retains all indices, and undamaged pairs retain the sorted check. -/
theorem symmetryRows_subset_survivingRows (i : LightRow H D) :
    symmetryRows H D i ⊆ survivingRows H D := by
  intro r hr
  rw [mem_survivingRows]
  rcases r with ⟨w, t⟩ | p
  · obtain ⟨x, _, _, hw⟩ := (mem_symmetryRows_inl H D i w t).mp hr
    exact (walkComponent_survives H D hw).2 t
  · obtain ⟨_, _, _, _, h⟩ := (mem_symmetryRows_inr H D i p).mp hr
    exact fun hp ↦ h (.inl ((Walk.pair_deleted_iff D p).mpr hp))

end SpectralSoundness.Input

end
