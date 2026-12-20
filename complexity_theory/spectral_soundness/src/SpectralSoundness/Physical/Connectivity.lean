/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Charges
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Checked exchanges connect each surviving slot block

A site contributes a clique of its own offsets. An undamaged link between component
sites joins all offsets across those sites. To lift a site path, use offset zero at
each intermediate site; the endpoint cliques let the path use any prescribed slots.
No loop check is needed to exchange two slots stored together.

* `slotGraph_connected` gives the graph hypothesis of the permutation bound per role.
* `exchangeRow` chooses index zero or the actual sorted supported pair.
* `rowSites_exchangeRow` identifies the sites on which that check acts.
* `exchangeRow_mem_symmetryRows` places every edge charge inside the row's single union.
-/

public section

namespace SpectralSoundness.Input

open Finset

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
variable {j : ℕ} (D : Finset (Walk.PacketRow (walkLaw H j) (Δ + 2)))

/-- Distinct slots may exchange at a checked site or across any undamaged link. -/
@[expose] noncomputable def slotGraph (x : Fin (activeSide H ^ 2)) :
    SimpleGraph (SurvivingSlot H D x) where
  Adj a b := a ≠ b ∧ (a.val.1 = b.val.1 ∨ ¬ Walk.damaged D a.val.1 b.val.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp Eq.symm (mt (Walk.damaged_comm D _ _).mp)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {x : Fin (activeSide H ^ 2)}

/-- Local offsets use the vertex check even if the pair loop at that site was deleted. -/
theorem slotGraph_adj_iff (a b : SurvivingSlot H D x) :
    (slotGraph H D x).Adj a b ↔
      a ≠ b ∧ (a.val.1 = b.val.1 ∨ ¬ Walk.damaged D a.val.1 b.val.1) :=
  Iff.rfl

-- A repeated offset needs no exchange, so site paths need not be simple.
private theorem reachable_of_link (a b : SurvivingSlot H D x)
    (h : a.val.1 = b.val.1 ∨ ¬ Walk.damaged D a.val.1 b.val.1) :
    (slotGraph H D x).Reachable a b := by
  by_cases hab : a = b
  · subst b
    exact .refl _
  exact SimpleGraph.Adj.reachable ((slotGraph_adj_iff H D a b).mpr ⟨hab, h⟩)

-- Strengthen the endpoint to any offset above the last site of the path.
private theorem reachable_of_path (a : SurvivingSlot H D x) {w : Fin (activeSide H ^ 2)}
    (h : Relation.ReflTransGen (fun u v ↦ u ∈ walkComponent H D x ∧
      v ∈ walkComponent H D x ∧ ¬ Walk.damaged D u v) a.val.1 w) :
    ∀ b : SurvivingSlot H D x, b.val.1 = w → (slotGraph H D x).Reachable a b := by
  induction h with
  | refl => exact fun b hb ↦ reachable_of_link H D a b (.inl hb.symm)
  | tail _ e ih =>
    intro b hb
    refine (ih (slotAt H D e.1) rfl).trans (reachable_of_link H D _ b (.inr ?_))
    rw [hb]
    exact e.2.2

/-- Every surviving role block of a light wire is connected, including a singleton. -/
theorem slotGraph_connected (hk : 2 ≤ k) (hx : x ∉ heavyWires H D) :
    (slotGraph H D x).Connected := by
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, survivingSlot_nonempty H D hk hx⟩
  intro a b
  exact reachable_of_path H D a (walkComponent_connected H D a.property b.property) b rfl

-- Both endpoint orders remain in the component; the pair row uses the sorted one.
private theorem sorted_sites_mem (a b : SurvivingSlot H D x) :
    min a.val.1 b.val.1 ∈ walkComponent H D x ∧ max a.val.1 b.val.1 ∈ walkComponent H D x := by
  rcases le_total a.val.1 b.val.1 with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨a.property, b.property⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨b.property, a.property⟩

/-- Any two slots in a block determine a supported pair, prior to testing deletion. -/
@[expose] noncomputable def slotPair (a b : SurvivingSlot H D x) :
    Walk.SupportedPair (walkLaw H j) :=
  ⟨(min a.val.1 b.val.1, max a.val.1 b.val.1), min_le_max, by
    obtain ⟨hu, hv⟩ := sorted_sites_mem H D a b
    simpa only [pow_two] using walkLaw_sq_pos_of_support H j
      (walkComponent_survives H D hu).1 (walkComponent_survives H D hv).1⟩

/-- Use local symmetry for equal sites and the unique sorted pair otherwise. -/
@[expose] noncomputable def exchangeRow (a b : SurvivingSlot H D x) :
    Walk.PacketRow (walkLaw H j) (Δ + 2) :=
  if a.val.1 = b.val.1 then .inl (a.val.1, 0) else .inr (slotPair H D a b)

/-- The selected check touches precisely the physical sites of the two slots. -/
theorem rowSites_exchangeRow (a b : SurvivingSlot H D x) :
    Walk.rowSites (exchangeRow H D a b) = {a.val.1, b.val.1} := by
  unfold exchangeRow
  split
  next h => rw [Walk.rowSites, h, pair_eq_singleton]
  next =>
    change {min a.val.1 b.val.1, max a.val.1 b.val.1} = _
    rcases le_total a.val.1 b.val.1 with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, pair_comm]

/-- Every allowed exchange on an incident block has its check in the symmetry sum. -/
theorem exchangeRow_mem_symmetryRows (i : LightRow H D) (hx : x ∈ retainedWires H i.val)
    {a b : SurvivingSlot H D x} (hab : (slotGraph H D x).Adj a b) :
    exchangeRow H D a b ∈ symmetryRows H D i := by
  unfold exchangeRow
  split
  · exact (mem_symmetryRows_inl H D i _ _).mpr ⟨x, hx, rfl, a.property⟩
  next h =>
    have hd := ((slotGraph_adj_iff H D a b).mp hab).2.resolve_left h
    obtain ⟨hu, hv⟩ := sorted_sites_mem H D a b
    refine (mem_symmetryRows_inr H D i _).mpr ⟨x, hx, hu, hv, ?_⟩
    change ¬ Walk.damaged D (min a.val.1 b.val.1) (max a.val.1 b.val.1)
    rcases le_total a.val.1 b.val.1 with hle | hle
    · rwa [min_eq_left hle, max_eq_right hle]
    · rwa [min_eq_right hle, max_eq_left hle, Walk.damaged_comm]

end SpectralSoundness.Input

end
