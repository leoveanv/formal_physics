/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Matching.Sector

/-!
# Selected and idle payloads after sorting

At an exposed site the active registers enter interpolation in precisely the same
order as the decoder's sorted registers. Conversely, changing only active payloads
cannot change an idle sorted coordinate, even when that coordinate is padded.

* `sortedPayload_vertexAddress` reads a selected physical register in sorted order.
* `sortedPayload_idle` and `spectators_cloudSector` account for the unused records.
* `cloudSector_off_ports` keeps the full cloud of each unobserved wire fixed.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    (w : Fin N) (o : p.OtherSites w) (l : p.Labels w) (y z : p.Payload w)
    (keep : Fin N → Finset (Fin N)) (x : Fin N)

/-- The off-component reference cannot see a change at a kept site. -/
theorem spectators_cloudSector (hw : w ∈ keep x) :
    p.spectators keep x (p.cloudSector w o l y x) =
      p.spectators keep x (p.cloudSector w o l z x) := by
  funext j s
  apply cloudSector_other
  intro he
  exact s.property ((p.mem_componentSlots keep x _).mpr (he.symm ▸ hw))

variable [Field F] [DecidableEq F] (hl : p.Legal w l) (i : I) (seed : F × F)

omit [DecidableEq F] in
-- Each tagged site slot at a kept site occurs in the component, with its label unchanged.
private theorem sorted_slot (hw : w ∈ keep x) (j : Fin (2 * G - 1))
    (hc : Function.Injective (p.componentPlacement keep x (p.cloudSector w o l y x) j))
    (s : SiteSlots p.count w) (hs : s.1 = x) (b : F) :
    p.sortedPayload keep x (p.cloudSector w o l y x) (j, l (j, s), b) = y (j, s, b) := by
  rcases s with ⟨v, n⟩
  change v = x at hs
  subst v
  let t : p.componentSlots keep x := ⟨⟨w, n⟩, (p.mem_componentSlots keep x _).mpr hw⟩
  have he := p.sortedPayload_apply keep x _ j hc t b
  simpa only [componentPlacement, t, cloudSector_packet] using he

/-- Each selected physical address and its sorted counterpart hold the same symbol. -/
theorem sortedPayload_vertexAddress (hc : p.legalFor keep i (p.cloudSector w o l y))
    (a : Fin (p.row i).arity) (hw : w ∈ keep ((p.row i).ports a))
    (j : p.vertexRoles w l hl i seed a) :
    p.sortedPayload keep ((p.row i).ports a) (p.cloudSector w o l y ((p.row i).ports a))
      (j, requestedLabel p.slope seed j, seed.2) = y (p.vertexAddress w l hl i seed ⟨a, j⟩) := by
  rw [← p.label_vertexAddress w l hl i seed a j, vertexAddress_apply]
  apply sorted_slot _ _ _ _ _ _ _ hw _ (hc a j)
  exact (p.mem_sourceSlots w _ _).mp
    (chosenSlot p.slope (p.labeledSlots w l hl ((p.row i).ports a)) seed j).property

-- The physical address itself determines the port wire and the selected sorted triple.
private theorem selected_triple (j : Fin (2 * G - 1)) (n : Fin (p.count x w)) (b : F)
    (hm : (j, ⟨x, n⟩, b) ∈ Set.range (p.vertexAddress w l hl i seed)) :
    x ∈ Set.range (p.row i).ports ∧
    j ∈ firstRoles p.slope (slotLabels (p.labeledSlots w l hl x)) seed ∧
    l (j, ⟨x, n⟩) = requestedLabel p.slope seed j ∧ b = seed.2 := by
  obtain ⟨u, hu⟩ := hm
  have he := p.retag_vertexAddress w l hl i seed u
  rw [hu] at he
  have ha := (mem_range_rowPayload_iff p.slope (p.row i).ports (p.labeledSlots w l hl)
    seed x (j, ⟨x, n⟩, b)).mp ⟨u, he.symm⟩
  obtain ⟨r, hr⟩ := ha.2
  rw [chosenPayload_apply] at hr
  obtain ⟨rfl, hpair⟩ := Prod.mk.inj hr
  obtain ⟨hs, rfl⟩ := Prod.mk.inj hpair
  refine ⟨ha.1, r.property, ?_, rfl⟩
  rw [← hs]
  exact label_chosenSlot p.slope (p.labeledSlots w l hl x) seed r

variable (hu : ∀ d, d ∉ Set.range (p.vertexAddress w l hl i seed) → y d = z d)

include hu in
/-- Changes on the selected registers leave every off-row decoder input unchanged. -/
theorem cloudSector_off_ports (hx : x ∉ Set.range (p.row i).ports) :
    p.cloudSector w o l y x = p.cloudSector w o l z x := by
  funext j s
  by_cases hs : s.1 = w
  · rcases s with ⟨v, n⟩
    change v = w at hs
    subst v
    rw [cloudSector_packet, cloudSector_packet]
    exact Prod.ext rfl (funext fun b ↦ hu _ fun hm ↦
      hx (p.selected_triple w l x hl i seed j n b hm).1)
  · exact p.cloudSector_other w o l y z x j s hs

include hu in
-- A change to a real packet digit forces its sorted coordinate to be selected.
private theorem idle_slot
    (he : firstRoles p.slope (slotLabels (p.labeledSlots w l hl x)) seed =
      firstRoles p.slope (p.labelSets keep (p.cloudSector w o l y) x) seed)
    (j : Fin (2 * G - 1)) (s : p.componentSlots keep x) (b : F)
    (hd : (j, p.componentPlacement keep x (p.cloudSector w o l y x) j s, b) ∉
      Set.range (p.sortedAddress (p.labelSets keep (p.cloudSector w o l y) x) seed)) :
    (p.cloudSector w o l y x j s).2 b = (p.cloudSector w o l z x j s).2 b := by
  by_cases hs : s.val.1 = w
  · rcases s with ⟨⟨v, n⟩, hv⟩
    change v = w at hs
    subst v
    simp only [componentPlacement, cloudSector_packet] at hd ⊢
    apply hu
    intro hm
    obtain ⟨_, hj, hlab, hb⟩ := p.selected_triple w l x hl i seed j n b hm
    rw [he] at hj
    exact hd ⟨⟨j, hj⟩, by rw [hlab, hb]; rfl⟩
  · rw [p.cloudSector_other w o l y z x j s hs]

include hu in
/-- Sorting and padding preserve equality on the entire unused table, not just
the unselected roles. Other labels and other registers of a chosen role count too. -/
theorem sortedPayload_idle
    (he : firstRoles p.slope (slotLabels (p.labeledSlots w l hl x)) seed =
      firstRoles p.slope (p.labelSets keep (p.cloudSector w o l y) x) seed)
    (hc : ∀ j, Function.Injective (p.componentPlacement keep x (p.cloudSector w o l y x) j))
    (d : Fin (2 * G - 1) × F × F)
    (hd : d ∉ Set.range (p.sortedAddress (p.labelSets keep (p.cloudSector w o l y) x) seed)) :
    p.sortedPayload keep x (p.cloudSector w o l y x) d =
      p.sortedPayload keep x (p.cloudSector w o l z x) d := by
  rcases d with ⟨j, t, b⟩
  simp only [sortedPayload, cloudSector_placement p w o l z y]
  by_cases ht : ∃ s, p.componentPlacement keep x (p.cloudSector w o l y x) j s = t
  · obtain ⟨s, rfl⟩ := ht
    rw [(hc j).extend_apply, (hc j).extend_apply]
    exact p.idle_slot w o l y z keep x hl i seed hu he j s b hd
  · rw [Function.extend_apply' _ _ _ ht, Function.extend_apply' _ _ _ ht]

end SpectralSoundness.Physical.Plan

end
