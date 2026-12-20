/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Checks
public import SpectralSoundness.Physical.Exposure
public import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# A fixed placement at the checked vertex

Freeze the physical symbols off one site and every packet label on it. Within this
sector change only the payload array. All global placements, hence also the exposure
event and the decoder's role choices, remain fixed.

* `cloudSector` puts these coordinates back in cloud order.
* `cloudSector_packet` identifies the same slot in both orders.
* `cloudSector_roles` proves that on exposure the local and global first roles agree.
  Keeping an entire site block prevents a spurious earlier choice at the vertex.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (w : Fin N)

/-- The physical reference outside the singleton support of the color check. -/
abbrev OtherSites :=
  {v // v ∉ Set.range (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))} →
    Fin p.dimension

/-- Separate exactly the site symbol acted on by the color check. -/
noncomputable def siteSplit : (Fin N → Fin p.dimension) ≃ Fin p.dimension × p.OtherSites w :=
  (wireBasis (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))).trans
    ((singletonBasis w p.dimension).prodCongr (Equiv.refl _))

/-- The selected site is the first factor, without any further alphabet change. -/
theorem siteSplit_fst (z : Fin N → Fin p.dimension) : (p.siteSplit w z).1 = z w := rfl

variable (o : p.OtherSites w) (l : p.Labels w) (y z : p.Payload w)

/-- A payload assignment in a fixed sector, expressed in the decoder's coordinates. -/
noncomputable def cloudSector : p.Word :=
  p.regroup ((p.siteSplit w).symm ((p.vertexBasis w).symm (l, y), o))

/-- Reading a packet of the site in cloud order just exchanges source and site tags. -/
theorem cloudSector_packet (x : Fin N) (j : Fin (2 * G - 1)) (n : Fin (p.count x w)) :
    p.cloudSector w o l y x j ⟨w, n⟩ =
      (l (j, ⟨x, n⟩), fun b ↦ y (j, ⟨x, n⟩, b)) := by
  let v := (p.siteSplit w).symm ((p.vertexBasis w).symm (l, y), o)
  change ((p.vertexBasis w (v w)).1 (j, ⟨x, n⟩),
    fun b ↦ (p.vertexBasis w (v w)).2 (j, ⟨x, n⟩, b)) = _
  rw [← p.siteSplit_fst w v, show p.siteSplit w v = _ from (p.siteSplit w).apply_symm_apply _,
    Equiv.apply_symm_apply]

/-- Every off-site packet is fixed, whether or not its site was kept. -/
theorem cloudSector_other (x : Fin N) (j : Fin (2 * G - 1)) (s : CloudSlots p.count x)
    (hs : s.1 ≠ w) : p.cloudSector w o l y x j s = p.cloudSector w o l z x j s := by
  have hn : s.1 ∉ Set.range (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N)))) := by
    rintro ⟨v, hv⟩
    exact hs (hv.symm.trans (Finset.mem_singleton.mp v.property))
  have he (u : Fin p.dimension) : (p.siteSplit w).symm (u, o) s.1 = o ⟨s.1, hn⟩ :=
    congrFun (congrArg Prod.snd ((p.siteSplit w).apply_symm_apply (u, o))) ⟨s.1, hn⟩
  let f := fun u : Fin p.dimension ↦
    (siteBasisEquiv p.count p.colSum p.index (2 * G - 1) s.1).symm u j ⟨x, s.2⟩
  exact congrArg f ((he ((p.vertexBasis w).symm (l, y))).trans
    (he ((p.vertexBasis w).symm (l, z))).symm)

/-- Changing only payloads preserves all labels, including any duplicate. -/
theorem cloudSector_label (x : Fin N) (j : Fin (2 * G - 1)) (s : CloudSlots p.count x) :
    (p.cloudSector w o l y x j s).1 = (p.cloudSector w o l z x j s).1 := by
  by_cases hs : s.1 = w
  · rcases s with ⟨v, n⟩
    change v = w at hs
    subst v
    rw [cloudSector_packet, cloudSector_packet]
  · rw [cloudSector_other _ _ _ _ _ z _ _ _ hs]

variable (keep : Fin N → Finset (Fin N)) (i : I)

/-- The decoder retains the identical placement inside each labeled sector. -/
theorem cloudSector_placement (x : Fin N) :
    p.componentPlacement keep x (p.cloudSector w o l y x) =
      p.componentPlacement keep x (p.cloudSector w o l z x) :=
  funext fun j ↦ funext fun s ↦ p.cloudSector_label w o l y z x j s

variable [Field F] [DecidableEq F] (seed : F × F) (target : p.Targets keep i)

/-- The exposure and legal placement restrictions select whole payload sectors. -/
theorem cloudSector_event :
    (p.legalFor keep i (p.cloudSector w o l y) ∧
      p.exposed keep i seed target (p.cloudSector w o l y)) ↔
    (p.legalFor keep i (p.cloudSector w o l z) ∧
      p.exposed keep i seed target (p.cloudSector w o l z)) := by
  have he : p.labelSets keep (p.cloudSector w o l y) =
      p.labelSets keep (p.cloudSector w o l z) := by
    funext x j
    simp only [labelSets, componentLabels, cloudSector_placement p w o l y z]
  simp only [legalFor, exposed, available, he,
    cloudSector_placement p w o l y z, cloudSector_label p w o l y z]

variable (hl : p.Legal w l) (ht : ∀ a, (target a).val.1 = w)

omit [Field F] [DecidableEq F] in
include ht in
/-- Each observed wire retains all offsets at this site, not just its target. -/
theorem cloudSector_keep (a : Fin (p.row i).arity) : w ∈ keep ((p.row i).ports a) := by
  have h := (p.mem_componentSlots keep _ _).mp (target a).property
  rwa [ht a] at h

include ht in
/-- On exposure an earlier role cannot appear only locally. Conversely every globally
chosen role supplies its requested label at the site, so the two prefixes coincide. -/
theorem cloudSector_roles (hy : p.exposed keep i seed target (p.cloudSector w o l y)) :
    p.vertexRoles w l hl i seed =
      rowRoles p.slope (p.row i).ports (p.labelSets keep (p.cloudSector w o l y)) seed := by
  apply rowRoles_eq_of_subset
  · intro a j b hb
    obtain ⟨⟨x, n⟩, hx, hn⟩ := (p.mem_slotLabels_labeledSlots w l hl _ j b).mp hb
    change x = (p.row i).ports a at hx
    subst x
    have hm := p.cloudSector_keep w keep i target ht a
    refine Finset.mem_image.mpr ⟨⟨⟨w, n⟩, (p.mem_componentSlots keep _ _).mpr hm⟩,
      Finset.mem_univ _, ?_⟩
    simpa only [componentPlacement, cloudSector_packet] using hn
  · intro a j hj
    have he := hy.2 a j hj
    apply (mem_availableRoles ..).mpr
    apply (p.mem_slotLabels_labeledSlots w l hl _ j _).mpr
    have hw := ht a
    generalize (target a).val = s at he hw
    rcases s with ⟨v, n⟩
    change v = w at hw
    subst v
    exact ⟨⟨_, n⟩, rfl, by simpa only [cloudSector_packet] using he⟩

end SpectralSoundness.Physical.Plan

end
