/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure.Reference

/-!
# Indexing the possible hits by slot choices

A profile chooses a retained slot for each port and each of the G ranks in its
selected prefix. The ranks are fixed indices even though the roles at those ranks
depend on the sector. This gives a common index set for the entire cost sum.

* `slotByRank` reads a profile at a selected role, using the designated target
  outside the selected prefix so exchanges there act trivially.
* `exists_hitProfile` locates every requested label on an available word.
* `hitProfile_unique` distinguishes those locations by the retained records,
  without requiring any agreement of the recovered qubits.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    (keep : Fin N → Finset (Fin N)) (i : I)

/-- One independent choice per selected role on each tested wire. -/
abbrev HitProfile :=
  ∀ a : Fin (p.row i).arity, Fin G → ↥(p.componentSlots keep ((p.row i).ports a))

/-- The selected roles are ordered separately at each port. At an unselected
role or in a shortage, the target need not be moved. -/
noncomputable def slotByRank {S : Type} (target : S) (v : Fin G → S)
    (roles : Finset (Fin (2 * G - 1))) (j : Fin (2 * G - 1)) : S :=
  if h : roles.card = G then
    if hj : j ∈ roles then v ((roles.orderIsoOfFin h).symm ⟨j, hj⟩) else target
  else target

/-- On an active prefix every rank occurs exactly once. -/
theorem slotByRank_apply {S : Type} (target : S) (v : Fin G → S)
    {roles : Finset (Fin (2 * G - 1))} (h : roles.card = G) (t : Fin G) :
    slotByRank target v roles (roles.orderIsoOfFin h t) = v t := by
  simp only [slotByRank, dite_eq_left h, dite_eq_left (roles.orderIsoOfFin h t).property,
    Subtype.coe_eta, OrderIso.symm_apply_apply]

variable [Field F] [DecidableEq F] (seed : F × F) (target : p.Targets keep i)

/-- The requested packet of every selected role is at its profile slot. The target
serves only as an unused default outside the prefix. -/
def hitProfile (v : p.HitProfile keep i) (c : p.Word) : Prop :=
  p.available keep i seed c ∧
  ∀ a, ∀ j ∈ rowRoles p.slope (p.row i).ports (p.labelSets keep c) seed a,
    p.componentPlacement keep ((p.row i).ports a) (c ((p.row i).ports a)) j
      (slotByRank (target a) (v a)
        (rowRoles p.slope (p.row i).ports (p.labelSets keep c) seed a) j) =
      requestedLabel p.slope seed j

/-- Availability supplies a real packet slot at every rank. No assumption on
the sorted payload or on the validity of the recovered symbol is needed. -/
theorem exists_hitProfile (c : p.Word) (ha : p.available keep i seed c) :
    ∃ v, p.hitProfile keep i seed target v c := by
  let roles := rowRoles p.slope (p.row i).ports (p.labelSets keep c) seed
  have hn : ∀ a, (roles a).card = G := (row_active_iff ..).mp ha
  have hs (a : Fin (p.row i).arity) (j : roles a) :
      ∃ s, p.componentPlacement keep ((p.row i).ports a) (c ((p.row i).ports a)) j s =
        requestedLabel p.slope seed j := by
    have hj := (mem_availableRoles ..).mp (firstRoles_subset p.slope
      (p.labelSets keep c ((p.row i).ports a)) seed j.property)
    obtain ⟨s, _, h⟩ := Finset.mem_image.mp hj
    exact ⟨s, h⟩
  choose s hs using hs
  refine ⟨fun a t ↦ s a ((roles a).orderIsoOfFin (hn a) t), ha, ?_⟩
  intro a j hj
  obtain ⟨t, ht⟩ := ((roles a).orderIsoOfFin (hn a)).surjective ⟨j, hj⟩
  have ht' := congrArg Subtype.val ht
  change _ = j at ht'
  rw [← ht', slotByRank_apply _ _ (hn a)]
  exact hs a _

-- The two equal records may refer to different qubits, but both contain the
-- full placement on every legal wire, separately from the readout garbage.
private theorem placement_eq_of_successRecord (hG : 2 ≤ G) (c d : p.Word)
    (hc : p.legalFor keep i c) (hd : p.legalFor keep i d)
    (hr : p.successRecord keep hG seed c = p.successRecord keep hG seed d)
    (a : Fin (p.row i).arity) :
    p.componentPlacement keep ((p.row i).ports a) (c ((p.row i).ports a)) =
      p.componentPlacement keep ((p.row i).ports a) (d ((p.row i).ports a)) := by
  have h := congrFun hr ((p.row i).ports a)
  simp only [successRecord, p.successBasis_apply keep _ hG seed _ (hc a),
    p.successBasis_apply keep _ hG seed _ (hd a), Sum.inr.injEq, Prod.mk.injEq] at h
  exact h.2.1

/-- Different profiles cannot contribute to the same legal record. Distinctness
is used only within a single port and role, not across the whole word. -/
theorem hitProfile_unique (hG : 2 ≤ G) (c d : p.Word)
    (hc : p.legalFor keep i c) (hd : p.legalFor keep i d)
    (hr : p.successRecord keep hG seed c = p.successRecord keep hG seed d)
    (v w : p.HitProfile keep i) (hv : p.hitProfile keep i seed target v c)
    (hw : p.hitProfile keep i seed target w d) : v = w := by
  have hp := p.placement_eq_of_successRecord keep i seed hG c d hc hd hr
  let roles := rowRoles p.slope (p.row i).ports (p.labelSets keep c) seed
  have hn : ∀ a, (roles a).card = G := (row_active_iff ..).mp hv.1
  have he : rowRoles p.slope (p.row i).ports (p.labelSets keep d) seed = roles := by
    funext a
    unfold roles rowRoles labelSets componentLabels
    rw [hp a]
  funext a t
  let j := (roles a).orderIsoOfFin (hn a) t
  have h₁ := hv.2 a j j.property
  have h₂ := hw.2 a
  rw [he, ← hp a] at h₂
  have hs := hc a j (h₁.trans (h₂ j j.property).symm)
  rw [slotByRank_apply _ _ (hn a) t, slotByRank_apply _ _ (hn a) t] at hs
  exact hs

end SpectralSoundness.Physical.Plan

end
