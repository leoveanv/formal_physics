/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Address
public import SpectralSoundness.Physical.Encoding

/-!
# Routing one vertex sector inside the encoded state

Fix every site but one, and fix that site's labels. A single nonzero coefficient then
specifies the placement for the entire sector. It also certifies local distinctness.
Changing a selected payload changes only the share addressed by its label and register.

* `placement_of_encoded_sector_ne_zero` supplies a common placement, and
  `legal_of_placement` restricts its injectivity to each local source block.
* `readShares_vertexAddress` identifies every threshold input for a given row and seed.
* `selected_of_readShares_ne` confines changes to those inputs. In particular both
  the spectator qubits and the omitted shares remain fixed during local recovery.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (w : Fin N)

/-- Site symbols outside the vertex, in the coordinates of the embedded check. -/
abbrev SiteRest :=
  {x // x ∉ Set.range (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))} → Fin p.dimension

variable (t : p.SiteRest w)

/-- Vary one physical symbol, leaving every other site in the fixed assignment. -/
noncomputable def siteWord (v : Fin p.dimension) : Fin N → Fin p.dimension :=
  (wireBasis (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))).symm (fun _ ↦ v, t)

/-- The selected site sees the supplied symbol exactly. -/
theorem siteWord_self (v : Fin p.dimension) : p.siteWord w t v w = v := by
  let e := Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N)))
  have h := (wireBasis e).apply_symm_apply (fun _ ↦ v, t)
  exact congrFun (congrArg Prod.fst h) ⟨w, Finset.mem_singleton_self w⟩

/-- No change to the selected symbol affects a different site. -/
theorem siteWord_other (v v' : Fin p.dimension) {y : Fin N} (hy : y ≠ w) :
    p.siteWord w t v y = p.siteWord w t v' y := by
  let e := Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N)))
  have hn : y ∉ Set.range e := by
    rintro ⟨s, rfl⟩
    exact hy (Finset.mem_singleton.mp s.property)
  have h (u : Fin p.dimension) := congrArg Prod.snd
    ((wireBasis e).apply_symm_apply (fun _ ↦ u, t))
  exact congrFun ((h v).trans (h v').symm) ⟨y, hn⟩

variable (l : p.Labels w)

/-- Fix the label controls as well as all other sites. Only the local payload varies. -/
noncomputable def sectorWord (u : p.Payload w) : Fin N → Fin p.dimension :=
  p.siteWord w t ((p.vertexBasis w).symm (l, u))

/-- A packet at the chosen site consists of its fixed label and its current payload. -/
theorem regroup_sectorWord (u : p.Payload w) (x : Fin N) (j : Fin (2 * G - 1))
    (k : Fin (p.count x w)) :
    p.regroup (p.sectorWord w t l u) x j ⟨w, k⟩ =
      (l (j, ⟨x, k⟩), fun b ↦ u (j, ⟨x, k⟩, b)) := by
  change ((p.vertexBasis w (p.sectorWord w t l u w)).1 (j, ⟨x, k⟩),
    fun b ↦ (p.vertexBasis w (p.sectorWord w t l u w)).2 (j, ⟨x, k⟩, b)) = _
  rw [sectorWord, siteWord_self, Equiv.apply_symm_apply]

-- Remote packets stay intact, not just their control labels.
private theorem regroup_sectorWord_other (u v : p.Payload w) (x : Fin N)
    (j : Fin (2 * G - 1)) {y : Fin N} (hy : y ≠ w) (k : Fin (p.count x y)) :
    p.regroup (p.sectorWord w t l u) x j ⟨y, k⟩ =
      p.regroup (p.sectorWord w t l v) x j ⟨y, k⟩ := by
  exact congrArg (fun r ↦ (siteBasisEquiv p.count p.colSum p.index (2 * G - 1) y).symm
    r j ⟨x, k⟩) (p.siteWord_other w t _ _ hy)

/-- One supported word fixes the label bijections even at the zero entries of its sector. -/
theorem placement_of_encoded_sector_ne_zero [Field F] [Fintype F] [DecidableEq F]
    (ψ : (Fin N → Fin 2) → ℂ) {u : p.Payload w}
    (h : p.encoded ψ (p.sectorWord w t l u) ≠ 0) :
    ∃ d : p.Placement, ∀ v x j s, (p.regroup (p.sectorWord w t l v) x j s).1 = d x j s := by
  refine ⟨fun x j ↦ Equiv.ofBijective _ (p.bijective_labels_of_encoded_ne_zero ψ h x j), ?_⟩
  rintro v x j ⟨y, k⟩
  change _ = (p.regroup (p.sectorWord w t l u) x j ⟨y, k⟩).1
  by_cases hy : y = w
  · subst y
    rw [regroup_sectorWord, regroup_sectorWord]
  · rw [p.regroup_sectorWord_other w t l v u x j hy]

variable (d : p.Placement)
    (hd : ∀ u x j s, (p.regroup (p.sectorWord w t l u) x j s).1 = d x j s)

-- A local slot has the same label as the corresponding offset in its cloud.
include hd in
private theorem label_at_site (x : Fin N) (j : Fin (2 * G - 1)) (k : Fin (p.count x w)) :
    l (j, ⟨x, k⟩) = d x j ⟨w, k⟩ := by
  have h := hd (fun _ ↦ p.qubit 0) x j ⟨w, k⟩
  rw [regroup_sectorWord] at h
  exact h

include hd in
/-- Two slots with the same local source, role and label coincide by global injectivity. -/
theorem legal_of_placement : p.Legal w l := by
  intro x j
  rintro ⟨⟨a, k⟩, ha⟩ ⟨⟨b, m⟩, hb⟩ h
  have hax : a = x := (p.mem_sourceSlots w x _).mp ha
  have hbx : b = x := (p.mem_sourceSlots w x _).mp hb
  subst a b
  change l (j, ⟨x, k⟩) = l (j, ⟨x, m⟩) at h
  rw [p.label_at_site w t l d hd, p.label_at_site w t l d hd] at h
  have hkm : k = m := eq_of_heq (Sigma.mk.inj ((d x j).injective h)).2
  subst m
  rfl

variable [Field F]

/-- The copy and source owning a register, obtained by inverting the affine request. -/
def payloadOwner (a : p.Address w) : (F × F) × Fin N :=
  ((l (a.1, a.2.1) - p.slope a.1 * a.2.2, a.2.2), a.2.1.1)

include hd in
/-- In a placed sector, each local register gives its owner's share at its own role. -/
theorem readShares_payloadOwner (u : p.Payload w) (a : p.Address w) :
    p.readShares d (p.sectorWord w t l u) (p.payloadOwner w l a) a.1 = u a := by
  obtain ⟨j, ⟨x, k⟩, b⟩ := a
  change p.readShares d _ ((l (j, ⟨x, k⟩) - p.slope j * b, b), x) j = _
  rw [p.label_at_site w t l d hd, p.readShares_lookup d _ x j ⟨w, k⟩ b, regroup_sectorWord]

variable [DecidableEq F] (hl : p.Legal w l) (i : I) (seed : F × F)

/-- The role selector addresses the requested copy on the ordered source port. -/
theorem payloadOwner_vertexAddress (a : Fin (p.row i).arity)
    (j : p.vertexRoles w l hl i seed a) :
    p.payloadOwner w l (p.vertexAddress w l hl i seed ⟨a, j⟩) = p.copyPorts i seed a := by
  let r := p.vertexAddress w l hl i seed ⟨a, j⟩
  have hx : r.2.1.1 = (p.row i).ports a :=
    congrArg Prod.fst (p.retag_vertexAddress w l hl i seed ⟨a, j⟩)
  change ((l (j, r.2.1) - p.slope j * seed.2, seed.2), r.2.1.1) = _
  have h : l (j, r.2.1) = requestedLabel p.slope seed j :=
    p.label_vertexAddress w l hl i seed a j
  rw [hx, h, requestedLabel, add_sub_cancel_right]
  rfl

include hd in
/-- The interpolation input is the actual share, even for an arbitrary payload assignment. -/
theorem readShares_vertexAddress (u : p.Payload w) (a : Fin (p.row i).arity)
    (j : p.vertexRoles w l hl i seed a) :
    p.readShares d (p.sectorWord w t l u) (p.copyPorts i seed a) j =
      u (p.vertexAddress w l hl i seed ⟨a, j⟩) := by
  have h := p.readShares_payloadOwner w t l d hd u (p.vertexAddress w l hl i seed ⟨a, j⟩)
  rw [payloadOwner_vertexAddress] at h
  exact h

include hd in
/-- If the untouched payloads agree, any changed share must belong to a selected role
of a port of this copy. In particular no share of any other copy can change. -/
theorem selected_of_readShares_ne {u v : p.Payload w}
    (huv : ∀ r, r ∉ Set.range (p.vertexAddress w l hl i seed) → u r = v r)
    {q : (F × F) × Fin N} {j : Fin (2 * G - 1)}
    (hne : p.readShares d (p.sectorWord w t l u) q j ≠
      p.readShares d (p.sectorWord w t l v) q j) :
    ∃ a, p.copyPorts i seed a = q ∧ j ∈ p.vertexRoles w l hl i seed a := by
  unfold readShares at hne
  generalize hs : (d q.2 j).symm (requestedLabel p.slope q.1 j) = s at hne
  obtain ⟨y, k⟩ := s
  by_cases hy : y = w
  · subst y
    rw [regroup_sectorWord, regroup_sectorWord] at hne
    let r : p.Address w := (j, ⟨q.2, k⟩, q.1.2)
    have hr : r ∈ Set.range (p.vertexAddress w l hl i seed) :=
      of_not_not fun h ↦ hne (huv r h)
    have hq : p.payloadOwner w l r = q := by
      change ((l (j, ⟨q.2, k⟩) - p.slope j * q.1.2, q.1.2), q.2) = _
      rw [p.label_at_site w t l d hd, ← hs, Equiv.apply_symm_apply, requestedLabel,
        add_sub_cancel_right]
    -- Matching the local address identifies both the port and its actual chosen role.
    obtain ⟨⟨a, b⟩, hb⟩ := hr
    rw [← hb, payloadOwner_vertexAddress] at hq
    have hj : b.val = j := congrArg Prod.fst hb
    exact ⟨a, hq, hj ▸ b.property⟩
  · exact (hne (congrArg (fun packet ↦ packet.2 q.1.2)
      (p.regroup_sectorWord_other w t l u v q.2 j hy k))).elim

end SpectralSoundness.Physical.Plan

end
