/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Completeness.Routing

/-!
# Uniqueness of the charging site

At a fixed physical word the global placement routes each requested packet to one site.
Take a port of the row, which exists even for a zero projector. Two sites activating
the same copy would each have at least G of its requests among only 2G − 1 roles.
A shared role therefore identifies the sites.

* `word_active` records a placed label array and the local activation test.
* `word_active_unique` proves that at most one site can match.
* `sum_activationCharge_le` also accounts for the row's single color.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} [Field F] [DecidableEq F]
    (p : Plan N G B g F I)

/-- Activation on a physical basis word with valid placement. The row reads only
local labels, but global injectivity prevents reuse of a packet at another site. -/
def word_active (z : Fin N → Fin p.dimension) (w : Fin N) (i : I) (seed : F × F) : Prop :=
  (∃ d : p.Placement, ∀ x j s, (p.regroup z x j s).1 = d x j s) ∧
    ∃ hl : p.Legal w (p.vertexBasis w (z w)).1,
      p.vertex_active w (p.vertexBasis w (z w)).1 hl i seed

/-- All payloads in the same placed sector have the same active row-copies. -/
theorem word_active_sectorWord (w : Fin N) (t : p.SiteRest w) (l : p.Labels w)
    (hl : p.Legal w l) (i : I) (seed : F × F) (ha : p.vertex_active w l hl i seed)
    (d : p.Placement)
    (hd : ∀ u x j s, (p.regroup (p.sectorWord w t l u) x j s).1 = d x j s)
    (u : p.Payload w) : p.word_active (p.sectorWord w t l u) w i seed := by
  refine ⟨⟨d, hd u⟩, ?_⟩
  rw [sectorWord, siteWord_self, Equiv.apply_symm_apply]
  exact ⟨hl, ha⟩

-- A local offer of the requested label is witnessed by an actual offset in the cloud.
private theorem request_at_site (z : Fin N → Fin p.dimension) (w : Fin N)
    (hl : p.Legal w (p.vertexBasis w (z w)).1) (x : Fin N) (seed : F × F)
    {j : Fin (2 * G - 1)}
    (hj : j ∈ availableRoles p.slope (slotLabels
      (p.labeledSlots w (p.vertexBasis w (z w)).1 hl x)) seed) :
    ∃ k : Fin (p.count x w), (p.regroup z x j ⟨w, k⟩).1 = requestedLabel p.slope seed j := by
  obtain ⟨⟨y, k⟩, hy, hk⟩ := (p.mem_slotLabels_labeledSlots w _ hl x j _).mp
    ((mem_availableRoles ..).mp hj)
  change y = x at hy
  subst y
  exact ⟨k, hk⟩

-- Two threshold sets in one port cannot fit disjointly in the role alphabet.
private theorem common_role (hG : 2 ≤ G) {s t : Finset (Fin (2 * G - 1))}
    (hs : G ≤ s.card) (ht : G ≤ t.card) : ∃ j ∈ s, j ∈ t := by
  apply Finset.not_disjoint_iff.mp
  intro hd
  have hc := Finset.card_le_univ (s ∪ t)
  rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hc
  omega

/-- On one word a row-copy cannot be active at two different sites. No agreement
between role selections on different ports is needed. -/
theorem word_active_unique (hG : 2 ≤ G) {z : Fin N → Fin p.dimension} {w v : Fin N}
    {i : I} {seed : F × F} (hw : p.word_active z w i seed) (hv : p.word_active z v i seed) :
    w = v := by
  obtain ⟨⟨d, hd⟩, hl, ha⟩ := hw
  obtain ⟨_, hm, hb⟩ := hv
  let a : Fin (p.row i).arity := ⟨0, (p.row i).positive⟩
  obtain ⟨j, hj, hj'⟩ := common_role hG (ha a) (hb a)
  obtain ⟨k, hk⟩ := p.request_at_site z w hl ((p.row i).ports a) seed hj
  obtain ⟨r, hr⟩ := p.request_at_site z v hm ((p.row i).ports a) seed hj'
  -- Both offsets have the same label under the very same placement bijection.
  have he : d ((p.row i).ports a) j ⟨w, k⟩ = d ((p.row i).ports a) j ⟨v, r⟩ :=
    (hd _ _ _).symm.trans ((hk.trans hr.symm).trans (hd _ _ _))
  exact congrArg Sigma.fst ((d ((p.row i).ports a) j).injective he)

open Classical in
/-- Assign the cost at a word only to its matching color and activating site. -/
noncomputable def activationCharge (z : Fin N → Fin p.dimension) (w : Fin N) (c : Fin g)
    (i : I) (seed : F × F) (r : ℝ) : ℝ :=
  if p.color i = c ∧ p.word_active z w i seed then r else 0

/-- A nonnegative word cost is charged at most once over all sites and colors. -/
theorem sum_activationCharge_le (hG : 2 ≤ G) (z : Fin N → Fin p.dimension)
    (i : I) (seed : F × F) {r : ℝ} (hr : 0 ≤ r) :
    (∑ w, ∑ c, p.activationCharge z w c i seed r) ≤ r := by
  classical
  by_cases h : ∃ w, p.word_active z w i seed
  · obtain ⟨w, hw⟩ := h
    rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (w, p.color i)]
    · simp only [activationCharge, hw, and_self, ite_true, le_refl]
    rintro ⟨v, c⟩ hne
    exact ite_eq_right fun h ↦ hne (Prod.ext (p.word_active_unique hG h.2 hw) h.1.symm)
  · push Not at h
    simpa [activationCharge, h] using hr

end SpectralSoundness.Physical.Plan

end
