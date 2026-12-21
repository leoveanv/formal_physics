/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.Charge
public import SpectralSoundness.Positive.SectorSum
import SpectralSoundness.Positive.Recovery
import SpectralSoundness.Positive.Unique

/-!
# Charging all physical color tests to the logical row-copies

The embedded check splits by the spectator word and the local labels. Unsupported
sectors contribute zero, even if illegal. In every remaining sector a single supported
payload fixes a placement for all payloads and certifies legality. The simultaneous
union bound now reduces the color cost to the active row tests of that color.

* `mass_rowCopyReject_le_charge` applies the active-sector estimate, distributing the
  resulting cost over basis words of the charged copy.
* `mass_colorCheck_le_charge` reassembles the sectors into a sum on full words.
* `sum_color_mass_le` exchanges finite sums. For each fixed word, row and seed there
  is only one possible color and at most one possible site, so no multiplicity remains.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I)

section Charges

variable (hG : 2 ≤ G) (ψ : (Fin N → Fin 2) → ℂ)

-- Keep the physical word as an index until after summing over sites and colors.
private noncomputable def copyCharge (w : Fin N) (c : Fin g) (q : I × F × F)
    (z : Fin N → Fin p.dimension) : ℝ :=
  p.activationCharge z w c q.1 q.2 (‖p.chargedCopy ψ q.1 q.2 z‖ ^ 2)

private theorem copyCharge_nonneg (w : Fin N) (c : Fin g) (q : I × F × F)
    (z : Fin N → Fin p.dimension) : 0 ≤ p.copyCharge ψ w c q z := by
  unfold copyCharge activationCharge
  split
  · exact sq_nonneg _
  · exact le_rfl

private theorem mass_rowCopyReject_le_charge (w : Fin N) (c : Fin g)
    (t : p.SiteRest w) (l : p.Labels w) (hl : p.Legal w l) (d : p.Placement)
    (hd : ∀ u x j s, (p.regroup (p.sectorWord w t l u) x j s).1 = d x j s)
    (q : I × F × F) :
    mass (p.rowCopyReject hG w c l q *
      Matrix.replicateCol Unit (fun u ↦ p.encoded ψ (p.sectorWord w t l u))) ≤
        ∑ u, p.copyCharge ψ w c q (p.sectorWord w t l u) := by
  by_cases h : p.color q.1 = c ∧ p.vertex_active w l hl q.1 q.2
  · rw [p.rowCopyReject_eq_activatedReject hG w c l hl q.1 q.2 h.1 h.2]
    refine (p.mass_activated_encoded_le hG ψ w t l hl q.1 q.2 h.2 d hd).trans ?_
    rw [mass_replicateCol_unit]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have ha := p.word_active_sectorWord w t l hl q.1 q.2 h.2 d hd u
    simp only [copyCharge, activationCharge, h.1, ha, and_self, ite_true, le_refl]
  -- A skipped test has no cost, irrespective of the charged vector's support.
  have hz : p.rowCopyReject hG w c l q = 0 := by
    by_cases hc : p.color q.1 = c
    · exact p.rowCopyReject_eq_zero_of_inactive hG w c l hl q (fun ha ↦ h ⟨hc, ha⟩)
    · exact p.rowCopyReject_eq_zero_of_color_ne hG w c l q hc
  rw [hz, Matrix.zero_mul]
  simpa [mass] using Finset.sum_nonneg
    (s := Finset.univ) (fun u _ ↦ p.copyCharge_nonneg ψ w c q (p.sectorWord w t l u))

variable [Fintype I]

private theorem mass_vertexSlice_le_charge (w : Fin N) (c : Fin g)
    (t : p.SiteRest w) (l : p.Labels w) :
    mass (p.vertexSlice w (p.vertexReject hG w c *
      Matrix.replicateCol Unit (fun a ↦ p.encoded ψ (p.siteWord w t a))) l) ≤
        ∑ u, ∑ q, p.copyCharge ψ w c q (p.sectorWord w t l u) := by
  rw [vertexSlice_vertexReject_mul]
  by_cases h : ∀ u, p.encoded ψ (p.sectorWord w t l u) = 0
  · have hs : p.vertexSlice w
        (Matrix.replicateCol Unit (fun a ↦ p.encoded ψ (p.siteWord w t a))) l = 0 := by
      ext u r
      exact h u
    -- In particular the full rejection assigned to illegal labels still costs zero.
    rw [hs, Matrix.mul_zero, ite_self]
    simpa [mass] using Finset.sum_nonneg (s := Finset.univ) fun u _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun q _ ↦
        p.copyCharge_nonneg ψ w c q (p.sectorWord w t l u)
  obtain ⟨u, hu⟩ := not_forall.mp h
  obtain ⟨d, hd⟩ := p.placement_of_encoded_sector_ne_zero w t l ψ hu
  have hl := p.legal_of_placement w t l d hd
  rw [ite_eq_left hl, Finset.sum_comm]
  refine (State.mass_simultaneousReject_mul_le
    (p.isStarProjection_rowCopyReject hG w c l) _).trans ?_
  exact Finset.sum_le_sum fun q _ ↦
    p.mass_rowCopyReject_le_charge hG ψ w c t l hl d hd q

-- Return to global coordinates before comparing charges at different sites.
private theorem mass_colorCheck_le_charge (w : Fin N) (c : Fin g) :
    mass (embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w c) * Matrix.replicateCol Unit (p.encoded ψ)) ≤
        ∑ z, ∑ q, p.copyCharge ψ w c q z := by
  rw [mass_colorCheck_eq_sum_vertexSlice, ← p.sum_sectorWord w]
  exact Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun l _ ↦
    p.mass_vertexSlice_le_charge hG ψ w c t l

-- Put the global word and row-copy outside both charging indices. Now uniqueness
-- applies before summing any squared amplitudes.
include hG in
private theorem sum_copyCharge_le :
    (∑ w, ∑ c, ∑ z, ∑ q, p.copyCharge ψ w c q z) ≤
      ∑ i, ∑ seed, mass (Matrix.replicateCol Unit (p.chargedCopy ψ i seed)) := by
  conv_lhs => rw [← Fintype.sum_prod_type', Finset.sum_comm]
  conv_rhs =>
    rw [← Fintype.sum_prod_type']
    simp only [mass_replicateCol_unit]
    rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun q _ ↦ ?_
  rw [Fintype.sum_prod_type]
  exact p.sum_activationCharge_le hG z q.1 q.2 (sq_nonneg _)

end Charges

variable [Fintype I]

/-- The entire unweighted color sum is paid by
one charged copy per row and seed. Neither normalization nor proper coloring is needed. -/
theorem sum_color_mass_le (hG : 2 ≤ G) (ψ : (Fin N → Fin 2) → ℂ) :
    (∑ w, ∑ c, mass (embedOperator
      (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w c) * Matrix.replicateCol Unit (p.encoded ψ))) ≤
        ∑ i, ∑ seed, mass (Matrix.replicateCol Unit (p.chargedCopy ψ i seed)) := by
  refine le_trans ?_ (p.sum_copyCharge_le hG ψ)
  exact Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun c _ ↦
    p.mass_colorCheck_le_charge hG ψ w c

end SpectralSoundness.Physical.Plan

end
