/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure.Reference

/-!
# Adding absolute costs along reference fibers

A disjoint partition of physical words need not give additive logical costs. The
readout can still superpose two logical strings in one reference column. Here the
part containing a contributing word is determined by the column itself.

* `exists_record_part` assigns a unique part to each legal fiber contributing to the event.
* `successCost_partition` sums the costs after the logical test, keeping interference
  within each part. Assigning an unused fiber to an arbitrary part has no effect.
-/

public section

namespace SpectralSoundness.Physical.Plan

variable {N G B g : ℕ} {F I E Z : Type} (p : Plan N G B g F I)
    [Field F] [DecidableEq F] (keep : Fin N → Finset (Fin N)) (i : I)
    (hG : 2 ≤ G) (seed : F × F) (event : p.Word → Prop) (part : Z → p.Word → Prop)

/-- If distinct parts never share a legal record, a single part suffices for the
whole contributing fiber, even when it contains different logical outputs. -/
theorem exists_record_part [Nonempty Z]
    (hsub : ∀ z c, part z c → event c)
    (hcover : ∀ c, p.legalFor keep i c → event c → ∃ z, part z c)
    (huniq : ∀ c d, p.legalFor keep i c → p.legalFor keep i d →
      p.successRecord keep hG seed c = p.successRecord keep hG seed d →
        ∀ z w, part z c → part w d → z = w)
    (r : ∀ x, p.SuccessReference keep x) :
    ∃ z, ∀ w c, p.legalFor keep i c → p.successRecord keep hG seed c = r →
      (part w c ↔ w = z ∧ event c) := by
  by_cases hr : ∃ c, p.legalFor keep i c ∧ p.successRecord keep hG seed c = r ∧ event c
  · obtain ⟨d, hd, hdr, he⟩ := hr
    obtain ⟨z, hz⟩ := hcover d hd he
    refine ⟨z, fun w c hc hcr ↦ ?_⟩
    have hu := huniq c d hc hd (hcr.trans hdr.symm)
    refine ⟨fun hw ↦ ⟨hu w z hw hz, hsub w c hw⟩, ?_⟩
    rintro ⟨rfl, h⟩
    obtain ⟨v, hv⟩ := hcover c hc h
    exact hu v w hv hz ▸ hv
  · refine ⟨Classical.arbitrary Z, fun w c hc hcr ↦ ?_⟩
    have hn : ¬event c := fun h ↦ hr ⟨c, hc, hcr, h⟩
    exact iff_of_false (fun hw ↦ hn (hsub w c hw)) (fun h ↦ hn h.2)

variable [Fintype F] {φ : Matrix p.Word E ℂ}

open scoped Classical in
-- On the projected state, words outside the legal sector carry zero amplitude.
-- Among legal words contributing to this column the part index is constant.
private theorem readSuccess_part (hφ : p.rowPass keep i * φ = φ)
    (r : ∀ x, p.SuccessReference keep x) (z : Z)
    (hz : ∀ w c, p.legalFor keep i c → p.successRecord keep hG seed c = r →
      (part w c ↔ w = z ∧ event c))
    (w : Z) (b : Fin N → Fin 2) (e : E) :
    p.readSuccess keep hG seed (p.restrictWord (part w) φ) b (r, e) =
      if w = z then p.readSuccess keep hG seed (p.restrictWord event φ) b (r, e)
      else 0 := by
  rw [readSuccess_eq_sum, readSuccess_eq_sum, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : b = p.successBits keep hG seed c ∧ r = p.successRecord keep hG seed c
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hc : φ c e = 0
    · simp only [restrictWord, Matrix.of_apply, hc, ite_self]
    · have hpart := hz w c (p.legalFor_of_rowPass keep i hφ hc) h.2.symm
      simp only [restrictWord, Matrix.of_apply, hpart, ite_and]
  · simp only [ite_eq_right h, ite_self]

/-- Add logical costs across parts distinguished by the retained records. Only the
contributing legal words in each fiber need to agree on their part. -/
theorem successCost_partition [Fintype E] [Fintype Z]
    (hφ : p.rowPass keep i * φ = φ)
    (hpart : ∀ r, ∃ z, ∀ w c, p.legalFor keep i c → p.successRecord keep hG seed c = r →
      (part w c ↔ w = z ∧ event c)) :
    p.successCost keep i hG seed (p.restrictWord event φ) =
      ∑ w, p.successCost keep i hG seed (p.restrictWord (part w) φ) := by
  classical
  unfold successCost logicalCost mass
  rw [Finset.sum_comm (f := fun w b ↦ ∑ r, ‖((p.logicalProjector i).1 *
    p.readSuccess keep hG seed (p.restrictWord (part w) φ)) b r‖ ^ 2)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ⟨r, e⟩ _ ↦ ?_
  obtain ⟨z, hz⟩ := hpart r
  -- The logical projector mixes basis rows but never mixes two columns.
  have he := p.readSuccess_part keep i hG seed event part hφ r z hz
  rw [Fintype.sum_eq_single z]
  · simp only [Matrix.mul_apply, he, ite_true]
  · intro w hw
    simp only [Matrix.mul_apply, he, ite_eq_right hw, mul_zero, Finset.sum_const_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]

end SpectralSoundness.Physical.Plan

end
