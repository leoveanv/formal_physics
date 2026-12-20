/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Matching.Amplitude
public import SpectralSoundness.Physical.Matching.Readout
import SpectralSoundness.Physical.Matching.Reset

/-!
# Annihilation on one label sector of a passing vertex

Match a rejected decoder amplitude with the activated test. Its reference weight
is fixed by the recovery garbage and reset tags, not by the recovered qubits.
Each passing slice has zero rejected amplitude by the validity-reset comparison
with that reference weight.

* `matchedEntry` keeps exactly the legal exposed words for this row.
* `sum_matchedEntry_vertexSlice` proves cancellation at each fixed exterior word
  and label array. An illegal site slice is zero before any readout is needed.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open State Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [DecidableEq F] (keep : Fin N → Finset (Fin N)) (i : I)
    (hG : 2 ≤ G) (seed : F × F) (target : p.Targets keep i)
    (b : Fin N → Fin 2) (r : ∀ x, p.SuccessReference keep x)

open Classical in
/-- One tested coefficient from the legal, exposed sector. This mask will be applied
also to the physical pass and reject separately, before adding the amplitudes. -/
noncomputable def matchedEntry (c : p.Word) : ℂ :=
  if p.legalFor keep i c ∧ p.exposed keep i seed target c then
    p.referenceWeight keep i hG seed b r c *
      (p.row i).reject.val (b ∘ (p.row i).ports) (p.successBits keep hG seed c ∘ (p.row i).ports)
  else 0

variable (w : Fin N) (ht : ∀ a, (target a).val.1 = w) (o : p.OtherSites w)
    (l : p.Labels w) (hl : p.Legal w l) (ha : p.vertex_active w l hl i seed)
    (he : ∀ y, p.legalFor keep i (p.cloudSector w o l y) ∧
      p.exposed keep i seed target (p.cloudSector w o l y))

include ht he in
-- On the row use the explicit sorted records. Off the row even the input word is fixed.
private theorem referenceWeight_factors :
    let ρ := p.vertexRecovery hG w l hl i seed ha
    (fun y ↦ p.referenceWeight keep i hG seed b r (p.cloudSector w o l y)).FactorsThrough
      (fun y ↦ ((ρ y).2, (resetRow p.qubit 0 (p.row i).arity (ρ y).1).2)) := by
  classical
  intro ρ y z hyz
  obtain ⟨hr, hb⟩ := Prod.mk.inj hyz
  have hu (d) (hd : d ∉ Set.range (p.vertexAddress w l hl i seed)) : y d = z d :=
    congrFun (congrArg Prod.snd hr) ⟨d, hd⟩
  have ho (x) (hx : x ∉ Set.range (p.row i).ports) :=
    p.cloudSector_off_ports w o l y z x hl i seed hu hx
  have href (x) :
      (p.successBasis keep x hG seed (p.cloudSector w o l y x)).2 =
        (p.successBasis keep x hG seed (p.cloudSector w o l z x)).2 := by
    by_cases hx : x ∈ Set.range (p.row i).ports
    · obtain ⟨a, rfl⟩ := hx
      exact p.cloudSector_reference hG w o l hl i seed ha keep target ht y z
        (he y).1 (he y).2 a hr (congrFun hb a)
    · rw [ho x hx]
  unfold referenceWeight
  apply ite_congr _ (fun _ ↦ rfl) (fun _ ↦ rfl)
  apply propext
  refine and_congr (forall_congr' fun x ↦ by rw [href x]) ?_
  exact forall_congr' fun x ↦ forall_congr' fun hx ↦ by rw [successBits, successBits, ho x hx]

variable [Fintype F] {E : Type} [Finite E]

include ht he in
-- The physical pass controls the full coherent sum at a fixed decoder reference.
private theorem sum_matchedEntry_active (ψ : Matrix (p.Payload w) E ℂ)
    (hp : p.activatedReject hG w l hl i seed ha * ψ = 0) (e : E) :
    ∑ y, p.matchedEntry keep i hG seed target b r (p.cloudSector w o l y) * ψ y e = 0 := by
  let _ : DecidablePred (fun d ↦ d ∉ Set.range (p.vertexAddress w l hl i seed)) :=
    fun d ↦ inferInstanceAs (Decidable (d ∉ Set.range (p.vertexAddress w l hl i seed)))
  have hb (y) : p.successBits keep hG seed (p.cloudSector w o l y) ∘ (p.row i).ports =
      (resetRow p.qubit 0 (p.row i).arity (p.vertexRecovery hG w l hl i seed ha y).1).1 :=
    funext fun a ↦ p.cloudSector_bit hG w o l hl i seed ha keep target ht y
      (he y).1 (he y).2 a
  simp only [matchedEntry, ite_eq_left (he _), hb]
  exact sum_reset_kernel p.qubit (p.vertexRecovery hG w l hl i seed ha)
    ((isOrthogonalProjector_iff_isStarProjection _).mp (p.row i).reject.property) ψ hp _
    (p.referenceWeight_factors keep i hG seed target b r w ht o l hl ha he) _ e

variable [Fintype I]

include ht in
/-- Every passing vertex slice contributes zero to the specified rejected amplitude.
An unrelated collision forces full rejection, and exposure cannot cut a slice in two. -/
theorem sum_matchedEntry_vertexSlice (hp : p.Proper) (ψ : Matrix (Fin p.dimension) E ℂ)
    (hψ : p.vertexReject hG w (p.color i) * ψ = 0) (e : E) :
    ∑ y, p.matchedEntry keep i hG seed target b r (p.cloudSector w o l y) *
      p.vertexSlice w ψ l y e = 0 := by
  have hk := (p.vertexReject_mul_eq_zero_iff hG w (p.color i) hp ψ).mp hψ l
  by_cases hlegal : p.Legal w l
  · rw [dite_eq_left hlegal] at hk
    by_cases hex : ∃ y, p.legalFor keep i (p.cloudSector w o l y) ∧
        p.exposed keep i seed target (p.cloudSector w o l y)
    · obtain ⟨y, hy⟩ := hex
      have ha' : p.vertex_active w l hlegal i seed := by
        apply (row_active_iff ..).mpr
        change ∀ a, (p.vertexRoles w l hlegal i seed a).card = G
        rw [p.cloudSector_roles w o l y keep i seed target hlegal ht hy.2]
        exact (row_active_iff ..).mp hy.2.1
      exact p.sum_matchedEntry_active keep i hG seed target b r w ht o l hlegal ha'
        (fun z ↦ (p.cloudSector_event w o l y z keep i seed target).mp hy)
        _ (hk i seed rfl ha') e
    · refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [matchedEntry, ite_eq_right (fun hy ↦ hex ⟨y, hy⟩), zero_mul]
  · rw [dite_eq_right hlegal] at hk
    simp only [hk, Matrix.zero_apply, mul_zero, Finset.sum_const_zero]

end SpectralSoundness.Physical.Plan

end
