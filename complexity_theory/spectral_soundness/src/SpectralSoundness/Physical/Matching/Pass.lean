/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Matching.Kernel

/-!
# Inserting physical rejection before the exposed readout

In the singleton basis the color check acts on one symbol with the exterior word
as reference. Group the coherent sum for a decoder entry first by exterior word
and then by site labels. The passing part cancels in each of these sums.

* `matchedBranch` keeps exactly the sectors to which the comparison applies.
* `successCost_matchedBranch_eq` inserts the actual embedded rejection without
  changing the tested amplitude. It does not assert commutation of two measurements.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [Fintype F] [DecidableEq F] (keep : Fin N → Finset (Fin N)) (i : I)
    (hG : 2 ≤ G) (seed : F × F) (target : p.Targets keep i) {E : Type}

/-- Retain only exposed placements legal on the observed components. Legality is
needed here because the physical pass and reject are analyzed separately. -/
noncomputable def matchedBranch (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) : Matrix p.Word E ℂ :=
  p.restrictWord (fun c ↦ p.legalFor keep i c ∧ p.exposed keep i seed target c)
    (p.regroupState ψ)

-- Put the placement mask in the matrix coefficient, leaving the input unchanged.
private theorem matchedBranch_apply (ψ : Matrix (Fin N → Fin p.dimension) E ℂ)
    (b : Fin N → Fin 2) (r : ∀ x, p.SuccessReference keep x) (e : E) :
    ((p.logicalProjector i).1 * p.readSuccess keep hG seed
      (p.matchedBranch keep i seed target ψ)) b (r, e) =
      ∑ v, p.matchedEntry keep i hG seed target b r (p.regroup v) * ψ v e := by
  classical
  rw [logicalProjector_readSuccess_apply, ← p.regroup.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [matchedBranch, restrictWord, Matrix.of_apply, regroupState, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, id_eq, matchedEntry, mul_ite, ite_mul, mul_zero, zero_mul]

variable [Fintype I] (w : Fin N)

-- In the physical split used to define the sectors, the check leaves all exterior
-- symbols in the reference. The singleton enumeration disappears in this basis.
private theorem vertexReject_siteSplit (ψ : Matrix (Fin N → Fin p.dimension) E ℂ)
    (hψ : embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w (p.color i)) * ψ = 0) :
    p.vertexReject hG w (p.color i) * recoverWithReference (p.siteSplit w) ψ = 0 := by
  classical
  let _ : DecidableEq (p.OtherSites w) := fun _ _ ↦ Classical.propDecidable _
  have he : recoveryTest (p.siteSplit w) (p.vertexReject hG w (p.color i)) =
      embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
        (p.colorCheck hG w (p.color i)) := rfl
  rw [← recoverWithReference_recoveryTest_mul, he, hψ]
  rfl

variable (ht : ∀ a, (target a).val.1 = w) (hp : p.Proper) [Finite E]

include ht hp in
-- Reindex only the summation over inputs, not the prescribed decoder output.
private theorem sum_matchedEntry_pass (ψ : Matrix (Fin N → Fin p.dimension) E ℂ)
    (hψ : embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      (p.colorCheck hG w (p.color i)) * ψ = 0)
    (b : Fin N → Fin 2) (r : ∀ x, p.SuccessReference keep x) (e : E) :
    ∑ v, p.matchedEntry keep i hG seed target b r (p.regroup v) * ψ v e = 0 := by
  classical
  rw [← (p.siteSplit w).symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun o _ ↦ ?_
  rw [← (p.vertexBasis w).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  exact p.sum_matchedEntry_vertexSlice keep i hG seed target b r w ht o l hp _
    (p.vertexReject_siteSplit i hG w ψ hψ) (o, e)

omit [Finite E] in
include ht hp in
/-- Inserting the physical rejection is exact on this branch: the complementary
amplitude vanishes after decoding and applying the original logical test. -/
theorem successCost_matchedBranch_eq [Fintype E] (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    p.successCost keep i hG seed (p.matchedBranch keep i seed target ψ) =
    p.successCost keep i hG seed (p.matchedBranch keep i seed target
      (embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
        (p.colorCheck hG w (p.color i)) * ψ)) := by
  let R := embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
    (p.colorCheck hG w (p.color i))
  have hid : R * R = R :=
    (embedProjector (Function.Embedding.subtype (· ∈ ({w} : Finset (Fin N))))
      ⟨_, p.colorCheck_projector hG hp w (p.color i)⟩).property.2
  have hψ : R * (ψ - R * ψ) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, hid, sub_self]
  unfold successCost logicalCost
  apply congrArg mass
  ext b ⟨r, e⟩
  rw [matchedBranch_apply, matchedBranch_apply, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  exact p.sum_matchedEntry_pass keep i hG seed target w ht hp (ψ - R * ψ) hψ b r e

end SpectralSoundness.Physical.Plan

end
