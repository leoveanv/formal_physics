/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.Charge

/-!
# Mass of the packet trial and a single rejected copy

After forming the tensor of whole logical copies, sharing and uniform placement are
isometries. Routing and regrouping only permute basis words. Thus the same mass identity
applies before and after rejecting one copy, without normalizing the rejected branch.

* `mass_encoded` gives a unit trial vector for the physical energy estimate.
* `mass_chargedCopy` gives the budget for all sectors reading one row at a fixed seed.
  Only that seed contributes a rejection cost; all other copies contribute unit mass.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian Packets State
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I)

-- Both changes of physical coordinates are permutations of the full row index.
private theorem mass_reindex {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (v : Y → ℂ) :
    mass (Matrix.replicateCol Unit (v ∘ e)) = mass (Matrix.replicateCol Unit v) :=
  e.sum_comp (fun y ↦ ∑ _ : Unit, ‖v y‖ ^ 2)

-- A placement block uses a pair index, whereas the cloud coordinates are curried.
omit [Field F] in
private theorem mass_placed (v : (Fin N × Fin (2 * G - 1) → F → F → F) → ℂ) :
    mass (Matrix.replicateCol Unit (p.placed v)) = mass (Matrix.replicateCol Unit v) := by
  let e : (Fin N → Fin p.dimension) ≃
      (∀ k : Fin N × Fin (2 * G - 1), CloudSlots p.count k.1 → F × (F → F)) :=
    { toFun := fun z k ↦ p.regroup z k.1 k.2
      invFun := fun a ↦ p.regroup.symm (fun x j ↦ a (x, j))
      left_inv := fun z ↦ p.regroup.symm_apply_apply z
      right_inv := by
        intro a
        simp only [Equiv.apply_symm_apply] }
  let slots := fun k : Fin N × Fin (2 * G - 1) ↦ CloudSlots p.count k.1
  refine (mass_reindex e (uniformBlocks slots F (F → F) *ᵥ v)).trans ?_
  rw [Matrix.replicateCol_mulVec]
  -- The row sum gives exactly one slot per label in each wire-role block.
  exact mass_mul_of_isometry (uniformBlocks_conjTranspose_mul_self
    (I := slots) (fun k ↦ Fintype.card_congr (p.slotLabelEquiv k.1))) _

-- Keep the joint input unrestricted so this also applies to the rejected branch.
private theorem mass_placed_sharing (hG : 2 ≤ G) (v : ((F × F) × Fin N → Fin 2) → ℂ) :
    mass (Matrix.replicateCol Unit (p.placed ((p.sharing *ᵥ v) ∘ p.payloadEquiv.symm))) =
      mass (Matrix.replicateCol Unit v) := by
  rw [mass_placed, mass_reindex, Matrix.replicateCol_mulVec,
    mass_mul_of_isometry (p.sharing_isometry hG)]

-- Currying by seed turns the sum over bit assignments into a product of whole-word sums.
omit [Field F] in
private theorem mass_copy_product (φ : F × F → (Fin N → Fin 2) → ℂ) :
    mass (Matrix.replicateCol Unit (fun u ↦ ∏ β, φ β (u ∘ copyWires N β))) =
      ∏ β, mass (Matrix.replicateCol Unit (φ β)) := by
  simp only [mass, Fintype.sum_unique, Matrix.replicateCol_apply, norm_prod, ← Finset.prod_pow]
  rw [← (Equiv.curry (F × F) (Fin N) (Fin 2)).symm.sum_comp, Fintype.prod_sum]
  rfl

-- At fixed spectator bits the selected block sees only a scalar multiple of the input.
omit [Field F] in
private theorem mulVec_copies (A : QuditOperator 2 (Fin N)) (ψ : (Fin N → Fin 2) → ℂ)
    (seed : F × F) :
    embedOperator (copyWires N seed) A *ᵥ copies F ψ =
      fun u ↦ ∏ β, (if seed = β then A *ᵥ ψ else ψ) (u ∘ copyWires N β) := by
  classical
  -- Match the classical comparison of idle words used by the block diagonal identity.
  let _ : DecidableEq ({x // x ∉ Set.range (copyWires N seed)} → Fin 2) :=
    fun _ _ ↦ Classical.propDecidable _
  rw [embedOperator_eq_block, Matrix.submatrix_mulVec_equiv]
  funext u
  let c := (wireBasis (copyWires N seed) u).2
  change (_ *ᵥ _) (u ∘ copyWires N seed, c) = _
  rw [blockDiagonal_action, Fintype.prod_eq_mul_prod_subtype_ne _ seed, ite_eq_left rfl]
  simp only [Function.comp_apply]
  -- The spectator scalar passes through the row action, even when it vanishes.
  rw [copies_slice, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun β _ ↦ ?_
  rw [ite_eq_right (Ne.symm β.property)]
  rfl

/-- The honest physical trial has unit mass even when no logical row annihilates it. -/
theorem mass_encoded (hG : 2 ≤ G) (ψ : (Fin N → Fin 2) → ℂ)
    (hψ : mass (Matrix.replicateCol Unit ψ) = 1) :
    mass (Matrix.replicateCol Unit (p.encoded ψ)) = 1 := by
  rw [encoded, shared, mass_placed_sharing p hG]
  refine (mass_copy_product (fun _ : F × F ↦ ψ)).trans ?_
  simp only [hψ, Finset.prod_const_one]

/-- Charging one seed incurs the original row cost once, with no placement factor. -/
theorem mass_chargedCopy (hG : 2 ≤ G) (ψ : (Fin N → Fin 2) → ℂ)
    (hψ : mass (Matrix.replicateCol Unit ψ) = 1) (i : I) (seed : F × F) :
    mass (Matrix.replicateCol Unit (p.chargedCopy ψ i seed)) =
      p.logicalCost i (Matrix.replicateCol Unit ψ) := by
  rw [chargedCopy, mass_placed_sharing p hG, copyPorts, ← embedOperator_trans,
    mulVec_copies, mass_copy_product]
  simp only [apply_ite (fun x ↦ mass (Matrix.replicateCol Unit x)), hψ, Fintype.prod_ite_eq,
    Matrix.replicateCol_mulVec]
  rfl

end SpectralSoundness.Physical.Plan

end
