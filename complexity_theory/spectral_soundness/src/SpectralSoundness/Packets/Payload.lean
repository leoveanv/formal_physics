/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.EmbedOperator
public import SpectralSoundness.State.Validity
import SpectralSoundness.Hamiltonian.EnergyBounds
import SpectralSoundness.Repetition.Support

/-!
# Acting on an ordered selection of payload registers

In a fixed label sector a row reads an injection of payload registers. We keep the alphabet
itself as the basis, not an enumeration of its elements. Enumerating it only for the proof of
commutation lets us reuse the disjoint-support theorem for qudit operators.

* `payloadBasis` splits an assignment into its selected and idle coordinates.
* `payloadLift_entry` identifies the exact dependence of a lifted matrix on that selection.
* `commute_payloadLift_of_disjoint` allows different local port types and arbitrary matrices.
-/

public section

namespace SpectralSoundness.Packets

open State

variable {I J X F : Type}

/-- Read the registers in port order and retain the unused registers in their original order. -/
@[expose] noncomputable def payloadBasis (F : Type) (p : I ↪ X) :
    (X → F) ≃ (I → F) × ({x // x ∉ Set.range p} → F) := by
  classical
  let split := Equiv.piEquivPiSubtypeProd (· ∈ Set.range p) (fun _ ↦ F)
  let ports := (Equiv.ofInjective p p.injective).symm.arrowCongr (Equiv.refl F)
  exact split.trans (ports.prodCongr (Equiv.refl _))

/-- Neither restriction changes the basis symbol at a register. -/
theorem payloadBasis_apply (p : I ↪ X) (x : X → F) :
    payloadBasis F p x = (x ∘ p, fun i : {j // j ∉ Set.range p} ↦ x i) := rfl

variable [Fintype X] [DecidableEq X] [DecidableEq F] [Fintype I]
    (p : I ↪ X) (A : Matrix (I → F) (I → F) ℂ)

/-- A local field-register test tensored with identity on every unselected payload. -/
@[expose] noncomputable def payloadLift : Matrix (X → F) (X → F) ℂ :=
  recoveryTest (payloadBasis F p) A

open Classical in
/-- Off the selected registers the endpoints must agree, but their common values do not
influence the coefficient. In particular there is no control by unused payloads. -/
theorem payloadLift_entry (x y : X → F) :
    payloadLift p A x y =
      if ∀ i, i ∉ Set.range p → x i = y i then A (x ∘ p) (y ∘ p) else 0 := by
  classical
  simp only [payloadLift, recoveryTest, Matrix.submatrix_apply, payloadBasis_apply,
    Matrix.kronecker_apply, Matrix.one_apply, funext_iff, Subtype.forall, mul_ite, mul_one,
    mul_zero]

/-- In any digit basis the field-register lift is exactly the ordered Hamiltonian embedding.
Both the local matrix and the ambient assignment use the same symbol enumeration. -/
theorem payloadLift_eq_embedOperator {q : ℕ} (d : F ≃ Fin q) :
    payloadLift p A =
      (embedOperator p (A.submatrix (fun f ↦ d.symm ∘ f) (fun f ↦ d.symm ∘ f))).submatrix
        ((Equiv.refl X).arrowCongr d) ((Equiv.refl X).arrowCongr d) := by
  classical
  ext x y
  rw [payloadLift_entry, Matrix.submatrix_apply, Hamiltonian.embedOperator_entry]
  -- Equality on idle coordinates is unaffected by the change of alphabet.
  simp only [Equiv.arrowCongr_apply, Function.comp_def, Equiv.refl_symm, Equiv.refl_apply,
    d.injective.eq_iff, Matrix.submatrix_apply, Equiv.symm_apply_apply]

/-- Disjoint selections commute on the full payload space, including on entangled inputs.
The digit enumeration disappears from the conclusion. -/
theorem commute_payloadLift_of_disjoint [Fintype F] [Fintype J] (r : J ↪ X)
    (B : Matrix (J → F) (J → F) ℂ) (hd : Disjoint (Set.range p) (Set.range r)) :
    Commute (payloadLift p A) (payloadLift r B) := by
  let d := Fintype.equivFin F
  unfold Commute SemiconjBy
  rw [payloadLift_eq_embedOperator p A d, payloadLift_eq_embedOperator r B d,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    (Repetition.commute_embedOperator_of_disjoint _ _ hd).eq]

end SpectralSoundness.Packets

end
