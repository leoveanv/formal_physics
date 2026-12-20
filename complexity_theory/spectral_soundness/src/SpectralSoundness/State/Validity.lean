/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Projection
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Rejecting invalid recovered symbols

The physical row test accepts only the image of the logical pass space. Its complement
therefore charges *every* invalid symbol, regardless of what the decoder does on that
branch. A recovery permutation can expose the symbols together with other registers;
the test acts as the identity on those other registers.

* `basisInclusion` is the isometry of a basis injection, in particular the inclusion of
  a row of qubits into a row of field symbols.
* `invalidReject` intertwines the logical rejection on the image and is identity elsewhere.
  `isStarProjection_invalidReject` proves both projector laws.
* `recoveryTest` pulls a test back through any recovery permutation.
  `mass_recoveryTest_mul` moves the untouched registers into the reference columns.
-/

public section

namespace SpectralSoundness.State

open scoped Matrix Kronecker

variable {A B C G X : Type*}

section Inclusion

variable [DecidableEq B] (e : A ↪ B)

/-- Place each input basis amplitude at its image, with zero padding elsewhere. -/
@[expose] noncomputable def basisInclusion : Matrix B A ℂ :=
  (1 : Matrix B B ℂ).submatrix id e

/-- Only the image of the input label occurs in its column. -/
theorem basisInclusion_apply (b : B) (a : A) :
    basisInclusion e b a = if b = e a then 1 else 0 :=
  Matrix.one_apply

/-- Right multiplication by an inclusion selects the corresponding columns. -/
theorem mul_basisInclusion [Fintype B] (M : Matrix X B ℂ) :
    M * basisInclusion e = M.submatrix id e :=
  Matrix.mul_submatrix_one (Equiv.refl B) e M

/-- Injectivity makes the selected columns of the identity orthonormal. -/
theorem basisInclusion_conjTranspose_mul_self [DecidableEq A] [Fintype B] :
    (basisInclusion e)ᴴ * basisInclusion e = 1 := by
  rw [mul_basisInclusion, basisInclusion, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_one]
  exact Matrix.submatrix_one_embedding e

/-- Padding a joint state with unused basis labels loses no probability. -/
theorem mass_basisInclusion_mul [Fintype A] [Fintype B] [Fintype C] (ψ : Matrix A C ℂ) :
    mass (basisInclusion e * ψ) = mass ψ := by
  classical
  exact mass_mul_of_isometry (basisInclusion_conjTranspose_mul_self e) ψ

end Inclusion

section Validity

variable [Fintype A] [DecidableEq A]

/-- Transport a projective event along an isometry, rejecting no vectors in the
orthogonal complement of the isometry's range. -/
theorem isStarProjection_conj_of_isometry [Fintype B] {V : Matrix B A ℂ}
    (hV : Vᴴ * V = 1) {h : Matrix A A ℂ} (hh : IsStarProjection h) :
    IsStarProjection (V * h * Vᴴ) := by
  constructor
  · change V * h * Vᴴ * (V * h * Vᴴ) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (V * h) Vᴴ V,
      hV, Matrix.mul_one, Matrix.mul_assoc V h h, hh.isIdempotentElem.eq]
  · change (V * h * Vᴴ)ᴴ = _
    have hs : hᴴ = h := hh.isSelfAdjoint
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hs, Matrix.mul_assoc]

variable [DecidableEq B] (e : A ↪ B)

/-- Complement the transported pass event, so every symbol outside the logical
alphabet is rejected rather than silently postselected away. -/
@[expose] noncomputable def invalidReject (h : Matrix A A ℂ) : Matrix B B ℂ :=
  1 - basisInclusion e * (1 - h) * (basisInclusion e)ᴴ

/-- On an invalid input column the entire amplitude is rejected, with no mixing into
other labels. In particular this applies to a row with even one invalid coordinate. -/
theorem invalidReject_apply_of_notMem (h : Matrix A A ℂ) {b : B} (hb : b ∉ Set.range e)
    (b' : B) : invalidReject e h b' b = (1 : Matrix B B ℂ) b' b := by
  have hn (a : A) : b ≠ e a := fun hba ↦ hb ⟨a, hba.symm⟩
  simp only [invalidReject, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    basisInclusion_apply, hn, ite_false, star_zero, mul_zero, Finset.sum_const_zero, sub_zero]

variable [Fintype B]

/-- Valid amplitudes undergo precisely the logical check, coherently across all
valid basis labels. -/
theorem invalidReject_mul_basisInclusion (h : Matrix A A ℂ) :
    invalidReject e h * basisInclusion e = basisInclusion e * h := by
  rw [invalidReject, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    basisInclusion_conjTranspose_mul_self, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one,
    sub_sub_cancel]

/-- Lifting the pass projector and complementing preserves orthogonal projectivity. -/
theorem isStarProjection_invalidReject {h : Matrix A A ℂ} (hh : IsStarProjection h) :
    IsStarProjection (invalidReject e h) :=
  (isStarProjection_conj_of_isometry (basisInclusion_conjTranspose_mul_self e) hh.one_sub).one_sub

end Validity

/-- Projectivity of the invalid-rejecting check in the Hamiltonian interface. -/
theorem isOrthogonalProjector_invalidReject {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (e : A ↪ B) {h : Matrix A A ℂ} (hh : IsOrthogonalProjector h) :
    IsOrthogonalProjector (invalidReject e h) :=
  (isOrthogonalProjector_iff_isStarProjection _).mpr
    (isStarProjection_invalidReject e ((isOrthogonalProjector_iff_isStarProjection _).mp hh))

section Recovery

variable (ρ : X ≃ B × G)

/-- Apply recovery, retaining its garbage and the old reference in one column index. -/
@[expose] def recoverWithReference (ψ : Matrix X C ℂ) : Matrix B (G × C) ℂ :=
  Matrix.of fun b c ↦ ψ (ρ.symm (b, c.1)) c.2

/-- Each new amplitude is the original entry at the unique unrecovered label. -/
theorem recoverWithReference_apply (ψ : Matrix X C ℂ) (b : B) (g : G) (c : C) :
    recoverWithReference ρ ψ b (g, c) = ψ (ρ.symm (b, g)) c :=
  rfl

/-- Pull a test back through a recovery permutation, leaving all garbage untouched. -/
@[expose] noncomputable def recoveryTest [DecidableEq G] (R : Matrix B B ℂ) : Matrix X X ℂ :=
  (R ⊗ₖ (1 : Matrix G G ℂ)).submatrix ρ ρ

/-- An invalid recovered symbol forces rejection already in the original basis. The
garbage is a spectator, so even the other entries of this input column are fixed. -/
theorem recoveryTest_invalidReject_apply_of_notMem [Fintype A] [DecidableEq A] [DecidableEq B]
    [DecidableEq G] [DecidableEq X] (e : A ↪ B) (h : Matrix A A ℂ) {x : X}
    (hx : (ρ x).1 ∉ Set.range e) (x' : X) :
    recoveryTest ρ (invalidReject e h) x' x = (1 : Matrix X X ℂ) x' x := by
  calc
    _ = recoveryTest ρ (1 : Matrix B B ℂ) x' x := by
      simp only [recoveryTest, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        invalidReject_apply_of_notMem e h hx]
    _ = _ := by rw [recoveryTest, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

variable [Fintype X] [Fintype B]

/-- The basis permutation and change of column index preserve every branch weight. -/
theorem mass_recoverWithReference [Fintype G] [Fintype C] (ψ : Matrix X C ℂ) :
    mass (recoverWithReference ρ ψ) = mass ψ := by
  unfold mass
  rw [← ρ.symm.sum_comp (fun x ↦ ∑ c, ‖ψ x c‖ ^ 2), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, recoverWithReference_apply]

variable [DecidableEq G]

/-- An untouched tensor factor preserves both projector laws, even on entangled inputs. -/
theorem isStarProjection_kronecker_one [Fintype G] {R : Matrix B B ℂ} (hR : IsStarProjection R) :
    IsStarProjection (R ⊗ₖ (1 : Matrix G G ℂ)) := by
  constructor
  · unfold IsIdempotentElem
    rw [← Matrix.mul_kronecker_mul, hR.isIdempotentElem.eq, Matrix.one_mul]
  · have hs : Rᴴ = R := hR.isSelfAdjoint
    change (R ⊗ₖ (1 : Matrix G G ℂ))ᴴ = _
    rw [Matrix.conjTranspose_kronecker, hs, Matrix.conjTranspose_one]

/-- In particular, pulling back `invalidReject` gives a projective physical row test. -/
theorem isStarProjection_recoveryTest [Finite G] {R : Matrix B B ℂ} (hR : IsStarProjection R) :
    IsStarProjection (recoveryTest ρ R) := by
  let _ := Fintype.ofFinite G
  have hp := isStarProjection_kronecker_one (G := G) hR
  constructor
  · unfold IsIdempotentElem recoveryTest
    rw [Matrix.submatrix_mul_equiv, hp.isIdempotentElem.eq]
  · exact Matrix.IsHermitian.submatrix hp.isSelfAdjoint ρ

/-- Recovery of the tested state agrees amplitude by amplitude with testing the
recovered register. No measurement of a recovered valid symbol is required. -/
theorem recoverWithReference_recoveryTest_mul [Finite G] (R : Matrix B B ℂ) (ψ : Matrix X C ℂ) :
    recoverWithReference ρ (recoveryTest ρ R * ψ) = R * recoverWithReference ρ ψ := by
  let _ := Fintype.ofFinite G
  ext b ⟨g, c⟩
  rw [recoverWithReference_apply, Matrix.mul_apply, ← ρ.symm.sum_comp, Fintype.sum_prod_type,
    Matrix.mul_apply]
  -- The identity on garbage retains exactly the summand with the observed garbage label.
  simp only [recoveryTest, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq,
    recoverWithReference_apply]

/-- Evaluate the actual physical cost in recovered coordinates, including all
invalid-symbol sectors and all original correlations. -/
theorem mass_recoveryTest_mul [Fintype G] [Fintype C] (R : Matrix B B ℂ) (ψ : Matrix X C ℂ) :
    mass (recoveryTest ρ R * ψ) = mass (R * recoverWithReference ρ ψ) := by
  rw [← recoverWithReference_recoveryTest_mul, mass_recoverWithReference]

end Recovery

end SpectralSoundness.State

end
