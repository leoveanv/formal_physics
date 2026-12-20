/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi

/-!
# Averaging over whole-slot permutations

The slot alphabet X is arbitrary. With X a pair of label and payload, each summand in
the finite group average permutes both parts together. Reference columns are untouched.

* `slotPermutation` pulls a word back along a permutation of its slots.
* `symmetrizer_mul_eq_iff` characterizes the range by invariance of all amplitudes.
* `isStarProjection_symmetrizer` uses inversion for self-adjointness and translation
  invariance for idempotence. Neither step presumes distinctness of the letters.
-/

public section

namespace SpectralSoundness.Packets

open scoped Matrix

variable {I X R : Type*} [Fintype I] [DecidableEq X]

/-- Pull back a row index by the slot permutation. Its unique matching column contains
the complete permuted word. -/
@[expose] noncomputable def slotPermutation (X : Type*) [DecidableEq X] (σ : Equiv.Perm I) :
    Matrix (I → X) (I → X) ℂ :=
  Matrix.of fun x y ↦ if x ∘ σ = y then 1 else 0

/-- Only one input word contributes to a given output row. -/
theorem slotPermutation_apply (σ : Equiv.Perm I) (x y : I → X) :
    slotPermutation X σ x y = if x ∘ σ = y then 1 else 0 :=
  rfl

/-- Inverting the permutation interchanges the input and output words. -/
theorem conjTranspose_slotPermutation (X : Type*) [DecidableEq X] (σ : Equiv.Perm I) :
    (slotPermutation X σ)ᴴ = slotPermutation X σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, slotPermutation_apply, Equiv.Perm.coe_inv,
    σ.comp_symm_eq, apply_ite star, star_one, star_zero, eq_comm]

variable [DecidableEq I]

/-- The uniform group average, normalized by the number of permutations rather than
the number of different words in any one orbit. -/
@[expose] noncomputable def symmetrizer (I X : Type*) [Fintype I] [DecidableEq I]
    [DecidableEq X] : Matrix (I → X) (I → X) ℂ :=
  (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ • ∑ σ : Equiv.Perm I, slotPermutation X σ

/-- The kernel counts every permutation realizing the prescribed change of word. -/
theorem symmetrizer_apply (x y : I → X) :
    symmetrizer I X x y = (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm I, if x ∘ σ = y then (1 : ℂ) else 0 := by
  simp only [symmetrizer, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,
    slotPermutation_apply]

/-- Translating the summation index absorbs any permutation of the output row. -/
theorem symmetrizer_apply_comp (x y : I → X) (σ : Equiv.Perm I) :
    symmetrizer I X (x ∘ σ) y = symmetrizer I X x y := by
  rw [symmetrizer_apply, symmetrizer_apply]
  exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl)

variable [Fintype X]

/-- Acting on a joint state reindexes only its physical rows. The reference type R need
not even be finite. -/
theorem slotPermutation_mul_apply (σ : Equiv.Perm I) (ψ : Matrix (I → X) R ℂ)
    (x : I → X) (r : R) : (slotPermutation X σ * ψ) x r = ψ (x ∘ σ) r := by
  simp only [Matrix.mul_apply, slotPermutation_apply, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq]

/-- At every reference index the projected amplitude is the mean over the slot group. -/
theorem symmetrizer_mul_apply (ψ : Matrix (I → X) R ℂ) (x : I → X) (r : R) :
    (symmetrizer I X * ψ) x r = (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ *
      ∑ σ : Equiv.Perm I, ψ (x ∘ σ) r := by
  simp only [symmetrizer, Matrix.smul_mul, Matrix.sum_mul, Matrix.smul_apply,
    smul_eq_mul, Matrix.sum_apply, slotPermutation_mul_apply]

/-- Projected amplitudes are invariant even if the input has no permutation symmetry. -/
theorem symmetrizer_mul_apply_comp (ψ : Matrix (I → X) R ℂ) (x : I → X) (r : R)
    (σ : Equiv.Perm I) : (symmetrizer I X * ψ) (x ∘ σ) r = (symmetrizer I X * ψ) x r := by
  simp only [Matrix.mul_apply, symmetrizer_apply_comp]

/-- The fixed states are exactly the whole-slot invariants. This tests each joint
amplitude, not just its squared modulus or the reduced probabilities. -/
theorem symmetrizer_mul_eq_iff (ψ : Matrix (I → X) R ℂ) :
    symmetrizer I X * ψ = ψ ↔ ∀ (x : I → X) (r : R) (σ : Equiv.Perm I),
      ψ (x ∘ σ) r = ψ x r := by
  constructor
  · intro h x r σ
    rw [← h]
    exact symmetrizer_mul_apply_comp ψ x r σ
  · intro h
    ext x r
    rw [symmetrizer_mul_apply]
    -- The group contains the identity even when there are no slots.
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) _

/-- Averaging is the orthogonal projection onto the symmetric subspace. -/
theorem isStarProjection_symmetrizer (I X : Type*) [Fintype I] [DecidableEq I]
    [Fintype X] [DecidableEq X] : IsStarProjection (symmetrizer I X) := by
  constructor
  · exact (symmetrizer_mul_eq_iff _).mpr symmetrizer_apply_comp
  · apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    rw [Matrix.IsHermitian, symmetrizer, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_sum, star_inv₀, star_natCast]
    -- The adjoint sum ranges over the same group with its elements inverted.
    simp only [conjTranspose_slotPermutation]
    exact congrArg _ (Equiv.sum_comp (Equiv.inv (Equiv.Perm I)) (slotPermutation X))

end SpectralSoundness.Packets

end
