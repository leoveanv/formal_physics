/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Templates
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Tactic.Abel

/-!
# Reflection accuracy and idle registers

A local orthogonal reject P defines the Hermitian involution I − 2P. The same affine
formula on an approximation doubles its error exactly. Thus the local template
evaluator needs one more bit of operator precision, not a rank or kernel decision.

* `reflection_involution` concerns the exact projector only.
* `norm_reflection_sub_le` and `MatrixTemplate.norm_evalRat_reflection_sub_le` give
  the operator estimate, including for the executable rational template.
* `norm_reflection_sub_with_spectator_le` uses contractivity of tensoring with the
  identity. No state of the untouched register is prescribed, even if entangled.

An idle factor is not initialized scratch space. Active work or a measurement flag
must be accounted for separately. Neither unitarity nor exact kernel preservation is
asserted for the numerical result.
-/

public section

namespace SpectralSoundness.Reduction

open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type} [DecidableEq ι] {A P : Matrix ι ι ℂ}

/-- For the exact check, rejection changes the sign and applying the test twice
cancels it. These identities use both defining properties of the projector. -/
theorem reflection_involution [Fintype ι] (hP : IsOrthogonalProjector P) :
    (1 - (2 : ℂ) • P).IsHermitian ∧ (1 - (2 : ℂ) • P) * (1 - (2 : ℂ) • P) = 1 := by
  rw [two_smul]
  refine ⟨Matrix.isHermitian_one.sub (hP.1.add hP.1), ?_⟩
  simp only [sub_mul, mul_sub, one_mul, mul_one, add_mul, mul_add, hP.2]
  abel

variable [Fintype ι] {p : ℕ}

/-- The identity cancels in the difference, leaving just the doubling of the local
operator error. The approximant need not satisfy any projector equation. -/
theorem norm_reflection_sub_le (h : ‖A - P‖ ≤ dyadicError (p + 1)) :
    ‖(1 - (2 : ℂ) • A) - (1 - (2 : ℂ) • P)‖ ≤ dyadicError p := by
  rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, Complex.norm_two, norm_sub_rev]
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  rw [dyadicError, dyadicError, pow_succ, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]

/-- On the supplied pairs the reflection template implements the same affine formula
as on exact entries. Hence a local operator estimate transfers without entrywise loss. -/
theorem MatrixTemplate.norm_evalRat_reflection_sub_le {α : Type}
    (T : MatrixTemplate α ι) (w : α → RatPair)
    (h : ‖(T.evalRat w).map RatPair.toComplex - P‖ ≤ dyadicError (p + 1)) :
    ‖(T.reflection.evalRat w).map RatPair.toComplex - (1 - (2 : ℂ) • P)‖ ≤ dyadicError p := by
  have he (U : MatrixTemplate α ι) :
      (U.evalRat w).map RatPair.toComplex = U.eval fun i ↦ (w i).toComplex :=
    Matrix.ext fun i j ↦ (U.entry i j).toComplex_evalRat w
  rw [he] at h
  rw [he, eval_reflection]
  exact norm_reflection_sub_le h

variable (σ : Type) [Fintype σ] [DecidableEq σ]

-- Tensoring by identity preserves products and adjoints, so its norm bound is
-- independent of the number of spectator states.
private noncomputable def withSpectator :
    Matrix ι ι ℂ →⋆ₙₐ[ℂ] Matrix (ι × σ) (ι × σ) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix σ σ ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_add' X Y := Matrix.add_kronecker X Y _
  map_smul' c X := Matrix.smul_kronecker c X _
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_star' X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- The same error budget applies when both local operators leave an arbitrary
spectator register untouched. Its dimension does not enter the bound. -/
theorem norm_reflection_sub_with_spectator_le (h : ‖A - P‖ ≤ dyadicError (p + 1)) :
    ‖(1 - (2 : ℂ) • A) ⊗ₖ (1 : Matrix σ σ ℂ) -
      (1 - (2 : ℂ) • P) ⊗ₖ (1 : Matrix σ σ ℂ)‖ ≤ dyadicError p := by
  have hs := NonUnitalStarAlgHom.norm_apply_le (withSpectator σ)
    ((1 - (2 : ℂ) • A) - (1 - (2 : ℂ) • P))
  rw [map_sub] at hs
  exact hs.trans (norm_reflection_sub_le h)

end SpectralSoundness.Reduction

end
