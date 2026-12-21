/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Interface
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# Global error of the weighted reject average

The numerical replies need not be projectors. Their errors are measured on the full
ordered local bases, so no promise on the state of the other sites is needed.

* `placement` bundles the given wire embedding as a star algebra map. Contractivity
  bounds the error after adjoining the spectator identity and reordering the basis.
* `weighted_error` averages these bounds with the original occurrence probabilities.
  This is a norm estimate, not a procedure for constructing a global matrix.
-/

public section

namespace SpectralSoundness.Access

open Reduction
open scoped Matrix.Norms.L2Operator

-- Match the equality used by the identity on spectator words in the original embedding.
private noncomputable def placement {a n q : ℕ} (f : Fin a ↪ Fin n) :
    QuditOperator q (Fin a) →⋆ₙₐ[ℂ] QuditOperator q (Fin n) := by
  classical
  let _ : DecidableEq ({x // x ∉ Set.range f} → Fin q) :=
    fun x y ↦ Classical.propDecidable (x = y)
  exact {
    toFun := embedOperator f
    map_zero' := by
      simp only [embedOperator, Matrix.zero_kronecker, Matrix.submatrix_zero, Pi.zero_apply]
    map_add' X Y := by
      simp only [embedOperator, Matrix.add_kronecker, Matrix.submatrix_add, Pi.add_apply]
    map_smul' c X := by
      simp only [embedOperator, Matrix.smul_kronecker, Matrix.submatrix_smul, Pi.smul_apply,
        MonoidHom.id_apply]
    map_mul' X Y := by
      simp only [embedOperator, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, one_mul]
    map_star' X := by
      simp only [embedOperator, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one] }

private theorem norm_placement_sub_le {a n q : ℕ} (f : Fin a ↪ Fin n)
    (A P : QuditOperator q (Fin a)) :
    ‖embedOperator f A - embedOperator f P‖ ≤ ‖A - P‖ := by
  have h := NonUnitalStarAlgHom.norm_apply_le (placement f) (A - P)
  rw [map_sub] at h
  exact h

/-- Local reject approximations at precision p give the same operator error bound for the
sampled Hamiltonian, with no factor for either the site count or the number of checks. -/
theorem weighted_error (o : Output) (p : ℕ)
    (A : ∀ i : Fin o.count, Matrix (Local o i) (Local o i) RatPair)
    (h : ∀ i, ‖(A i).map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p) :
    ‖(∑ i, (o.checks.weight i : ℂ) • embedOperator (o.checks.layout.wires i)
          ((A i).map RatPair.toComplex)) - (sampledHamiltonian o.checks).val‖ ≤ dyadicError p := by
  -- The Hamiltonian uses real scaling; the numerical sum uses its complex extension.
  have price (r : ℝ) (M : QuditOperator o.dim (Fin o.sites)) : r • M = (r : ℂ) • M :=
    RCLike.real_smul_eq_coe_smul (K := ℂ) r M
  change ‖_ - ∑ i, o.checks.weight i •
    embedOperator (o.checks.layout.wires i) (o.checks.term i).val‖ ≤ _
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, o.checks.weight i * dyadicError p := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw := o.checks.weight_nonneg i
      rw [price, ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left ((norm_placement_sub_le _ _ _).trans (h i)) hw
    _ = _ := by rw [← Finset.sum_mul, o.checks.weight_sum, one_mul]

end SpectralSoundness.Access

end
