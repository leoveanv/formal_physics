/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Mass
public import SpectralSoundness.Hamiltonian.EnergyBounds
public import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# Energy of a joint amplitude matrix

A column fixes a reference basis label; its squared norm is its contribution to the mass,
not a new normalization constraint. Summing the Rayleigh inequality column by column gives
a spectral bound even for a branch of mass zero. This lets the check-list argument use the
same state for every term, with all unobserved data retained in the reference register.

* `jointExpectation` sums the real parts of the column quadratic forms.
* `jointExpectation_projector` identifies this sum with the mass after projection.
* `groundEnergy_mul_mass_le_jointExpectation` keeps the full branch weight in the bound.
* `exists_ground_column` realizes equality by placing a unit ground vector in one column.
-/

public section

namespace SpectralSoundness

open scoped Matrix

section Columns

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Sum the real parts of the column expectations before normalization. Coherences
within each reference column are retained and different columns add. -/
@[expose] noncomputable def jointExpectation (A : Matrix α α ℂ) (ψ : Matrix α β ℂ) : ℝ :=
  ∑ b, (star (ψ.col b) ⬝ᵥ (A *ᵥ ψ.col b)).re

/-- The squared Euclidean norms of the columns supply exactly the weights in the mixture. -/
theorem mass_eq_sum_norm_sq (ψ : Matrix α β ℂ) :
    mass ψ = ∑ b, ‖(WithLp.toLp 2 (ψ.col b) : EuclideanSpace ℂ α)‖ ^ 2 := by
  rw [mass, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦
    (EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (ψ.col b))).symm

/-- A real linear combination of checks acts on the same joint state in every summand.
In particular, setting a coefficient to zero does not rescale the surviving checks. -/
theorem jointExpectation_weighted_sum {ι : Type*} [Fintype ι]
    (A : ι → Matrix α α ℂ) (w : ι → ℝ) (ψ : Matrix α β ℂ) :
    jointExpectation (∑ i, w i • A i) ψ = ∑ i, w i * jointExpectation (A i) ψ := by
  simp only [jointExpectation, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

end Columns

/-- For an orthogonal reject projector, expectation is exactly the mass of the
rejected branch, with no restriction on the reference or on the input mass. -/
theorem jointExpectation_projector {α : Type} {β : Type*} [Fintype α] [Fintype β]
    {P : Matrix α α ℂ} (hP : IsOrthogonalProjector P) (ψ : Matrix α β ℂ) :
    jointExpectation P ψ = mass (P * ψ) := by
  rw [mass_eq_sum_norm_sq]
  simp only [jointExpectation, Hamiltonian.projector_expectation hP, Complex.ofReal_re,
    Matrix.col_mul_eq_mulVec_col]

section Spectral

variable {q n : ℕ} [NeZero q] (H : {A : QuditOperator q (Fin n) // A.IsHermitian})

/-- The ground energy bounds each branch in proportion to its mass, even when the
physical register is entangled with an arbitrary finite reference. -/
theorem groundEnergy_mul_mass_le_jointExpectation {β : Type*} [Fintype β]
    (ψ : Matrix (Fin n → Fin q) β ℂ) :
    groundEnergy H * mass ψ ≤ jointExpectation H.1 ψ := by
  rw [mass_eq_sum_norm_sq, Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ ↦
    Hamiltonian.groundEnergy_rayleigh H (WithLp.toLp 2 (ψ.col b))

/-- A one-column joint state attains the lower bound. Keeping the eigenvector equation
explicit lets the same witness be used both for a spectral minimum and for rejection. -/
theorem exists_ground_column (β : Type*) [Fintype β] [Unique β] :
    ∃ v : EuclideanSpace ℂ (Fin n → Fin q),
      ‖v‖ = 1 ∧ H.1 *ᵥ ⇑v = groundEnergy H • ⇑v ∧
      mass (Matrix.replicateCol β ⇑v) = 1 ∧
      jointExpectation H.1 (Matrix.replicateCol β ⇑v) = groundEnergy H := by
  obtain ⟨v, hv, he⟩ := Hamiltonian.groundEnergy_eigenvector H
  refine ⟨v, hv, he, ?_, ?_⟩
  · rw [mass_eq_sum_norm_sq, Fintype.sum_unique]
    change ‖v‖ ^ 2 = 1
    rw [hv, one_pow]
  · rw [jointExpectation, Fintype.sum_unique]
    change (star ⇑v ⬝ᵥ (H.1 *ᵥ ⇑v)).re = _
    -- The ground vector has unit self-inner-product, so only its eigenvalue remains.
    rw [he, dotProduct_smul, dotProduct_comm (star ⇑v) ⇑v,
      ← EuclideanSpace.inner_eq_star_dotProduct v v, inner_self_eq_norm_sq_to_K,
      hv, Complex.smul_re, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_one,
      one_pow, Complex.one_re, mul_one]

end Spectral

end SpectralSoundness

end
