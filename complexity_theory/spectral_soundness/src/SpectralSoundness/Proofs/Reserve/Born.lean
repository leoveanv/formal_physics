/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Mass
public import Mathlib.Algebra.Star.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Born weights for amplitudes with a reference

The reference is never measured. Contracting its column index gives the density matrix
of a possibly subnormalized physical branch. We use complex moments to test this density
matrix against arbitrary operators, not just Hermitian ones.

* `moment_project` moves a compatible probe out of a branch and into the observable.
* `mass_project` and `sum_mass_project` identify probabilities with linear moments.
* `sum_mass_le_of_orthogonal` charges disjoint subevents to a single larger event.
-/

public section

namespace SpectralSoundness.Reserve

open Matrix

variable {α β ι : Type*} [Fintype α] [Fintype β]

/-- Every branch has nonnegative weight, even without normalization. -/
theorem mass_nonneg (ψ : Matrix α β ℂ) : 0 ≤ mass ψ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- A zero-weight branch contributes nothing to any subsequent measurement. -/
theorem eq_zero_of_mass_eq_zero {ψ : Matrix α β ℂ} (h : mass ψ = 0) : ψ = 0 := by
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ _)
  have hij := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp hi j (Finset.mem_univ _)
  simpa using hij

/-- The unnormalized observable moment, with the reference contracted. -/
@[expose] noncomputable def moment (ψ : Matrix α β ℂ) (A : Matrix α α ℂ) : ℂ :=
  trace (A * ψ * ψᴴ)

/-- The trace of the reduced density is the total amplitude mass. -/
theorem mass_eq_trace (ψ : Matrix α β ℂ) : (mass ψ : ℂ) = trace (ψ * ψᴴ) := by
  simp only [mass, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

/-- Linear expansion of an observable in a finite sum of effects. -/
theorem moment_sum (ψ : Matrix α β ℂ) (s : Finset ι) (A : ι → Matrix α α ℂ) :
    moment ψ (∑ i ∈ s, A i) = ∑ i ∈ s, moment ψ (A i) := by
  simp only [moment, Matrix.sum_mul, trace_sum]

variable {E F : Matrix α α ℂ}

/-- For a probe commuting with an observable, cyclicity absorbs both probe factors into
a single one. This identity will justify forgetting the fine probe record. -/
theorem moment_project (ψ : Matrix α β ℂ) (hE : IsStarProjection E)
    {A : Matrix α α ℂ} (h : Commute A E) :
    moment (E * ψ) A = moment ψ (A * E) := by
  have hstar : Eᴴ = E := hE.isSelfAdjoint.star_eq
  rw [moment, moment, conjTranspose_mul, hstar, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h.eq, Matrix.mul_assoc A E E,
    hE.isIdempotentElem.eq]

/-- Born identity for a projector, with no division by the branch weight. -/
theorem mass_project (ψ : Matrix α β ℂ) (hE : IsStarProjection E) :
    (mass (E * ψ) : ℂ) = moment ψ E := by
  classical
  simpa only [moment, Matrix.one_mul, mass_eq_trace] using
    moment_project ψ hE (Commute.one_left E)

/-- Born weights add linearly when the corresponding projections sum to a projection. -/
theorem sum_mass_project (ψ : Matrix α β ℂ) {s : Finset ι} {A : ι → Matrix α α ℂ}
    (hA : ∀ i ∈ s, IsStarProjection (A i)) (hE : IsStarProjection E)
    (hs : ∑ i ∈ s, A i = E) :
    ∑ i ∈ s, mass (A i * ψ) = mass (E * ψ) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, mass_project ψ hE, ← hs, moment_sum]
  exact Finset.sum_congr rfl fun i hi ↦ mass_project ψ (hA i hi)

/-- The excess projector accounts for the nonnegative difference of event weights. -/
theorem mass_le_of_mul_eq_left (ψ : Matrix α β ℂ) (hE : IsStarProjection E)
    (hF : IsStarProjection F) (h : E * F = E) :
    mass (E * ψ) ≤ mass (F * ψ) := by
  classical
  have hd : mass ((F - E) * ψ) = mass (F * ψ) - mass (E * ψ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, mass_project ψ (hE.sub_of_mul_eq_left hF h),
      mass_project ψ hF, mass_project ψ hE]
    simp only [moment, Matrix.sub_mul, trace_sub]
  exact sub_nonneg.mp (hd ▸ mass_nonneg ((F - E) * ψ))

/-- The sum of pairwise disjoint subevent weights is bounded by the containing event. -/
theorem sum_mass_le_of_orthogonal {s : Finset ι} (ψ : Matrix α β ℂ)
    {A : ι → Matrix α α ℂ} (hA : ∀ i, IsStarProjection (A i))
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i * A j = 0) (hE : IsStarProjection E)
    (h : ∀ i, A i * E = A i) : ∑ i ∈ s, mass (A i * ψ) ≤ mass (E * ψ) := by
  have hp : IsStarProjection (∑ i ∈ s, A i) := by
    apply IsStarProjection.sum (fun i _ ↦ hA i)
    intro i hi j hj hij
    exact ((hA i).isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
      (hA j).isSelfAdjoint).mpr (ho i hi j hj hij)
  rw [sum_mass_project ψ (fun i _ ↦ hA i) hp rfl]
  exact mass_le_of_mul_eq_left ψ hp hE (by simp only [Finset.sum_mul, h])

end SpectralSoundness.Reserve

end
