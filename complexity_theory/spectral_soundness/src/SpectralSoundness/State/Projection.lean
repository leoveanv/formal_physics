/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Mass
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector
public import Mathlib.Algebra.Star.StarProjection
import SpectralSoundness.Proofs.Reserve.Born

/-!
# Local projection loss on a joint state

In the comparison with a physical check, the state is first restricted to a successful
branch. The check need not commute with the restriction. Subtract the discarded amplitude
before squaring, then charge its tested mass to its full mass by contractivity.

* `mass_mul_of_isometry` keeps arbitrary reference columns when changing the physical space.
* `mass_project_le` bounds one reject branch by the whole input, without normalization.
* `mass_project_mul_le` pays twice the original rejection plus twice the discarded mass.
  Only the reject operator must be an orthogonal projector.
-/

public section

namespace SpectralSoundness.State

open scoped Matrix

/-- The Hamiltonian convention lists self-adjointness first; the star projection convention
used for joint measurements lists idempotence first. Both describe the same checks. -/
theorem isOrthogonalProjector_iff_isStarProjection {A : Type} [Fintype A] (h : Matrix A A ℂ) :
    IsOrthogonalProjector h ↔ IsStarProjection h :=
  ⟨fun p ↦ ⟨p.2, p.1⟩, fun p ↦ ⟨p.isSelfAdjoint, p.isIdempotentElem⟩⟩

variable {A B C : Type*} [Fintype A] [Fintype C]

/-- An isometry on the physical register preserves the weight of the entire branch, even
if the operation adds a garbage register entangled with the original reference. -/
theorem mass_mul_of_isometry [DecidableEq A] [Fintype B] {V : Matrix B A ℂ}
    (hV : Vᴴ * V = 1) (ψ : Matrix A C ℂ) : mass (V * ψ) = mass ψ := by
  apply Complex.ofReal_injective
  -- Contract the physical register first so the two isometry factors are adjacent.
  rw [Reserve.mass_eq_trace, Reserve.mass_eq_trace, Matrix.trace_mul_comm (V * ψ),
    Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hV, Matrix.one_mul,
    Matrix.trace_mul_comm]

/-- The reject event is a subevent of the identity test. This applies also to the
discarded branch of an unrelated measurement. -/
theorem mass_project_le {R : Matrix A A ℂ} (hR : IsStarProjection R) (ψ : Matrix A C ℂ) :
    mass (R * ψ) ≤ mass ψ := by
  classical
  simpa only [Matrix.one_mul] using
    Reserve.mass_le_of_mul_eq_left ψ hR (IsStarProjection.one _) (Matrix.mul_one R)

/-- Bounding the squared difference before summing allows arbitrary relative phases. -/
theorem mass_sub_le (ψ φ : Matrix A C ℂ) :
    mass (ψ - φ) ≤ 2 * (mass ψ + mass φ) := by
  simp only [mass, ← Finset.sum_add_distrib, Finset.mul_sum, Matrix.sub_apply]
  exact Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le

/-- Test the kept amplitude without assuming that the check respects the split. Even
idempotence of the splitting operator is unnecessary for this estimate. -/
theorem mass_project_mul_le [DecidableEq A] {R : Matrix A A ℂ} (hR : IsStarProjection R)
    (P : Matrix A A ℂ) (ψ : Matrix A C ℂ) :
    mass (R * (P * ψ)) ≤ 2 * (mass (R * ψ) + mass ((1 - P) * ψ)) := by
  have split : R * (P * ψ) = R * ψ - R * ((1 - P) * ψ) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, sub_sub_cancel]
  rw [split]
  exact (mass_sub_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mass_project_le hR _)) zero_le_two)

end SpectralSoundness.State

end
