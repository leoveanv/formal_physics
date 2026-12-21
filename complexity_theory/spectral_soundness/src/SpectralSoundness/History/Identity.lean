/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Variational
import SpectralSoundness.History.Propagation
import SpectralSoundness.History.Diagonal

/-!
# Exact history energy, including non-unary strings

The sum over occurrence families is the sum of the adjacent-format
violations, half the squared propagation residuals, the initialization
tests and the output rejection. No sector or gauge assumption is made
on the amplitudes. We can therefore apply the legal and illegal history
estimates to the operator specified by the actual occurrence list.

* `form_identity` relates the full quadratic form to the history charges.
* `lower` and `upper` transfer the state and trial estimates to the actual list.
-/

public section

namespace SpectralSoundness.History.Timeline

open Matrix
open scoped Matrix

variable {D T L n : ℕ} (C : Timeline D T L)

/-- The complete unweighted sum realizes the guarded work-clock quadratic form. -/
theorem form_identity (v : Work (D + T) → ℂ) :
    (∑ i, C.expectation v i) = C.form (slices (D := D) (T := T) v) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, format_sum, edge_cost, init_cost,
    (show (default : Unit) = () from rfl), output_cost, form, raw, Finset.sum_div, add_assoc]

/-- Every NO verifier with the stated homogeneous rejection property
forces the normalized lower threshold on the full padded list. -/
theorem lower (sp : C.Sparse) (pad : D + T ≤ n) (idle : C.Idle)
    (no : ∀ y : Work D → ℂ, (∀ z, (∃ i, z (C.init i) = 1) → y z = 0) →
      weight y ≤ 2 * weight (C.reject *ᵥ (forward C.dynamics (Fin.last T)).val *ᵥ y)) :
    1 / (↑(8 * (T + 1) : ℕ) : ℝ)^3 ≤
      groundEnergy (inputHamiltonian (C.instanceAt sp pad)) / (count T L : ℝ) :=
  C.lower_of_form sp pad idle C.form_identity no

/-- An initialized unit vector supplies an explicit upper bound on the same
unnormalized minimum, using its measured final rejection probability. -/
theorem upper (sp : C.Sparse) (pad : D + T ≤ n) (idle : C.Idle)
    (y : Work D → ℂ) (unit : weight y = 1)
    (clean : ∀ z, (∃ i, z (C.init i) = 1) → y z = 0) :
    groundEnergy (inputHamiltonian (C.instanceAt sp pad)) ≤
      weight (C.reject *ᵥ (forward C.dynamics (Fin.last T)).val *ᵥ y) / ((T : ℝ) + 1) :=
  C.upper_of_form sp pad idle C.form_identity y unit clean

end SpectralSoundness.History.Timeline

end
