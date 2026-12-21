/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Padding
public import SpectralSoundness.History.Lower
public import SpectralSoundness.History.Upper

/-!
# From a printed list to the work and clock register

First identify the unweighted operator sum on all real work and clock
locations. The extended input list is an exact spectator embedding of
that sum, so its least eigenvalue is unchanged. The four kinds of
expectation can then be checked on the smaller register without
restricting the states on the padded one.

* `sum_base` and `sum_padded` identify the sums before and after adding spectators.
* `ground_padded` preserves the minimum and `expectation_sum` expands the state cost.
-/

@[expose] public section

namespace SpectralSoundness.History.Timeline

open Hamiltonian Matrix Verifier Finset
open scoped Matrix

variable {D T L n : ℕ} (C : Timeline D T L)

/-- The physical program as unitary steps on the full work space. -/
noncomputable def dynamics (i : Fin T) : unitaryGroup (Work D) ℂ :=
  (C.gates i).unitary

/-- Output zero is rejection, not acceptance. -/
noncomputable def reject : QuditOperator 2 (Fin D) := measure C.output 0

/-- A single row expectation is kept unnormalized. -/
noncomputable def expectation (v : Work (D + T) → ℂ) (i : Occurrence T L) : ℝ :=
  (star v ⬝ᵥ C.term i *ᵥ v).re

/-- The guarded form with this schedule, test order and final wire. -/
noncomputable def form (x : Slices T D) : ℝ :=
  raw C.dynamics C.init (times T L C.fits) C.reject x

/-- Exact operator identity including the spectator factor. -/
theorem sum_padded (sp : C.Sparse) (pad : D + T ≤ n) :
    (inputHamiltonian (C.instanceAt sp pad)).val =
      embedOperator (Fin.castLEEmb pad) (∑ i, C.term i) := by
  rw [← (order T L).sum_comp C.term, embedOperator_sum]
  exact sum_congr (s₁ := Finset.univ) rfl fun i _ ↦ C.input_term sp pad i

/-- Sum over the disjoint union of occurrences, not over distinct operators. -/
theorem sum_base (sp : C.Sparse) :
    (inputHamiltonian (C.instanceAt sp le_rfl)).val = ∑ i, C.term i := by
  rw [sum_padded]
  ext u v
  rw [embedOperator_entry]
  have cover (i : Fin (D + T)) : i ∈ Set.range (Fin.castLEEmb (le_refl (D + T))) :=
    ⟨i, rfl⟩
  rw [ite_eq_left (fun i hi ↦ (hi (cover i)).elim)]
  rfl

/-- Padding introduces no product-state promise and no change of denominator. -/
theorem ground_padded (sp : C.Sparse) (pad : D + T ≤ n) :
    groundEnergy (inputHamiltonian (C.instanceAt sp pad)) =
      groundEnergy (inputHamiltonian (C.instanceAt sp le_rfl)) := by
  apply groundEnergy_embed (Fin.castLEEmb pad)
  rw [sum_base, sum_padded]

/-- Every check contributes once to the same quadratic form. -/
theorem expectation_sum (sp : C.Sparse) (v : Work (D + T) → ℂ) :
    (star v ⬝ᵥ (inputHamiltonian (C.instanceAt sp le_rfl)).val *ᵥ v).re =
      ∑ i, C.expectation v i := by
  rw [sum_base, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  rfl

end SpectralSoundness.History.Timeline

end
