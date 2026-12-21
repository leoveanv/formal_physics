/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Sum
import SpectralSoundness.State.Mixture

/-!
# Variational bounds for the padded history list

Once the occurrence sum agrees with the guarded form, both energy estimates
can be proved on the work and clock register. Padding preserves its least
eigenvalue, and slicing by clock word preserves the full squared norm.

* `lower_of_form` applies the mass bound to a unit ground vector, then divides
  by the actual occurrence count to obtain the inverse-cubic NO threshold.
* `upper_of_form` packs a clean forward history into a trial vector. Its mass
  is T + 1, so the raw YES energy costs at most the terminal error divided
  by T + 1, before the separate normalization by list length.
-/

public section

namespace SpectralSoundness.History.Timeline

open Matrix

variable {D T L n : ℕ} (C : Timeline D T L)

-- Each test occurs at its own index, hence inside the physical idle prefix.
private theorem dynamics_before_check (idle : C.Idle) (i : Fin L) (j : Fin T)
    (h : j.val < (times T L C.fits i).val) : C.dynamics j = 1 :=
  Subtype.ext (Verifier.Gate.idle_step (C.gates j) (idle j (lt_trans h i.isLt)))

-- Split the Euclidean norm without discarding any illegal clock words.
private theorem norm_sq_slices (v : EuclideanSpace ℂ (Work (D + T))) :
    ‖v‖ ^ 2 = ∑ z, weight (slices (D := D) (T := T) ⇑v z) := by
  rw [EuclideanSpace.norm_sq_eq, ← (Fin.appendEquiv D T).sum_comp, Fintype.sum_prod_type_right]
  rfl

-- The inverse basis permutation realizes arbitrary trial slices on the combined register.
private theorem slices_surjective : Function.Surjective (slices (D := D) (T := T)) := by
  intro x
  let e : Work D × Work T ≃ Work (D + T) := Fin.appendEquiv D T
  refine ⟨fun v ↦ x (e.symm v).2 (e.symm v).1, ?_⟩
  funext z w
  exact congrArg (fun p ↦ x p.2 p.1) (e.symm_apply_apply (w, z))

/-- Rejection on clean inputs controls the normalized minimum over all padded states. -/
theorem lower_of_form (sp : C.Sparse) (pad : D + T ≤ n) (idle : C.Idle)
    (form_eq : ∀ v, (∑ i, C.expectation v i) = C.form (slices (D := D) (T := T) v))
    (no : ∀ y : Work D → ℂ, (∀ z, (∃ i, z (C.init i) = 1) → y z = 0) →
      weight y ≤ 2 * weight (C.reject *ᵥ (forward C.dynamics (Fin.last T)).val *ᵥ y)) :
    1 / (↑(8 * (T + 1) : ℕ) : ℝ) ^ 3 ≤
      groundEnergy (inputHamiltonian (C.instanceAt sp pad)) / (count T L : ℝ) := by
  rw [C.ground_padded sp pad]
  have bound : count T L ≤ 3 * T := by
    have pos := C.positive
    have fits := C.fits
    unfold count
    omega
  apply density_lower (C.instanceAt sp pad).M_pos bound
  -- The single ground column attains the raw minimum, with no clock-sector promise.
  obtain ⟨v, hv, _, _, he⟩ := exists_ground_column (inputHamiltonian (C.instanceAt sp le_rfl)) Unit
  have estimate := mass_le_raw C.dynamics C.init (times T L C.fits) C.reject
    (slices (D := D) (T := T) ⇑v) (Verifier.measure_projector _ _)
    (C.dynamics_before_check idle) no
  rw [← norm_sq_slices v, hv, one_pow, ← form, ← form_eq, ← C.expectation_sum sp] at estimate
  rw [← he, jointExpectation, Fintype.sum_unique]
  exact estimate

/-- One clean unit input suffices to bound the unnormalized ground energy from above. -/
theorem upper_of_form (sp : C.Sparse) (pad : D + T ≤ n) (idle : C.Idle)
    (form_eq : ∀ v, (∑ i, C.expectation v i) = C.form (slices (D := D) (T := T) v))
    (y : Work D → ℂ) (unit : weight y = 1)
    (clean : ∀ z, (∃ i, z (C.init i) = 1) → y z = 0) :
    groundEnergy (inputHamiltonian (C.instanceAt sp pad)) ≤
      weight (C.reject *ᵥ (forward C.dynamics (Fin.last T)).val *ᵥ y) / ((T : ℝ) + 1) := by
  rw [C.ground_padded sp pad, le_div_iff₀ (by positivity)]
  obtain ⟨v, hist⟩ := slices_surjective (trial C.dynamics y)
  -- Rayleigh keeps the trial mass as a factor, avoiding a square-root normalization.
  have h := Hamiltonian.groundEnergy_rayleigh (inputHamiltonian (C.instanceAt sp le_rfl))
    (WithLp.toLp 2 v)
  rw [norm_sq_slices (D := D) (T := T), WithLp.ofLp_toLp, hist, trial_mass, unit, mul_one,
    C.expectation_sum sp, form_eq, hist, form,
    raw_trial _ _ _ _ _ (C.dynamics_before_check idle) clean] at h
  exact h

end SpectralSoundness.History.Timeline

end
