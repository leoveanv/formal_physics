/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Probes

/-!
# Forgetting individual probe results

The rowwise OR sends a fine record to its image under the first projection. Each
elementary branch lies in a joint eigenspace of the block tests, with eigenvalues
given by this OR. Applying a coarse outcome to the fine resolution therefore retains
precisely its fiber.

* `outcome_eq_sum_fine` identifies the two event projectors.
* `moment_outcome_eq_sum_fine` proves that every reserve observable has the same
  unnormalized moment after forgetting the probes. Moving the commuting projection
  across the trace removes cross terms, without claiming equality on measured slots.
* `conditional_reserve_moment` divides by the common positive mass. One branch thus
  works for every observable, including incompatible reserve rejection projectors.
-/

public section

namespace SpectralSoundness.Reserve

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {m χ s t : ℕ}
    {P : Fin m → Matrix α α ℂ} {color : Fin m → Fin χ}
    (place : Option (Fin χ × Fin s) ↪ Fin t)

/-- A fine pattern specifies the eigenvalue of each elementary rejection. -/
theorem probeTest_mul_fineOutcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (a : Fin m × Fin s)
    (S : Finset (Fin m × Fin s)) :
    probeTest P color place a * fineOutcome P color place S =
      if a ∈ S then fineOutcome P color place S else 0 :=
  mul_joint (l := Finset.univ.toList) (Finset.mem_toList.mpr (Finset.mem_univ _))
    (isStarProjection_probeTest place color hp a) (commute_probeTest place hc a) S

-- The induction invariant is the all-pass bit for an arbitrary subcollection of probes.
private theorem pass_mul_fineOutcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (i : Fin m)
    (S : Finset (Fin m × Fin s)) (J : Finset (Fin s)) :
    (1 - rejection (P i) (J.image fun j ↦ place (some (color i, j)))) *
      fineOutcome P color place S =
      if ∀ j ∈ J, (i, j) ∉ S then fineOutcome P color place S else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [pass_empty]
  | @insert j J _ ih =>
    rw [Finset.image_insert, ← Finset.singleton_union, pass_union (hp i), mul_assoc, ih]
    have h := probeTest_mul_fineOutcome place hp hc (i, j) S
    unfold probeTest at h
    simp only [Finset.forall_mem_insert]
    by_cases hJ : ∀ k ∈ J, (i, k) ∉ S
    · by_cases hj : (i, j) ∈ S <;> simp [hj, sub_mul, h]
    · simp [hJ]

/-- The measured block rejects a fine pattern exactly when it contains a failure of
that row, regardless of what happened to other rows of the same color. -/
theorem rowTest_mul_fineOutcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (i : Fin m)
    (S : Finset (Fin m × Fin s)) :
    rowTest P color place i * fineOutcome P color place S =
      if i ∈ S.image Prod.fst then fineOutcome P color place S else 0 := by
  have he : (∀ j ∈ (Finset.univ : Finset (Fin s)), (i, j) ∉ S) ↔ i ∉ S.image Prod.fst := by
    constructor
    · intro h hi
      obtain ⟨⟨k, j⟩, hj, rfl⟩ := Finset.mem_image.mp hi
      exact h j (Finset.mem_univ _) hj
    · exact fun h j _ hj ↦ h (Finset.mem_image_of_mem Prod.fst hj)
  have h := pass_mul_fineOutcome place hp hc i S Finset.univ
  simp only [he, sub_mul, one_mul] at h
  unfold rowTest probes
  by_cases hi : i ∈ S.image Prod.fst
  · rw [ite_eq_right (not_not.mpr hi), sub_eq_zero] at h
    exact h.symm.trans (ite_eq_left hi).symm
  · rw [ite_eq_left hi] at h
    exact (sub_eq_self.mp h).trans (ite_eq_right hi).symm

/-- Coarsening retains exactly the fine events with the specified ever-failed set. -/
theorem outcome_eq_sum_fine (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (D : Finset (Fin m)) :
    outcome P color place D =
      ∑ S with D = S.image Prod.fst, fineOutcome P color place S := by
  calc
    _ = outcome P color place D * ∑ S, fineOutcome P color place S := by
      rw [sum_fineOutcome, mul_one]
    _ = _ := by
      rw [outcome_eq_joint, Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun S _ ↦ joint_mul_pattern List.mem_finRange
        (S.image Prod.fst) (fun i ↦ rowTest_mul_fineOutcome place hp hc i S) D

/-- An arbitrary reserve observable commutes with the coarse measurement. -/
theorem commute_onCopy_outcome (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (A : Matrix α α ℂ) (D : Finset (Fin m)) :
    Commute (onCopy (place none) A) (outcome P color place D) := by
  rw [outcome_eq_joint]
  exact commute_joint (commute_onCopy_rowTest place P color A) _ D

/-- The probability of a deletion set is the sum of the probabilities in its fiber. -/
theorem mass_outcome_eq_sum_fine (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (D : Finset (Fin m)) :
    mass (outcome P color place D * ψ) =
      ∑ S with D = S.image Prod.fst, mass (fineOutcome P color place S * ψ) :=
  (sum_mass_project ψ (fun S _ ↦ isStarProjection_fineOutcome place hp hc S)
    (isStarProjection_outcome place hp hc D) (outcome_eq_sum_fine place hp hc D).symm).symm

/-- Forgetting the individual outcomes preserves the reserve marginal, even though
the measured registers may still have coherences in the coarse branch. -/
theorem moment_outcome_eq_sum_fine (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (D : Finset (Fin m)) (A : Matrix α α ℂ) :
    moment (outcome P color place D * ψ) (onCopy (place none) A) =
      ∑ S with D = S.image Prod.fst,
        moment (fineOutcome P color place S * ψ) (onCopy (place none) A) := by
  rw [moment_project ψ (isStarProjection_outcome place hp hc D)
    (commute_onCopy_outcome place P color A D), outcome_eq_sum_fine place hp hc D,
    Finset.mul_sum, moment_sum]
  exact Finset.sum_congr rfl fun S _ ↦
    (moment_project ψ (isStarProjection_fineOutcome place hp hc S)
      (commute_joint (commute_onCopy_probeTest place P color A) Finset.univ.toList S)).symm

/-- The rejection numerator can be computed by measuring the individual probes and
forgetting their record within the fiber. No positivity assumption is needed. -/
theorem reserve_numerator_eq_sum_fine (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (D : Finset (Fin m))
    {Q : Matrix α α ℂ} (hQ : IsStarProjection Q) :
    mass (rejection Q {place none} * (outcome P color place D * ψ)) =
      ∑ S with D = S.image Prod.fst,
        mass (rejection Q {place none} * (fineOutcome P color place S * ψ)) := by
  have h := isStarProjection_rejection hQ {place none}
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, mass_project _ h]
  simp_rw [mass_project _ h, rejection_singleton]
  exact moment_outcome_eq_sum_fine place hp hc ψ D Q

/-- On every positive branch the same normalized state realizes all the conditional
expectations, including those of tests that do not commute with one another. -/
theorem conditional_reserve_moment (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (D : Finset (Fin m))
    (hD : 0 < mass (outcome P color place D * ψ)) (A : Matrix α α ℂ) :
    let Y := outcome P color place D * ψ
    let B := onCopy (place none) A
    let fiber := Finset.univ.filter fun S : Finset (Fin m × Fin s) ↦ D = S.image Prod.fst
    0 < ∑ S ∈ fiber, mass (fineOutcome P color place S * ψ) ∧
      moment Y B / (mass Y : ℂ) =
        (∑ S ∈ fiber, moment (fineOutcome P color place S * ψ) B) /
          (↑(∑ S ∈ fiber, mass (fineOutcome P color place S * ψ)) : ℂ) := by
  dsimp only
  rw [← mass_outcome_eq_sum_fine place hp hc, ← moment_outcome_eq_sum_fine place hp hc]
  exact ⟨hD, rfl⟩

/-- A reserve projector's conditional moment has the mass of the rejected
subbranch as its numerator. -/
theorem conditional_rejection {Q : Matrix α α ℂ} (hQ : IsStarProjection Q)
    (Y : Matrix (Fin t → α) β ℂ) :
    moment Y (onCopy (place none) Q) / (mass Y : ℂ) =
      (mass (rejection Q {place none} * Y) : ℂ) / (mass Y : ℂ) := by
  rw [mass_project Y (isStarProjection_rejection hQ _), rejection_singleton]

end SpectralSoundness.Reserve

end
