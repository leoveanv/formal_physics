/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Coarsening

/-!
# Deletion and survival marginals

Fix a placement and a row. Multiplying the outcome resolution by its block rejection
selects exactly the records deleting it. Multiplication by the block pass selects all
others. For the latter sum one may first apply the row's reserve test to the state,
since that test commutes with every probe. This never requires measuring a second
reserve test on the same copy.

* `sum_mass_deleted` and `sum_mass_surviving` identify the two unnormalized marginals.
* `sum_mass_deleted_le` bounds deletion pointwise by the full same-row OR.
-/

public section

namespace SpectralSoundness.Reserve

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {m χ s t : ℕ}
    {P : Fin m → Matrix α α ℂ} {color : Fin m → Fin χ}
    (place : Option (Fin χ × Fin s) ↪ Fin t)

/-- The coarse record already determines whether the block failed. -/
theorem rowTest_mul_outcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (i : Fin m)
    (D : Finset (Fin m)) :
    rowTest P color place i * outcome P color place D =
      if i ∈ D then outcome P color place D else 0 := by
  rw [outcome_eq_joint]
  exact mul_joint (List.mem_finRange i) (isStarProjection_rejection (hp i) _)
    (commute_rowTest place hc i) D

/-- Summing out every other bit leaves just the block rejection projector. -/
theorem sum_outcome_deleted (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (i : Fin m) :
    ∑ D with i ∈ D, outcome P color place D = rowTest P color place i := by
  rw [Finset.sum_filter]
  simp_rw [← rowTest_mul_outcome place hp hc i]
  rw [← Finset.mul_sum, sum_outcome, mul_one]

/-- Summing the complementary records selects the all-pass event. -/
theorem sum_outcome_surviving (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (i : Fin m) :
    ∑ D with i ∉ D, outcome P color place D = 1 - rowTest P color place i := by
  rw [eq_sub_iff_add_eq, add_comm, ← sum_outcome_deleted place hp hc i,
    Finset.sum_filter_add_sum_filter_not, sum_outcome]

/-- A row is deleted once, regardless of how many probes of that row rejected. -/
theorem sum_mass_deleted (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (i : Fin m) :
    ∑ D with i ∈ D, mass (outcome P color place D * ψ) =
      mass (rowTest P color place i * ψ) :=
  sum_mass_project ψ (fun D _ ↦ isStarProjection_outcome place hp hc D)
    (isStarProjection_rejection (hp i) _) (sum_outcome_deleted place hp hc i)

/-- The surviving unnormalized rejection is exactly a lone failure on the reserve,
subject only to all passes on this row's assigned probes. -/
theorem sum_mass_surviving (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (i : Fin m) :
    ∑ D with i ∉ D, mass (rejection (P i) {place none} * (outcome P color place D * ψ)) =
      mass ((1 - rowTest P color place i) * (rejection (P i) {place none} * ψ)) := by
  refine Eq.trans ?_ (sum_mass_project (rejection (P i) {place none} * ψ)
    (fun D _ ↦ isStarProjection_outcome place hp hc D)
    (isStarProjection_rejection (hp i) _).one_sub (sum_outcome_surviving place hp hc i))
  -- Compare the two measurement orders on actual elementary probe records.
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [reserve_numerator_eq_sum_fine place hp hc ψ D (hp i),
    mass_outcome_eq_sum_fine place hp hc]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h := commute_joint (commute_onCopy_probeTest place P color (P i)) Finset.univ.toList S
  rw [fineOutcome, rejection_singleton, ← Matrix.mul_assoc, h.eq, Matrix.mul_assoc]

/-- Failure in the assigned block is a subevent of the full OR on the input state. -/
theorem sum_mass_deleted_le (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (i : Fin m) :
    ∑ D with i ∈ D, mass (outcome P color place D * ψ) ≤
      mass (rejection (P i) (Finset.univ : Finset (Fin t)) * ψ) := by
  rw [sum_mass_deleted place hp hc]
  exact mass_le_of_mul_eq_left ψ (isStarProjection_rejection (hp i) _)
    (isStarProjection_rejection (hp i) _)
    (rejection_mul_of_subset (hp i) (Finset.subset_univ _))

end SpectralSoundness.Reserve

end
