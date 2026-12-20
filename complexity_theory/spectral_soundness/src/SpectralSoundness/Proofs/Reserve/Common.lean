/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Average

/-!
# A single reserve for every surviving test

The input consists of t copies with an arbitrary reference, a list of priced projections
and a coloring with compatibility inside each color. We seek one placement and one
positive-mass deletion record, not a separate conditional state for each row.

First assign s distinct probes per color and an extra untouched position. The word-basis
tensor calculus shows that all individual probes commute. Their joint measurement
coarsens by recording the rows ever rejected. The prescribed ordered product realizes
this coarse event, and its branch gives the same moments on the reserve as forgetting
the finer outcomes. Summing out other rows gives two marginals. Deletion is a subevent
of full OR rejection. Survival followed by reserve rejection means a unique failure
among s + 1 specified positions.

Now transport the entire placement by one uniform permutation. A transposition of two
base positions equalizes their unique-failure masses in the average, while their sum
over all positions is bounded by the full OR cost. Thus even after multiplying by s,
survival costs at most one more OR budget. Adding the two estimates at the original
prices gives the factor two. A strict excess on every positive branch would contradict
this bound since each placement has total mass one.

* `exists_positive_branch` selects on the support of the probability law.
* `SpectralSoundness.Proofs.common_reserve` returns the placement and deletion record
  with the estimate multiplied by the branch mass, so no success threshold is required.
-/

public section

namespace SpectralSoundness.Reserve

/-- Each placement has total probability one. If every positive branch were too
expensive, the unnormalized total would exceed the budget even after including the
zero-probability branches. -/
theorem exists_positive_branch {κ ι : Type*} [Fintype κ] [Nonempty κ] [Fintype ι]
    (p b : κ → ι → ℝ) (c : ℝ) (hp : ∀ a i, 0 ≤ p a i) (hb : ∀ a i, 0 ≤ b a i)
    (ht : ∀ a, ∑ i, p a i = 1) (h : ∑ a, ∑ i, b a i ≤ ∑ _ : κ, c) :
    ∃ a i, 0 < p a i ∧ b a i ≤ c * p a i := by
  by_contra! hbad
  apply (not_lt_of_ge h)
  refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ ?_
  have hpos : 0 < ∑ i, p a i := (ht a).symm ▸ zero_lt_one
  obtain ⟨j, hj, hjp⟩ :=
    (Finset.sum_pos_iff_of_nonneg fun i _ ↦ hp a i).mp hpos
  calc
    c = ∑ i, c * p a i := by rw [← Finset.mul_sum, ht, mul_one]
    _ < ∑ i, b a i := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨j, hj, hbad a j hjp⟩
      rcases (hp a i).eq_or_lt with hz | hi
      · rw [← hz, mul_zero]
        exact hb a i
      · exact (hbad a i hi).le

end SpectralSoundness.Reserve

namespace SpectralSoundness.Proofs

open SpectralSoundness.Reserve

/-- One actual joint outcome of positive mass controls the deleted price plus s times
the surviving conditional rejection, with the original weights and a common reserve. -/
theorem common_reserve {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {m χ s t : ℕ} (P : Fin m → Matrix α α ℂ) (w : Fin m → ℝ)
    (hherm : ∀ i, (P i).IsHermitian) (hproj : ∀ i, P i * P i = P i)
    (hw : ∀ i, 0 ≤ w i) (color : Fin m → Fin χ)
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (hs : 1 ≤ s) (ht : 1 + χ * s ≤ t)
    (ψ : Matrix (Fin t → α) β ℂ) (hψ : mass ψ = 1) :
    ∃ (place : Option (Fin χ × Fin s) ↪ Fin t) (D : Finset (Fin m)),
      let y := outcome P color place D * ψ
      0 < mass y ∧
        (∑ i ∈ D, w i) * mass y +
          (s : ℝ) * (∑ i ∈ Dᶜ, w i * mass (rejection (P i) {place none} * y)) ≤
        2 * (∑ i, w i * mass (rejection (P i) (Finset.univ : Finset (Fin t)) * ψ)) * mass y := by
  obtain ⟨base⟩ := exists_placement ht
  have hp : ∀ i, IsStarProjection (P i) := fun i ↦ ⟨hproj i, hherm i⟩
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  let Y := fun (σ : Equiv.Perm (Fin t)) (D : Finset (Fin m)) ↦
    outcome P color (transport base σ) D * ψ
  -- The numerator is charged on the same branch whose probability appears on the right.
  obtain ⟨σ, D, hpos, hbound⟩ := exists_positive_branch
    (fun σ D ↦ mass (Y σ D))
    (fun σ D ↦ branchCost P w (transport base σ) D (Y σ D))
    (2 * ∑ i, w i * mass (rejection (P i) Finset.univ * ψ))
    (fun _ _ ↦ mass_nonneg _)
    (fun _ _ ↦ branchCost_nonneg P hw hs'.le _ _ _)
    (fun σ ↦ (sum_mass_outcome (transport base σ) hp hc ψ).trans hψ)
    (average_bound base hp hw hc ψ)
  exact ⟨transport base σ, D, hpos, hbound⟩

end SpectralSoundness.Proofs

end
