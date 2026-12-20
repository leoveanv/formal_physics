/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Exchange

/-!
# Original-price averaging

The price of a deletion is multiplied by the entire branch mass, while a surviving row
is charged its rejected subbranch mass times s. Reorder these finite sums by row. For
each row the first charge is bounded by the full OR cost on each placement; the second
is bounded after averaging placements, since s is at most s + 1. Both use the same
nonnegative price and the same placement distribution.

* `branchCost` keeps the common positive-mass witness problem free of divisions.
* `sum_branchCost` reindexes charges by row without changing their weights.
* `average_bound` proves the factor two estimate with the denominator cleared.
-/

public section

namespace SpectralSoundness.Reserve

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {m χ s t : ℕ}

/-- Unnormalized price of one common branch. A surviving price is never rescaled
according to how many rows remain. -/
@[expose] noncomputable def branchCost (P : Fin m → Matrix α α ℂ) (w : Fin m → ℝ)
    (place : Option (Fin χ × Fin s) ↪ Fin t) (D : Finset (Fin m))
    (Y : Matrix (Fin t → α) β ℂ) : ℝ :=
  (∑ i ∈ D, w i) * mass Y +
    (s : ℝ) * (∑ i ∈ Dᶜ, w i * mass (rejection (P i) {place none} * Y))

/-- Impossible branches cannot produce a negative charge to offset other branches. -/
theorem branchCost_nonneg (P : Fin m → Matrix α α ℂ) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : 0 ≤ (s : ℝ)) (place : Option (Fin χ × Fin s) ↪ Fin t)
    (D : Finset (Fin m)) (Y : Matrix (Fin t → α) β ℂ) :
    0 ≤ branchCost P w place D Y :=
  add_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ ↦ hw i) (mass_nonneg Y))
    (mul_nonneg hs (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (mass_nonneg _)))

-- At one placement, sum the charged records for each row rather than the rows per record.
private theorem sum_records (w : Fin m → ℝ) (R : Finset (Fin m) → Finset (Fin m))
    (f : Finset (Fin m) → Fin m → ℝ) :
    ∑ D, ∑ i ∈ R D, w i * f D i = ∑ i, w i * ∑ D with i ∈ R D, f D i := by
  simp_rw [Finset.sum_filter, Finset.mul_sum, mul_ite_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

-- Reordering placements with rows keeps all rows on the original placement law.
private theorem sum_records_all {κ : Type*} [Fintype κ] (w : Fin m → ℝ)
    (R : Finset (Fin m) → Finset (Fin m)) (f : κ → Finset (Fin m) → Fin m → ℝ) :
    ∑ a, ∑ D, ∑ i ∈ R D, w i * f a D i =
      ∑ i, w i * ∑ a, ∑ D with i ∈ R D, f a D i := by
  simp_rw [sum_records w R]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

/-- Separate deletion from survival before applying the two bounds. The state Y is
allowed to depend on the complete record and on the placement. -/
theorem sum_branchCost (P : Fin m → Matrix α α ℂ) (w : Fin m → ℝ)
    (base : Option (Fin χ × Fin s) ↪ Fin t)
    (Y : Equiv.Perm (Fin t) → Finset (Fin m) → Matrix (Fin t → α) β ℂ) :
    ∑ σ, ∑ D, branchCost P w (transport base σ) D (Y σ D) =
      ∑ i, w i * ((∑ σ, ∑ D with i ∈ D, mass (Y σ D)) +
        (s : ℝ) * (∑ σ, ∑ D with i ∉ D,
          mass (rejection (P i) {transport base σ none} * Y σ D))) := by
  simp only [branchCost, Finset.sum_add_distrib, Finset.sum_mul, ← Finset.mul_sum]
  rw [sum_records_all w (fun D ↦ D) (fun σ D _ ↦ mass (Y σ D)),
    sum_records_all w (fun D ↦ Dᶜ)
      (fun σ D i ↦ mass (rejection (P i) {transport base σ none} * Y σ D))]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Finset.mem_compl, mul_add, mul_left_comm (s : ℝ)]

variable {P : Fin m → Matrix α α ℂ} {color : Fin m → Fin χ}
    (base : Option (Fin χ × Fin s) ↪ Fin t)

/-- The two unweighted charges of one row each fit within a single full OR budget. -/
theorem row_average_bound (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (i : Fin m) :
    (∑ σ : Equiv.Perm (Fin t), ∑ D with i ∈ D, mass (outcome P color (transport base σ) D * ψ)) +
      (s : ℝ) * (∑ σ : Equiv.Perm (Fin t), ∑ D with i ∉ D,
        mass (rejection (P i) {transport base σ none} *
          (outcome P color (transport base σ) D * ψ))) ≤
        2 * ∑ _ : Equiv.Perm (Fin t), mass (rejection (P i) Finset.univ * ψ) := by
  rw [two_mul]
  refine add_le_add (Finset.sum_le_sum fun σ _ ↦ sum_mass_deleted_le
    (transport base σ) hp hc ψ i) (le_trans ?_ (fresh_bound base hp hc ψ i))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mass_nonneg _)

/-- Summing with the original nonnegative prices costs no factor for the colors. -/
theorem average_bound (hp : ∀ i, IsStarProjection (P i)) {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) :
    ∑ σ : Equiv.Perm (Fin t), ∑ D, branchCost P w (transport base σ) D
      (outcome P color (transport base σ) D * ψ) ≤
        ∑ _ : Equiv.Perm (Fin t), 2 * ∑ i, w i * mass (rejection (P i) Finset.univ * ψ) := by
  rw [sum_branchCost P w base (fun σ D ↦ outcome P color (transport base σ) D * ψ)]
  refine le_trans (Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_left (row_average_bound base hp hc ψ i) (hw i)) ?_
  simp_rw [Finset.mul_sum, mul_left_comm _ (2 : ℝ)]
  exact le_of_eq Finset.sum_comm

end SpectralSoundness.Reserve

end
