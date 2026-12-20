/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.PathLaw
public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Second moments over admissible split positions

For any finite family of distinct observation times in a stationary walk, the variance
of a sum of centered observations is at most the family size times the one-observation
variance times `(1 + ρ) / (1 - ρ)`. The only decay input is the quadratic form for a
single power of the matrix. All comparisons between different times use the path law.

* `stationarySum_mul` identifies the correlation at an arbitrary pair of times.
* `stationarySum_sq_le` sums those correlations by geometric tails on either side.
* `stationarySum_split_test_le` completes a square against a bounded endpoint cost.
  Retaining a free scalar in the test avoids dividing by the cost or its variance.
-/

public section

open Finset Matrix

namespace SpectralSoundness.Walk

variable {ι : Type} {ρ : ℝ}

-- Distinct integer exponents select a subset of a finite geometric tail.
private theorem sum_pow_inj_le (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (s : Finset ι) (g : ι → ℕ) (k : ℕ) (hinj : Set.InjOn g ↑s)
    (hk : ∀ i ∈ s, k ≤ g i) :
    (∑ i ∈ s, ρ ^ g i) ≤ ρ ^ k / (1 - ρ) := by
  refine le_trans ?_ (geom_sum_Ico_le_of_lt_one (n := s.sup g + 1) h₀ h₁)
  rw [← sum_image (f := fun j ↦ ρ ^ j) hinj]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ pow_nonneg h₀ _)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
  exact mem_Ico.mpr ⟨hk i hi, Nat.lt_succ_of_le (le_sup hi)⟩

-- Include the diagonal only in the forward tail. The backward tail starts at distance one.
private theorem sum_pow_dist_le (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (s : Finset ι)
    (τ : ι → ℕ) (hinj : Set.InjOn τ ↑s) (k : ℕ) :
    (∑ j ∈ s, ρ ^ Nat.dist k (τ j)) ≤ (1 + ρ) / (1 - ρ) := by
  rw [← sum_filter_add_sum_filter_not s (fun j ↦ k ≤ τ j)]
  have right : Set.InjOn (fun j ↦ Nat.dist k (τ j)) ↑(s.filter fun j ↦ k ≤ τ j) := by
    intro i hi j hj heq
    simp only [mem_coe, mem_filter] at hi hj
    apply hinj hi.1 hj.1
    dsimp only [Nat.dist] at heq
    omega
  have left : Set.InjOn (fun j ↦ Nat.dist k (τ j)) ↑(s.filter fun j ↦ ¬k ≤ τ j) := by
    intro i hi j hj heq
    simp only [mem_coe, mem_filter] at hi hj
    apply hinj hi.1 hj.1
    dsimp only [Nat.dist] at heq
    omega
  have hpos : ∀ j ∈ s.filter (fun j ↦ ¬k ≤ τ j), 1 ≤ Nat.dist k (τ j) := by
    intro j hj
    exact Nat.dist_pos_of_ne (ne_of_gt (not_le.mp (mem_filter.mp hj).2))
  refine (add_le_add (sum_pow_inj_le h₀ h₁ _ _ 0 right fun _ _ ↦ Nat.zero_le _)
    (sum_pow_inj_le h₀ h₁ _ _ 1 left hpos)).trans_eq ?_
  rw [pow_zero, pow_one, add_div]

variable {V : Type} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ} {n i j : ℕ}

-- With the earlier time first, the unused prefix and suffix disappear by stationarity.
private theorem stationarySum_mul_of_le (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (h : V → ℝ) (hij : i ≤ j) (hj : j ≤ n) :
    stationarySum P n (fun _ w ↦ h (w i) * h (w j)) =
      ∑ x, h x * ((P ^ (j - i)) *ᵥ h) x := by
  have hpair := stationarySum_two hs hr i (j - i) (n - j) (fun x y ↦ h x * h y)
  rw [Nat.add_sub_of_le hij, Nat.add_sub_of_le hj] at hpair
  refine hpair.trans (sum_congr rfl fun x _ ↦ ?_)
  simp only [mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- Two observations of the same real function have a joint moment given by the
quadratic form at the absolute time difference. Equal times give the zeroth power. -/
theorem stationarySum_mul (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (h : V → ℝ) (hi : i ≤ n) (hj : j ≤ n) :
    stationarySum P n (fun _ w ↦ h (w i) * h (w j)) =
      ∑ x, h x * ((P ^ Nat.dist i j) *ᵥ h) x := by
  rcases le_total i j with hij | hji
  · rw [Nat.dist_eq_sub_of_le hij]
    exact stationarySum_mul_of_le hs hr h hij hj
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hji]
    have swap (w : ℕ → V) : h (w i) * h (w j) = h (w j) * h (w i) := mul_comm _ _
    simp_rw [swap]
    exact stationarySum_mul_of_le hs hr h hji hi

/-- The second moment of the sum over distinct observation times grows at most linearly
in their number. The uniform vertex count is not divided out on either side. -/
theorem stationarySum_sq_le (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (h : V → ℝ)
    (hc : ∀ k : ℕ, (∑ x, h x * ((P ^ k) *ᵥ h) x) ≤ ρ ^ k * ∑ x, h x ^ 2)
    (s : Finset ι) (τ : ι → ℕ) (hinj : Set.InjOn τ ↑s) (ht : ∀ i ∈ s, τ i ≤ n) :
    stationarySum P n (fun _ w ↦ (∑ i ∈ s, h (w (τ i))) ^ 2) ≤
      (s.card : ℝ) * ((1 + ρ) / (1 - ρ) * ∑ x, h x ^ 2) := by
  conv_lhs => simp only [sq, sum_mul_sum, stationarySum_sum]
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  have hsq : 0 ≤ ∑ x, h x ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (sum_pow_dist_le h₀ h₁ s τ hinj (τ i)) hsq)
  rw [sum_mul]
  refine sum_le_sum fun j hj ↦ ?_
  rw [stationarySum_mul hs hr h (ht i hi) (ht j hj)]
  exact hc _

-- The gap to the bound is a sum of squares weighted by the cost and its complement.
private theorem split_test_le (s : Finset ι) (u : ι → ℝ) (a d : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) :
    (s.card : ℝ) * (∑ i ∈ s, d * (2 * a * u i - a ^ 2)) ≤ (∑ i ∈ s, u i) ^ 2 := by
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_left_comm]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hd) (mul_le_of_le_one_left (sq_nonneg _) hd')
  nlinarith only [sq_nonneg ((∑ i ∈ s, u i) - (s.card : ℝ) * a)]

/-- Bound the sum of endpoint-weighted tests at all splits of a fixed length by a
single copy of the geometric variance bound, even for an empty family. -/
theorem stationarySum_split_test_le (hp : ∀ x y, 0 ≤ P x y) (hs : P.IsSymm)
    (hr : ∀ x, ∑ y, P x y = 1) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (h : V → ℝ)
    (hc : ∀ k : ℕ, (∑ x, h x * ((P ^ k) *ᵥ h) x) ≤ ρ ^ k * ∑ x, h x ^ 2)
    (s : Finset ι) (τ : ι → ℕ) (hinj : Set.InjOn τ ↑s) (ht : ∀ i ∈ s, τ i ≤ n)
    (D : V → V → ℝ) (hD : ∀ x y, 0 ≤ D x y ∧ D x y ≤ 1) (a : ℝ) :
    (∑ i ∈ s, stationarySum P n
      (fun x w ↦ D x (w n) * (2 * a * h (w (τ i)) - a ^ 2))) ≤
      (1 + ρ) / (1 - ρ) * ∑ x, h x ^ 2 := by
  by_cases hne : s.Nonempty
  · have hb : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hne)
    refine le_of_mul_le_mul_left (le_trans ?_ (stationarySum_sq_le hs hr h₀ h₁ h hc
      s τ hinj ht)) hb
    rw [← stationarySum_sum P n s
      (fun i x w ↦ D x (w n) * (2 * a * h (w (τ i)) - a ^ 2)), ← stationarySum_const_mul]
    exact stationarySum_mono hp n fun x w ↦
      split_test_le s (fun i ↦ h (w (τ i))) a _ (hD x (w n)).1 (hD x (w n)).2
  · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
    exact mul_nonneg (div_nonneg (add_nonneg zero_le_one h₀) (sub_nonneg.mpr h₁.le))
      (sum_nonneg fun _ _ ↦ sq_nonneg _)

end SpectralSoundness.Walk

end
