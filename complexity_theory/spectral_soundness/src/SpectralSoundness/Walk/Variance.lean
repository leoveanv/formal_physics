/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Split
import SpectralSoundness.Walk.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variance of the cost of two Cesàro endpoints

Choose two independent lengths from one through `G` and reverse the first segment.
For fixed total length every possible split now observes the same stationary walk.
The second moment of the sum over splits is linear in their number. Completing a
square against the common endpoint cost cancels that number, leaving at most
`2 * G` contributions for the original `G ^ 2` choices.

* `cesaro_variance_le` tests the resulting inequality with the centered damage itself.
  Its mean and variance both divide by the entire vertex count. By `cesaro_mean_eq`,
  the mean is also the endpoint cost under the square of the averaged kernel.
-/

public section

open Finset Matrix

namespace SpectralSoundness.Walk

variable {V : Type} [Fintype V]

-- The constant part of the damage is orthogonal to its centered part.
private theorem centered_test_sum (f : V → ℝ) (q a : ℝ) (hz : (∑ x, (f x - q)) = 0) :
    (∑ x, f x * (2 * a * (f x - q) - a ^ 2)) =
      2 * a * (∑ x, (f x - q) ^ 2) - a ^ 2 * ∑ x, f x := by
  calc
    _ = ∑ x, (2 * a * (f x - q) ^ 2 - a ^ 2 * f x + (2 * a * q) * (f x - q)) :=
      sum_congr rfl fun x _ ↦ by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, hz, mul_zero,
        add_zero]

-- Choose the scale so half of the linear term pays exactly for the moment estimate.
-- The only factors cancelled are positive even when the mean or the variance vanishes.
private theorem test_implies_variance {g C S F : ℝ} (hg : 0 < g) (hC : 0 < C)
    (ht : ∀ a : ℝ, g ^ 2 * (2 * a * S - a ^ 2 * F) ≤ 2 * g * (C * S)) :
    S ≤ 2 * C / g * F := by
  let a := 2 * C / g
  have ha : 0 < a := div_pos (mul_pos zero_lt_two hC) hg
  have heq : g ^ 2 * a = 2 * g * C := by
    rw [sq, mul_assoc, mul_div_cancel₀ _ hg.ne']
    ring
  have hb : g ^ 2 * (2 * a * S - a ^ 2 * F) ≤ g ^ 2 * a * S := by
    rw [heq, mul_assoc (2 * g)]
    exact ht a
  change S ≤ a * F
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hg 2) ha)
  linarith only [hb]

variable [DecidableEq V] {P : Matrix V V ℝ} {G : ℕ} {ρ : ℝ}

-- Group the square of length choices by the sum of the two zero-based indices.
-- In one fiber, knowing the first index determines the second.
private theorem sum_split_test_le (hp : ∀ x y, 0 ≤ P x y) (hs : P.IsSymm)
    (hr : ∀ x, ∑ y, P x y = 1) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (hG : 0 < G)
    (h : V → ℝ)
    (hc : ∀ k : ℕ, (∑ x, h x * ((P ^ k) *ᵥ h) x) ≤ ρ ^ k * ∑ x, h x ^ 2)
    (D : V → V → ℝ) (hD : ∀ x y, 0 ≤ D x y ∧ D x y ≤ 1) (a : ℝ) :
    (G : ℝ) ^ 2 * (∑ x, pairDamage (cesaro P G) D x * (2 * a * h x - a ^ 2)) ≤
      2 * G * ((1 + ρ) / (1 - ρ) * ∑ x, h x ^ 2) := by
  let pairs := range G ×ˢ range G
  let total (p : ℕ × ℕ) := p.1 + p.2
  have hmap : ∀ p ∈ pairs, total p ∈ range (2 * G) := by
    intro p hpairs
    simp only [pairs, mem_product, mem_range] at hpairs
    rw [mem_range]
    unfold total
    omega
  rw [← sum_stationarySum_split hs hr hG D (fun x ↦ 2 * a * h x - a ^ 2),
    ← sum_fiberwise_of_maps_to hmap]
  have count (b : ℝ) : 2 * (G : ℝ) * b = ∑ _m ∈ range (2 * G), b := by
    rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_mul, Nat.cast_ofNat]
  rw [count]
  refine sum_le_sum fun m _ ↦ ?_
  let s := pairs.filter fun p ↦ total p = m
  have hlen (p) (hp : p ∈ s) : p.1 + 1 + (p.2 + 1) = m + 2 := by
    have heq := (mem_filter.mp hp).2
    unfold total at heq
    omega
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + 1) ↑s := by
    intro p h₁ q h₂ heq
    have h₃ := hlen p h₁
    have h₄ := hlen q h₂
    dsimp only at heq
    exact Prod.ext (by omega) (by omega)
  have ht (p) (hp : p ∈ s) : p.1 + 1 ≤ m + 2 := by
    rw [← hlen p hp]
    exact Nat.le_add_right _ _
  refine le_trans (le_of_eq ?_)
    (stationarySum_split_test_le hp hs hr h₀ h₁ h hc s _ hinj ht D hD a)
  refine sum_congr rfl fun p hp ↦ ?_
  rw [hlen p hp]

/-- Uniform variance bound for the damage seen by two independent Cesàro endpoints.
The decay bound is required for every lag and every centered function.
The endpoint cost need not be symmetric. -/
theorem cesaro_variance_le [Nonempty V] (hp : ∀ x y, 0 ≤ P x y) (hs : P.IsSymm)
    (hr : ∀ x, ∑ y, P x y = 1) (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hc : ∀ h : V → ℝ, (∑ x, h x) = 0 → ∀ i : ℕ,
      (∑ x, h x * ((P ^ i) *ᵥ h) x) ≤ ρ ^ i * ∑ x, h x ^ 2)
    (hG : 0 < G) (D : V → V → ℝ) (hD : ∀ y z, 0 ≤ D y z ∧ D y z ≤ 1) :
    let f := pairDamage (cesaro P G) D
    let q := (∑ x, f x) / Fintype.card V
    (∑ x, (f x - q) ^ 2) / Fintype.card V ≤ 2 * (1 + ρ) / (1 - ρ) * q / G := by
  intro f q
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hz : (∑ x, (f x - q)) = 0 := by
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hN.ne', sub_self]
  have hC := div_pos (add_pos_of_pos_of_nonneg zero_lt_one h₀) (sub_pos.mpr h₁)
  have hg : 0 < (G : ℝ) := Nat.cast_pos.mpr hG
  have bound : (∑ x, (f x - q) ^ 2) ≤ 2 * ((1 + ρ) / (1 - ρ)) / G * ∑ x, f x := by
    apply test_implies_variance hg hC
    intro a
    rw [← centered_test_sum f q a hz]
    exact sum_split_test_le hp hs hr h₀ h₁ hG _ (hc _ hz) D hD a
  refine (div_le_div_of_nonneg_right bound hN.le).trans_eq ?_
  rw [mul_div_assoc (2 : ℝ) (1 + ρ), div_mul_eq_mul_div, div_right_comm, mul_div_assoc]

end SpectralSoundness.Walk

end
