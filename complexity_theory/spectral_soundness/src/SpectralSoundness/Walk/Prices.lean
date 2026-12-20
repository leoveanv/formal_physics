/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Pricing a block of packet checks

Half the budget goes to the same number of checks at every site. The other half
uses the endpoints of two independent samples from a uniformly chosen origin.
Symmetry identifies the joint law with the square of the transition matrix divided
by the number of sites. Sorting the endpoints merges two orientations off the
diagonal, but leaves each loop alone. Zero entries carry no check.

* `PacketRow` and `rowPrice` specify the two families and their original prices.
* `sum_pairPrice_mul` integrates any symmetric statistic against the pair family.
  This lets deletion estimates use ordered endpoints without changing the costs.
* `sum_vertexPrice`, `sum_pairPrice` and `sum_rowPrice` give exact normalization.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {V : Type} [Fintype V] {Q : Matrix V V ℝ}

/-- The two-step kernel has nonnegative entries, including on the diagonal. -/
theorem square_apply_nonneg (hn : ∀ x y, 0 ≤ Q x y) (x y : V) :
    0 ≤ (Q * Q) x y := by
  rw [Matrix.mul_apply]
  exact sum_nonneg fun z _ ↦ mul_nonneg (hn x z) (hn z y)

/-- Reversing both steps preserves the transition probability. -/
theorem square_apply_symm (hs : ∀ x y, Q x y = Q y x) (x y : V) :
    (Q * Q) x y = (Q * Q) y x := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact sum_congr rfl fun z _ ↦ by rw [hs x z, hs z y, mul_comm]

/-- Summing over the final step leaves one unit of mass at each starting site. -/
theorem sum_square_apply (hr : ∀ x, ∑ y, Q x y = 1) (x : V) :
    ∑ y, (Q * Q) x y = 1 := by
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  simp only [← mul_sum, hr, mul_one]

variable [LinearOrder V] {J : ℕ}

/-- Each positive unordered endpoint pair has a unique sorted representative.
The weak inequality retains loops. -/
abbrev SupportedPair (Q : Matrix V V ℝ) :=
  {p : V × V // p.1 ≤ p.2 ∧ 0 < (Q * Q) p.1 p.2}

/-- The vertex family has one row per local index, including the symmetry index.
The pair family contains only checks that actually occur. -/
abbrev PacketRow (Q : Matrix V V ℝ) (J : ℕ) := (V × Fin J) ⊕ SupportedPair Q

/-- Original check weights. A loop represents one ordered pair and any other
pair represents two; deleting other checks never changes these weights. -/
@[expose] noncomputable def rowPrice (Q : Matrix V V ℝ) (J : ℕ) : PacketRow Q J → ℝ
  | .inl _ => 1 / (2 * Fintype.card V * J)
  | .inr p => (if p.1.1 = p.1.2 then 1 else 2) * (Q * Q) p.1.1 p.1.2 /
      (2 * Fintype.card V)

-- The doubled strict upper triangle and single diagonal integrate any symmetric function.
private lemma sum_upper (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    (∑ x, ∑ y, if x ≤ y then (if x = y then 1 else 2) * f x y else 0) =
      ∑ x, ∑ y, f x y := by
  let t (x y : V) := if x ≤ y then (if x = y then 1 else 2) * f x y else 0
  have ht (x y : V) : t x y + t y x = 2 * f x y := by
    rcases lt_trichotomy x y with h | rfl | h
    · simp only [t, h.le, h.ne, not_le.mpr h, ite_true, ite_false, add_zero]
    · simp only [t, le_refl, ite_true, one_mul, two_mul]
    · simp only [t, h.le, h.ne, not_le.mpr h, ite_true, ite_false, zero_add, hf y x]
  -- The transpose contributes the same sum, so each side occurs twice.
  have he := sum_congr (s₁ := univ) rfl fun x _ ↦
    sum_congr (s₁ := univ) rfl fun y _ ↦ ht x y
  simp only [sum_add_distrib, ← mul_sum] at he
  rw [sum_comm (f := fun x y ↦ t y x), ← two_mul] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he

-- Entries outside the positive support vanish, so sorting does not create dummy rows.
private lemma sum_supportedPair (hn : ∀ x y, 0 ≤ Q x y) (g : V × V → ℝ)
    (hg : ∀ x y, (Q * Q) x y = 0 → g (x, y) = 0) :
    ∑ p : SupportedPair Q, g p.val = ∑ x, ∑ y, if x ≤ y then g (x, y) else 0 := by
  let s := univ.filter fun p : V × V ↦ p.1 ≤ p.2 ∧ 0 < (Q * Q) p.1 p.2
  have h (p : V × V) : p ∈ s ↔ p.1 ≤ p.2 ∧ 0 < (Q * Q) p.1 p.2 := by
    simp only [s, mem_filter, mem_univ, true_and]
  rw [← sum_subtype s h g]
  unfold s
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  rcases (square_apply_nonneg hn x y).eq_or_lt with hz | hp
  · simp only [hg x y hz.symm, ite_self]
  · simp only [hp, and_true]

/-- The price-weighted sum of a symmetric statistic over actual pair rows is half
its expectation for the ordered two-step law. -/
theorem sum_pairPrice_mul (J : ℕ) (hn : ∀ x y, 0 ≤ Q x y) (hs : ∀ x y, Q x y = Q y x)
    (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x) :
    ∑ p : SupportedPair Q, rowPrice Q J (.inr p) * f p.1.1 p.1.2 =
      (∑ x, ∑ y, (Q * Q) x y * f x y) / (2 * Fintype.card V) := by
  let g (p : V × V) := (if p.1 = p.2 then 1 else 2) * ((Q * Q) p.1 p.2 * f p.1 p.2)
  have hg (x y : V) (hz : (Q * Q) x y = 0) : g (x, y) = 0 := by
    simp only [g, hz, zero_mul, mul_zero]
  simp only [rowPrice, div_mul_eq_mul_div, mul_assoc, ← sum_div]
  rw [sum_supportedPair hn g hg]
  apply congrArg (fun a : ℝ ↦ a / (2 * Fintype.card V))
  exact sum_upper (fun x y ↦ (Q * Q) x y * f x y)
    fun x y ↦ by rw [square_apply_symm hs x y, hf x y]

variable [Nonempty V]

/-- Every actual row has strictly positive price, because pairs with zero mass were
excluded from the index type. -/
theorem rowPrice_pos (hJ : 0 < J) (r : PacketRow Q J) : 0 < rowPrice Q J r := by
  have hV := Fintype.card_pos (α := V)
  cases r with
  | inl v => unfold rowPrice; positivity
  | inr p =>
    have hp := p.property.2
    simp only [rowPrice]
    split <;> positivity

/-- Uniform pricing splits half the budget over the vertex rows. -/
theorem sum_vertexPrice (Q : Matrix V V ℝ) (hJ : 0 < J) :
    ∑ v : V × Fin J, rowPrice Q J (.inl v) = 1 / 2 := by
  have hV := Fintype.card_ne_zero (α := V)
  simp only [rowPrice, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp

/-- All positive pairs, with loops counted once, use the other half. -/
theorem sum_pairPrice (J : ℕ) (hn : ∀ x y, 0 ≤ Q x y) (hs : ∀ x y, Q x y = Q y x)
    (hr : ∀ x, ∑ y, Q x y = 1) :
    ∑ p : SupportedPair Q, rowPrice Q J (.inr p) = 1 / 2 := by
  have hV := Fintype.card_ne_zero (α := V)
  have h := sum_pairPrice_mul J hn hs (fun _ _ ↦ 1) fun _ _ ↦ rfl
  simp only [mul_one, sum_square_apply hr, sum_const, card_univ, nsmul_eq_mul] at h
  rw [h]
  field_simp

/-- The prices of the original block form a probability distribution. -/
theorem sum_rowPrice (hJ : 0 < J) (hn : ∀ x y, 0 ≤ Q x y) (hs : ∀ x y, Q x y = Q y x)
    (hr : ∀ x, ∑ y, Q x y = 1) : ∑ r, rowPrice Q J r = 1 := by
  rw [Fintype.sum_sum_type, sum_vertexPrice Q hJ, sum_pairPrice J hn hs hr]
  exact add_halves 1

end SpectralSoundness.Walk

end
