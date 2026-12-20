/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Multiplicity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Damage from deleting packet checks

A deleted local check marks its vertex. An ordered endpoint pair is damaged if its
unordered check was deleted or either endpoint was marked. No price is transferred
from deleted to surviving rows.

* `damageIndicator` is symmetric, even on the diagonal and outside the support.
* `mean_damage_eq` identifies the mean over common origins with `damageMass`,
  the probability of damage under the ordered two-step law.
* `damageMass_le` charges a deleted pair twice its price. Each of the two uniform
  endpoint marginals charges a marked vertex at most `2 * J` times its deleted price.
  The estimate therefore applies before any state or decoding choices are made.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {V : Type} [Fintype V] [LinearOrder V] {Q : Matrix V V ℝ} {J : ℕ}

/-- The deletion budget uses exactly the original prices, without renormalization. -/
@[expose] noncomputable def deletedWeight (D : Finset (PacketRow Q J)) : ℝ :=
  ∑ r ∈ D, rowPrice Q J r

/-- Losing any local row, including a symmetry check, marks the vertex. -/
@[expose] def marked (D : Finset (PacketRow Q J)) (y : V) : Prop :=
  ∃ j : Fin J, Sum.inl (y, j) ∈ D

/-- Sorting looks up the single unordered check. A zero-mass pair has no such row. -/
@[expose] def pair_deleted (D : Finset (PacketRow Q J)) (y z : V) : Prop :=
  ∃ p : SupportedPair Q, Sum.inr p ∈ D ∧ p.val = (min y z, max y z)

/-- Damage also propagates to all pairs incident to a marked vertex. -/
@[expose] def damaged (D : Finset (PacketRow Q J)) (y z : V) : Prop :=
  pair_deleted D y z ∨ marked D y ∨ marked D z

open Classical in
/-- The numerical indicator needed when sampling two independent endpoints. -/
@[expose] noncomputable def damageIndicator (D : Finset (PacketRow Q J)) (y z : V) : ℝ :=
  if damaged D y z then 1 else 0

/-- Total probability of damage, with the original ordered endpoint law. -/
@[expose] noncomputable def damageMass (D : Finset (PacketRow Q J)) : ℝ :=
  (∑ y, ∑ z, (Q * Q) y z * damageIndicator D y z) / Fintype.card V

variable (D : Finset (PacketRow Q J))

/-- On a supported representative, the sorted lookup is actual row membership. -/
theorem pair_deleted_iff (p : SupportedPair Q) :
    pair_deleted D p.1.1 p.1.2 ↔ Sum.inr p ∈ D := by
  unfold pair_deleted
  rw [min_eq_left p.property.1, max_eq_right p.property.1, Prod.mk.eta]
  exact ⟨fun ⟨q, hq, he⟩ ↦ (Subtype.ext he : q = p) ▸ hq, fun hp ↦ ⟨p, hp, rfl⟩⟩

/-- The two orientations query the same pair row. -/
theorem pair_deleted_comm (y z : V) : pair_deleted D y z ↔ pair_deleted D z y := by
  unfold pair_deleted
  rw [min_comm, max_comm]

/-- Reversing the endpoint order does not affect damage. -/
theorem damaged_comm (y z : V) : damaged D y z ↔ damaged D z y := by
  exact or_congr (pair_deleted_comm D y z) or_comm

/-- The indicator is a symmetric statistic of the ordered endpoints. -/
theorem damageIndicator_comm (y z : V) : damageIndicator D y z = damageIndicator D z y := by
  classical
  simp only [damageIndicator, damaged_comm D y z]

/-- Damage is binary; simultaneous causes are not counted multiple times. -/
theorem damageIndicator_eq_zero_or_one (y z : V) :
    damageIndicator D y z = 0 ∨ damageIndicator D y z = 1 := by
  unfold damageIndicator
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Averaging two independent draws from a uniformly chosen origin gives exactly
ordered damage mass. Symmetry reverses the first step through that origin. -/
theorem mean_damage_eq (hs : ∀ x y, Q x y = Q y x) :
    (∑ x, ∑ y, ∑ z, Q x y * Q x z * damageIndicator D y z) / Fintype.card V =
      damageMass D := by
  unfold damageMass
  rw [sum_comm]
  apply congrArg (fun t : ℝ ↦ t / Fintype.card V)
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun x _ ↦ by rw [hs x y]

-- Keep the two kinds of deleted prices separate until they have each been charged.
private lemma deleted_split :
    (∑ v : V × Fin J, if Sum.inl v ∈ D then rowPrice Q J (.inl v) else 0) +
      (∑ p : SupportedPair Q, if Sum.inr p ∈ D then rowPrice Q J (.inr p) else 0) =
        deletedWeight D := by
  rw [← Fintype.sum_sum_type (fun r : PacketRow Q J ↦ if r ∈ D then rowPrice Q J r else 0),
    sum_ite_mem, univ_inter]
  rfl

variable [Nonempty V]

-- Each deleted price is nonnegative, so discarding either family gives a lower bound.
private lemma deleted_price_nonneg (hJ : 0 < J) (r : PacketRow Q J) :
    0 ≤ if r ∈ D then rowPrice Q J r else 0 := by
  split
  · exact (rowPrice_pos hJ r).le
  · exact le_rfl

-- A pair row carries half the total probability of its orientations, also for loops.
open Classical in
private lemma pair_deleted_mass_le (hJ : 0 < J) (hn : ∀ x y, 0 ≤ Q x y)
    (hs : ∀ x y, Q x y = Q y x) :
    (∑ y, ∑ z, (Q * Q) y z * (if pair_deleted D y z then 1 else 0)) / Fintype.card V ≤
      2 * deletedWeight D := by
  let f (y z : V) : ℝ := if pair_deleted D y z then 1 else 0
  have hf (y z : V) : f y z = f z y := by simp only [f, pair_deleted_comm D y z]
  have h : ∑ p : SupportedPair Q, rowPrice Q J (.inr p) * f p.1.1 p.1.2 ≤
      deletedWeight D := by
    simp only [f, pair_deleted_iff, mul_ite, mul_one, mul_zero]
    rw [← deleted_split]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ deleted_price_nonneg D hJ _)
  rw [sum_pairPrice_mul J hn hs f hf, div_mul_eq_div_div_swap] at h
  rw [mul_comm (2 : ℝ)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h

-- One deleted witness suffices for a marked vertex, even if several rows were lost.
open Classical in
private lemma marked_price_le (hJ : 0 < J) (y : V) :
    (if marked D y then 1 else 0) / (2 * Fintype.card V * (J : ℝ)) ≤
      ∑ j : Fin J, if Sum.inl (y, j) ∈ D then rowPrice Q J (.inl (y, j)) else 0 := by
  have hn (j : Fin J) (_ : j ∈ univ) := deleted_price_nonneg D hJ (.inl (y, j))
  split
  · rename_i h
    obtain ⟨j, hj⟩ := h
    have hle := single_le_sum hn (mem_univ j)
    rw [ite_eq_left hj] at hle
    exact hle
  · rw [zero_div]
    exact sum_nonneg hn

-- Uniform endpoint mass differs from the cost of one vertex witness by exactly 2J.
open Classical in
private lemma marked_mass_le (hJ : 0 < J) :
    (∑ y, if marked D y then (1 : ℝ) else 0) / Fintype.card V ≤
      2 * J * deletedWeight D := by
  have h : (∑ y, if marked D y then (1 : ℝ) else 0) / (2 * Fintype.card V * J) ≤
      deletedWeight D := by
    rw [sum_div, ← deleted_split, Fintype.sum_prod_type]
    exact (sum_le_sum fun y _ ↦ marked_price_le D hJ y).trans
      (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ deleted_price_nonneg D hJ _))
  rw [div_mul_eq_div_div, div_mul_eq_div_div_swap] at h
  have h' := (div_le_iff₀ (Nat.cast_pos.mpr hJ : (0 : ℝ) < J)).mp h
  exact ((div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h').trans_eq (by ring)

-- Only this union bound can overcount a pair with several different causes of damage.
omit [Nonempty V] in
open Classical in
private lemma damageIndicator_le (y z : V) :
    damageIndicator D y z ≤ (if pair_deleted D y z then 1 else 0) +
      (if marked D y then 1 else 0) + (if marked D z then 1 else 0) := by
  by_cases hp : pair_deleted D y z <;> by_cases hy : marked D y <;>
    by_cases hz : marked D z <;> norm_num [damageIndicator, damaged, hp, hy, hz]

/-- Under the ordered law the mass of damaged pairs is at most `2 + 4 * J` times
the deleted weight. Neither an integrality hypothesis nor a spectral gap is needed. -/
theorem damageMass_le (hJ : 0 < J) (hn : ∀ x y, 0 ≤ Q x y)
    (hs : ∀ x y, Q x y = Q y x) (hr : ∀ x, ∑ y, Q x y = 1) :
    damageMass D ≤ (2 + 4 * J) * deletedWeight D := by
  classical
  let a (y z : V) : ℝ := if pair_deleted D y z then 1 else 0
  let b (y : V) : ℝ := if marked D y then 1 else 0
  -- Both marginals are uniform; the second uses symmetry to become a row sum.
  have hfst : ∑ y, ∑ z, (Q * Q) y z * b y = ∑ y, b y := by
    simp only [← sum_mul, sum_square_apply hr, one_mul]
  have hsnd : ∑ y, ∑ z, (Q * Q) y z * b z = ∑ z, b z := by
    rw [sum_comm]
    refine sum_congr rfl fun z _ ↦ ?_
    simp only [fun y ↦ square_apply_symm hs y z, ← sum_mul, sum_square_apply hr, one_mul]
  have hu : damageMass D ≤
      (∑ y, ∑ z, (Q * Q) y z * (a y z + b y + b z)) / Fintype.card V := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun y _ ↦ sum_le_sum fun z _ ↦ ?_)
      (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_left (damageIndicator_le D y z) (square_apply_nonneg hn y z)
  simp only [mul_add, sum_add_distrib, hfst, hsnd, add_div] at hu
  have hm := marked_mass_le D hJ
  exact hu.trans ((add_le_add (add_le_add (pair_deleted_mass_le D hJ hn hs) hm) hm).trans_eq
    (by ring))

end SpectralSoundness.Walk

end
