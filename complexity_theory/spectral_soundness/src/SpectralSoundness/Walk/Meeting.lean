/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Components
import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A common surviving site for a light row

A row of at most `k` light wires loses at most `1 / (4 d)` of any measure dominated by
all its endpoint laws. A common submeasure of mass at least `1 / (2 d)` therefore places
positive mass on a site inside every selected component. The component choices depend
only on the walk and the deletions, even when a wire occurs in several rows.

* `exists_common_site` proves this union bound without any walk representation.
* `meetingMeasure` sends the first step of each wire to one common vertex and then
  takes between one and `G - 1` more steps. The first step may be a loop.
* `meetingMeasure_le` and `le_meetingMeasure_mass` prove domination and the mass bound.
* `exists_common_site_of_walk` applies both calculations to the averaged walk.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]
variable {k d G : ℕ} {P Q : Matrix V V ℝ} {D : V → V → Prop} {marked : V → Prop}

-- If the intersection carries no positive mass, every positive atom is charged to
-- at least one complement. Repeated charges only increase the upper bound.
private theorem exists_mem_all_of_sum_compl_lt (s : Finset V) (C : V → Finset V)
    {ν : V → ℝ} (hν : ∀ w, 0 ≤ ν w)
    (hlt : (∑ x ∈ s, ∑ w ∈ (C x)ᶜ, ν w) < ∑ w, ν w) :
    ∃ w, 0 < ν w ∧ ∀ x ∈ s, w ∈ C x := by
  by_contra! h
  apply hlt.not_ge
  simp_rw [← sum_ite_mem_eq (C _)ᶜ]
  rw [sum_comm]
  apply sum_le_sum
  intro w _
  have hn : ∀ x ∈ s, 0 ≤ if w ∈ (C x)ᶜ then ν w else 0 := by
    intro x _
    split
    · exact hν w
    · exact le_rfl
  rcases (hν w).eq_or_lt with hw | hw
  · exact hw.symm.le.trans (sum_nonneg hn)
  obtain ⟨x, hx, hwx⟩ := h w hw
  exact (ite_eq_left (mem_compl.mpr hwx)).symm.le.trans (single_le_sum hn hx)

-- Each light wire loses at most its own damage probability under a dominated law.
private theorem sum_compl_largestComponent_le [DecidableRel D]
    (hD : ∀ u v, D u v → D v u) (hmark : ∀ u v, marked u → D u v)
    (hQ : ∀ u v, 0 ≤ Q u v) (hrow : ∀ u, ∑ v, Q u v = 1)
    {ν : V → ℝ} {x : V} (hdom : ∀ w, ν w ≤ Q x w) :
    ∑ w ∈ (largestComponent Q D marked x)ᶜ, ν w ≤
      ∑ y, ∑ z, Q x y * Q x z * (if D y z then 1 else 0) := by
  refine (sum_le_sum fun w _ ↦ hdom w).trans ?_
  have htotal := sum_add_sum_compl (largestComponent Q D marked x) (Q x)
  rw [hrow] at htotal
  linarith only [htotal, one_sub_damage_le_largestComponent_mass hD hmark hQ hrow x]

-- The factor two of slack leaves a strict inequality even at the light threshold.
private theorem total_loss_lt {n : ℕ} (hn : n ≤ k) (hk : 0 < k) (hd : 0 < d) :
    (n : ℝ) * (1 / (4 * k * d : ℝ)) < 1 / (2 * d : ℝ) := by
  calc
    _ ≤ (k : ℝ) * (1 / (4 * k * d : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ < _ := by field_simp; norm_num

/-- A site of positive common submeasure lies in each required component.
For the empty row the component condition is vacuous and gives no survival claim. -/
theorem exists_common_site [DecidableRel D] (hD : ∀ u v, D u v → D v u)
    (hmark : ∀ u v, marked u → D u v) (hQ : ∀ u v, 0 ≤ Q u v)
    (hrow : ∀ u, ∑ v, Q u v = 1) (hk : 0 < k) (hd : 0 < d)
    {s : Finset V} (hsize : s.card ≤ k)
    (hlight : ∀ x ∈ s, (∑ y, ∑ z, Q x y * Q x z * (if D y z then 1 else 0)) ≤
      1 / (4 * k * d : ℝ))
    {ν : V → ℝ} (hν : ∀ w, 0 ≤ ν w) (hmass : 1 / (2 * d : ℝ) ≤ ∑ w, ν w)
    (hdom : ∀ x ∈ s, ∀ w, ν w ≤ Q x w) :
    ∃ w, 0 < ν w ∧ ∀ x ∈ s, w ∈ largestComponent Q D marked x := by
  apply exists_mem_all_of_sum_compl_lt s _ hν
  calc
    _ ≤ ∑ _x ∈ s, 1 / (4 * k * d : ℝ) :=
      sum_le_sum fun x hx ↦ (sum_compl_largestComponent_le hD hmark hQ hrow
        (hdom x hx)).trans (hlight x hx)
    _ = (s.card : ℝ) * (1 / (4 * k * d : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ < _ := (total_loss_lt hsize hk hd).trans_le hmass

/-- The submeasure obtained by reserving probability `1 / d` for the first step to
`y`. The remaining positive lengths still carry the original normalization by `G`. -/
@[expose] noncomputable def meetingMeasure (P : Matrix V V ℝ) (d G : ℕ) (y w : V) : ℝ :=
  (d * G : ℝ)⁻¹ * ∑ i ∈ range (G - 1), (P ^ (i + 1)) y w

-- Row stochasticity is closed under products, including the empty product.
private theorem pow_stochastic (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (n : ℕ) : P ^ n ∈ Matrix.rowStochastic ℝ V :=
  pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr ⟨hP, hrow⟩) n

-- Counting walk lengths commutes with summing over terminal sites.
private theorem sum_walk_lengths (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (n : ℕ) (y : V) : (∑ w, ∑ i ∈ range n, (P ^ (i + 1)) y w) = (n : ℝ) := by
  rw [sum_comm]
  simp only [Matrix.sum_row_of_mem_rowStochastic (pow_stochastic hP hrow _), sum_const,
    card_range, nsmul_eq_mul, mul_one]

/-- Every atom of the common measure is nonnegative. -/
theorem meetingMeasure_nonneg (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (d G : ℕ) (y w : V) : 0 ≤ meetingMeasure P d G y w :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ ↦
    Matrix.nonneg_of_mem_rowStochastic (pow_stochastic hP hrow (i + 1)))

/-- The `G - 1` available continuation lengths retain at least half the original
length mass for every `G ≥ 2`. -/
theorem le_meetingMeasure_mass (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (hd : 0 < d) (hG : 2 ≤ G) (y : V) :
    1 / (2 * d : ℝ) ≤ ∑ w, meetingMeasure P d G y w := by
  simp only [meetingMeasure, ← mul_sum, sum_walk_lengths hP hrow]
  have hG' : (2 : ℝ) ≤ G := by exact_mod_cast hG
  have hpos : 0 < G := by omega
  rw [Nat.cast_sub (by omega : 1 ≤ G), Nat.cast_one]
  field_simp
  linarith only [hG']

-- In the matrix product it suffices to retain the summand with intermediate site y.
private theorem first_step_le (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    {x y : V} (hedge : 1 / (d : ℝ) ≤ P x y) (n : ℕ) (w : V) :
    1 / (d : ℝ) * (P ^ n) y w ≤ (P ^ (n + 1)) x w := by
  have hn := (Matrix.mem_rowStochastic_iff_sum.mp (pow_stochastic hP hrow n)).1
  rw [pow_succ', Matrix.mul_apply]
  exact (mul_le_mul_of_nonneg_right hedge (hn y w)).trans
    (single_le_sum (fun z _ ↦ mul_nonneg (hP x z) (hn z w)) (mem_univ y))

/-- A first step to the designated vertex, possibly a loop, dominates the same measure
for every source. This estimate does not need symmetry or any damage information. -/
theorem meetingMeasure_le (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (hG : 2 ≤ G) (hQ : Q = (G : ℝ)⁻¹ • ∑ i ∈ range G, P ^ (i + 1))
    {x y : V} (hedge : 1 / (d : ℝ) ≤ P x y) (w : V) : meetingMeasure P d G y w ≤ Q x w := by
  rw [hQ, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, meetingMeasure, mul_inv_rev,
    mul_assoc, ← one_div (d : ℝ), mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hshift := sum_range_succ' (fun i ↦ (P ^ (i + 1)) x w) (G - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ G), zero_add, pow_one] at hshift
  rw [hshift]
  exact (sum_le_sum fun i _ ↦ first_step_le hP hrow hedge (i + 1) w).trans
    (le_add_of_nonneg_right (hP x w))

-- The same row-sum calculation normalizes the entire endpoint law.
private theorem averaged_rows (hP : ∀ u v, 0 ≤ P u v) (hrow : ∀ u, ∑ v, P u v = 1)
    (hG : 2 ≤ G) (hQ : Q = (G : ℝ)⁻¹ • ∑ i ∈ range G, P ^ (i + 1)) :
    (∀ u v, 0 ≤ Q u v) ∧ (∀ u, ∑ v, Q u v = 1) := by
  have hpos : 0 < G := by omega
  simp only [hQ, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  constructor
  · exact fun _ _ ↦ mul_nonneg (by positivity) (sum_nonneg fun i _ ↦
      Matrix.nonneg_of_mem_rowStochastic (pow_stochastic hP hrow (i + 1)))
  · intro u
    rw [← mul_sum, sum_walk_lengths hP hrow, inv_mul_cancel₀ (by positivity)]

/-- For the averaged walk, first edges from the row to a common vertex suffice: the
common law and the component mass bounds are constructed, not assumed. -/
theorem exists_common_site_of_walk [DecidableRel D] (hD : ∀ u v, D u v → D v u)
    (hmark : ∀ u v, marked u → D u v) (hP : ∀ u v, 0 ≤ P u v)
    (hrow : ∀ u, ∑ v, P u v = 1) (hk : 0 < k) (hd : 0 < d) (hG : 2 ≤ G)
    (hQ : Q = (G : ℝ)⁻¹ • ∑ i ∈ range G, P ^ (i + 1))
    {s : Finset V} (hsize : s.card ≤ k)
    (hlight : ∀ x ∈ s, (∑ y, ∑ z, Q x y * Q x z * (if D y z then 1 else 0)) ≤
      1 / (4 * k * d : ℝ))
    {y : V} (hedge : ∀ x ∈ s, 1 / (d : ℝ) ≤ P x y) :
    ∃ w, ∀ x ∈ s, w ∈ largestComponent Q D marked x := by
  obtain ⟨hn, hs⟩ := averaged_rows hP hrow hG hQ
  obtain ⟨w, _, hw⟩ := exists_common_site hD hmark hn hs hk hd hsize hlight
    (meetingMeasure_nonneg hP hrow d G y) (le_meetingMeasure_mass hP hrow hd hG y)
    (fun x hx ↦ meetingMeasure_le hP hrow hG hQ (hedge x hx))
  exact ⟨w, hw⟩

end SpectralSoundness.Walk

end
