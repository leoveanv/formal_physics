/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erasure from a common affine seed

A wire requests one packet in each of 2G − 1 roles. The surviving sets are fixed before
averaging over seeds. Recording one requested label and the second seed coordinate is
reversible. Recording two requested labels is also reversible when the slopes differ.
Thus functions of labels requested at distinct slopes have factorizing averages.

For the missing indicators, the mean is the sum of the missing fractions and the centered
second moment is the sum of the Bernoulli variances. Both are at most (2G − 1)f. Failure
means at least G misses, hence a deviation of at least G / 2 when f ≤ 1 / 4. Averaging the
pointwise squared deviation bound gives the failure fraction used in the deletion estimate.

* `affine_erasure` bounds this fraction by 8f / G without comparing different wires.
-/

public section

namespace SpectralSoundness.Proofs

open scoped BigOperators

section Coordinates

variable {F : Type*} [Field F]

-- In a single role, keeping the register coordinate lets us undo the label shift.
private theorem affine_coordinates_bijective (z : F) :
    Function.Bijective (fun p : F × F ↦ (p.1 + z * p.2, p.2)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.1 - z * p.2, p.2), ?_, ?_⟩
  · intro p
    simp only [add_sub_cancel_right]
  · intro p
    simp only [sub_add_cancel]

-- The slopes differ, so subtracting labels recovers the register even if the labels agree.
private theorem affine_pair_bijective {z w : F} (hne : z ≠ w) :
    Function.Bijective (fun p : F × F ↦ (p.1 + z * p.2, p.1 + w * p.2)) := by
  have hd := sub_ne_zero.mpr hne
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦
    let b := (p.1 - p.2) / (z - w)
    (p.1 - z * b, b), ?_, ?_⟩
  · intro p
    simp only [add_sub_add_left_eq_sub, ← sub_mul, mul_div_cancel_left₀ _ hd,
      add_sub_cancel_right]
  · rintro ⟨u, v⟩
    let b := (u - v) / (z - w)
    change (u - z * b + z * b, u - z * b + w * b) = (u, v)
    have hb : (z - w) * b = u - v := mul_div_cancel₀ _ hd
    rw [sub_add_cancel, sub_add, ← sub_mul, hb, sub_sub_cancel]

variable [Fintype F]

-- A single label is uniform, regardless of the slope.
private theorem expect_affine (z : F) (g : F → ℝ) :
    (𝔼 p : F × F, g (p.1 + z * p.2)) = 𝔼 u, g u := by
  calc
    _ = 𝔼 p : F × F, g p.1 :=
      Fintype.expect_bijective _ (affine_coordinates_bijective z) _ _ (fun _ ↦ rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp only [Fintype.expect_const]

-- Factorization for arbitrary tests on the labels, not just for equal surviving sets.
private theorem expect_affine_mul {z w : F} (hne : z ≠ w) (g h : F → ℝ) :
    (𝔼 p : F × F, g (p.1 + z * p.2) * h (p.1 + w * p.2)) =
      (𝔼 p : F × F, g (p.1 + z * p.2)) * 𝔼 p : F × F, h (p.1 + w * p.2) := by
  calc
    _ = 𝔼 p : F × F, g p.1 * h p.2 :=
      Fintype.expect_bijective _ (affine_pair_bijective hne) _ _ (fun _ ↦ rfl)
    _ = _ := by
      rw [expect_affine z g, expect_affine w h, Fintype.expect_mul_expect]
      exact Finset.expect_product Finset.univ Finset.univ (fun p : F × F ↦ g p.1 * h p.2)

-- Counting the complement avoids any divisibility constraint on the allowed loss.
private theorem expect_missing [DecidableEq F] (z : F) (s : Finset F) :
    (𝔼 p : F × F, if p.1 + z * p.2 ∉ s then (1 : ℝ) else 0) =
      1 - s.card / (Fintype.card F : ℝ) := by
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ s)
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ] at hc
  rw [expect_affine z (fun u ↦ if u ∉ s then (1 : ℝ) else 0),
    Fintype.expect_eq_sum_div_card, Finset.sum_boole, eq_sub_iff_add_eq, ← add_div,
    ← Nat.cast_add, add_comm, hc, div_self (by positivity)]

end Coordinates

section Moments

variable {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι]

-- Centering subtracts the product of means from the mixed moment.
private theorem expect_centered_mul (X Y : Ω → ℝ) :
    (𝔼 p, (X p - 𝔼 q, X q) * (Y p - 𝔼 q, Y q)) =
      (𝔼 p, X p * Y p) - (𝔼 p, X p) * 𝔼 p, Y p := by
  simp only [mul_sub, sub_mul, Finset.expect_sub_distrib, ← Finset.expect_mul,
    ← Finset.mul_expect, Fintype.expect_const]
  ring

-- After interchanging the finite sums, each row of the Gram matrix has only its diagonal.
omit [Nonempty Ω] in
private theorem expect_sq_sum (X : ι → Ω → ℝ)
    (horth : ∀ i j, i ≠ j → (𝔼 p, X i p * X j p) = 0) :
    (𝔼 p, (∑ i, X i p) ^ 2) = ∑ i, 𝔼 p, X i p * X i p := by
  classical
  simp only [sq, Fintype.sum_mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
  exact fun j _ hji ↦ horth i j hji.symm

-- For pairwise independent indicators the diagonal entries are Bernoulli variances.
private theorem variance_sum (X : ι → Ω → ℝ)
    (hsq : ∀ i p, X i p * X i p = X i p)
    (hpair : ∀ i j, i ≠ j → (𝔼 p, X i p * X j p) = (𝔼 p, X i p) * 𝔼 p, X j p) :
    (𝔼 p, ((∑ i, X i p) - 𝔼 q, ∑ i, X i q) ^ 2) =
      ∑ i, (𝔼 p, X i p) * (1 - 𝔼 p, X i p) := by
  rw [Finset.expect_sum_comm]
  simp only [← Finset.sum_sub_distrib]
  rw [expect_sq_sum (fun i p ↦ X i p - 𝔼 q, X i q) ?_]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [expect_centered_mul]
    simp only [hsq, mul_sub, mul_one]
  · intro i j hij
    rw [expect_centered_mul, hpair i j hij, sub_self]

-- Linearity gives the mean bound. The variance is no larger, term by term.
private theorem moments_le (X : ι → Ω → ℝ) (f : ℝ)
    (hloss : ∀ i, (𝔼 p, X i p) ≤ f)
    (hsq : ∀ i p, X i p * X i p = X i p)
    (hpair : ∀ i j, i ≠ j → (𝔼 p, X i p * X j p) = (𝔼 p, X i p) * 𝔼 p, X j p) :
    (𝔼 p, ∑ i, X i p) ≤ Fintype.card ι * f ∧
      (𝔼 p, ((∑ i, X i p) - 𝔼 q, ∑ i, X i q) ^ 2) ≤ Fintype.card ι * f := by
  have hmean : (𝔼 p, ∑ i, X i p) ≤ Fintype.card ι * f := by
    rw [Finset.expect_sum_comm]
    calc
      _ ≤ ∑ _i : ι, f := Finset.sum_le_sum fun i _ ↦ hloss i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨hmean, le_trans ?_ hmean⟩
  rw [variance_sum X hsq hpair, Finset.expect_sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [mul_sub, mul_one]
  exact sub_le_self _ (mul_self_nonneg _)

end Moments

-- Chebyshev on the actual seed space: charge a square of radius G / 2 for each failure.
private theorem failure_fraction_le {Ω : Type*} [Fintype Ω] (m available : Ω → ℕ)
    {G : ℕ} (hG : 2 ≤ G) {f : ℝ} (hsmall : f ≤ 1 / 4)
    (hcount : ∀ p, available p + m p = 2 * G - 1)
    (hmean : (𝔼 p, (m p : ℝ)) ≤ 2 * G * f)
    (hvar : (𝔼 p, ((m p : ℝ) - 𝔼 q, (m q : ℝ)) ^ 2) ≤ 2 * G * f) :
    ((Finset.univ.filter fun p ↦ G ≤ m p).card : ℝ) / Fintype.card Ω ≤ 8 * f / G := by
  have hg : 0 < (G : ℝ) := by exact_mod_cast (show 0 < G by omega)
  let μ := 𝔼 q, (m q : ℝ)
  have hμ : μ ≤ G / 2 := by
    calc
      _ ≤ 2 * G * f := hmean
      _ ≤ 2 * G * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = _ := by ring
  -- The decoder uses a strict threshold on survivors, but misses use a weak threshold.
  have hthreshold (p) : available p < G ↔ G ≤ m p := by
    have := hcount p
    omega
  have htail : (𝔼 p, if available p < G then (1 : ℝ) else 0) * ((G : ℝ) / 2) ^ 2 ≤
      𝔼 p, ((m p : ℝ) - μ) ^ 2 := by
    rw [Finset.expect_mul]
    refine Finset.expect_le_expect fun p _ ↦ ?_
    split
    next h =>
      rw [one_mul]
      have hp : (G : ℝ) ≤ m p := by exact_mod_cast (hthreshold p).mp h
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hμ, hp]) _
    next =>
      rw [zero_mul]
      exact sq_nonneg _
  simp only [hthreshold] at htail
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole] at htail
  calc
    _ ≤ (2 * G * f) / ((G : ℝ) / 2) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (htail.trans hvar)
    _ = _ := by field_simp; ring

/-- Among all common seeds, at most an 8f / G fraction leave fewer than G surviving
roles. The slope embedding supplies all the independence needed for this estimate. -/
theorem affine_erasure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {G : ℕ} (hG : 2 ≤ G) (z : Fin (2 * G - 1) ↪ F)
    (labels : Fin (2 * G - 1) → Finset F) (f : ℝ) (hf : 0 ≤ f) (hsmall : f ≤ 1 / 4)
    (hloss : ∀ j, (1 - f) * Fintype.card F ≤ ((labels j).card : ℝ)) :
    let misses := fun p : F × F ↦
      (Finset.univ.filter fun j ↦ p.1 + z j * p.2 ∉ labels j).card
    ((Finset.univ.filter fun p ↦ G ≤ misses p).card : ℝ) / Fintype.card (F × F) ≤
      8 * f / G := by
  let X := fun (i : Fin (2 * G - 1)) (p : F × F) ↦
    if p.1 + z i * p.2 ∉ labels i then (1 : ℝ) else 0
  have hprob (i) : (𝔼 p, X i p) ≤ f := by
    calc
      _ = 1 - (labels i).card / (Fintype.card F : ℝ) := expect_missing (z i) (labels i)
      _ ≤ f := sub_le_comm.mpr ((le_div_iff₀ (by positivity)).mpr (hloss i))
  have hsq (i p) : X i p * X i p = X i p := by
    unfold X
    split <;> simp only [one_mul, zero_mul]
  have hpair (i j) (hij : i ≠ j) :
      (𝔼 p, X i p * X j p) = (𝔼 p, X i p) * 𝔼 p, X j p :=
    expect_affine_mul (z.injective.ne hij)
      (fun u ↦ if u ∉ labels i then 1 else 0) (fun v ↦ if v ∉ labels j then 1 else 0)
  obtain ⟨hmean, hvar⟩ := moments_le X f hprob hsq hpair
  -- Rounding the role count up to 2G only enlarges both moment bounds.
  have hroles : (Fintype.card (Fin (2 * G - 1)) : ℝ) * f ≤ 2 * G * f := by
    apply mul_le_mul_of_nonneg_right _ hf
    rw [Fintype.card_fin]
    exact_mod_cast Nat.sub_le (2 * G) 1
  let available := fun p : F × F ↦
    (Finset.univ.filter fun i ↦ p.1 + z i * p.2 ∈ labels i).card
  dsimp only
  apply failure_fraction_le _ available hG hsmall
  · intro p
    unfold available
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  · simp only [Finset.natCast_card_filter]
    exact hmean.trans hroles
  · simp only [Finset.natCast_card_filter]
    exact hvar.trans hroles

end SpectralSoundness.Proofs

end
