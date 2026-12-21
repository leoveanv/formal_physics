/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Tuple
public import SpectralSoundness.Verifier.Exponential
import SpectralSoundness.MajorityTail

/-!
# Majority tails for joint inputs and a product trial

The repeated verifier needs two distinct uses of the wrong-majority effect.
Both give the dyadic bound for integer calibration and the continuous bound
exp(-m/18) for the history estimate.

* `joint_tail` evaluates both operator bounds on arbitrary joint inputs. No
  independence of the witnesses is assumed.
* `product_trial` compresses the one-copy effect to the line spanned by a
  good witness. Tensoring that inclusion gives the actual product vector.
  The inclusion is isometric, so compression respects the complementary
  outcome on each wire and hence the entire majority sum.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix State
open scoped Matrix ComplexOrder

variable {A : Type} [Fintype A]

-- Keep the complex equality for the normalization of a one-column inclusion.
private theorem self_dot_weight (y : A → ℂ) :
    star y ⬝ᵥ y = (weight y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, weight, Complex.ofReal_sum]

-- Compression to the chosen line turns the scalar hypothesis into an operator bound.
private theorem line_bound (P : Matrix A A ℂ) (hp : P.PosSemidef) (z : A → ℂ)
    (small : (star z ⬝ᵥ P *ᵥ z).re ≤ 1 / 3) :
    let U := replicateCol Unit z
    ((1 / 3 : ℝ) • (1 : Matrix Unit Unit ℂ) - Uᴴ * P * U).PosSemidef := by
  intro U
  have he : Uᴴ * P * U = (star z ⬝ᵥ P *ᵥ z).re • (1 : Matrix Unit Unit ℂ) := by
    rw [Matrix.mul_assoc]
    ext i j
    cases i
    cases j
    rw [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one]
    change star z ⬝ᵥ P *ᵥ z = _
    exact Complex.ext rfl (Complex.nonneg_iff.mp (hp.dotProduct_mulVec_nonneg z)).2.symm
  rw [he, ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr small)

variable [DecidableEq A]

-- The weight factor avoids dividing by the norm of a possibly zero input.
private theorem expectation_le {P : Matrix A A ℂ} {r : ℝ}
    (h : (r • (1 : Matrix A A ℂ) - P).PosSemidef) (y : A → ℂ) :
    (star y ⬝ᵥ P *ᵥ y).re ≤ r * weight y := by
  have hn := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg y)).1
  rwa [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    self_dot_weight, Complex.sub_re, Complex.smul_re, Complex.ofReal_re, smul_eq_mul,
    sub_nonneg] at hn

/-- Both wrong-majority rates apply to every joint amplitude, including entangled
and unnormalized inputs, when the one-copy bound holds on the whole register. -/
theorem joint_tail (m : ℕ) (P : Matrix A A ℂ) (hp : P.PosSemidef)
    (h : ((1 / 3 : ℝ) • (1 : Matrix A A ℂ) - P).PosSemidef) (y : (Fin m → A) → ℂ) :
    (star y ⬝ᵥ majority m P *ᵥ y).re ≤ (1 / 2 ^ (m / 18)) * weight y ∧
    (star y ⬝ᵥ majority m P *ᵥ y).re ≤ Real.exp (-(m : ℝ) / 18) * weight y := by
  constructor
  · apply expectation_le
    simpa only [majority, wins, decide_eq_true_eq] using majority_wrong_bound m P hp h
  · apply expectation_le
    simpa only [majority, wins, decide_eq_true_eq] using majority_exp m P hp h

-- The local isometry takes the complementary effect to the complement of the compression.
private theorem majority_compression (m : ℕ) (P : Matrix A A ℂ)
    {B : Type} [DecidableEq B] (U : Matrix A B ℂ) (iso : Uᴴ * U = 1) :
    let V := wireTensor (fun _ : Fin m ↦ U)
    Vᴴ * majority m P * V = majority m (Uᴴ * P * U) := by
  dsimp only [majority]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split
  · rw [wireTensor_conjTranspose, wireTensor_mul, wireTensor_mul]
    congr 1
    funext i
    split
    · rfl
    · rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, iso]
  · rw [Matrix.mul_zero, Matrix.zero_mul]

/-- Repeating a particular unit witness achieves both rates. The one-copy premise
controls only its scalar wrong probability, not the effect on other vectors. -/
theorem product_trial (m : ℕ) (P : Matrix A A ℂ) (hp : P.PosSemidef)
    (z : A → ℂ) (unit : weight z = 1) (small : (star z ⬝ᵥ P *ᵥ z).re ≤ 1 / 3) :
    ∃ y : (Fin m → A) → ℂ, weight y = 1 ∧
      (star y ⬝ᵥ majority m P *ᵥ y).re ≤ 1 / 2 ^ (m / 18) ∧
      (star y ⬝ᵥ majority m P *ᵥ y).re ≤ Real.exp (-(m : ℝ) / 18) := by
  let U := replicateCol Unit z
  have iso : Uᴴ * U = 1 := by
    ext i j
    cases i
    cases j
    rw [Matrix.one_apply_eq]
    change star z ⬝ᵥ z = _
    rw [self_dot_weight, unit, Complex.ofReal_one]
  -- The sole column of the tensor inclusion is the product of the original amplitudes.
  let V := wireTensor (fun _ : Fin m ↦ U)
  let u : Fin m → Unit := default
  let y := fun x : Fin m → A ↦ ∏ i, z (x i)
  refine ⟨y, ?_, ?_⟩
  · have hV : Vᴴ * V = 1 := wireTensor_isometry (U := fun _ : Fin m ↦ U) (fun _ ↦ iso)
    apply Complex.ofReal_injective
    rw [← self_dot_weight, Complex.ofReal_one]
    change (Vᴴ * V) u u = _
    rw [hV, Matrix.one_apply_eq]
  · -- Apply the operator estimates only on the tensor product of the chosen lines.
    have ht := joint_tail m (Uᴴ * P * U) (hp.conjTranspose_mul_mul_same U)
      (line_bound P hp z small) (fun _ ↦ 1)
    have he : star y ⬝ᵥ majority m P *ᵥ y = majority m (Uᴴ * P * U) u u := by
      rw [← majority_compression m P U iso, Matrix.mul_assoc]
      rfl
    rw [he]
    simpa only [dotProduct, mulVec, Pi.star_apply, star_one, one_mul, mul_one, weight,
      norm_one, one_pow, Fintype.sum_unique] using ht

end SpectralSoundness.Verifier.Vote

end
