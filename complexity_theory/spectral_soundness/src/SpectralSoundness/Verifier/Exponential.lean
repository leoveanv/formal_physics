/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Tensor
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Exponential error of the repeated verifier

The wrong outcomes of a binary measurement have effect P. Their joint effects are
tensor products, but the witness may be entangled. All estimates therefore compare
operators on the full joint basis rather than probabilities on product witnesses.

* `wireTensor_mono` tensors local upper bounds by expanding their positive remainders.
* `majority_moment_eq` factors the generating operator for the number of wrong bits.
  At base two, `majority_moment` bounds it by the identity scaled by (4/3)^m.
* `majority_geometric` charges a weight of at least (√2)^m to each strict majority.
  `majority_exp` converts the resulting rate (2√2/3)^m into exp(-m/18).
-/

public section

namespace SpectralSoundness.Verifier

open scoped Matrix ComplexOrder MatrixOrder
open State

section Tensor

variable {I : Type*} [Fintype I] {A : I → Type*}

/-- Parallel positive effects are positive on the whole joint space: their Gram
factors tensor to a single Gram factor. -/
theorem wireTensor_posSemidef [∀ i, Finite (A i)] {M : ∀ i, Matrix (A i) (A i) ℂ}
    (h : ∀ i, (M i).PosSemidef) : (wireTensor M).PosSemidef := by
  classical
  let _ : ∀ i, Fintype (A i) := fun i ↦ Fintype.ofFinite (A i)
  choose U hU using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i).nonneg
  rw [funext hU, ← wireTensor_mul, ← wireTensor_star]
  exact Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg _)

/-- Distribute a binary sum independently on each wire, retaining every outcome string. -/
theorem wireTensor_add [DecidableEq I] (M N : ∀ i, Matrix (A i) (A i) ℂ) :
    wireTensor (fun i ↦ M i + N i) =
      ∑ z : I → Bool, wireTensor (fun i ↦ if z i then M i else N i) := by
  ext x y
  simp only [wireTensor_apply, Matrix.add_apply, Matrix.sum_apply]
  simpa only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] using
    Fintype.prod_sum (κ := fun _ : I ↦ Bool)
      (fun i b ↦ (if b then M i else N i) (x i) (y i))

/-- Local upper bounds on positive effects tensor even when the bounds differ by wire. -/
theorem wireTensor_mono [∀ i, Finite (A i)] {M N : ∀ i, Matrix (A i) (A i) ℂ}
    (hM : ∀ i, 0 ≤ M i) (h : ∀ i, M i ≤ N i) : wireTensor M ≤ wireTensor N := by
  classical
  -- In the expansion of N, the all-true term is M and each other term is positive.
  let f := fun z : I → Bool ↦ wireTensor (fun i ↦ if z i then M i else N i - M i)
  have hn (z : I → Bool) : 0 ≤ f z := by
    refine (wireTensor_posSemidef (M := fun i ↦ if z i then M i else N i - M i) ?_).nonneg
    intro i
    split
    · exact Matrix.nonneg_iff_posSemidef.mp (hM i)
    · exact Matrix.le_iff.mp (h i)
  have hsum : (∑ z, f z) = wireTensor N := by
    unfold f
    rw [← wireTensor_add M (fun i ↦ N i - M i)]
    simp only [add_sub_cancel]
  rw [← hsum]
  change f (fun _ ↦ true) ≤ _
  exact Finset.single_le_sum (f := f) (fun z _ ↦ hn z) (Finset.mem_univ (fun _ ↦ true))

/-- Scalar weights on separate wires multiply into the joint scalar weight. -/
theorem wireTensor_smul (c : I → ℝ) (M : ∀ i, Matrix (A i) (A i) ℂ) :
    wireTensor (fun i ↦ c i • M i) = (∏ i, c i) • wireTensor M := by
  ext x y
  simp only [wireTensor_apply, Matrix.smul_apply, Finset.prod_smul]

end Tensor

/-- The generating operator for the wrong count is the tensor power of the weighted
one-copy effect. At weight two its local factor is exactly the identity plus P. -/
theorem majority_moment_eq {ι : Type} [DecidableEq ι] (m : ℕ) (P : Matrix ι ι ℂ) (t : ℝ) :
    (∑ z : Fin m → Bool, t ^ (∑ i, (z i).toNat) •
      wireTensor (fun i ↦ if z i then P else 1 - P)) =
        wireTensor (fun _ : Fin m ↦ t • P + (1 - P)) := by
  rw [wireTensor_add (fun _ : Fin m ↦ t • P) (fun _ ↦ 1 - P)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← Finset.prod_pow_eq_pow_sum, ← wireTensor_smul]
  congr 1
  funext i
  cases z i <;> simp only [Bool.toNat_false, Bool.toNat_true, pow_zero, pow_one,
    Bool.false_eq_true, ite_false, ite_true, one_smul]

/-- The moment of two to the number of wrong bits is bounded by the identity scaled
by the product of the one-copy bounds, without restricting the joint input state. -/
theorem majority_moment {ι : Type} [Finite ι] [DecidableEq ι] (m : ℕ)
    (P : Matrix ι ι ℂ) (pos : P.PosSemidef)
    (small : ((1 / 3 : ℝ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) :
    ((4 / 3 : ℝ) ^ m • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) -
      ∑ z : Fin m → Bool, (2 : ℝ) ^ (∑ i, (z i).toNat) •
        wireTensor (fun i ↦ if z i then P else 1 - P)).PosSemidef := by
  rw [← Matrix.le_iff, majority_moment_eq, two_smul, add_assoc, add_sub_cancel, add_comm P]
  have h : 1 + P ≤ (4 / 3 : ℝ) • (1 : Matrix ι ι ℂ) := by
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, add_smul, one_smul]
    exact add_le_add_right (Matrix.le_iff.mpr small) _
  have bound := wireTensor_mono (I := Fin m) (A := fun _ ↦ ι)
    (M := fun _ ↦ 1 + P) (N := fun _ ↦ (4 / 3 : ℝ) • (1 : Matrix ι ι ℂ))
    (fun _ ↦ (Matrix.PosSemidef.one.add pos).nonneg) (fun _ ↦ h)
  simpa only [wireTensor_smul, wireTensor_one, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using bound

-- Strict majority contributes at least the threshold weight even for odd m.
private theorem majority_weight {m k : ℕ} (h : m < 2 * k) :
    Real.sqrt 2 ^ m ≤ (2 : ℝ) ^ k := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [pow_right_comm, Real.sq_sqrt (by norm_num), ← pow_mul']
  exact pow_le_pow_right₀ (by norm_num) h.le

/-- The strict wrong-majority effect on all joint amplitudes is at most the geometric
rate from dividing the base-two moment by the threshold weight. -/
theorem majority_geometric {ι : Type} [Finite ι] [DecidableEq ι] (m : ℕ)
    (P : Matrix ι ι ℂ) (pos : P.PosSemidef)
    (small : ((1 / 3 : ℝ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) :
    let wrong := ∑ z : Fin m → Bool,
      if m < 2 * ∑ i, (z i).toNat then
        State.wireTensor (A := fun _ : Fin m ↦ ι) (B := fun _ ↦ ι)
          (fun i ↦ if z i then P else 1 - P)
      else 0
    ((2 * Real.sqrt 2 / 3) ^ m • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) -
      wrong).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have hp : P ≤ 1 := by
    refine (Matrix.le_iff.mpr small).trans ?_
    simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (show (1 / 3 : ℝ) ≤ 1 by norm_num) (Matrix.PosSemidef.one (n := ι) (R := ℂ)).nonneg
  intro wrong
  rw [← Matrix.le_iff, ← smul_le_smul_iff_of_pos_left
    (show 0 < Real.sqrt 2 ^ m by positivity), smul_smul, ← mul_pow]
  have threshold : Real.sqrt 2 * (2 * Real.sqrt 2 / 3) = 4 / 3 := by
    rw [← mul_div_assoc, mul_left_comm, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [threshold]
  refine le_trans ?_ (Matrix.le_iff.mpr (majority_moment m P pos small))
  -- Compare the threshold times the indicator with the moment term by term.
  unfold wrong
  rw [Finset.smul_sum]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  have hn := wireTensor_posSemidef (M := fun i ↦ if z i then P else 1 - P) (by
    intro i
    split
    · exact pos
    · exact Matrix.le_iff.mp hp)
  split
  · rename_i h
    exact smul_le_smul_of_nonneg_right (majority_weight h) hn.nonneg
  · rw [smul_zero]
    exact (hn.smul (by positivity)).nonneg

/-- Squaring the geometric base leaves eight ninths, bounded by the exponential
tangent inequality at minus one ninth. No integer rounding of the exponent is needed. -/
theorem majority_rate_le_exp (m : ℕ) :
    (2 * Real.sqrt 2 / 3) ^ m ≤ Real.exp (-(m : ℝ) / 18) := by
  rw [show -(m : ℝ) / 18 = m * (-1 / 18 : ℝ) by ring, Real.exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ m
  refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), sq (Real.exp _), ← Real.exp_add]
  exact le_trans (by norm_num) (Real.add_one_le_exp _)

/-- The exponential error bound for strict majority holds as an operator inequality
on the entire joint register, hence also for entangled witnesses. -/
theorem majority_exp {ι : Type} [Finite ι] [DecidableEq ι] (m : ℕ)
    (P : Matrix ι ι ℂ) (pos : P.PosSemidef)
    (small : ((1 / 3 : ℝ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) :
    let wrong := ∑ z : Fin m → Bool,
      if m < 2 * ∑ i, (z i).toNat then
        State.wireTensor (A := fun _ : Fin m ↦ ι) (B := fun _ ↦ ι)
          (fun i ↦ if z i then P else 1 - P)
      else 0
    ((Real.exp (-(m : ℝ) / 18)) • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) -
      wrong).PosSemidef := by
  let _ := Fintype.ofFinite ι
  intro wrong
  rw [← Matrix.le_iff]
  exact (Matrix.le_iff.mpr (majority_geometric m P pos small)).trans
    (smul_le_smul_of_nonneg_right (majority_rate_le_exp m) Matrix.PosSemidef.one.nonneg)

end SpectralSoundness.Verifier

end
