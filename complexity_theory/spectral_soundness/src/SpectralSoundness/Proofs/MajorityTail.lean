/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Tensor
public import SpectralSoundness.State.Projection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Matrix.Order

/-!
# An operator moment bound for strict majority

Give a string with `k` wrong bits weight `2^k`. Summing the weighted effects gives the
tensor power of `2P + (1 - P) = 1 + P`. Each factor is at most `4/3` times the identity.
Factoring positive matrices as Gram matrices keeps the comparison valid on the whole
joint register, including entangled witnesses.

* `moment_bound` bounds this sum by `(4/3)^m` times the identity.
* `majority_wrong_bound` rescales the moment to dominate the strict-majority indicator.
  The squared scalar comparison uses `(8/9)^9 ≤ 1/2` and loses no factor to rounding.
-/

public section

namespace SpectralSoundness.Proofs

open scoped Matrix ComplexOrder MatrixOrder
open State

-- Each complete block of eighteen gives two factors of one half after squaring.
private theorem squared_dyadic_bound (m : ℕ) :
    (8 / 9 : ℝ) ^ m ≤ (1 / (2 : ℝ) ^ (m / 18)) ^ 2 := by
  calc
    (8 / 9 : ℝ) ^ m ≤ (8 / 9 : ℝ) ^ (9 * (2 * (m / 18))) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    _ = ((8 / 9 : ℝ) ^ 9) ^ (2 * (m / 18)) := pow_mul _ _ _
    _ ≤ (1 / 2 : ℝ) ^ (2 * (m / 18)) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by rw [pow_mul', div_pow, one_pow]

-- On the strict tail, squaring lets us compare the integer exponents m and 2k directly.
private theorem majority_weight_ge_one {m k : ℕ} (h : m < 2 * k) :
    1 ≤ (1 / (2 : ℝ) ^ (m / 18)) / (4 / 3) ^ m * 2 ^ k := by
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [pow_right_comm, show (4 / 3 : ℝ) ^ 2 = 8 / 9 * 2 by norm_num,
    mul_pow, mul_pow, ← pow_mul']
  exact mul_le_mul (squared_dyadic_bound m) (pow_le_pow_right₀ (by norm_num) h.le)
    (by positivity) (sq_nonneg _)

section

variable {ι : Type} {m : ℕ}

-- The scalar factors can be pulled out before summing over strings.
private theorem tensor_smul (c : Fin m → ℝ) (M : Fin m → Matrix ι ι ℂ) :
    wireTensor (fun i ↦ c i • M i) = (∏ i, c i) • wireTensor M := by
  ext x y
  simp only [wireTensor_apply, Matrix.smul_apply, Finset.prod_smul]

-- Distribute the binary choice separately at every wire of a fixed matrix entry.
private theorem tensor_sum (m : ℕ) (M : Bool → Matrix ι ι ℂ) :
    (∑ z : Fin m → Bool, wireTensor (fun i ↦ M (z i))) =
      wireTensor (fun _ : Fin m ↦ M true + M false) := by
  ext x y
  simp only [Matrix.sum_apply, wireTensor_apply, Matrix.add_apply]
  simpa only [Fintype.sum_bool] using
    (Fintype.prod_sum (κ := fun _ : Fin m ↦ Bool)
      (fun i b ↦ M b (x i) (y i))).symm

-- Weighting the true branch by two on each wire produces the exponential moment.
private theorem weighted_sum (m : ℕ) (M : Bool → Matrix ι ι ℂ) :
    (∑ z : Fin m → Bool, (2 : ℝ) ^ (∑ i, (z i).toNat) •
      wireTensor (fun i ↦ M (z i))) =
      wireTensor (fun _ : Fin m ↦ (2 : ℝ) • M true + M false) := by
  simpa only [tensor_smul, Finset.prod_pow_eq_pow_sum, Bool.toNat_true,
    Bool.toNat_false, pow_one, pow_zero, one_smul] using
      tensor_sum m (fun b ↦ (2 : ℝ) ^ b.toNat • M b)

variable [Finite ι]

-- The local Gram factorizations give a single Gram factorization on all assignments.
private theorem tensor_nonneg {M : Fin m → Matrix ι ι ℂ} (h : ∀ i, 0 ≤ M i) :
    0 ≤ wireTensor M := by
  classical
  let _ := Fintype.ofFinite ι
  choose B hB using fun i ↦ CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (h i)
  rw [funext hB, ← wireTensor_mul, ← wireTensor_star]
  exact star_mul_self_nonneg _

-- Expand Q as P plus its positive remainder. The all-true term is the tensor power of P.
private theorem tensor_power_mono (m : ℕ) {P Q : Matrix ι ι ℂ} (hp : 0 ≤ P) (h : P ≤ Q) :
    wireTensor (fun _ : Fin m ↦ P) ≤ wireTensor (fun _ : Fin m ↦ Q) := by
  let M := fun b : Bool ↦ if b then P else Q - P
  have hn (b : Bool) : 0 ≤ M b := by
    cases b
    · exact sub_nonneg.mpr h
    · exact hp
  have hsum : M true + M false = Q := add_sub_cancel P Q
  have hpos (z : Fin m → Bool) : 0 ≤ wireTensor (fun i ↦ M (z i)) :=
    tensor_nonneg (M := fun i ↦ M (z i)) fun i ↦ hn (z i)
  have hle := Finset.single_le_sum
    (f := fun z : Fin m → Bool ↦ wireTensor (fun i ↦ M (z i)))
    (fun z _ ↦ hpos z) (Finset.mem_univ (fun _ : Fin m ↦ true))
  rw [tensor_sum, hsum] at hle
  exact hle

variable [DecidableEq ι]

-- Replace each local moment by the scalar upper bound before contracting the identities.
private theorem moment_bound (m : ℕ) {P : Matrix ι ι ℂ} (hp : 0 ≤ P)
    (h : P ≤ (1 / 3 : ℝ) • (1 : Matrix ι ι ℂ)) :
    (∑ z : Fin m → Bool, (2 : ℝ) ^ (∑ i, (z i).toNat) •
      wireTensor (fun i ↦ if z i then P else 1 - P)) ≤
      (4 / 3 : ℝ) ^ m • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) := by
  let M := fun b : Bool ↦ if b then P else 1 - P
  have hlocal : (2 : ℝ) • M true + M false = 1 + P := by
    change (2 : ℝ) • P + (1 - P) = 1 + P
    rw [two_smul, add_assoc, add_sub_cancel, add_comm]
  have upper : 1 + P ≤ (4 / 3 : ℝ) • (1 : Matrix ι ι ℂ) := by
    refine (add_le_add_right h 1).trans_eq ?_
    rw [show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, add_smul, one_smul]
  have step := tensor_power_mono m (add_nonneg Matrix.PosSemidef.one.nonneg hp) upper
  rw [tensor_smul, wireTensor_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at step
  rw [weighted_sum m M, hlocal]
  exact step

end

/-- If the one-copy wrong effect lies between zero and one third of the identity,
the strict wrong-majority effect is bounded by `2^(-⌊m/18⌋)` times the joint identity.
This bound excludes ties and requires no independence assumption on the witness. -/
theorem majority_wrong_bound {ι : Type} [Finite ι] [DecidableEq ι] (m : ℕ)
    (P : Matrix ι ι ℂ) (pos : P.PosSemidef)
    (small : ((1 / 3 : ℝ) • (1 : Matrix ι ι ℂ) - P).PosSemidef) :
    let wrong := ∑ z : Fin m → Bool,
      if m < 2 * ∑ i, (z i).toNat then
        State.wireTensor (A := fun _ : Fin m ↦ ι) (B := fun _ ↦ ι)
          (fun i ↦ if z i then P else 1 - P)
      else 0
    ((1 / (2 : ℝ) ^ (m / 18)) • (1 : Matrix (Fin m → ι) (Fin m → ι) ℂ) -
      wrong).PosSemidef := by
  let _ := Fintype.ofFinite ι
  have hp := pos.nonneg
  have hs := Matrix.le_iff.mpr small
  have hu : P ≤ 1 := by
    refine hs.trans ?_
    simpa only [one_smul] using smul_le_smul_of_nonneg_right
      (show (1 / 3 : ℝ) ≤ 1 by norm_num) (zero_le_one (α := Matrix ι ι ℂ))
  -- The rescaled weight is at least one on the tail and nonnegative everywhere else.
  let c := (1 / (2 : ℝ) ^ (m / 18)) / (4 / 3) ^ m
  have hc : 0 ≤ c := by unfold c; positivity
  intro wrong
  rw [← Matrix.le_iff]
  refine le_trans ?_ ((smul_le_smul_of_nonneg_left (moment_bound m hp hs) hc).trans_eq ?_)
  · unfold wrong
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have hn : 0 ≤ wireTensor (fun i ↦ if z i then P else 1 - P) := by
      apply tensor_nonneg
      intro i
      split
      · exact hp
      · exact sub_nonneg.mpr hu
    split
    · rename_i h
      rw [smul_smul]
      simpa only [one_smul] using smul_le_smul_of_nonneg_right (majority_weight_ge_one h) hn
    · exact smul_nonneg hc (smul_nonneg (by positivity) hn)
  · unfold c
    rw [smul_smul, div_mul_cancel₀ _ (by positivity)]

end SpectralSoundness.Proofs

end
