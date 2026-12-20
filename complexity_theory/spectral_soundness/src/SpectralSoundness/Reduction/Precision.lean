/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Expression
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring

/-!
# Input precision for fixed local templates

Only the exact literal entries must lie in the unit disk. An input error of at most one
puts every approximation in the disk of radius two, even at zero requested bits. On this
larger disk a single integer computed from syntax bounds both the value and the factor
by which the tree can magnify a uniform input error.

* `LiteralExpr.norm_eval_sub_eval_le` splits each product difference into two terms,
  one using an approximate factor. `LiteralExpr.guardBits` absorbs this loss.
* `opNorm_le_card_mul` applies Cauchy–Schwarz row by row to pass from entry error to
  Euclidean operator error. The factor is the cardinality of the matrix index type.
* `MatrixTemplate.norm_evalRat_sub_eval_le` combines the worst entry budget with this
  dimension factor. Only input entries are approximated; the target is always the exact
  symbolic matrix. The numerical result need not have any exact projector identities.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

open scoped Matrix.Norms.L2Operator

/-- Absolute tolerance for a request of `p` bits, including tolerance one at zero. -/
noncomputable def dyadicError (p : ℕ) : ℝ := ((2 : ℝ) ^ p)⁻¹

private theorem dyadicError_nonneg (p : ℕ) : 0 ≤ dyadicError p := by
  unfold dyadicError
  positivity

private theorem dyadicError_le_one (p : ℕ) : dyadicError p ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

-- Ceiling log works also for a zero budget, without dividing by the budget itself.
private theorem mul_dyadicError_le (c p : ℕ) :
    (c : ℝ) * dyadicError (p + Nat.clog 2 c) ≤ dyadicError p := by
  have h : (c : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 c := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) c
  refine (mul_le_mul_of_nonneg_right h (dyadicError_nonneg _)).trans_eq ?_
  rw [dyadicError, dyadicError, pow_add, mul_inv_rev, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

variable {α : Type}

namespace LiteralExpr

/-- A common bound on magnitude and absolute error amplification on the radius-two disk. -/
def budget : LiteralExpr α → ℕ
  | .input _ => 2
  | .rat q => q.num.natAbs
  | .add x y => budget x + budget y
  | .neg x | .conj x => budget x
  | .mul x y => 2 * budget x * budget y

/-- Extra literal bits sufficient to evaluate one fixed entry template. -/
def guardBits (e : LiteralExpr α) : ℕ := Nat.clog 2 e.budget

-- A rational has positive integer denominator, so its numerator alone bounds its modulus.
private theorem norm_rat_le (q : ℚ) : ‖(q : ℂ)‖ ≤ (q.num.natAbs : ℝ) := by
  have hd : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have he : |(q.den : ℝ)| = q.den := abs_of_nonneg (Nat.cast_nonneg _)
  rw [Complex.norm_ratCast, Rat.cast_def, abs_div, he, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) hd

/-- Bounds internal values, allowing the approximating inputs to leave the unit disk. -/
theorem norm_eval_le (e : LiteralExpr α) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 2) :
    ‖e.eval v‖ ≤ (e.budget : ℝ) := by
  induction e with
  | input i => simpa only [eval, budget, Nat.cast_ofNat] using hv i
  | rat q => exact norm_rat_le q
  | add x y hx hy =>
    rw [eval, budget, Nat.cast_add]
    exact norm_add_le_of_le hx hy
  | neg x hx => rwa [eval, budget, norm_neg]
  | conj x hx => rwa [eval, budget, Complex.star_def, Complex.norm_conj]
  | mul x y hx hy =>
    rw [eval, norm_mul, budget, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_le_mul (hx.trans (le_mul_of_one_le_left (by positivity) (by norm_num))) hy
      (norm_nonneg _) (by positivity)

-- One more unit of radius covers even the coarsest approximation.
private theorem norm_approx_le {x y : ℂ} {δ : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y - x‖ ≤ δ)
    (hδ : δ ≤ 1) : ‖y‖ ≤ 2 := by
  simpa only [sub_add_cancel, one_add_one_eq_two] using norm_add_le_of_le (hy.trans hδ) hx

/-- A uniform error on complex literal entries propagates with a syntax-only factor. -/
theorem norm_eval_sub_eval_le (e : LiteralExpr α) {v w : α → ℂ} {δ : ℝ}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i - v i‖ ≤ δ) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) :
    ‖e.eval w - e.eval v‖ ≤ (e.budget : ℝ) * δ := by
  induction e with
  | input i =>
    rw [eval, eval, budget, Nat.cast_ofNat]
    exact (hw i).trans (le_mul_of_one_le_left hδ (by norm_num))
  | rat q =>
    rw [eval, eval, sub_self, norm_zero]
    positivity
  | add x y hx hy =>
    rw [eval, eval, add_sub_add_comm, budget, Nat.cast_add, add_mul]
    exact norm_add_le_of_le hx hy
  | neg x hx => rwa [eval, eval, neg_sub_neg, norm_sub_rev, budget]
  | conj x hx => rwa [eval, eval, ← star_sub, Complex.star_def, Complex.norm_conj, budget]
  | mul x y hx hy =>
    have hx' := x.norm_eval_le (v := w) fun i ↦ norm_approx_le (hv i) (hw i) hδ'
    have hy' := y.norm_eval_le (v := v) fun i ↦ (hv i).trans (by norm_num)
    rw [eval, eval, budget, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    -- Telescope at the mixed product, keeping the approximate factor on the left.
    calc
      _ = ‖x.eval w * (y.eval w - y.eval v) + (x.eval w - x.eval v) * y.eval v‖ := by
        rw [mul_sub, sub_mul, sub_add_sub_cancel]
      _ ≤ (x.budget : ℝ) * (y.budget * δ) + (x.budget * δ) * y.budget := by
        apply norm_add_le_of_le
        · rw [norm_mul]
          exact mul_le_mul hx' hy (norm_nonneg _) (by positivity)
        · rw [norm_mul]
          exact mul_le_mul hx hy' (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- Requesting `p` plus the fixed guard at each input suffices for `p` output bits. -/
theorem norm_eval_sub_eval_le_dyadic (e : LiteralExpr α) (p : ℕ) {v w : α → ℂ}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i - v i‖ ≤ dyadicError (p + e.guardBits)) :
    ‖e.eval w - e.eval v‖ ≤ dyadicError p :=
  (e.norm_eval_sub_eval_le hv hw (dyadicError_nonneg _) (dyadicError_le_one _)).trans
    (mul_dyadicError_le _ _)

/-- Pair evaluation requires only the scalar guard when one entry is requested. -/
theorem norm_evalRat_sub_eval_le (e : LiteralExpr α) (p : ℕ) {v : α → ℂ} {w : α → RatPair}
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hw : ∀ i, ‖(w i).toComplex - v i‖ ≤ dyadicError (p + e.guardBits)) :
    ‖(e.evalRat w).toComplex - e.eval v‖ ≤ dyadicError p := by
  rw [toComplex_evalRat]
  exact e.norm_eval_sub_eval_le_dyadic p hv hw

end LiteralExpr

variable {ι : Type} [Fintype ι]

-- One Cauchy–Schwarz estimate per row avoids a second full dimension factor.
private theorem row_norm_sq_le [DecidableEq ι] (A : Matrix ι ι ℂ) {δ : ℝ}
    (hA : ∀ i j, ‖A i j‖ ≤ δ) (x : EuclideanSpace ℂ ι) (i : ι) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) A x i‖ ^ 2 ≤
      (Fintype.card ι : ℝ) * δ ^ 2 * ‖x‖ ^ 2 := by
  change ‖∑ j, A i j * x j‖ ^ 2 ≤ _
  calc
    _ ≤ (∑ j, δ * ‖x j‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (norm_nonneg _)
    _ ≤ (∑ _j : ι, δ ^ 2) * ∑ j, ‖x j‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ δ) (fun j ↦ ‖x j‖)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, EuclideanSpace.norm_sq_eq]

/-- Uniform entry error costs at most one dimension factor in Euclidean operator norm. -/
theorem opNorm_le_card_mul [DecidableEq ι] (A : Matrix ι ι ℂ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hA : ∀ i j, ‖A i j‖ ≤ δ) : ‖A‖ ≤ (Fintype.card ι : ℝ) * δ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum fun i _ ↦ row_norm_sq_le A hA x i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The fixed array of symbolic entry computations for one square local operator. -/
structure MatrixTemplate (α ι : Type) where
  /-- Entries can share addresses without any independence assumption. -/
  entry : ι → ι → LiteralExpr α

namespace MatrixTemplate

variable (T : MatrixTemplate α ι)

/-- Denote the matrix by exact substitution into each entry tree. -/
noncomputable def eval (v : α → ℂ) : Matrix ι ι ℂ := Matrix.of fun i j ↦ (T.entry i j).eval v

/-- Compute the array using only supplied rational input pairs. -/
def evalRat (w : α → RatPair) : Matrix ι ι RatPair := Matrix.of fun i j ↦ (T.entry i j).evalRat w

/-- Worst entry cost for a syntax statistic, zero for the empty matrix. -/
def maxEntry (cost : LiteralExpr α → ℕ) : ℕ :=
  Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ cost (T.entry i j)

private theorem le_maxEntry (cost : LiteralExpr α → ℕ) (i j : ι) :
    cost (T.entry i j) ≤ T.maxEntry cost :=
  (Finset.le_sup (f := fun k ↦ cost (T.entry i k)) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun l ↦ cost (T.entry k l))
      (Finset.mem_univ i))

/-- The rational array has a uniform linear component width bound for a fixed template. -/
theorem fits_evalRat (w : α → RatPair) (b : ℕ) (hw : ∀ i, (w i).fits b) (i j : ι) :
    (T.evalRat w i j).fits (T.maxEntry LiteralExpr.widthFactor * (b + 1)) :=
  ((T.entry i j).fits_evalRat w b hw).mono
    (Nat.mul_le_mul_right _ (T.le_maxEntry LiteralExpr.widthFactor i j))

/-- Largest absolute error amplification budget among all entries. -/
def entryBudget : ℕ := T.maxEntry LiteralExpr.budget

/-- The fixed guard covers the largest entry budget and the dimension loss together. -/
def guardBits : ℕ := Nat.clog 2 (Fintype.card ι * T.entryBudget)

/-- Complex substitution error in operator norm, with no bound assumed on rounded values. -/
theorem norm_eval_sub_eval_le [DecidableEq ι] (p : ℕ) {v w : α → ℂ}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖w i - v i‖ ≤ dyadicError (p + T.guardBits)) :
    ‖T.eval w - T.eval v‖ ≤ dyadicError p := by
  have hδ := dyadicError_nonneg (p + T.guardBits)
  have h := mul_dyadicError_le (Fintype.card ι * T.entryBudget) p
  rw [Nat.cast_mul, mul_assoc] at h
  refine le_trans (opNorm_le_card_mul _ (mul_nonneg (Nat.cast_nonneg _) hδ) ?_) h
  intro i j
  have hentry := T.le_maxEntry LiteralExpr.budget i j
  exact ((T.entry i j).norm_eval_sub_eval_le hv hw hδ (dyadicError_le_one _)).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hentry) hδ)

/-- The executable rational result meets the target against the exact operator. -/
theorem norm_evalRat_sub_eval_le [DecidableEq ι] (p : ℕ) {v : α → ℂ} {w : α → RatPair}
    (hv : ∀ i, ‖v i‖ ≤ 1)
    (hw : ∀ i, ‖(w i).toComplex - v i‖ ≤ dyadicError (p + T.guardBits)) :
    ‖(T.evalRat w).map RatPair.toComplex - T.eval v‖ ≤ dyadicError p := by
  have he : (T.evalRat w).map RatPair.toComplex = T.eval fun i ↦ (w i).toComplex := by
    exact Matrix.ext fun i j ↦ (T.entry i j).toComplex_evalRat w
  rw [he]
  exact T.norm_eval_sub_eval_le p hv hw

end MatrixTemplate

end SpectralSoundness.Reduction

end
