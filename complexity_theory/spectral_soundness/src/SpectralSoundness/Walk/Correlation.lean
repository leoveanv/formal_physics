/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.Lazy
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Centered contraction and correlations

The edge gap bounds the quadratic form from above on centered functions. To get the
same constant in the norm bound, test positivity of the lazy walk on `ρ f - P f`.
Symmetry identifies the two cross terms with the squared counting norm of `P f`.
Both `f` and `P f` are centered, so the upper bound applies at both ends.

* `centered_contraction_of_lazy` converts the quadratic estimate to a norm estimate.
* `pow_correlation_le_of_contraction` iterates the norm estimate and uses one final
  Cauchy–Schwarz inequality. This includes the equal-time case of the covariance bound.

The augmented square supplies all the one-step estimates in the kernel construction.
-/

public section

namespace SpectralSoundness.Walk

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ} {ρ : ℝ}

-- Positivity at the residual controls twice the norm term with the two quadratic forms.
private lemma residual_bound (hP : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    (hl : ∀ x, 1 / 2 ≤ P x x) (ρ : ℝ) (f : V → ℝ) :
    2 * ρ * (∑ x, (P *ᵥ f) x ^ 2) ≤
      ρ ^ 2 * (f ⬝ᵥ (P *ᵥ f)) + (P *ᵥ f) ⬝ᵥ (P *ᵥ (P *ᵥ f)) := by
  have h := dotProduct_mulVec_nonneg_of_lazy hP hs hl (ρ • f - P *ᵥ f)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul] at h
  rw [hs.dotProduct_mulVec_comm (x := f) (y := P *ᵥ f)] at h
  rw [show (∑ x, (P *ᵥ f) x ^ 2) = (P *ᵥ f) ⬝ᵥ (P *ᵥ f) by simp only [dotProduct, sq]]
  linarith only [h]

/-- On centered functions of a half-lazy symmetric walk the one-sided quadratic bound
also controls the counting norm, with no square-root loss in the rate. -/
theorem centered_contraction_of_lazy (hP : P ∈ rowStochastic ℝ V) (hs : P.IsSymm)
    (hl : ∀ x, 1 / 2 ≤ P x x) (hρ : 0 < ρ)
    (hu : ∀ f : V → ℝ, (∑ x, f x) = 0 → f ⬝ᵥ (P *ᵥ f) ≤ ρ * ∑ x, f x ^ 2)
    (f : V → ℝ) (hf : ∑ x, f x = 0) :
    √(∑ x, (P *ᵥ f) x ^ 2) ≤ ρ * √(∑ x, f x ^ 2) := by
  have hc : ∑ x, (P *ᵥ f) x = 0 :=
    (sum_mulVec_of_mem_colStochastic (colStochastic_of_isSymm hP hs)).trans hf
  refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hρ.le (Real.sqrt_nonneg _), ?_⟩
  rw [mul_pow, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  -- Cancel one positive factor only after using both centered quadratic estimates.
  apply (mul_le_mul_iff_right₀ hρ).mp
  linarith only [residual_bound hP hs hl ρ f, hu (P *ᵥ f) hc,
    mul_le_mul_of_nonneg_left (hu f hf) (sq_nonneg ρ)]

-- Every power preserves the sum, since the column-stochastic matrices form a submonoid.
private lemma centered_pow_bound (hc : P ∈ colStochastic ℝ V) (hρ : 0 ≤ ρ)
    (hstep : ∀ f : V → ℝ, (∑ x, f x) = 0 →
      √(∑ x, (P *ᵥ f) x ^ 2) ≤ ρ * √(∑ x, f x ^ 2))
    (f : V → ℝ) (hf : ∑ x, f x = 0) (i : ℕ) :
    √(∑ x, ((P ^ i) *ᵥ f) x ^ 2) ≤ ρ ^ i * √(∑ x, f x ^ 2) := by
  induction i with
  | zero => simp only [pow_zero, one_mulVec, one_mul, le_refl]
  | succ i ih =>
    have hz : ∑ x, ((P ^ i) *ᵥ f) x = 0 :=
      (sum_mulVec_of_mem_colStochastic ((colStochastic ℝ V).pow_mem hc i)).trans hf
    rw [pow_succ', ← mulVec_mulVec, pow_succ' ρ, mul_assoc]
    exact (hstep _ hz).trans (mul_le_mul_of_nonneg_left ih hρ)

/-- Counting-measure correlation bound for two observations at any nonnegative time lag.
Uniform averaging divides both sides by the same number of vertices. -/
theorem pow_correlation_le_of_contraction (hc : P ∈ colStochastic ℝ V) (hρ : 0 ≤ ρ)
    (hstep : ∀ f : V → ℝ, (∑ x, f x) = 0 →
      √(∑ x, (P *ᵥ f) x ^ 2) ≤ ρ * √(∑ x, f x ^ 2))
    (f : V → ℝ) (hf : ∑ x, f x = 0) (i : ℕ) :
    ∑ x, f x * ((P ^ i) *ᵥ f) x ≤ ρ ^ i * ∑ x, f x ^ 2 := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt univ f _).trans ?_
  refine (mul_le_mul_of_nonneg_left (centered_pow_bound hc hρ hstep f hf i)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm, Real.mul_self_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

end SpectralSoundness.Walk

end
