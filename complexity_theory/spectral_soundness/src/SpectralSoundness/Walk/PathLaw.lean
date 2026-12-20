/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Stream.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite path sums for a real transition matrix

The split estimate compares observables of many positions on the *same* walk. A finite
recursion sums over successive vertices. A path is indexed by natural numbers, repeating
its final vertex beyond its prescribed length. Only positions up to that length are used
in the marginal laws.

* `pathSum` starts at a specified vertex; `stationarySum` sums over all starts without
  dividing by the vertex count. For a symmetric stochastic kernel this is the stationary
  law scaled by that count.
* `pathSum_two` evaluates any two ordered observations by two matrix powers, even when
  steps remain after the later observation.
* `stationarySum_two` removes the initial segment by symmetry and stationarity.
-/

public section

open Finset Matrix

namespace SpectralSoundness.Walk

variable {V : Type} [Fintype V]

/-- Integrate a path observable by choosing one successor at each step from the current row. -/
@[expose] noncomputable def pathSum (P : Matrix V V ℝ) :
    ℕ → V → ((ℕ → V) → ℝ) → ℝ
  | 0, x, F => F (fun _ ↦ x)
  | n + 1, x, F => ∑ y, P x y * pathSum P n y (fun w ↦ F (Stream'.cons x w))

/-- Sum over the initial vertex as well, keeping it available to the observable.
This lets endpoint tests use the start directly, without a separate conditioning step. -/
@[expose] noncomputable def stationarySum (P : Matrix V V ℝ) (n : ℕ)
    (F : V → (ℕ → V) → ℝ) : ℝ :=
  ∑ x, pathSum P n x (F x)

variable {P : Matrix V V ℝ}

/-- Nonnegative transition weights preserve pointwise inequalities of path observables. -/
theorem pathSum_mono (hP : ∀ x y, 0 ≤ P x y) (n : ℕ) (x : V)
    {F H : (ℕ → V) → ℝ} (h : ∀ w, F w ≤ H w) :
    pathSum P n x F ≤ pathSum P n x H := by
  induction n generalizing x F H with
  | zero => exact h _
  | succ n ih =>
    rw [pathSum, pathSum]
    exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (ih y fun w ↦ h _) (hP x y)

/-- Pointwise comparison under the sum over all starting vertices. -/
theorem stationarySum_mono (hP : ∀ x y, 0 ≤ P x y) (n : ℕ)
    {F H : V → (ℕ → V) → ℝ} (h : ∀ x w, F x w ≤ H x w) :
    stationarySum P n F ≤ stationarySum P n H :=
  sum_le_sum fun x _ ↦ pathSum_mono hP n x (h x)

-- Summing observables commutes with the finite recursion even for signed kernels.
private theorem pathSum_sum {ι : Type} (P : Matrix V V ℝ) (n : ℕ) (x : V)
    (s : Finset ι) (F : ι → (ℕ → V) → ℝ) :
    pathSum P n x (fun w ↦ ∑ i ∈ s, F i w) = ∑ i ∈ s, pathSum P n x (F i) := by
  induction n generalizing x F with
  | zero => rfl
  | succ n ih =>
    simp only [pathSum, ih, mul_sum]
    rw [sum_comm]

/-- A common path law permits interchanging integration with the finite split sum. -/
theorem stationarySum_sum {ι : Type} (P : Matrix V V ℝ) (n : ℕ)
    (s : Finset ι) (F : ι → V → (ℕ → V) → ℝ) :
    stationarySum P n (fun x w ↦ ∑ i ∈ s, F i x w) =
      ∑ i ∈ s, stationarySum P n (F i) := by
  simp only [stationarySum, pathSum_sum]
  rw [sum_comm]

-- A common scalar may be factored out before any choices of successors.
private theorem pathSum_const_mul (P : Matrix V V ℝ) (n : ℕ) (x : V) (a : ℝ)
    (F : (ℕ → V) → ℝ) :
    pathSum P n x (fun w ↦ a * F w) = a * pathSum P n x F := by
  induction n generalizing x F with
  | zero => rfl
  | succ n ih =>
    rw [pathSum, pathSum, mul_sum]
    exact sum_congr rfl fun y _ ↦ by rw [ih, mul_left_comm]

/-- Factor out the number of admissible splits, or any other constant scalar. -/
theorem stationarySum_const_mul (P : Matrix V V ℝ) (n : ℕ) (a : ℝ)
    (F : V → (ℕ → V) → ℝ) :
    stationarySum P n (fun x w ↦ a * F x w) = a * stationarySum P n F := by
  simp only [stationarySum, pathSum_const_mul, mul_sum]

-- The unseen tail costs exactly one when rows have mass one.
private theorem pathSum_const (hr : ∀ x, ∑ y, P x y = 1) (n : ℕ) (x : V) (a : ℝ) :
    pathSum P n x (fun _ ↦ a) = a := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [pathSum, ih, ← sum_mul, hr, one_mul]

-- The starting coordinate is deterministic, including in the zero-step case.
private theorem pathSum_start (P : Matrix V V ℝ) (n : ℕ) (x : V)
    (F : V → (ℕ → V) → ℝ) :
    pathSum P n x (fun w ↦ F (w 0) w) = pathSum P n x (F x) := by
  cases n <;> rfl

variable [DecidableEq V]

/-- A single observation before the horizon has the corresponding power law. -/
theorem pathSum_at (hr : ∀ x, ∑ y, P x y = 1) (x : V) (i t : ℕ) (f : V → ℝ) :
    pathSum P (i + t) x (fun w ↦ f (w i)) = ((P ^ i) *ᵥ f) x := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero, one_mulVec, pathSum_start P _ x (fun y _ ↦ f y), pathSum_const hr]
  | succ i ih =>
    rw [Nat.succ_add, pathSum, pow_succ', ← mulVec_mulVec]
    exact sum_congr rfl fun y _ ↦ congrArg (P x y * ·) (ih y)

/-- The joint marginal of observations at times `i` and `i + j` on a walk with
`t` further steps. No independence of observations on overlapping segments is used. -/
theorem pathSum_two (hr : ∀ x, ∑ y, P x y = 1) (x : V) (i j t : ℕ) (F : V → V → ℝ) :
    pathSum P (i + j + t) x (fun w ↦ F (w i) (w (i + j))) =
      ((P ^ i) *ᵥ (fun y ↦ ((P ^ j) *ᵥ F y) y)) x := by
  induction i generalizing x with
  | zero =>
    rw [pow_zero, one_mulVec, Nat.zero_add, pathSum_start P _ x (fun y w ↦ F y (w j))]
    exact pathSum_at hr x j t (F x)
  | succ i ih =>
    rw [Nat.succ_add, Nat.succ_add, pathSum, pow_succ', ← mulVec_mulVec]
    exact sum_congr rfl fun y _ ↦ congrArg (P x y * ·) (ih y)

-- Uniform counting measure is invariant for a symmetric row-stochastic matrix.
private theorem sum_mulVec_pow (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (i : ℕ) (f : V → ℝ) : (∑ x, ((P ^ i) *ᵥ f) x) = ∑ x, f x := by
  induction i with
  | zero => rw [pow_zero, one_mulVec]
  | succ i ih =>
    rw [pow_succ', ← mulVec_mulVec, ← ih]
    generalize (P ^ i) *ᵥ f = g
    simp only [mulVec, dotProduct]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_mul, show (∑ x, P x y) = 1 by simpa only [hs.apply y] using hr y, one_mul]

/-- After summing over starts, the two-time law depends only on the gap between times. -/
theorem stationarySum_two (hs : P.IsSymm) (hr : ∀ x, ∑ y, P x y = 1)
    (i j t : ℕ) (F : V → V → ℝ) :
    stationarySum P (i + j + t) (fun _ w ↦ F (w i) (w (i + j))) =
      ∑ x, ((P ^ j) *ᵥ F x) x := by
  simp only [stationarySum, pathSum_two hr, sum_mulVec_pow hs hr]

end SpectralSoundness.Walk

end
