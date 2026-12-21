/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Machine
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Uniform polynomial bounds on a family of calls

A family may be indexed by any type. Only its specified size function
is available to the bound. Coefficients and exponents are chosen once
for the whole family, including when a family is reindexed by the
intermediate states of an iteration.

The input-size variable is always shifted by one, so no restriction on
empty tapes is needed. The closure rules never require a polynomial
upper bound to be computable from a witness at runtime.

* `Small` bounds an entire family by one polynomial in its size parameter.
* `comp` and `clock` charge intermediate lengths against the initial one.
-/

@[expose] public section

namespace SpectralSoundness.Compute

/-- A fixed monomial envelope in one plus the indicated size. -/
def Small {I : Type} (size work : I → ℕ) : Prop :=
  ∃ K d : ℕ, ∀ i, work i ≤ K * (size i + 1) ^ d

/-- Bit length as a size function on a family of strings. -/
def width {I : Type} (x : I → Bits) (i : I) : ℕ := (x i).length

namespace Small

variable {I J : Type} {s f g : I → ℕ}

/-- A pointwise smaller charge uses the same fixed clock. -/
theorem of_le (h : Small s f) (le : ∀ i, g i ≤ f i) : Small s g := by
  obtain ⟨K, d, b⟩ := h
  exact ⟨K, d, fun i ↦ (le i).trans (b i)⟩

/-- Restrict or repeat the instances without changing either constant. -/
theorem reindex (h : Small s f) (j : J → I) : Small (fun i ↦ s (j i)) (fun i ↦ f (j i)) := by
  obtain ⟨K, d, b⟩ := h
  exact ⟨K, d, fun i ↦ b (j i)⟩

/-- Fixed data have a constant bound even on the empty string. -/
theorem const (s : I → ℕ) (n : ℕ) : Small s (fun _ ↦ n) :=
  ⟨n, 0, by simp⟩

/-- The measuring size itself is admissible. -/
theorem self (s : I → ℕ) : Small s s :=
  ⟨1, 1, fun _ ↦ by simp⟩

/-- Two uniform charges can be paid from the same size. -/
theorem add (h : Small s f) (g' : Small s g) : Small s (fun i ↦ f i + g i) := by
  obtain ⟨K, d, b⟩ := h
  obtain ⟨L, e, c⟩ := g'
  refine ⟨K + L, d + e, fun i ↦ ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((b i).trans (Nat.mul_le_mul_left K
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right ..))))
    ((c i).trans (Nat.mul_le_mul_left L
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..))))

/-- A uniform number of iterations may be multiplied by a uniform cost per step. -/
theorem mul (h : Small s f) (g' : Small s g) : Small s (fun i ↦ f i * g i) := by
  obtain ⟨K, d, b⟩ := h
  obtain ⟨L, e, c⟩ := g'
  refine ⟨K * L, d + e, fun i ↦ (Nat.mul_le_mul (b i) (c i)).trans_eq ?_⟩
  rw [Nat.pow_add, Nat.mul_mul_mul_comm]

/-- Fixed powers preserve polynomial bounds. -/
theorem pow (h : Small s f) (d : ℕ) : Small s (fun i ↦ f i ^ d) := by
  obtain ⟨K, e, b⟩ := h
  refine ⟨K ^ d, e * d, fun i ↦ (Nat.pow_le_pow_left (b i) d).trans_eq ?_⟩
  rw [Nat.mul_pow, Nat.pow_mul]

/-- Substitute a bound for the intermediate input length into the next clock. -/
theorem comp (h : Small f g) (hf : Small s f) : Small s g := by
  obtain ⟨K, d, b⟩ := h
  exact ((const s K).mul ((hf.add (const s 1)).pow d)).of_le b

/-- A monomial clock rescaled to a larger ambient computation. -/
theorem clock (h : Small s f) (K d : ℕ) : Small s (fun i ↦ K * (f i + 1) ^ d) :=
  (const s K).mul ((h.add (const s 1)).pow d)

end Small

end SpectralSoundness.Compute

end
