/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Formats
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Polynomial bounds for serialized records

The same input size controls the number of records and the length of each payload.
This lets a table computation bound all its intermediate tapes without changing the
size parameter to the size of an individual record.

* `Small.polynomial` and `Small.of_polynomial` convert between natural polynomials
  and the shifted monomial clocks used by `Small`.
* `Small.sum_list` charges every occurrence, even for repeated entries.
* `Small.series` and `Small.pack` count two bits per framed bit and one delimiter
  per frame, including frames with empty payloads.
-/

public section

namespace SpectralSoundness.Compute

open Polynomial

variable {I A : Type} {x y : I → Bits} {xs : I → List A}

/-- A shifted clock is itself a polynomial, with the same bound at size zero. -/
theorem Small.polynomial {s f : I → ℕ} (h : Small s f) :
    ∃ P : ℕ[X], ∀ i, f i ≤ P.eval (s i) := by
  obtain ⟨K, d, bound⟩ := h
  refine ⟨C K * (X + 1) ^ d, fun i ↦ ?_⟩
  rw [eval_C_mul, eval_pow, eval_add, eval_X, eval_one]
  exact bound i

/-- Use the coefficient sum and degree as uniform clock parameters. -/
theorem Small.of_polynomial {s f : I → ℕ} (p : ℕ[X]) (h : ∀ i, f i ≤ p.eval (s i)) :
    Small s f := by
  refine ⟨p.eval 1, p.natDegree, fun i ↦ (h i).trans ?_⟩
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [one_pow, mul_one]
  -- Shifting the base first makes increasing the exponent valid even for empty inputs.
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) j).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))))

/-- Multiply the count by a single envelope valid for all records of all instances. -/
theorem Small.sum_list {s : I → ℕ} {f : I → A → ℕ}
    (len : Small s (fun i ↦ (xs i).length))
    (each : Small (fun v : (i : I) × {a // a ∈ xs i} ↦ s v.1)
      (fun v ↦ f v.1 v.2.val)) :
    Small s (fun i ↦ ((xs i).map (f i)).sum) := by
  obtain ⟨K, d, bound⟩ := each
  refine (len.mul ((Small.self s).clock K d)).of_le fun i ↦ ?_
  have total := List.sum_le_length_nsmul ((xs i).map (f i)) (K * (s i + 1) ^ d) fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact bound ⟨i, a, ha⟩
  simpa only [List.length_map, smul_eq_mul] using total

-- Each payload pays for its own framing before summation or pairing.
private theorem small_frame {s f : I → ℕ} (h : Small s f) :
    Small s (fun i ↦ 2 * f i + 1) :=
  ((Small.const s 2).mul h).add (Small.const s 1)

/-- A list of framed records stays small even when the encoder depends on the instance. -/
theorem Small.series {s : I → ℕ} {enc : I → A → Bits}
    (len : Small s (fun i ↦ (xs i).length))
    (each : Small (fun v : (i : I) × {a // a ∈ xs i} ↦ s v.1)
      (fun v ↦ (enc v.1 v.2.val).length)) :
    Small s (fun i ↦ (Compute.series (enc i) (xs i)).length) := by
  simp only [Compute.series, List.length_flatMap, frame_length]
  exact Small.sum_list len (small_frame each)

/-- Pairing charges the first component as a frame and the second as a raw suffix. -/
theorem Small.pack {s : I → ℕ} (hx : Small s (width x)) (hy : Small s (width y)) :
    Small s (fun i ↦ (Compute.pack (x i) (y i)).length) := by
  simpa only [pack_length, width] using (small_frame hx).add hy

end SpectralSoundness.Compute

end
