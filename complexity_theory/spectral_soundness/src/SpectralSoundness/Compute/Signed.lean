/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers

/-!
# Signed binary arithmetic for framed programs

Rational arithmetic needs canonical signed numerators. All sign decisions here use
computed bits, and the magnitude routines operate directly on binary words.

* `of_nat` and `neg_int` attach signs without introducing negative zero.
* `add_int` compares magnitudes before choosing the order of subtraction.
* `mul_int` compares signs and tests the resulting magnitude in the negative branch.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction Complexity Generator

variable {I : Type} {x : I → Bits} {a : I → ℕ} {u v : I → ℤ}

/-- Embed a binary natural by prepending the nonnegative sign bit. -/
theorem of_nat (h : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ signed (a i : ℤ)) := by
  refine ((const x [false]).cons_bit h).congr fun i ↦ ?_
  simp [signed]

-- A zero magnitude must never receive a negative sign, even after cancellation.
private theorem of_neg_nat (h : Feasible x (fun i ↦ (a i).bits)) :
    Feasible x (fun i ↦ signed (-(a i : ℤ))) := by
  refine (((const x (0 : ℕ).bits).lt h).cons_bit h).congr fun i ↦ ?_
  simp [signed]

/-- Negate by selecting the opposite sign, preserving the unique encoding of zero. -/
theorem neg_int (h : Feasible x (fun i ↦ signed (u i))) :
    Feasible x (fun i ↦ signed (-u i)) := by
  refine (h.sign.select h.magnitude.of_nat h.magnitude.of_neg_nat).congr fun i ↦ ?_
  split <;> apply congrArg signed <;> omega

/-- For unlike signs, subtract and keep the sign of the larger magnitude. -/
theorem add_int (h : Feasible x (fun i ↦ signed (u i))) (k : Feasible x (fun i ↦ signed (v i))) :
    Feasible x (fun i ↦ signed (u i + v i)) := by
  have sum := h.magnitude.add k.magnitude
  have left := h.magnitude.sub k.magnitude
  have right := k.magnitude.sub h.magnitude
  have diff := (h.magnitude.lt k.magnitude).select
    (k.sign.select right.of_neg_nat right.of_nat)
    (h.sign.select left.of_neg_nat left.of_nat)
  refine ((h.sign.equal k.sign).select (h.sign.select sum.of_neg_nat sum.of_nat) diff).congr ?_
  intro i
  simp only [List.cons.injEq, and_true, decide_eq_decide]
  split_ifs <;> apply congrArg signed <;> omega

/-- Multiply magnitudes and negate only nonzero products with opposite input signs. -/
theorem mul_int (h : Feasible x (fun i ↦ signed (u i))) (k : Feasible x (fun i ↦ signed (v i))) :
    Feasible x (fun i ↦ signed (u i * v i)) := by
  have prod := h.magnitude.mul k.magnitude
  refine ((h.sign.equal k.sign).select prod.of_nat prod.of_neg_nat).congr ?_
  intro i
  by_cases hu : u i < 0 <;> by_cases hv : v i < 0 <;>
    simp [hu, hv, abs_of_neg, abs_of_nonneg, le_of_not_gt]

end SpectralSoundness.Compute.Feasible

end
