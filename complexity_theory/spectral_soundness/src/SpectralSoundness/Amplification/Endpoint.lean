/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Amplification.Promise
public import SpectralSoundness.Reduction.Work
import SpectralSoundness.Generator.Frames

/-!
# Specifying the promise with binary integers

Write the lower input endpoint as a ratio of two natural numbers. With the
gain and ceiling fixed, the capped endpoint needs two multiplications and one
comparison. There is no need to evaluate an eigenvalue or to reduce the fraction.

* `binaryThreshold_value` identifies this output with the rational endpoint.
* `binaryThreshold_cost` bounds its two word lengths and the charges of the
  three arithmetic calls. Each call has a separate instruction trace in
  `Reduction.WordOp.call_trace`.
-/

@[expose] public section

namespace SpectralSoundness.Schedule

open Reduction

/-- An unreduced fraction. A positive input denominator gives a positive output one. -/
structure Endpoint where
  /-- Smaller of the scaled numerator and the input denominator. -/
  num : ℕ
  /-- Original denominator times the reciprocal of the ceiling. -/
  den : ℕ

/-- Multiply first and compare integers, including on the saturation boundary. -/
def binaryThreshold (k Δ p q : ℕ) : Priced Endpoint :=
  let a := WordOp.mul.call (2 ^ doublingExponent k Δ) p
  let d := WordOp.mul.call (capDenominator k Δ) q
  let flag := WordOp.cmp.call a.value.1 q
  ⟨⟨if flag.value.1 = 1 then a.value.1 else q, d.value.1⟩, a.work + d.work + flag.work⟩

private theorem endpoint_eq (k Δ p q : ℕ) :
    (binaryThreshold k Δ p q).value =
      ⟨min (2 ^ doublingExponent k Δ * p) q, capDenominator k Δ * q⟩ := by
  by_cases h : 2 ^ doublingExponent k Δ * p < q
  · simp [binaryThreshold, WordOp.call, WordOp.output, h, min_eq_left h.le]
  · simp [binaryThreshold, WordOp.call, WordOp.output, h, min_eq_right (not_lt.mp h)]

/-- Division here gives the denotation of the two words, not another machine call. -/
theorem binaryThreshold_value (k Δ p q : ℕ) (hq : 0 < q) :
    let b := (binaryThreshold k Δ p q).value
    0 < b.den ∧ (b.num : ℚ) / b.den = threshold k Δ (p / (q : ℚ)) := by
  rw [endpoint_eq]
  refine ⟨Nat.mul_pos (capDenominator_pos k Δ) hq, ?_⟩
  have pos : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  simp only [threshold, cap, Nat.cast_min, Nat.cast_mul]
  rw [mul_div_assoc', one_div, mul_comm ((capDenominator k Δ : ℚ)⁻¹), ← div_eq_mul_inv,
    ← div_self pos.ne' (a := (q : ℚ)), min_div_div_right pos.le, div_div, mul_comm (q : ℚ)]

/-- Fixed gain and cap add only a constant to the input bit length. -/
def thresholdWidth (k Δ p q : ℕ) : ℕ :=
  (2 ^ doublingExponent k Δ : ℕ).size + (capDenominator k Δ).size + p.size + q.size

/-- Fixed-parameter polynomial bill for the three arithmetic blocks. The two
output widths also bound the cost of copying the fraction to an output tape. -/
theorem binaryThreshold_cost (k Δ p q : ℕ) :
    let b := binaryThreshold k Δ p q
    let w := thresholdWidth k Δ p q
    b.value.num.size ≤ w ∧ b.value.den.size ≤ w ∧ b.work ≤ 3 * WordOp.charge w := by
  have ha := Generator.size_mul_bound (2 ^ doublingExponent k Δ) p
  have hd := Generator.size_mul_bound (capDenominator k Δ) q
  dsimp only [thresholdWidth]
  rw [endpoint_eq]
  simp only [binaryThreshold, WordOp.call, WordOp.output]
  refine ⟨?_, by omega, ?_⟩
  · rcases min_choice (2 ^ doublingExponent k Δ * p) q with h | h <;> rw [h] <;> omega
  · rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, add_mul, add_mul, one_mul]
    exact Nat.add_le_add (Nat.add_le_add (WordOp.charge_mono (by omega))
      (WordOp.charge_mono (by omega))) (WordOp.charge_mono (by omega))

end SpectralSoundness.Schedule

end
