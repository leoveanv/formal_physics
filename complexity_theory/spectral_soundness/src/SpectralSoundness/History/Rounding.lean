/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Values
import SpectralSoundness.Compute.Fraction

/-!
# Canonical answers for unary-history entries

The history catalog chooses a component once; only the unary precision varies at run time.
The rational components are exact constants. For the remaining magnitude, scaling the
square root by a power of two brackets it between the integer ceiling and its predecessor.
Doubling this interval gives an integer midpoint with error at most one.

* `midpoint_error` rescales that bound to the entry component.
* `midpoint_feasible` computes the reduced fraction using the bit-machine root routine.
* `component_reader` handles both signs without comparing real numbers at run time.
* `entry_reader` emits the canonical rational-pair word within the complex error budget.
-/

public section

namespace SpectralSoundness.History

open Compute Reduction Complexity

-- Twice the ceiling minus one is at distance at most one from twice the real root.
private theorem doubled_root_error (n : ℕ) (hn : 0 < n) :
    |((2 * ceilRoot n - 1 : ℕ) : ℝ) - 2 * Real.sqrt n| ≤ 1 := by
  have sq := le_ceilRoot_sq n
  have hr : 0 < ceilRoot n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at sq
    simp [hn.ne'] at sq
  have upper : Real.sqrt n ≤ ceilRoot n :=
    (Real.sqrt_le_left (by positivity)).2 (by exact_mod_cast sq)
  -- The integer floor also bounds the predecessor when the radicand is a square.
  have lower : (n.sqrt : ℝ) ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' n)
  have step : (ceilRoot n : ℝ) ≤ n.sqrt + 1 := by
    exact_mod_cast (show ceilRoot n ≤ n.sqrt + 1 by unfold ceilRoot; split <;> omega)
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * ceilRoot n), Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_one, abs_le]
  constructor
  · linarith only [upper]
  · linarith only [lower, step]

/-- Three extra denominator bits cover both the quarter scale and midpoint doubling. -/
theorem midpoint_error (p : ℕ) :
    |(midpoint p : ℝ) - Real.sqrt 2 / 4| ≤ 1 / 2 ^ (p + 3) := by
  have h4 : (4 : ℝ) ^ p = (2 ^ p) ^ 2 := by
    rw [pow_right_comm]
    norm_num
  have scale : 2 ^ (p + 3) * (Real.sqrt 2 / 4) = 2 * Real.sqrt (↑(2 * 4 ^ p : ℕ)) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), h4, Real.sqrt_sq (by positivity), pow_add]
    ring
  have pos : 0 < (2 : ℝ) ^ (p + 3) := by positivity
  simp only [midpoint, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  rw [div_sub' pos.ne', abs_div, abs_of_pos pos, div_le_div_iff_of_pos_right pos, scale]
  exact doubled_root_error _ (by positivity)

/-- Compute the dyadic midpoint in working format, including rational normalization. -/
theorem midpoint_feasible : Feasible tally (fun p ↦ fraction (midpoint p)) := by
  have hp : Feasible tally (fun p ↦ tally p) := Feasible.id _
  -- Square the binary power of two rather than forming an exponential unary counter.
  have h4 : Feasible tally (fun p ↦ (4 ^ p : ℕ).bits) := by
    refine (hp.two_pow.pow 2).congr fun p ↦ ?_
    rw [pow_right_comm]
    rfl
  have two := Feasible.const tally (2 : ℕ).bits
  have num := (two.mul (two.mul h4).root).sub (.const _ (1 : ℕ).bits)
  have den := (hp.tally_add (.const _ (tally 3))).two_pow
  refine (num.of_nat.normalize den (fun _ ↦ by positivity)).congr fun p ↦ ?_
  simp only [Rat.normalize_eq_mkRat, Rat.mkRat_eq_div, Int.cast_natCast, Nat.cast_pow,
    Nat.cast_ofNat, midpoint]

-- A fixed rational contributes no approximation error at any precision.
private theorem rational_reader (q : ℚ) :
    ∃ f : ℕ → ℚ, Feasible tally (fun p ↦ fraction (f p)) ∧
      ∀ p : ℕ, |(f p : ℝ) - q| ≤ 1 / 2 ^ (p + 3) := by
  refine ⟨fun _ ↦ q, Feasible.const _ _, fun p ↦ ?_⟩
  rw [sub_self, abs_zero]
  positivity

/-- Each catalog component selects a fixed program on the unary precision. -/
theorem component_reader {x : ℝ} (h : allowed x) :
    ∃ f : ℕ → ℚ, Feasible tally (fun p ↦ fraction (f p)) ∧
      ∀ p : ℕ, |(f p : ℝ) - x| ≤ 1 / 2 ^ (p + 3) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using rational_reader 0
  · simpa using rational_reader 1
  · simpa using rational_reader (-1)
  · simpa using rational_reader (1 / 2)
  · simpa using rational_reader (-(1 / 2))
  · exact ⟨midpoint, midpoint_feasible, midpoint_error⟩
  · refine ⟨fun p ↦ -midpoint p, midpoint_feasible.neg_rat, fun p ↦ ?_⟩
    rw [Rat.cast_neg, neg_sub_neg, abs_sub_comm]
    exact midpoint_error p

/-- Emit both signs and the four canonical magnitudes, with total error at most two to
the negative requested precision. -/
theorem entry_reader {z : ℂ} (h : allowed z.re ∧ allowed z.im) :
    ∃ f : ℕ → RatPair, Feasible tally (fun p ↦ (f p).word) ∧
      ∀ p : ℕ, ‖(f p).toComplex - z‖ ≤ dyadicError p := by
  obtain ⟨r, hr, er⟩ := component_reader h.1
  obtain ⟨i, hi, ei⟩ := component_reader h.2
  refine ⟨fun p ↦ ⟨r p, i p⟩, Feasible.emit_pair (hr.pair hi), fun p ↦ ?_⟩
  -- The sum of the two component errors bounds the complex norm.
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add (er p) (ei p)).trans ?_)
  rw [dyadicError, pow_add]
  field_simp
  norm_num

end SpectralSoundness.History

end
