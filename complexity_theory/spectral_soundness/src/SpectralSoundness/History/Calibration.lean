/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Nat.Size
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# An integer stopping bound for verification copies

Suppose a padded construction has size at most C times the dth power
of one plus circuit length and copy count. Choose an odd number of copies
affine in the binary length of the circuit length. Half the resulting
exponent absorbs the polynomial in the copy count; the other half covers
the circuit. Consequently the search over odd counts can stop without
evaluating real probabilities. The polynomial bound for a particular
circuit construction is a separate obligation.
-/

public section

namespace SpectralSoundness.History

open Filter

-- Only this fixed cutoff uses an asymptotic argument.
private theorem eventual_power (K d : ℕ) :
    ∃ B : ℕ, ∀ v ≥ B, K * v ^ d ≤ 2 ^ v := by
  have limit := (tendsto_pow_const_div_const_pow_of_one_lt d
    (by norm_num : (1 : ℝ) < 2)).const_mul (K : ℝ)
  rw [mul_zero] at limit
  obtain ⟨B, h⟩ := eventually_atTop.mp (limit.eventually_le_const zero_lt_one)
  refine ⟨B, fun v hv ↦ ?_⟩
  have bound := h v hv
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at bound
  exact_mod_cast bound

private theorem scale (L v : ℕ) (hv : 1 ≤ v) :
    L + (36 * v + 1) + 1 ≤ 39 * v * 2 ^ L.size := by
  have h := Nat.lt_size_self L
  have a : 2 ^ L.size ≤ v * 2 ^ L.size := Nat.le_mul_of_pos_left _ hv
  have b : v ≤ v * 2 ^ L.size := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [Nat.mul_assoc]
  omega

/-- A fixed offset suffices for all input lengths, including zero. The test uses
the actual size n, which need not be monotone in the number of copies. -/
theorem odd_stopping_bound (C d : ℕ) :
    ∃ B : ℕ, ∀ L : ℕ,
      let m := 36 * (B + L.size * (d * 6)) + 1
      Odd m ∧ ∀ n : ℕ, n ≤ C * (L + m + 1) ^ d → n ^ 6 ≤ 2 ^ (m / 18) := by
  obtain ⟨b, hb⟩ := eventual_power (C ^ 6 * 39 ^ (d * 6)) (d * 6)
  refine ⟨b + 1, ?_⟩
  intro L m
  let v := b + 1 + L.size * (d * 6)
  have shape : m = 36 * v + 1 := rfl
  refine ⟨Nat.odd_iff.mpr (by omega), ?_⟩
  intro n hn
  have size := scale L v (by unfold v; omega)
  rw [shape] at hn
  have small := hb v (by unfold v; omega)
  have large := Nat.pow_le_pow_right (Nat.two_pow_pos 1)
    (show L.size * (d * 6) ≤ v by unfold v; omega)
  calc
    n ^ 6 ≤ (C * (39 * v * 2 ^ L.size) ^ d) ^ 6 :=
      Nat.pow_le_pow_left (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))) _
    _ = (C ^ 6 * 39 ^ (d * 6) * v ^ (d * 6)) * 2 ^ (L.size * (d * 6)) := by
      rw [mul_pow, ← pow_mul, mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_assoc, mul_assoc]
    _ ≤ 2 ^ v * 2 ^ v := Nat.mul_le_mul small large
    _ = 2 ^ (m / 18) := by rw [← pow_add, show m / 18 = v + v by omega]

end SpectralSoundness.History

end
