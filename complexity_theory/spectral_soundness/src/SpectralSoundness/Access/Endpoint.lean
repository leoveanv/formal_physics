/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Interface
public import SpectralSoundness.Amplification.Endpoint
public import SpectralSoundness.Compute.Natural
import SpectralSoundness.Compute.Choice

/-!
# Binary promise endpoints at fixed gain

* `endpoint_machine` saves the scaled numerator before comparison, then prints
  the smaller word and the scaled denominator without reducing the fraction.
* `endpoint_value` identifies the resulting ratio with the capped real threshold.
  Division is only part of this interpretation, not a machine instruction.
-/

public section

namespace SpectralSoundness.Access

open Compute Schedule

/-- One clocked bit program per gain and schedule handles all binary fractions. -/
theorem endpoint_machine (k Δ gain : ℕ) :
    ∃ S : PolyTime, ∀ p q : ℕ, 0 < q →
      call S (Compute.pack p.bits q.bits) =
        some (Compute.pack (min (gain * p) q).bits (Schedule.capDenominator k Δ * q).bits) := by
  let tape := fun v : ℕ × ℕ ↦ pack v.1.bits v.2.bits
  have left := (Feasible.id tape).fst
  have right := (Feasible.id tape).snd
  have scale := ((Feasible.const tape gain.bits).mul left).pair right
  -- The second stage sees the saved product both as a comparison operand and as data.
  have smaller : Feasible tape (fun v ↦ (min v.1 v.2).bits) := by
    refine ((left.lt right).select left right).congr fun v ↦ ?_
    split
    · next h => rw [min_eq_left h.le]
    · next h => rw [min_eq_right (not_lt.mp h)]
  have den := (Feasible.const tape (capDenominator k Δ).bits).mul right
  have finish := (smaller.pair den).reindex fun v : ℕ × ℕ ↦ (gain * v.1, v.2)
  obtain ⟨S, run⟩ := (scale.trans finish).compile
  exact ⟨S, fun p q _ ↦ run (p, q)⟩

/-- For a positive denominator, comparison before division implements saturation at one. -/
theorem endpoint_value (k Δ gain p q : ℕ) (hq : 0 < q) :
    (min (gain * p) q : ℕ) / ((capDenominator k Δ * q : ℕ) : ℝ) =
      (cap k Δ : ℝ) * min (gain * (p / (q : ℝ))) 1 := by
  have pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [Nat.cast_min, Nat.cast_mul, Nat.cast_mul, cap_real, one_div, inv_mul_eq_div,
    div_mul_eq_div_div_swap, mul_div_assoc', ← min_div_div_right pos.le, div_self pos.ne']

end SpectralSoundness.Access

end
