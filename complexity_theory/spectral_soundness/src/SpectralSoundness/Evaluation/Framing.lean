/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.EvaluationCost

/-!
# Paying for rational stack records

The postfix evaluator writes a signed, self-delimiting record for each result.
`load_frame` pays for both signs and the four prefixed magnitudes from the linear
copy allowance in the word charge. Each final division in a rational reduction
has an input at least as wide as its quotient. Hence the two final additions in
`pairAdd_frame` and `pairMul_frame` already cover a load of the result, without
any prior bound on the operands.
-/

public section

namespace SpectralSoundness.Reduction.Arithmetic

open WordOp

/-- The copy allowance covers the entire record, including prefixes for zero magnitudes. -/
theorem load_frame (z : RatPair) : (load z).value.word.length ≤ (load z).work := by
  rw [RatPair.word_length]
  simp only [load, move, charge]
  omega

-- Restoring the sign of a quotient cannot increase its magnitude.
private theorem sign_bound (n : ℤ) (a : ℕ) : (applySign n a).natAbs ≤ a := by
  unfold applySign
  split_ifs <;> omega

-- The dividend alone supplies enough width for a copy of the quotient.
private theorem quotient_charge (a b : ℕ) {z : ℕ} (h : z ≤ a / b) :
    charge z.size ≤ (call .div a b).work :=
  charge_mono ((Nat.size_le_size (h.trans (Nat.div_le_self a b))).trans (Nat.le_max_left ..))

-- Whichever component determines the move price, its division pays that price.
private theorem move_reduce_le (n : ℤ) (d : ℕ) (hd : d ≠ 0) :
    move (reduce n d hd).value ≤ (reduce n d hd).work := by
  simp only [move, reduce, parts, charge_mono.map_max]
  refine max_le ?_ ?_
  · exact (quotient_charge n.natAbs _ (sign_bound n _)).trans
      ((Nat.le_add_left ..).trans (Nat.le_add_right ..))
  · exact (quotient_charge d _ le_rfl).trans (Nat.le_add_left ..)

private theorem move_add_le (x y : ℚ) : move (add x y).value ≤ (add x y).work := by
  simp only [add]
  exact (move_reduce_le ..).trans (Nat.le_add_left ..)

/-- The real and imaginary sums pay for the record of their reduced results. -/
theorem pairAdd_frame (x y : RatPair) :
    (pairAdd x y).value.word.length ≤ (pairAdd x y).work :=
  (load_frame (pairAdd x y).value).trans (Nat.add_le_add (move_add_le ..) (move_add_le ..))

/-- The two final sums suffice, leaving all four product charges unused for framing. -/
theorem pairMul_frame (x y : RatPair) :
    (pairMul x y).value.word.length ≤ (pairMul x y).work := by
  refine (load_frame (pairMul x y).value).trans ?_
  simp only [load, pairMul]
  exact Nat.add_le_add ((move_add_le ..).trans (Nat.le_add_left ..)) (move_add_le ..)

end SpectralSoundness.Reduction.Arithmetic
