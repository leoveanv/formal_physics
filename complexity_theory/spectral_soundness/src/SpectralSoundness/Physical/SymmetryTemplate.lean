/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.SymmetryEntry
public import SpectralSoundness.Reduction.PacketExpressions
import Mathlib.Data.Rat.Lemmas

/-!
# Single-leaf templates for physical symmetry rejection

The product of orbit coefficients is either zero or the reciprocal of an integer D.
Subtracting from a diagonal entry changes the numerator to D minus one on a match;
off the diagonal it only changes sign. Both parts of the reduced fraction are thus
bounded by D, without building an expression tree over all wires.

* `symmetryTemplate` stores a rational leaf at every pair of physical basis words.
* `eval_symmetryTemplate` identifies the result with the actual projector at every input.
* `within_symmetryTemplate` gives a bound for vertices, pairs and loops using only the
  packet count and role parameter. The same bound applies to the empty support.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Reduction

variable {N G B g : ℕ} {F I α : Type} (p : Plan N G B g F I) (S : Finset (Fin N))

/-- The selected permutation group has order at most the factorial of the number of
slots in two sites, even when some wires have no selected slots at all. -/
theorem symmetryDenominator_le (hS : S.card ≤ 2) :
    p.symmetryDenominator S ≤ (2 * B * (2 * G - 1)).factorial := by
  refine (Nat.le_of_dvd (Nat.factorial_pos _) (p.symmetryDenominator_dvd_factorial S)).trans ?_
  exact Nat.factorial_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS))

-- Subtracting a fraction from a Kronecker delta never increases its denominator.
-- Here the pass numerator is zero or one, so even the new numerator fits that denominator.
private theorem delta_sub_le (q a : ℚ) (hq : q.num = 0 ∨ q.num = 1) (ha : a = 0 ∨ a = 1) :
    max (a - q).num.natAbs (a - q).den ≤ q.den := by
  have hp := q.den_pos
  rcases ha with rfl | rfl
  · rw [zero_sub, Rat.neg_num, Rat.neg_den, Int.natAbs_neg]
    omega
  · have hd : (1 - q).den = q.den := by
      simpa only [Nat.cast_one] using Rat.natCast_sub_den 1 q
    have hn : (1 - q).num = (q.den : ℤ) - q.num := by
      apply mul_right_cancel₀ (Int.ofNat_ne_zero.mpr q.den_ne_zero)
      simpa only [Rat.one_num, Rat.one_den, Nat.cast_one, mul_one, one_mul, hd] using
        Rat.sub_num_den' 1 q
    rw [hd, hn]
    omega

variable [Fintype F] [DecidableEq F]

/-- The actual reject fraction costs no more than the product of the block factorials.
This estimate still uses the exact support, before imposing the two-site bound. -/
theorem symmetryRejectEntry_le (u v : ↥S → Fin p.dimension) :
    max (p.symmetryRejectEntry S u v).num.natAbs (p.symmetryRejectEntry S u v).den ≤
      p.symmetryDenominator S := by
  have hp := p.symmetryDenominator_pos S
  let q := p.symmetryAcceptEntry S u v
  have hq : (q.num = 0 ∨ q.num = 1) ∧ q.den ≤ p.symmetryDenominator S := by
    unfold q
    rw [symmetryAcceptEntry_eq]
    split
    · exact ⟨Or.inr (Rat.inv_natCast_num_of_pos hp), (Rat.inv_natCast_den_of_pos hp).le⟩
    · exact ⟨Or.inl rfl, hp⟩
  have hd := (ite_eq_or_eq (u = v) (1 : ℚ) 0).symm
  exact (delta_sub_le q _ hq.1 hd).trans hq.2

/-- No literal address is read, so this template works over any input variable type. -/
@[expose] def symmetryTemplate : MatrixTemplate α (↥S → Fin p.dimension) :=
  MatrixTemplate.rational (p.symmetryRejectEntry S)

/-- Substitution returns the original local rejection matrix, not its embedded version. -/
theorem eval_symmetryTemplate (z : α → ℂ) :
    (p.symmetryTemplate S).eval z = p.symmetryReject S :=
  Matrix.ext (p.symmetryRejectEntry_cast S)

/-- A common width and numerator budget for every symmetry table on at most two sites. -/
@[expose] def symmetryEntryBound (G B : ℕ) : EntryBound :=
  let d := (2 * B * (2 * G - 1)).factorial
  ⟨Nat.clog 2 d, d⟩

/-- The site count and number of input rows do not enter either scalar estimate. -/
theorem within_symmetryTemplate (hS : S.card ≤ 2) :
    (p.symmetryTemplate (α := α) S).Within (symmetryEntryBound G B) := by
  intro u v
  have h := (p.symmetryRejectEntry_le S u v).trans (p.symmetryDenominator_le S hS)
  exact ⟨Nat.clog_mono_right _ h, (le_max_left _ _).trans h⟩

end SpectralSoundness.Physical.Plan

end
