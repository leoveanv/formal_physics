/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers

/-!
# Binary Euclid and rational normalization

* `gcd` runs two remainder calls per bit of the first operand. A round
  preserves the gcd and never increases either operand. If neither remainder
  vanishes, the first operand loses at least one bit. A zero in either slot
  freezes the pair, so the final sum gives the gcd without a stopping test.
* `normalize` divides both magnitudes by that gcd and retains the numerator's
  sign, producing the canonical fraction used by exact rational arithmetic.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction Complexity Generator

variable {I : Type} {x : I → Bits} {a b : I → ℕ} {u : I → ℤ}

-- Since a % 0 = a, the two divisions together fix both terminal orientations.
private def euclidRound (p : ℕ × ℕ) : ℕ × ℕ :=
  let r := p.2 % p.1
  (p.1 % r, r)

-- A nonzero remainder r below a leaves a % r below r and at most a - r.
private theorem round_bound {a b k : ℕ} (h : a < 2 ^ (k + 1) ∨ b = 0) :
    a % (b % a) < 2 ^ k ∨ b % a = 0 := by
  rcases h with h | rfl
  · by_cases ha : a = 0
    · simp [ha]
    by_cases hr : b % a = 0
    · exact Or.inr hr
    have le := (Nat.mod_lt b (Nat.pos_of_ne_zero ha)).le
    have lt := Nat.mod_lt a (Nat.pos_of_ne_zero hr)
    have sub := (Nat.mod_eq_sub_mod le).le.trans (Nat.mod_le ..)
    rw [pow_succ] at h
    omega
  · exact Or.inr (Nat.zero_mod _)

-- With no bits left to process, at least one slot must be zero.
private theorem rounds_sum (a b k : ℕ) (h : a < 2 ^ k ∨ b = 0) :
    (euclidRound^[k] (a, b)).1 + (euclidRound^[k] (a, b)).2 = a.gcd b := by
  induction k generalizing a b with
  | zero =>
    have zero : a = 0 ∨ b = 0 := by simpa using h
    rcases zero with rfl | rfl <;> simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Nat.gcd_rec a b, Nat.gcd_rec (b % a) a]
    exact ih _ _ (round_bound h)

private def operands (p : ℕ × ℕ) : Bits := pack p.1.bits p.2.bits

-- Each output is a remainder of the dividend in the same slot.
private theorem rounds_length (p : ℕ × ℕ) (k : ℕ) :
    (operands (euclidRound^[k] p)).length ≤ (operands p).length := by
  induction k generalizing p with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine (ih _).trans ?_
    simp only [operands, euclidRound, pack_length, Nat.size_eq_bits_len]
    exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.size_le_size (Nat.mod_le ..))) _)
      (Nat.size_le_size (Nat.mod_le ..))

-- Read a saved word more than once without rerunning the program that produced it.
private theorem with_word {y z : I → Bits} (h : Feasible x y)
    (next : Feasible y y → Feasible y z) : Feasible x z :=
  h.trans (next (id y))

-- Only the pair is used by a round; the repetition machinery supplies its clock.
private theorem run_round {p : I → ℕ × ℕ} (h : Feasible x (fun i ↦ operands (p i))) :
    Feasible x (fun i ↦ operands (euclidRound (p i))) := by
  refine with_word (h.fst.pair (h.snd.mod h.fst)) fun saved ↦ ?_
  exact (saved.fst.mod saved.snd).pair saved.snd

/-- Compute the gcd of binary inputs, including the all-zero pair, in polynomial bit work. -/
theorem gcd (h : Feasible x (fun i ↦ (a i).bits)) (k : Feasible x (fun i ↦ (b i).bits)) :
    Feasible x (fun i ↦ ((a i).gcd (b i)).bits) := by
  let time (i : I) := (a i).size
  let cfg (i : I) (j : ℕ) := operands (euclidRound^[j] (a i, b i))
  have count : Feasible x (fun i ↦ tally (time i)) :=
    h.length.congr fun i ↦ congrArg tally (Nat.size_eq_bits_len (a i))
  have result : Feasible x (fun i ↦ cfg i (time i)) := by
    refine repeat_with cfg count (h.pair k) ?_ ?_
    · refine ((h.pair k).growth.reindex (fun v : Visit time ↦ v.1)).of_le ?_
      exact fun v ↦ rounds_length (a v.1, b v.1) v.2.val
    · let domain := fun v : (i : I) × Fin (time i) ↦
        pack (x v.1) (pack (tally v.2.val) (cfg v.1 v.2.val))
      refine (run_round (id domain).snd.snd).congr fun v ↦ ?_
      simp only [cfg, Function.iterate_succ_apply']
  refine with_word result fun final ↦ ?_
  exact (final.fst.add final.snd).congr fun i ↦
    congrArg Nat.bits (rounds_sum _ _ _ (Or.inl (Nat.lt_size_self (a i))))

-- The common divisor is positive even at zero numerator. Exact division commutes
-- with magnitude, and positive division preserves the strict negativity test.
private theorem normalized_word (u : ℤ) (b : ℕ) (nz : b ≠ 0) :
    fraction (Rat.normalize u b nz) =
      pack (decide (u < 0) :: (u.natAbs / u.natAbs.gcd b).bits) (b / u.natAbs.gcd b).bits := by
  have pos := Int.natCast_pos.mpr (Nat.gcd_pos_of_pos_right u.natAbs (Nat.pos_of_ne_zero nz))
  have dvd : (u.natAbs.gcd b : ℤ) ∣ u := Int.natCast_dvd.mpr (Nat.gcd_dvd_left ..)
  have sign : u / (u.natAbs.gcd b : ℤ) < 0 ↔ u < 0 :=
    ⟨fun h ↦ lt_of_not_ge fun hu ↦ h.not_ge (Int.ediv_nonneg hu pos.le),
      fun h ↦ Int.ediv_neg_of_neg_of_pos h pos⟩
  simp only [fraction, signed, Rat.num_normalize, Rat.den_normalize, sign,
    Int.natAbs_ediv_of_dvd dvd, Int.natAbs_natCast]

/-- Cancel the common factor of a signed numerator and a positive binary denominator. -/
theorem normalize (h : Feasible x (fun i ↦ signed (u i))) (k : Feasible x (fun i ↦ (b i).bits))
    (nz : ∀ i, b i ≠ 0) :
    Feasible x (fun i ↦ fraction (Rat.normalize (u i) (b i) (nz i))) := by
  refine with_word (h.pair k) fun input ↦ ?_
  refine with_word (input.pair (input.fst.magnitude.gcd input.snd)) fun saved ↦ ?_
  have num := saved.fst.fst
  have den := saved.fst.snd
  have g := saved.snd
  exact ((num.sign.cons_bit (num.magnitude.div g)).pair (den.div g)).congr fun i ↦
    (normalized_word (u i) (b i) (nz i)).symm

end SpectralSoundness.Compute.Feasible

end
