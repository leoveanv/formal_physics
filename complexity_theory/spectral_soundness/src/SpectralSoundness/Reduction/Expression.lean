/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Log

/-!
# Fixed arithmetic on literal entries

A local check can reuse one complex input entry at several leaves. The index type records
addresses, not values. Substitution into the same tree serves two distinct purposes:

* `LiteralExpr.eval` denotes the exact complex entry.
* `LiteralExpr.evalRat` computes with rational real and imaginary parts, with no rounding
  at internal nodes. `LiteralExpr.toComplex_evalRat` identifies the result with substitution
  of the supplied pairs, not necessarily of the exact inputs.
* `LiteralExpr.fits_evalRat` bounds component numerator magnitudes and denominators by
  powers of two. Cross multiplication adds bit budgets; a complex product needs two
  products and one sum per component. The resulting bound is linear in input bit width
  for a fixed tree. It is not a running-time bound for a machine.

The precision estimate in `Reduction.Precision` compares the two substitutions.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

/-- A complex approximation with two independently reduced rational components. -/
structure RatPair where
  /-- Real part. -/
  re : ℚ
  /-- Imaginary part. -/
  im : ℚ

namespace RatPair

/-- Interpret the pair without any further rounding. -/
noncomputable def toComplex (z : RatPair) : ℂ := ⟨z.re, z.im⟩

/-- An inclusive magnitude budget for a reduced numerator and a positive denominator. -/
def component_fits (q : ℚ) (b : ℕ) : Prop := q.num.natAbs ≤ 2 ^ b ∧ q.den ≤ 2 ^ b

/-- Both components satisfy the same magnitude budget. -/
def fits (z : RatPair) (b : ℕ) : Prop := component_fits z.re b ∧ component_fits z.im b

-- Cancellation in rational normalization can only decrease each magnitude.
private theorem component_fits_normalize {n : ℤ} {d b : ℕ} (hd : d ≠ 0)
    (hn : n.natAbs ≤ 2 ^ b) (hd' : d ≤ 2 ^ b) : component_fits (Rat.normalize n d hd) b := by
  obtain ⟨g, hg, he, hf⟩ := Rat.normalize_num_den' n d hd
  rw [he, Int.natAbs_mul, Int.natAbs_natCast] at hn
  rw [hf] at hd'
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hg)).trans hn,
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hg)).trans hd'⟩

variable {x y : ℚ} {a b : ℕ}

/-- Increasing the magnitude budget preserves a component bound. -/
theorem component_fits.mono (hx : component_fits x a) (h : a ≤ b) : component_fits x b := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  exact ⟨hx.1.trans hp, hx.2.trans hp⟩

/-- A sign change needs no additional magnitude bits. -/
theorem component_fits.neg (hx : component_fits x a) : component_fits (-x) a := by
  simpa only [component_fits, Rat.neg_num, Rat.neg_den, Int.natAbs_neg] using hx

/-- The extra bit accommodates the sum of the two cross products. -/
theorem component_fits.add (hx : component_fits x a) (hy : component_fits y b) :
    component_fits (x + y) (a + b + 1) := by
  rw [Rat.add_def]
  apply component_fits_normalize
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
      pow_succ, pow_add, Nat.mul_two, Nat.mul_comm y.num.natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hx.2 hy.1)
  · rw [pow_succ, pow_add]
    exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_mul_of_pos_right _ (by decide))

/-- The unreduced products fit the sum of the two input budgets. -/
theorem component_fits.mul (hx : component_fits x a) (hy : component_fits y b) :
    component_fits (x * y) (a + b) := by
  rw [Rat.mul_def]
  apply component_fits_normalize
  · rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hx.1 hy.1
  · rw [pow_add]
    exact Nat.mul_le_mul hx.2 hy.2

/-- A larger common budget is valid for both components. -/
theorem fits.mono {z : RatPair} (hz : z.fits a) (h : a ≤ b) : z.fits b :=
  ⟨hz.1.mono h, hz.2.mono h⟩

end RatPair

/-- An entry template over addresses of complex input literals. -/
inductive LiteralExpr (α : Type) where
  /-- Read one complex entry, possibly referenced elsewhere too. -/
  | input (i : α)
  /-- A real rational constant, independent of all input entries. -/
  | rat (q : ℚ)
  /-- Sum of two entries. -/
  | add (x y : LiteralExpr α)
  /-- Additive inverse of an entry. -/
  | neg (x : LiteralExpr α)
  /-- Product of two entries. -/
  | mul (x y : LiteralExpr α)
  /-- Complex conjugation, used in adjoints. -/
  | conj (x : LiteralExpr α)

namespace LiteralExpr

variable {α : Type}

/-- Exact substitution, independent of any algorithm for reading the input entries. -/
noncomputable def eval (v : α → ℂ) : LiteralExpr α → ℂ
  | .input i => v i
  | .rat q => q
  | .add x y => eval v x + eval v y
  | .neg x => -eval v x
  | .mul x y => eval v x * eval v y
  | .conj x => star (eval v x)

/-- Compute the tree on supplied rational pairs, retaining all intermediate precision. -/
def evalRat (v : α → RatPair) : LiteralExpr α → RatPair
  | .input i => v i
  | .rat q => ⟨q, 0⟩
  | .add x y =>
    let a := evalRat v x
    let b := evalRat v y
    ⟨a.re + b.re, a.im + b.im⟩
  | .neg x =>
    let a := evalRat v x
    ⟨-a.re, -a.im⟩
  | .mul x y =>
    let a := evalRat v x
    let b := evalRat v y
    ⟨a.re * b.re + -(a.im * b.im), a.re * b.im + a.im * b.re⟩
  | .conj x =>
    let a := evalRat v x
    ⟨a.re, -a.im⟩

/-- Exactness of pair arithmetic relative to the supplied substitution. -/
theorem toComplex_evalRat (e : LiteralExpr α) (v : α → RatPair) :
    (e.evalRat v).toComplex = e.eval fun i ↦ (v i).toComplex := by
  induction e with
  | input => rfl
  | rat => simp [Complex.ext_iff, evalRat, eval, RatPair.toComplex]
  | add x y hx hy =>
    rw [eval, ← hx, ← hy]
    simp [Complex.ext_iff, evalRat, RatPair.toComplex]
  | mul x y hx hy =>
    rw [eval, ← hx, ← hy]
    simp [Complex.ext_iff, evalRat, RatPair.toComplex, sub_eq_add_neg]
  | neg x hx =>
    rw [eval, ← hx]
    simp [Complex.ext_iff, evalRat, RatPair.toComplex]
  | conj x hx =>
    rw [eval, ← hx]
    simp [Complex.ext_iff, evalRat, RatPair.toComplex, Complex.star_def]

/-- A template-only multiplier for the input magnitude budget plus one. -/
def widthFactor : LiteralExpr α → ℕ
  | .input _ => 1
  | .rat q => Nat.clog 2 (max q.num.natAbs q.den)
  | .add x y => widthFactor x + widthFactor y + 1
  | .neg x | .conj x => widthFactor x
  | .mul x y => 2 * (widthFactor x + widthFactor y) + 1

/-- For fixed syntax the rational output has linear bit width in the input bit width. -/
theorem fits_evalRat (e : LiteralExpr α) (v : α → RatPair) (b : ℕ)
    (hv : ∀ i, (v i).fits b) : (e.evalRat v).fits (e.widthFactor * (b + 1)) := by
  induction e with
  | input i =>
    rw [evalRat, widthFactor, one_mul]
    exact (hv i).mono (Nat.le_succ b)
  | rat q =>
    rw [evalRat, widthFactor]
    have h := Nat.le_pow_clog (by decide : 1 < 2) (max q.num.natAbs q.den)
    refine RatPair.fits.mono (a := Nat.clog 2 (max q.num.natAbs q.den)) ⟨?_, ?_⟩
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos b))
    · exact ⟨(le_max_left ..).trans h, (le_max_right ..).trans h⟩
    · exact ⟨Nat.zero_le _, Nat.one_le_pow _ _ (by decide)⟩
  | neg x hx => exact ⟨hx.1.neg, hx.2.neg⟩
  | conj x hx => exact ⟨hx.1, hx.2.neg⟩
  | add x y hx hy =>
    rw [evalRat, widthFactor, Nat.add_mul, Nat.add_mul, one_mul]
    exact (RatPair.fits.mono ⟨hx.1.add hy.1, hx.2.add hy.2⟩ (by omega))
  | mul x y hx hy =>
    rw [evalRat, widthFactor, Nat.add_mul, Nat.mul_assoc, Nat.add_mul, one_mul]
    exact RatPair.fits.mono ⟨(hx.1.mul hy.1).add (hx.2.mul hy.2).neg,
      (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩ (by omega)

end LiteralExpr

end SpectralSoundness.Reduction

end
