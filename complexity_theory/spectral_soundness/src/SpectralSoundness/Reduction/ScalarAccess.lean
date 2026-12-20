/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.InputProjector
public import SpectralSoundness.Reduction.Work
public import SpectralSoundness.Reduction.Precision
import Mathlib.Algebra.GroupWithZero.Idempotent
import Mathlib.Tactic.Linarith

/-!
# Canonical scalar words from approximate entries

The empty qubit register has one basis assignment. Idempotence forces its sole entry
to be zero or one, so even an absolute error of one quarter leaves the real part
strictly on the correct side of one half.

* `scalar_eq_zero_or_one` proves the dichotomy for the original projector.
* `RatPair.scalarBit` uses only the sign, a doubling and an unsigned comparison.
  `RatPair.scalarBit_work_le` prices these calls after the approximation is supplied.
* `RatPair.scalarBit_correct` certifies the singleton word at precision two.
  `inputProjector_scalarBit` verifies its global interpretation on any register.

No equality test on exact complex numbers or evaluator for arbitrary words is needed.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

variable {P : QuditOperator 2 (Fin 0)}

/-- There is only one entry to inspect, and the scalar field has no other idempotents. -/
theorem scalar_eq_zero_or_one (hP : IsOrthogonalProjector P) : P = 0 ∨ P = 1 := by
  have h : IsIdempotentElem (P default default) := by
    have e := congrArg (fun A : QuditOperator 2 (Fin 0) ↦ A default default) hP.2
    change (P * P) default default = P default default at e
    rw [Matrix.mul_apply, Fintype.sum_eq_single default
      (fun i hi ↦ (hi (Subsingleton.elim i default)).elim)] at e
    exact e
  -- Both axes are singletons, including when the ambient register has unused wires.
  rcases h.eq_zero_or_one with h | h
  · left
    exact Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.zero_apply, h]
  · right
    exact Matrix.ext fun i j ↦ by
      rw [Subsingleton.elim i default, Subsingleton.elim j default, Matrix.one_apply_eq, h]

namespace RatPair

/-- Classify a supplied pair by comparing the denominator with twice the numerator
magnitude. The sign veto excludes negative entries; no imaginary bits are needed. -/
def scalarBit (z : RatPair) : Priced Bool :=
  let n := z.re.num.natAbs
  let twice := WordOp.call .add n n
  let test := WordOp.call .cmp z.re.den twice.value.1
  ⟨decide (0 ≤ z.re.num) && decide (test.value.1 = 1), twice.work + test.work⟩

/-- The unsigned implementation with its sign test realizes a strict real threshold. -/
theorem scalarBit_eq_true_iff (z : RatPair) :
    z.scalarBit.value = true ↔ 1 / 2 < z.toComplex.re := by
  have hd : 0 < (z.re.den : ℝ) := Nat.cast_pos.mpr z.re.den_pos
  change (decide (0 ≤ z.re.num) &&
    decide ((decide (z.re.den < z.re.num.natAbs + z.re.num.natAbs)).toNat = 1)) = true ↔ _
  simp only [Bool.and_eq_true, Bool.toNat_eq_one, decide_eq_true_eq, toComplex, Rat.cast_def,
    div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hd, one_mul]
  have ht : (0 ≤ z.re.num ∧ z.re.den < z.re.num.natAbs + z.re.num.natAbs) ↔
      (z.re.den : ℤ) < z.re.num * 2 := by omega
  rw [ht]
  norm_cast

/-- Inclusive magnitude bounds cost one extra bit, and doubling can cause one carry.
Both isolated calls include their sign and copy allowances. -/
theorem scalarBit_work_le {z : RatPair} {b : ℕ} (hz : z.fits b) :
    z.scalarBit.work ≤ WordOp.charge (b + 1) + WordOp.charge (b + 2) := by
  have hn := (Nat.size_le_size hz.1.1).trans Nat.size_pow.le
  have hd := (Nat.size_le_size hz.1.2).trans Nat.size_pow.le
  have ht : (z.re.num.natAbs + z.re.num.natAbs).size ≤ b + 2 := by
    refine (Nat.size_le_size ?_).trans (Nat.size_pow (n := b + 1)).le
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add hz.1.1 hz.1.1
  exact Nat.add_le_add (WordOp.call_le .add hn hn)
    (WordOp.call_le .cmp (hd.trans (Nat.le_succ _)) ht)

/-- Two bits of absolute precision suffice to produce the legal one-bit word with
the exact scalar meaning, including at the endpoints of the error interval. -/
theorem scalarBit_correct {z : RatPair} (hP : IsOrthogonalProjector P)
    (hz : ‖z.toComplex - P default default‖ ≤ dyadicError 2) :
    ([z.scalarBit.value] = [false] ∧ P = 0) ∨ ([z.scalarBit.value] = [true] ∧ P = 1) := by
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans hz)
  rw [Complex.sub_re, dyadicError] at h
  rcases scalar_eq_zero_or_one hP with rfl | rfl
  · rw [Matrix.zero_apply, Complex.zero_re] at h
    have ht : ¬ z.scalarBit.value = true := by
      rw [scalarBit_eq_true_iff]
      linarith only [h.2]
    exact Or.inl ⟨by simp [ht], rfl⟩
  · rw [Matrix.one_apply_eq, Complex.one_re] at h
    have ht : z.scalarBit.value = true := by
      rw [scalarBit_eq_true_iff]
      linarith only [h.1]
    exact Or.inr ⟨by rw [ht], rfl⟩

end RatPair

/-- The scalar branch of the input decoder acts on the entire register, with the
same choice of zero or identity as the original empty-register projector. -/
theorem inputProjector_scalarBit {Γ : LocalLiteralLanguage} {k Δ n : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (i : Fin H.M) (hi : (H.arity i).val = 0)
    {z : RatPair} (hw : H.word i = [z.scalarBit.value]) (hP : IsOrthogonalProjector P)
    (hz : ‖z.toComplex - P default default‖ ≤ dyadicError 2) :
    (P = 0 ∧ (inputProjector H i).val = 0) ∨ (P = 1 ∧ (inputProjector H i).val = 1) := by
  rcases RatPair.scalarBit_correct hP hz with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact Or.inl ⟨rfl, by simp [inputProjector, hi, hw.trans h]⟩
  · exact Or.inr ⟨rfl, by simp [inputProjector, hi, hw.trans h]⟩

end SpectralSoundness.Reduction

end
