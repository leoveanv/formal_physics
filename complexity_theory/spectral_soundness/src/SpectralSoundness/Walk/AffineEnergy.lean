/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import SpectralSoundness.Expanders.AffineSquare.Fourier
import SpectralSoundness.Walk.Displacement
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Linarith

/-!
# Forward energies on the affine square

The Fourier bound of `Expanders.AffineSquare.hlwAffineExpander` concerns doubled shears,
not the unit shears of the base walk. The two walks are compared using the same real
function on the same square, with counting measure in both cases.

* `affineEnergy` adds the squared differences for the four forward affine labels.
* `le_affineEnergy` pairs those labels with their inverses. Multiplying the normalized
  Laplacian bound by eight gives a lower bound of half the squared counting norm.
* `affineEnergy_le` compares the two labels on each axis with one translation and
  one unit shear, without using the mean-zero assumption.

All labels count separately. In particular, when the side is two the doubled shears
are identities and each translation is its own inverse. The same calculation applies.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {n : ℕ}

-- Holding the other coordinate fixed makes each move an ordinary cyclic translation.
private def shiftX (d : ZMod n → ZMod n) : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
  Equiv.prodCongrLeft fun y ↦ Equiv.addRight (d y)

private def shiftY (d : ZMod n → ZMod n) : ZMod n × ZMod n ≃ ZMod n × ZMod n :=
  Equiv.prodCongrRight fun x ↦ Equiv.addRight (d x)

private lemma shiftX_apply (d : ZMod n → ZMod n) (v : ZMod n × ZMod n) :
    shiftX d v = (v.1 + d v.2, v.2) := rfl

private lemma shiftY_apply (d : ZMod n → ZMod n) (v : ZMod n × ZMod n) :
    shiftY d v = (v.1, v.2 + d v.1) := rfl

variable [NeZero n]

/-- Unnormalized forward energy of the doubled shears, with and without a final
unit translation on the changed coordinate. The order follows the Fourier bound. -/
@[expose] noncomputable def affineEnergy (f : ZMod n × ZMod n → ℝ) : ℝ :=
  ∑ v : ZMod n × ZMod n,
    ((f (v.1 + 2 * v.2, v.2) - f v) ^ 2 + (f (v.1, v.2 + 2 * v.1) - f v) ^ 2 +
      (f (v.1 + 2 * v.2 + 1, v.2) - f v) ^ 2 + (f (v.1, v.2 + 2 * v.1 + 1) - f v) ^ 2)

-- Register the four explicit moves as permutations so their reverse labels are available.
private lemma affineEnergy_eq (f : ZMod n × ZMod n → ℝ) :
    affineEnergy f = moveEnergy f (shiftX (2 * ·)) + moveEnergy f (shiftY (2 * ·)) +
      moveEnergy f (shiftX (fun y ↦ 2 * y + 1)) + moveEnergy f (shiftY (fun x ↦ 2 * x + 1)) := by
  simp only [affineEnergy, moveEnergy, shiftX_apply, shiftY_apply, add_assoc, sum_add_distrib]

-- Converting a one-sided Rayleigh bound costs exactly the degree, not twice the degree.
private lemma half_le_eight_mul_sub {q r : ℝ} (h : r ≤ 15 / 16 * q) :
    1 / 2 * q ≤ 8 * (q - r) := by
  linarith only [h]

/-- The normalized affine-square upper bound gives a gap of one half for the four
forward energies. No estimate on the negative end of the spectrum is needed. -/
theorem le_affineEnergy (m : ℕ) (f : ZMod (m + 2) × ZMod (m + 2) → ℝ)
    (hf : ∑ v, f v = 0) : (1 / 2 : ℝ) * ∑ v, f v ^ 2 ≤ affineEnergy f := by
  rw [affineEnergy_eq, four_moveEnergy_eq]
  apply half_le_eight_mul_sub
  refine le_trans (le_of_eq ?_) (Expanders.AffineSquare.hlwAffineExpander (m + 1) f hf)
  -- Match the labelled sum, including all four inverse labels, point by point.
  apply sum_congr rfl
  rintro ⟨x, y⟩ _
  simp only [shiftX, shiftY, Equiv.prodCongrLeft_symm, Equiv.prodCongrRight_symm,
    Equiv.prodCongrLeft_apply, Equiv.prodCongrRight_apply, Function.comp_apply,
    Equiv.coe_addRight, Equiv.addRight_symm_apply, ← sub_eq_add_neg, sub_add_eq_sub_sub]
  simp [Fin.sum_univ_succ, add_assoc]

/-- On each axis the longer moves are a double unit shear and its translate.
Adding the two pair comparisons gives the factor nine for the entire square. -/
theorem affineEnergy_le (f : ZMod n × ZMod n → ℝ) :
    affineEnergy f ≤ 9 * ∑ v : ZMod n × ZMod n,
      ((f (v.1 + 1, v.2) - f v) ^ 2 + (f (v.1, v.2 + 1) - f v) ^ 2 +
        (f (v.1 + v.2, v.2) - f v) ^ 2 + (f (v.1, v.2 + v.1) - f v) ^ 2) := by
  have hx := moveEnergy_pair_le f (shiftX id) (shiftX fun _ ↦ 1)
  have hy := moveEnergy_pair_le f (shiftY id) (shiftY fun _ ↦ 1)
  simp only [moveEnergy, Equiv.trans_apply, shiftX_apply, shiftY_apply, id_eq] at hx hy
  simp only [affineEnergy, sum_add_distrib, two_mul, ← add_assoc]
  linarith only [hx, hy]

end SpectralSoundness.Walk

end
