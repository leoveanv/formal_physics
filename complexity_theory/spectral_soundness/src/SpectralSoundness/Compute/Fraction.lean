/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Components
public import SpectralSoundness.Compute.Euclid
public import SpectralSoundness.Compute.Signed

/-!
# Exact rational arithmetic on the bit stacks

The numerator of a sum is formed by two signed cross products and one
signed addition. Both addition and multiplication then call the same
verified greatest-common-divisor and division routines. Negative zero
is not an extra canonical representation. The answer of each arithmetic
operation is in working format, from which the reader format is computed.

* `add_rat`, `mul_rat` and `neg_rat` operate on exact signed fractions.
* `add_pair` and `mul_pair` assemble the two complex components.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction

variable {I : Type} {x : I → Bits} {a b : I → ℚ} {u v : I → RatPair}

/-- Signed cross multiplication with reduction to the canonical rational. -/
theorem add_rat (h : Feasible x (fun i ↦ fraction (a i)))
    (g : Feasible x (fun i ↦ fraction (b i))) :
    Feasible x (fun i ↦ fraction (a i + b i)) := by
  have l := h.numerator.mul_int g.denominator.of_nat
  have r := g.numerator.mul_int h.denominator.of_nat
  have nz (i : I) := Nat.mul_ne_zero (a i).den_nz (b i).den_nz
  exact ((l.add_int r).normalize (h.denominator.mul g.denominator) nz).congr
    fun i ↦ congrArg fraction (Rat.add_def ..).symm

/-- Rational multiplication with the same post-product reduction. -/
theorem mul_rat (h : Feasible x (fun i ↦ fraction (a i)))
    (g : Feasible x (fun i ↦ fraction (b i))) :
    Feasible x (fun i ↦ fraction (a i * b i)) := by
  have n := h.numerator.mul_int g.numerator
  have nz (i : I) := Nat.mul_ne_zero (a i).den_nz (b i).den_nz
  exact (n.normalize (h.denominator.mul g.denominator) nz).congr
    fun i ↦ congrArg fraction (Rat.mul_def ..).symm

/-- Rational negation does not alter the reduced denominator. -/
theorem neg_rat (h : Feasible x (fun i ↦ fraction (a i))) :
    Feasible x (fun i ↦ fraction (-a i)) :=
  (h.numerator.neg_int.pair h.denominator).congr fun _ ↦ by simp [fraction]

/-- Read the real rational component of a working record. -/
theorem real_part (h : Feasible x (fun i ↦ components (u i))) :
    Feasible x (fun i ↦ fraction (u i).re) := h.fst

/-- Read the imaginary rational component of a working record. -/
theorem imag_part (h : Feasible x (fun i ↦ components (u i))) :
    Feasible x (fun i ↦ fraction (u i).im) := h.snd

/-- Implement the same rational-pair addition as the priced arithmetic expression. -/
theorem add_pair (h : Feasible x (fun i ↦ components (u i)))
    (g : Feasible x (fun i ↦ components (v i))) :
    Feasible x (fun i ↦ components (Arithmetic.pairAdd (u i) (v i)).value) :=
  ((h.real_part.add_rat g.real_part).pair (h.imag_part.add_rat g.imag_part)).congr
    fun i ↦ by rw [Arithmetic.pairAdd_value]; rfl

/-- Four products and two sums give the exact real and imaginary parts. -/
theorem mul_pair (h : Feasible x (fun i ↦ components (u i)))
    (g : Feasible x (fun i ↦ components (v i))) :
    Feasible x (fun i ↦ components (Arithmetic.pairMul (u i) (v i)).value) := by
  have re := (h.real_part.mul_rat g.real_part).add_rat (h.imag_part.mul_rat g.imag_part).neg_rat
  have im := (h.real_part.mul_rat g.imag_part).add_rat (h.imag_part.mul_rat g.real_part)
  exact (re.pair im).congr fun _ ↦ by rw [Arithmetic.pairMul_value]; rfl

end SpectralSoundness.Compute.Feasible

end
