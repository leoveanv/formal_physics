/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Values
public import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.RingTheory.Algebraic.Integral

/-!
# Exact entries of the unary-history catalog

The work prefix and the clock suffix determine each column of the propagation residual.
A disabled clock contributes zero. On the two enabled patterns the columns are those
of -U and the identity, respectively. Using the gate Gram identity leaves two identity
blocks and the off-diagonal blocks -U and -Uᴴ, all scaled by one half.

* `Label.entry_allowed_of_gates` checks both components against the reader's alphabet
  for each concrete gate and each diagonal test.
* `Label.entry_algebraic_of_gates` proves algebraicity from this alphabet: the two
  non-rational generators, √2 / 4 and the imaginary unit, have rational squares.
-/

public section

namespace SpectralSoundness.History

open Verifier Matrix
open scoped Matrix ComplexConjugate

-- The adjoint of the clock inclusion selects a work column on one clock slice.
private theorem leg_column {a : ℕ} (l r : Bool) (b : Fin 2) (k w : Work a)
    (c : Work (span l r)) :
    (leg a l r b)ᴴ k (Fin.append w c) =
      (if c = pattern l r b then (1 : QuditOperator 2 (Fin a)) else 0) k w := by
  have eq : Fin.append w c = Fin.append k (pattern l r b) ↔
      w = k ∧ c = pattern l r b := by
    change Fin.appendEquiv a (span l r) (w, c) =
      Fin.appendEquiv a (span l r) (k, pattern l r b) ↔ _
    rw [Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  simp only [Matrix.conjTranspose_apply, leg, Matrix.of_apply, eq]
  by_cases h : c = pattern l r b <;> simp [h, Matrix.one_apply, eq_comm]

-- The first clock bit separates the two enabled patterns for every pair of guard flags.
private theorem pattern_ne (l r : Bool) : pattern l r 1 ≠ pattern l r 0 := by
  intro h
  exact one_ne_zero (show (1 : Fin 2) = 0 from
    congrFun h (0 : Fin (l.toNat + r.toNat + 1)))

-- Splitting off the clock suffix gives either a disabled column, an identity column,
-- or a column of the negative gate. No enumeration of basis states is needed.
private theorem residual_column {a : ℕ} (U : QuditOperator 2 (Fin a)) (l r : Bool)
    (z : Work (a + span l r)) :
    ∃ (w : Work a) (V : QuditOperator 2 (Fin a)),
      (V = 0 ∨ V = 1 ∨ V = -U) ∧ ∀ k, residual U l r k z = V k w := by
  obtain ⟨⟨w, c⟩, rfl⟩ := (Fin.appendEquiv a (span l r)).surjective z
  let B := fun b ↦ if c = pattern l r b then (1 : QuditOperator 2 (Fin a)) else 0
  refine ⟨w, B 1 - U * B 0, ?_, ?_⟩
  · by_cases h : c = pattern l r 1
    · simp [B, h, pattern_ne]
    · simp only [B, ite_eq_right h]
      split <;> simp
  · intro k
    change residual U l r k (Fin.append w c) = _
    simp only [residual, Matrix.sub_apply, Matrix.mul_apply, leg_column, B]

-- The alphabet is closed under the signs introduced by subtraction and conjugation.
private theorem allowed_neg {x : ℝ} (h : allowed x) : allowed (-x) := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [allowed]

private def components (z : ℂ) : Prop := allowed z.re ∧ allowed z.im

private theorem components_neg {z : ℂ} (h : components z) : components (-z) :=
  ⟨allowed_neg h.1, allowed_neg h.2⟩

private theorem components_star {z : ℂ} (h : components z) : components (star z) := by
  rw [Complex.star_def]
  exact ⟨h.1, allowed_neg h.2⟩

private theorem components_zero : components 0 := by
  simp [components, allowed]

private theorem components_half : components (2⁻¹ : ℂ) := by
  rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_inv]
  simp [components, allowed, one_div]

-- The half factor turns both parts of the phase and the Hadamard magnitude into √2 / 4.
private theorem gate_half_components (g : Gate) (i j : Work g.arity) :
    components (2⁻¹ * g.matrix i j) := by
  have s : (2⁻¹ : ℂ) * Gate.scale = ↑(Real.sqrt 2 / 4) := by
    rw [Gate.scale, ← Complex.ofReal_inv, ← Real.sqrt_div_self]
    push_cast
    ring
  have h : components (2⁻¹ * Gate.scale) := by
    rw [s]
    simp [components, allowed]
  have p : components (2⁻¹ * ((1 + Complex.I) * Gate.scale)) := by
    rw [mul_left_comm, s]
    simp [components, allowed]
  cases g <;> simp only [Gate.matrix, Gate.classicalGate, Matrix.of_apply, Matrix.one_apply]
  case' hadamard => erw [Matrix.of_apply]
  case' phase => erw [Matrix.of_apply]
  all_goals split_ifs <;> simp [components_zero, components_half, h, p, components_neg h]

-- Two enabled columns contribute one of the four blocks of the residual Gram matrix.
-- Only the zero-clock diagonal block needs the gate isometry.
private theorem block_components (g : Gate) (hg : g.matrixᴴ * g.matrix = 1)
    {V W : QuditOperator 2 (Fin g.arity)} (hv : V = 0 ∨ V = 1 ∨ V = -g.matrix)
    (hw : W = 0 ∨ W = 1 ∨ W = -g.matrix) (i j : Work g.arity) :
    components (2⁻¹ * (Vᴴ * W) i j) := by
  have one : components (2⁻¹ * (1 : QuditOperator 2 (Fin g.arity)) i j) := by
    rw [Matrix.one_apply]
    split <;> simp [components_zero, components_half]
  have adj : components (-(2⁻¹ * conj (g.matrix j i))) := by
    simpa using components_neg (components_star (gate_half_components g j i))
  rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
    simp [hg, components_zero, one, components_neg (gate_half_components g i j), adj]

private theorem propagation_components (g : Gate) (hg : g.matrixᴴ * g.matrix = 1)
    (l r : Bool) (x y : Work (g.arity + span l r)) :
    components (propagation g.matrix l r x y) := by
  obtain ⟨i, V, hv, hx⟩ := residual_column g.matrix l r x
  obtain ⟨j, W, hw, hy⟩ := residual_column g.matrix l r y
  have block : propagation g.matrix l r x y = 2⁻¹ * (Vᴴ * W) i j := by
    simp only [propagation, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, hx, hy]
  rw [block]
  exact block_components g hg hv hw i j

private theorem reject_components {a : ℕ} (z i j : Work a) :
    components (rejectWord z i j) := by
  rw [rejectWord, Matrix.diagonal_apply]
  split_ifs <;> simp [components, allowed]

/-- Every label uses only the seven signed component values available to the reader. -/
theorem Label.entry_allowed_of_gates (unit : ∀ g : Gate, g.matrixᴴ * g.matrix = 1)
    (a : Label) (i j : Work a.arity) :
    allowed (a.matrix i j).re ∧ allowed (a.matrix i j).im := by
  cases a with
  | format => exact reject_components ![0, 1] i j
  | initializeAt left =>
    cases left
    · exact reject_components ![1, 0] i j
    · exact reject_components ![1, 1, 0] i j
  | terminal => exact reject_components ![0, 1] i j
  | propagate g l r => exact propagation_components g (unit g) l r i j

-- Squaring the sole irrational magnitude gives the rational value one eighth.
private theorem component_algebraic {x : ℝ} (h : allowed x) :
    IsAlgebraic ℚ (x : ℂ) := by
  have half : IsAlgebraic ℚ ((1 / 2 : ℝ) : ℂ) := by
    convert isAlgebraic_ratCast ℚ (A := ℂ) (1 / 2) using 1
    norm_num
  have radical : IsAlgebraic ℚ ((Real.sqrt 2 / 4 : ℝ) : ℂ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]
    convert isAlgebraic_ratCast ℚ (A := ℂ) (1 / 8) using 1
    norm_num
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Complex.ofReal_neg, Complex.ofReal_zero, Complex.ofReal_one,
      isAlgebraic_zero, isAlgebraic_one, IsAlgebraic.neg, half, radical]

/-- Catalog entries are algebraic over the rationals, including the complex phase blocks. -/
theorem Label.entry_algebraic_of_gates (unit : ∀ g : Gate, g.matrixᴴ * g.matrix = 1)
    (a : Label) (i j : Work a.arity) : IsAlgebraic ℚ (a.matrix i j) := by
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact isAlgebraic_one.neg
  obtain ⟨hr, hm⟩ := a.entry_allowed_of_gates unit i j
  rw [← Complex.re_add_im (a.matrix i j)]
  exact (component_algebraic hr).add ((component_algebraic hm).mul hi)

end SpectralSoundness.History

end
