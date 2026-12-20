/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Polynomial coordinates for a shared symbol

The polynomial code places the secret in a fixed coefficient slot, not necessarily
the highest nonzero one. With `n = G - 1`, the remaining `n` coefficients are the
independent coordinates over which the encoder superposes.

* `polynomialEquiv` parametrizes all polynomials of degree below `n + 1`, including zero.
* `coeff_polynomialEquiv_top` and `coeff_polynomialEquiv_lower` identify the slots.
* `eval_polynomialEquiv` separates the secret contribution to each evaluation. The
  recovery permutation uses this translation to interpolate the lower part alone.
-/

public section

namespace SpectralSoundness.ShareCode

open Polynomial

variable {F : Type*} [Field F] {n : ℕ}

/-- Append the symbol to the lower coefficients and read the resulting polynomial.
The bound is strict, so a zero symbol leaves the entire lower polynomial available. -/
@[expose] noncomputable def polynomialEquiv (F : Type*) [Field F] (n : ℕ) :
    F × (Fin n → F) ≃ degreeLT F (n + 1) :=
  (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ F)).trans (degreeLTEquiv F (n + 1)).symm.toEquiv

/-- Slot `n` recovers the symbol even if the actual degree is smaller than `n`. -/
@[simp] theorem coeff_polynomialEquiv_top (s : F) (a : Fin n → F) :
    ((polynomialEquiv F n (s, a)).1).coeff n = s :=
  congrArg Prod.fst ((polynomialEquiv F n).symm_apply_apply (s, a))

/-- The first `n` coefficients recover the independent encoder coordinates in order. -/
@[simp] theorem coeff_polynomialEquiv_lower (s : F) (a : Fin n → F) (i : Fin n) :
    ((polynomialEquiv F n (s, a)).1).coeff i = a i :=
  congrArg (fun x ↦ x.2 i) ((polynomialEquiv F n).symm_apply_apply (s, a))

/-- Fixing the symbol translates the evaluations of the degree-below-`n` polynomial
by the values of the single monomial `s X^n`. -/
theorem eval_polynomialEquiv (s : F) (a : Fin n → F) (x : F) :
    (polynomialEquiv F n (s, a)).1.eval x =
      ((degreeLTEquiv F n).symm a).1.eval x + s * x ^ n := by
  rw [eval_eq_sum_degreeLTEquiv (polynomialEquiv F n (s, a)).2,
    eval_eq_sum_degreeLTEquiv ((degreeLTEquiv F n).symm a).2,
    Fin.sum_univ_castSucc]
  -- The last summand is present even when its value is zero.
  simp only [Subtype.coe_eta, polynomialEquiv, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    LinearEquiv.apply_symm_apply, Fin.snocEquiv_apply, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

end SpectralSoundness.ShareCode
