/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Reset
import SpectralSoundness.Proofs.Reserve.Born

/-!
# Annihilation with a retained reset record

A physical pass has zero logical rejection after reversible recovery and measured reset.
This holds separately for each reference column. The matching proof will extract a
specified decoder output by weighting these columns.

* `sum_reset_kernel` permits any coefficient constant on the fibers of the untouched
  registers, computed garbage and validity tags. It never observes a valid logical bit.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State

variable {A B C R X Z : Type} [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq R]

-- Contract a reference functional after a logical test, then undo the basis injection.
private theorem sum_resetState (s : B ↪ A × R) (h : Matrix A A ℂ) (ψ : Matrix B C ℂ)
    (u : R → ℂ) (b : A) (e : C) :
    ∑ r, u r * (h * resetState s ψ) b (r, e) =
      ∑ x, u (s x).2 * h b (s x).1 * ψ x e := by
  have he (a : A) (r : R) :
      resetState s ψ a (r, e) = ∑ x, (if (a, r) = s x then (1 : ℂ) else 0) * ψ x e := by
    change (basisInclusion s * ψ) (a, r) e = _
    simp only [Matrix.mul_apply, basisInclusion_apply]
  simp only [Matrix.mul_apply, he, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext r
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  generalize s x = t
  obtain ⟨a, r⟩ := t
  simp only [Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Fintype.sum_ite_eq', mul_assoc]

variable {F : Type} [Finite F] [DecidableEq F] [Fintype X] [Finite Z] [DecidableEq Z]
    [Finite C] {k : ℕ}

/-- A physical pass annihilates logical rejection even when the reference is tested
against a specified coefficient. The fiber condition includes invalid symbol tags. -/
theorem sum_reset_kernel (f : Fin 2 ↪ F) (ρ : X ≃ (Fin k → F) × Z)
    {h : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℂ} (hh : IsStarProjection h)
    (ψ : Matrix X C ℂ) (hp : recoveryTest ρ (invalidReject f.arrowCongrRight h) * ψ = 0)
    (u : X → ℂ)
    (hu : u.FactorsThrough fun x ↦ ((ρ x).2, (resetRow f 0 k (ρ x).1).2))
    (b : Fin k → Fin 2) (e : C) :
    ∑ x, u x * h b (resetRow f 0 k (ρ x).1).1 * ψ x e = 0 := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite Z
  let _ := Fintype.ofFinite C
  have hz : h * resetState (resetRow f 0 k) (recoverWithReference ρ ψ) = 0 := by
    apply Reserve.eq_zero_of_mass_eq_zero
    refine le_antisymm ((mass_resetRow_recovery_le f 0 ρ hh ψ).trans ?_)
      (Reserve.mass_nonneg _)
    rw [hp]
    simp only [mass, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, le_refl]
  obtain ⟨v, rfl⟩ := (Function.factorsThrough_iff _).mp hu
  rw [← ρ.symm.sum_comp, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hv := sum_resetState (resetRow f 0 k) h (recoverWithReference ρ ψ)
    (fun r ↦ v (z, r)) b (z, e)
  rw [hz] at hv
  simpa only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, recoverWithReference_apply]
    using hv.symm

end SpectralSoundness.Physical.Plan

end
