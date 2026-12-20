/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Unary
public import SpectralSoundness.Physical.LocalAccuracy
public import SpectralSoundness.Reduction.EncodeInput

/-!
# Guarded arithmetic on the listed packet terms

`MatrixTemplate.run` visits every entry of the local table and charges each
literal read separately. Its work bound needs three independent estimates:
the dimension of this table, the width factor from `within_localTemplate`,
and the sign count from `unaryCount_localTemplate_le`. The two-site dimension
bounds even singleton tables without changing their actual port types.

* `localTemplate_accuracy_work` specializes `MatrixTemplate.Within.guarded_work`
  to the very projector at the selected index of `packetOutput`.
* `localTemplate_reflection_accuracy_work` prices both occurrences of the same
  subtree in the reflection. The input guard includes the two subtractions.

The reader here is priced at the requested guarded precision. The polynomials
use the original `encodeInput` length, not a dense encoding of any output matrix.
-/

@[expose] public section

namespace SpectralSoundness.Input

open Reduction Schedule Polynomial
open scoped Matrix.Norms.L2Operator

/-- At fixed schedule, compose the input width and access polynomials with the
one guard shift and the cost of the full two-site table. -/
noncomputable def packetEvaluationPolynomial (k Δ j : ℕ) (B R : ℕ[X]) : ℕ[X] :=
  (packetEntryBound k Δ j).guardedPolynomial ((2 ^ dataWidth k Δ j) ^ 2)
    (packetUnaryBound k Δ j) B R

/-- The reflection subtracts another copy of the reject entry from the pass. -/
def packetReflectionBound (k Δ j : ℕ) : EntryBound :=
  let a := packetEntryBound k Δ j
  a.complement.add a

/-- One precision shift covers the reflection for all occurrences and all inputs. -/
def packetReflectionGuard (k Δ j : ℕ) : ℕ :=
  (packetReflectionBound k Δ j).guard ((2 ^ dataWidth k Δ j) ^ 2)

/-- The reflection tree does not share the reject subtree between its two uses. -/
noncomputable def packetReflectionPolynomial (k Δ j : ℕ) (B R : ℕ[X]) : ℕ[X] :=
  (packetReflectionBound k Δ j).guardedPolynomial ((2 ^ dataWidth k Δ j) ^ 2)
    (2 * (packetUnaryBound k Δ j + 1)) B R

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {j : ℕ} (hj : 0 < j) (i : Fin (packetOutput H hj).count)

/-- Count the actual ordered local basis using at most two site alphabets. -/
theorem card_localTemplate_basis_le :
    Fintype.card (Fin ((packetOutput H hj).checks.arity i).val → Fin (packetOutput H hj).dim) ≤
      (2 ^ dataWidth k Δ j) ^ 2 := by
  let o := packetOutput H hj
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  refine (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) o.checks.dim_ge_two)
    (Nat.le_of_lt_succ (o.checks.arity i).isLt)).trans_eq ?_
  exact congrArg (fun q : ℕ ↦ q ^ 2) (amplify_dimension H j (packetCheck H hj))

variable (B R : ℕ[X]) (p : ℕ)
  (read : RowAddress (fun a ↦ ((plan H j).row a).arity) → Priced RatPair)

/-- Arithmetic substitution at the original retained row addresses delivers operator
error at most two to the negative p and a uniform polynomial bill for this occurrence. -/
theorem localTemplate_accuracy_work
    (he : ∀ a, ‖(read a).value.toComplex -
      ProjectorAddress.value (fun b ↦ ((plan H j).row b).reject) a‖ ≤
        dyadicError (p + packetGuard k Δ j))
    (hw : ∀ a, (read a).value.fits (B.eval ((encodeInput H).length + (p + packetGuard k Δ j))))
    (hr : ∀ a, (read a).work ≤ R.eval ((encodeInput H).length + (p + packetGuard k Δ j))) :
    ‖((localTemplate H hj i).run read).value.map RatPair.toComplex -
      ((packetOutput H hj).checks.term i).val‖ ≤ dyadicError p ∧
    ((localTemplate H hj i).run read).work ≤
      (packetEvaluationPolynomial k Δ j B R).eval ((encodeInput H).length + p) := by
  have h := (within_localTemplate H hj i).guarded_work (card_localTemplate_basis_le H hj i)
    (unaryCount_localTemplate_le H hj i) B R (encodeInput H) p
    (ProjectorAddress.norm_value_le fun b ↦ ((plan H j).row b).reject) he hw hr
  rw [eval_localTemplate] at h
  exact h

/-- Guarded evaluation of the local reflection compares to the identity minus
twice the very same listed projector, in its original basis. -/
theorem localTemplate_reflection_accuracy_work
    (he : ∀ a, ‖(read a).value.toComplex -
      ProjectorAddress.value (fun b ↦ ((plan H j).row b).reject) a‖ ≤
        dyadicError (p + packetReflectionGuard k Δ j))
    (hw : ∀ a, (read a).value.fits
      (B.eval ((encodeInput H).length + (p + packetReflectionGuard k Δ j))))
    (hr : ∀ a, (read a).work ≤
      R.eval ((encodeInput H).length + (p + packetReflectionGuard k Δ j))) :
    ‖((localTemplate H hj i).reflection.run read).value.map RatPair.toComplex -
      (1 - (2 : ℂ) • ((packetOutput H hj).checks.term i).val)‖ ≤ dyadicError p ∧
    ((localTemplate H hj i).reflection.run read).work ≤
      (packetReflectionPolynomial k Δ j B R).eval ((encodeInput H).length + p) := by
  have hu := MatrixTemplate.unaryCount_reflection_le (unaryCount_localTemplate_le H hj i)
  have h := (within_localTemplate H hj i).reflection.guarded_work
    (card_localTemplate_basis_le H hj i) hu B R (encodeInput H) p
    (ProjectorAddress.norm_value_le fun b ↦ ((plan H j).row b).reject) he hw hr
  rw [MatrixTemplate.eval_reflection, eval_localTemplate] at h
  exact h

end SpectralSoundness.Input

end
