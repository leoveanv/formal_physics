/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.ClockedAccess
public import SpectralSoundness.Generator.SymbolicWork

/-!
# Constructing and evaluating the same local operator

Commutation at exact denotation licenses the scanned order of each color product.
Rather than appeal to a change of order during numerical evaluation, prove the
precision guarantee for the expression trees selected by that scan.

* `local_access` relates the active table, its ordered geometry and its deterministic
  syntax, at each address, to the actual projector and reflection. The three bills
  cover reconstruction, syntax and evaluation. Their parameters are fixed before
  the input. They are polynomial in the original tape size and requested precision.

The arithmetic bound includes the input reader clock. These are separate schedules,
not one compiled machine for all the passes. The two scalar tags need no input queries.
-/

public section

namespace SpectralSoundness.Generator

open Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {B R : ℕ[X]} (E : Γ.Evaluator k B R) (hj : 0 < j) (i : Fin (packetOutput H hj).count) (p : ℕ)

-- Only exact coefficients enter the identification with the listed projector.
private theorem read_projector :
    let z := (symbolicRun H hj i).value.run (readLiteral H E (p + packetGuard k Δ j))
    ‖z.value.map RatPair.toComplex - ((packetOutput H hj).checks.term i).val‖ ≤ dyadicError p ∧
    z.work ≤ (packetEvaluationPolynomial k Δ j B R).eval ((encodeInput H).length + p) := by
  have hr := readLiteral_spec H E (p + packetGuard k Δ j)
  have h := (within_symbolicRun H hj i).guarded_work (card_localTemplate_basis_le H hj i)
    (unaryCount_symbolicRun_le H hj i) B R (encodeInput H) p
    (ProjectorAddress.norm_value_le fun b ↦ ((plan H j).row b).reject)
    (fun a ↦ (hr a).1) (fun a ↦ (hr a).2.1) (fun a ↦ (hr a).2.2)
  rw [eval_symbolicRun] at h
  exact h

-- The reflection duplicates a subtree, so both calls are charged.
private theorem read_reflection :
    let z := (symbolicRun H hj i).value.reflection.run
      (readLiteral H E (p + packetReflectionGuard k Δ j))
    ‖z.value.map RatPair.toComplex -
      (1 - (2 : ℂ) • ((packetOutput H hj).checks.term i).val)‖ ≤ dyadicError p ∧
    z.work ≤ (packetReflectionPolynomial k Δ j B R).eval ((encodeInput H).length + p) := by
  have hr := readLiteral_spec H E (p + packetReflectionGuard k Δ j)
  have hu := MatrixTemplate.unaryCount_reflection_le (unaryCount_symbolicRun_le H hj i)
  have h := (within_symbolicRun H hj i).reflection.guarded_work
    (card_localTemplate_basis_le H hj i) hu B R (encodeInput H) p
    (ProjectorAddress.norm_value_le fun b ↦ ((plan H j).row b).reject)
    (fun a ↦ (hr a).1) (fun a ↦ (hr a).2.1) (fun a ↦ (hr a).2.2)
  rw [MatrixTemplate.eval_reflection, eval_symbolicRun] at h
  exact h

/-- Under a single original-literal reader, the deterministic construction gives
both the exact matrix and polynomial schedules for approximating it and its reflection.
The guards are fixed. The work bounds use the original tape length, not table length. -/
theorem local_access (reader : Γ.Reader k) (active : (inputTables H).header.tag = .active) :
    let K := canonicalInput H
    let o := packetOutput K hj
    let L := (encodeInput H).length
    let budget := LiteralQuery.clockPolynomial reader.machine k
    interpret Γ k Δ hj (inputTables H) = Part.some o ∧
    (geometry K j).records =
      (List.ofFn fun a ↦ (Finset.univ.map (o.checks.layout.wires a), o.checks.weight a)) ∧
    interpreterWork H j ≤ (interpreterPolynomial k Δ j).eval L ∧
    ∀ (a : Fin o.count),
      let T := (symbolicRun K hj a).value
      T.eval (ProjectorAddress.value fun r ↦ ((plan K j).row r).reject) =
        (o.checks.term a).val ∧
      symbolicWork K hj a ≤ (symbolicPolynomial k Δ j).eval L ∧
      ∀ p : ℕ,
        let test := T.run (readLiteral K reader.toEvaluator (p + packetGuard k Δ j))
        let refl := T.reflection.run
          (readLiteral K reader.toEvaluator (p + packetReflectionGuard k Δ j))
        ‖test.value.map RatPair.toComplex - (o.checks.term a).val‖ ≤ dyadicError p ∧
        test.work ≤ (packetEvaluationPolynomial k Δ j budget budget).eval (L + p) ∧
        ‖refl.value.map RatPair.toComplex -
          (1 - (2 : ℂ) • (o.checks.term a).val)‖ ≤ dyadicError p ∧
        refl.work ≤ (packetReflectionPolynomial k Δ j budget budget).eval (L + p) := by
  intro K o L budget
  obtain ⟨_, _, _, _, _, _, _, hread, _, hrecords, hwork⟩ := compiled_geometry H j hj active
  refine ⟨hread, hrecords, hwork, ?_⟩
  intro a
  refine ⟨eval_symbolicRun K hj a, canonical_symbolicWork_le H hj a, ?_⟩
  intro p
  have ht := read_projector (canonicalInput H) reader.toEvaluator hj a p
  have hr := read_reflection (canonicalInput H) reader.toEvaluator hj a p
  rw [encodeInput_canonicalInput_length] at ht hr
  exact ⟨ht.1, ht.2, hr.1, hr.2⟩

end SpectralSoundness.Generator

end
