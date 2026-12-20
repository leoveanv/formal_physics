/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.InterpreterCost
public import SpectralSoundness.Physical.Runtime

/-!
# Accuracy at the addresses emitted by the reduction

The reader restores scalar zeros at the end of the list. This does not change the
length of the tape; each row is moved as a single record. The graph calculation and
the evaluation of a local template can therefore be charged to the same original
length. A very large binary count of idle wires is not a loop bound.

* `active_accuracy` gives the exact output interpretation, its ordered support and
  price records, and both local operator error bounds at every check.
* The work statements use the scheduled graph charge and priced expression traversal,
  not a compiled machine for the composition. The entry reader is a hypothesis on
  input words. It is not inferred from their denotation.
-/

public section

namespace SpectralSoundness.Generator

open Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {B R : ℕ[X]} (E : Γ.Evaluator k B R) (hj : 0 < j)

/-- In the nontrivial branch the same parsed table determines the geometry and every
local test. The operator and its reflection each have a fixed guard and polynomial
evaluation charge. No rounding modifies the exact Hamiltonian. -/
theorem active_accuracy (active : (inputTables H).header.tag = .active) :
    let K := canonicalInput H
    let o := packetOutput K hj
    let L := (encodeInput H).length
    interpret Γ k Δ hj (inputTables H) = Part.some o ∧
    (geometry K j).records =
      (List.ofFn fun i ↦ (Finset.univ.map (o.checks.layout.wires i), o.checks.weight i)) ∧
    interpreterWork H j ≤ (interpreterPolynomial k Δ j).eval L ∧
    ∀ (i : Fin o.count) (p : ℕ),
      let test := (localTemplate K hj i).run (readLiteral K E (p + packetGuard k Δ j))
      let refl := (localTemplate K hj i).reflection.run
        (readLiteral K E (p + packetReflectionGuard k Δ j))
      ‖test.value.map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p ∧
      test.work ≤ (packetEvaluationPolynomial k Δ j B R).eval (L + p) ∧
      ‖refl.value.map RatPair.toComplex -
        (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤ dyadicError p ∧
      refl.work ≤ (packetReflectionPolynomial k Δ j B R).eval (L + p) := by
  intro K o L
  obtain ⟨_, _, _, _, _, _, _, hread, _, hrecords, hwork⟩ := compiled_geometry H j hj active
  refine ⟨hread, hrecords, hwork, ?_⟩
  intro i p
  have ht := packetOutput_accuracy_work (canonicalInput H) E hj i p
  have hr := packetOutput_reflection_accuracy_work (canonicalInput H) E hj i p
  rw [encodeInput_canonicalInput_length] at ht hr
  exact ⟨ht.1, ht.2, hr.1, hr.2⟩

end SpectralSoundness.Generator

end
