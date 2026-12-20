/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Accuracy
public import SpectralSoundness.Reduction.LiteralClock

/-!
# Entry access from a clocked literal reader

A syntactic description can have a denotation without having an efficient way to
compute its entries. Here the only access hypothesis concerns the original positive
literals. A single bit-RAM program reads each such entry, with precision supplied in
unary. The reader's own clock bounds both the width of its answer and the read charge.

* `clocked_access` gives the error and the corresponding work polynomial for a local
  check and its reflection, with the original input length as the size parameter.
  The interpreter and evaluation bills are for their stated schedules, not a single
  compiled bit-RAM calling the entire interpreter as a subroutine.
-/

public section

namespace SpectralSoundness.Generator

open Input Reduction
open scoped Matrix.Norms.L2Operator

/-- On the active branch, a single program for original literal entries suffices
for all occurrences of the interpreted output. The three polynomials depend only
on the fixed input bounds, the exponent and the literal program. -/
theorem clocked_access {Γ : LocalLiteralLanguage} {k Δ n j : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (reader : Γ.Reader k) (hj : 0 < j)
    (active : (inputTables H).header.tag = .active) :
    let K := canonicalInput H
    let o := packetOutput K hj
    let L := (encodeInput H).length
    let budget := LiteralQuery.clockPolynomial reader.machine k
    interpret Γ k Δ hj (inputTables H) = Part.some o ∧
    (geometry K j).records =
      (List.ofFn fun i ↦ (Finset.univ.map (o.checks.layout.wires i), o.checks.weight i)) ∧
    interpreterWork H j ≤ (interpreterPolynomial k Δ j).eval L ∧
    ∀ (i : Fin o.count) (p : ℕ),
      let test := (localTemplate K hj i).run
        (readLiteral K reader.toEvaluator (p + packetGuard k Δ j))
      let refl := (localTemplate K hj i).reflection.run
        (readLiteral K reader.toEvaluator (p + packetReflectionGuard k Δ j))
      ‖test.value.map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p ∧
      test.work ≤ (packetEvaluationPolynomial k Δ j budget budget).eval (L + p) ∧
      ‖refl.value.map RatPair.toComplex -
        (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤ dyadicError p ∧
      refl.work ≤ (packetReflectionPolynomial k Δ j budget budget).eval (L + p) :=
  active_accuracy H reader.toEvaluator hj active

end SpectralSoundness.Generator

end
