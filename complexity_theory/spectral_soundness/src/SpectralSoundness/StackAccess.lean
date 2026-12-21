/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

-- FROZEN_ANCHOR_PREFIX_BEGIN
public import SpectralSoundness.Generator.Access
public import SpectralSoundness.Evaluation.Stack
import SpectralSoundness.Proofs.StackAccess

/-!
# A joint schedule for all emitted operators

Process every active-branch occurrence in the compiler's order. Each
program evaluates the selected expressions on a binary stack. The output
words give the dense rational matrices in the original port order. Charge
the interpreter once and sum all syntax and evaluation bills.

The stack has primitive priced operations. This is not a single bit-RAM
implementation of the graph interpreter and all arithmetic.
-/

public section

namespace SpectralSoundness

open Generator Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

/-- The same interpreted ensemble admits stack execution for both matrices at every
index. One polynomial pays for all records in the original length plus precision. -/
theorem stack_access {Γ : LocalLiteralLanguage} {k Δ j : ℕ} (hj : 0 < j) (reader : Γ.Reader k) :
    ∃ P : ℕ[X], ∀ (n : ℕ) (H : InputHamiltonianSpec Γ k Δ n),
      (inputTables H).header.tag = .active → ∀ p : ℕ,
      let K := canonicalInput H
      let o := packetOutput K hj
      let L := (encodeInput H).length
      interpret Γ k Δ hj (inputTables H) = Part.some o ∧
      ∃ cost : Fin o.count → ℕ,
        interpreterWork H j + (∑ i, (symbolicWork K hj i + cost i)) ≤ P.eval (L + p) ∧
        ∀ i : Fin o.count,
          let T := (symbolicRun K hj i).value
          let r := readLiteral K reader.toEvaluator (p + packetGuard k Δ j)
          let s := readLiteral K reader.toEvaluator (p + packetReflectionGuard k Δ j)
          ∃ a b : Priced (List Bool),
            Postfix.execute r (Postfix.dense T) ⟨[], 0⟩ = some a ∧
            Postfix.execute s (Postfix.dense T.reflection) ⟨[], 0⟩ = some b ∧
            a.value = Postfix.matrixBits (T.run r).value ∧
            b.value = Postfix.matrixBits (T.reflection.run s).value ∧
            cost i = a.work + b.work ∧
            ‖(T.run r).value.map RatPair.toComplex - (o.checks.term i).val‖ ≤ dyadicError p ∧
            ‖(T.reflection.run s).value.map RatPair.toComplex -
              (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤ dyadicError p :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact SpectralSoundness.Proofs.stack_access hj reader
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end SpectralSoundness

end
-- FROZEN_ANCHOR_SUFFIX_END
