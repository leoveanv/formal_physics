/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Access
public import SpectralSoundness.Evaluation.Stack
import SpectralSoundness.Evaluation.Total
import SpectralSoundness.Evaluation.Program

/-!
# Paying for the two dense stack executions at every index

The interpreter chooses the check order. For each of its indices use the very
template selected by the symbolic pass, once for the reject and once for the
reflection. The stack equations identify their exact output bit streams.
The witnesses for the cost sum are the charges from these successful executions,
not an alternative assignment of costs or a different set of queries.
-/

public section

namespace SpectralSoundness.Proofs

open Generator Input Reduction Polynomial
open scoped Matrix.Norms.L2Operator

/-- Compose guarded accuracy and binary stack execution on the active branch.
The total is a priced schedule rather than a single compiled bit-RAM trace. -/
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
              (1 - (2 : ℂ) • (o.checks.term i).val)‖ ≤ dyadicError p := by
  refine ⟨totalStackBudget k Δ j reader.machine, ?_⟩
  intro n H active p K o L
  obtain ⟨denote, _, _, entries⟩ := local_access H hj reader active
  have test (i : Fin o.count) := Postfix.execute_dense (symbolicRun K hj i).value
    (readLiteral K reader.toEvaluator (p + packetGuard k Δ j))
  have refl (i : Fin o.count) := Postfix.execute_dense (symbolicRun K hj i).value.reflection
    (readLiteral K reader.toEvaluator (p + packetReflectionGuard k Δ j))
  -- Existence is used only to name the deterministic return values of execute.
  choose a ha using test
  choose b hb using refl
  refine ⟨denote, fun i ↦ (a i).work + (b i).work, ?_, ?_⟩
  · apply stack_total_le H hj reader.machine p
    intro i
    obtain ⟨_, ht, _, hr⟩ := (entries i).2.2 p
    exact Nat.add_le_add ((ha i).2.2.trans (Nat.mul_le_mul_left 3 ht))
      ((hb i).2.2.trans (Nat.mul_le_mul_left 3 hr))
  · intro i T r s
    obtain ⟨ht, _, hr, _⟩ := (entries i).2.2 p
    exact ⟨a i, b i, (ha i).1, (hb i).1, (ha i).2.1, (hb i).2.1, rfl, ht, hr⟩

end SpectralSoundness.Proofs

end
