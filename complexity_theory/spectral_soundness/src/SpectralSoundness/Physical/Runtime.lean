/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Evaluation

/-!
# From a literal evaluator to the cost of a packet term

The numerical input is an evaluator for individual positive-arity words.
Its accuracy concerns only `LocalLiteralLanguage.denote`. The two supplied
polynomials bound component widths and read work in word length plus precision.
The evaluator need not recognize valid words or know the scheduled reduction.

* `Input.readLiteral` selects the original word, in its given port order, for
  each retained address. Every word fits inside the original `encodeInput`.
* `Input.packetOutput_accuracy_work` proves one operator error and one arithmetic
  work bound for the same dense evaluation at every listed occurrence.
* `Input.packetOutput_reflection_accuracy_work` does the same for its reflection.

This is the charge of `Reduction.MatrixTemplate.run` on supplied templates and
addressed words. It counts every call to the evaluator, not the construction of
the templates or a bit-RAM implementation of the surrounding traversal.
-/

@[expose] public section

namespace SpectralSoundness

open Polynomial Reduction
open scoped Matrix.Norms.L2Operator

/-- A priced entry reader for a literal presentation up to locality k. Only
promised words require any guarantee. B bounds both component widths and R
bounds one read, each in the literal length plus the requested precision. -/
structure LocalLiteralLanguage.Evaluator (Γ : LocalLiteralLanguage) (k : ℕ) (B R : ℕ[X]) where
  /-- Read by arity, word, output and input port assignments, and requested precision. -/
  read (a : ℕ) (w : List Bool) (x y : Fin a → Fin 2) (t : ℕ) : Priced RatPair
  /-- The only numerical and cost hypotheses are on original input literals. -/
  read_spec (a : ℕ) (w : List Bool) (x y : Fin a → Fin 2) (t : ℕ)
      (ha : 0 < a) (hk : a ≤ k) (hw : Γ.accepts a w) :
    let z := read a w x y t
    ‖z.value.toComplex - (Γ.denote a w ha hw).val x y‖ ≤ dyadicError t ∧
    z.value.fits (B.eval (w.length + t)) ∧ z.work ≤ R.eval (w.length + t)

namespace Input

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  {B R : ℕ[X]} (E : Γ.Evaluator k B R)

/-- An occurrence's word is a suffix of its own record. The original
serialization contains that record even when the word is duplicated. -/
theorem word_length_le_encodeInput (i : Fin H.M) : (H.word i).length ≤ (encodeInput H).length := by
  dsimp only [encodeInput]
  rw [List.length_append, List.length_flatten]
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
    (List.mem_map.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩))
  rw [List.length_append]
  exact Nat.le_add_left _ _

-- The same polynomial can charge the whole tape instead of a single literal
-- because its coefficients, and not just its values, are nonnegative.
private theorem eval_mono (P : ℕ[X]) {m n : ℕ} (h : m ≤ n) : P.eval m ≤ P.eval n := by
  rw [eval_eq_sum, eval_eq_sum]
  exact Finset.sum_le_sum fun d _ ↦ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h d)

/-- Keep the occurrence index and both port assignments; only the row number
changes from the filtered list back to the original input. -/
def readLiteral (t : ℕ)
    (a : RowAddress fun i ↦ (H.arity ((nonemptyIndices H).get i)).val) : Priced RatPair :=
  let i := (nonemptyIndices H).get a.row
  E.read (H.arity i).val (H.word i) a.out a.src t

/-- Every read targets a promised word of positive arity. Its price and width
fit the supplied polynomials at the original encoding length plus precision. -/
theorem readLiteral_spec (t : ℕ)
    (a : RowAddress fun i ↦ (H.arity ((nonemptyIndices H).get i)).val) :
    ‖(readLiteral H E t a).value.toComplex - ProjectorAddress.value (retainedLiteral H) a‖ ≤
      dyadicError t ∧
    (readLiteral H E t a).value.fits (B.eval ((encodeInput H).length + t)) ∧
    (readLiteral H E t a).work ≤ R.eval ((encodeInput H).length + t) := by
  let i := (nonemptyIndices H).get a.row
  have ha := (mem_nonemptyIndices H i).mp (List.get_mem ..)
  have hw : Γ.accepts (H.arity i).val (H.word i) := by
    simpa only [ite_eq_right ha.ne'] using H.valid i
  have h := E.read_spec (H.arity i).val (H.word i) a.out a.src t ha
    (Nat.le_of_lt_succ (H.arity i).isLt) hw
  have hl := Nat.add_le_add_right (word_length_le_encodeInput H i) t
  exact ⟨h.1, h.2.1.mono (eval_mono B hl), h.2.2.trans (eval_mono R hl)⟩

variable {j : ℕ} (hj : 0 < j) (i : Fin (packetOutput H hj).count) (p : ℕ)

/-- At every output index, evaluating the input literals at p plus the fixed
packet guard suffices for operator error at most two to the negative p. The
work polynomial is independent of the input, the occurrence and the precision. -/
theorem packetOutput_accuracy_work :
    let z := (localTemplate H hj i).run (readLiteral H E (p + packetGuard k Δ j))
    ‖z.value.map RatPair.toComplex - ((packetOutput H hj).checks.term i).val‖ ≤ dyadicError p ∧
    z.work ≤ (packetEvaluationPolynomial k Δ j B R).eval ((encodeInput H).length + p) := by
  have h := readLiteral_spec H E (p + packetGuard k Δ j)
  exact localTemplate_accuracy_work H hj i B R p (readLiteral H E (p + packetGuard k Δ j))
    (fun a ↦ (h a).1) (fun a ↦ (h a).2.1) (fun a ↦ (h a).2.2)

/-- A second fixed guard and polynomial suffice for the reflection about
the passing subspace, without any further hypothesis on the input reader. -/
theorem packetOutput_reflection_accuracy_work :
    let z := (localTemplate H hj i).reflection.run
      (readLiteral H E (p + packetReflectionGuard k Δ j))
    ‖z.value.map RatPair.toComplex -
      (1 - (2 : ℂ) • ((packetOutput H hj).checks.term i).val)‖ ≤ dyadicError p ∧
    z.work ≤ (packetReflectionPolynomial k Δ j B R).eval ((encodeInput H).length + p) := by
  have h := readLiteral_spec H E (p + packetReflectionGuard k Δ j)
  exact localTemplate_reflection_accuracy_work H hj i B R p
    (readLiteral H E (p + packetReflectionGuard k Δ j))
    (fun a ↦ (h a).1) (fun a ↦ (h a).2.1) (fun a ↦ (h a).2.2)

end Input

end SpectralSoundness

end
