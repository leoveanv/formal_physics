/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.PromotionLayout
public import SpectralSoundness.Reduction.LiteralClock
import SpectralSoundness.Compute.Query
import SpectralSoundness.Compute.Calls

/-!
# Entry access for the promoted literal language

Scalar promotion adds a tag to each literal. The reader parses the query before testing
that tag. For an original word it removes the tag, rewrites the terminated unary length
and invokes the original machine at unchanged precision. A promoted scalar needs no call:
the payload and the comparison of the two basis strings determine its exact entry.

* `promoted_reader` compiles this dispatch into one total clocked machine. The promise
  restricts only the correctness statement, not the inputs on which the machine halts.
-/

public section

namespace SpectralSoundness.Proofs

open Compute Input Reduction LiteralQuery

-- The physical comparison tests the full basis strings in port order.
private theorem basis_eq_iff {a : ℕ} (x y : Fin a → Fin 2) : basis x = basis y ↔ x = y := by
  refine ⟨fun h ↦ ?_, congrArg basis⟩
  have bit : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
  exact funext fun i ↦ bit _ _ (congrFun (List.ofFn_injective h) i)

-- A one payload contributes only on the diagonal, with no precision dependence.
private def scalarEntry (payload row col : Bits) : RatPair :=
  if payload = [true] then
    if row = col then ⟨1, 0⟩ else ⟨0, 0⟩
  else ⟨0, 0⟩

-- Match the two legal scalar words against the zero and identity projectors.
private theorem scalarEntry_exact {Γ : LocalLiteralLanguage} {a : ℕ} {t : Bits}
    (x y : Fin a → Fin 2) (ha : 0 < a) (hw : (promotedLanguage Γ).accepts a (true :: t)) :
    (scalarEntry t (basis x) (basis y)).toComplex =
      ((promotedLanguage Γ).denote a (true :: t) ha hw).val x y := by
  obtain ⟨_, rfl | rfl⟩ : a = 1 ∧ (t = [false] ∨ t = [true]) := hw
  · change (RatPair.mk 0 0).toComplex = (0 : QuditOperator 2 (Fin a)) x y
    simp only [RatPair.toComplex, Rat.cast_zero, Matrix.zero_apply]
    rfl
  · change (scalarEntry [true] (basis x) (basis y)).toComplex =
      (1 : QuditOperator 2 (Fin a)) x y
    simp only [scalarEntry, ite_true, basis_eq_iff, Matrix.one_apply]
    split <;> simp only [RatPair.toComplex, Rat.cast_zero, Rat.cast_one] <;> rfl

-- The old reader must see a freshly framed payload, not a suffix of the query tape.
private def taggedReply (M : PolyTime) (q : LiteralQuery) : Bits :=
  if q.word.headD false then
    (scalarEntry q.word.tail (basis q.out) (basis q.src)).word
  else M.answer { q with word := q.word.tail }.encode

-- Dispatch on the parsed tag so the subroutine runs only for an original word.
private theorem taggedReply_feasible {I : Type} (q : I → LiteralQuery) (M : PolyTime) :
    Feasible (fun i ↦ (q i).encode) (fun i ↦ taggedReply M (q i)) := by
  let tape := fun i ↦ (q i).encode
  obtain ⟨arity, row, col, prec, word⟩ :=
    Feasible.query_fields (q := q) (Feasible.id tape)
  have old := Feasible.query (q := fun i ↦ { q i with word := (q i).word.tail })
    arity row col prec word.tail
  have zero := Feasible.const tape (RatPair.mk 0 0).word
  have diag := (row.equal col).select (Feasible.const tape (RatPair.mk 1 0).word) zero
  have scalar := (word.tail.equal (Feasible.const tape [true])).select diag zero
  refine word.head.ite (scalar.congr fun i ↦ ?_) (old.invoke M)
  simp only [scalarEntry, apply_ite RatPair.word]

/-- Lift the promised entry reader to the tagged language at the same locality bound. -/
theorem promoted_reader {Γ : LocalLiteralLanguage} {k : ℕ} (reader : Γ.Reader k) :
    Nonempty ((promotedLanguage Γ).Reader k) := by
  -- The index restricts correctness without requiring a test for language membership.
  let Q := {q : LiteralQuery // 0 < q.arity ∧ q.arity ≤ k ∧
    (promotedLanguage Γ).accepts q.arity q.word}
  obtain ⟨M, run⟩ := (taggedReply_feasible (fun i : Q ↦ i.val) reader.machine).compile
  refine ⟨M, ?_⟩
  intro q ha hk hw
  have h : q.output M = some (taggedReply reader.machine q) := run ⟨q, ha, hk, hw⟩
  rw [h]
  obtain ⟨a, w, x, y, p⟩ := q
  cases w with
  | nil => exact False.elim hw
  | cons b t =>
    cases b with
    | false =>
      obtain ⟨z, hout, hacc⟩ := reader.correct ⟨a, t, x, y, p⟩ ha hk hw
      exact ⟨z, congrArg some (reader.machine.answer_of_run hout), hacc⟩
    | true =>
      refine ⟨scalarEntry t (basis x) (basis y), rfl, ?_⟩
      rw [scalarEntry_exact (Γ := Γ) x y ha hw, sub_self, norm_zero]
      unfold dyadicError
      positivity

end SpectralSoundness.Proofs

end
