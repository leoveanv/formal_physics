/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Decision

/-!
# Reading a recovered row entry

The color contraction can replace a row template by a constant or one
literal lookup. On the qubit image the two complements cancel because
the embedding preserves equality. Outside it the padded pass is zero,
so rejection is the identity. Both statements hold for arbitrary rational
pairs, without any projector law for the supplied entries.

* `inspect_value` also accounts for the spectator delta and skipped rows.
* `choice_at` ties every lookup to the retained occurrence, even if other
  occurrences carry the same literal word.
-/

public section

namespace SpectralSoundness.Access

open Physical Reduction

-- The padded pass uses an inverse inclusion only when both symbols have preimages.
private theorem decide_cell_value {J U : Type} [DecidableEq U] {a : J → ℕ}
    (f : RowAddress a → RatPair) (i : J) (e : (Fin (a i) → Fin 2) ↪ U) (x y : U) :
    (decideCell i e x y).value f =
      (((MatrixTemplate.projector (fun j ↦ Fin (a j) → Fin 2) i).invalidReject e).entry
        x y).evalRat f := by
  simp only [decideCell, MatrixTemplate.invalidReject, MatrixTemplate.complement,
    MatrixTemplate.pad, MatrixTemplate.sub, MatrixTemplate.identity, MatrixTemplate.rational]
  by_cases hx : x ∈ Set.range e
  · by_cases hy : y ∈ Set.range e
    · -- In these coordinates the inner and outer identity entries agree.
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      simp only [Set.mem_range_self, dite_true, Decision.value, MatrixTemplate.projector,
        MatrixTemplate.input, Function.Embedding.right_inv_of_invOfMemRange,
        e.injective.eq_iff, LiteralExpr.evalRat, neg_add, neg_neg, add_neg_cancel_left]
    · simp only [dite_eq_left hx, dite_eq_right hy, Decision.value, decide_eq_true_eq,
        LiteralExpr.evalRat, neg_zero, add_zero]
  · simp only [dite_eq_right hx, Decision.value, decide_eq_true_eq,
      LiteralExpr.evalRat, neg_zero, add_zero]

/-- A single decision gives the full rational entry of the row action, including
the zero for distinct spectator words. -/
theorem inspect_value {J X : Type} {a : J → ℕ} (f : RowAddress a → RatPair)
    (t : RowAction a X) (x y : X) :
    (inspect t x y).value f = (t.template.entry x y).evalRat f := by
  cases t with
  | inactive => rfl
  | active i e recov =>
    simp only [inspect, RowAction.template, MatrixTemplate.recoveryTest, MatrixTemplate.pullback,
      MatrixTemplate.tensor, MatrixTemplate.identity, MatrixTemplate.rational]
    split
    · simp only [LiteralExpr.evalRat, mul_one, mul_zero, neg_zero, add_zero, zero_add]
      exact decide_cell_value f i e _ _
    · simp only [LiteralExpr.evalRat, mul_zero, neg_zero, add_zero]
      rfl

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- In a physical color check the seed and labels may suppress a read, but cannot
change which input occurrence it addresses. -/
theorem choice_at (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G) (w : Fin N)
    (c : Fin g) (i : p.ColorRow w c) (seed : F × F) (l : Labels G B F)
    (x y : Payload G B F) :
    (choice p hG w c i seed l x y).atRow i.val := by
  simp only [choice, Plan.colorRowAction]
  split_ifs
  · simp only [inspect, decideCell]
    split_ifs <;> simp only [Decision.atRow]
  · exact True.intro
  · exact True.intro

end SpectralSoundness.Access

end
