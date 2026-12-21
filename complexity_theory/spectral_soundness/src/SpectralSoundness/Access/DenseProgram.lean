/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Families

/-!
# Dense answers from single-copy checks

The consumer reads the port count from the retained request. Once the count is fixed,
each axis has a fixed enumeration. The literal values still vary with the supplied
answers, and the two guards can give different values at the same address.

* `plan_result` identifies the repeated port template with the emitted syntax.
* `dense_result` identifies both serialized matrices with the served answer.
* `consume_fixed` assembles row-major words separately at the two guards.
* `consume_blocks` dispatches on the actual arity, counting a loop as one port.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Packets Walk

variable {k Δ j : ℕ}

-- After substituting the port count, the extra pullback in blockAt is the identity.
private theorem plan_result {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Q : Matrix (Fin N) (Fin N) ℝ} (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G)
    (r : PacketRow Q (g + 1)) (t : ℕ)
    (u v : RowAddress (fun i ↦ (p.row i).arity) → Priced RatPair) :
    let T := ((portTemplate p hG r).pullback
      ((finCongr rfl).arrowCongr (Equiv.refl _))).repeated t
    let R := (p.emitCheck hG r t).value
    matrices (T.evalRat fun i ↦ (u i).value) (T.reflection.evalRat fun i ↦ (v i).value) =
      matrices (R.run u).value (R.reflection.run v).value := by
  dsimp only [Plan.emitCheck]
  rw [emitDense_value, MatrixTemplate.run_value, MatrixTemplate.run_value]
  rfl

-- Unpack the ensemble also in the basis instances, without reducing the site dimension.
open Classical in
private theorem served_result (s : Served k Δ j) (hj : 0 < j) :
    let T := ((layout s.selection.active j).emitCheck (gain_ge_two hj)
      (selected s.selection) (copies k Δ j)).value
    matrices (T.run (binding s false)).value (T.reflection.run (binding s true)).value =
      s.result hj := by
  dsimp (config := { instances := true }) only [Served.result, binding, shift, symbolicRun,
    indexedRun, id, layout, selected, Served.index, packetOutput, amplify, repeatedOutput,
    Repetition.repeatedEnsemble, package, packetEnsemble, packetCheck, addressCount, Fin.cast]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rfl

-- Eliminate the arity cast before comparing the two actual lists of bits.
open Classical in
private theorem dense_result (s : Served k Δ j) (hj : 0 < j) {d : ℕ}
    (h : (sitesOn s).card = d) :
    let T := (blockAt s hj d h).repeated (copies k Δ j)
    matrices (T.evalRat (datum s false)) (T.reflection.evalRat (datum s true)) = s.result hj := by
  subst d
  exact (plan_result (layout s.selection.active j) (gain_ge_two hj) (selected s.selection)
    (copies k Δ j) (binding s false) (binding s true)).trans (served_result s hj)

-- Literal addresses may change with the request even when the axes are fixed.
private theorem dense_word {I : Type} {x : I → Bits} {A : I → Type} {d q : ℕ}
    {T : (i : I) → MatrixTemplate (A i) (Fin d → Fin q)}
    {v : (i : I) → A i → RatPair}
    (cells : ∀ a b, Feasible x (fun i ↦ atCell (T i) (v i) a b)) :
    Feasible x (fun i ↦ Postfix.matrixBits ((T i).evalRat (v i))) :=
  Feasible.matrix_words cells

-- Reflection uses its own answers throughout repetition, not the first matrix's entries.
private theorem consume_fixed {hj : 0 < j} (f : BlockProcess k Δ j hj)
    {I : Type} {x : I → Bits} {s : I → Served k Δ j} {d : ℕ}
    (h : ∀ i, (sitesOn (s i)).card = d) (tape : Feasible x (fun i ↦ (s i).tape)) :
    Feasible x (fun i ↦ (s i).result hj) := by
  have cells (r : Bool) := repeated_cells (copies k Δ j) (f h r tape)
  have first := dense_word (cells false)
  have second := dense_word (reflect_cells (cells true))
  exact (first.append second).congr fun i ↦ dense_result (s i) hj (h i)

/-- Compute the exact reject and reflection records from the supplied tape, using
single-copy cells at each guard and the port count of the selected occurrence. -/
theorem consume_blocks {hj : 0 < j} (f : BlockProcess k Δ j hj) :
    Feasible (Served.tape (k := k) (Δ := Δ) (j := j)) (fun s ↦ s.result hj) := by
  have arity := (served_fields k Δ j).trans ((selected_arity k Δ j).reindex Served.selection)
  refine arity.binary.bounded_nat 2 (fun s ↦ card_rowSites_le (selected s.selection)) ?_
  intro d _
  exact consume_fixed f (s := Subtype.val) (d := d) (fun i ↦ i.property) (.id _)

end SpectralSoundness.Access

end
