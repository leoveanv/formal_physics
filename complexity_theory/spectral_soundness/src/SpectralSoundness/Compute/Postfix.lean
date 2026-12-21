/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Fraction
public import SpectralSoundness.Evaluation.Program
import SpectralSoundness.Evaluation.Framing

/-!
# Realizing fixed postfix instruction lists on binary data

A fixed expression is compiled at the time its control tree is chosen.
The values at its addresses need not be fixed. Binary operations read
back the last two canonical words, with the right argument on top;
unary operations read one. The underlying suffix is preserved without
being parsed, and arbitrary data, including zero, use the actual reader
and writer for rational pairs.

The final program produces the value of the previous priced execution
on the same suffix. Its polynomial clock is supplied by compilation,
not by assuming the priced charge is a physical bound.

* `run_postfix` evaluates a fixed expression with variable fetches.
* `postfix_machine` transfers the computation to a clocked bit program.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction

variable {I A : Type} {x y : I → Bits} {u v : I → RatPair}

private theorem negate (h : Feasible x (fun i ↦ (u i).word ++ y i)) :
    Feasible x (fun i ↦ (RatPair.mk (-(u i).re) (-(u i).im)).word ++ y i) := by
  let state := fun i ↦ (u i).word ++ y i
  have stack := (id state).read_pair
  have pair := stack.fst
  refine h.trans ((emit_pair (z := fun i ↦ ⟨-(u i).re, -(u i).im⟩) ?_).append stack.snd)
  exact pair.real_part.neg_rat.pair pair.imag_part.neg_rat

private theorem conjugate (h : Feasible x (fun i ↦ (u i).word ++ y i)) :
    Feasible x (fun i ↦ (RatPair.mk (u i).re (-(u i).im)).word ++ y i) := by
  let state := fun i ↦ (u i).word ++ y i
  have stack := (id state).read_pair
  have pair := stack.fst
  refine h.trans ((emit_pair (z := fun i ↦ ⟨(u i).re, -(u i).im⟩) ?_).append stack.snd)
  exact pair.real_part.pair pair.imag_part.neg_rat

private theorem combine_top (mul : Bool)
    (h : Feasible x (fun i ↦ (v i).word ++ ((u i).word ++ y i))) :
    Feasible x (fun i ↦
      ((if mul then Arithmetic.pairMul else Arithmetic.pairAdd)
        (u i) (v i)).value.word ++ y i) := by
  let state := fun i ↦ (v i).word ++ ((u i).word ++ y i)
  have last := (id state).read_pair
  have prev := last.snd.read_pair
  apply h.trans
  cases mul
  · exact (prev.fst.add_pair last.fst).emit_pair.append prev.snd
  · exact (prev.fst.mul_pair last.fst).emit_pair.append prev.snd

/-- Realize the data action of the emitted instructions in postorder. The order
of evaluation is the order of compilation, not a commutative rearrangement. -/
theorem run_postfix {f : I → A → RatPair} (read : ∀ a, Feasible x (fun i ↦ (f i a).word))
    (e : LiteralExpr A) (stack : Feasible x y) :
    Feasible x (fun i ↦ (e.evalRat (f i)).word ++ y i) := by
  induction e generalizing y with
  | input a => exact (read a).append stack
  | rat q => exact stack.prepend (RatPair.mk q 0).word
  | neg _ ih => exact negate (ih stack)
  | conj _ ih => exact conjugate (ih stack)
  | add _ _ l r =>
    exact (combine_top false (r (l stack))).congr
      fun _ ↦ by rw [ite_eq_right (by decide : false ≠ true), Arithmetic.pairAdd_value]; rfl
  | mul _ _ l r =>
    exact (combine_top true (r (l stack))).congr
      fun _ ↦ by rw [ite_eq_left (rfl : true = true), Arithmetic.pairMul_value]; rfl

/-- An empty stack leaves just the one evaluated rational word. -/
theorem literal {f : I → A → RatPair} (read : ∀ a, Feasible x (fun i ↦ (f i a).word))
    (e : LiteralExpr A) : Feasible x (fun i ↦ (e.evalRat (f i)).word) :=
  (run_postfix read e (nil x)).congr fun _ ↦ List.append_nil _

/-- One actual bit program realizes the same result on arbitrary supplied suffixes
as the typed stack interpreter. The earlier bill is a separate conclusion. -/
theorem postfix_machine {read : I → A → Priced RatPair}
    (fetch : ∀ a, Feasible x (fun i ↦ (read i a).value.word))
    (e : LiteralExpr A) (stack : Feasible x y) :
    ∃ S : PolyTime, ∀ i c, ∃ t,
      Postfix.execute (read i) (Postfix.compile e) ⟨y i, c⟩ = some t ∧
      runBitRam S.prog (x i) (S.C * ((x i).length + 1) ^ S.d) = some t.value ∧
      t.work + (e.run (read i)).value.word.length ≤ c + 3 * (e.run (read i)).work := by
  obtain ⟨S, h⟩ := (run_postfix (f := fun i a ↦ (read i a).value) fetch e stack).compile
  refine ⟨S, fun i c ↦ ?_⟩
  obtain ⟨_, run, cost⟩ := Postfix.execute_compile_of_frame Arithmetic.load_frame
    Arithmetic.pairAdd_frame Arithmetic.pairMul_frame (read i) e (y i) c
  refine ⟨_, run, ?_, cost⟩
  rw [LiteralExpr.run_value]
  exact h i

end SpectralSoundness.Compute.Feasible

end
