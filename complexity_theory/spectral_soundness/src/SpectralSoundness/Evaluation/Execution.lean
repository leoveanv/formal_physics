/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Evaluation.Stack

/-!
# Correctness and cost of postorder execution

The three arithmetic framing bounds pay for writing each result and reading it back.
Together with the original charge this gives a factor of three for the stack machine.
No shape or parseability condition is imposed on the old stack.

* `execute_compile_of_frame` reserves the price of one future pop. This lets a parent
  consume its operands without charging again for any work below them.
* `execute_dense_of_frame` runs the cells in reverse to leave the records in forward
  order. Reindexing each axis by the basis equivalence recovers the dense evaluator's
  double sum of charges, including every occurrence of an input query.
-/

public section

namespace SpectralSoundness.Reduction.Postfix

open Arithmetic

variable {α : Type} {a q : ℕ}

-- Only a successful prefix supplies a state from which the remaining code can run.
private theorem execute_append {read : α → Priced RatPair} {p : List (Op α)}
    {s t : Priced (List Bool)} (h : execute read p s = some t) (q : List (Op α)) :
    execute read (p ++ q) s = execute read q t := by
  unfold execute at *
  rw [List.foldlM_append, h]
  rfl

private theorem execute_singleton (read : α → Priced RatPair) (op : Op α)
    (s : Priced (List Bool)) : execute read [op] s = step read s op := by
  simp only [execute, List.foldlM_cons, List.foldlM_nil, bind_pure]

-- A freshly written record determines its own endpoint, even above malformed bits.
private theorem pop_word (z : RatPair) (tail : List Bool) (work : ℕ) :
    pop ⟨z.word ++ tail, work⟩ = some (z, ⟨tail, work + z.word.length⟩) := by
  rw [pop, RatPair.readWord_append]
  rfl

-- The prior budget already includes any operand pops. Two copies of the local charge
-- suffice for the new push's framing bits and the reserve for a later pop.
private theorem finish_push {tail : List Bool} {start paid prior : ℕ} {z : Priced RatPair}
    (hf : z.value.word.length ≤ z.work) (hp : paid ≤ start + 3 * prior) :
    ∃ work, some (push ⟨tail, paid⟩ z) =
        some ⟨(LiteralExpr.visit prior z).value.word ++ tail, work⟩ ∧
      work + (LiteralExpr.visit prior z).value.word.length ≤
        start + 3 * (LiteralExpr.visit prior z).work := by
  refine ⟨_, rfl, ?_⟩
  dsimp only [push, LiteralExpr.visit]
  omega

-- The digit order enumerates each basis word exactly once, including at arity zero.
private theorem sum_axis (f : (Fin a → Fin q) → ℕ) :
    (((List.finRange (q ^ a)).map finFunctionFinEquiv.symm).map f).sum = ∑ i, f i := by
  rw [List.map_map, List.finRange, List.map_ofFn, List.sum_ofFn]
  exact finFunctionFinEquiv.symm.sum_comp f

-- Split the row-major list at row boundaries before reindexing each column sum.
private theorem sum_cells (f : (Fin a → Fin q) × (Fin a → Fin q) → ℕ) :
    ((cells a q).map f).sum = ∑ i, ∑ j, f (i, j) := by
  rw [cells, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, sum_axis]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Function.comp_apply, List.map_map]
  exact sum_axis (fun j ↦ f (i, j))

variable (hload : ∀ z : RatPair, (load z).value.word.length ≤ (load z).work)
    (hadd : ∀ x y : RatPair, (pairAdd x y).value.word.length ≤ (pairAdd x y).work)
    (hmul : ∀ x y : RatPair, (pairMul x y).value.word.length ≤ (pairMul x y).work)

include hload hadd hmul

/-- On any suffix and prior bill, compiled code pushes exactly the recursive answer.
The bound includes reading that answer back once, even at the root. -/
theorem execute_compile_of_frame (read : α → Priced RatPair) (e : LiteralExpr α)
    (tail : List Bool) (start : ℕ) :
    ∃ work, execute read (compile e) ⟨tail, start⟩ =
        some ⟨(e.run read).value.word ++ tail, work⟩ ∧
      work + (e.run read).value.word.length ≤ start + 3 * (e.run read).work := by
  induction e generalizing tail start with
  | input _ =>
    rw [compile, LiteralExpr.run, execute_singleton, step]
    dsimp only
    exact finish_push (hload _) (by omega)
  | rat _ =>
    rw [compile, LiteralExpr.run, execute_singleton, step]
    exact finish_push (hload _) le_rfl
  | neg e ih | conj e ih =>
    obtain ⟨c, hc, he⟩ := ih tail start
    rw [compile, LiteralExpr.run, execute_append hc, execute_singleton, step, pop_word]
    exact finish_push (hload _) he
  | add e f ihe ihf | mul e f ihe ihf =>
    -- The right subtree preserves the left record. Pop right first, then left.
    obtain ⟨c, hc, he⟩ := ihe tail start
    obtain ⟨d, hd, hf⟩ := ihf ((e.run read).value.word ++ tail) c
    rw [compile, LiteralExpr.run, List.append_assoc, execute_append hc, execute_append hd,
      execute_singleton, step]
    simp only [pop_word, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    refine finish_push ?_ (by omega)
    simp only [hadd, hmul]

-- Execute the tail first, retaining the pop reserve for the entire output prefix.
private theorem execute_reverse {ι : Type} (read : α → Priced RatPair)
    (entry : ι → LiteralExpr α) (order : List ι) (tail : List Bool) (start : ℕ) :
    ∃ work, execute read (order.reverse.flatMap fun i ↦ compile (entry i)) ⟨tail, start⟩ =
        some ⟨(order.flatMap fun i ↦ ((entry i).run read).value.word) ++ tail, work⟩ ∧
      work + (order.flatMap fun i ↦ ((entry i).run read).value.word).length ≤
        start + 3 * (order.map fun i ↦ ((entry i).run read).work).sum := by
  induction order with
  | nil => exact ⟨start, rfl, le_rfl⟩
  | cons i rest ih =>
    obtain ⟨c, hc, htail⟩ := ih
    obtain ⟨d, hd, hi⟩ := execute_compile_of_frame hload hadd hmul read (entry i)
      ((rest.flatMap fun j ↦ ((entry j).run read).value.word) ++ tail) c
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, execute_append hc,
      List.flatMap_cons, List.append_assoc, List.length_append, List.map_cons, List.sum_cons]
    exact ⟨d, hd, by omega⟩

/-- The dense program succeeds with the exact row-major bit stream and costs at most
three times recursive evaluation when all three arithmetic primitives cover framing. -/
theorem execute_dense_of_frame (T : MatrixTemplate α (Fin a → Fin q))
    (read : α → Priced RatPair) :
    ∃ out : Priced (List Bool),
      execute read (dense T) ⟨[], 0⟩ = some out ∧
      out.value = matrixBits (T.run read).value ∧ out.work ≤ 3 * (T.run read).work := by
  obtain ⟨work, hrun, hwork⟩ := execute_reverse hload hadd hmul read
    (fun ij ↦ T.entry ij.1 ij.2) (cells a q) [] 0
  rw [List.append_nil] at hrun
  rw [Nat.zero_add, sum_cells] at hwork
  exact ⟨_, hrun, rfl, Nat.le_of_add_right_le hwork⟩

end SpectralSoundness.Reduction.Postfix

end
