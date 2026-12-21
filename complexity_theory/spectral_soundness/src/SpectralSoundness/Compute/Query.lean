/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Numbers

/-!
# Reading a literal query from its physical tape

The arity is unary and gives both basis lengths. The terminating
unary precision and literal length follow those two basis assignments.
Parse in that order. In particular a bit at the front of a literal is
not the first bit of the query.

All projections compute on actual encodings. Untrusted tapes are covered
by the compiler's input-independent clock rather than by a claim that the
literal language can be recognized.

* `count_prefix` and `after_count` isolate the initial tally and its suffix.
* `query_fields` and `query` connect the working fields to literal requests.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction LiteralQuery

variable {I : Type} {x y : I → Bits} {n : I → ℕ} {q : I → LiteralQuery}

/-- Terminate a unary count with its delimiter. -/
theorem terminate (h : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ unary (n i)) :=
  h.append (const _ [false])

/-- Recover the count without copying the terminator. -/
theorem count_prefix (h : Feasible x (fun i ↦ unary (n i) ++ y i)) :
    Feasible x (fun i ↦ tally (n i)) := by
  refine unary_fst (v := y) ?_
  exact h.congr fun i ↦ by simp [unary, tally]

/-- Consume an entire terminated count, retaining just its suffix. -/
theorem after_count (h : Feasible x (fun i ↦ unary (n i) ++ y i)) :
    Feasible x y := by
  refine unary_snd (n := n) ?_
  exact h.congr fun i ↦ by simp [unary, tally]

/-- The basis words use one bit per indicated port. -/
private theorem basis_size {a : ℕ} (u : Fin a → Fin 2) : (basis u).length = a := by
  simp [basis]

-- Use one bundled equality so that every subsequent projection reads the same suffix.
private theorem cut (h : Feasible x (fun i ↦ (q i).encode)) :
    Feasible x (fun i ↦ unary (q i).arity ++
      (basis (q i).out ++ (basis (q i).src ++
        (unary (q i).precision ++ (unary (q i).word.length ++ (q i).word))))) :=
  h.congr fun i ↦ by simp only [encode, List.append_assoc]

/-- Recover all query parts without a free decoder or any semantic tests.
The output order is arity, row, column, precision and the unmodified word. -/
theorem query_fields (h : Feasible x (fun i ↦ (q i).encode)) :
    Feasible x (fun i ↦ tally (q i).arity) ∧
    Feasible x (fun i ↦ basis (q i).out) ∧
    Feasible x (fun i ↦ basis (q i).src) ∧
    Feasible x (fun i ↦ tally (q i).precision) ∧
    Feasible x (fun i ↦ (q i).word) := by
  have t := cut h
  have a := t.count_prefix
  have u := t.after_count
  have row := (u.take a).congr (z := fun i ↦ basis (q i).out)
    fun _ ↦ List.take_left' (basis_size _)
  have tail := (u.drop a).congr (z := fun i ↦ basis (q i).src ++
    (unary (q i).precision ++ (unary (q i).word.length ++ (q i).word)))
    fun _ ↦ List.drop_left' (basis_size _)
  have col := (tail.take a).congr (z := fun i ↦ basis (q i).src)
    fun _ ↦ List.take_left' (basis_size _)
  have last := (tail.drop a).congr (z := fun i ↦ unary (q i).precision ++
    (unary (q i).word.length ++ (q i).word)) fun _ ↦ List.drop_left' (basis_size _)
  exact ⟨a, row, col, last.count_prefix, last.after_count.after_count⟩

/-- Assemble the exact request including both terminators after the basis words. -/
theorem query (a : Feasible x (fun i ↦ tally (q i).arity))
    (row : Feasible x (fun i ↦ basis (q i).out)) (col : Feasible x (fun i ↦ basis (q i).src))
    (p : Feasible x (fun i ↦ tally (q i).precision)) (word : Feasible x (fun i ↦ (q i).word)) :
    Feasible x (fun i ↦ (q i).encode) :=
  ((((a.terminate.append row).append col).append p.terminate).append word.length.terminate).append
    word

end SpectralSoundness.Compute.Feasible

end
