/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Combine
public import Mathlib.Data.Fintype.EquivFin

/-!
# Finite control without instance-dependent advice

A finite selector can stand for an instruction, a fixed-size pattern,
or an index in a bounded basis. Every comparison must itself be realized
on the input string. For each fixed outcome the selected program only
has to work on its fiber. A finite chain of actual conditional commands
then realizes all the fibers at once.

Similarly, assembling one word for every member of a fixed list does
not require a bound uniform in an unbounded enumeration.

* `dispatch` selects one of finitely many programs; `lookup` returns a stored value.
* `unroll` concatenates the answers in the order of a fixed list.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I A : Type} {x y : I → Bits}

-- The empty family still has a uniform program even when no output is specified.
private theorem in_list [DecidableEq A] (l : List A) (key : I → A)
    (all : ∀ i, key i ∈ l)
    (test : ∀ a, Feasible x (fun i ↦ [decide (key i = a)]))
    (fiber : ∀ a, Feasible (fun i : {i // key i = a} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y := by
  induction l generalizing I with
  | nil => exact (nil x).congr fun i ↦ (List.not_mem_nil (all i)).elim
  | cons a l ih =>
    refine branch (test a) ?_ ?_
    · exact (fiber a).reindex fun i : {i // decide (key i = a) = true} ↦
        ⟨i.val, of_decide_eq_true i.property⟩
    let J := {i // decide (key i = a) = false}
    refine ih (I := J) (fun i ↦ key i.val) ?_ (fun b ↦ (test b).reindex Subtype.val) ?_
    · intro i
      exact (List.mem_cons.mp (all i.val)).resolve_left (of_decide_eq_false i.property)
    · intro b
      exact (fiber b).reindex fun i : {i : J // key i.val = b} ↦ ⟨i.val.val, i.property⟩

/-- Dispatch on finitely many alternatives by executable equality tests. -/
theorem dispatch [Finite A] [DecidableEq A] (key : I → A)
    (test : ∀ a, Feasible x (fun i ↦ [decide (key i = a)]))
    (fiber : ∀ a, Feasible (fun i : {i // key i = a} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y := by
  let _ := Fintype.ofFinite A
  exact in_list Finset.univ.toList key (by simp) test fiber

/-- Fixed tables need no uniformity across a parameter that was fixed before
the input. Every selector comparison still has to be computed. -/
theorem lookup [Finite A] [DecidableEq A] (key : I → A)
    (test : ∀ a, Feasible x (fun i ↦ [decide (key i = a)])) (value : A → Bits) :
    Feasible x (fun i ↦ value (key i)) :=
  dispatch key test fun a ↦ (const _ (value a)).congr fun i ↦ congrArg value i.property.symm

/-- Concatenate the outputs of a fixed list of programs in list order. -/
theorem unroll (l : List A) (f : I → A → Bits)
    (h : ∀ a ∈ l, Feasible x (fun i ↦ f i a)) :
    Feasible x (fun i ↦ l.flatMap (f i)) := by
  induction l with
  | nil => exact nil x
  | cons a l ih =>
    exact (h a List.mem_cons_self).append (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))

end SpectralSoundness.Compute.Feasible

end
