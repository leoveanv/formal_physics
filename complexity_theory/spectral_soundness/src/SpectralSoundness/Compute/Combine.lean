/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Branch
public import SpectralSoundness.Compute.Iteration
import SpectralSoundness.Compute.Frames
import SpectralSoundness.Compute.Pairs

/-!
# Composing computations on words

To use one argument twice, first copy its frame. Run the first program
with the saved argument underneath it. Store its answer on another stack
while evaluating the second. Both calls see arbitrary scratch suffixes,
so the caller's saved data survive. Finish by pairing or concatenation.

The two projections use the same split program and charge every bit moved.
Branching on an independently computed bit uses a copy of the input, so
the branch can still read the entire original instance.

* `pair` frames both answers to the same input; `fst` and `snd` select a component.
* `branch` chooses a subprogram by a computed flag.
-/

public section

namespace SpectralSoundness.Compute.Feasible

variable {I : Type} {x y z : I → Bits}

/-- Replace an operand by the empty frame. -/
theorem nil (x : I → Bits) : Feasible x (fun _ ↦ []) := by
  obtain ⟨p, erase⟩ := erase_top
  refine of_run (p := .seq p (.push .main false))
    (((Small.self _).clock 100 1).add (.const _ 1)) ?_
  intro i s
  rw [pow_one]
  exact (erase (x i) s).seq (.push _ .main false)

/-- A fixed string needs a fixed finite prefix program and a scan of the input. -/
theorem const (x : I → Bits) (v : Bits) : Feasible x (fun _ ↦ v) :=
  ((nil x).prepend v).congr fun _ ↦ List.append_nil _

-- The cost of the second call is measured at the original input, not the first answer.
private theorem combine (h : Feasible x y) (g : Feasible x z) (f : Bits → Bits → Bits)
    (last : ∃ p : Cmd, ∀ (u v : Bits) (s : Deck),
      Run p (onTop u (onTop v s)) (onTop (f u v) s) (100 * (u.length + 1))) :
    Feasible x (fun i ↦ f (y i) (z i)) := by
  have mid := h.growth
  obtain ⟨p, K, d, first⟩ := h
  obtain ⟨q, L, e, second⟩ := g
  obtain ⟨dup, copy⟩ := copy_top
  obtain ⟨sub, under⟩ := under_top q
  obtain ⟨endp, finish⟩ := last
  have w := Small.self (width x)
  have pay := (Small.const (width x) 100).mul (mid.add (.const _ 1))
  have start := (Small.const (width x) 100).mul (w.add (.const _ 1))
  refine of_run (p := .seq dup (.seq p (.seq sub endp)))
    (start.add ((w.clock K d).add ((pay.add (w.clock L e)).add pay))) ?_
  intro i s
  exact (copy (x i) s).seq ((first i (onTop (x i) s)).seq
    ((under (y i) (x i) (z i) s _ (second i)).seq (finish (y i) (z i) s)))

/-- Compute both words from the same input and pair them unambiguously. -/
theorem pair (h : Feasible x y) (g : Feasible x z) :
    Feasible x (fun i ↦ pack (y i) (z i)) :=
  combine h g pack join_top

/-- Concatenation has no inner marker separating the two payloads. -/
theorem append (h : Feasible x y) (g : Feasible x z) :
    Feasible x (fun i ↦ y i ++ z i) :=
  combine h g (· ++ ·) append_top

/-- Reverse data bits, not the binary representation of the frame. -/
theorem reverse (h : Feasible x y) : Feasible x (fun i ↦ (y i).reverse) := by
  obtain ⟨p, rev⟩ := reverse_top
  exact h.trans ⟨p, 100, 1, fun i s ↦ by rw [pow_one]; exact rev (y i) s⟩

/-- Project the right word, skipping the whole framed prefix. -/
theorem snd (h : Feasible x (fun i ↦ pack (y i) (z i))) : Feasible x z := by
  obtain ⟨p, split⟩ := split_top
  obtain ⟨q, erase⟩ := erase_top
  refine h.trans ⟨.seq p q, 200, 1, ?_⟩
  intro i s
  exact ((split (y i) (z i) s).seq (erase _ _)).weaken (by rw [pow_one, pack_length]; omega)

/-- Project the left word. The right word is discarded, not left as scratch. -/
theorem fst (h : Feasible x (fun i ↦ pack (y i) (z i))) : Feasible x y := by
  obtain ⟨p, split⟩ := split_top
  obtain ⟨q, swap⟩ := swap_top
  obtain ⟨u, erase⟩ := erase_top
  refine h.trans ⟨.seq p (.seq q u), 300, 1, ?_⟩
  intro i s
  exact ((split (y i) (z i) s).seq ((swap _ _ _).seq (erase _ _))).weaken
    (by rw [pow_one, pack_length]; omega)

/-- Produce a self-delimiting single word without an additional suffix. -/
theorem framed (h : Feasible x y) : Feasible x (fun i ↦ frame (y i)) :=
  (h.pair (nil x)).congr fun _ ↦ List.append_nil _

/-- Case analysis on a computed bit. Each branch is only asked about its own inputs. -/
theorem branch {b : I → Bool} (flag : Feasible x (fun i ↦ [b i]))
    (yes : Feasible (fun i : {i // b i = true} ↦ x i.val) (fun i ↦ y i.val))
    (no : Feasible (fun i : {i // b i = false} ↦ x i.val) (fun i ↦ y i.val)) :
    Feasible x y :=
  (flag.append (id x)).trans (by_flag b yes no)

/-- Pointwise conditional with both branches defined on the whole input domain. -/
theorem ite {b : I → Bool} (flag : Feasible x (fun i ↦ [b i]))
    (yes : Feasible x y) (no : Feasible x z) :
    Feasible x (fun i ↦ if b i then y i else z i) :=
  branch flag ((yes.reindex Subtype.val).congr fun i ↦ (ite_eq_left i.property).symm)
    ((no.reindex Subtype.val).congr fun i ↦ (ite_eq_right (by simp [i.property])).symm)

end SpectralSoundness.Compute.Feasible

end
