/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Bound

/-!
# Framed computations with arbitrary continuations

Only a push increases the main stack length. A call therefore pays
enough to bound the length of its answer without a separate assumption.
This fact is used when the output of one command is the input of another.

The parametric index tracks the mathematical data across a proof. Changing
that index never changes a program. The input seen by the next command is
precisely the bits left by the preceding command.

* `Run.growth` bounds the increase in stack length during a run.
* `reindex` changes only the instance family; `trans` composes actual programs.
-/

public section

namespace SpectralSoundness.Compute

/-- Each frame uses two bits per payload bit and one final marker. -/
theorem frame_length (x : Bits) : (frame x).length = 2 * x.length + 1 := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    simp only [frame, List.length_cons, ih]
    omega

/-- The extra frame around the first component is the only pairing overhead. -/
theorem pack_length (x y : Bits) :
    (pack x y).length = 2 * x.length + 1 + y.length := by
  rw [pack, List.length_append, frame_length]

/-- Every new main-stack bit needs a separate instruction. -/
theorem Run.growth {s t : Deck} {p : Cmd} {k : ℕ} (h : Run p s t k) :
    t.main.length ≤ s.main.length + k := by
  induction h with
  | skip | done => omega
  | push s i b =>
    cases i <;> simp [Deck.push, Deck.put, Deck.get]
  | pop s i =>
    cases i <;> simp only [Deck.pop, Deck.put, Deck.get, List.length_tail] <;> omega
  | seq | branch | next | weaken => omega

namespace Feasible

variable {I J : Type} {x y z : I → Bits}

/-- Supply the program with a bound on the actual cost of each instance. -/
theorem of_run {p : Cmd} {f : I → ℕ} (h : Small (width x) f)
    (run : ∀ i s, Run p (onTop (x i) s) (onTop (y i) s) (f i)) : Feasible x y := by
  obtain ⟨K, d, b⟩ := h
  exact ⟨p, K, d, fun i s ↦ (run i s).weaken (b i)⟩

/-- The word length bound follows from the same execution. -/
theorem growth (h : Feasible x y) : Small (width x) (width y) := by
  obtain ⟨p, K, d, b⟩ := h
  refine ((Small.self (width x)).add ((Small.self (width x)).clock K d)).of_le ?_
  intro i
  have g := (b i ⟨[], [], []⟩).growth
  simp only [onTop, List.append_nil, frame_length] at g
  unfold width
  omega

/-- A new parameterization of the same input-output pairs requires no new code. -/
theorem reindex (h : Feasible x y) (f : J → I) :
    Feasible (fun i ↦ x (f i)) (fun i ↦ y (f i)) := by
  obtain ⟨p, K, d, b⟩ := h
  exact ⟨p, K, d, fun i ↦ b (f i)⟩

/-- Replace a family of answers by pointwise equal words. -/
theorem congr (h : Feasible x y) (eq : ∀ i, y i = z i) : Feasible x z :=
  (funext eq : y = z) ▸ h

/-- The input itself is available at zero cost. -/
theorem id (x : I → Bits) : Feasible x x :=
  ⟨.skip, 0, 0, fun _ _ ↦ (Run.skip _).weaken (Nat.zero_le _)⟩

/-- Sequential composition. Only the original input length enters the new clock. -/
theorem trans (h : Feasible x y) (g : Feasible y z) : Feasible x z := by
  have mid := h.growth
  obtain ⟨p, K, d, b⟩ := h
  obtain ⟨q, L, e, c⟩ := g
  exact of_run (p := .seq p q) (((Small.self (width x)).clock K d).add (mid.clock L e))
    fun i s ↦ (b i s).seq (c i s)

/-- Prefix one data bit. The existing final marker remains in place. -/
theorem cons (h : Feasible x y) (b : Bool) : Feasible x (fun i ↦ b :: y i) :=
  h.trans ⟨.seq (.push .main b) (.push .main true), 2, 0,
    fun i s ↦ ((Run.push (onTop (y i) s) .main b).seq (.push _ .main true)).weaken
      (by simp)⟩

/-- Prefix a fixed register of bits in their original order. -/
theorem prepend (h : Feasible x y) (bs : Bits) : Feasible x (fun i ↦ bs ++ y i) := by
  induction bs with
  | nil => exact h
  | cons b _ ih => exact ih.cons b

/-- Discard the first bit and its marker when the operand is known to be nonempty. -/
theorem uncons (b : I → Bool) (x : I → Bits) :
    Feasible (fun i ↦ b i :: x i) x :=
  ⟨.seq (.pop .main) (.pop .main), 2, 0,
    fun i s ↦ ((Run.pop (onTop (b i :: x i) s) .main).seq (.pop _ .main)).weaken (by simp)⟩

end Feasible

end SpectralSoundness.Compute

end
