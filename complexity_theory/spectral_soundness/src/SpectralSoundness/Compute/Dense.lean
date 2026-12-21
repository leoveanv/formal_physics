/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Postfix
public import SpectralSoundness.Compute.Bounded

/-!
# Dense answers of fixed arithmetic programs

For any one matrix of expression trees, each literal fetch can be an
arbitrary computation on the same variable input. Use the fixed cells
in the declared order and concatenate their canonical answers. No
runtime bound on the numerical sizes of the operands is postulated.
The basis dimension and expression shape are fixed before the input.

* `matrix_words` writes the mixed-radix enumeration of rational entries.
* `select_template` couples a computed finite choice to the corresponding leaf fetches.
-/

public section

namespace SpectralSoundness.Compute.Feasible

open Reduction

variable {I A : Type} {q a : ℕ} {x : I → Bits}

/-- Assemble a dense output in row-major order from algorithms for the individual
entries. The ambient family can have arbitrarily many different data words. -/
theorem matrix_words {M : I → Matrix (Fin a → Fin q) (Fin a → Fin q) RatPair}
    (entry : ∀ i j, Feasible x (fun z ↦ (M z i j).word)) :
    Feasible x (fun z ↦ Postfix.matrixBits (M z)) :=
  unroll (Postfix.cells a q) (fun z ij ↦ (M z ij.1 ij.2).word) fun _ _ ↦ entry ..

/-- An arithmetic table with fixed shape can be evaluated on variable fetched values.
Each tree uses the verified postorder computation. -/
theorem template {f : I → A → RatPair}
    (read : ∀ a, Feasible x (fun i ↦ (f i a).word))
    (T : MatrixTemplate A (Fin a → Fin q)) :
    Feasible x (fun i ↦ Postfix.matrixBits (T.evalRat (f i))) :=
  matrix_words fun u v ↦ literal read (T.entry u v)

/-- A finite family of templates only requires a program for selecting its
index and programs for obtaining the values of the leaves of that template. -/
theorem select_template {B : Type} [Finite B] (tag : I → B) (e : B → Bits)
    (inj : Function.Injective e) (selector : Feasible x (fun i ↦ e (tag i)))
    (T : B → MatrixTemplate A (Fin a → Fin q)) (f : I → A → RatPair)
    (read : ∀ b u, Feasible (fun i : {i // tag i = b} ↦ x i.val)
      (fun i ↦ (f i.val u).word)) :
    Feasible x (fun i ↦ Postfix.matrixBits ((T (tag i)).evalRat (f i))) := by
  refine finite tag inj selector ?_
  intro b
  refine (template (f := fun i : {i // tag i = b} ↦ f i.val) (read b) (T b)).congr ?_
  intro i
  rw [i.property]

end SpectralSoundness.Compute.Feasible

end
