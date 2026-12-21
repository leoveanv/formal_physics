/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Cells

/-!
# Exact cell programs for copies and reflections

The supplied tape computes the entries of one block. Its literal addresses and even
their type may vary with the instance. Only the coordinates, tensor order and copy
count are fixed when assembling the program. Each arithmetic step reads and emits
canonical rational pairs, so the result agrees with the tree on the supplied data
without any projector or commutation assumptions.

* `literal_add_word`, `literal_mul_word` and `literal_neg_word` implement individual gates.
* `sum_list_word` and `prod_list_word` follow the list recursions of the literal syntax.
* `sub_cell` and `complement_cell` implement subtraction at a fixed pair of coordinates.
* `wire_tensor_cell` combines cells on possibly different wire types in the given order.
* `repeated_cells` applies this to all passes after unpacking each port into copies.
* `reflect_cells` evaluates the two subtractions of the reflection template.
-/

public section

namespace SpectralSoundness.Access

open Compute Reduction

variable {I : Type} {x : I → Bits} {A : I → Type} {v : (i : I) → A i → RatPair}

variable {e f : (i : I) → LiteralExpr (A i)}

/-- Add two varying expressions using their canonical rational words as operands. -/
theorem literal_add_word (he : Feasible x (fun i ↦ ((e i).evalRat (v i)).word))
    (hf : Feasible x (fun i ↦ ((f i).evalRat (v i)).word)) :
    Feasible x (fun i ↦ (((e i).add (f i)).evalRat (v i)).word) :=
  (he.import_pair.add_pair hf.import_pair).emit_pair.congr
    fun _ ↦ by rw [Arithmetic.pairAdd_value]; rfl

/-- Multiply without dropping either imaginary component or rounding the result. -/
theorem literal_mul_word (he : Feasible x (fun i ↦ ((e i).evalRat (v i)).word))
    (hf : Feasible x (fun i ↦ ((f i).evalRat (v i)).word)) :
    Feasible x (fun i ↦ (((e i).mul (f i)).evalRat (v i)).word) :=
  (he.import_pair.mul_pair hf.import_pair).emit_pair.congr
    fun _ ↦ by rw [Arithmetic.pairMul_value]; rfl

/-- Negate both signed fractions, keeping zeros in canonical form. -/
theorem literal_neg_word (he : Feasible x (fun i ↦ ((e i).evalRat (v i)).word)) :
    Feasible x (fun i ↦ ((e i).neg.evalRat (v i)).word) := by
  have p := he.import_pair
  apply Feasible.emit_pair
  exact p.real_part.neg_rat.pair p.imag_part.neg_rat

variable {J : Type} {term : (i : I) → J → LiteralExpr (A i)}

/-- A fixed list of summands may repeat labels and starts from rational zero. -/
theorem sum_list_word (l : List J)
    (h : ∀ j, Feasible x (fun i ↦ ((term i j).evalRat (v i)).word)) :
    Feasible x (fun i ↦ ((LiteralExpr.sumList (term i) l).evalRat (v i)).word) := by
  induction l with
  | nil => exact Feasible.const x (RatPair.mk 0 0).word
  | cons j l ih => exact literal_add_word (h j) ih

/-- Use the syntax's right-associated product, including its terminal rational one. -/
theorem prod_list_word (l : List J)
    (h : ∀ j, Feasible x (fun i ↦ ((term i j).evalRat (v i)).word)) :
    Feasible x (fun i ↦ ((LiteralExpr.prodList (term i) l).evalRat (v i)).word) := by
  induction l with
  | nil => exact Feasible.const x (RatPair.mk 1 0).word
  | cons j l ih => exact literal_mul_word (h j) ih

section Cells

variable {X : Type} {P R : (i : I) → MatrixTemplate (A i) X} {u w : X}

/-- Entrywise subtraction uses the same fixed coordinates for both tables. -/
theorem sub_cell (hp : Feasible x (fun i ↦ atCell (P i) (v i) u w))
    (hr : Feasible x (fun i ↦ atCell (R i) (v i) u w)) :
    Feasible x (fun i ↦ atCell ((P i).sub (R i)) (v i) u w) := by
  unfold atCell at hp hr
  exact literal_add_word hp (literal_neg_word hr)

/-- The identity term is a fixed Kronecker delta, not a scalar one on every cell. -/
theorem complement_cell [DecidableEq X] (h : Feasible x (fun i ↦ atCell (P i) (v i) u w)) :
    Feasible x (fun i ↦ atCell (P i).complement (v i) u w) := by
  unfold MatrixTemplate.complement
  apply sub_cell _ h
  exact Feasible.const x (RatPair.mk (if u = w then 1 else 0) 0).word

end Cells

/-- Each wire contributes the cell selected by its own coordinate type, in port order. -/
theorem wire_tensor_cell {Y : J → Type} {t : ℕ} (ports : Fin t ≃ J)
    {P : (i : I) → (j : J) → MatrixTemplate (A i) (Y j)} {u w : ∀ j, Y j}
    (h : ∀ j, Feasible x (fun i ↦ atCell (P i j) (v i) (u j) (w j))) :
    Feasible x (fun i ↦ atCell (MatrixTemplate.wireTensor ports (P i)) (v i) u w) := by
  unfold atCell MatrixTemplate.wireTensor
  apply prod_list_word
  exact fun k ↦ h (ports k)

variable {q d : ℕ} {T : (i : I) → MatrixTemplate (A i) (Fin d → Fin q)}

/-- Unpack both port words into copies and complement the product of all passes. -/
theorem repeated_cells (t : ℕ)
    (h : ∀ u w, Feasible x (fun i ↦ atCell (T i) (v i) u w)) :
    ∀ u w, Feasible x (fun i ↦ atCell ((T i).repeated t) (v i) u w) := by
  intro u w
  -- Both axes use the same fixed permutation; no input-dependent port search is needed.
  let b := Repetition.siteBasis q t (Fin d)
  change Feasible x (fun i ↦ atCell ((T i).rejection Finset.univ) (v i) (b u) (b w))
  simp only [MatrixTemplate.rejection, Finset.mem_univ, ↓reduceIte]
  apply complement_cell
  apply wire_tensor_cell
  exact fun j ↦ complement_cell (h (b u j) (b w j))

/-- The reflection subtracts the original reject once more from its complement. -/
theorem reflect_cells
    (h : ∀ u w, Feasible x (fun i ↦ atCell (T i) (v i) u w)) :
    ∀ u w, Feasible x (fun i ↦ atCell ((T i).reflection) (v i) u w) :=
  fun u w ↦ sub_cell (complement_cell (h u w)) (h u w)

end SpectralSoundness.Access

end
