/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Cells

/-!
# Ordered contraction of the selected passes

The answer consumer knows a common list length and basis size. The row indices,
axis type and literal addresses may vary with the input. Each factor is accessed
by position, so equal rows still contribute separately. Internal values stay
in the working fraction format until the final reject entry is written.

* `contract_components` sums products along the prescribed basis enumeration.
* `product_components` multiplies the head on the left of the ordered tail.
* `ordered_cells` complements each factor and then the joint pass, without
  requiring commutation of the substituted matrices.
-/

public section

namespace SpectralSoundness.Access

open Compute Reduction

variable {I : Type} {x : I → Bits} {A X J : I → Type}

section

variable {d : ℕ}
    (v : (i : I) → A i → RatPair) (basis : (i : I) → Fin d ≃ X i)

-- The addition tree is fixed even when its summands have different address types.
private theorem sum_components (f : (i : I) → Fin d → LiteralExpr (A i)) (l : List (Fin d))
    (h : ∀ k, Feasible x (fun i ↦ components ((f i k).evalRat (v i)))) :
    Feasible x (fun i ↦ components ((LiteralExpr.sumList (f i) l).evalRat (v i))) := by
  induction l with
  | nil => exact Feasible.const x (components ⟨0, 0⟩)
  | cons k l ih =>
    exact ((h k).add_pair ih).congr fun _ ↦ by rw [Arithmetic.pairAdd_value]; rfl

-- The two operands use the same intermediate coordinate, in opposite slots.
private theorem contract_components (T U : (i : I) → MatrixTemplate (A i) (X i))
    (ht : ∀ u w, Feasible x (fun i ↦ components ((T i).evalRat (v i) (basis i u) (basis i w))))
    (hu : ∀ u w, Feasible x (fun i ↦ components ((U i).evalRat (v i) (basis i u) (basis i w)))) :
    ∀ u w, Feasible x (fun i ↦ components
      (((T i).mul (U i) (basis i)).evalRat (v i) (basis i u) (basis i w))) := by
  intro u w
  refine sum_components v (fun i k ↦ .mul ((T i).entry (basis i u) (basis i k))
    ((U i).entry (basis i k) (basis i w))) (List.finRange d) ?_
  intro k
  exact ((ht u k).mul_pair (hu k w)).congr fun _ ↦ by rw [Arithmetic.pairMul_value]; rfl

variable [∀ i, DecidableEq (X i)]

-- Equality on the varying axis reduces to a fixed comparison on the basis.
private theorem identity_components (u w : Fin d) :
    Feasible x (fun i ↦ components
      (MatrixTemplate.identity.evalRat (v i) (basis i u) (basis i w))) := by
  refine (Feasible.const x (components ⟨if u = w then 1 else 0, 0⟩)).congr ?_
  intro i
  simp only [MatrixTemplate.evalRat, Matrix.of_apply, MatrixTemplate.identity,
    MatrixTemplate.rational, LiteralExpr.evalRat, Equiv.apply_eq_iff_eq]

-- Complementation subtracts the entry from a delta, not always from one.
private theorem complement_components (T : (i : I) → MatrixTemplate (A i) (X i))
    (h : ∀ u w, Feasible x (fun i ↦ components ((T i).evalRat (v i) (basis i u) (basis i w)))) :
    ∀ u w, Feasible x (fun i ↦ components
      ((T i).complement.evalRat (v i) (basis i u) (basis i w))) := by
  intro u w
  have delta := identity_components (x := x) v basis u w
  have z := h u w
  exact (delta.real_part.add_rat z.real_part.neg_rat).pair
    (delta.imag_part.add_rat z.imag_part.neg_rat)

-- Induction on the shared length removes exactly one factor from every family member.
private theorem product_components (P : (i : I) → J i → MatrixTemplate (A i) (X i))
    (l : (i : I) → List (J i)) (n : ℕ) (len : ∀ i, (l i).length = n)
    (entry : ∀ j (hj : ∀ i, j < (l i).length) (u w : Fin d), Feasible x (fun i ↦
      components ((P i ((l i)[j]'(hj i))).evalRat (v i) (basis i u) (basis i w)))) :
    ∀ u w, Feasible x (fun i ↦ components
      ((MatrixTemplate.ordered (basis i) (P i) (l i)).evalRat (v i) (basis i u) (basis i w))) := by
  induction n generalizing l with
  | zero =>
    intro u w
    refine (identity_components (x := x) v basis u w).congr ?_
    intro i
    rw [List.eq_nil_of_length_eq_zero (len i), MatrixTemplate.ordered]
  | succ n ih =>
    have pos (i : I) : 0 < (l i).length := by rw [len i]; exact Nat.succ_pos _
    have size (i : I) : (l i).tail.length = n := by rw [List.length_tail, len i, Nat.succ_sub_one]
    have tail := ih (fun i ↦ (l i).tail) size (by
      intro j hj u w
      have idx (i : I) : j + 1 < (l i).length :=
        Nat.lt_sub_iff_add_lt.mp (by rw [← List.length_tail]; exact hj i)
      exact (entry (j + 1) idx u w).congr fun i ↦ by rw [List.getElem_tail])
    intro u w
    refine (contract_components v basis (fun i ↦ P i ((l i)[0]'(pos i)))
      (fun i ↦ MatrixTemplate.ordered (basis i) (P i) (l i).tail)
      (entry 0 pos) tail u w).congr ?_
    intro i
    rw [← MatrixTemplate.ordered.eq_2, List.getElem_zero_eq_head, List.cons_head_tail]

end

variable [∀ i, DecidableEq (X i)] {d : ℕ}

/-- Compute the canonical reject word at each fixed pair of basis positions from
the individual reject entries in scan order, including the empty scan. -/
theorem ordered_cells (v : (i : I) → A i → RatPair)
    (basis : (i : I) → Fin d ≃ X i)
    (P : (i : I) → J i → MatrixTemplate (A i) (X i)) (l : (i : I) → List (J i))
    (n : ℕ) (len : ∀ i, (l i).length = n)
    (entry : ∀ j (hj : ∀ i, j < (l i).length) (u w : Fin d),
      Feasible x (fun i ↦ atCell (P i ((l i)[j]'(hj i))) (v i) (basis i u) (basis i w))) :
    ∀ u w : Fin d, Feasible x (fun i ↦
      atCell (MatrixTemplate.reject (basis i) (P i) (l i)) (v i) (basis i u) (basis i w)) := by
  intro u w
  unfold atCell
  apply Feasible.emit_pair
  refine complement_components v basis
    (fun i ↦ MatrixTemplate.ordered (basis i) (fun j ↦ (P i j).complement) (l i)) ?_ u w
  refine product_components v basis (fun i j ↦ (P i j).complement) l n len ?_
  intro j hj
  refine complement_components v basis (fun i ↦ P i ((l i)[j]'(hj i))) ?_
  intro a b
  exact Feasible.import_pair (entry j hj a b)

end SpectralSoundness.Access

end
