/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Templates
public import SpectralSoundness.State.Tensor
public import SpectralSoundness.State.Controlled
public import SpectralSoundness.Repetition.Embedding
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Ordered pass products and aligned copies

The syntax takes finite enumerations as data. Scalar sums and products may use any
enumeration, whereas the order of matrix factors is preserved literally. No test of
commutation, rank or equality of complex inputs occurs in the construction.

* `MatrixTemplate.mul` contracts a single local basis index. `ordered` and `reject`
  give the product and the complement of the product of passes in a supplied order.
* `controlledReject` selects a block without arithmetic between distinct labels.
  The state library's list order works even without commutation; any enumeration works
  when the legal rows commute.
* `wireTensor`, `rejection` and `repeated` treat copies as distinct tensor coordinates.
  The resulting bounds use only the table dimensions, local list length and copy count.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

variable {α ι J L : Type} {d t q : ℕ}

namespace EntryBound

/-- Scalar contraction cost, starting from a rational zero. -/
def sumTerms (a : EntryBound) : ℕ → EntryBound
  | 0 => ⟨0, 0⟩
  | n + 1 => a.add (sumTerms a n)

/-- Scalar tensor cost, with a factor one for the empty product. -/
def factors (a : EntryBound) : ℕ → EntryBound
  | 0 => .unit
  | n + 1 => a.mul (factors a n)

/-- A matrix product entry sums d products over the common basis. -/
def contract (a b : EntryBound) (d : ℕ) : EntryBound := (a.mul b).sumTerms d

/-- Right-associated matrix product of n local tests on a d-dimensional table. -/
def ordered (a : EntryBound) (d : ℕ) : ℕ → EntryBound
  | 0 => .unit
  | n + 1 => a.contract (ordered a d n) d

/-- One complement per test and one more for the joint failure event. -/
def reject (a : EntryBound) (d n : ℕ) : EntryBound := (a.complement.ordered d n).complement

/-- Copies need scalar multiplications rather than matrix contractions. -/
def repeated (a : EntryBound) (t : ℕ) : EntryBound := (a.complement.factors t).complement

end EntryBound

namespace LiteralExpr

/-- The arithmetic tree for a sum over a list, retaining repetitions. -/
def sumList (f : J → LiteralExpr α) : List J → LiteralExpr α
  | [] => .rat 0
  | j :: l => .add (f j) (sumList f l)

/-- The arithmetic tree for a product over a list, including the empty product. -/
def prodList (f : J → LiteralExpr α) : List J → LiteralExpr α
  | [] => .rat 1
  | j :: l => .mul (f j) (prodList f l)

/-- Substitution commutes with the finite addition tree. -/
theorem eval_sumList (f : J → LiteralExpr α) (l : List J) (v : α → ℂ) :
    (sumList f l).eval v = (l.map fun j ↦ (f j).eval v).sum := by
  induction l with
  | nil => exact Rat.cast_zero
  | cons j l ih => rw [sumList, eval, ih, List.map_cons, List.sum_cons]

/-- Substitution commutes with the finite multiplication tree. -/
theorem eval_prodList (f : J → LiteralExpr α) (l : List J) (v : α → ℂ) :
    (prodList f l).eval v = (l.map fun j ↦ (f j).eval v).prod := by
  induction l with
  | nil => exact Rat.cast_one
  | cons j l ih => rw [prodList, eval, ih, List.map_cons, List.prod_cons]

variable {f : J → LiteralExpr α} {a : EntryBound}

/-- Only the number of summands matters once their costs are bounded. -/
theorem within_sumList (h : ∀ j, (f j).Within a) (l : List J) :
    (sumList f l).Within (a.sumTerms l.length) := by
  induction l with
  | nil => exact within_zero _
  | cons j l ih => exact (h j).add ih

/-- Reusing the same literal in many factors requires no independence hypothesis. -/
theorem within_prodList (h : ∀ j, (f j).Within a) (l : List J) :
    (prodList f l).Within (a.factors l.length) := by
  induction l with
  | nil => exact within_one
  | cons j l ih => exact (h j).mul ih

end LiteralExpr

namespace MatrixTemplate

variable {T U : MatrixTemplate α ι} {a b : EntryBound}

/-- Contract the common basis in the supplied finite enumeration. -/
def mul (T U : MatrixTemplate α ι) (basis : Fin d ≃ ι) : MatrixTemplate α ι :=
  ⟨fun i j ↦ .sumList (fun k ↦ .mul (T.entry i (basis k)) (U.entry (basis k) j))
    (List.finRange d)⟩

/-- Matrix multiplication is exact for every enumeration of the intermediate index. -/
theorem eval_mul [Fintype ι] (T U : MatrixTemplate α ι) (basis : Fin d ≃ ι) (v : α → ℂ) :
    (T.mul U basis).eval v = T.eval v * U.eval v := by
  ext i j
  rw [eval_apply, Matrix.mul_apply, ← basis.sum_comp, Fin.sum_univ_def]
  exact LiteralExpr.eval_sumList _ _ _

/-- The only new dimension in the contraction bound is the number of summands. -/
theorem Within.mul (h : T.Within a) (k : U.Within b) (basis : Fin d ≃ ι) :
    (T.mul U basis).Within (a.contract b d) := by
  intro i j
  have hs := LiteralExpr.within_sumList
    (fun l ↦ (h i (basis l)).mul (k (basis l) j)) (List.finRange d)
  rw [List.length_finRange] at hs
  exact hs

section Ordered

variable [DecidableEq ι]

/-- Matrix factors in list order, including a final identity for the empty tail. -/
def ordered (basis : Fin d ≃ ι) (P : J → MatrixTemplate α ι) :
    List J → MatrixTemplate α ι
  | [] => identity
  | j :: l => (P j).mul (ordered basis P l) basis

/-- No reordering or commutativity is used to evaluate a specified product. -/
theorem eval_ordered [Fintype ι] (basis : Fin d ≃ ι) (P : J → MatrixTemplate α ι)
    (l : List J) (v : α → ℂ) :
    (ordered basis P l).eval v = (l.map fun j ↦ (P j).eval v).prod := by
  induction l with
  | nil => exact eval_identity _
  | cons j l ih => rw [ordered, eval_mul, ih, List.map_cons, List.prod_cons]

/-- A fixed-length list of local tests gives a uniform bound even when addresses vary. -/
theorem within_ordered (basis : Fin d ≃ ι) {P : J → MatrixTemplate α ι}
    (h : ∀ j, (P j).Within a) (l : List J) :
    (ordered basis P l).Within (a.ordered d l.length) := by
  induction l with
  | nil => exact within_identity
  | cons j l ih => exact (h j).mul ih basis

/-- For commuting reject projectors, reject unless every test passes. -/
def reject (basis : Fin d ≃ ι) (P : J → MatrixTemplate α ι) (l : List J) :
    MatrixTemplate α ι :=
  (ordered basis (fun j ↦ (P j).complement) l).complement

/-- Evaluate the ordered product of passes before taking its complement. -/
theorem eval_reject [Fintype ι] (basis : Fin d ≃ ι) (P : J → MatrixTemplate α ι)
    (l : List J) (v : α → ℂ) :
    (reject basis P l).eval v = 1 - (l.map fun j ↦ 1 - (P j).eval v).prod := by
  simp only [reject, eval_complement, eval_ordered]

/-- The final complement charges one addition, including for an empty list. -/
theorem within_reject (basis : Fin d ≃ ι) {P : J → MatrixTemplate α ι}
    (h : ∀ j, (P j).Within a) (l : List J) :
    (reject basis P l).Within (a.reject d l.length) :=
  (within_ordered basis (fun j ↦ (h j).complement) l).complement

/-- Using the state library's order gives its simultaneous rejection without hypotheses. -/
theorem eval_simultaneousReject [Fintype ι] [Fintype J] (basis : Fin d ≃ ι)
    (P : J → MatrixTemplate α ι) (v : α → ℂ) :
    (reject basis P Finset.univ.toList).eval v =
      State.simultaneousReject (fun j ↦ (P j).eval v) := eval_reject _ _ _ _

-- The pass operators commute if the reject operators do. This lets a compiler enumerate
-- the rows in a concrete order rather than depend on the representative of a finset.
private theorem eval_reject_perm [Fintype ι] [Fintype J] (basis : Fin d ≃ ι)
    (P : J → MatrixTemplate α ι) (v : α → ℂ) {l : List J}
    (hl : l.Perm Finset.univ.toList) (hc : ∀ i j, Commute ((P i).eval v) ((P j).eval v)) :
    (reject basis P l).eval v = State.simultaneousReject (fun j ↦ (P j).eval v) := by
  rw [eval_reject, State.simultaneousReject, State.simultaneousProduct]
  congr 1
  apply (hl.map _).prod_eq'
  rw [List.pairwise_map]
  apply (hl.nodup_iff.mpr (Finset.nodup_toList _)).pairwise_of_forall_ne
  intro i _ j _ _
  exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hc i j))

end Ordered

section Control

variable [DecidableEq L]

/-- Control by the first basis label, without summing across label sectors. -/
def labelControlled (A : L → MatrixTemplate α ι) : MatrixTemplate α (L × ι) :=
  ⟨fun x y ↦ if x.1 = y.1 then (A x.1).entry x.2 y.2 else .rat 0⟩

/-- Distinct labels have zero transition amplitude; equal labels use the selected table. -/
theorem eval_labelControlled (A : L → MatrixTemplate α ι) (v : α → ℂ) :
    (labelControlled A).eval v = State.labelControlled (fun l ↦ (A l).eval v) := by
  ext ⟨l, x⟩ ⟨k, y⟩
  rw [State.labelControlled_apply, eval_apply]
  simp only [labelControlled, apply_ite (LiteralExpr.eval v), LiteralExpr.eval, Rat.cast_zero,
    eval_apply]

/-- Selecting a label block does not add any arithmetic gates. -/
theorem within_labelControlled {A : L → MatrixTemplate α ι} (h : ∀ l, (A l).Within a) :
    (labelControlled A).Within a := by
  intro x y
  simp only [labelControlled]
  split
  · exact h _ _ _
  · exact LiteralExpr.within_zero _

variable [DecidableEq ι]

/-- Identity rejection also fits the cost of any complement. -/
theorem within_identity_complement (a : EntryBound) :
    (identity (α := α) (ι := ι)).Within a.complement := by
  intro i j
  have h := within_identity (α := α) i j
  exact ⟨h.1.trans ((Nat.le_add_right _ _).trans (Nat.le_succ _)), h.2.trans (Nat.le_add_right _ _)⟩

/-- A bad sector rejects outright. Otherwise use the supplied order of local row tests. -/
def controlledReject (basis : Fin d ≃ ι) (P : L → J → MatrixTemplate α ι) (bad : L → Bool)
    (order : List J) : MatrixTemplate α (L × ι) :=
  labelControlled fun l ↦ if bad l then identity else reject basis (P l) order

/-- Identity rejection on illegal labels costs no more than a legal block. -/
theorem within_controlledReject (basis : Fin d ≃ ι) {P : L → J → MatrixTemplate α ι}
    (h : ∀ l j, (P l j).Within a) (bad : L → Bool) (order : List J) :
    (controlledReject basis P bad order).Within (a.reject d order.length) := by
  apply within_labelControlled
  intro l
  split
  · exact within_identity_complement _
  · exact within_reject basis (h l) order

variable [Fintype ι] [Fintype J]

/-- Exact agreement with coherent control in the same list order, even before proving
that a particular application is projective. -/
theorem eval_controlledReject (basis : Fin d ≃ ι) (P : L → J → MatrixTemplate α ι)
    (bad : L → Bool) (v : α → ℂ) :
    (controlledReject basis P bad Finset.univ.toList).eval v =
      State.controlledReject (fun l j ↦ (P l j).eval v) bad := by
  rw [controlledReject, eval_labelControlled, State.controlledReject]
  congr 1
  funext l
  split
  · exact eval_identity _
  · exact eval_simultaneousReject _ _ _

/-- Any concrete enumeration suffices if the legal-sector tests commute. Illegal sectors
need no hypotheses, since their tests are not run. -/
theorem eval_controlledReject_perm (basis : Fin d ≃ ι) (P : L → J → MatrixTemplate α ι)
    (bad : L → Bool) (v : α → ℂ) {order : List J} (ho : order.Perm Finset.univ.toList)
    (hc : ∀ l, bad l = false → ∀ i j, Commute ((P l i).eval v) ((P l j).eval v)) :
    (controlledReject basis P bad order).eval v =
      State.controlledReject (fun l j ↦ (P l j).eval v) bad := by
  rw [controlledReject, eval_labelControlled, State.controlledReject]
  congr 1
  funext l
  cases h : bad l with
  | true => exact eval_identity _
  | false => exact eval_reject_perm basis (P l) v ho (hc l h)

end Control

section Copies

/-- A tensor of possibly different local factors in a dependent word basis. -/
def wireTensor {A : J → Type} (ports : Fin t ≃ J) (P : ∀ j, MatrixTemplate α (A j)) :
    MatrixTemplate α (∀ j, A j) :=
  ⟨fun x y ↦ .prodList (fun k ↦ (P (ports k)).entry (x (ports k)) (y (ports k)))
    (List.finRange t)⟩

/-- Evaluation gives the parallel operation in the assignment basis. -/
theorem eval_wireTensor [Fintype J] {A : J → Type} (ports : Fin t ≃ J)
    (P : ∀ j, MatrixTemplate α (A j)) (v : α → ℂ) :
    (wireTensor ports P).eval v = State.wireTensor (fun j ↦ (P j).eval v) := by
  ext x y
  rw [eval_apply, State.wireTensor_apply, ← ports.prod_comp, Fin.prod_univ_def]
  exact LiteralExpr.eval_prodList _ _ _

/-- A product over t factors with one common bound gives a bound for the whole tensor. -/
theorem within_wireTensor {A : J → Type} (ports : Fin t ≃ J)
    {P : ∀ j, MatrixTemplate α (A j)} (h : ∀ j, (P j).Within a) :
    (wireTensor ports P).Within (a.factors t) := by
  intro x y
  have hp := LiteralExpr.within_prodList
    (fun k ↦ h (ports k) (x (ports k)) (y (ports k))) (List.finRange t)
  rw [List.length_finRange] at hp
  exact hp

/-- Apply the same test to each coordinate of a word. -/
def tensorPower (T : MatrixTemplate α ι) (t : ℕ) : MatrixTemplate α (Fin t → ι) :=
  wireTensor (Equiv.refl (Fin t)) fun _ ↦ T

/-- Each tensor-power coefficient factors, with no restriction on the tested state. -/
theorem eval_tensorPower (T : MatrixTemplate α ι) (t : ℕ) (v : α → ℂ) :
    (T.tensorPower t).eval v = Matrix.of fun x y ↦ ∏ j, T.eval v (x j) (y j) :=
  eval_wireTensor _ _ _

/-- The width and guard estimates depend on the copy count, not the occurrence index. -/
theorem Within.tensorPower (h : T.Within a) (t : ℕ) :
    (T.tensorPower t).Within (a.factors t) :=
  within_wireTensor (Equiv.refl (Fin t)) fun _ ↦ h

variable [DecidableEq ι]

/-- Complement the tensor of passes on selected copies, preserving the other copies. -/
def rejection (T : MatrixTemplate α ι) (slots : Finset (Fin t)) :
    MatrixTemplate α (Fin t → ι) :=
  (wireTensor (A := fun _ ↦ ι) (Equiv.refl (Fin t))
    fun j ↦ if j ∈ slots then T.complement else identity).complement

/-- Exact syntax for the reserve event on any subset of the copies. -/
theorem eval_rejection (T : MatrixTemplate α ι) (slots : Finset (Fin t)) (v : α → ℂ) :
    (T.rejection slots).eval v = Reserve.rejection (T.eval v) slots := by
  rw [rejection, eval_complement, eval_wireTensor, Reserve.rejection]
  congr 1
  ext x y
  rw [State.wireTensor_apply, Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro j _
  split
  · rw [eval_complement]
  · rw [eval_identity]

/-- The same cost covers every choice of slots, including the empty probe. -/
theorem Within.rejection (h : T.Within a) (slots : Finset (Fin t)) :
    (T.rejection slots).Within (a.repeated t) := by
  apply Within.complement
  apply within_wireTensor
  intro j
  split
  · exact h.complement
  · exact within_identity_complement _

end Copies

variable [Fintype ι]

/-- Pack the full repeated rejection back into the original local port order. -/
def repeated (T : MatrixTemplate α (ι → Fin q)) (t : ℕ) :
    MatrixTemplate α (ι → Fin (q ^ t)) :=
  (T.rejection Finset.univ).pullback (Repetition.siteBasis q t ι)

/-- The syntax is exact in the site basis, not only after grouping into copies. -/
theorem eval_repeated (T : MatrixTemplate α (ι → Fin q)) (t : ℕ) (v : α → ℂ) :
    (T.repeated t).eval v = Repetition.repeated t (T.eval v) := by
  rw [repeated, eval_pullback, eval_rejection, Repetition.repeated]

/-- The final site regrouping is a permutation and preserves the repeated entry bound. -/
theorem Within.repeated {S : MatrixTemplate α (ι → Fin q)} (h : S.Within a) (t : ℕ) :
    (S.repeated t).Within (a.repeated t) :=
  (h.rejection Finset.univ).pullback (Repetition.siteBasis q t ι)

end MatrixTemplate

end SpectralSoundness.Reduction

end
