/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Work
public import SpectralSoundness.Reduction.Products
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Arithmetic cost of exact rational substitution

The exact templates need no rounding inside a tree. We evaluate each subtree once and
charge every occurrence of an input read, including repeated addresses. Arithmetic uses
the independently verified word routines of `Reduction.Work`; the bill is for evaluation
of supplied trees and approximations, not a single assembled bit-RAM program.

* `LiteralExpr.run_value` and `MatrixTemplate.run_value` identify the priced results
  with the existing rational evaluators. A complex product uses four reduced products,
  a sign change and two reduced additions.
* `LiteralExpr.nodes_le` isolates the missing syntax parameter: a binary gate costs
  at least one width unit, but negation and conjugation need no new magnitude bits.
  An arbitrary chain of negations defeats a bound by `EntryBound` alone. Ordered
  products, controlled rejections, repetitions and reflections have explicit sign counts.
* `MatrixTemplate.Within.guarded_work` substitutes input read and width polynomials
  at the guarded precision. The resulting polynomial in word length plus precision
  depends on fixed width, budget, dimension and unary count, not the addresses.
* `RatPair.scan` is one concrete leaf reader for an explicit list of rational pairs.
  This uses the word only to measure size, not as a parser: the pairs are supplied
  as data. No algorithm for approximating arbitrary symbolic projector words is assumed.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

open scoped Matrix.Norms.L2Operator

namespace Arithmetic

/-- Two component copies also cover changing either or both signs. -/
def load (z : RatPair) : Priced RatPair := ⟨z, move z.re + move z.im⟩

/-- Pair addition performs two separate rational reductions. -/
def pairAdd (x y : RatPair) : Priced RatPair :=
  let r := add x.re y.re
  let i := add x.im y.im
  ⟨⟨r.value, i.value⟩, r.work + i.work⟩

/-- The subtracted product is copied with the opposite sign before the real addition. -/
def pairMul (x y : RatPair) : Priced RatPair :=
  let a := mul x.re y.re
  let b := mul x.im y.im
  let c := mul x.re y.im
  let d := mul x.im y.re
  let r := add a.value (-b.value)
  let i := add c.value d.value
  ⟨⟨r.value, i.value⟩, a.work + b.work + c.work + d.work + move b.value + r.work + i.work⟩

variable {x y : RatPair} {a b k : ℕ}

/-- Forgetting the charges gives the two original rational sums. -/
theorem pairAdd_value (x y : RatPair) :
    (pairAdd x y).value = ⟨x.re + y.re, x.im + y.im⟩ :=
  congrArg₂ RatPair.mk (add_value ..) (add_value ..)

/-- The four reduced products agree with the specified complex multiplication. -/
theorem pairMul_value (x y : RatPair) :
    (pairMul x y).value =
      ⟨x.re * y.re + -(x.im * y.im), x.re * y.im + x.im * y.re⟩ := by
  change RatPair.mk (add (mul x.re y.re).value (-(mul x.im y.im).value)).value
    (add (mul x.re y.im).value (mul x.im y.re).value).value = _
  rw [add_value, add_value, mul_value, mul_value, mul_value, mul_value]

/-- The output itself supplies the width certificate for a sign change. -/
theorem load_le (h : x.fits k) : (load x).work ≤ 2 * componentWork k := by
  rw [two_mul]
  exact Nat.add_le_add (move_le h.1) (move_le h.2)

/-- One extra bit on the sum of input exponents covers the cross-product carry. -/
theorem pairAdd_le (hx : x.fits a) (hy : y.fits b) (h : a + b + 1 ≤ k) :
    (pairAdd x y).work ≤ 2 * componentWork k := by
  rw [two_mul]
  exact Nat.add_le_add ((add_le hx.1 hy.1).trans (componentWork_mono h))
    ((add_le hx.2 hy.2).trans (componentWork_mono h))

/-- The same bound covers intermediate reduced products and both unreduced sums. -/
theorem pairMul_le (hx : x.fits a) (hy : y.fits b) (h : 2 * (a + b) + 1 ≤ k) :
    (pairMul x y).work ≤ 7 * componentWork k := by
  have hp := componentWork_mono (show a + b ≤ k by omega)
  have hs := componentWork_mono (show a + b + (a + b) + 1 ≤ k by omega)
  have ha := (mul_le hx.1 hy.1).trans hp
  have hb := (mul_le hx.2 hy.2).trans hp
  have hc := (mul_le hx.1 hy.2).trans hp
  have hd := (mul_le hx.2 hy.1).trans hp
  have hn := (move_le (hx.2.mul hy.2)).trans hp
  have hr := (add_le (hx.1.mul hy.1) (hx.2.mul hy.2).neg).trans hs
  have hi := (add_le (hx.1.mul hy.2) (hx.2.mul hy.1)).trans hs
  simp only [pairMul, mul_value]
  omega

end Arithmetic

variable {α ι : Type}

namespace LiteralExpr

/-- Number of visited constructors, without sharing even identical subtrees. -/
def nodes : LiteralExpr α → ℕ
  | .input _ | .rat _ => 1
  | .neg e | .conj e => e.nodes + 1
  | .add e f | .mul e f => e.nodes + f.nodes + 1

/-- Negations and conjugations are invisible to both existing entry statistics. -/
def unaryCount : LiteralExpr α → ℕ
  | .input _ | .rat _ => 0
  | .neg e | .conj e => e.unaryCount + 1
  | .add e f | .mul e f => e.unaryCount + f.unaryCount

/-- At fixed width, bounding unary calls is necessary and sufficient to bound tree size. -/
theorem nodes_le (e : LiteralExpr α) :
    e.unaryCount ≤ e.nodes ∧ e.nodes ≤ e.unaryCount + 2 * e.widthFactor + 1 := by
  induction e <;> simp only [unaryCount, nodes, widthFactor] <;> omega

/-- One constructor visit followed by its local operations, in addition to prior work. -/
def visit (prior : ℕ) (z : Priced RatPair) : Priced RatPair :=
  ⟨z.value, prior + z.work + 1⟩

open Arithmetic

/-- Priced substitution. Input access charges are added at every occurrence separately. -/
def run (read : α → Priced RatPair) : LiteralExpr α → Priced RatPair
  | .input i =>
    let z := read i
    visit z.work (load z.value)
  | .rat q => visit 0 (load ⟨q, 0⟩)
  | .neg e =>
    let a := run read e
    visit a.work (load ⟨-a.value.re, -a.value.im⟩)
  | .conj e =>
    let a := run read e
    visit a.work (load ⟨a.value.re, -a.value.im⟩)
  | .add e f =>
    let a := run read e
    let b := run read f
    visit (a.work + b.work) (pairAdd a.value b.value)
  | .mul e f =>
    let a := run read e
    let b := run read f
    visit (a.work + b.work) (pairMul a.value b.value)

/-- The implementation agrees exactly on reduced rational pairs, not just on casts. -/
theorem run_value (e : LiteralExpr α) (read : α → Priced RatPair) :
    (e.run read).value = e.evalRat fun i ↦ (read i).value := by
  induction e with
  | input | rat => rfl
  | neg x hx =>
    change RatPair.mk (-(x.run read).value.re) (-(x.run read).value.im) = _
    rw [hx]
    rfl
  | conj x hx =>
    change RatPair.mk (x.run read).value.re (-(x.run read).value.im) = _
    rw [hx]
    rfl
  | add x y hx hy =>
    change (pairAdd (x.run read).value (y.run read).value).value = _
    rw [hx, hy, pairAdd_value]
    rfl
  | mul x y hx hy =>
    change (pairMul (x.run read).value (y.run read).value).value = _
    rw [hx, hy, pairMul_value]
    rfl

/-- Constructor visits alone impose a lower bound on the bill. -/
theorem nodes_le_work (e : LiteralExpr α) (read : α → Priced RatPair) :
    e.nodes ≤ (e.run read).work := by
  induction e <;> simp only [run, nodes, visit] <;> omega

/-- Width zero and budget one already allow unbounded work on the constant one. -/
theorem unbounded_work (read : α → Priced RatPair) (n : ℕ) :
    ∃ e : LiteralExpr α, e.Within .unit ∧ n < (e.run read).work := by
  suffices ∃ e : LiteralExpr α, e.Within .unit ∧ n < e.nodes by
    obtain ⟨e, he, hn⟩ := this
    exact ⟨e, he, hn.trans_le (e.nodes_le_work read)⟩
  induction n with
  | zero => exact ⟨.rat 1, within_one, Nat.zero_lt_one⟩
  | succ n ih =>
    obtain ⟨e, he, hn⟩ := ih
    exact ⟨.neg e, he.neg, Nat.succ_lt_succ hn⟩

variable {read : α → Priced RatPair} {bits access k : ℕ}

/-- The original width estimate applies also to the priced implementation. -/
theorem fits_run (e : LiteralExpr α) (hw : ∀ i, (read i).value.fits bits) :
    (e.run read).value.fits (e.widthFactor * (bits + 1)) := by
  rw [run_value]
  exact e.fits_evalRat _ bits hw

-- Keep the same overall width cap in the recursive calls. This pays for all
-- partial products using the parent's width without a depth-dependent factor.
private theorem run_bound (e : LiteralExpr α) (hw : ∀ i, (read i).value.fits bits)
    (hr : ∀ i, (read i).work ≤ access) (he : e.widthFactor * (bits + 1) ≤ k) :
    (e.run read).work ≤ e.nodes * (access + 7 * componentWork k + 1) := by
  induction e with
  | input i =>
    have h := load_le ((hw i).mono (show bits ≤ k by
      rw [widthFactor, one_mul] at he
      omega))
    rw [run, nodes, one_mul]
    exact Nat.succ_le_succ (Nat.add_le_add (hr i) (h.trans
      (Nat.mul_le_mul_right _ (by decide))))
  | rat q =>
    have h := load_le (((rat (α := α) q).fits_run hw).mono he)
    simp only [run, visit, load, nodes, one_mul] at h ⊢
    omega
  | neg e ih =>
    have h := load_le ((e.neg.fits_run hw).mono he)
    have hrec := ih he
    rw [nodes, Nat.succ_mul]
    simp only [run, visit, load] at h ⊢
    omega
  | conj e ih =>
    have h := load_le ((e.conj.fits_run hw).mono he)
    have hrec := ih he
    rw [nodes, Nat.succ_mul]
    simp only [run, visit, load] at h ⊢
    omega
  | add e f ih jh =>
    rw [widthFactor, Nat.add_mul, Nat.add_mul, one_mul] at he
    have h := pairAdd_le (e.fits_run hw) (f.fits_run hw) (k := k) (by omega)
    have h₁ := ih (by omega)
    have h₂ := jh (by omega)
    rw [nodes, Nat.succ_mul, Nat.add_mul e.nodes]
    simp only [run, visit]
    omega
  | mul e f ih jh =>
    rw [widthFactor, Nat.add_mul, one_mul, Nat.mul_assoc, Nat.add_mul] at he
    have h := pairMul_le (e.fits_run hw) (f.fits_run hw) (k := k) (by omega)
    have h₁ := ih (by omega)
    have h₂ := jh (by omega)
    rw [nodes, Nat.succ_mul, Nat.add_mul e.nodes]
    simp only [run, visit]
    omega

end LiteralExpr

namespace EntryBound

/-- A polynomial for a supplied entry, including each repeated scan and constructor visit. -/
def entryWork (a : EntryBound) (unary bits access : ℕ) : ℕ :=
  (unary + 2 * a.width + 1) *
    (access + 7 * Arithmetic.componentWork (a.width * (bits + 1)) + 1)

/-- Dense materialization pays for each of the d squared entries, even if they coincide. -/
def tableWork (a : EntryBound) (d unary bits access : ℕ) : ℕ :=
  d * (d * a.entryWork unary bits access)

end EntryBound

variable {a : EntryBound} {read : α → Priced RatPair} {bits access u d : ℕ}

/-- The per-entry polynomial separates literal access from local arithmetic. -/
theorem LiteralExpr.Within.run_le {e : LiteralExpr α} (h : e.Within a) (hu : e.unaryCount ≤ u)
    (hw : ∀ i, (read i).value.fits bits) (hr : ∀ i, (read i).work ≤ access) :
    (e.run read).work ≤ a.entryWork u bits access := by
  refine (e.run_bound hw hr (Nat.mul_le_mul_right _ h.1)).trans ?_
  exact Nat.mul_le_mul_right _ (e.nodes_le.2.trans
    (Nat.succ_le_succ (Nat.add_le_add hu (Nat.mul_le_mul_left _ h.1))))

/-- For a single coefficient dimension one gives the corresponding scalar guard. -/
theorem LiteralExpr.Within.run_accuracy_work {e : LiteralExpr α} (h : e.Within a)
    (hu : e.unaryCount ≤ u) (p : ℕ) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖(read i).value.toComplex - v i‖ ≤ dyadicError (p + a.guard 1))
    (hw : ∀ i, (read i).value.fits bits) (hr : ∀ i, (read i).work ≤ access) :
    ‖(e.run read).value.toComplex - e.eval v‖ ≤ dyadicError p ∧
    (e.run read).work ≤ a.entryWork u bits access := by
  refine ⟨?_, h.run_le hu hw hr⟩
  rw [run_value]
  apply e.norm_evalRat_sub_eval_le p hv
  intro i
  have hg : e.guardBits ≤ a.guard 1 := by
    unfold guardBits EntryBound.guard
    rw [one_mul]
    exact Nat.clog_mono_right 2 h.2
  refine (he i).trans ?_
  unfold dyadicError
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_left hg p))

variable {J L : Type}

namespace LiteralExpr

/-- Summation itself has no unary nodes, even for an empty list. -/
theorem unaryCount_sumList_le {f : J → LiteralExpr α} (h : ∀ j, (f j).unaryCount ≤ u)
    (l : List J) : (sumList f l).unaryCount ≤ l.length * u := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih =>
    rw [sumList, unaryCount, List.length_cons, Nat.succ_mul, Nat.add_comm _ u]
    exact Nat.add_le_add (h j) ih

/-- Scalar products count each factor's sign operations once. -/
theorem unaryCount_prodList_le {f : J → LiteralExpr α} (h : ∀ j, (f j).unaryCount ≤ u)
    (l : List J) : (prodList f l).unaryCount ≤ l.length * u := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih =>
    rw [prodList, unaryCount, List.length_cons, Nat.succ_mul, Nat.add_comm _ u]
    exact Nat.add_le_add (h j) ih

end LiteralExpr

namespace MatrixTemplate

/-- For a fixed finite template, the missing unary bound is computable from its entries. -/
theorem unaryCount_le_max [Fintype ι] (T : MatrixTemplate α ι) (i j : ι) :
    (T.entry i j).unaryCount ≤ T.maxEntry LiteralExpr.unaryCount :=
  (Finset.le_sup (f := fun k ↦ (T.entry i k).unaryCount) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun k ↦ Finset.univ.sup fun l ↦ (T.entry k l).unaryCount)
      (Finset.mem_univ i))

/-- Right-associated contraction duplicates both terms for every intermediate label. -/
def orderedUnary (u d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => d * (u + orderedUnary u d n)

/-- Uniform sign cost for the ordered products used by the local checks. -/
theorem unaryCount_ordered_le [DecidableEq ι] (basis : Fin d ≃ ι)
    {P : J → MatrixTemplate α ι} (h : ∀ k i j, ((P k).entry i j).unaryCount ≤ u)
    (l : List J) (i j : ι) :
    ((ordered basis P l).entry i j).unaryCount ≤ orderedUnary u d l.length := by
  induction l generalizing i j with
  | nil => exact Nat.zero_le _
  | cons k l ih =>
    have hs := LiteralExpr.unaryCount_sumList_le
      (f := fun z ↦ .mul ((P k).entry i (basis z)) ((ordered basis P l).entry (basis z) j))
      (fun z ↦ Nat.add_le_add (h k i (basis z)) (ih (basis z) j)) (List.finRange d)
    rw [List.length_finRange] at hs
    exact hs

/-- Each pass adds a negation and joint rejection adds the final negation. -/
theorem unaryCount_reject_le [DecidableEq ι] (basis : Fin d ≃ ι)
    {P : J → MatrixTemplate α ι} (h : ∀ k i j, ((P k).entry i j).unaryCount ≤ u)
    (l : List J) (i j : ι) :
    ((reject basis P l).entry i j).unaryCount ≤ orderedUnary (u + 1) d l.length + 1 := by
  have hs := unaryCount_ordered_le basis (P := fun k ↦ (P k).complement)
    (u := u + 1) (fun k x y ↦ by
      change 0 + (((P k).entry x y).unaryCount + 1) ≤ _
      rw [zero_add]
      exact Nat.succ_le_succ (h k x y)) l i j
  change 0 + (((ordered basis (fun k ↦ (P k).complement) l).entry i j).unaryCount + 1) ≤ _
  rw [zero_add]
  exact Nat.succ_le_succ hs

/-- The selected legal sector is the worst case; bad and off-diagonal entries are leaves. -/
theorem unaryCount_controlledReject_le [DecidableEq ι] [DecidableEq L] (basis : Fin d ≃ ι)
    {P : L → J → MatrixTemplate α ι} (h : ∀ l k i j, ((P l k).entry i j).unaryCount ≤ u)
    (bad : L → Bool) (order : List J) (i j : L × ι) :
    ((controlledReject basis P bad order).entry i j).unaryCount ≤
      orderedUnary (u + 1) d order.length + 1 := by
  simp only [controlledReject, labelControlled]
  split
  · split
    · exact Nat.zero_le _
    · exact unaryCount_reject_le basis (h _) order _ _
  · exact Nat.zero_le _

/-- The two subtractions in a reflection visit the original entry twice. -/
theorem unaryCount_reflection_le [DecidableEq ι] {T : MatrixTemplate α ι}
    (h : ∀ i j, (T.entry i j).unaryCount ≤ u) (i j : ι) :
    (T.reflection.entry i j).unaryCount ≤ 2 * (u + 1) := by
  change 0 + ((T.entry i j).unaryCount + 1) + ((T.entry i j).unaryCount + 1) ≤ _
  have := h i j
  omega

/-- All repeated copies contribute one sign per pass and one more for the joint failure.
The regrouping into sites changes neither entry syntax nor cost. -/
theorem unaryCount_repeated_le [Fintype ι] {q : ℕ} {S : MatrixTemplate α (ι → Fin q)}
    (h : ∀ i j, (S.entry i j).unaryCount ≤ u) (t : ℕ) (i j : ι → Fin (q ^ t)) :
    ((S.repeated t).entry i j).unaryCount ≤ t * (u + 1) + 1 := by
  let e := Repetition.siteBasis q t ι
  have hs := LiteralExpr.unaryCount_prodList_le (u := u + 1)
    (f := fun k : Fin t ↦
      (if k ∈ Finset.univ then S.complement else identity).entry (e i k) (e j k))
    (fun k ↦ by
      rw [ite_eq_left (Finset.mem_univ _)]
      change 0 + ((S.entry _ _).unaryCount + 1) ≤ _
      rw [zero_add]
      exact Nat.succ_le_succ (h _ _)) (List.finRange t)
  rw [List.length_finRange] at hs
  exact (Nat.zero_add _).le.trans (Nat.succ_le_succ hs)

variable [Fintype ι] {T : MatrixTemplate α ι}

/-- Evaluate every local entry once and sum the charges of the full dense array. -/
def run (T : MatrixTemplate α ι) (read : α → Priced RatPair) :
    Priced (Matrix ι ι RatPair) :=
  let cells := fun i j ↦ (T.entry i j).run read
  ⟨Matrix.of fun i j ↦ (cells i j).value, ∑ i, ∑ j, (cells i j).work⟩

/-- Agreement holds entrywise with the original rational matrix, before taking norms. -/
theorem run_value (T : MatrixTemplate α ι) (read : α → Priced RatPair) :
    (T.run read).value = T.evalRat fun i ↦ (read i).value :=
  Matrix.ext fun i j ↦ (T.entry i j).run_value read

/-- A common unary count suffices; no sharing of entry computations is assumed. -/
theorem Within.run_le (h : T.Within a) (hd : Fintype.card ι ≤ d)
    (hu : ∀ i j, (T.entry i j).unaryCount ≤ u) (hw : ∀ i, (read i).value.fits bits)
    (hr : ∀ i, (read i).work ≤ access) :
    (T.run read).work ≤ a.tableWork d u bits access := by
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    (h i j).run_le (hu i j) hw hr).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, EntryBound.tableWork]
  exact Nat.mul_le_mul hd (Nat.mul_le_mul_right _ hd)

/-- A single guarded evaluation delivers both the operator tolerance and the work bound.
The size and work of the input evaluator are separate from its accuracy. -/
theorem Within.run_accuracy_work [DecidableEq ι] (h : T.Within a) (hd : Fintype.card ι ≤ d)
    (hu : ∀ i j, (T.entry i j).unaryCount ≤ u) (p : ℕ) {v : α → ℂ}
    (hv : ∀ i, ‖v i‖ ≤ 1) (he : ∀ i, ‖(read i).value.toComplex - v i‖ ≤
      dyadicError (p + a.guard d))
    (hw : ∀ i, (read i).value.fits bits) (hr : ∀ i, (read i).work ≤ access) :
    ‖(T.run read).value.map RatPair.toComplex - T.eval v‖ ≤ dyadicError p ∧
    (T.run read).work ≤ a.tableWork d u bits access := by
  refine ⟨?_, h.run_le hd hu hw hr⟩
  rw [run_value]
  exact h.norm_evalRat_sub_eval_le hd p hv he

end MatrixTemplate

namespace RatPair

/-- Prefix the payload by a unary length and its terminator, also for zero. -/
def block (n : ℕ) : List Bool := List.replicate n.size true ++ false :: n.bits

/-- Two signs followed by the four self-delimiting magnitudes of a rational pair. -/
def word (z : RatPair) : List Bool :=
  [decide (z.re.num < 0), decide (z.im.num < 0)] ++
    block z.re.num.natAbs ++ block z.re.den ++ block z.im.num.natAbs ++ block z.im.den

/-- Length of the explicit representation, charging the unary prefixes as well as payloads. -/
theorem word_length (z : RatPair) : z.word.length =
    6 + 2 * (z.re.num.natAbs.size + z.re.den.size + z.im.num.natAbs.size + z.im.den.size) := by
  simp only [word, block, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.size_eq_bits_len]
  omega

/-- Input to the scan model: concatenated records, with no free random access. -/
def tableWord (xs : List RatPair) : List Bool := xs.flatMap word

/-- Traverse a list of supplied pairs by unary index. Bill the index test at every record,
each skipped record once, and the selected record twice for reading and copying. -/
def scan : (xs : List RatPair) → Fin xs.length → Priced RatPair
  | [], i => Fin.elim0 i
  | z :: _, ⟨0, _⟩ => ⟨z, 1 + 2 * z.word.length⟩
  | z :: zs, ⟨j + 1, hj⟩ =>
    let tail := scan zs ⟨j, Nat.lt_of_succ_lt_succ hj⟩
    ⟨tail.value, 1 + z.word.length + tail.work⟩

/-- The scan returns exactly the addressed record. -/
theorem scan_value (xs : List RatPair) (i : Fin xs.length) : (scan xs i).value = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons z zs ih =>
    rcases i with ⟨_ | j, hj⟩
    · rfl
    · exact ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩

/-- A scan charges at most three times the length of the explicit approximation word. -/
theorem scan_le (xs : List RatPair) (i : Fin xs.length) :
    (scan xs i).work ≤ 3 * (tableWord xs).length := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons z zs ih =>
    have hz : 0 < z.word.length := by rw [word_length]; omega
    change _ ≤ 3 * (z.word ++ tableWord zs).length
    rw [List.length_append]
    rcases i with ⟨_ | j, hj⟩
    · change 1 + 2 * z.word.length ≤ _
      omega
    · have h := ih ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      change 1 + z.word.length + (scan zs ⟨j, _⟩).work ≤ _
      omega

-- All four magnitudes are present in the selected record.
private theorem fits_word (z : RatPair) : z.fits z.word.length := by
  have h (m : ℕ) (hm : m.size ≤ z.word.length) : m ≤ 2 ^ z.word.length :=
    (Nat.size_le.mp hm).le
  rw [word_length] at h ⊢
  exact ⟨⟨h _ (by omega), h _ (by omega)⟩, h _ (by omega), h _ (by omega)⟩

/-- No width hypothesis is needed when charging the full supplied word. -/
theorem scan_fits (xs : List RatPair) (i : Fin xs.length) :
    (scan xs i).value.fits (tableWord xs).length := by
  apply (fits_word _).mono
  have h := scan_value xs i
  rw [h, tableWord, List.length_flatMap]
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
    (List.mem_map.mpr ⟨xs.get i, List.get_mem .., rfl⟩)

end RatPair

open Polynomial

namespace Arithmetic

/-- The arithmetic bound as an actual polynomial over natural numbers. -/
noncomputable def componentPolynomial : ℕ[X] :=
  let w := X + 1
  let t := (100 + 110 * (w + w)) + (21 + (w + w) * (1200 * (w + w + 1))) +
    (40 + 32 * w + w * (2028 * (2 * w + 4)))
  let a := 16 * (2 * w + 4)
  let c := 32 + t + 4 * (1 + (w + 2 * t + 1)) + a * (2 + a) + C WordOp.codeAllowance
  (4 * w + 8) * ((t + 4) * (c + 1) ^ 2 + 16 * (w + 1))

/-- The polynomial counts all of normalization, not merely the size of its answer. -/
theorem eval_componentPolynomial (b : ℕ) : componentPolynomial.eval b = componentWork b := by
  simp only [componentPolynomial, eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_one,
    eval_ofNat]
  rfl

end Arithmetic

namespace EntryBound

/-- Substitute any two polynomial input bounds, for width and read work respectively. -/
noncomputable def entryPolynomial (a : EntryBound) (u : ℕ) (B R : ℕ[X]) : ℕ[X] :=
  C (u + 2 * a.width + 1) *
    (R + 7 * Arithmetic.componentPolynomial.comp (C a.width * (B + 1)) + 1)

/-- The polynomial has no dependence on the actual literal addresses. -/
theorem eval_entryPolynomial (a : EntryBound) (u : ℕ) (B R : ℕ[X]) (n : ℕ) :
    (a.entryPolynomial u B R).eval n = a.entryWork u (B.eval n) (R.eval n) := by
  simp only [entryPolynomial, eval_mul, eval_add, eval_comp, eval_C, eval_ofNat, eval_one,
    Arithmetic.eval_componentPolynomial, entryWork]

/-- At fixed dimension, replace the requested precision by the guarded precision inside
both input bounds. The indeterminate stands for input length plus requested precision. -/
noncomputable def guardedPolynomial (a : EntryBound) (d u : ℕ) (B R : ℕ[X]) : ℕ[X] :=
  C d * (C d * (a.entryPolynomial u B R).comp (X + C (a.guard d)))

/-- The fixed guard is internal to the polynomial, including for dimension zero. -/
theorem eval_guardedPolynomial (a : EntryBound) (d u : ℕ) (B R : ℕ[X]) (n : ℕ) :
    (a.guardedPolynomial d u B R).eval n =
      a.tableWork d u (B.eval (n + a.guard d)) (R.eval (n + a.guard d)) := by
  simp only [guardedPolynomial, eval_mul, eval_add, eval_comp, eval_C, eval_X,
    eval_entryPolynomial, tableWork]

end EntryBound

/-- For a supplied polynomial-cost input evaluator, substitution has a fixed polynomial
in word length plus precision. No approximation or complexity property is inferred
from the word's denotation. -/
theorem MatrixTemplate.Within.guarded_work [Fintype ι] [DecidableEq ι]
    {T : MatrixTemplate α ι} (h : T.Within a) (hd : Fintype.card ι ≤ d)
    (hu : ∀ i j, (T.entry i j).unaryCount ≤ u) (B R : ℕ[X]) (word : List Bool)
    (p : ℕ) {v : α → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖(read i).value.toComplex - v i‖ ≤ dyadicError (p + a.guard d))
    (hw : ∀ i, (read i).value.fits (B.eval (word.length + (p + a.guard d))))
    (hr : ∀ i, (read i).work ≤ R.eval (word.length + (p + a.guard d))) :
    ‖(T.run read).value.map RatPair.toComplex - T.eval v‖ ≤ dyadicError p ∧
    (T.run read).work ≤ (a.guardedPolynomial d u B R).eval (word.length + p) := by
  rw [EntryBound.eval_guardedPolynomial, Nat.add_assoc]
  exact h.run_accuracy_work hd hu p hv he hw hr

/-- For already supplied approximations, even the leaf access and component widths
follow from the explicit input, with no charge or width premise. -/
theorem LiteralExpr.Within.scan_work {xs : List RatPair} {e : LiteralExpr (Fin xs.length)}
    (h : e.Within a) (hu : e.unaryCount ≤ u) :
    (e.run (RatPair.scan xs)).work ≤
      (a.entryPolynomial u X (3 * X)).eval (RatPair.tableWord xs).length := by
  rw [EntryBound.eval_entryPolynomial, eval_mul, eval_ofNat, eval_X]
  exact h.run_le hu (RatPair.scan_fits xs) (RatPair.scan_le xs)

/-- Dense evaluation from explicit rational inputs, with only the promised accuracy
of those inputs needed for the operator estimate. -/
theorem MatrixTemplate.Within.scan_accuracy_work [Fintype ι] [DecidableEq ι]
    {xs : List RatPair} {T : MatrixTemplate (Fin xs.length) ι} (h : T.Within a)
    (hd : Fintype.card ι ≤ d) (hu : ∀ i j, (T.entry i j).unaryCount ≤ u) (p : ℕ)
    {v : Fin xs.length → ℂ} (hv : ∀ i, ‖v i‖ ≤ 1)
    (he : ∀ i, ‖(xs.get i).toComplex - v i‖ ≤ dyadicError (p + a.guard d)) :
    ‖(T.run (RatPair.scan xs)).value.map RatPair.toComplex - T.eval v‖ ≤ dyadicError p ∧
    (T.run (RatPair.scan xs)).work ≤
      (a.guardedPolynomial d u X (3 * X)).eval ((RatPair.tableWord xs).length + p) := by
  apply h.guarded_work hd hu X (3 * X) (RatPair.tableWord xs) p hv
  · intro i
    rw [RatPair.scan_value]
    exact he i
  · intro i
    rw [eval_X]
    exact (RatPair.scan_fits xs i).mono (Nat.le_add_right ..)
  · intro i
    rw [Polynomial.eval_mul, eval_ofNat, eval_X]
    exact (RatPair.scan_le xs i).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))

end SpectralSoundness.Reduction

end
