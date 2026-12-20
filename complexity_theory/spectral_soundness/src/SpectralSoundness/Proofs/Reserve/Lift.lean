/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reserve.Outcome
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Selected-register projectors

In the word basis an operator with one factor per copy has entries given by products.
Factoring the sum over intermediate words proves the tensor multiplication law without
a product assumption on the input. Adjoints act coordinatewise as well.

* `rejection_singleton` identifies the one-copy rejection with the lifted original test.
* `pass_union` builds an all-pass test from the tests on its parts.
* `commute_rejection` needs commutation only where the two sets of slots overlap.
* `rejection_mul_of_subset` compares a restricted failure with the full OR.
-/

public section

namespace SpectralSoundness.Reserve

variable {α : Type*} {t : ℕ}

/-- Factorized operator in the word basis, with no restriction on the state it acts on. -/
@[expose] noncomputable def wordTensor (A : Fin t → Matrix α α ℂ) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  Matrix.of fun x y ↦ ∏ j, A j (x j) (y j)

/-- Conjugate transposition preserves the assignment of local factors to slots. -/
theorem wordTensor_star (A : Fin t → Matrix α α ℂ) :
    star (wordTensor A) = wordTensor (fun j ↦ star (A j)) := by
  ext x y
  simp only [wordTensor, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_prod]

/-- Summing over the intermediate word is the product of the local matrix contractions. -/
theorem wordTensor_mul [Fintype α] (A B : Fin t → Matrix α α ℂ) :
    wordTensor A * wordTensor B = wordTensor (fun j ↦ A j * B j) := by
  ext x y
  simp only [wordTensor, Matrix.mul_apply, Matrix.of_apply, Finset.prod_mul_distrib.symm]
  exact (Fintype.prod_sum (fun j z ↦ A j (x j) z * B j z (y j))).symm

/-- Coordinatewise commutation suffices, even if operators in different slots do not
commute as matrices on a single copy. -/
theorem commute_wordTensor [Fintype α] {A B : Fin t → Matrix α α ℂ}
    (h : ∀ j, Commute (A j) (B j)) : Commute (wordTensor A) (wordTensor B) := by
  change wordTensor A * wordTensor B = wordTensor B * wordTensor A
  rw [wordTensor_mul, wordTensor_mul, funext (fun j ↦ (h j).eq)]

/-- Tensor products of orthogonal projections are orthogonal projections. -/
theorem isStarProjection_wordTensor [Fintype α] {A : Fin t → Matrix α α ℂ}
    (h : ∀ j, IsStarProjection (A j)) : IsStarProjection (wordTensor A) := by
  rw [isStarProjection_iff', wordTensor_mul, wordTensor_star]
  exact ⟨congrArg wordTensor (funext fun j ↦ (h j).isIdempotentElem.eq),
    congrArg wordTensor (funext fun j ↦ (h j).isSelfAdjoint.star_eq)⟩

variable [DecidableEq α]

/-- The tensor of identity factors leaves every word unchanged. -/
theorem wordTensor_one :
    wordTensor (fun _ : Fin t ↦ (1 : Matrix α α ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [wordTensor]
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

/-- An arbitrary observable of the single register at position k. -/
@[expose] noncomputable def onCopy (k : Fin t) (A : Matrix α α ℂ) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  wordTensor fun j ↦ if j = k then A else 1

/-- The other coordinates contribute just a matching-word condition. -/
theorem onCopy_apply (k : Fin t) (A : Matrix α α ℂ) (x y : Fin t → α) :
    onCopy k A x y = A (x k) (y k) *
      ∏ j ∈ Finset.univ.erase k, (1 : Matrix α α ℂ) (x j) (y j) := by
  rw [onCopy, wordTensor, Matrix.of_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ite_eq_left rfl]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [ite_eq_right (Finset.mem_erase.mp hj).1]

/-- A singleton OR is exactly the original test tensored with identities. -/
theorem rejection_singleton (P : Matrix α α ℂ) (k : Fin t) :
    rejection P {k} = onCopy k P := by
  have hone : onCopy k (1 : Matrix α α ℂ) = 1 := by
    simpa only [onCopy, ite_self] using (wordTensor_one (α := α) (t := t))
  have hs : rejection P {k} = 1 - onCopy k (1 - P) := by
    simp only [rejection, onCopy, wordTensor, Finset.mem_singleton]
  rw [hs, ← hone]
  ext x y
  rw [Matrix.sub_apply, onCopy_apply, onCopy_apply, onCopy_apply, Matrix.sub_apply,
    sub_mul, sub_sub_cancel]

/-- Removing the outer complement exposes the pass tensor. -/
theorem pass_eq_wordTensor (P : Matrix α α ℂ) (U : Finset (Fin t)) :
    1 - rejection P U = wordTensor (fun j ↦ if j ∈ U then 1 - P else 1) :=
  sub_sub_cancel _ _

/-- The empty block imposes no condition. -/
theorem pass_empty (P : Matrix α α ℂ) :
    1 - rejection P (∅ : Finset (Fin t)) = 1 := by
  simp only [pass_eq_wordTensor, Finset.notMem_empty, ite_false, wordTensor_one]

variable [Fintype α] {P Q : Matrix α α ℂ} {U V : Finset (Fin t)}

/-- Both the pass event and its complement are genuine projective tests. -/
theorem isStarProjection_rejection (hP : IsStarProjection P) (U : Finset (Fin t)) :
    IsStarProjection (rejection P U) := by
  rw [← isStarProjection_one_sub_iff, pass_eq_wordTensor]
  apply isStarProjection_wordTensor
  intro j
  split
  · exact hP.one_sub
  · exact .one _

/-- Multiple all-pass constraints merge by taking the union, even with repeated slots. -/
theorem pass_union (hP : IsStarProjection P) (U V : Finset (Fin t)) :
    1 - rejection P (U ∪ V) = (1 - rejection P U) * (1 - rejection P V) := by
  simp only [pass_eq_wordTensor, wordTensor_mul]
  congr 1
  funext j
  by_cases hu : j ∈ U <;> by_cases hv : j ∈ V <;>
    simp [hu, hv, hP.one_sub.isIdempotentElem.eq]

/-- The selected-copy pass tensor is the ordered product of singleton passes for
any enumeration of the selected slots. Duplicate labels make no difference. -/
theorem pass_eq_prod (hP : IsStarProjection P) (ks : List (Fin t)) :
    1 - rejection P ks.toFinset = (ks.map fun k ↦ 1 - rejection P {k}).prod := by
  induction ks with
  | nil => simp [pass_empty]
  | cons k ks ih =>
    rw [List.toFinset_cons, ← Finset.singleton_union, pass_union hP, ih,
      List.map_cons, List.prod_cons]

/-- Restricted failure implies failure on every larger block. -/
theorem rejection_mul_of_subset (hP : IsStarProjection P) (h : U ⊆ V) :
    rejection P U * rejection P V = rejection P U := by
  have hp := pass_union hP U V
  rw [Finset.union_eq_right.mpr h, sub_mul, one_mul] at hp
  have hz : rejection P U * (1 - rejection P V) = 0 :=
    (sub_eq_self.mp hp.symm)
  rw [mul_sub, mul_one, sub_eq_zero] at hz
  exact hz.symm

/-- Only sites in the intersection require commutation of the original tests. -/
theorem commute_rejection (h : ∀ j ∈ U, j ∈ V → Commute P Q) :
    Commute (rejection P U) (rejection Q V) := by
  have hc : Commute (1 - rejection P U) (1 - rejection Q V) := by
    rw [pass_eq_wordTensor, pass_eq_wordTensor]
    apply commute_wordTensor
    intro j
    split_ifs with hu hv
    · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (h j hu hv))
    · exact Commute.one_right _
    · exact Commute.one_left _
    · exact Commute.one_left _
  simpa only [sub_sub_cancel] using
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right hc)

/-- A reserved register can be tested by any operator without disturbing a probe block. -/
theorem commute_onCopy_rejection (A : Matrix α α ℂ) {k : Fin t} (hk : k ∉ U) :
    Commute (onCopy k A) (rejection P U) := by
  rw [← rejection_singleton]
  apply commute_rejection
  intro j hj hju
  exact (hk (Finset.mem_singleton.mp hj ▸ hju)).elim

end SpectralSoundness.Reserve

end
