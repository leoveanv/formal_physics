/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.EmbedProjector
public import SpectralSoundness.Reserve.Rejection
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Algebra.Star.BigOperators

/-!
# Repeated projectors in the site basis

A site holds one symbol per copy. Decoding the symbols and transposing the resulting array
gives the word basis used by the reserve measurement. This is a permutation of the entire
basis, not a restriction to states that factor over copies.

* `siteBasis` reads each site symbol in base `q`, starting with the least significant digit.
* `rejection_isOrthogonalProjector` proves projectivity on any set of copies. Summing over
  the intermediate word in a matrix square factors into one sum per copy.
* `repeated` pulls the full rejection matrix back to the original ordered list of sites,
  with dimension raised to the number of copies. `embedOperator_repeated_isOrthogonalProjector`
  then certifies the physical check for any ordered placement.
-/

public section

namespace SpectralSoundness.Repetition

/-- Decode each site independently and read the resulting assignments one copy at a time.
The same digit convention works on both the local ports and the global sites. -/
@[expose] def siteBasis (q t : ℕ) (ι : Type) :
    (ι → Fin (q ^ t)) ≃ (Fin t → ι → Fin q) where
  toFun x j i := finFunctionFinEquiv.symm (x i) j
  invFun x i := finFunctionFinEquiv fun j ↦ x j i
  left_inv x := funext fun i ↦ finFunctionFinEquiv.apply_symm_apply (x i)
  right_inv x := by
    funext j i
    exact congrFun (finFunctionFinEquiv.symm_apply_apply (fun l ↦ x l i)) j

variable {q t : ℕ} {ι κ : Type}

/-- The digit of a site depends only on that site, not on its place in a support. -/
theorem siteBasis_apply (x : ι → Fin (q ^ t)) (j : Fin t) (i : ι) :
    siteBasis q t ι x j i = finFunctionFinEquiv.symm (x i) j := rfl

/-- Pack the symbols of all copies at a single site, in increasing order of significance. -/
theorem siteBasis_symm_apply (x : Fin t → ι → Fin q) (i : ι) :
    (siteBasis q t ι).symm x i = finFunctionFinEquiv (fun j ↦ x j i) := rfl

section Projectors

variable {α : Type} [Fintype α]

-- Passing and rejecting are complementary orthogonal projections.
private theorem complement_projector [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsOrthogonalProjector P) :
    IsOrthogonalProjector (1 - P) :=
  ⟨Matrix.isHermitian_one.sub hP.1, IsIdempotentElem.one_sub hP.2⟩

-- The intermediate word runs over a Cartesian product, even for an entangled input.
private theorem word_projector (A : Fin t → Matrix α α ℂ)
    (hA : ∀ j, IsOrthogonalProjector (A j)) :
    IsOrthogonalProjector (Matrix.of fun x y : Fin t → α ↦ ∏ j, A j (x j) (y j)) := by
  constructor
  · apply Matrix.IsHermitian.ext
    intro x y
    simp only [Matrix.of_apply, star_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (hA j).1.apply _ _
  · ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (j : Fin t) (z : α) ↦ A j (x j) z * A j z (y j))]
    exact Finset.prod_congr rfl fun j _ ↦ congrArg (fun M ↦ M (x j) (y j)) (hA j).2

/-- Probes and the full same-row test are projectors: take the complement of the product
of pass projectors, with identities at the unmeasured positions. -/
theorem rejection_isOrthogonalProjector [DecidableEq α] {P : Matrix α α ℂ}
    (hP : IsOrthogonalProjector P) (slots : Finset (Fin t)) :
    IsOrthogonalProjector (Reserve.rejection P slots) := by
  apply complement_projector
  apply word_projector (fun j ↦ if j ∈ slots then 1 - P else 1)
  intro j
  split
  · exact complement_projector hP
  · exact ⟨Matrix.isHermitian_one, Matrix.one_mul _⟩

end Projectors

variable [Fintype ι] [DecidableEq ι]

/-- Test the same row on all copies stored at its sites, rejecting unless every copy passes.
This construction uses the original port type, including the empty and unary cases. -/
@[expose] noncomputable def repeated (t : ℕ) (P : QuditOperator q ι) :
    QuditOperator (q ^ t) ι :=
  (Reserve.rejection P (Finset.univ : Finset (Fin t))).submatrix
    (siteBasis q t ι) (siteBasis q t ι)

/-- Reordering the basis preserves both projector laws of the full rejection event. -/
theorem repeated_isOrthogonalProjector (t : ℕ) {P : QuditOperator q ι}
    (hP : IsOrthogonalProjector P) : IsOrthogonalProjector (repeated t P) := by
  have h := rejection_isOrthogonalProjector hP (Finset.univ : Finset (Fin t))
  refine ⟨h.1.submatrix _, ?_⟩
  unfold repeated
  rw [Matrix.submatrix_mul_equiv, h.2]

/-- The repeated row is still projective in the full physical register, including idle sites. -/
theorem embedOperator_repeated_isOrthogonalProjector [Fintype κ] [DecidableEq κ]
    (p : ι ↪ κ) (t : ℕ) {P : QuditOperator q ι} (hP : IsOrthogonalProjector P) :
    IsOrthogonalProjector (embedOperator p (repeated t P)) :=
  (embedProjector p ⟨repeated t P, repeated_isOrthogonalProjector t hP⟩).property

end SpectralSoundness.Repetition

end
