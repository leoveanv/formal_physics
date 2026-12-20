/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Repetition.Embedding
public import SpectralSoundness.Repetition.Support
public import SpectralSoundness.Hamiltonian.SampledHamiltonian
import SpectralSoundness.Hamiltonian.EnergyBounds
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# From site-local repetition to the same-row rejection event

The physical list stores all copies at each site. In contrast, the reserve measurement
uses one global assignment per copy. The two descriptions give exactly the same operator
under the basis permutation `siteBasis`: agreement on idle sites is equivalent to agreement
on the idle sites of every copy, while restriction to ordered ports commutes with decoding.
The argument includes a loop represented by one port, as well as a scalar with no ports.

* `embedOperator_repeated` moves the ordered embedding inside repetition.
* `reindex_embedOperator_repeated` identifies the result in the reserve basis for any
  number of copies, without assuming the row is projective.
* `repeatedEnsemble` retains the layout and weights. Only this packaging needs a positive
  copy count, since the ensemble requires dimension at least two.
* `reindex_sampledHamiltonian_repeatedEnsemble` identifies the full weighted operator.
-/

public section

namespace SpectralSoundness.Repetition

open Hamiltonian

variable {q t : ℕ} {ι κ : Type}

-- An identity on the unused sites enforces equality of every digit there, and conversely.
private theorem idle_iff (p : ι ↪ κ) (x y : κ → Fin (q ^ t)) :
    (∀ i, i ∉ Set.range p → x i = y i) ↔
      ∀ j i, i ∉ Set.range p → siteBasis q t κ x j i = siteBasis q t κ y j i := by
  constructor
  · intro h j i hi
    rw [siteBasis_apply, siteBasis_apply, h i hi]
  · intro h i hi
    apply finFunctionFinEquiv.symm.injective
    exact funext fun j ↦ h j i hi

-- On active sites, projecting to the selected ports commutes definitionally with decoding.
private theorem pass_entry (p : ι ↪ κ) (A : QuditOperator q ι) (x y : κ → Fin (q ^ t)) :
    embedOperator p (Matrix.of fun u v : ι → Fin (q ^ t) ↦
      ∏ j, A (siteBasis q t ι u j) (siteBasis q t ι v j)) x y =
      ∏ j, embedOperator p A (siteBasis q t κ x j) (siteBasis q t κ y j) := by
  classical
  simp only [embedOperator_entry, Matrix.of_apply]
  rw [Fintype.prod_ite_zero]
  symm
  exact ite_cond_congr (propext (idle_iff p x y).symm)

section Operators

variable [Fintype ι] [Fintype κ]

-- The complement of a local reject embeds as the complement of the embedded reject.
private theorem embedOperator_one_sub (p : ι ↪ κ) (P : QuditOperator q ι) :
    embedOperator p (1 - P) = 1 - embedOperator p P := by
  classical
  have h : embedOperator p (1 : QuditOperator q ι) = 1 := by
    let _ : DecidableEq ({i // i ∉ Set.range p} → Fin q) :=
      fun x y ↦ Classical.propDecidable (x = y)
    unfold embedOperator
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [← h]
  ext x y
  simp only [embedOperator_entry, Matrix.sub_apply]
  split
  · rfl
  · exact (sub_zero _).symm

/-- The product of pass matrices is the joint pass event. Subtracting that product from
the identity gives the OR of rejections rather than their sum. -/
theorem repeated_eq_one_sub (t : ℕ) (P : QuditOperator q ι) :
    repeated t P = 1 - Matrix.of fun x y : ι → Fin (q ^ t) ↦
      ∏ j, (1 - P) (siteBasis q t ι x j) (siteBasis q t ι y j) := by
  unfold repeated Reserve.rejection
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, Matrix.submatrix_one_equiv]
  rfl

/-- Embedding the site-local OR uses the original ordered injection. Each copy therefore
sees exactly the same global check, with no extra action on unused sites. -/
theorem embedOperator_repeated (p : ι ↪ κ) (t : ℕ) (P : QuditOperator q ι) :
    embedOperator p (repeated t P) = repeated t (embedOperator p P) := by
  rw [repeated_eq_one_sub, repeated_eq_one_sub, embedOperator_one_sub,
    ← embedOperator_one_sub p P]
  -- Decode only the pass term. All identity factors on idle sites become one joint guard.
  congr 1
  exact Matrix.ext fun x y ↦ pass_entry p (1 - P) x y

/-- Conjugate the physical row by the site-to-copy basis permutation. The result is the
reserve experiment's full rejection operator, including for zero copies or empty support. -/
theorem reindex_embedOperator_repeated (p : ι ↪ κ) (t : ℕ) (P : QuditOperator q ι) :
    Matrix.reindex (siteBasis q t κ) (siteBasis q t κ) (embedOperator p (repeated t P)) =
      Reserve.rejection (embedOperator p P) Finset.univ := by
  rw [embedOperator_repeated]
  exact (Matrix.reindex (siteBasis q t κ) (siteBasis q t κ)).apply_symm_apply
    (Reserve.rejection (embedOperator p P) Finset.univ)

end Operators

variable {n k g M : ℕ}

/-- Store a positive number of copies per site and replace each row by its repeated
projector. The original weights, arities and ordered supports are reused verbatim. -/
@[expose] noncomputable def repeatedEnsemble (H : ProjectorEnsemble n q k g M) (ht : 0 < t) :
    ProjectorEnsemble n (q ^ t) k g M where
  dim_ge_two := H.dim_ge_two.trans (Nat.le_self_pow ht.ne' q)
  arity := H.arity
  layout := H.layout
  term i := ⟨repeated t (H.term i).1, repeated_isOrthogonalProjector t (H.term i).2⟩
  weight := H.weight
  weight_nonneg := H.weight_nonneg
  weight_sum := H.weight_sum

/-- Each physical occurrence reindexes to the OR of that occurrence alone, even when
other indices have the same support or the same matrix. -/
theorem reindex_embedProjector_repeatedEnsemble (H : ProjectorEnsemble n q k g M)
    (ht : 0 < t) (i : Fin M) :
    let D := repeatedEnsemble H ht
    Matrix.reindex (siteBasis q t (Fin n)) (siteBasis q t (Fin n))
        (embedProjector (D.layout.wires i) (D.term i)).1 =
      Reserve.rejection (embedProjector (H.layout.wires i) (H.term i)).1 Finset.univ :=
  reindex_embedOperator_repeated (H.layout.wires i) t (H.term i).1

/-- In the copy basis the physical Hamiltonian is the original weighted average of full
same-row rejections. Neither the weights nor the number of occurrences change. -/
theorem reindex_sampledHamiltonian_repeatedEnsemble (H : ProjectorEnsemble n q k g M)
    (ht : 0 < t) :
    Matrix.reindex (siteBasis q t (Fin n)) (siteBasis q t (Fin n))
        (sampledHamiltonian (repeatedEnsemble H ht)).1 =
      ∑ i, H.weight i •
        Reserve.rejection (embedProjector (H.layout.wires i) (H.term i)).1 Finset.univ := by
  ext x y
  simp only [sampledHamiltonian, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg (fun A ↦ H.weight i • A x y) (reindex_embedProjector_repeatedEnsemble H ht i)

end SpectralSoundness.Repetition

end
