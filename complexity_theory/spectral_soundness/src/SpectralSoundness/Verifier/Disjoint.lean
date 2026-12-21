/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Tuple
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Disjoint verifier copies in the physical basis

The majority circuit receives a tuple of full work words and an untouched scratch word.
The two structural rules for a placed list and for chronological concatenation suffice
to identify the simultaneous action of the copies, before and after initialization.

* `tupleEquiv` groups physical wires into copies and scratch.
* `copyTensor` acts independently on the copies with identity on scratch.
* `copies_tensor_of_place` tracks which blocks have run in a duplicate-free list.
* `copies_matrix_of_place` selects the clean input columns, giving a matrix identity
  that also determines the action on entangled witness amplitudes.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix State
open scoped Matrix Kronecker

variable {m d : ℕ}

/-- Pack the copy coordinates and scratch into the actual physical basis. -/
@[expose] def tupleEquiv (m d : ℕ) :
    (Fin m → Work d) × Work (scratch m) ≃ Work (size m d) :=
  (((Equiv.curry (Fin m) (Fin d) (Fin 2)).symm.trans
    (finProdFinEquiv.arrowCongr (Equiv.refl _))).prodCongr (Equiv.refl _)).trans
      (Fin.appendEquiv _ _)

/-- Packing agrees with the row-major convention used by the initialized circuit. -/
theorem tupleEquiv_apply (z : Fin m → Work d) (s : Work (scratch m)) :
    tupleEquiv m d (z, s) = tuple z s := rfl

/-- The inverse recovers every copy and the entire scratch register. -/
theorem tupleEquiv_symm_tuple (z : Fin m → Work d) (s : Work (scratch m)) :
    (tupleEquiv m d).symm (tuple z s) = (z, s) :=
  (tupleEquiv m d).symm_apply_apply (z, s)

-- Restriction to one placed block cancels the flattening of the two indices.
private theorem tuple_at_copy (z : Fin m → Work d) (s : Work (scratch m))
    (i : Fin m) (a : Fin d) : tuple z s (copy d i a) = z i a := by
  change Fin.append _ _ (Fin.castAdd (scratch m) (finProdFinEquiv (i, a))) = _
  rw [Fin.append_left, Equiv.symm_apply_apply]

-- The complement of one copy consists exactly of scratch and the other copies.
private theorem tuple_outside_copy (i : Fin m) (z y : Fin m → Work d)
    (s t : Work (scratch m)) :
    (∀ a, a ∉ Set.range (copy d i) → tuple z s a = tuple y t a) ↔
      s = t ∧ ∀ j, j ≠ i → z j = y j := by
  constructor
  · intro h
    constructor
    · funext a
      have ha : Fin.natAdd (m * d) a ∉ Set.range (copy d i) := by
        rintro ⟨b, hb⟩
        change Fin.castAdd (scratch m) (finProdFinEquiv (i, b)) = _ at hb
        have := congrArg finSumFinEquiv.symm hb
        simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          reduceCtorEq] at this
      simpa only [tuple, Fin.append_right] using h _ ha
    · intro j hj
      funext a
      have ha : copy d j a ∉ Set.range (copy d i) := by
        rintro ⟨b, hb⟩
        simp [copy, Ne.symm hj] at hb
      simpa only [tuple_at_copy] using h _ ha
  · rintro ⟨rfl, h⟩ a
    induction a using Fin.addCases with
    | left b =>
      obtain ⟨⟨j, c⟩, rfl⟩ := finProdFinEquiv.surjective b
      intro ha
      have hj : j ≠ i := by
        rintro rfl
        exact ha ⟨c, rfl⟩
      change tuple z s (copy d j c) = tuple y s (copy d j c)
      rw [tuple_at_copy, tuple_at_copy, h j hj]
    | right b => simp only [tuple, Fin.append_right, implies_true]

/-- Tensor the work operators with an idle scratch register in physical wire order. -/
@[expose] noncomputable def copyTensor (U : Fin m → QuditOperator 2 (Fin d)) :
    QuditOperator 2 (Fin (size m d)) :=
  ((wireTensor (A := fun _ ↦ Work d) (B := fun _ ↦ Work d) U) ⊗ₖ
    (1 : QuditOperator 2 (Fin (scratch m)))).submatrix
      (tupleEquiv m d).symm (tupleEquiv m d).symm

/-- Only equal scratch words contribute to a matrix entry of the tensor. -/
theorem copyTensor_apply (U : Fin m → QuditOperator 2 (Fin d))
    (z y : Fin m → Work d) (s t : Work (scratch m)) :
    copyTensor U (tuple z s) (tuple y t) =
      if s = t then ∏ j, U j (z j) (y j) else 0 := by
  simp only [copyTensor, Matrix.submatrix_apply, tupleEquiv_symm_tuple,
    Matrix.kronecker_apply, wireTensor_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]

/-- Leaving every work register idle acts as the global identity. -/
theorem copyTensor_one (m d : ℕ) :
    copyTensor (fun _ : Fin m ↦ (1 : QuditOperator 2 (Fin d))) = 1 := by
  rw [copyTensor, wireTensor_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Composition of two rounds contracts each work coordinate separately. -/
theorem copyTensor_mul (U W : Fin m → QuditOperator 2 (Fin d)) :
    copyTensor U * copyTensor W = copyTensor (fun j ↦ U j * W j) := by
  unfold copyTensor
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one, wireTensor_mul]

/-- An operation on one block has identity factors at all other blocks. -/
theorem embedOperator_copy (i : Fin m) (A : QuditOperator 2 (Fin d)) :
    embedOperator (copy d i) A = copyTensor (fun j ↦ if j = i then A else 1) := by
  ext u v
  obtain ⟨⟨z, s⟩, rfl⟩ := (tupleEquiv m d).surjective u
  obtain ⟨⟨y, t⟩, rfl⟩ := (tupleEquiv m d).surjective v
  rw [tupleEquiv_apply, tupleEquiv_apply, Hamiltonian.embedOperator_entry, copyTensor_apply]
  simp only [Function.comp_def, tuple_at_copy, tuple_outside_copy]
  by_cases hs : s = t
  · simp only [hs, true_and, ite_true]
    -- A mismatch on another copy forces an off-diagonal entry of that identity.
    by_cases h : ∀ j, j ≠ i → z j = y j
    · rw [ite_eq_left h, Finset.prod_eq_single i]
      · simp only [ite_true]
      · intro j _ hj
        rw [ite_eq_right hj, h j hj, Matrix.one_apply_eq]
      · simp
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨j, hj, hz⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      rw [ite_eq_right hj, Matrix.one_apply_ne hz]
  · simp only [hs, false_and, ite_false]

/-- The disjoint gate lists implement the full tensor on arbitrary input words. -/
theorem copies_tensor_of_place
    (place : ∀ {d n : ℕ} (f : Fin d ↪ Fin n) (gs : List (Step d)),
      product (gs.map (Step.place f)) = embedOperator f (product gs))
    (append : ∀ {d : ℕ} (gs hs : List (Step d)), product (gs ++ hs) = product hs * product gs)
    (m : ℕ) (V : Circuit) :
    product (copies m V) = copyTensor (fun _ : Fin m ↦ product V.gates) := by
  -- Each copy in the list contributes once; unvisited blocks still carry identity.
  have blocks (l : List (Fin m)) (hl : l.Nodup) :
      product (l.flatMap fun i ↦ V.gates.map (Step.place (copy V.wires i))) =
        copyTensor (fun j ↦ if j ∈ l then product V.gates else 1) := by
    induction l with
    | nil =>
      simp only [List.flatMap_nil, product, List.not_mem_nil, ite_false, copyTensor_one]
    | cons i l ih =>
      obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
      rw [List.flatMap_cons, append, ih hl, place, embedOperator_copy, copyTensor_mul]
      refine congrArg copyTensor (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst j
        simp only [hi, ite_false, ite_true, Matrix.one_mul, List.mem_cons_self]
      · simp only [List.mem_cons, hj, false_or, ite_false, Matrix.mul_one]
  simpa only [copies, List.mem_finRange, ite_true] using
    blocks (List.finRange m) (List.nodup_finRange m)

/-- Clean input columns factor into the one-copy evolutions, with scratch still zero. -/
theorem copies_matrix_of_place
    (place : ∀ {d n : ℕ} (f : Fin d ↪ Fin n) (gs : List (Step d)),
      product (gs.map (Step.place f)) = embedOperator f (product gs))
    (append : ∀ {d : ℕ} (gs hs : List (Step d)), product (gs ++ hs) = product hs * product gs)
    (m : ℕ) (V : Circuit) (z : Fin m → Work V.wires) (s : Work (scratch m))
    (w : Fin m → Work V.witness) :
    (product (copies m V) * inclusion m V) (tuple z s) w =
      if s = 0 then ∏ i, V.evolve (z i) (w i) else 0 := by
  -- Both inclusions select columns of the identity, so neither needs a sum over words.
  have initialized :
      product (copies m V) * inclusion m V =
        (product (copies m V)).submatrix id (initial V) :=
    Matrix.mul_submatrix_one (Equiv.refl _) (initial (m := m) V) _
  have evolve_eq : V.evolve = (product V.gates).submatrix id V.cleanWord :=
    Matrix.mul_submatrix_one (Equiv.refl _) V.cleanWord _
  rw [initialized, copies_tensor_of_place place append]
  simp only [Matrix.submatrix_apply, id_eq, initial, copyTensor_apply, evolve_eq]

end SpectralSoundness.Verifier.Vote

end
