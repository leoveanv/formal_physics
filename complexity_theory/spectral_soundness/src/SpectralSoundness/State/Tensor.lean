/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Mass
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Rectangular matrices on independent wires

Each wire has its own input and output basis. A global basis label chooses one symbol per
wire. The product of local matrix entries acts on arbitrary joint amplitudes, not only on
product states. Summing over the intermediate label distributes into independent sums.

* `wireTensor_mul` and `wireTensor_conjTranspose` reduce composition and adjoints to each wire.
* `wireTensor_isometry` gives the normalization identity for a parallel decoder.
* `wireTensor_split` factors an entry across a row support and its complement.
-/

public section

namespace SpectralSoundness.State

open scoped Matrix

variable {I : Type*} [Fintype I] {A : I → Type*} {B : I → Type*} {C : I → Type*}

/-- The matrix of a parallel operation in the basis of dependent assignments. Its rows
are output labels and its columns are input labels. -/
@[expose] noncomputable def wireTensor (U : ∀ i, Matrix (B i) (A i) ℂ) :
    Matrix (∀ i, B i) (∀ i, A i) ℂ :=
  Matrix.of fun b a ↦ ∏ i, U i (b i) (a i)

/-- A fixed pair of assignments contributes one local coefficient per wire. -/
theorem wireTensor_apply (U : ∀ i, Matrix (B i) (A i) ℂ) (b : ∀ i, B i) (a : ∀ i, A i) :
    wireTensor U b a = ∏ i, U i (b i) (a i) := rfl

/-- Adjointing a rectangular parallel operation reverses all the local arrows. -/
theorem wireTensor_conjTranspose (U : ∀ i, Matrix (B i) (A i) ℂ) :
    (wireTensor U)ᴴ = wireTensor (fun i ↦ (U i)ᴴ) := by
  ext a b
  simp only [wireTensor_apply, Matrix.conjTranspose_apply, star_prod]

/-- On square matrices the adjoint law is the star law. -/
theorem wireTensor_star (U : ∀ i, Matrix (A i) (A i) ℂ) :
    star (wireTensor U) = wireTensor (fun i ↦ star (U i)) :=
  wireTensor_conjTranspose U

/-- The contraction over a dependent assignment is the product of the local contractions. -/
theorem wireTensor_mul [DecidableEq I] [∀ i, Fintype (B i)]
    (V : ∀ i, Matrix (C i) (B i) ℂ) (U : ∀ i, Matrix (B i) (A i) ℂ) :
    wireTensor V * wireTensor U = wireTensor (fun i ↦ V i * U i) := by
  ext c a
  simp only [Matrix.mul_apply, wireTensor_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b ↦ V i (c i) b * U i b (a i))).symm

/-- A mismatch on even one wire kills an off-diagonal entry of the parallel identity. -/
theorem wireTensor_one [∀ i, DecidableEq (A i)] :
    wireTensor (fun i ↦ (1 : Matrix (A i) (A i) ℂ)) = 1 := by
  ext x y
  by_cases h : x = y
  · subst y
    simp only [wireTensor_apply, Matrix.one_apply_eq, Finset.prod_const_one]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Matrix.one_apply_ne h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

/-- Isometric local dilations give a single global isometry, even for an empty wire set. -/
theorem wireTensor_isometry [DecidableEq I] [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)]
    {U : ∀ i, Matrix (B i) (A i) ℂ} (hU : ∀ i, (U i)ᴴ * U i = 1) :
    (wireTensor U)ᴴ * wireTensor U = 1 := by
  rw [wireTensor_conjTranspose, wireTensor_mul, funext hU, wireTensor_one]

/-- Split the product at any predicate on wires. No ordering of the two parts is needed. -/
theorem wireTensor_split (p : I → Prop) [DecidablePred p] (U : ∀ i, Matrix (B i) (A i) ℂ)
    (b : ∀ i, B i) (a : ∀ i, A i) :
    wireTensor U b a =
      wireTensor (fun i : Subtype p ↦ U i) (fun i ↦ b i) (fun i ↦ a i) *
      wireTensor (fun i : Subtype (fun j ↦ ¬ p j) ↦ U i) (fun i ↦ b i) (fun i ↦ a i) :=
  (Fintype.prod_subtype_mul_prod_subtype p (fun i ↦ U i (b i) (a i))).symm

end SpectralSoundness.State

end
