/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Tensor
public import SpectralSoundness.State.Projection

/-!
# A joint channel with a retained environment

The output of each local dilation consists of a physical symbol and an auxiliary label.
Keep all auxiliary labels as reference data, alongside the old reference. Thus a test on the
physical outputs never mixes different environment labels, and no branch is discarded.

* `fiber` turns a choice of two groups of coordinates into row and reference indices.
* `decode` applies all local matrices once and exposes the physical output rows.
* `mass_decode` uses the tensor isometry and a change of basis labels to preserve mass.
-/

public section

namespace SpectralSoundness.State

open Matrix

variable {X Y Z E : Type*}

/-- Read the first part of the row as the new row. The second part is not measured:
it joins the original reference in the column index. -/
@[expose] def fiber (e : X ≃ Y × Z) (ψ : Matrix X E ℂ) : Matrix Y (Z × E) ℂ :=
  Matrix.of fun y c ↦ ψ (e.symm (y, c.1)) c.2

/-- An amplitude in a fiber is a single entry of the original joint state. -/
theorem fiber_apply (e : X ≃ Y × Z) (ψ : Matrix X E ℂ) (y : Y) (z : Z) (r : E) :
    fiber e ψ y (z, r) = ψ (e.symm (y, z)) r := rfl

/-- Splitting off reference coordinates only permutes the terms of the squared norm. -/
theorem mass_fiber [Fintype X] [Fintype Y] [Fintype Z] [Fintype E]
    (e : X ≃ Y × Z) (ψ : Matrix X E ℂ) : mass (fiber e ψ) = mass ψ := by
  unfold mass
  rw [← e.symm.sum_comp (fun x ↦ ∑ r, ‖ψ x r‖ ^ 2), Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, fiber_apply]

variable {I : Type*} {A : I → Type*} {B : I → Type*} {R : I → Type*}

/-- Group the output symbols and auxiliary labels separately, retaining the wire index
within each group. The inverse pairs matching coordinates, not arbitrary permutations. -/
@[expose] def splitOutputs (B : I → Type*) (R : I → Type*) :
    (∀ i, B i × R i) ≃ (∀ i, B i) × (∀ i, R i) where
  toFun x := (fun i ↦ (x i).1, fun i ↦ (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]

/-- Apply the local dilations to a common input, then move their auxiliary symbols into
reference columns. The input need not factor across wires or be normalized. -/
@[expose] noncomputable def decode (U : ∀ i, Matrix (B i × R i) (A i) ℂ)
    (ψ : Matrix (∀ i, A i) E ℂ) : Matrix (∀ i, B i) ((∀ i, R i) × E) ℂ :=
  fiber (splitOutputs B R) (wireTensor U * ψ)

/-- Each output amplitude sums coherently over all inputs at a fixed environment label. -/
theorem decode_apply (U : ∀ i, Matrix (B i × R i) (A i) ℂ) (ψ : Matrix (∀ i, A i) E ℂ)
    (b : ∀ i, B i) (r : ∀ i, R i) (e : E) :
    decode U ψ b (r, e) = ∑ a, wireTensor U (fun i ↦ (b i, r i)) a * ψ a e :=
  Matrix.mul_apply

/-- Parallel trace-preserving maps conserve the full branch weight, including when
an external reference purifies the input and when that weight is zero. -/
theorem mass_decode [∀ i, DecidableEq (A i)] [∀ i, Fintype (B i)] [∀ i, Fintype (R i)]
    [Fintype E] {U : ∀ i, Matrix (B i × R i) (A i) ℂ} (hU : ∀ i, (U i)ᴴ * U i = 1)
    (ψ : Matrix (∀ i, A i) E ℂ) : mass (decode U ψ) = mass ψ := by
  rw [decode, mass_fiber, mass_mul_of_isometry (wireTensor_isometry hU)]

end SpectralSoundness.State

end
