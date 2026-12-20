/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Channel
public import SpectralSoundness.Hamiltonian.EmbedOperator

/-!
# Omitting unrelated local decoders

For a fixed choice of local matrices, a row of the input Hamiltonian sees only the decoders
on its support. Move the other input wires to the reference. The full decoder then differs
from the restricted one by a change of column labels and a matrix on these reference wires.
That matrix is an isometry if each omitted decoder is, even for an entangled input.

* `mapReference` acts on a block of columns and commutes with every physical test.
* `fiber_decode` factors the actual joint amplitudes, before using any isometry hypothesis.
* `mass_mul_fiber_decode` eliminates the unrelated operations from a row's rejection mass.
* `mass_embedOperator_decode` applies the result to the ordered ports of a qudit check.
-/

public section

namespace SpectralSoundness.State

open scoped Matrix

section Reference

variable {X Y C D R E : Type*} [Fintype C]

/-- Apply a matrix to one part of the reference. The outer labels can store the active
auxiliary symbols and the original purifying register, respectively. -/
@[expose] noncomputable def mapReference (V : Matrix D C ℂ) (ψ : Matrix X (R × C × E) ℂ) :
    Matrix X (R × D × E) ℂ :=
  Matrix.of fun x z ↦ ∑ c, V z.2.1 c * ψ x (z.1, c, z.2.2)

/-- The reference operation sums over its input label at fixed outer symbols. -/
theorem mapReference_apply (V : Matrix D C ℂ) (ψ : Matrix X (R × C × E) ℂ)
    (x : X) (r : R) (d : D) (e : E) :
    mapReference V ψ x (r, d, e) = ∑ c, V d c * ψ x (r, c, e) := rfl

/-- The order of contractions on the physical and reference registers does not matter. -/
theorem mul_mapReference [Fintype X] (H : Matrix Y X ℂ) (V : Matrix D C ℂ)
    (ψ : Matrix X (R × C × E) ℂ) :
    H * mapReference V ψ = mapReference V (H * ψ) := by
  ext y ⟨r, d, e⟩
  simp only [Matrix.mul_apply, mapReference_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

/-- For fixed physical and outer auxiliary labels, the remaining amplitudes form a matrix
on which the reference isometry acts by ordinary left multiplication. -/
theorem mass_mapReference [Fintype X] [Fintype R] [Fintype D] [Fintype E] [DecidableEq C]
    {V : Matrix D C ℂ} (hV : Vᴴ * V = 1) (ψ : Matrix X (R × C × E) ℂ) :
    mass (mapReference V ψ) = mass ψ := by
  simp only [mass, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  exact mass_mul_of_isometry hV (Matrix.of fun c e ↦ ψ x (r, c, e))

-- A permutation of reference labels survives a physical test as the same permutation.
private theorem mass_mul_reindex [Fintype X] [Fintype Y] [Fintype D]
    (e : C ≃ D) (H : Matrix Y X ℂ) (ψ : Matrix X D ℂ) :
    mass (H * ψ.submatrix id e) = mass (H * ψ) := by
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact e.sum_comp (fun d ↦ ‖(H * ψ) y d‖ ^ 2)

end Reference

variable {I : Type*} {A : I → Type*} {B : I → Type*} {R : I → Type*} {E : Type*}
    (p : I → Prop) [DecidablePred p]

/-- Reassemble a full reference label from the active auxiliary symbols, the paired
outputs on the complement, and the original reference. No auxiliary label is lost. -/
@[expose] def decoderColumns (B : I → Type*) (R : I → Type*) (E : Type*) :
    (∀ i : Subtype p, R i) × (∀ i : {j // ¬ p j}, B i × R i) × E ≃
      (∀ i : {j // ¬ p j}, B i) × (∀ i, R i) × E where
  toFun x := (fun i ↦ (x.2.1 i).1,
    (Equiv.piEquivPiSubtypeProd p R).symm (x.1, fun i ↦ (x.2.1 i).2), x.2.2)
  invFun x := ((Equiv.piEquivPiSubtypeProd p R x.2.1).1,
    fun i ↦ (x.1 i, (Equiv.piEquivPiSubtypeProd p R x.2.1).2 i), x.2.2)
  left_inv := by
    rintro ⟨r, z, e⟩
    dsimp only
    rw [Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨b, r, e⟩
    dsimp only
    rw [Equiv.symm_apply_apply]

/-- Read off the idle physical symbols and join both halves of the auxiliary assignment. -/
theorem decoderColumns_apply (r : ∀ i : Subtype p, R i)
    (z : ∀ i : {j // ¬ p j}, B i × R i) (e : E) :
    decoderColumns p B R E (r, z, e) =
      (fun i ↦ (z i).1, (Equiv.piEquivPiSubtypeProd p R).symm (r, fun i ↦ (z i).2), e) := rfl

-- Recombining two assignments returns the given symbol on each side of the partition.
private theorem join_active (x : ∀ i : Subtype p, A i) (y : ∀ i : {j // ¬ p j}, A i)
    (i : Subtype p) : (Equiv.piEquivPiSubtypeProd p A).symm (x, y) i = x i := by
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left i.2]

private theorem join_other (x : ∀ i : Subtype p, A i) (y : ∀ i : {j // ¬ p j}, A i)
    (i : {j // ¬ p j}) : (Equiv.piEquivPiSubtypeProd p A).symm (x, y) i = y i := by
  rw [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right i.2]

variable [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)]

/-- Factor the full output over the complementary input assignments. After a column
permutation the missing operations act only on the reference of the restricted decoder. -/
theorem fiber_decode (U : ∀ i, Matrix (B i × R i) (A i) ℂ) (ψ : Matrix (∀ i, A i) E ℂ) :
    (fiber (Equiv.piEquivPiSubtypeProd p B) (decode U ψ)).submatrix id (decoderColumns p B R E) =
      mapReference (wireTensor (fun i : {j // ¬ p j} ↦ U i))
        (decode (fun i : Subtype p ↦ U i) (fiber (Equiv.piEquivPiSubtypeProd p A) ψ)) := by
  ext b ⟨r, z, e⟩
  simp only [Matrix.submatrix_apply, id_eq, decoderColumns_apply, fiber_apply,
    decode_apply, mapReference_apply]
  -- Split the input sum into active and complementary assignments, then put the latter first.
  rw [← (Equiv.piEquivPiSubtypeProd p A).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [wireTensor_split p, mul_assoc, mul_left_comm]
  simp only [join_active, join_other]

/-- Test the same joint decoded state on any set of wires. Its rejection mass equals that
of applying only this set's decoders, with all other inputs retained as reference. Only
omitted operations must be trace-preserving; the active ones may select a branch. -/
theorem mass_mul_fiber_decode {Y : Type*} [Fintype Y] [Fintype E] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, Fintype (R i)] {U : ∀ i, Matrix (B i × R i) (A i) ℂ}
    (hU : ∀ i, ¬ p i → (U i)ᴴ * U i = 1) (H : Matrix Y (∀ i : Subtype p, B i) ℂ)
    (ψ : Matrix (∀ i, A i) E ℂ) :
    mass (H * fiber (Equiv.piEquivPiSubtypeProd p B) (decode U ψ)) =
      mass (H * decode (fun i : Subtype p ↦ U i) (fiber (Equiv.piEquivPiSubtypeProd p A) ψ)) := by
  rw [← mass_mul_reindex (decoderColumns p B R E), fiber_decode, mul_mapReference]
  exact mass_mapReference (wireTensor_isometry fun i : {j // ¬ p j} ↦ hU i i.2) _

section Embedding

open scoped Kronecker

/-- Split the rows with `e`, then reorder the active symbols with `f`. The identity on
idle symbols forces the same idle label in both amplitudes of each contraction. -/
theorem mass_mul_embedded {X Y Z W : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]
    [Fintype E] [DecidableEq Z] (e : X ≃ Y × Z) (f : Y ≃ W)
    (H : Matrix W W ℂ) (ψ : Matrix X E ℂ) :
    let k := e.trans (f.prodCongr (Equiv.refl Z))
    mass ((H ⊗ₖ (1 : Matrix Z Z ℂ)).submatrix k k * ψ) =
      mass (H.submatrix id f * fiber e ψ) := by
  intro k
  have hk (y : Y) (z : Z) : k (e.symm (y, z)) = (f y, z) := by
    dsimp only [k, Equiv.trans_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  rw [← mass_fiber k]
  apply congrArg mass
  ext w ⟨z, r⟩
  rw [fiber_apply, Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply, hk, Matrix.kronecker_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, id_eq, fiber_apply]

/-- A check on ordered ports of a decoded qudit state can be evaluated directly on its
support. Only the columns of the local test need reordering to read the range labels. -/
theorem mass_embedOperator_decode {ι κ : Type} {q : ℕ} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : κ → Type*} {R : κ → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Fintype (R i)] [Fintype E]
    (place : ι ↪ κ) {U : ∀ i, Matrix (Fin q × R i) (A i) ℂ}
    (hU : ∀ i, (U i)ᴴ * U i = 1) (H : QuditOperator q ι) (ψ : Matrix (∀ i, A i) E ℂ) :
    let s := fun i ↦ i ∈ Set.range place
    let _ : DecidablePred s := fun _ ↦ Classical.propDecidable _
    let _ : Fintype (Subtype s) := Subtype.fintype s
    let ports := (Equiv.ofInjective place place.injective).symm.arrowCongr (Equiv.refl (Fin q))
    mass (embedOperator place H * decode U ψ) =
      mass (H.submatrix id ports * decode (fun i : Subtype s ↦ U i)
        (fiber (Equiv.piEquivPiSubtypeProd s A) ψ)) := by
  intro s _ _ ports
  -- Use the same classical comparison of idle words as in the embedded identity matrix.
  let _ : DecidableEq ({i // ¬ s i} → Fin q) := fun _ _ ↦ Classical.propDecidable _
  refine Eq.trans ?_ (mass_mul_fiber_decode s (U := U) (fun i _ ↦ hU i) (H.submatrix id ports) ψ)
  exact mass_mul_embedded (Equiv.piEquivPiSubtypeProd s (fun _ ↦ Fin q)) ports H (decode U ψ)

end Embedding

end SpectralSoundness.State

end
