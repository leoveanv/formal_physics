/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Simultaneous
import SpectralSoundness.Proofs.Reserve.Born

/-!
# Label-controlled rejection

The label is the first physical index. In a bad sector the check rejects outright. In a
legal sector it rejects the union of the active row failures, with inactive rows set to
zero. Distinct sectors need not have compatible tests because no block mixes their labels.

* `controlledReject_apply` and `labelSlice_controlledReject_mul` describe the matrix
  and its coherent action, respectively.
* `isStarProjection_controlledReject` and `controlledReject_mul_eq_zero_iff` reduce
  projectivity and perfect acceptance to properties of the legal blocks.
* `mass_controlledReject_mul` splits costs without normalizing any sector.
* `sum_mass_le_controlledReject` charges one selected test per label on any event,
  even if other labels at the vertex force outright rejection.
-/

public section

namespace SpectralSoundness.State

variable {L X J R : Type*}

/-- Fix one label but retain the entire payload and reference amplitude matrix. -/
@[expose] def labelSlice (ψ : Matrix (L × X) R ℂ) (l : L) : Matrix X R ℂ :=
  ψ.submatrix (Prod.mk l) id

/-- Slicing merely selects physical rows; it does not rescale their amplitudes. -/
theorem labelSlice_apply (ψ : Matrix (L × X) R ℂ) (l : L) (x : X) (r : R) :
    labelSlice ψ l x r = ψ (l, x) r := rfl

/-- Different labels cannot cancel when testing for an identically zero branch. -/
theorem eq_zero_iff_labelSlice_eq_zero (ψ : Matrix (L × X) R ℂ) :
    ψ = 0 ↔ ∀ l, labelSlice ψ l = 0 := by
  refine ⟨by rintro rfl l; rfl, fun h ↦ ?_⟩
  ext ⟨l, x⟩ r
  exact congrArg (fun M ↦ M x r) (h l)

/-- The slices partition all physical rows, including zero-weight sectors. -/
theorem sum_mass_labelSlice [Fintype L] [Fintype X] [Fintype R] (ψ : Matrix (L × X) R ℂ) :
    ∑ l, mass (labelSlice ψ l) = mass ψ := by
  unfold mass
  rw [Fintype.sum_prod_type]
  rfl

variable [DecidableEq L]

/-- Block-diagonal control with label before payload in the physical basis. -/
@[expose] def labelControlled (A : L → Matrix X X ℂ) : Matrix (L × X) (L × X) ℂ :=
  (Matrix.blockDiagonal A).submatrix (Equiv.prodComm L X) (Equiv.prodComm L X)

/-- A controlled operation has no transition between different labels. -/
theorem labelControlled_apply (A : L → Matrix X X ℂ) (l k : L) (x y : X) :
    labelControlled A (l, x) (k, y) = if l = k then A l x y else 0 := rfl

section Blocks

variable [Fintype L] [Fintype X]

/-- Both projector laws hold separately in each block. No compatibility across labels
is required. -/
theorem isStarProjection_labelControlled {A : L → Matrix X X ℂ}
    (hA : ∀ l, IsStarProjection (A l)) : IsStarProjection (labelControlled A) := by
  constructor
  · unfold IsIdempotentElem labelControlled
    rw [Matrix.submatrix_mul_equiv, ← Matrix.blockDiagonal_mul]
    simp only [fun l ↦ (hA l).isIdempotentElem.eq]
  · have hs : (Matrix.blockDiagonal A).IsHermitian :=
      Matrix.isHermitian_blockDiagonal_iff.mpr fun l ↦ (hA l).isSelfAdjoint
    exact hs.submatrix (Equiv.prodComm L X)

/-- Slicing after a controlled operation applies just the block at that label. -/
theorem labelSlice_labelControlled_mul (A : L → Matrix X X ℂ) (ψ : Matrix (L × X) R ℂ)
    (l : L) : labelSlice (labelControlled A * ψ) l = A l * labelSlice ψ l := by
  ext x r
  simp only [labelSlice_apply, Matrix.mul_apply, Fintype.sum_prod_type, labelControlled_apply,
    ite_mul, zero_mul, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]

end Blocks

variable [Fintype X] [DecidableEq X] [Fintype J]

/-- Bad labels reject with certainty. Otherwise every supplied row must pass. The caller
supplies zero for each inactive row. The row operators may depend on the whole label. -/
@[expose] noncomputable def controlledReject (P : L → J → Matrix X X ℂ) (bad : L → Bool) :
    Matrix (L × X) (L × X) ℂ :=
  labelControlled fun l ↦ if bad l then 1 else simultaneousReject (P l)

/-- Explicit entries of the check in label-payload coordinates. -/
theorem controlledReject_apply (P : L → J → Matrix X X ℂ) (bad : L → Bool)
    (l k : L) (x y : X) :
    controlledReject P bad (l, x) (k, y) =
      if l = k then (if bad l then 1 else simultaneousReject (P l)) x y else 0 := rfl

variable [Fintype L] {P : L → J → Matrix X X ℂ} {bad : L → Bool}

/-- Only legal labels require projective, mutually compatible row tests. -/
theorem isStarProjection_controlledReject
    (hP : ∀ l, bad l = false → ∀ j, IsStarProjection (P l j))
    (hc : ∀ l, bad l = false → ∀ i j, Commute (P l i) (P l j)) :
    IsStarProjection (controlledReject P bad) := by
  apply isStarProjection_labelControlled
  intro l
  cases h : bad l with
  | true => exact .one _
  | false => exact isStarProjection_simultaneousReject (hP l h) (hc l h)

/-- Illegal sectors are retained in full on the rejection branch; legal sectors undergo
one simultaneous test on the payload, with the reference untouched. -/
theorem labelSlice_controlledReject_mul (P : L → J → Matrix X X ℂ) (bad : L → Bool)
    (ψ : Matrix (L × X) R ℂ) (l : L) :
    labelSlice (controlledReject P bad * ψ) l =
      if bad l then labelSlice ψ l else simultaneousReject (P l) * labelSlice ψ l := by
  rw [controlledReject, labelSlice_labelControlled_mul]
  split
  · exact Matrix.one_mul _
  · rfl

/-- A completeness witness need only have legal support and pass the rows there. -/
theorem controlledReject_mul_eq_zero_of_forall {ψ : Matrix (L × X) R ℂ}
    (hψ : ∀ l, if bad l then labelSlice ψ l = 0 else ∀ j, P l j * labelSlice ψ l = 0) :
    controlledReject P bad * ψ = 0 := by
  apply (eq_zero_iff_labelSlice_eq_zero _).mpr
  intro l
  specialize hψ l
  rw [labelSlice_controlledReject_mul]
  split_ifs at hψ ⊢
  · exact hψ
  · exact simultaneousReject_mul_eq_zero_of_forall hψ

/-- Perfect acceptance is equivalent to zero bad amplitude and simultaneous membership
in the row kernels at every other label. -/
theorem controlledReject_mul_eq_zero_iff
    (hP : ∀ l, bad l = false → ∀ j, IsStarProjection (P l j))
    (hc : ∀ l, bad l = false → ∀ i j, Commute (P l i) (P l j)) (ψ : Matrix (L × X) R ℂ) :
    controlledReject P bad * ψ = 0 ↔
      ∀ l, if bad l then labelSlice ψ l = 0 else ∀ j, P l j * labelSlice ψ l = 0 := by
  refine ⟨fun h l ↦ ?_, controlledReject_mul_eq_zero_of_forall⟩
  have hl := (eq_zero_iff_labelSlice_eq_zero _).mp h l
  rw [labelSlice_controlledReject_mul] at hl
  cases hb : bad l with
  | true => simpa only [hb, ite_true] using hl
  | false =>
    simp only [hb, Bool.false_eq_true, ite_false] at hl
    exact (simultaneousReject_mul_eq_zero_iff (hP l hb) (hc l hb) _).mp hl

variable [Fintype R]

/-- Total cost is the sum of the subnormalized sector costs, without measuring payloads. -/
theorem mass_controlledReject_mul (P : L → J → Matrix X X ℂ) (bad : L → Bool)
    (ψ : Matrix (L × X) R ℂ) :
    mass (controlledReject P bad * ψ) = ∑ l, if bad l then mass (labelSlice ψ l)
      else mass (simultaneousReject (P l) * labelSlice ψ l) := by
  rw [← sum_mass_labelSlice]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [labelSlice_controlledReject_mul, apply_ite mass]

/-- Charge one test per selected sector. On legal sectors it must be an activated row
compatible with the others. On bad sectors even an unrelated projector is covered. -/
theorem sum_mass_le_controlledReject (s : Finset L) (Q : L → Matrix X X ℂ)
    (hQ : ∀ l ∈ s, IsStarProjection (Q l))
    (ha : ∀ l ∈ s, bad l = false → ∃ j, P l j = Q l)
    (hc : ∀ l ∈ s, bad l = false → ∀ i, Commute (Q l) (P l i)) (ψ : Matrix (L × X) R ℂ) :
    ∑ l ∈ s, mass (Q l * labelSlice ψ l) ≤ mass (controlledReject P bad * ψ) := by
  rw [← sum_mass_labelSlice]
  refine le_trans ?_ (Finset.sum_le_univ_sum_of_nonneg (s := s) fun _ ↦ Reserve.mass_nonneg _)
  refine Finset.sum_le_sum fun l hl ↦ ?_
  rw [labelSlice_controlledReject_mul]
  cases hb : bad l with
  | true => exact mass_project_le (hQ l hl) _
  | false =>
    obtain ⟨j, hj⟩ := ha l hl hb
    rw [← hj]
    exact mass_mul_le_simultaneousReject j (hj.symm ▸ hQ l hl) (hj.symm ▸ hc l hl hb) _

/-- In particular, the row index may be selected separately at each label of the event. -/
theorem sum_mass_row_le_controlledReject (s : Finset L) (row : L → J)
    (hP : ∀ l ∈ s, IsStarProjection (P l (row l)))
    (hc : ∀ l ∈ s, bad l = false → ∀ i, Commute (P l (row l)) (P l i))
    (ψ : Matrix (L × X) R ℂ) :
    ∑ l ∈ s, mass (P l (row l) * labelSlice ψ l) ≤ mass (controlledReject P bad * ψ) :=
  sum_mass_le_controlledReject s _ hP (fun l _ _ ↦ ⟨row l, rfl⟩) hc ψ

end SpectralSoundness.State

end
