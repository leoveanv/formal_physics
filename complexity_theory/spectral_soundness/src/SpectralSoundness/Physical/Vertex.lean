/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Activated
public import SpectralSoundness.State.Controlled

/-!
# One physical color projector at a vertex

The check is diagonal in packet labels but need not be diagonal in payloads.
A repeated label within a source-role block causes outright rejection. On each
legal sector we complement the product of active passes. Proper coloring and
distinct copy addresses give disjoint payloads. The physical alphabet stays
fixed: separating labels and payloads is only a basis permutation.

* `vertexReject` is the single matrix on the full site alphabet.
* `vertexReject_mul_eq_zero_iff` describes its kernel with an arbitrary reference.
* `mass_activatedReject_mul_le_vertexReject` charges a specific test within a sector.
* `sum_mass_le_vertexReject` sums such charges on an event, permitting any projector
  in illegal sectors. No sector probability is divided out.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I : Type} {R : Type*}

section Slices

variable (p : Plan N G B g F I) (w : Fin N)

/-- Restrict site amplitudes to a label sector, retaining the entire payload and reference. -/
def vertexSlice (ψ : Matrix (Fin p.dimension) R ℂ) (l : p.Labels w) :
    Matrix (p.Payload w) R ℂ :=
  labelSlice (ψ.submatrix (p.vertexBasis w).symm id) l

/-- A slice reads precisely the amplitudes with its label array, with no normalization. -/
theorem vertexSlice_apply (ψ : Matrix (Fin p.dimension) R ℂ) (l : p.Labels w)
    (x : p.Payload w) (r : R) :
    p.vertexSlice w ψ l x r = ψ ((p.vertexBasis w).symm (l, x)) r := rfl

/-- All input amplitudes are accounted for, even on illegal labels. -/
theorem eq_zero_iff_vertexSlice_eq_zero (ψ : Matrix (Fin p.dimension) R ℂ) :
    ψ = 0 ↔ ∀ l, p.vertexSlice w ψ l = 0 := by
  unfold vertexSlice
  rw [← eq_zero_iff_labelSlice_eq_zero]
  exact (Matrix.submatrix_injective (p.vertexBasis w).symm.surjective
    Function.surjective_id).eq_iff.symm

/-- Sector masses partition the original state without rescaling any branch. -/
theorem sum_mass_vertexSlice [Fintype F] [DecidableEq F] [Fintype R]
    (ψ : Matrix (Fin p.dimension) R ℂ) : ∑ l, mass (p.vertexSlice w ψ l) = mass ψ := by
  unfold vertexSlice
  rw [sum_mass_labelSlice]
  exact (p.vertexBasis w).symm.sum_comp (fun v ↦ ∑ r, ‖ψ v r‖ ^ 2)

end Slices

variable [Field F] [Fintype F] [DecidableEq F] [Fintype I]
    (p : Plan N G B g F I) (hG : 2 ≤ G) (w : Fin N) (c : Fin g)

/-- Reject duplicates within each block or any activated failure of this color.
This is one operator, not a random choice of a row or seed. -/
noncomputable def vertexReject : Matrix (Fin p.dimension) (Fin p.dimension) ℂ :=
  (controlledReject (p.rowCopyReject hG w c) (p.badLabels w)).submatrix
    (p.vertexBasis w) (p.vertexBasis w)

/-- Matrix entries never mix labels. The illegal block is the identity on the payload. -/
theorem vertexReject_apply (l k : p.Labels w) (x y : p.Payload w) :
    p.vertexReject hG w c ((p.vertexBasis w).symm (l, x)) ((p.vertexBasis w).symm (k, y)) =
      if l = k then
        (if p.badLabels w l then 1 else simultaneousReject (p.rowCopyReject hG w c l)) x y
      else 0 := by
  rw [vertexReject, Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    controlledReject_apply]

/-- Self-adjointness and idempotence hold on the whole site, including malformed words.
Only rows of the same color need to be separated by the plan. -/
theorem isOrthogonalProjector_vertexReject (hp : p.Proper) :
    IsOrthogonalProjector (p.vertexReject hG w c) := by
  have hs := isStarProjection_controlledReject (P := p.rowCopyReject hG w c)
    (bad := p.badLabels w) (fun l _ ↦ p.isStarProjection_rowCopyReject hG w c l)
    (fun l _ ↦ p.commute_rowCopyReject hG w c l hp)
  have he := (isOrthogonalProjector_iff_isStarProjection _).mpr hs
  unfold vertexReject
  refine ⟨he.1.submatrix _, ?_⟩
  rw [Matrix.submatrix_mul_equiv, he.2]

-- Moving the site permutation to the amplitudes changes neither the reference nor
-- the payload operation. This identity works before any projectivity argument.
private theorem unpack_vertexReject_mul (ψ : Matrix (Fin p.dimension) R ℂ) :
    (p.vertexReject hG w c * ψ).submatrix (p.vertexBasis w).symm id =
      controlledReject (p.rowCopyReject hG w c) (p.badLabels w) *
        ψ.submatrix (p.vertexBasis w).symm id := by
  unfold vertexReject
  rw [← Matrix.submatrix_mul_equiv _ _ _ (p.vertexBasis w).symm id,
    Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]

/-- The rejected amplitude at a fixed label is the simultaneous rejection there,
or the whole original slice if any source-role block has a duplicate. -/
theorem vertexSlice_vertexReject_mul (ψ : Matrix (Fin p.dimension) R ℂ) (l : p.Labels w) :
    p.vertexSlice w (p.vertexReject hG w c * ψ) l =
      if p.Legal w l then simultaneousReject (p.rowCopyReject hG w c l) * p.vertexSlice w ψ l
      else p.vertexSlice w ψ l := by
  unfold vertexSlice
  rw [unpack_vertexReject_mul, labelSlice_controlledReject_mul]
  simp only [badLabels, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]

/-- An empty color still rejects illegal labels but never rejects a legal sector.
This includes the case of an empty occurrence type. -/
theorem vertexSlice_vertexReject_mul_of_empty (hc : ∀ i, p.color i ≠ c)
    (ψ : Matrix (Fin p.dimension) R ℂ) (l : p.Labels w) :
    p.vertexSlice w (p.vertexReject hG w c * ψ) l =
      if p.Legal w l then 0 else p.vertexSlice w ψ l := by
  rw [vertexSlice_vertexReject_mul]
  split
  · apply simultaneousReject_mul_eq_zero_of_forall
    intro q
    rw [p.rowCopyReject_eq_zero_of_color_ne hG w c l q (hc q.1), Matrix.zero_mul]
  · rfl

/-- Perfect acceptance requires zero amplitude on illegal labels, and exactly the
original activated tests to pass on each legal slice. -/
theorem vertexReject_mul_eq_zero_iff (hp : p.Proper) (ψ : Matrix (Fin p.dimension) R ℂ) :
    p.vertexReject hG w c * ψ = 0 ↔
      ∀ l, if hl : p.Legal w l then
        ∀ (i : I) (seed : F × F), p.color i = c → ∀ ha : p.vertex_active w l hl i seed,
          p.activatedReject hG w l hl i seed ha * p.vertexSlice w ψ l = 0
      else p.vertexSlice w ψ l = 0 := by
  rw [p.eq_zero_iff_vertexSlice_eq_zero w]
  refine forall_congr' fun l ↦ ?_
  rw [vertexSlice_vertexReject_mul]
  by_cases hl : p.Legal w l
  · rw [ite_eq_left hl, dite_eq_left hl,
      simultaneousReject_mul_eq_zero_iff (p.isStarProjection_rowCopyReject hG w c l)
        (p.commute_rowCopyReject hG w c l hp), p.rowCopyReject_mul_eq_zero_iff hG w c l hl]
  · rw [ite_eq_right hl, dite_eq_right hl]

variable [Fintype R]

/-- Within a legal sector the physical rejection dominates every activated row-copy,
with coefficient one and no assumption on the payload or reference. -/
theorem mass_activatedReject_mul_le_vertexReject (hp : p.Proper)
    (ψ : Matrix (Fin p.dimension) R ℂ) (l : p.Labels w) (hl : p.Legal w l)
    (i : I) (seed : F × F) (hc : p.color i = c) (ha : p.vertex_active w l hl i seed) :
    mass (p.activatedReject hG w l hl i seed ha * p.vertexSlice w ψ l) ≤
      mass (p.vertexSlice w (p.vertexReject hG w c * ψ) l) := by
  rw [vertexSlice_vertexReject_mul, ite_eq_left hl,
    ← p.rowCopyReject_eq_activatedReject hG w c l hl i seed hc ha]
  exact mass_mul_le_simultaneousReject (i, seed)
    (p.isStarProjection_rowCopyReject hG w c l _) (p.commute_rowCopyReject hG w c l hp _) _

/-- A duplicate even outside the row forces full rejection, paying for any projector
on the slice regardless of its choice of roles. -/
theorem mass_mul_le_vertexReject_of_illegal (ψ : Matrix (Fin p.dimension) R ℂ)
    (l : p.Labels w) (hl : ¬p.Legal w l) {Q : Matrix (p.Payload w) (p.Payload w) ℂ}
    (hQ : IsStarProjection Q) :
    mass (Q * p.vertexSlice w ψ l) ≤ mass (p.vertexSlice w (p.vertexReject hG w c * ψ) l) := by
  rw [vertexSlice_vertexReject_mul, ite_eq_right hl]
  exact mass_project_le hQ _

/-- Charge one projector per selected label to the actual site check. On legal sectors
it must coincide with a row-copy; on illegal sectors its choice is unrestricted. -/
theorem sum_mass_le_vertexReject (hp : p.Proper) (s : Finset (p.Labels w))
    (Q : p.Labels w → Matrix (p.Payload w) (p.Payload w) ℂ)
    (hQ : ∀ l ∈ s, IsStarProjection (Q l))
    (ha : ∀ l ∈ s, p.Legal w l → ∃ q, p.rowCopyReject hG w c l q = Q l)
    (ψ : Matrix (Fin p.dimension) R ℂ) :
    ∑ l ∈ s, mass (Q l * p.vertexSlice w ψ l) ≤ mass (p.vertexReject hG w c * ψ) := by
  -- Transfer only the output cost to the split basis, leaving the input slices intact.
  rw [← p.sum_mass_vertexSlice w (p.vertexReject hG w c * ψ)]
  unfold vertexSlice
  rw [sum_mass_labelSlice, unpack_vertexReject_mul]
  refine sum_mass_le_controlledReject s Q hQ (fun l hl hb ↦
    ha l hl ((p.badLabels_eq_false_iff w l).mp hb)) ?_ _
  intro l hl hb
  obtain ⟨q, hq⟩ := ha l hl ((p.badLabels_eq_false_iff w l).mp hb)
  rw [← hq]
  exact p.commute_rowCopyReject hG w c l hp q

end SpectralSoundness.Physical.Plan

end
