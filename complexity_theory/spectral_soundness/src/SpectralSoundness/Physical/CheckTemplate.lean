/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.ColorTemplate
public import SpectralSoundness.Physical.SymmetryTemplate

/-!
# Entry expressions for the supported packet checks

The tag of a sampling outcome selects either a rational symmetry table or a
controlled color test. Both tables use the same address type: a retained row
and two words on its original qubit ports. The symmetry table reads no addresses.

* `checkTemplate` works on the actual set of sites, so a loop has one endpoint.
  `eval_checkTemplate` identifies its substitution with the local reject projector.
* `checkEntryBound` takes the larger of the two width and error estimates separately.
* `repeatedCheckTemplate` first numbers the ports in ascending order, then takes
  the aligned rejection across copies. Only this last step adds arithmetic.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Reduction Walk

/-- A common arithmetic bound for both tags, before repeating the block. -/
def checkEntryBound (G B : ℕ) : EntryBound :=
  let c := colorEntryBound G B
  let s := symmetryEntryBound G B
  ⟨max c.width s.width, max c.budget s.budget⟩

variable {N G B g : ℕ} {F I : Type} {Q : Matrix (Fin N) (Fin N) ℝ}
  [Field F] [Fintype F] [DecidableEq F] [Fintype I]
  (p : Plan N G B g F I) (hG : 2 ≤ G) (hp : p.Proper) (r : PacketRow Q (g + 1))

/-- The vertex tag zero and all supported pairs use symmetry. A successor tag
tests its entire color in one label-controlled matrix. -/
noncomputable def checkTemplate :
    MatrixTemplate (RowAddress fun i ↦ (p.row i).arity) (↥(rowSites r) → Fin p.dimension) :=
  match r with
  | .inl (w, c) =>
    Fin.cases (motive := fun _ ↦ MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (↥({w} : Finset (Fin N)) → Fin p.dimension))
      (p.symmetryTemplate {w}) (fun a ↦ p.colorCheckTemplate hG w a) c
  | .inr a => p.symmetryTemplate {a.1.1, a.1.2}

/-- Exact substitution uses only the input projectors of the same plan. -/
theorem eval_checkTemplate :
    (p.checkTemplate hG r).eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      (p.localCheck hG hp r).val := by
  rcases r with ⟨w, c⟩ | a
  · cases c using Fin.cases with
    | zero => exact p.eval_symmetryTemplate {w} _
    | succ c => exact p.eval_colorCheckTemplate hG w c hp
  · exact p.eval_symmetryTemplate {a.1.1, a.1.2} _

-- The same support bound works for a singleton, an off-diagonal pair and a loop.
omit [Field F] [Fintype I] in
private theorem within_symmetryCheck :
    (p.symmetryTemplate (α := RowAddress fun i ↦ (p.row i).arity) (rowSites r)).Within
      (checkEntryBound G B) := by
  intro x y
  have h := p.within_symmetryTemplate (α := RowAddress fun i ↦ (p.row i).arity)
    (rowSites r) (card_rowSites_le r) x y
  exact ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩

include hp in
/-- Proper coloring bounds the number of row-copy factors in the only branch
where the template can read any literals. -/
theorem within_checkTemplate :
    (p.checkTemplate hG r).Within (checkEntryBound G B) := by
  rcases r with ⟨w, c⟩ | a
  · cases c using Fin.cases with
    | zero => exact p.within_symmetryCheck (Q := Q) (.inl (w, 0))
    | succ c =>
      intro x y
      have h := p.within_colorCheckTemplate hG w c hp x y
      exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _)⟩
  · exact p.within_symmetryCheck (.inr a)

/-- Read each numbered port at its actual site, then repeat this same row and
group the copies at each port. No dummy coordinate is added for unary rows. -/
noncomputable def repeatedCheckTemplate (t : ℕ) :
    MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (Fin (rowSites r).card → Fin (p.dimension ^ t)) :=
  let basis := ((rowSites r).orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl (Fin p.dimension))
  ((p.checkTemplate hG r).pullback basis).repeated t

/-- The two index changes are exactly those used by the ensemble and by the
aligned repetition operator, on both matrix axes. -/
theorem eval_repeatedCheckTemplate (t : ℕ) :
    (p.repeatedCheckTemplate hG r t).eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      Repetition.repeated t (portProjector r (p.localCheck hG hp r)).val := by
  rw [repeatedCheckTemplate, MatrixTemplate.eval_repeated, MatrixTemplate.eval_pullback,
    p.eval_checkTemplate hG hp r]
  rfl

include hp in
/-- The port numbering costs no arithmetic, and each aligned copy has the
same one-block bound even if all its addresses are reused. -/
theorem within_repeatedCheckTemplate (t : ℕ) :
    (p.repeatedCheckTemplate hG r t).Within ((checkEntryBound G B).repeated t) :=
  ((p.within_checkTemplate hG hp r).pullback
    (((rowSites r).orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl (Fin p.dimension)))).repeated t

end SpectralSoundness.Physical.Plan

end
