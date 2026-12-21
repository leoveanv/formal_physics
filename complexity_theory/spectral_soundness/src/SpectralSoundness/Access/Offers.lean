/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Rule

/-!
# Physical offers in fixed coordinates

The row mask marks exactly the offsets belonging to each port's source.
Changing coordinates therefore preserves the labels seen by the role selector,
even for a port with too few offers to activate the row.

* `roles_eq` identifies the ordered selection from the plan with the mask rule.
* `position_spec` identifies each selected register by its role, the unique
  matching offset in the source block and the second seed coordinate.
-/

public section

namespace SpectralSoundness.Access

open Physical Packets

variable {N G B g m : ℕ} {F : Type}

-- The source tag survives the round trip through the column numbering.
private theorem rowMask_offset_iff (p : Plan N G B g F (Fin m)) (w : Fin N) (i : Fin m)
    (a : Fin (p.row i).arity) (s : SiteSlots p.count w) :
    rowMask p w i a (offset p w s) = true ↔ s.1 = (p.row i).ports a := by
  rw [rowMask, decide_eq_true_eq, owner, Equiv.symm_apply_apply]

variable [Field F] [DecidableEq F]
    (p : Plan N G B g F (Fin m)) (w : Fin N) (l : Labels G B F)
    (hl : p.Legal w (labelsAt p w l)) (i : Fin m) (seed : F × F)

/-- The mask and the physical selector take the same first roles at every port. -/
theorem roles_eq :
    p.vertexRoles w (labelsAt p w l) hl i seed =
      maskRoles p.slope (rowMask p w i) l seed := by
  funext a
  unfold Plan.vertexRoles rowRoles maskRoles
  rw [Function.comp_apply]
  refine congrArg (fun t ↦ firstRoles p.slope t seed) ?_
  funext j
  ext y
  rw [Plan.mem_slotLabels_labeledSlots]
  simp only [offers, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  apply (offset p w).exists_congr
  intro s
  rw [rowMask_offset_iff]
  rfl

/-- For every selected role the actual address reads precisely the unique matching
packet of the port, at the register specified by the seed. -/
theorem position_spec :
    correctPositions p.slope (rowMask p w i) l seed
      (p.vertexRoles w (labelsAt p w l) hl i seed)
      ((p.vertexAddress w (labelsAt p w l) hl i seed).trans (address p w).toEmbedding) := by
  intro a j
  let s := (p.vertexAddress w (labelsAt p w l) hl i seed ⟨a, j⟩).2.1
  refine ⟨offset p w s, ?_, ?_⟩
  · rw [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Plan.vertexAddress_apply]
    rfl
  intro c
  obtain ⟨t, rfl⟩ := (offset p w).surjective c
  rw [Equiv.apply_eq_iff_eq, rowMask_offset_iff]
  constructor
  · intro ht
    rw [ht]
    exact ⟨congrArg Prod.fst (p.retag_vertexAddress w _ hl i seed ⟨a, j⟩),
      p.label_vertexAddress w _ hl i seed a j⟩
  · rintro ⟨hport, hlabel⟩
    -- Only within this source and role does legality make a label unique.
    have ht := (p.mem_sourceSlots w ((p.row i).ports a) t).mpr hport
    have heq := (chosenSlot_eq_iff p.slope (p.labeledSlots w _ hl ((p.row i).ports a))
      seed j ⟨t, ht⟩).mpr hlabel
    exact congrArg Subtype.val heq.symm

end SpectralSoundness.Access

end
