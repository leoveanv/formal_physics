/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Checks
public import SpectralSoundness.Physical.ColorSupport
public import SpectralSoundness.Reduction.PacketExpressions

/-!
# Exact entry expressions for one physical color check

A label sector determines the first available roles and the payload permutation
for each retained row-copy. The only input coefficients in the expressions are
entries of the original projectors, addressed by occurrence and ordered qubit words.
Illegal sectors reject outright, while a short port contributes no rejection.

* `colorRowAction` selects recovery or a skip using labels alone.
* `vertexRejectTemplate` contracts passes on the full payload and returns to the
  site basis. `eval_vertexRejectTemplate` identifies this table with the physical
  vertex reject by restoring the omitted identity passes.
* `colorCheckTemplate` uses the singleton support of the priced check.
  `within_colorCheckTemplate` gives one width and error bound in G and B alone,
  using at most B³ row-copies and no arithmetic between different labels.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Reduction

/-- Each role has B slots with B payload symbols apiece, each with B possible values. -/
def colorPayloadDimension (G B : ℕ) : ℕ := B ^ ((2 * G - 1) * (B * B))

/-- Maximize the two scalar costs over all allowed local list lengths, including zero.
The number of global occurrences and their literal representations play no role. -/
def colorEntryBound (G B : ℕ) : EntryBound :=
  let cost := EntryBound.readout.reject (colorPayloadDimension G B)
  let sizes := Finset.range (B ^ 3 + 1)
  ⟨sizes.sup fun n ↦ (cost n).width, sizes.sup fun n ↦ (cost n).budget⟩

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (hG : 2 ≤ G) (w : Fin N) (c : Fin g)

/-- Enumerate payload words by role, mixed-radix site slot and register within a packet.
This is the intermediate basis for multiplying the pass matrices in a label block. -/
def colorPayloadBasis : Fin (colorPayloadDimension G B) ≃ p.Payload w :=
  let slots := (Packets.siteSlotsEquiv p.count p.colSum w).prodCongr p.index
  let addr := ((Equiv.refl (Fin (2 * G - 1))).prodCongr
    (slots.trans finProdFinEquiv)).trans finProdFinEquiv
  ((addr.arrowCongr p.index).trans finFunctionFinEquiv).symm

variable [Field F] [Fintype F] [DecidableEq F]

/-- Retained rows need no further color test. Activation is checked on all ports,
and the physical payload addresses keep the same seed throughout the row. -/
noncomputable def colorRowAction (l : p.Labels w) (q : p.ColorRow w c × F × F) :
    RowAction (fun i ↦ (p.row i).arity) (p.Payload w) :=
  letI : Fintype (p.Address w) := inferInstance
  letI : DecidableEq (p.Address w) := inferInstance
  if hl : p.Legal w l then
    if ha : p.vertex_active w l hl q.1 q.2 then
      .active q.1.val p.qubit.arrowCongrRight
        (Packets.payloadRecovery p.slope hG (p.vertexRoles w l hl q.1 q.2)
          (p.card_vertexRoles w l hl q.1 q.2 ha) (p.vertexAddress w l hl q.1 q.2))
    else .inactive
  else .inactive

/-- The selected permutation pulls the invalid-rejecting row test back to the
actual payload, with zero rejection whenever the row-copy was skipped. -/
theorem denote_colorRowAction (l : p.Labels w) (q : p.ColorRow w c × F × F) :
    (p.colorRowAction hG w c l q).denote (fun i ↦ (p.row i).reject) =
      p.rowCopyReject hG w c l (q.1.val, q.2) := by
  simp only [colorRowAction, rowCopyReject, ite_eq_left q.1.property.1]
  split_ifs <;> rfl

variable [Fintype I]

/-- Compile all local row-copies in every sector, then undo the separation of labels
and payloads. The order pairs prefiltered occurrences with all field seeds. -/
noncomputable def vertexRejectTemplate :
    MatrixTemplate (RowAddress fun i ↦ (p.row i).arity) (Fin p.dimension) :=
  (MatrixTemplate.colorReject (p.colorPayloadBasis w) (p.colorRowAction hG w c)
    (p.badLabels w) Finset.univ.toList).pullback (p.vertexBasis w)

/-- Substitution gives the original vertex operator on all site symbols, with no
assumption that a packet word is legal or encodes any logical state. -/
theorem eval_vertexRejectTemplate (hp : p.Proper) :
    (p.vertexRejectTemplate hG w c).eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      p.vertexReject hG w c := by
  rw [vertexRejectTemplate, MatrixTemplate.eval_pullback, MatrixTemplate.eval_colorReject,
    vertexReject]
  simp_rw [denote_colorRowAction]
  rw [p.controlledReject_colorRows hG w c hp]

/-- The actual number of factors selects one of the lengths in the uniform bound. -/
theorem within_vertexRejectTemplate (hp : p.Proper) :
    (p.vertexRejectTemplate hG w c).Within (colorEntryBound G B) := by
  have h := (MatrixTemplate.within_colorReject (p.colorPayloadBasis w)
    (p.colorRowAction hG w c) (p.badLabels w) Finset.univ.toList).pullback (p.vertexBasis w)
  rw [Finset.length_toList, Finset.card_univ] at h
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le (p.card_colorRowCopies_le w c hp))
  let cost := EntryBound.readout.reject (colorPayloadDimension G B)
  intro x y
  exact ⟨(h x y).1.trans (Finset.le_sup (f := fun n ↦ (cost n).width) hm),
    (h x y).2.trans (Finset.le_sup (f := fun n ↦ (cost n).budget) hm)⟩

/-- Express the full vertex table on the one-site support used by the local check. -/
noncomputable def colorCheckTemplate :
    MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (↥({w} : Finset (Fin N)) → Fin p.dimension) :=
  (p.vertexRejectTemplate hG w c).pullback (singletonBasis w p.dimension)

/-- The resulting expression denotes the priced color check, in its declared port basis. -/
theorem eval_colorCheckTemplate (hp : p.Proper) :
    (p.colorCheckTemplate hG w c).eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      p.colorCheck hG w c := by
  rw [colorCheckTemplate, MatrixTemplate.eval_pullback, p.eval_vertexRejectTemplate hG w c hp,
    colorCheck]

/-- The final basis lookup introduces no arithmetic and preserves the same local bound. -/
theorem within_colorCheckTemplate (hp : p.Proper) :
    (p.colorCheckTemplate hG w c).Within (colorEntryBound G B) :=
  (p.within_vertexRejectTemplate hG w c hp).pullback (singletonBasis w p.dimension)

end SpectralSoundness.Physical.Plan

end
