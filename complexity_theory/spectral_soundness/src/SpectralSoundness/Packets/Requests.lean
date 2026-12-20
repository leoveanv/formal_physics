/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Roles
public import Mathlib.Data.Fintype.Inv
public import Mathlib.Data.Set.Disjoint

/-!
# Resolving affine requests to physical payloads

In a legal label sector each role has its own finite set of slots. Slot identifiers
retain their original order and need not be consecutive. Distinct labels make the
matching slot unique, so finding it needs neither an ordering of the field nor a
default address for absent labels.

* `LabeledSlots` describes one role and `slotLabels` forgets positions.
* `chosenSlot` finds the unique packet for each selected role by finite search.
* `chosenPayload` embeds those roles into the physical register addresses.
* `disjoint_range_chosenPayload` separates copies even if they request the same packet:
  equality of addresses would also identify the payload index within it.
-/

public section

namespace SpectralSoundness.Packets

/-- The slots in a single wire-role block and their distinct packet labels. The finite
domain allows different blocks, including empty blocks, in a common address type. -/
structure LabeledSlots (I F : Type*) where
  /-- Physical slot identifiers present in this block. -/
  slots : Finset I
  /-- Labels are specified only at positions in the block. -/
  label : slots ↪ F

variable {I F J : Type*}

/-- A block occupying every slot of a finite index type, without renumbering. -/
@[expose] def LabeledSlots.ofEmbedding [Fintype I] (label : I ↪ F) : LabeledSlots I F :=
  ⟨Finset.univ, (Function.Embedding.subtype _).trans label⟩

/-- The sets seen by the role selector, with no information about packet placement. -/
@[expose] def slotLabels (s : J → LabeledSlots I F) (j : J) : Finset F :=
  (s j).slots.attach.map (s j).label

/-- In a legal sector each surviving slot contributes one label to the erasure count. -/
theorem card_slotLabels (s : J → LabeledSlots I F) (j : J) :
    (slotLabels s j).card = (s j).slots.card := by
  rw [slotLabels, Finset.card_map, Finset.card_attach]

variable [Field F] [DecidableEq F] {G : ℕ} (z : Fin (2 * G - 1) ↪ F)
    (s : Fin (2 * G - 1) → LabeledSlots I F) (p : F × F)

/-- Selection proves existence of a matching slot; label legality supplies uniqueness. -/
theorem existsUnique_chosenSlot (j : firstRoles z (slotLabels s) p) :
    ∃! i : (s j).slots, (s j).label i = requestedLabel z p j := by
  have hj := (mem_availableRoles ..).mp (firstRoles_subset z (slotLabels s) p j.property)
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hj
  exact ⟨i, hi, fun k hk ↦ (s j).label.injective (hk.trans hi.symm)⟩

/-- Locate a selected request by searching just its own block. The domain precludes
trying to read an absent role, including in sectors below threshold. -/
@[expose] def chosenSlot (j : firstRoles z (slotLabels s) p) : (s j).slots :=
  Fintype.choose (fun i ↦ (s j).label i = requestedLabel z p j) (existsUnique_chosenSlot z s p j)

/-- The selected slot carries precisely the seed's requested packet. -/
theorem label_chosenSlot (j : firstRoles z (slotLabels s) p) :
    (s j).label (chosenSlot z s p j) = requestedLabel z p j :=
  Fintype.choose_spec _ (existsUnique_chosenSlot z s p j)

/-- A designated placement of the requested label forces the test to read that slot. -/
theorem chosenSlot_eq_iff (j : firstRoles z (slotLabels s) p) (i : (s j).slots) :
    chosenSlot z s p j = i ↔ (s j).label i = requestedLabel z p j := by
  rw [← label_chosenSlot z s p j, (s j).label.injective.eq_iff, eq_comm]

/-- Address the selected shares by role, physical slot and payload index, in that order. -/
@[expose] def chosenPayload :
    ↥(firstRoles z (slotLabels s) p) ↪ Fin (2 * G - 1) × I × F where
  toFun j := (j, chosenSlot z s p j, p.2)
  inj' _ _ h := Subtype.ext (congrArg Prod.fst h)

/-- The address retains the original role and reads register b of the matching slot. -/
theorem chosenPayload_apply (j : firstRoles z (slotLabels s) p) :
    chosenPayload z s p j = (j.val, (chosenSlot z s p j).val, p.2) :=
  rfl

/-- Different seeds never touch a common payload. This already holds for partial
selections, hence in particular for every pair of activated copies. -/
theorem disjoint_range_chosenPayload {p q : F × F} (hpq : p ≠ q) :
    Disjoint (Set.range (chosenPayload z s p)) (Set.range (chosenPayload z s q)) := by
  rw [Set.disjoint_range_iff]
  rintro ⟨j, hj⟩ ⟨k, hk⟩ h
  have hjk : j = k := congrArg Prod.fst h
  subst k
  -- In the same role equality of physical slots identifies the requested labels.
  have hi : chosenSlot z s p ⟨j, hj⟩ = chosenSlot z s q ⟨j, hk⟩ :=
    Subtype.ext (congrArg (fun x ↦ x.2.1) h)
  apply hpq
  apply seed_eq_of_requestedLabel_eq z j (congrArg (fun x ↦ x.2.2) h)
  exact ((chosenSlot_eq_iff z s p ⟨j, hj⟩ _).mp hi).symm.trans
    (label_chosenSlot z s q ⟨j, hk⟩)

end SpectralSoundness.Packets

end
