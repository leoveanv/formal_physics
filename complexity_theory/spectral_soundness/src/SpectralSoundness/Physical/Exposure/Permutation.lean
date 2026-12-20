/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure

/-!
# Whole-packet permutations controlled by the label sector

The exposure argument may exchange different slots in different sectors. This remains
a permutation because the exchange itself preserves the measured label sets. The
occupants travel with their payloads. On injective label sectors the sorted table is fixed.

* `permuteCloud` implements a separate permutation for each role of the kept component.
* `permuteSuccess` performs the corresponding change of reference coordinates.
* `successBasis_permuteCloud` leaves the decoded qubit unchanged and transports only
  the reference. On collisions it transports the entire auxiliary word instead.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    (keep : Fin N → Finset (Fin N)) (x : Fin N)

/-- Permutations can inspect all label sets of this wire, but cannot inspect a
placement or a payload. This permits exchanges indexed by the first available roles. -/
abbrev SlotAction :=
  (Fin (2 * G - 1) → Finset F) → Fin (2 * G - 1) → Equiv.Perm (p.componentSlots keep x)

variable [DecidableEq F] (σ : p.SlotAction keep x)

/-- Extend the selected permutation by identity on all discarded slots. -/
noncomputable def moveCloud (c : p.Cloud x) : p.Cloud x :=
  fun j ↦ c j ∘ (σ (p.componentLabels keep x c) j).viaEmbedding (p.componentInclusion keep x)

-- The labels and the payload registers always undergo the same change of address.
private theorem moveCloud_apply (c : p.Cloud x) (j : Fin (2 * G - 1))
    (s : p.componentSlots keep x) :
    p.moveCloud keep x σ c j s = c j (σ (p.componentLabels keep x c) j s) :=
  congrArg (c j) (Equiv.Perm.viaEmbedding_apply _ (p.componentInclusion keep x) s)

-- The control data survive, even when some labels occur more than once.
private theorem componentLabels_moveCloud (c : p.Cloud x) :
    p.componentLabels keep x (p.moveCloud keep x σ c) = p.componentLabels keep x c := by
  funext j
  ext a
  simp only [componentLabels, componentPlacement, Finset.mem_image, Finset.mem_univ, true_and,
    moveCloud_apply]
  exact ((σ (p.componentLabels keep x c) j).surjective.exists
    (p := fun s ↦ (c j s).1 = a)).symm

/-- Inverting each slot permutation in the unchanged sector undoes the entire move. -/
theorem moveCloud_leftInverse :
    Function.LeftInverse (p.moveCloud keep x fun l j ↦ (σ l j).symm)
      (p.moveCloud keep x σ) := by
  intro c
  funext j s
  change p.moveCloud keep x σ c j
    ((Equiv.Perm.viaEmbedding (σ (p.componentLabels keep x (p.moveCloud keep x σ c)) j).symm
      (p.componentInclusion keep x)) s) = _
  rw [componentLabels_moveCloud]
  exact congrArg (c j) (((σ (p.componentLabels keep x c) j).viaEmbedding
    (p.componentInclusion keep x)).apply_symm_apply s)

/-- Pull whole packets back along the sector's slot permutations, without touching
the packets at excluded sites. -/
noncomputable def permuteCloud : Equiv.Perm (p.Cloud x) where
  toFun := p.moveCloud keep x σ
  invFun := p.moveCloud keep x fun l j ↦ (σ l j).symm
  left_inv := p.moveCloud_leftInverse keep x σ
  right_inv := p.moveCloud_leftInverse keep x fun l j ↦ (σ l j).symm

/-- On the surviving component, the extended permutation reads the specified slot. -/
theorem permuteCloud_apply (c : p.Cloud x) (j : Fin (2 * G - 1))
    (s : p.componentSlots keep x) :
    p.permuteCloud keep x σ c j s = c j (σ (p.componentLabels keep x c) j s) :=
  p.moveCloud_apply keep x σ c j s

/-- An idle wire requires no symmetry hypothesis on its input. -/
theorem permuteCloud_refl (c : p.Cloud x) :
    p.permuteCloud keep x (fun _ _ ↦ Equiv.refl _) c = c := by
  funext j s
  exact congrArg (c j) (congrArg (fun e : Equiv.Perm _ ↦ e s)
    (map_one (Equiv.Perm.viaEmbeddingHom (p.componentInclusion keep x))))

/-- In particular, availability and the choice of roles cannot see the permutation. -/
theorem componentLabels_permuteCloud (c : p.Cloud x) :
    p.componentLabels keep x (p.permuteCloud keep x σ c) = p.componentLabels keep x c :=
  p.componentLabels_moveCloud keep x σ c

-- Placement is the only changing part of the record in a legal sector.
private theorem placement_permuteCloud (c : p.Cloud x) :
    p.componentPlacement keep x (p.permuteCloud keep x σ c) =
      fun j ↦ p.componentPlacement keep x c j ∘ σ (p.componentLabels keep x c) j :=
  funext fun j ↦ funext fun s ↦ congrArg Prod.fst (p.permuteCloud_apply keep x σ c j s)

-- Slot permutations neither create nor remove collisions.
private theorem injective_permuteCloud (c : p.Cloud x) :
    (∀ j, Function.Injective (p.componentPlacement keep x (p.permuteCloud keep x σ c) j)) ↔
      ∀ j, Function.Injective (p.componentPlacement keep x c j) := by
  rw [placement_permuteCloud]
  refine ⟨fun h j ↦ ?_, fun h j ↦ (h j).comp (Equiv.injective _)⟩
  let e := σ (p.componentLabels keep x c) j
  simpa only [e, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] using
    (h j).comp e.symm.injective

-- The unselected packets remain a coherent part of the original reference.
private theorem spectators_permuteCloud (c : p.Cloud x) :
    p.spectators keep x (p.permuteCloud keep x σ c) = p.spectators keep x c := by
  funext j s
  refine congrArg (c j) (Equiv.Perm.viaEmbedding_apply_of_notMem
    (σ (p.componentLabels keep x c) j) (p.componentInclusion keep x) s.val ?_)
  rintro ⟨t, ht⟩
  change t.val = s.val at ht
  exact s.property (ht ▸ t.property)

/-- At every occupied label the same packet supplies all entries of the sorted table;
at an absent label both tables have the same zero padding. -/
theorem sortedPayload_permuteCloud [Zero F] (c : p.Cloud x)
    (hc : ∀ j, Function.Injective (p.componentPlacement keep x c j)) :
    p.sortedPayload keep x (p.permuteCloud keep x σ c) = p.sortedPayload keep x c := by
  have hd := (p.injective_permuteCloud keep x σ c).mpr hc
  funext t
  obtain ⟨j, a, b⟩ := t
  by_cases ha : a ∈ p.componentLabels keep x (p.permuteCloud keep x σ c) j
  · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    rw [p.sortedPayload_apply keep x _ j (hd j), permuteCloud_apply]
    simp only [placement_permuteCloud, Function.comp_apply, p.sortedPayload_apply keep x _ j (hc j)]
  · have hn := ha
    rw [componentLabels_permuteCloud] at hn
    simp only [componentLabels, Finset.mem_image, Finset.mem_univ, true_and] at ha hn
    unfold sortedPayload
    rw [Function.extend_apply' _ _ _ ha, Function.extend_apply' _ _ _ hn]

/-- On the right summand, permute just the placement within the recorded sector. -/
noncomputable def moveRecord : p.SuccessReference keep x → p.SuccessReference keep x
  | .inl c => .inl (p.permuteCloud keep x σ c)
  | .inr (l, u, r) => .inr (l, (fun j ↦ u j ∘ σ l j), r)

/-- The left summand also needs an inverse, since unobserved wires may have collisions. -/
theorem moveRecord_leftInverse :
    Function.LeftInverse (p.moveRecord keep x fun l j ↦ (σ l j).symm)
      (p.moveRecord keep x σ) := by
  rintro (c | ⟨l, u, r⟩)
  · exact congrArg Sum.inl ((p.permuteCloud keep x σ).symm_apply_apply c)
  · simp only [moveRecord, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

/-- The record reindexing retains both the spectators and the readout garbage. -/
noncomputable def permuteSuccess : Equiv.Perm (p.SuccessReference keep x) where
  toFun := p.moveRecord keep x σ
  invFun := p.moveRecord keep x fun l j ↦ (σ l j).symm
  left_inv := p.moveRecord_leftInverse keep x σ
  right_inv := p.moveRecord_leftInverse keep x fun l j ↦ (σ l j).symm

/-- Changing only whole-packet positions never changes the logical symbol. The reference
records the new placement, so this is a basis identity before any partial trace. -/
theorem successBasis_permuteCloud [Field F] (hG : 2 ≤ G) (seed : F × F) (c : p.Cloud x) :
    p.successBasis keep x hG seed (p.permuteCloud keep x σ c) =
      Prod.map id (p.permuteSuccess keep x σ) (p.successBasis keep x hG seed c) := by
  by_cases hc : ∀ j, Function.Injective (p.componentPlacement keep x c j)
  · have hd := (p.injective_permuteCloud keep x σ c).mpr hc
    rw [p.successBasis_apply keep x hG seed _ hd, p.successBasis_apply keep x hG seed c hc]
    simp only [componentLabels_permuteCloud, sortedPayload_permuteCloud _ _ _ _ _ hc,
      placement_permuteCloud, spectators_permuteCloud]
    rfl
  · simp only [successBasis, Function.Embedding.coeFn_mk, injective_permuteCloud, ite_eq_right hc]
    rfl

end SpectralSoundness.Physical.Plan

end
