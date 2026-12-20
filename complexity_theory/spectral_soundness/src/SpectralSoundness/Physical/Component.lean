/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.Packets.Honest

/-!
# Projecting a wire cloud and sorting the surviving packets

A wire can use any set of sites, even the empty set. In each role we project just
the slots at these sites, leaving packets elsewhere untouched. A placement gives the
slot-to-label map on the surviving slots. On a nonzero output it is injective, so each
role's payloads can be stored in label order, with zeros at absent labels.

* `componentAccept` is the product of the role tests on a single cloud.
* `componentAccept_apply_eq_zero` excludes every placement containing a collision.
* `componentAccept_apply_perm` gives equal amplitudes for all whole-packet placements.
* `sortedPayload_apply` identifies the payload at a surviving label. The placement,
  sorted payloads and spectators together distinguish all legal cloud words.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    (keep : Fin N → Finset (Fin N)) (x : Fin N)

/-- All offsets at a retained site survive, in each role of the source wire. -/
def componentSlots : Finset (CloudSlots p.count x) :=
  Finset.univ.filter fun s ↦ s.1 ∈ keep x

/-- Component membership sees the destination, not the offset within its block. -/
@[simp] theorem mem_componentSlots (s : CloudSlots p.count x) :
    s ∈ p.componentSlots keep x ↔ s.1 ∈ keep x := by
  simp only [componentSlots, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The selected slots keep their original physical addresses. -/
def componentInclusion : ↥(p.componentSlots keep x) ↪ CloudSlots p.count x :=
  Function.Embedding.subtype _

/-- Recording labels in slot order records the entire placement, not the payloads. -/
def componentPlacement (c : p.Cloud x) :
    Fin (2 * G - 1) → ↥(p.componentSlots keep x) → F :=
  fun j s ↦ (c j s).1

/-- Orthogonal spectators include the complete packets at unselected sites. -/
def spectators (c : p.Cloud x) :
    Fin (2 * G - 1) → {s // s ∉ p.componentSlots keep x} → F × (F → F) :=
  fun j s ↦ c j s

variable [DecidableEq F]

/-- The seed-independent measurement forgets positions and keeps one set per role. -/
def componentLabels (c : p.Cloud x) : Fin (2 * G - 1) → Finset F :=
  fun j ↦ Finset.univ.image (p.componentPlacement keep x c j)

/-- Each surviving slot contributes a distinct label on a legal placement. -/
theorem card_componentLabels (c : p.Cloud x) (j : Fin (2 * G - 1))
    (h : Function.Injective (p.componentPlacement keep x c j)) :
    (p.componentLabels keep x c j).card = (p.componentSlots keep x).card := by
  rw [componentLabels, Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_coe]

section Projection

variable [Fintype F]

/-- Simultaneous symmetry and distinctness on the chosen slots of every role. -/
noncomputable def componentAccept : Matrix (p.Cloud x) (p.Cloud x) ℂ :=
  wireTensor fun _ : Fin (2 * G - 1) ↦ packetAcceptOn (p.componentInclusion keep x) F (F → F)

/-- Independent role projectors give one orthogonal projector on the cloud. -/
theorem isStarProjection_componentAccept : IsStarProjection (p.componentAccept keep x) := by
  have h := isStarProjection_packetAcceptOn (F := F) (A := F → F)
    (p.componentInclusion keep x)
  rw [isStarProjection_iff', componentAccept, wireTensor_mul, wireTensor_star]
  exact ⟨congrArg wireTensor (funext fun _ ↦ h.isIdempotentElem.eq),
    congrArg wireTensor (funext fun _ ↦ h.isSelfAdjoint.star_eq)⟩

/-- No successful amplitude can carry two equal labels in a single surviving role. -/
theorem componentAccept_apply_eq_zero (c d : p.Cloud x) (j : Fin (2 * G - 1))
    (h : ¬ Function.Injective (p.componentPlacement keep x c j)) :
    p.componentAccept keep x c d = 0 := by
  rw [componentAccept, wireTensor_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [packetAcceptOn, recoveryTest, Matrix.submatrix_apply, Matrix.kronecker_apply,
    splitSlots_apply, splitSlots_apply, packetAccept_apply]
  rw [ite_eq_right (fun hc ↦ h hc.1), zero_mul]

-- Apply the selected-slot acceptance criterion to the projector's own columns.
private theorem packetAcceptOn_apply_perm {X J A : Type} [Fintype X] [DecidableEq X]
    [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] (e : J ↪ X)
    (c d : X → F × A) (σ : Equiv.Perm J) :
    packetAcceptOn e F A (c ∘ σ.viaEmbedding e) d = packetAcceptOn e F A c d := by
  have hp := (isStarProjection_packetAcceptOn (F := F) (A := A) e).isIdempotentElem.eq
  have hs := ((packetAccept_mul_eq_iff _).mp ((packetAcceptOn_mul_eq_iff e _).mp hp)).1
  let z := splitSlots e (F × A) c
  have h := hs z.1 (z.2, d) σ
  rw [fiber_apply, fiber_apply, splitSlots_symm_comp, Prod.mk.eta, Equiv.symm_apply_apply] at h
  exact h

/-- Each role may independently permute all of its surviving packets. Equal projected
amplitudes hold column by column, not just for the resulting placement probabilities. -/
theorem componentAccept_apply_perm (c d : p.Cloud x)
    (σ : Fin (2 * G - 1) → Equiv.Perm (p.componentSlots keep x)) :
    p.componentAccept keep x (fun j ↦ c j ∘ (σ j).viaEmbedding (p.componentInclusion keep x)) d =
      p.componentAccept keep x c d := by
  simp only [componentAccept, wireTensor_apply, packetAcceptOn_apply_perm]

end Projection

section Sorting

variable [Zero F]

/-- Sorted coordinates are role, label and payload index. Zero padding at absent labels
is immaterial: every selected label will be proved present before reading it. -/
noncomputable def sortedPayload (c : p.Cloud x) : Fin (2 * G - 1) × F × F → F :=
  fun a ↦ Function.extend (p.componentPlacement keep x c a.1)
    (fun s ↦ (c a.1 s).2 a.2.2) (fun _ ↦ 0) a.2.1

omit [DecidableEq F] in
/-- Sorting changes the address but never changes the field register at that address. -/
theorem sortedPayload_apply (c : p.Cloud x) (j : Fin (2 * G - 1))
    (h : Function.Injective (p.componentPlacement keep x c j))
    (s : p.componentSlots keep x) (b : F) :
    p.sortedPayload keep x c (j, p.componentPlacement keep x c j s, b) = (c j s).2 b :=
  h.extend_apply _ _ s

omit [DecidableEq F] in
/-- Separating placement, spectators and sorted payload is reversible on the entire
legal sector. This does not impose any polynomial constraint on the payloads. -/
theorem cloud_ext_of_sorted {c d : p.Cloud x}
    (hc : ∀ j, Function.Injective (p.componentPlacement keep x c j))
    (hl : p.componentPlacement keep x c = p.componentPlacement keep x d)
    (he : p.spectators keep x c = p.spectators keep x d)
    (ha : p.sortedPayload keep x c = p.sortedPayload keep x d) : c = d := by
  have hd : ∀ j, Function.Injective (p.componentPlacement keep x d j) := hl ▸ hc
  funext j i
  by_cases hi : i ∈ p.componentSlots keep x
  · let s : p.componentSlots keep x := ⟨i, hi⟩
    refine Prod.ext (congrFun (congrFun hl j) s) (funext fun b ↦ ?_)
    exact (p.sortedPayload_apply keep x c j (hc j) s b).symm.trans (by
      rw [ha, hl, p.sortedPayload_apply keep x d j (hd j) s b])
  · exact congrFun (congrFun he j) ⟨i, hi⟩

end Sorting

end SpectralSoundness.Physical.Plan

end
