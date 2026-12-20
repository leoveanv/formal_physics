/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.Packets.Requests

/-!
# Label sectors of a physical site

A vertex check reads a whole physical symbol but uses only its packet labels for
control. Separating the labels from the payload is a basis permutation on all words,
even when some of the labels coincide. Legality is tested independently for each
source and role: labels may be reused across either boundary.

* `vertexBasis` exposes the two arrays, retaining the mixed-radix slot order.
* `badLabels` detects precisely the sectors rejected before testing any row.
* `labeledSlots` retains the physical slot identifiers for resolving affine requests.
  Empty source blocks have no labels and cannot supply a share.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (w : Fin N)

/-- One control symbol per packet at the site, in role and site-slot coordinates. -/
abbrev Labels := Fin (2 * G - 1) × SiteSlots p.count w → F

/-- A payload address records a role, a whole site slot and a register within the packet. -/
abbrev Address := Fin (2 * G - 1) × SiteSlots p.count w × F

/-- All the payload symbols at the site, including those unused by a given row. -/
abbrev Payload := p.Address w → F

/-- Decode the site and separate the classical control coordinates from the payloads.
Neither direction needs a legality test. -/
def vertexBasis : Fin p.dimension ≃ p.Labels w × p.Payload w :=
  (siteBasisEquiv p.count p.colSum p.index (2 * G - 1) w).symm.trans
    { toFun := fun a ↦ (fun u ↦ (a u.1 u.2).1, fun u ↦ (a u.1 u.2.1).2 u.2.2)
      invFun := fun b j s ↦ (b.1 (j, s), fun r ↦ b.2 (j, s, r))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Reading the two arrays at the same slot recovers the original whole packet. -/
theorem vertexBasis_packet (v : Fin p.dimension) (j : Fin (2 * G - 1)) (s : SiteSlots p.count w) :
    ((p.vertexBasis w v).1 (j, s), fun r ↦ (p.vertexBasis w v).2 (j, s, r)) =
      (siteBasisEquiv p.count p.colSum p.index (2 * G - 1) w).symm v j s := rfl

/-- All offsets of a source remain in the common site address space. -/
def sourceSlots (x : Fin N) : Finset (SiteSlots p.count w) :=
  Finset.univ.filter fun s ↦ s.1 = x

/-- The slot already carries the source tag needed to separate different wires. -/
theorem mem_sourceSlots (x : Fin N) (s : SiteSlots p.count w) :
    s ∈ p.sourceSlots w x ↔ s.1 = x := by
  rw [sourceSlots, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

variable (l : p.Labels w)

/-- Only labels of packets within the same source and role must be distinct. -/
def Legal : Prop :=
  ∀ (x : Fin N) (j : Fin (2 * G - 1)),
    Function.Injective fun s : p.sourceSlots w x ↦ l (j, s.val)

/-- Legality can be checked by comparing labels within finite blocks. -/
instance decidableLegal [DecidableEq F] : Decidable (p.Legal w l) := by
  unfold Legal
  infer_instance

/-- The unconditional rejection flag of the vertex check, independent of color. -/
def badLabels [DecidableEq F] (l : p.Labels w) : Bool := !decide (p.Legal w l)

/-- Exactly the legal sectors proceed to the row tests. -/
theorem badLabels_eq_false_iff [DecidableEq F] : p.badLabels w l = false ↔ p.Legal w l := by
  simp only [badLabels, Bool.not_eq_false', decide_eq_true_eq]

/-- Retain the actual slots of each source, rather than renumbering a role's packets. -/
def labeledSlots (hl : p.Legal w l) (x : Fin N) (j : Fin (2 * G - 1)) :
    LabeledSlots (SiteSlots p.count w) F where
  slots := p.sourceSlots w x
  label := ⟨fun s ↦ l (j, s.val), hl x j⟩

/-- A role offers precisely the labels physically present at this source and site. -/
theorem mem_slotLabels_labeledSlots (hl : p.Legal w l) (x : Fin N) (j : Fin (2 * G - 1))
    (a : F) :
    a ∈ slotLabels (p.labeledSlots w l hl x) j ↔
      ∃ s : SiteSlots p.count w, s.1 = x ∧ l (j, s) = a := by
  rw [slotLabels, Finset.mem_map]
  constructor
  · rintro ⟨s, _, hs⟩
    exact ⟨s.val, (p.mem_sourceSlots w x s.val).mp s.property, hs⟩
  · rintro ⟨s, hx, hs⟩
    exact ⟨⟨s, (p.mem_sourceSlots w x s).mpr hx⟩, Finset.mem_attach _ _, hs⟩

end SpectralSoundness.Physical.Plan

end
