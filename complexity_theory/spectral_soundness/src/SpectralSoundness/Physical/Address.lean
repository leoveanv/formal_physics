/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Labels
public import SpectralSoundness.Packets.Activation

/-!
# Resolving an activated row to site registers

The local role selector sees the labels present at one site, separately at each
port. Its generic payload addresses include a wire tag. The site slot already
contains that wire, so the tag may be removed without identifying any addresses.

* `vertexRoles` selects the first available roles, up to the threshold G.
* `vertexAddress` embeds these shares into the actual site payload.
* `disjoint_range_vertexAddress` transfers separation of tagged addresses to
  the physical registers. This will give compatibility within a color.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} [Field F] [DecidableEq F] (p : Plan N G B g F I)
    (w : Fin N) (l : p.Labels w) (hl : p.Legal w l) (i : I) (seed : F × F)

/-- Each port takes the first G roles offering its requested label, or all if short. -/
abbrev vertexRoles :=
  rowRoles p.slope (p.row i).ports (slotLabels ∘ p.labeledSlots w l hl) seed

/-- All ports of this occurrence must have enough shares for this very seed. -/
abbrev vertex_active : Prop :=
  row_active p.slope (p.row i).ports (slotLabels ∘ p.labeledSlots w l hl) seed

/-- On activation the chosen sets have the sizes required for threshold recovery. -/
theorem card_vertexRoles (ha : p.vertex_active w l hl i seed) :
    ∀ a, (p.vertexRoles w l hl i seed a).card = G :=
  (row_active_iff p.slope (p.row i).ports _ seed).mp ha

-- The selector searches only the source block of the port. Reading the source from
-- the site slot therefore inverts deletion of the external tag on the selected range.
private theorem rowPayload_source (u : Σ a, ↥(p.vertexRoles w l hl i seed a)) :
    let t := rowPayload p.slope (p.row i).ports (p.labeledSlots w l hl) seed u
    t.2.2.1.1 = t.1 := by
  obtain ⟨a, j⟩ := u
  exact (p.mem_sourceSlots w ((p.row i).ports a) _).mp
    (chosenSlot p.slope (p.labeledSlots w l hl ((p.row i).ports a)) seed j).property

/-- The selected payloads in the physical site, indexed by input port and actual role.
There is no extra copy of the wire tag in the site alphabet. -/
def vertexAddress : (Σ a, ↥(p.vertexRoles w l hl i seed a)) ↪ p.Address w where
  toFun u := (rowPayload p.slope (p.row i).ports (p.labeledSlots w l hl) seed u).2
  inj' u v h := by
    apply (rowPayload p.slope (p.row i).ports (p.labeledSlots w l hl) seed).injective
    have hs := congrArg (fun d : p.Address w ↦ d.2.1.1) h
    exact Prod.ext ((p.rowPayload_source w l hl i seed u).symm.trans
      (hs.trans (p.rowPayload_source w l hl i seed v))) h

/-- Every selected role uses the requested packet and the second seed coordinate. -/
theorem vertexAddress_apply (a : Fin (p.row i).arity) (j : p.vertexRoles w l hl i seed a) :
    p.vertexAddress w l hl i seed ⟨a, j⟩ =
      (j.val, (chosenSlot p.slope (p.labeledSlots w l hl ((p.row i).ports a)) seed j).val,
        seed.2) := rfl

/-- The label of the selected slot is the affine request, not a payload symbol. -/
theorem label_vertexAddress (a : Fin (p.row i).arity) (j : p.vertexRoles w l hl i seed a) :
    l (j, (p.vertexAddress w l hl i seed ⟨a, j⟩).2.1) = requestedLabel p.slope seed j :=
  label_chosenSlot p.slope (p.labeledSlots w l hl ((p.row i).ports a)) seed j

/-- Reattaching the stored wire recovers the generic tagged address exactly. -/
theorem retag_vertexAddress (u : Σ a, ↥(p.vertexRoles w l hl i seed a)) :
    ((p.vertexAddress w l hl i seed u).2.1.1, p.vertexAddress w l hl i seed u) =
      rowPayload p.slope (p.row i).ports (p.labeledSlots w l hl) seed u :=
  Prod.ext (p.rowPayload_source w l hl i seed u) rfl

/-- Different seeds use disjoint registers. With the same seed, disjoint supports
suffice. The comparison takes place in one common legal label sector. -/
theorem disjoint_range_vertexAddress (ha : p.vertex_active w l hl i seed)
    (i' : I) (seed' : F × F) (hb : p.vertex_active w l hl i' seed')
    (h : seed ≠ seed' ∨ Disjoint (Set.range (p.row i).ports) (Set.range (p.row i').ports)) :
    Disjoint (Set.range (p.vertexAddress w l hl i seed))
      (Set.range (p.vertexAddress w l hl i' seed')) := by
  have hd := disjoint_range_activeRowPayload p.slope (p.row i).ports (p.labeledSlots w l hl)
    seed ha (p.row i').ports seed' hb h
  -- Forget the enumeration of the G roles, then compare the tagged addresses.
  rw [range_activeRowPayload, range_activeRowPayload, Set.disjoint_range_iff] at hd
  rw [Set.disjoint_range_iff]
  intro u v huv
  apply hd u v
  rw [← retag_vertexAddress, ← retag_vertexAddress, huv]

end SpectralSoundness.Physical.Plan

end
