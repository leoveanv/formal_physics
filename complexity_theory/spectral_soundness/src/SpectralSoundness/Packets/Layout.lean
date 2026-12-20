/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Two orders on packet slots

A cell of the count matrix is a block of consecutive slots, repeated independently in each
role. Physical sites read columns in source order. A source cloud reads its row in site order.
Inside either block the final coordinate is the same local offset. Empty blocks use no space.

* `SiteSlots` and `CloudSlots` describe a single role, not a union over roles.
* `siteSlotsEquiv` and `cloudSlotsEquiv` use the column and row sums respectively. Their
  value formulas identify each address with the sum of earlier block lengths plus its offset.
* `roleSlotEquiv` places whole role blocks consecutively for the site alphabet.
-/

public section

namespace SpectralSoundness.Packets

variable {N B : ℕ}

/-- At site `w` the first coordinate identifies the source of a packet. -/
@[expose] def SiteSlots (count : Fin N → Fin N → ℕ) (w : Fin N) :=
  Σ x : Fin N, Fin (count x w)

/-- In source `x`'s cloud the first coordinate identifies the packet's physical site. -/
@[expose] def CloudSlots (count : Fin N → Fin N → ℕ) (x : Fin N) :=
  Σ w : Fin N, Fin (count x w)

variable (count : Fin N → Fin N → ℕ)

/-- Enumerate exactly the offsets present in each source block at this site. -/
instance (w : Fin N) : Fintype (SiteSlots count w) :=
  inferInstanceAs (Fintype (Σ x : Fin N, Fin (count x w)))

/-- Site slots compare by source and local offset. -/
instance (w : Fin N) : DecidableEq (SiteSlots count w) :=
  inferInstanceAs (DecidableEq (Σ x : Fin N, Fin (count x w)))

/-- Enumerate exactly the offsets present at each site of this cloud. -/
instance (x : Fin N) : Fintype (CloudSlots count x) :=
  inferInstanceAs (Fintype (Σ w : Fin N, Fin (count x w)))

/-- Cloud slots compare by site and local offset. -/
instance (x : Fin N) : DecidableEq (CloudSlots count x) :=
  inferInstanceAs (DecidableEq (Σ w : Fin N, Fin (count x w)))

variable (hcol : ∀ w, ∑ x, count x w = B) (hrow : ∀ x, ∑ w, count x w = B)

/-- Concatenate the blocks of column `w` in increasing source order. -/
@[expose] def siteSlotsEquiv (w : Fin N) : SiteSlots count w ≃ Fin B :=
  (finSigmaFinEquiv (n := fun x ↦ count x w)).trans (finCongr (hcol w))

/-- Concatenate the blocks of row `x` in increasing site order. -/
@[expose] def cloudSlotsEquiv (x : Fin N) : CloudSlots count x ≃ Fin B :=
  (finSigmaFinEquiv (n := count x)).trans (finCongr (hrow x))

include hcol in
/-- A column allocates exactly one full block of `B` packets per role. -/
theorem card_siteSlots (w : Fin N) : Fintype.card (SiteSlots count w) = B :=
  (Fintype.card_congr (siteSlotsEquiv count hcol w)).trans (Fintype.card_fin B)

include hrow in
/-- A row has room for every label exactly once in a distinct-label placement. -/
theorem card_cloudSlots (x : Fin N) : Fintype.card (CloudSlots count x) = B :=
  (Fintype.card_congr (cloudSlotsEquiv count hrow x)).trans (Fintype.card_fin B)

/-- At a site, skip the blocks of all earlier sources, then use the local offset. -/
theorem siteSlotsEquiv_val (w x : Fin N) (i : Fin (count x w)) :
    (siteSlotsEquiv count hcol w ⟨x, i⟩).val =
      (∑ y : Fin x.val, count (Fin.castLE x.isLt.le y) w) + i.val :=
  finSigmaFinEquiv_apply (n := fun y ↦ count y w) ⟨x, i⟩

/-- In a cloud, skip the blocks of all earlier sites, then use the same local offset. -/
theorem cloudSlotsEquiv_val (x w : Fin N) (i : Fin (count x w)) :
    (cloudSlotsEquiv count hrow x ⟨w, i⟩).val =
      (∑ v : Fin w.val, count x (Fin.castLE w.isLt.le v)) + i.val :=
  finSigmaFinEquiv_apply (n := count x) ⟨w, i⟩

/-- The outer index chooses a role; its entire column precedes the next role. -/
@[expose] def roleSlotEquiv (R : ℕ) (w : Fin N) : Fin R × SiteSlots count w ≃ Fin (R * B) :=
  ((Equiv.refl (Fin R)).prodCongr (siteSlotsEquiv count hcol w)).trans finProdFinEquiv

/-- The stride between successive roles is the common column sum. -/
theorem roleSlotEquiv_val {R : ℕ} (w : Fin N) (j : Fin R) (s : SiteSlots count w) :
    (roleSlotEquiv count hcol R w (j, s)).val = (siteSlotsEquiv count hcol w s).val + B * j.val :=
  rfl

end SpectralSoundness.Packets

end
