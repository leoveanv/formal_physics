/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Alphabet
public import Mathlib.Data.Set.Restrict

/-!
# Physical assignments in cloud coordinates

Decode each site separately. A packet in source block `x` of site `w` is exactly the packet
in site block `w` of cloud `x`, with role and offset unchanged. This transposition does not
need equal row lengths: only the column sums enter the physical alphabet. The row sums are
used separately by `cloudSlotsEquiv` when a cloud is indexed by labels.

* `regroupEquiv` changes basis on the full assignment, without imposing label constraints.
* `regroupSelectedSlots` transposes even a role-dependent selection of individual slots.
* `regroupOnEquiv` uses only the symbols on a given set of sites. Restriction commutes with
  both directions, so equality on unused sites can be checked packet by packet.
-/

public section

namespace SpectralSoundness.Packets

variable {N B : ℕ} {F : Type}
variable (count : Fin N → Fin N → ℕ) (hcol : ∀ w, ∑ x, count x w = B) (e : F ≃ Fin B) (R : ℕ)

/-- Exchange source and site block indices, preserving the role and offset of every entry. -/
@[expose] def regroupSlots (A : Type) :
    ((w : Fin N) → Fin R → SiteSlots count w → A) ≃
      ((x : Fin N) → Fin R → CloudSlots count x → A) where
  toFun z x j s := z s.1 j ⟨x, s.2⟩
  invFun p w j s := p s.1 j ⟨w, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The selected offsets need not fill a whole site, a whole cloud, or even a whole role. -/
@[expose] def regroupSelectedSlots (A : Type) (keep : ∀ x, Fin R → Set (CloudSlots count x)) :
    ((w : Fin N) → (j : Fin R) → {s : SiteSlots count w // ⟨w, s.2⟩ ∈ keep s.1 j} → A) ≃
      ((x : Fin N) → (j : Fin R) → keep x j → A) where
  toFun z x j s := z s.val.1 j ⟨⟨x, s.val.2⟩, s.property⟩
  invFun p w j s := p s.val.1 j ⟨⟨w, s.val.2⟩, s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Selecting slots before transposition gives the restriction of the transposed array. -/
theorem regroupSelectedSlots_restrict {A : Type} (keep : ∀ x, Fin R → Set (CloudSlots count x))
    (z : ∀ w, Fin R → SiteSlots count w → A) :
    regroupSelectedSlots count R A keep (fun w j s ↦ z w j s.val) =
      fun x j s ↦ regroupSlots count R A z x j s.val := rfl

/-- Decode the site alphabet, then gather every source's packets into its own cloud. -/
@[expose] def regroupEquiv :
    (Fin N → Fin ((B * B ^ B) ^ (R * B))) ≃
      ((x : Fin N) → Fin R → CloudSlots count x → F × (F → F)) :=
  (Equiv.piCongrRight fun w ↦ (siteBasisEquiv count hcol e R w).symm).trans
    (regroupSlots count R (F × (F → F)))

/-- A cloud projection reads one site only, at the same role and local offset. -/
theorem regroupEquiv_apply (z : Fin N → Fin ((B * B ^ B) ^ (R * B))) (x : Fin N) (j : Fin R)
    (s : CloudSlots count x) :
    regroupEquiv count hcol e R z x j s =
      (siteBasisEquiv count hcol e R s.1).symm (z s.1) j ⟨x, s.2⟩ := rfl

/-- The projection at a concrete cell is the corresponding mixed-radix packet digit. -/
theorem regroupEquiv_digit (z : Fin N → Fin ((B * B ^ B) ^ (R * B))) (x w : Fin N) (j : Fin R)
    (i : Fin (count x w)) :
    packetEquiv e (regroupEquiv count hcol e R z x j ⟨w, i⟩) =
      finFunctionFinEquiv.symm (z w) (roleSlotEquiv count hcol R w (j, ⟨x, i⟩)) :=
  (packetEquiv e).apply_symm_apply _

/-- Reassemble a site from its own blocks in all the clouds, in physical digit order. -/
theorem regroupEquiv_symm_apply (p : ∀ x, Fin R → CloudSlots count x → F × (F → F))
    (w : Fin N) :
    (regroupEquiv count hcol e R).symm p w =
      siteBasisEquiv count hcol e R w (fun j s ↦ p s.1 j ⟨w, s.2⟩) := rfl

/-- Decoding only the selected site slots retains precisely the selected cloud packets. -/
theorem regroupEquiv_restrict_slots (keep : ∀ x, Fin R → Set (CloudSlots count x))
    (z : Fin N → Fin ((B * B ^ B) ^ (R * B))) :
    regroupSelectedSlots count R (F × (F → F)) keep
        (fun w j s ↦ (siteBasisEquiv count hcol e R w).symm (z w) j s.val) =
      fun x j s ↦ regroupEquiv count hcol e R z x j s.val := rfl

variable (S : Set (Fin N))

/-- A word on the selected sites is equivalent to just the cloud slots stored there.
A site in the set occurs once, including for a pair of coincident endpoints. -/
@[expose] def regroupOnEquiv :
    (S → Fin ((B * B ^ B) ^ (R * B))) ≃
      ((x : Fin N) → Fin R → {s : CloudSlots count x // s.1 ∈ S} → F × (F → F)) :=
  (Equiv.piCongrRight fun w : S ↦ (siteBasisEquiv count hcol e R w.val).symm).trans
    { toFun := fun z x j s ↦ z ⟨s.val.1, s.property⟩ j ⟨x, s.val.2⟩
      invFun := fun p w j s ↦ p s.1 j ⟨⟨w.val, s.2⟩, w.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- A local assignment can be read without choosing any extension to the other sites. -/
theorem regroupOnEquiv_apply (z : S → Fin ((B * B ^ B) ^ (R * B))) (x : Fin N) (j : Fin R)
    (s : {s : CloudSlots count x // s.1 ∈ S}) :
    regroupOnEquiv count hcol e R S z x j s =
      (siteBasisEquiv count hcol e R s.val.1).symm (z ⟨s.val.1, s.property⟩) j ⟨x, s.val.2⟩ := rfl

/-- Restricting the physical word first retains exactly the corresponding cloud packets. -/
theorem regroupOnEquiv_restrict (z : Fin N → Fin ((B * B ^ B) ^ (R * B))) :
    regroupOnEquiv count hcol e R S (S.domRestrict z) =
      fun x j s ↦ regroupEquiv count hcol e R z x j s.val := rfl

/-- Restricting cloud packets first gives the same symbols on the selected sites. -/
theorem regroupOnEquiv_symm_restrict (p : ∀ x, Fin R → CloudSlots count x → F × (F → F)) :
    (regroupOnEquiv count hcol e R S).symm (fun x j s ↦ p x j s.val) =
      S.domRestrict ((regroupEquiv count hcol e R).symm p) := rfl

/-- Agreement on a set of sites is equivalent to agreement on every packet stored there. -/
theorem eqOn_iff_regroupEquiv (z z' : Fin N → Fin ((B * B ^ B) ^ (R * B))) :
    Set.EqOn z z' S ↔ ∀ x j (s : CloudSlots count x), s.1 ∈ S →
      regroupEquiv count hcol e R z x j s = regroupEquiv count hcol e R z' x j s := by
  -- Local decoding is injective even when no labels at a site are distinct.
  rw [← Set.domRestrict_eq_domRestrict_iff, ← (regroupOnEquiv count hcol e R S).injective.eq_iff,
    regroupOnEquiv_restrict, regroupOnEquiv_restrict]
  simp only [funext_iff, Subtype.forall]

end SpectralSoundness.Packets

end
