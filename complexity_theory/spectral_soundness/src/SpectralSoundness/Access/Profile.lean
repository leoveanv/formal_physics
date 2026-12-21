/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Shape

/-!
# Symmetry entries from the joint source profile

The numerical reader needs only the occupied positions of each source, not its name.
Each mask gathers slots across the entire ordered support. In particular, packets may
match across two endpoints, while a loop contributes its site just once.

* `slotMaskEquiv` and `regroupOn_mask` identify the physical packets with the digits at
  the marked positions, for any enumeration of the selected sites.
* `packetEntry_reindex` preserves label injectivity, the whole-packet multiset comparison
  and the factorial denominator. `maskEntry_invisible` accounts for empty groups.
* `symmetryAcceptEntry_profile` factors the pass through the list of visible masks.
* `symmetryRejectEntry_profile` also transports the identity term, so `symmetry_congr`
  compares reject entries even for plans with different ambient sizes.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Packets Physical

variable {N G B g m d : ℕ} {F I : Type}

/-- The selected positions, with site ordinal first and column offset second. -/
abbrev MaskSlots (u : Mask d B) := {b : Fin d × Fin B // u b.1 b.2 = true}

/-- Number a source's physical slots by the true cells of its joint mask. -/
def slotMaskEquiv (p : Plan N G B g F I) {S : Finset (Fin N)} (s : Fin d ≃ ↥S)
    (x : Fin N) : p.SlotsOn S x ≃ MaskSlots (sourceMask p (fun j ↦ (s j).val) x) := by
  let u := sourceMask p (fun j ↦ (s j).val) x
  refine (Equiv.subtypeSigmaEquiv (fun w ↦ Fin (p.count x w)) (· ∈ S)).trans ?_
  refine Equiv.trans ?_ (Equiv.subtypeProdEquivSigmaSubtype (fun i b ↦ u i b = true)).symm
  -- The enumeration changes only the site coordinate. Within each site, invert the
  -- column numbering to test that the digit belongs to the prescribed source.
  refine Equiv.sigmaCongr s.symm fun w ↦ ?_
  refine (Equiv.sigmaSubtype (β := fun y ↦ Fin (p.count y w.val)) x).symm.trans ?_
  refine Equiv.subtypeEquiv (offset p w.val) fun z ↦ ?_
  change z.1 = x ↔ decide (owner p (s (s.symm w)).val (offset p w.val z) = x) = true
  rw [decide_eq_true_eq, Equiv.apply_symm_apply, owner, (offset p w.val).symm_apply_apply z]

/-- One role's complete label and payload words at the marked site digits. -/
def maskPackets (e : F ≃ Fin B) (v : Fin d → Fin (dim G B)) (j : Fin (2 * G - 1))
    (u : Mask d B) (b : MaskSlots u) : F × (F → F) :=
  packet e (v b.val.1) j b.val.2

/-- Reading these digits along the slot equivalence is the actual cloud regrouping. -/
theorem regroupOn_mask (p : Plan N G B g F I) {S : Finset (Fin N)} (s : Fin d ≃ ↥S)
    (v : Fin d → Fin (dim G B)) (x : Fin N) (j : Fin (2 * G - 1)) :
    p.regroupOn S (v ∘ s.symm) x j =
      maskPackets p.index v j (sourceMask p (fun i ↦ (s i).val) x) ∘ slotMaskEquiv p s x :=
  rfl

/-- A common change of positions preserves the entire rational orbit test, even
when one of the packet words has repeated labels. -/
theorem packetEntry_reindex {J A : Type} [Fintype I] [Fintype J] [DecidableEq F]
    [DecidableEq A] (e : I ≃ J) (v w : J → F × A) :
    packetEntry (v ∘ e) (w ∘ e) = packetEntry v w := by
  have move (y : J → F × A) : packetMultiset (y ∘ e) = packetMultiset y := by
    rw [packetMultiset, packetMultiset, ← Multiset.map_map, Multiset.map_univ_val_equiv]
  simp only [packetEntry, move, ← Function.comp_assoc, e.injective_comp, Fintype.card_congr e]

/-- On no slots both words coincide, the label test passes and the denominator is one. -/
theorem packetEntry_empty {A : Type} [Fintype I] [IsEmpty I] [DecidableEq F]
    [DecidableEq A] (v w : I → F × A) : packetEntry v w = 1 := by
  have h : v = w := funext fun i ↦ isEmptyElim i
  rw [h, packetEntry, ite_eq_left ⟨Function.injective_of_subsingleton _, rfl⟩,
    Fintype.card_eq_zero, Nat.factorial_zero, Nat.cast_one, inv_one]

variable [Fintype F] [DecidableEq F]

/-- Multiply the role tests for one source, comparing across sites within each role. -/
def maskEntry (e : F ≃ Fin B) (v w : Fin d → Fin (dim G B)) (u : Mask d B) : ℚ :=
  ∏ j : Fin (2 * G - 1), packetEntry (maskPackets e v j u) (maskPackets e w j u)

/-- Omitting an unrepresented source loses no factor, regardless of the role count. -/
theorem maskEntry_invisible (e : F ≃ Fin B) (v w : Fin d → Fin (dim G B))
    (u : Mask d B) (h : ¬ visible u = true) : maskEntry e v w u = 1 := by
  have : IsEmpty (MaskSlots u) := ⟨fun b ↦ h (decide_eq_true ⟨b.val.1, b.val.2, b.property⟩)⟩
  exact Finset.prod_eq_one fun _ _ ↦ packetEntry_empty _ _

-- Discarding unit factors preserves the product without reordering any other factors.
private theorem prod_map_keep {A M : Type} [Monoid M] (keep : A → Bool) (f : A → M)
    (h : ∀ a, ¬ keep a = true → f a = 1) (l : List A) :
    ((l.filter keep).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : keep a = true
    · rw [List.filter_cons_of_pos ha, List.map_cons, List.map_cons, List.prod_cons,
        List.prod_cons, ih]
    · rw [List.filter_cons_of_neg ha, List.map_cons, List.prod_cons, h a ha, one_mul, ih]

/-- The pass is a product over exactly the visible sources in their original order. -/
theorem symmetryAcceptEntry_profile (p : Plan N G B g F I) (S : Finset (Fin N))
    (s : Fin d ≃ ↥S) (v w : Fin d → Fin (dim G B)) :
    p.symmetryAcceptEntry S (v ∘ s.symm) (w ∘ s.symm) =
      ((profile p (fun j ↦ (s j).val)).map (maskEntry p.index v w)).prod := by
  rw [Plan.symmetryAcceptEntry, Fintype.prod_prod_type, profile,
    prod_map_keep visible _ (maskEntry_invisible p.index v w), List.map_ofFn, List.prod_ofFn]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply, maskEntry, regroupOn_mask, packetEntry_reindex]

/-- Complement the pass in the ordered site basis. Surjectivity makes the diagonal
test independent of the enumeration, including on an empty support. -/
theorem symmetryRejectEntry_profile (p : Plan N G B g F I) (S : Finset (Fin N))
    (s : Fin d ≃ ↥S) (v w : Fin d → Fin (dim G B)) :
    p.symmetryRejectEntry S (v ∘ s.symm) (w ∘ s.symm) =
      (if v = w then 1 else 0) -
        ((profile p (fun j ↦ (s j).val)).map (maskEntry p.index v w)).prod := by
  have he : v ∘ s.symm = w ∘ s.symm ↔ v = w := s.symm.surjective.injective_comp_right.eq_iff
  rw [Plan.symmetryRejectEntry, symmetryAcceptEntry_profile]
  exact congrArg (· - _) (if_congr he rfl rfl)

/-- Equal field indexing and joint profiles suffice for exact symmetry rejection
on every pair of basis words, with no bound or positivity assumption on arity. -/
theorem symmetry_congr {N' m' : ℕ}
    (p : Plan N G B g F (Fin m)) (t : Plan N' G B g F (Fin m')) (ix : p.index = t.index)
    (S : Finset (Fin N)) (T : Finset (Fin N')) {d : ℕ} (s : Fin d ≃ ↥S) (u : Fin d ≃ ↥T)
    (he : profile p (fun j ↦ (s j).val) = profile t (fun j ↦ (u j).val))
    (v w : Fin d → Fin (dim G B)) :
    p.symmetryRejectEntry S (v ∘ s.symm) (w ∘ s.symm) =
      t.symmetryRejectEntry T (v ∘ u.symm) (w ∘ u.symm) := by
  rw [symmetryRejectEntry_profile, symmetryRejectEntry_profile, ix, he]

end SpectralSoundness.Access

end
