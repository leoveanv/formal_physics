/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

/-!
# Reversible packet placement

A basis word assigns each slot a pair of a label and its entire payload. Inside a
distinct-label sector, the label set S is fixed. Sorting retains the bijection from slots
to S and reindexes payloads by S, with no choice of ordering on the labels.

* `place` reconstructs a word from its placement and its label-indexed payload.
* `placementEquiv` verifies that this change of coordinates loses no information.
* `packetMultiset_eq_iff` identifies the unique permutation contributing to a nonzero
  matrix entry of the symmetric distinct-label projector.
-/

public section

namespace SpectralSoundness.Packets

variable {I F A : Type*} {S : Finset F}

/-- Write the payload of each label into its assigned slot. The same label controls both
components, so permutations move complete packets. -/
@[expose] def place (e : I ≃ S) (a : S → A) (i : I) : F × A :=
  (e i, a (e i))

/-- The bijection itself certifies that a placed word has no repeated labels. -/
theorem injective_labels_place (e : I ≃ S) (a : S → A) :
    Function.Injective (Prod.fst ∘ place e a) :=
  Subtype.val_injective.comp e.injective

/-- Precomposing a placement never changes the label-indexed payload. -/
theorem place_comp (e : I ≃ S) (a : S → A) (σ : Equiv.Perm I) :
    place e a ∘ σ = place (σ.trans e) a :=
  rfl

-- The first coordinate recovers the placement. Its surjectivity exposes every payload.
private theorem place_injective :
    Function.Injective fun p : (I ≃ S) × (S → A) ↦ place p.1 p.2 := by
  rintro ⟨e, a⟩ ⟨d, b⟩ (h : place e a = place d b)
  have he : e = d := Equiv.ext fun i ↦ Subtype.ext (congrArg Prod.fst (congrFun h i))
  subst d
  have ha : a = b := by
    funext l
    obtain ⟨i, rfl⟩ := e.surjective l
    exact congrArg Prod.snd (congrFun h i)
  rw [ha]

variable [Fintype I]

/-- Retain multiplicities when comparing two complete packet words, even before checking
their labels for distinctness. -/
@[expose] def packetMultiset (x : I → F × A) : Multiset (F × A) :=
  Finset.univ.val.map x

/-- A permutation changes the slot order but not the multiset of label-payload pairs. -/
theorem packetMultiset_comp (x : I → F × A) (σ : Equiv.Perm I) :
    packetMultiset (x ∘ σ) = packetMultiset x := by
  rw [packetMultiset, packetMultiset, ← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Distinct labels eliminate stabilizers. Equality of whole-packet multisets is then
equivalent to a unique matching of slots, even for the empty word. -/
theorem packetMultiset_eq_iff {x y : I → F × A} (hx : Function.Injective (Prod.fst ∘ x)) :
    packetMultiset x = packetMultiset y ↔ ∃! σ : Equiv.Perm I, x ∘ σ = y := by
  constructor
  · intro h
    -- Match each packet of x to some occurrence in y. Injection forces a bijection.
    have match_packet (i : I) : ∃ j, y j = x i := by
      have hi : x i ∈ packetMultiset y :=
        h ▸ Multiset.mem_map_of_mem x (Finset.mem_univ_val i)
      obtain ⟨j, _, hj⟩ := Multiset.mem_map.mp hi
      exact ⟨j, hj⟩
    choose f hf using match_packet
    have hf' : Function.Injective f := by
      intro i j hij
      apply hx.of_comp
      rw [← hf i, ← hf j, hij]
    let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf')
    have he : x ∘ e.symm = y := (e.comp_symm_eq y x).mpr (funext fun i ↦ (hf i).symm)
    refine ⟨e.symm, he, fun σ hσ ↦ Equiv.ext fun i ↦ ?_⟩
    exact hx.of_comp (congrFun (hσ.trans he.symm) i)
  · rintro ⟨σ, rfl, _⟩
    exact (packetMultiset_comp x σ).symm

variable [DecidableEq F]

/-- The classical sector readout records just which labels occur, not their positions. -/
@[expose] def labelSet (x : I → F × A) : Finset F :=
  Finset.univ.image (Prod.fst ∘ x)

/-- A legal sector contains exactly as many labels as there are slots. -/
theorem card_labelSet {x : I → F × A} (hx : Function.Injective (Prod.fst ∘ x)) :
    (labelSet x).card = Fintype.card I := by
  rw [labelSet, Finset.card_image_of_injective _ hx, Finset.card_univ]

/-- The label measurement reads S on every placement of every payload in that sector. -/
theorem labelSet_place (e : I ≃ S) (a : S → A) : labelSet (place e a) = S := by
  ext l
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (e i).property
  · intro h
    obtain ⟨i, hi⟩ := e.surjective ⟨l, h⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg Subtype.val hi⟩

/-- Every legal word can be sorted. The label map is a bijection onto the observed set,
so its inverse puts payloads in label order without requiring values for absent labels. -/
theorem exists_place {x : I → F × A} (hx : Function.Injective (Prod.fst ∘ x))
    (hS : labelSet x = S) : ∃ (e : I ≃ S) (a : S → A), place e a = x := by
  subst S
  let f := fun i : I ↦ (⟨(x i).1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ :
    ↥(labelSet x))
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩
    · exact fun _ _ h ↦ hx (congrArg Subtype.val h)
    · rw [Fintype.card_coe, card_labelSet hx]
  let e := Equiv.ofBijective f hf
  refine ⟨e, fun l ↦ (x (e.symm l)).2, funext fun i ↦ ?_⟩
  rw [place, e.symm_apply_apply]
  rfl

/-- The inverse of sorting on a fixed label sector. Retaining the placement makes the
coordinate change reversible, also when the sector is empty. -/
@[expose] noncomputable def placementEquiv (I A : Type*) [Fintype I] (S : Finset F) :
    ((I ≃ S) × (S → A)) ≃
      {x : I → F × A // Function.Injective (Prod.fst ∘ x) ∧ labelSet x = S} :=
  Equiv.ofBijective (fun p ↦ ⟨place p.1 p.2, injective_labels_place _ _, labelSet_place _ _⟩) <| by
    constructor
    · exact fun _ _ h ↦ place_injective (congrArg Subtype.val h)
    · rintro ⟨x, hx, hS⟩
      obtain ⟨e, a, h⟩ := exists_place hx hS
      exact ⟨(e, a), Subtype.ext h⟩

/-- Undoing sorting is precisely the original whole-packet placement. -/
theorem placementEquiv_apply (e : I ≃ S) (a : S → A) :
    (placementEquiv I A S (e, a)).val = place e a :=
  rfl

end SpectralSoundness.Packets

end
