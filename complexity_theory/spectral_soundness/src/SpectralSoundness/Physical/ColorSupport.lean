/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Vertex
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Local support of a physical color check

A row can be active only if its first port has at least one packet slot at the
site. This test uses the slot table and the color, before looking at any labels
or projector entries. Proper coloring assigns the retained rows distinct first
wires. Thus a local expression needs at most B rows and B² seeds per row.

* `ColorRow` is the prefiltered occurrence type. `card_colorRowCopies_le` bounds
  its product with the seed space.
* `controlledReject_colorRows` proves that restricting the physical product to
  these indices changes no matrix entry. Dropped passes are identities, and
  the remaining factors commute even when the enumeration order changes.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (hG : 2 ≤ G) (w : Fin N) (c : Fin g)

/-- Scalar rows have already been removed, so every occurrence has a first wire. -/
def firstWire (i : I) : Fin N := (p.row i).ports ⟨0, (p.row i).positive⟩

/-- Only rows of this color with a local slot at the first port can need a test. -/
abbrev ColorRow :=
  {i : I // p.color i = c ∧ 0 < p.count (p.firstWire i) w}

/-- Offset zero of the first wire is a distinct site slot for each retained occurrence. -/
def colorRowSlot (hp : p.Proper) : p.ColorRow w c ↪ SiteSlots p.count w where
  toFun i := ⟨p.firstWire i, ⟨0, i.property.2⟩⟩
  inj' i j h := by
    apply Subtype.ext
    by_contra hij
    have hd := hp i j hij (i.property.1.trans j.property.1.symm)
    exact Set.disjoint_range_iff.mp hd ⟨0, (p.row i).positive⟩ ⟨0, (p.row j).positive⟩
      (congrArg (fun s : SiteSlots p.count w ↦ s.1) h)

/-- The site column sum bounds the number of retained rows, including for empty colors. -/
theorem card_colorRow_le [Fintype I] (hp : p.Proper) :
    Fintype.card (p.ColorRow w c) ≤ B :=
  (Fintype.card_le_of_injective _ (p.colorRowSlot w c hp).injective).trans_eq
    (card_siteSlots p.count p.colSum w)

/-- Each retained occurrence contributes all ordered pairs of field elements. -/
theorem card_colorRowCopies_le [Fintype I] [Fintype F] (hp : p.Proper) :
    Fintype.card (p.ColorRow w c × F × F) ≤ B ^ 3 := by
  have hf := (Fintype.card_congr p.index).trans (Fintype.card_fin B)
  rw [Fintype.card_prod, Fintype.card_prod, hf, pow_succ, sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (p.card_colorRow_le w c hp))

-- In the original order one may omit identity factors even in a noncommutative monoid.
private theorem prod_filter_of_one {J M : Type} [Monoid M] (keep : J → Prop)
    [DecidablePred keep] (f : J → M) (h : ∀ j, ¬keep j → f j = 1) (l : List J) :
    ((l.filter fun j ↦ decide (keep j)).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases hj : keep j
    · simp only [List.filter_cons, hj, decide_true, ite_true, List.map_cons, List.prod_cons, ih]
    · simp only [List.filter_cons, hj, decide_false, Bool.false_eq_true, ite_false, List.map_cons,
        List.prod_cons, h j hj, one_mul, ih]

-- The restricted enumeration may order the surviving indices differently. Compatibility
-- is used only for the permutation; the support test itself compares no matrices.
private theorem prod_restrict {J K M : Type} [Fintype J] [Fintype K] [Monoid M]
    (e : K ↪ J) (f : J → M) (hc : ∀ i j, Commute (f i) (f j))
    (h : ∀ j, j ∉ Set.range e → f j = 1) :
    (Finset.univ.toList.map fun k ↦ f (e k)).prod = (Finset.univ.toList.map f).prod := by
  classical
  have hn := (Finset.nodup_toList Finset.univ).map e.injective
  have hp : (Finset.univ.toList.map e).Perm
      (Finset.univ.toList.filter fun j ↦ decide (j ∈ Set.range e)) := by
    refine (List.perm_ext_iff_of_nodup hn ((Finset.nodup_toList _).filter _)).mpr fun j ↦ ?_
    simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and,
      decide_eq_true_eq, Set.mem_range]
  rw [← prod_filter_of_one (· ∈ Set.range e) f h]
  change (Finset.univ.toList.map (f ∘ e)).prod = _
  rw [← List.map_map]
  apply (hp.map f).prod_eq'
  rw [List.pairwise_map]
  exact hn.pairwise_of_forall_ne fun i _ j _ _ ↦ hc i j

variable [Field F] [DecidableEq F]

include hG in
/-- At the first port, any one of the selected roles certifies a positive slot count. -/
theorem count_firstWire_pos_of_vertex_active (l : p.Labels w) (hl : p.Legal w l)
    (i : I) (seed : F × F) (ha : p.vertex_active w l hl i seed) :
    0 < p.count (p.firstWire i) w := by
  let a : Fin (p.row i).arity := ⟨0, (p.row i).positive⟩
  have hcard : 0 < (p.vertexRoles w l hl i seed a).card := by
    rw [p.card_vertexRoles w l hl i seed ha a]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
  let s := chosenSlot p.slope (p.labeledSlots w l hl (p.firstWire i)) seed ⟨j, hj⟩
  have hs := (p.mem_sourceSlots w (p.firstWire i) s.val).mp s.property
  rw [← hs]
  exact Nat.zero_lt_of_lt s.val.2.isLt

variable [Fintype F]

/-- A missing first port skips the row for every seed. Illegal sectors have zero
row tests, independently of the unconditional rejection in the enclosing control. -/
theorem rowCopyReject_eq_zero_of_not_colorRow (l : p.Labels w) (q : I × F × F)
    (hq : ¬(p.color q.1 = c ∧ 0 < p.count (p.firstWire q.1) w)) :
    p.rowCopyReject hG w c l q = 0 := by
  by_cases hc : p.color q.1 = c
  · by_cases hl : p.Legal w l
    · exact p.rowCopyReject_eq_zero_of_inactive hG w c l hl q fun ha ↦
        hq ⟨hc, p.count_firstWire_pos_of_vertex_active hG w l hl q.1 q.2 ha⟩
    · rw [rowCopyReject, dite_eq_right hl]
  · exact p.rowCopyReject_eq_zero_of_color_ne hG w c l q hc

/-- Restricting to the local row table preserves the entire controlled operator,
including the off-diagonal zeros and the identity on illegal sectors. -/
theorem controlledReject_colorRows [Fintype I] (hp : p.Proper) :
    controlledReject (fun l (q : p.ColorRow w c × F × F) ↦
      p.rowCopyReject hG w c l (q.1.val, q.2)) (p.badLabels w) =
    controlledReject (p.rowCopyReject hG w c) (p.badLabels w) := by
  let e : p.ColorRow w c × F × F ↪ I × F × F :=
    (Function.Embedding.subtype _).prodMap (.refl _)
  unfold controlledReject
  congr 1
  funext l
  split
  · rfl
  unfold simultaneousReject simultaneousProduct
  congr 1
  apply prod_restrict e (fun q ↦ 1 - p.rowCopyReject hG w c l q)
  · intro i j
    exact (Commute.one_left _).sub_left
      ((Commute.one_right _).sub_right (p.commute_rowCopyReject hG w c l hp i j))
  · intro q hq
    have h := p.rowCopyReject_eq_zero_of_not_colorRow hG w c l q
      (fun hi ↦ hq ⟨(⟨q.1, hi⟩, q.2), rfl⟩)
    rw [h, sub_zero]

end SpectralSoundness.Physical.Plan

end
