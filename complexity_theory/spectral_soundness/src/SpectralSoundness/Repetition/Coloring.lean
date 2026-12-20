/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Repetition.Support

/-!
# Disjoint colors from the declared overlap

The layout bounds the number of *other occurrences* meeting each row, not the number
of sites in its support. Recolor one occurrence at a time, avoiding all its neighbors'
current colors. There are at most g forbidden colors, including those of neighbors not
yet processed. The extra color lets the induction use total assignments throughout.

* `exists_disjoint_coloring` partitions the actual row indices into g plus one colors.
* `commute_of_same_color` supplies the compatibility required for the reserve experiment.
  Only distinct rows need geometric separation.
-/

public section

namespace SpectralSoundness.Repetition

variable {n q k g M : ℕ} (H : ProjectorEnsemble n q k g M)

-- The forbidden palette is an image, so several neighbors using the same color cost
-- only one slot. Scalar rows have no forbidden colors at all.
private theorem exists_available_color (color : Fin M → Fin (g + 1)) (i : Fin M) :
    ∃ a : Fin (g + 1), ∀ j, j ≠ i → a = color j →
      Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j)) := by
  let neighbors := (Finset.univ.erase i).filter fun j ↦
    ¬ Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j))
  have hcard : (neighbors.image color).card < (Finset.univ : Finset (Fin (g + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (Finset.card_image_le.trans (H.layout.degree_le i))
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨a, fun j hji he ↦ ?_⟩
  by_contra hd
  exact ha (Finset.mem_image.mpr
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hd⟩, he.symm⟩)

/-- Distinct occurrences with the same color have disjoint declared supports. No merging
of repeated checks and no promise about the input matrices is needed. -/
theorem exists_disjoint_coloring :
    ∃ color : Fin M → Fin (g + 1), ∀ i j, i ≠ j → color i = color j →
      Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j)) := by
  have aux (S : Finset (Fin M)) :
      ∃ color : Fin M → Fin (g + 1), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → color i = color j →
        Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ ↦ 0, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
    | @insert x S hx ih =>
      obtain ⟨color, hc⟩ := ih
      obtain ⟨a, ha⟩ := exists_available_color H color x
      refine ⟨Function.update color x a, fun i hi j hj hij he ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [Function.update_self, Function.update_of_ne hij.symm] at he
        exact ha j hij.symm he
      rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [Function.update_of_ne hij, Function.update_self] at he
        exact (ha i hij he.symm).symm
      -- Updating the new row leaves both old colors untouched.
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hx),
        Function.update_of_ne (ne_of_mem_of_not_mem hj hx)] at he
      exact hc i hi j hj hij he
  obtain ⟨color, hc⟩ := aux Finset.univ
  exact ⟨color, fun i j ↦ hc i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

/-- A disjoint color can be measured jointly. A row need not be disjoint from itself:
on the diagonal the same embedded operator commutes with itself. -/
theorem commute_of_same_color {color : Fin M → Fin (g + 1)}
    (hc : ∀ i j, i ≠ j → color i = color j →
      Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j)))
    (i j : Fin M) (he : color i = color j) :
    Commute (embedProjector (H.layout.wires i) (H.term i)).1
      (embedProjector (H.layout.wires j) (H.term j)).1 := by
  rcases eq_or_ne i j with rfl | h
  · exact Commute.refl _
  · exact commute_ensemble_of_disjoint H (hc i j h he)

end SpectralSoundness.Repetition

end
