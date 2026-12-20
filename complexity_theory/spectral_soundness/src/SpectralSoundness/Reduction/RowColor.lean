/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Finset.Max
public import SpectralSoundness.Reduction.Incidence

/-!
# First-available coloring of row occurrences

For each input row, remove from the palette the colors of all earlier rows meeting it.
At most `din` colors disappear, so a palette of size `din + 1` always has a least remaining
color. The test compares only declared port sets, not the ambient register or the matrices.

* `rowColorPrefix` updates one occurrence at a time. Scalar rows meet nothing, so they
  neither block a color nor change the colors on the nonempty subsequence.
* `rowColor_isLeast` characterizes the choice using the final colors of earlier rows.
* `disjoint_squareSupport_of_rowColor_eq` lets one color check use all its rows at once.
  In particular, different copies of the same nonempty row must get different colors.
-/

public section

namespace SpectralSoundness.Input

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Earlier conflicts are indices, so equal literals at different positions remain distinct. -/
@[expose] def earlierOverlaps (i : Fin H.M) : Finset (Fin H.M) :=
  Finset.univ.filter fun j ↦ j < i ∧ ¬ Disjoint (termWires H i) (termWires H j)

/-- Restricting the input overlap graph to predecessors can only lower the degree. -/
theorem card_earlierOverlaps_le (i : Fin H.M) : (earlierOverlaps H i).card ≤ din := by
  refine le_trans (Finset.card_le_card ?_) (H.layout.degree_le i)
  intro j hj
  obtain ⟨hj, hlt, hmeet⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hlt.ne, hj⟩, hmeet⟩

/-- Only colors on earlier conflicting rows matter; unprocessed entries are never consulted. -/
@[expose] def availableColors (i : Fin H.M) (colors : Fin H.M → Fin (din + 1)) :
    Finset (Fin (din + 1)) :=
  Finset.univ \ (earlierOverlaps H i).image colors

/-- Each predecessor excludes at most one color, leaving at least one choice. -/
theorem availableColors_nonempty (i : Fin H.M) (colors : Fin H.M → Fin (din + 1)) :
    (availableColors H i colors).Nonempty := by
  apply Finset.sdiff_nonempty_of_card_lt_card
  rw [Finset.card_univ, Fintype.card_fin]
  exact Nat.lt_succ_of_le (Finset.card_image_le.trans (card_earlierOverlaps_le H i))

/-- Process the first `t` occurrences in order. The initial zeros are irrelevant because a
step only reads positions strictly below the current one. -/
@[expose] def rowColorPrefix : ℕ → Fin H.M → Fin (din + 1)
  | 0 => fun _ ↦ 0
  | t + 1 =>
    let colors := rowColorPrefix t
    if ht : t < H.M then
      let i := (⟨t, ht⟩ : Fin H.M)
      Function.update colors i ((availableColors H i colors).min'
        (availableColors_nonempty H i colors))
    else colors

/-- Greedy assignment on the entire occurrence list, restricted as needed to nonempty rows. -/
@[expose] def rowColor : Fin H.M → Fin (din + 1) := rowColorPrefix H H.M

-- A later step writes a different entry, so the color at an earlier index is permanent.
private theorem prefix_stable (i : Fin H.M) {t u : ℕ} (hi : i.val < t) (htu : t ≤ u) :
    rowColorPrefix H u i = rowColorPrefix H t i := by
  induction u, htu using Nat.le_induction with
  | base => rfl
  | succ u hu ih =>
    rw [rowColorPrefix]
    dsimp only
    split
    · rename_i h
      have hne : i ≠ ⟨u, h⟩ := Fin.ne_of_val_ne (hi.trans_le hu).ne
      rw [Function.update_of_ne hne, ih]
    · exact ih

/-- Each row gets precisely the least color unused by its earlier conflicting occurrences. -/
theorem rowColor_isLeast (i : Fin H.M) :
    IsLeast (↑(availableColors H i (rowColor H)) : Set (Fin (din + 1))) (rowColor H i) := by
  -- The finished table agrees with the prefix on every consulted entry.
  have he : availableColors H i (rowColor H) = availableColors H i (rowColorPrefix H i.val) := by
    unfold availableColors
    congr 1
    apply Finset.image_congr
    intro j hj
    exact prefix_stable H j (Finset.mem_filter.mp hj).2.1 i.isLt.le
  rw [he, rowColor, prefix_stable H i (Nat.lt_succ_self _) i.isLt]
  rw [rowColorPrefix, dite_eq_left i.isLt, Function.update_self]
  exact Finset.isLeast_min' _ _

-- Orient an overlap toward the later row, whose palette excludes the earlier color.
private theorem disjoint_of_lt {i j : Fin H.M} (hlt : i < j)
    (he : rowColor H i = rowColor H j) : Disjoint (termWires H i) (termWires H j) := by
  by_contra h
  have hi : i ∈ earlierOverlaps H j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, fun hd ↦ h hd.symm⟩
  exact (Finset.mem_sdiff.mp (rowColor_isLeast H j).1).2 (Finset.mem_image.mpr ⟨i, hi, he⟩)

/-- Distinct rows of a single color have disjoint declared input supports. -/
theorem disjoint_termWires_of_rowColor_eq {i j : Fin H.M} (hne : i ≠ j)
    (he : rowColor H i = rowColor H j) : Disjoint (termWires H i) (termWires H j) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact disjoint_of_lt H h he
  · exact (disjoint_of_lt H h he.symm).symm

/-- The same coloring separates the square supports used by a logical color check. -/
theorem disjoint_squareSupport_of_rowColor_eq {i j : Fin H.M} (hne : i ≠ j)
    (he : rowColor H i = rowColor H j) : Disjoint (squareSupport H i) (squareSupport H j) :=
  (disjoint_squareSupport_iff H i j).mpr (disjoint_termWires_of_rowColor_eq H hne he)

end SpectralSoundness.Input

end
