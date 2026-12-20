/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card

/-!
# Ordered supports and occurrence overlap

The overlap bound counts other row indices whose declared supports meet a given row.
Repeated occurrences therefore count separately, even when their matrices agree. A scalar
row has no ports, so its support meets no other row. This is the geometry relevant to
coloring checks into families with disjoint supports.

* `LocalLayout` records an ordered injection for each row and an upper bound `g` on its
  overlap count. The bound is not a color count, and the layout does not choose a coloring.

This layout is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

@[expose] public section

namespace SpectralSoundness

/-- Ordered local wire assignments for `M` checks on `n` sites with interaction degree at most
`g`. Each check `i` acts on `arity i` distinct wires via `wires i`, and at most `g`
other checks share a wire with check `i`. -/
structure LocalLayout (n M g : ℕ) (arity : Fin M → ℕ) where
  /-- Ordered placement of the ports into distinct global sites. -/
  wires (i : Fin M) : Fin (arity i) ↪ Fin n
  /-- At most g other occurrences touch the support of occurrence i. -/
  degree_le (i : Fin M) :
    ((Finset.univ.erase i).filter fun j ↦
      ¬ Disjoint (Finset.univ.map (wires i)) (Finset.univ.map (wires j))).card ≤ g

end SpectralSoundness

end
