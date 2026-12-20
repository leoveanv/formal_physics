/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import SpectralSoundness.Reduction.Preprocessing

/-!
# Incidence on the padded active square

The walk needs side at least two, even for one active wire. Only the sorted table of active
addresses is laid out in the square. Row indices still refer to the original occurrences;
scalar rows contribute empty supports. This keeps both multiplicities and the input denominator.

* `activeSide_sq_le` bounds the area by four times the smaller of the register and port budgets.
* `squareWire` puts dense addresses in row-major order, with the column varying fastest.
* `squareSupport` sends each row through the same injection. Pulling back along it preserves
  incidence and disjointness, so the walk and the coloring use the same overlap information.
* `square_incident_count_le` also covers padding vertices, where the count is zero.
-/

public section

namespace SpectralSoundness.Input

open Complexity

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Round up the square root of the active count, enforcing the walk's minimum side. -/
@[expose] def activeSide : ℕ := max 2 (ceilRoot (activeWires H).length)

/-- The square has a side admissible for the unit-shear walk. -/
theorem two_le_activeSide : 2 ≤ activeSide H := le_max_left ..

/-- The square has room for every active address. -/
theorem activeWires_le_activeSide_sq : (activeWires H).length ≤ activeSide H ^ 2 :=
  (le_ceilRoot_sq _).trans (Nat.pow_le_pow_left (le_max_right ..) _)

/-- No smaller side satisfies both the walk and the capacity requirements. -/
theorem activeSide_le {m : ℕ} (hm : 2 ≤ m) (ha : (activeWires H).length ≤ m ^ 2) :
    activeSide H ≤ m := by
  refine max_le hm ?_
  have hs := Nat.sqrt_le_sqrt ha
  rw [Nat.sqrt_eq'] at hs
  unfold ceilRoot
  split
  · exact hs
  · rename_i h
    refine Nat.lt_of_le_of_ne hs fun he ↦ h ?_
    rw [sq] at ha
    exact le_antisymm (Nat.sqrt_le _) (by rwa [he])

/-- The side-two convention costs at most a factor four even at one active wire. -/
theorem activeSide_sq_le (ha : 0 < (activeWires H).length) :
    activeSide H ^ 2 ≤ 4 * min n (k * H.M) := by
  refine le_trans ?_ (Nat.mul_le_mul_left 4 (le_min (activeWires_le_n H) (activeWires_le_kM H)))
  unfold activeSide
  rcases le_total 2 (ceilRoot (activeWires H).length) with h | h
  · rw [max_eq_right h]
    exact ceilRoot_sq_le _ ha
  · rw [max_eq_left h]
    change 4 ≤ 4 * (activeWires H).length
    omega

/-- Write the side as a successor twice so the walk's modular coordinates reduce to finite
indices without a positivity parameter. -/
abbrev SquareVertex := ZMod (activeSide H - 2 + 2) × ZMod (activeSide H - 2 + 2)

/-- The number of walk vertices is exactly the padded area. -/
theorem card_squareVertex : Fintype.card (SquareVertex H) = activeSide H ^ 2 := by
  rw [Fintype.card_prod, ZMod.card, Nat.sub_add_cancel (two_le_activeSide H), sq]

/-- Any retained occurrence suffices to bound the site count by both input budgets. -/
theorem card_squareVertex_le (hJ : 0 < (nonemptyIndices H).length) :
    Fintype.card (SquareVertex H) ≤ 4 * min n (k * H.M) := by
  rw [card_squareVertex]
  exact activeSide_sq_le H (activeWires_pos H hJ)

/-- Fill the square by quotient and remainder of the dense address, leaving a suffix unused. -/
@[expose] def squareWire : Fin (activeWires H).length ↪ SquareVertex H :=
  let m := activeSide H - 2 + 2
  have h : (activeWires H).length ≤ m * m := by
    rw [show m = activeSide H from Nat.sub_add_cancel (two_le_activeSide H), ← sq]
    exact activeWires_le_activeSide_sq H
  (Fin.castLEEmb h).trans (finProdFinEquiv (m := m) (n := m)).symm.toEmbedding

/-- The first coordinate is the row and the second is the column. -/
theorem squareWire_val (x : Fin (activeWires H).length) :
    ((squareWire H x).1.val, (squareWire H x).2.val) =
      (x.val / activeSide H, x.val % activeSide H) := by
  change (x.val / (activeSide H - 2 + 2), x.val % (activeSide H - 2 + 2)) = _
  rw [Nat.sub_add_cancel (two_le_activeSide H)]

/-- Ordered placement of the original ports, with no change of the local basis order. -/
@[expose] def squarePlace (i : Fin H.M) : Fin (H.arity i).val ↪ SquareVertex H :=
  (reindexedPlace H i).trans (squareWire H)

/-- Ports on different occurrences coincide exactly when their original wire names do. -/
theorem squarePlace_eq_iff {i j : Fin H.M} (p : Fin (H.arity i).val) (q : Fin (H.arity j).val) :
    squarePlace H i p = squarePlace H j q ↔ H.layout.wires i p = H.layout.wires j q := by
  rw [← reindexedPlace_trans H i, ← reindexedPlace_trans H j]
  exact (squareWire H).injective.eq_iff.trans (activeWire H).injective.eq_iff.symm

/-- A row's declared wires in the compressed register, before padding. -/
@[expose] def activeSupport (i : Fin H.M) : Finset (Fin (activeWires H).length) :=
  Finset.univ.map (reindexedPlace H i)

/-- Declared support on walk vertices, indexed by occurrence rather than by literal. -/
@[expose] def squareSupport (i : Fin H.M) : Finset (SquareVertex H) :=
  (activeSupport H i).map (squareWire H)

/-- The embedded support is exactly the range of the ordered port placement. -/
theorem squareSupport_eq_map (i : Fin H.M) :
    squareSupport H i = Finset.univ.map (squarePlace H i) := Finset.map_map ..

/-- Each declared port contributes a different vertex. -/
theorem card_squareSupport (i : Fin H.M) : (squareSupport H i).card = (H.arity i).val := by
  rw [squareSupport_eq_map, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Restoring the original wire names recovers the declared support, even for a scalar row. -/
theorem activeSupport_map_activeWire (i : Fin H.M) :
    (activeSupport H i).map (activeWire H) = termWires H i := by
  rw [activeSupport, Finset.map_map, reindexedPlace_trans, termWires]

/-- A dense address has exactly its original incident rows on the square. -/
theorem squareWire_mem_squareSupport (i : Fin H.M) (x : Fin (activeWires H).length) :
    squareWire H x ∈ squareSupport H i ↔ activeWire H x ∈ termWires H i := by
  rw [squareSupport, ← activeSupport_map_activeWire, Finset.mem_map', Finset.mem_map']

/-- Padding neither creates nor deletes an overlap between occurrences. -/
theorem disjoint_squareSupport_iff (i j : Fin H.M) :
    Disjoint (squareSupport H i) (squareSupport H j) ↔
      Disjoint (termWires H i) (termWires H j) := by
  rw [squareSupport, squareSupport, ← activeSupport_map_activeWire,
    ← activeSupport_map_activeWire, Finset.disjoint_map, Finset.disjoint_map]

/-- A walk vertex belongs to at most one more row than the input overlap bound. -/
theorem square_incident_count_le (x : SquareVertex H) :
    (Finset.univ.filter fun i ↦ x ∈ squareSupport H i).card ≤ din + 1 := by
  by_cases hx : ∃ a, squareWire H a = x
  · obtain ⟨a, rfl⟩ := hx
    simp only [squareWire_mem_squareSupport]
    exact incident_count_le H _
  -- No row can use a padding vertex.
  · have h (i : Fin H.M) : x ∉ squareSupport H i := by
      intro hi
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi
      exact hx ⟨a, ha⟩
    simp [h]

end SpectralSoundness.Input

end
