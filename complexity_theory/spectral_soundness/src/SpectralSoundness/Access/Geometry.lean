/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Prefetch
public import SpectralSoundness.Access.Retained
public import SpectralSoundness.Access.Colors
public import SpectralSoundness.Access.Metadata
import SpectralSoundness.Access.Support
import SpectralSoundness.Access.Square
import SpectralSoundness.Access.Power
import SpectralSoundness.Access.Prices

/-!
# Computing geometry from the unpadded description

The side and the port lists come from records actually present on the
compact tape. The eight labeled square actions and support adjacency
compute the integer graph. Fixed powers and a final product compute both
the slot table and the square counts. The price scan uses the same latter
table for filtering and for the integer numerators.

The program for geometry needs neither the input entry machine nor the
precision. The prefetch program uses the same retained positions to issue
the two ordered batches of literal calls. No program is given an auxiliary
representation of the underlying semantic instance.

* `site_tally` and `slot_cells` recover the size and routing multiplicities.
* `physical_prices` and `active_geometry` produce the ordered weights and supports.
-/

public section

namespace SpectralSoundness.Access

open Generator Compute Input Schedule

variable (k Δ j : ℕ)

/-- The physical square can be enumerated in unary, even if the input bound cannot. -/
theorem site_tally : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ tally a.sites) :=
  (retained_side k Δ).tally_pow 2

/-- All the greedy colors are computed without iterating over omitted scalars. -/
theorem color_tally : Feasible (Active.tape (k := k) (Δ := Δ))
    (fun a ↦ series tally a.colors) :=
  retained_colors (retained_ports k Δ)

/-- Read any actual slot multiplicity at a supplied pair of site counters. -/
theorem slot_cells :
    Feasible (cellInput (size := Active.sites) (Active.tape (k := k) (Δ := Δ)))
      (cellOutput (size := Active.sites) (fun a ↦ walkCounts a.canonical j)) := by
  have side := retained_side k Δ
  have graph := support_cells (retained_ports k Δ) side (base_cells side)
  exact weighted_cells (site_tally k Δ) graph (degree k Δ) (2 ^ j)

/-- Materialize all ordered price records and the exact common denominator. -/
theorem physical_prices :
    Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ priceBits (priceTable a.canonical j)) := by
  have slots := slot_cells k Δ j
  have pair := multiply_cells (site_tally k Δ) slots slots
  unfold priceTable
  have pair_eq : (fun a : Active k Δ ↦ (walkTables a.canonical j).pairs.matrix) =
      fun a ↦ walkCounts a.canonical j * walkCounts a.canonical j :=
    funext fun a ↦ walkTables_pairs a.canonical j
  refine build_prices (N := Active.sites) (T := fun a ↦ walkTables a.canonical j)
    (Δ + 2) (fieldSize k Δ j) (site_tally k Δ) ?_
  unfold Active.sites
  rw [pair_eq]
  exact pair

/-- A fixed bit program computes the unconditional table of ordered ports and
weights on every active description. -/
theorem active_geometry {j : ℕ} (hj : 0 < j) :
    ∃ geom : PolyTime, ∀ a : Active k Δ,
      let o := packetOutput a.canonical hj
      ∃ (den : ℕ) (num : Fin o.count → ℕ), 0 < den ∧
        (∀ i, o.checks.weight i = (num i : ℝ) / den) ∧
        call geom a.tape = some (metadata o den num) :=
  active_metadata hj (retained_side k Δ) (physical_prices k Δ j)

/-- One program can ask for all required literal entries at the two guarded
precisions without knowing the entry reader or its interpretation. -/
theorem active_printer :
    Feasible (Selection.tape (k := k) (Δ := Δ) (j := j)) (fun s ↦ queries s.demands) :=
  prefetch j (retained_ports k Δ) (retained_literals k Δ)

end SpectralSoundness.Access

end
