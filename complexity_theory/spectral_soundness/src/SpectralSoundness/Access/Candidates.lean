/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Context

/-!
# Positional access to candidate rows

The color selector needs the ordered operands of each retained occurrence and
a list of positions to visit. The number of port records on the compact tape
pays for the scan; the original occurrence count may include a large omitted
scalar suffix. At each position the program checks the retained color and
reads the walk count from the first port to the requested site.

* `port_bits` retrieves every port in the order used by the physical layout.
* `candidate_bits` emits the surviving row numbers in scan order, without
  identifying occurrences that happen to carry identical literals.
-/

public section

namespace SpectralSoundness.Access

open Compute Physical Generator

variable {k Δ : ℕ} {I : Type} {x : I → Bits} {a : I → Active k Δ}

/-- Read the requested positive occurrence in operand order. Each address is
the binary index of a physical site, not its original ambient wire name. -/
theorem port_bits (j : ℕ) {r : (i : I) → Fin (a i).rows.length}
    (tape : Feasible x (fun i ↦ (a i).tape)) (pos : Feasible x (fun i ↦ tally (r i).val)) :
    Feasible x (fun i ↦ series Nat.bits (List.ofFn fun u ↦
      (((layout (a i) j).row (r i)).ports u).val)) := by
  have ports := tape.trans ((retained_ports k Δ).reindex a)
  refine (ports.get_list pos (fun i ↦ by
    rw [Active.ports, List.length_map]
    exact (r i).isLt)).congr fun i ↦ ?_
  simp only [Active.ports, List.getElem_map]
  rfl

-- Only a physical coordinate is expanded to unary. The square size pays for that counter.
private theorem first_wire_tally (j : ℕ) {r : (i : I) → Fin (a i).rows.length}
    (tape : Feasible x (fun i ↦ (a i).tape)) (pos : Feasible x (fun i ↦ tally (r i).val)) :
    Feasible x (fun i ↦ tally ((layout (a i) j).firstWire (r i)).val) := by
  have ports := port_bits j (r := r) tape pos
  have size := tape.trans ((site_tally k Δ).reindex a)
  refine Feasible.to_tally ?_ (size.tally_bound.of_le fun i ↦
    ((layout (a i) j).firstWire (r i)).isLt.le)
  refine (ports.get_list (.const x (tally 0)) (fun i ↦ by
    rw [List.length_ofFn]
    exact ((layout (a i) j).row (r i)).positive)).congr fun i ↦ ?_
  rw [List.getElem_ofFn]
  rfl

-- The two tests use the same retained position even when some literal words coincide.
private theorem candidate_test (j : ℕ) {r : (i : I) → Fin (a i).rows.length}
    {w : (i : I) → Fin (a i).sites} {c : I → Fin (Δ + 1)}
    (tape : Feasible x (fun i ↦ (a i).tape)) (pos : Feasible x (fun i ↦ tally (r i).val))
    (site : Feasible x (fun i ↦ tally (w i).val))
    (color : Feasible x (fun i ↦ tally (c i).val)) :
    Feasible x (fun i ↦ [decide ((layout (a i) j).color (r i) = c i ∧
      0 < (layout (a i) j).count ((layout (a i) j).firstWire (r i)) (w i))]) := by
  have colors := tape.trans ((color_tally k Δ).reindex a)
  have entry : Feasible x (fun i ↦ tally ((layout (a i) j).color (r i)).val) := by
    refine (colors.get_list pos (fun i ↦ by
      rw [Active.colors, List.length_map]
      exact (r i).isLt)).congr fun i ↦ ?_
    simp only [Active.colors, List.getElem_map]
    rfl
  have wire := first_wire_tally j (r := r) tape pos
  have count : Feasible x (fun i ↦
      ((layout (a i) j).count ((layout (a i) j).firstWire (r i)) (w i)).bits) := by
    refine ((tape.pair (wire.pair site)).trans ((slot_cells k Δ j).reindex
      fun i : I ↦ ⟨a i, (layout (a i) j).firstWire (r i), w i⟩)).congr fun i ↦ ?_
    exact congrArg Nat.bits (walkCounts_eq_slotCount (a i).canonical j _ _)
  have positive := (Feasible.const x (0 : ℕ).bits).lt count
  refine ((entry.tally_eq color).select positive (.const x [false])).congr fun i ↦ ?_
  simp only [Fin.val_inj]
  split <;> rename_i h <;> simp only [h, true_and, false_and, decide_false]

-- An empty reply skips a position, whereas a framed zero still identifies row zero.
private theorem filtered_series {m : ℕ} (p : Fin m → Bool) (l : List (Fin m)) :
    series tally ((l.filter p).map Fin.val) =
      (l.map fun r ↦ if p r then frame (tally r.val) else []).flatten := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.filter_cons, List.map_cons, List.flatten_cons]
    split
    · rw [List.map_cons, series_cons, ih]
      rfl
    · rw [List.nil_append, ih]

/-- Scan only the positive records, retaining the exact positions of rows of the given
color whose first port has at least one packet at the selected site. -/
theorem candidate_bits (j : ℕ) {w : (i : I) → Fin (a i).sites}
    {c : I → Fin (Δ + 1)}
    (tape : Feasible x (fun i ↦ (a i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val))
    (color : Feasible x (fun i ↦ tally (c i).val)) :
    Feasible x (fun i ↦ series tally (candidates (a i) j (w i) (c i))) := by
  have count : Feasible x (fun i ↦ tally (a i).rows.length) :=
    (tape.trans ((retained_ports k Δ).reindex a)).count_list.congr fun i ↦ by
      rw [Active.ports, List.length_map]
  simp only [candidates, Plan.rowScan, filtered_series, ← List.ofFn_eq_map]
  apply count.concatenate
  let input := fun v : (i : I) × Fin (a i).rows.length ↦ pack (x v.1) (tally v.2.val)
  have read := Feasible.id input
  let base := fun v : (i : I) × Fin (a i).rows.length ↦ v.1
  have keep := candidate_test j (a := a ∘ base) (r := fun v ↦ v.2)
    (w := fun v ↦ w v.1) (c := c ∘ base) (read.fst.trans (tape.reindex base)) read.snd
    (read.fst.trans (site.reindex base)) (read.fst.trans (color.reindex base))
  exact keep.ite read.snd.framed (.nil input)

end SpectralSoundness.Access

end
