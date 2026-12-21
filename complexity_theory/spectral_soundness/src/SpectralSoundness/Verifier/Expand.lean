/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print

/-!
# Preparing the routing scan

The router needs an event stream and a table of physical locations. Each gate record
already contains its ordered ports, so the expansion needs no separate register width.

* `expand_bits` counts the concatenated port records for the spare budget. A second
  scan copies each gate with an application tag and tags its ports as moves.
* `start_bits` pairs a zero use count with the increasing list of all locations,
  including the spares.
-/

public section

namespace SpectralSoundness.Verifier.Routing

open Compute History

-- The width in the index never enters the tape: each call reads only a step record.
private theorem scan_steps {I : Type} {x : I → Bits} {d : I → ℕ}
    {gs : (i : I) → List (Step (d i))}
    (h : Feasible x (fun i ↦ stepBits (gs i)))
    (f : ∀ {w : ℕ}, Step w → Bits)
    (step : Feasible (fun s : (w : ℕ) × Step w ↦ s.2.bits) (fun s ↦ f s.2)) :
    Feasible x (fun i ↦ (gs i).flatMap f) := by
  let rows i := (gs i).map fun g ↦ (⟨d i, g⟩ : (w : ℕ) × Step w)
  have input : Feasible x (fun i ↦ series (fun s ↦ s.2.bits) (rows i)) := by
    refine h.congr fun i ↦ ?_
    simp only [stepBits, series, rows, List.flatMap_map]
  refine (input.flat_map_list (f := fun _ s ↦ f s.2) ?_).congr ?_
  · exact (Feasible.id _).snd.trans
      (step.reindex fun v : (i : I) × {s // s ∈ rows i} ↦ v.2.val)
  · intro i
    simp only [rows, List.flatMap_map]

-- Tag the original record once, then tag each operand without changing its position.
private theorem event_block :
    Feasible (fun s : (w : ℕ) × Step w ↦ s.2.bits)
      (fun s ↦ series Event.bits (events s.2)) := by
  have gate := Feasible.id fun s : (w : ℕ) × Step w ↦ s.2.bits
  have moves := gate.snd.map_list (out := fun n ↦ true :: tally n)
    (f := fun _ ↦ id) ((Feasible.id _).snd.cons true)
  refine ((gate.cons false).pair moves).congr fun s ↦ ?_
  rw [events, series_cons, List.map_id]
  simp only [Timeline.workPorts, series, List.ofFn_eq_map, List.flatMap_map, Event.bits]

/-- Print each application and its moves, charging one fresh target per operand occurrence. -/
theorem expand_bits {I : Type} {x : I → Bits} {d : I → ℕ}
    {gs : (i : I) → List (Step (d i))}
    (h : Feasible x (fun i ↦ stepBits (gs i))) :
    Feasible x (fun i ↦ expanded (gs i)) := by
  have ports : Feasible x (fun i ↦ series tally ((gs i).flatMap Timeline.workPorts)) := by
    refine (scan_steps h (fun g ↦ series tally (Timeline.workPorts g))
      (Feasible.id _).snd).congr fun i ↦ ?_
    exact List.flatMap_assoc.symm
  refine Feasible.pair (ports.count_list.congr ?_) ?_
  · intro i
    simp only [List.length_flatMap, Timeline.workPorts, List.length_ofFn, operands]
  · refine (scan_steps h (fun g ↦ series Event.bits (events g)) event_block).congr fun i ↦ ?_
    exact List.flatMap_assoc.symm

/-- At time zero all original and spare locations are fixed and no target has been used. -/
theorem start_bits {I : Type} {x : I → Bits} {d n : I → ℕ}
    (D : Feasible x (fun i ↦ tally (d i))) (N : Feasible x (fun i ↦ tally (n i))) :
    Feasible x (fun i ↦ (start (d i) (n i)).bits) := by
  refine (Feasible.const x (tally 0)).pair ((D.tally_add N).range.congr fun i ↦ ?_)
  apply congrArg (series tally)
  apply List.ext_getElem
  · rw [List.length_range, List.length_ofFn]
  · intro j hj hk
    rw [List.getElem_range, List.getElem_ofFn]
    rfl

end SpectralSoundness.Verifier.Routing

end
