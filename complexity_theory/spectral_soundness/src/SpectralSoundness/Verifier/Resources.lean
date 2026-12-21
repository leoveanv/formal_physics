/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Tuple

/-!
# Size of the repeated verifier and its padded history

The threshold table has m² interior updates, each a controlled NOT and two
Toffolis. This costs three gates and eight port occurrences per update.
The first column uses m + 1 NOTs, and one controlled NOT copies the answer.

* `program_length` counts all elementary steps, including the disjoint copies.
* `program_operands` counts the fresh targets needed by routing.
* `size_bound` bounds the padded history size in the input length and m.
  Each fresh target adds both a work wire and a routing step, so the quadratic
  coefficient is one for scratch, three for gates and twice eight for ports.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix Compute
open scoped Matrix

private theorem update_length {d m : ℕ} (q : Fin d) (i j : Fin m) :
    (update q i j).length = 3 := rfl

private theorem update_operands {d m : ℕ} (q : Fin d) (i j : Fin m) :
    operands (update q i j) = 8 := rfl

private theorem operands_append {d : ℕ} (xs ys : List (Step d)) :
    operands (xs ++ ys) = operands xs + operands ys := by
  rw [operands, List.map_append, List.sum_append]
  rfl

-- Flattening preserves multiplicity, even when several blocks use the same ports.
private theorem operands_flat_map {α : Type} {d : ℕ} (xs : List α) (f : α → List (Step d)) :
    operands (xs.flatMap f) = (xs.map fun x ↦ operands (f x)).sum := by
  rw [operands, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

-- Placement changes the wire indices but not the symbol determining the arity.
private theorem operands_place {d n : ℕ} (f : Fin d ↪ Fin n) (xs : List (Step d)) :
    operands (xs.map (Step.place f)) = operands xs := by
  rw [operands, List.map_map]
  rfl

private theorem column_operands (m d : ℕ) :
    operands ((List.finRange (m + 1)).map fun i ↦ flip (cell d i 0)) = m + 1 := by
  rw [operands, List.map_map]
  change ((List.finRange (m + 1)).map fun _ ↦ 1).sum = m + 1
  rw [List.map_const', List.sum_replicate_nat, List.length_finRange, mul_one]

private theorem output_operands {d : ℕ} (a z : Fin d) (h : a ≠ z) :
    operands [addBit a z h] = 2 := rfl

/-- Number of elementary gates before routing, with each original gate repeated m times. -/
theorem program_length (m : ℕ) (hm : 0 < m) (V : Circuit) :
    (program m hm V).length = m * V.gates.length + 3 * m ^ 2 + m + 2 := by
  simp only [program, copies, gates, interior, List.length_append, List.length_flatMap,
    List.length_map, List.length_cons, List.length_nil, update_length, List.map_const',
    List.sum_replicate_nat, List.length_finRange]
  ring

/-- Number of moves required when routing every elementary operand to its own fresh wire. -/
theorem program_operands (m : ℕ) (hm : 0 < m) (V : Circuit) :
    operands (program m hm V) = m * operands V.gates + 8 * m ^ 2 + m + 3 := by
  simp only [program, copies, gates, interior, operands_append, operands_flat_map,
    operands_place, update_operands, column_operands, output_operands,
    List.map_const', List.sum_replicate_nat, List.length_finRange]
  ring

/-- The unary verifier description pays for the repeated circuit, including all routing moves,
the idle prefix of length D + K and the final padding to eight sites per clock position. -/
theorem size_bound (m : ℕ) (hm : 0 < m) (V : Circuit) (K : ℕ)
    (bound : V.wires + V.gates.length + operands V.gates ≤ V.encode.length) :
    let gs := program m hm V
    let D := size m V.wires + operands gs
    let T := D + K + gs.length + operands gs
    8 * (T + 1) ≤ 8 * (20 + K) * (V.encode.length + m + 1) ^ 2 := by
  dsimp only
  rw [program_length, program_operands, size, scratch]
  -- Each source port is charged twice, once in D and once in the routed gate list.
  calc
    _ = 8 * (m * (V.wires + V.gates.length + 2 * operands V.gates) +
        20 * m ^ 2 + 5 * m + 11 + K) := by ring
    _ ≤ 8 * (m * (2 * V.encode.length) + 20 * m ^ 2 + 5 * m + 11 + K) := by
      gcongr
      omega
    _ ≤ _ := by
      ring_nf
      omega

end SpectralSoundness.Verifier.Vote

end
