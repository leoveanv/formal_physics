/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Rows
public import SpectralSoundness.Reduction.EncodeInput
public import SpectralSoundness.Reduction.Preprocessing
import Mathlib.Data.List.FinRange

/-!
# From a typed instance to the two raw passes

Erase the port bounds but keep both finite enumerations: occurrence order determines row order,
and port order determines how a literal acts. No enumeration of the ambient register is needed.

* `encodeInput_eq_inputBits` identifies the tape bit for bit, including the original count.
  `inputRows_arity` and `inputRows_canonical` discharge the bounds and scalar convention.
* `generatorActive_inputRows` uses strict sorting and equality of membership to identify the
  dictionary. Consequently each raw lookup is exactly the index in `Input.reindexedPlace`.
* `rowTable_inputRows` and `scalarOne_inputRows` identify the two results of treating empty
  rows separately. No test on the word can discard a positive-arity occurrence.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Input

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Forget the port bounds of one occurrence without changing its order or literal bits. -/
@[expose] def inputRow (i : Fin H.M) : Row where
  wires := (List.finRange (H.arity i).val).map fun j ↦ (H.layout.wires i j).val
  word := H.word i

/-- Raw records in tape order, including all scalar and repeated occurrences. -/
@[expose] def inputRows : List Row := (List.finRange H.M).map (inputRow H)

/-- The input count is taken before filtering by arity. -/
theorem inputRows_length : (inputRows H).length = H.M := by
  rw [inputRows, List.length_map, List.length_finRange]

/-- Every raw row fits the command compiled with locality bound `k`. -/
theorem inputRows_arity (r : Row) (hr : r ∈ inputRows H) : r.wires.length ≤ k := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  simpa only [inputRow, List.length_map, List.length_finRange] using
    Nat.le_of_lt_succ (H.arity i).isLt

/-- The promise on positive-arity words is irrelevant to the one-bit scalar convention. -/
theorem inputRows_canonical : CanonicalScalars (inputRows H) := by
  intro r hr empty
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  have zero : (H.arity i).val = 0 := by
    simpa only [inputRow, List.length_map, List.length_finRange, List.length_nil] using
      congrArg List.length empty
  simpa only [inputRow, ite_eq_left zero] using H.valid i

/-- The raw tape is the specified input serialization, not a separately supplied encoding. -/
theorem encodeInput_eq_inputBits : encodeInput H = inputBits n (inputRows H) := by
  rw [inputBits, inputRows_length]
  simp only [encodeInput, inputRows, inputRow, headerBits, Row.encode, encodeFrame,
    List.ofFn_eq_map, List.flatMap_def, List.map_map, Function.comp_def, List.length_map,
    List.length_finRange, gammaEncode]

/-- The machine's scalar predicate is exactly the preprocessing predicate on typed rows. -/
theorem scalarOne_inputRows : (inputRows H).any Row.scalarOne = hasScalarOne H := by
  simp only [inputRows, List.any_map, Function.comp_def, Row.scalarOne, inputRow,
    List.length_map, List.length_finRange, hasScalarOne]

/-- The sorted dictionary contains exactly the active original names, even with idle wires. -/
theorem generatorActive_inputRows : generatorActive (inputRows H) = activeWires H := by
  apply (generatorActive_sorted _).eq_of_mem_iff
    (List.sortedLT_iff_pairwise.mpr (activeWires_sorted H))
  intro w
  rw [mem_generatorActive, mem_activeWires]
  simp [inputRows, inputRow, List.mem_finRange]

/-- Filtering after erasure keeps the same indices and does not deduplicate equal rows. -/
theorem generatorData_inputRows :
    generatorData (inputRows H) = (nonemptyIndices H).map (inputRow H) := by
  simp only [generatorData, inputRows, List.filter_map, Function.comp_def, inputRow,
    List.length_map, List.length_finRange, nonemptyIndices]

/-- Each lookup uses the dense port embedding, and the final number packs the entire word. -/
theorem reindex_inputRow (i : Fin H.M) :
    (inputRow H i).reindex (activeWires H) = reindexedRow H i := by
  simp only [Row.reindex, inputRow, List.length_map, List.length_finRange,
    List.map_map, Function.comp_def, reindexedRow]
  rfl

/-- The machine table retains the specified list order and all positive-arity multiplicities. -/
theorem rowTable_inputRows : rowTable (inputRows H) = reindexedRows H := by
  rw [rowTable, generatorData_inputRows, generatorActive_inputRows, List.map_map]
  exact List.map_congr_left fun i _ ↦ reindex_inputRow H i

end SpectralSoundness.Generator

end
