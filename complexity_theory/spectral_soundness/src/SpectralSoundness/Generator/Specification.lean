/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Typed

/-!
# Tagged preprocessing tables

The scalar-one case has priority over both other cases. Otherwise the absence of active
addresses selects the zero case. We still transmit both tables in every case: the tag
describes the branch, not a change of format or an instruction to truncate the stream.

* `TableHeader` carries a branch tag, the original two counts and the scalar latch.
* `InputTables.encode` appends two counted blocks, one singleton row per active name and
  one row per positive-arity occurrence. The binary ambient bound never sizes a block.
* `rawTables_inputRows` identifies this raw output with `inputTables`, the specification
  in terms of the typed preprocessing operations. These data are not a list of checks.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Input

/-- Preprocessing distinguishes two scalar outcomes from an instance with active data. -/
inductive TableTag where
  /-- No active names and no scalar-one bit; for typed input all rows are scalar zeros. -/
  | zero
  /-- At least one scalar rejects, even if some rows have positive arity. -/
  | identity
  /-- Some address occurs and there is no scalar rejection. -/
  | active
  deriving DecidableEq

/-- Fixed numeric alphabet for the first gamma code in the stream. -/
@[expose] def TableTag.code : TableTag → ℕ
  | .zero => 0
  | .identity => 1
  | .active => 2

/-- The latch is tested before the size of the dictionary; a scalar one always wins. -/
@[expose] def TableTag.select (scalarOne : Bool) (a : ℕ) : TableTag :=
  if scalarOne then .identity else if a = 0 then .zero else .active

/-- The four fields available after the scan, before the two variable-size blocks. -/
structure TableHeader where
  /-- The branch chosen by the producer, not inferred by the reader. -/
  tag : TableTag
  /-- Original wire bound, including idle wires. -/
  n : ℕ
  /-- Original denominator, including scalar occurrences. -/
  M : ℕ
  /-- Whether the scan encountered any rejecting scalar. -/
  scalarOne : Bool
  deriving DecidableEq

/-- All four fields are sent as gamma numbers, with the Boolean encoded by zero or one. -/
@[expose] def TableHeader.encode (h : TableHeader) : List Bool :=
  gammaEncode h.tag.code ++ gammaEncode h.n ++ gammaEncode h.M ++ gammaEncode h.scalarOne.toNat

/-- A decoded stream stores the two ordered lists, without a witness or an input instance. -/
structure InputTables where
  /-- Metadata retained even in the scalar branches. -/
  header : TableHeader
  /-- Original name at each dense address, in increasing order for a compiled instance. -/
  active : List ℕ
  /-- Arity, dense port indices and sentinel-packed word for each retained occurrence. -/
  rows : List (List ℕ)
  deriving DecidableEq

/-- A fixed header and two length-prefixed tables; names occupy singleton rows. -/
@[expose] def InputTables.encode (t : InputTables) : List Bool :=
  t.header.encode ++ blockBits (t.active.map fun w ↦ [w]) ++ blockBits t.rows

/-- Raw specification using exactly the latch, sorted array and row replay of the two passes. -/
@[expose] def rawTables (n : ℕ) (rows : List Row) : InputTables :=
  let b := rows.any Row.scalarOne
  let names := generatorActive rows
  ⟨⟨TableTag.select b names.length, n, rows.length, b⟩, names, rowTable rows⟩

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Typed target with the original denominator and the exact dense table from preprocessing. -/
@[expose] def inputTables : InputTables :=
  ⟨⟨TableTag.select (hasScalarOne H) (activeWires H).length, n, H.M, hasScalarOne H⟩,
    activeWires H, reindexedRows H⟩

/-- Neither the tag nor any count or address requires additional information about the input. -/
theorem rawTables_inputRows : rawTables n (inputRows H) = inputTables H := by
  simp only [rawTables, inputTables, inputRows_length, scalarOne_inputRows,
    generatorActive_inputRows, rowTable_inputRows]

/-- On typed inputs a clear latch means every deleted scalar carries the canonical zero bit. -/
theorem inputTables_scalarOne_eq_false_iff :
    (inputTables H).header.scalarOne = false ↔
      ∀ i, (H.arity i).val = 0 → H.word i = [false] := by
  change hasScalarOne H = false ↔ _
  rw [← Bool.not_eq_true, scalarOne_iff]
  constructor
  · intro no i hi
    have canonical := inputRows_canonical H (inputRow H i)
      (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩) (by simp [inputRow, hi])
    exact canonical.resolve_right fun one ↦ no ⟨i, hi, one⟩
  · rintro zero ⟨i, hi, one⟩
    rw [zero i hi] at one
    contradiction

/-- A scalar one selects the identity branch even in the presence of positive-arity rows. -/
theorem inputTables_tag_identity_iff :
    (inputTables H).header.tag = .identity ↔ ∃ i, (H.arity i).val = 0 ∧ H.word i = [true] := by
  rw [← scalarOne_iff H]
  simp [inputTables, TableTag.select, ite_eq_iff]

-- A positive arity supplies a first port, so an empty dictionary rules out all such rows.
private theorem no_active_iff :
    (activeWires H).length = 0 ↔ ∀ i, (H.arity i).val = 0 := by
  rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro no i
    by_contra nonzero
    let j : Fin (H.arity i).val := ⟨0, Nat.pos_of_ne_zero nonzero⟩
    exact no _ ((mem_activeWires H _).mpr ⟨i, j, rfl⟩)
  · intro zero x mem
    obtain ⟨i, j, _⟩ := (mem_activeWires H x).mp mem
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt)) (zero i)

/-- The zero branch is syntactic: a positive-arity literal is retained even if it denotes zero. -/
theorem inputTables_tag_zero_iff :
    (inputTables H).header.tag = .zero ↔ ∀ i, (H.arity i).val = 0 ∧ H.word i = [false] := by
  have tag : (inputTables H).header.tag = .zero ↔
      (inputTables H).header.scalarOne = false ∧ (activeWires H).length = 0 := by
    simp [inputTables, TableTag.select, ite_eq_iff]
  rw [tag, inputTables_scalarOne_eq_false_iff, no_active_iff]
  exact ⟨fun ⟨zero, empty⟩ i ↦ ⟨empty i, zero i (empty i)⟩,
    fun h ↦ ⟨fun i _ ↦ (h i).2, fun i ↦ (h i).1⟩⟩

end SpectralSoundness.Generator

end
