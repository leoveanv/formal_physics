/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Specification

/-!
# Restoring occurrences from the numeric blocks

The dense operands are positions in the first block, not original wire names. The last
number in each row encodes the entire literal, including any leading zero bits. Neither
lookup requires a projector or a decision procedure for the literal language.

* `unpackRow_reindexedRow` recovers the ordered operands and literal of one occurrence.
* `unpackRows_inputTables` lifts this result to a list equality, retaining repeated rows.
* `restoreRows_inputTables` fills the shortfall against the original denominator with
  scalar zeros. The active tag guarantees a nonempty prefix and rules out scalar ones.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Input

/-- Traverse a coded list position by position. The decoder need only succeed on the
given list; two positions may have identical codes and identical results. -/
theorem mapM_read_map {α β γ : Type} {write : α → β} {read : β → Option γ}
    {value : α → γ} {xs : List α} (ok : ∀ x ∈ xs, read (write x) = some (value x)) :
    (xs.map write).mapM read = some (xs.map value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.mapM_cons, ok x List.mem_cons_self,
      ih (fun y hy ↦ ok y (List.mem_cons_of_mem _ hy))]
    rfl

/-- Read the positive arity, that many dictionary references, and a single nonzero
sentinel word. Missing names and extra payload numbers are errors. -/
@[expose] def unpackRow (names : List ℕ) : List ℕ → Option Row
  | [] => none
  | a :: body => do
    let [u] := body.drop a | none
    if 0 < a ∧ 0 < u then
      let wires ← (body.take a).mapM fun j ↦ names[j]?
      return ⟨wires, (List.range u.log2).reverse.map u.testBit⟩
    else none

/-- Read the second block against the first, without changing occurrence order. -/
@[expose] def InputTables.unpackRows (t : InputTables) : Option (List Row) :=
  t.rows.mapM (unpackRow t.active)

/-- The only row the active branch is allowed to insert. -/
@[expose] def Row.scalarZero : Row := ⟨[], [false]⟩

/-- Enforce the active header and count bounds before padding. This checks syntax, not
the promise on positive words or the overlap bound on the resulting layout. -/
@[expose] def InputTables.restoreRows (t : InputTables) (n : ℕ) : Option (List Row) := do
  if t.header.tag = .active ∧ t.header.scalarOne = false ∧ t.header.n = n ∧
      0 < t.rows.length ∧ t.rows.length ≤ t.header.M then
    let rows ← t.unpackRows
    return rows ++ List.replicate (t.header.M - t.rows.length) Row.scalarZero
  else none

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Both conditions for active preprocessing follow from the tag alone. -/
theorem inputTables_tag_active_iff :
    (inputTables H).header.tag = .active ↔
      hasScalarOne H = false ∧ 0 < (nonemptyIndices H).length := by
  change TableTag.select _ _ = .active ↔ _
  have pos : 0 < (activeWires H).length ↔ 0 < (nonemptyIndices H).length := by
    refine ⟨fun h ↦ ?_, activeWires_pos H⟩
    exact Nat.pos_of_ne_zero fun zero ↦ by
      have bound := activeWires_le_kJ H
      rw [zero, Nat.mul_zero] at bound
      exact h.not_ge bound
  rw [← pos]
  cases hasScalarOne H <;> simp [TableTag.select, Nat.pos_iff_ne_zero]

/-- Indexing into the supplied dictionary recovers the original port at every position;
the last number decodes by removing precisely its highest bit. -/
theorem unpackRow_reindexedRow (i : Fin H.M) (hi : 0 < (H.arity i).val) :
    unpackRow (activeWires H) (reindexedRow H i) = some (inputRow H i) := by
  let ports := (List.finRange (H.arity i).val).map fun j ↦ (reindexedPlace H i j).val
  have len : ports.length = (H.arity i).val := by
    simp only [ports, List.length_map, List.length_finRange]
  have lookups : ports.mapM (fun j ↦ (activeWires H)[j]?) = some (inputRow H i).wires := by
    apply mapM_read_map
    intro j _
    rw [List.getElem?_eq_getElem (reindexedPlace H i j).isLt]
    exact congrArg (fun w : Fin n ↦ some w.val) (DFunLike.congr_fun (reindexedPlace_trans H i) j)
  change unpackRow _ ((H.arity i).val :: (ports ++ [packedWord (H.word i)])) = _
  rw [unpackRow, List.drop_left' len, List.take_left' len]
  simp only [hi, packedWord_pos, and_self, ↓reduceIte, lookups, packedWord_roundtrip]
  rfl

/-- The literal and port list of each retained occurrence are read back in source order. -/
theorem unpackRows_inputTables :
    (inputTables H).unpackRows = some ((nonemptyIndices H).map (inputRow H)) :=
  mapM_read_map fun i hi ↦ unpackRow_reindexedRow H i ((mem_nonemptyIndices H i).mp hi)

/-- The suffix length is determined by the header, not by any information about the
discarded scalar positions. -/
theorem restoreRows_inputTables (active : (inputTables H).header.tag = .active) :
    (inputTables H).restoreRows n = some ((nonemptyIndices H).map (inputRow H) ++
      List.replicate (H.M - (nonemptyIndices H).length) Row.scalarZero) := by
  obtain ⟨clear, pos⟩ := (inputTables_tag_active_iff H).mp active
  have len : (inputTables H).rows.length = (nonemptyIndices H).length :=
    List.length_map (reindexedRow H)
  have latch : (inputTables H).header.scalarOne = false := clear
  have count : (inputTables H).header.M = H.M := rfl
  have bound : (inputTables H).header.n = n := rfl
  simp only [InputTables.restoreRows, active, latch, bound, len, count, pos,
    nonemptyIndices_le_M, and_self, ↓reduceIte, unpackRows_inputTables]
  rfl

end SpectralSoundness.Generator

end
