/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Canonical
public import SpectralSoundness.Generator.Correctness
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Part
import Mathlib.Data.List.FinRange

/-!
# Typed reconstruction of the active compiler output

An `Option` parser can check port bounds and injectivity but cannot decide whether a
positive word belongs to the literal language. Use a partial value `Part` for the
remaining step: a proof of its domain supplies justifications for the layout and words,
never data for the instance. Its arities, embeddings and words come from list lookup.

* `assembleRows_inputRows` is a left inverse to erasing a typed list, including scalars.
* `InputTables.reconstruct` reads the blocks and attaches the input guarantees. Checking
  the resulting numeric tables excludes unused, duplicated or unsorted dictionary entries.
* `reconstruct_inputTables` identifies the result with a stable permutation of the input.
  `reconstruct_eq_some_iff` also characterizes successful reads on arbitrary tables.
* `tableCompiler_reconstruct` and `reconstructed_input_spec` apply this to the actual
  bit-RAM output. Energy is compared only after reconstruction, never used in parsing.
-/

public section

namespace SpectralSoundness.Generator

open Input Hamiltonian Complexity

/-- A row with bounded, distinct ports but without any claim about its word. -/
structure BoundedRow (k n : ℕ) where
  /-- The arity is the number of decoded operands. -/
  arity : Fin (k + 1)
  /-- Port order is the supplied list order. -/
  wires : Fin arity.val ↪ Fin n
  /-- Literal payload, including any leading zero bits. -/
  word : List Bool

/-- View the operand list as a function on its positions. Only these positions, not
the entire ambient register, are traversed to check range and injectivity. -/
@[expose] def boundRow (k n : ℕ) (r : Row) : Option (BoundedRow k n) :=
  List.ofFnRec (C := fun _ ↦ Option (BoundedRow k n)) (fun a wires ↦
    if h : a < k + 1 ∧ (∀ j, wires j < n) ∧ Function.Injective wires then
      some ⟨⟨a, h.1⟩, ⟨fun j ↦ ⟨wires j, h.2.1 j⟩,
        fun _ _ he ↦ h.2.2 (congrArg Fin.val he)⟩, r.word⟩
    else none) r.wires

/-- Turn an indexed list into an input on exactly its promised domain. The degree
counts other positions, including repeated occurrences, not distinct word values. -/
@[expose] def assembleInput (Γ : LocalLiteralLanguage) (din : ℕ) {k n : ℕ}
    (m : ℕ) (row : Fin m → BoundedRow k n) : Part (InputHamiltonianSpec Γ k din n) where
  Dom := 0 < m ∧
    (∀ i, ((Finset.univ.erase i).filter fun j ↦ ¬ Disjoint (Finset.univ.map (row i).wires)
      (Finset.univ.map (row j).wires)).card ≤ din) ∧
    (∀ i, if (row i).arity.val = 0 then (row i).word = [false] ∨ (row i).word = [true]
      else Γ.accepts (row i).arity.val (row i).word)
  get h := {
    M := m
    M_pos := h.1
    arity := fun i ↦ (row i).arity
    layout := ⟨fun i ↦ (row i).wires, h.2.1⟩
    word := fun i ↦ (row i).word
    valid := h.2.2 }

/-- First check the finite port lists, then retain occurrence order by indexing the
list of results from zero. The literal promise is not a Boolean test. -/
@[expose] def assembleRows (Γ : LocalLiteralLanguage) (k din n : ℕ) (rows : List Row) :
    Part (InputHamiltonianSpec Γ k din n) :=
  (Part.ofOption (rows.mapM (boundRow k n))).bind
    (List.ofFnRec (C := fun _ ↦ Part (InputHamiltonianSpec Γ k din n)) (assembleInput Γ din))

/-- Deterministic partial decoding. The final comparison is solely between finite
numeric records, so even the consistency check requires no semantic equality. -/
@[expose] def InputTables.reconstruct (t : InputTables) (Γ : LocalLiteralLanguage)
    (k din n : ℕ) : Part (InputHamiltonianSpec Γ k din n) :=
  (Part.ofOption (t.restoreRows n)).bind fun rows ↦
    (assembleRows Γ k din n rows).bind fun K ↦
      if inputTables K = t then Part.some K else Part.none

/-- The tables actually read from the clocked compiler output; trailing bits are rejected. -/
@[expose] def compiledTables (k : ℕ) (bits : List Bool) : Option InputTables :=
  let machine := tableCompiler k
  (runBitRam machine.prog bits (machine.C * (bits.length + 1) ^ machine.d)).bind parseTables

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Restoring the bounds after erasure recovers even the dependent port embedding. -/
theorem boundRow_inputRow (i : Fin H.M) :
    boundRow k n (inputRow H i) = some ⟨H.arity i, H.layout.wires i, H.word i⟩ := by
  let wires := fun j ↦ (H.layout.wires i j).val
  have ok : (H.arity i).val < k + 1 ∧ (∀ j, wires j < n) ∧ Function.Injective wires :=
    ⟨(H.arity i).isLt, fun j ↦ (H.layout.wires i j).isLt,
      fun _ _ he ↦ (H.layout.wires i).injective (Fin.ext he)⟩
  simp only [boundRow, inputRow, ← List.ofFn_eq_map, List.ofFnRec_ofFn]
  rw [dite_eq_left ok]
  rfl

/-- Reading a raw occurrence list needs no additional data from a typed input. -/
theorem assembleRows_inputRows :
    assembleRows Γ k din n (inputRows H) = Part.some H := by
  let row : Fin H.M → BoundedRow k n := fun i ↦ ⟨H.arity i, H.layout.wires i, H.word i⟩
  have rows : (inputRows H).mapM (boundRow k n) = some (List.ofFn row) := by
    rw [List.ofFn_eq_map]
    exact mapM_read_map fun i _ ↦ boundRow_inputRow H i
  rw [assembleRows, rows, Part.ofOption, Part.bind_some, List.ofFnRec_ofFn]
  exact Part.eq_some_iff.mpr ⟨⟨H.M_pos, H.layout.degree_le, H.valid⟩, rfl⟩

/-- Successful reconstruction on the active branch restores exactly the stable permutation. -/
theorem reconstruct_inputTables (active : (inputTables H).header.tag = .active) :
    (inputTables H).reconstruct Γ k din n = Part.some (canonicalInput H) := by
  rw [InputTables.reconstruct, restoreRows_eq_inputRows_canonicalInput H active,
    Part.ofOption, Part.bind_some, assembleRows_inputRows, Part.bind_some,
    ite_eq_left (inputTables_canonicalInput H)]

-- A successful reconstruction implies both header consistency and exact re-encoding.
private theorem reconstructed_header {t : InputTables}
    (read : t.reconstruct Γ k din n = Part.some H) :
    t.header.tag = .active ∧ inputTables H = t := by
  rw [InputTables.reconstruct, Part.bind_eq_some_iff] at read
  obtain ⟨rows, decoded, typed⟩ := read
  have tag : t.header.tag = .active := by
    rw [InputTables.restoreRows] at decoded
    split at decoded
    · rename_i bounds
      exact bounds.1
    · simp [Part.ofOption] at decoded
  obtain ⟨K, _, result⟩ := Part.bind_eq_some_iff.mp typed
  split at result
  · obtain rfl := Part.some_injective result
    exact ⟨tag, by assumption⟩
  · exact (Part.none_ne_some H result).elim

/-- Exactly the active tables are decoded, and their unique result has its scalar
suffix already in canonical position. This also excludes malformed dictionaries. -/
theorem reconstruct_eq_some_iff (t : InputTables) :
    t.reconstruct Γ k din n = Part.some H ↔
      t.header.tag = .active ∧ inputTables H = t ∧ canonicalInput H = H := by
  constructor
  · intro read
    obtain ⟨tag, rfl⟩ := reconstructed_header H read
    exact ⟨tag, rfl, Part.some_injective ((reconstruct_inputTables H tag).symm.trans read)⟩
  · rintro ⟨tag, rfl, fixed⟩
    rw [reconstruct_inputTables H tag, fixed]

/-- The partial reader is defined precisely on active records from valid inputs.
The existential here describes the domain, not an algorithm for finding a preimage. -/
theorem InputTables.reconstruct_dom_iff (t : InputTables) (Γ : LocalLiteralLanguage)
    (k din n : ℕ) :
    (t.reconstruct Γ k din n).Dom ↔
      t.header.tag = .active ∧ t.header.scalarOne = false ∧
        ∃ K : InputHamiltonianSpec Γ k din n, inputTables K = t := by
  constructor
  · intro valid
    obtain ⟨K, hK⟩ := Part.dom_iff_mem.mp valid
    obtain ⟨active, rfl⟩ := reconstructed_header K (Part.eq_some_iff.mpr hK)
    exact ⟨active, ((inputTables_tag_active_iff K).mp active).1, K, rfl⟩
  · rintro ⟨active, _, K, rfl⟩
    rw [reconstruct_inputTables K active]
    exact Part.some_dom _

/-- On a typed tape, parsing the actual clocked output succeeds at the exact table. -/
theorem compiledTables_encodeInput : compiledTables k (encodeInput H) = some (inputTables H) :=
  (tableCompiler_correct H).2

/-- The tag in a successful parse is enough to reconstruct the canonical input.
In particular, no separate validity certificate for its positive words is assumed here. -/
theorem reconstruct_of_compiledTables {t : InputTables}
    (parsed : compiledTables k (encodeInput H) = some t) (active : t.header.tag = .active) :
    t.reconstruct Γ k din n = Part.some (canonicalInput H) := by
  rw [compiledTables_encodeInput, Option.some.injEq] at parsed
  subst t
  exact reconstruct_inputTables H active

/-- Run the clocked compiler, parse its output, and restore the active input, without
supplying the source instance to either reader. -/
theorem tableCompiler_reconstruct (clear : hasScalarOne H = false)
    (pos : 0 < (nonemptyIndices H).length) :
    (Part.ofOption (compiledTables k (encodeInput H))).bind
      (fun t ↦ t.reconstruct Γ k din n) = Part.some (canonicalInput H) := by
  rw [compiledTables_encodeInput, Part.ofOption, Part.bind_some]
  exact reconstruct_inputTables H ((inputTables_tag_active_iff H).mpr ⟨clear, pos⟩)

/-- Compare any successful read of the actual compiler result to its source. All positive
rows form one nonempty prefix. The denominator, active names, multiplicities and raw
ground energy are unchanged, and the scalar latch remains clear. -/
theorem reconstructed_input_spec {t : InputTables} {K : InputHamiltonianSpec Γ k din n}
    (parsed : compiledTables k (encodeInput H) = some t)
    (read : t.reconstruct Γ k din n = Part.some K) :
    t.header.tag = .active ∧ t.header.scalarOne = false ∧
      K.M = H.M ∧ hasScalarOne K = false ∧
      0 < (nonemptyIndices K).length ∧
      (nonemptyIndices K).length = (nonemptyIndices H).length ∧
      (∀ i, 0 < (K.arity i).val ↔ i.val < (nonemptyIndices K).length) ∧
      activeWires K = activeWires H ∧
      inputRows K = (nonemptyIndices H).map (inputRow H) ++
        List.replicate (H.M - (nonemptyIndices H).length) Row.scalarZero ∧
      groundEnergy (inputHamiltonian K) = groundEnergy (inputHamiltonian H) := by
  rw [compiledTables_encodeInput, Option.some.injEq] at parsed
  subst t
  have tag := (reconstructed_header K read).1
  obtain ⟨clear, pos⟩ := (inputTables_tag_active_iff H).mp tag
  rw [reconstruct_inputTables H tag, Part.some_inj] at read
  subst K
  rw [nonemptyIndices_canonicalInput_length, hasScalarOne_canonicalInput]
  exact ⟨tag, clear, canonicalInput_M H, clear, pos, rfl, canonicalInput_arity_pos_iff H,
    activeWires_canonicalInput H, inputRows_canonicalInput H clear, groundEnergy_canonicalInput H⟩

end SpectralSoundness.Generator

end
