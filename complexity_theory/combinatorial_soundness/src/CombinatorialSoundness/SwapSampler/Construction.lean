/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Specification
public import CombinatorialSoundness.Reduction.WireFormat

/-!
# Canonical swap-sampler target specification and row-level equivalence

This module defines the pure mathematical target `HamiltonianSpec` emitted by the swap-sampler
reduction (`targetSpec`), together with the erased occurrence representation (`GeneratorRow`)
and the data-only specification builder (`generatorSpecRows`) that connects raw input records to
the typed specification without referencing any bit-RAM machine, IR, or clock.

## Role in the argument

Separating `targetSpec` from the bit-RAM compiler keeps the mathematical guarantees
(`SwapSampler.Guarantees` and `CombinatorialSoundness`) independent of the generator's
operational implementation, while giving the generator correctness proof
(`SwapSampler.Generator.Program`, `SwapSampler.Generator.Runtime`, and downstream input-pass and
serialization modules) a shared specification target.

## Mathematical objects and key invariants

- **Four-way regime dispatch (`targetSpec`)**: prioritizes scalar identity (`hasScalarOne H`),
  then empty non-scalar instances (`nonemptyIndices H = []`), then the single-site small-grid
  fallback (`⌈√a⌉² ≤ 4 * max 2 (k * swapL n)`, `mode = 1`), and otherwise the full swap-sampler
  host (`mode = 0`) with 3-column walk rows `hostWalkRows`.
- **Erased input occurrences (`GeneratorRow`, `inputGeneratorRow`, `inputGeneratorRows`)**:
  erases dependent wire bounds `Fin n` to plain natural-number lists so the wire encoding
  `encodeInput H` factors directly into the header (`n`, `H.M`) followed by concatenated
  `GeneratorRow.encode` records (`encodeInput_eq_generatorRows`).
- **Order-preserving dense reindexing (`generatorActive`, `generatorData`, `GeneratorRow.reindex`,
  `generatorSpecRows`)**: computes the strictly sorted table of active wire identifiers from the
  raw rows while preserving both check occurrence order and per-check operand order, matching
  `targetSpec k n H` identically on typed inputs (`generatorSpecRows_input`).

## Main declarations

- `targetSpec`: canonical `HamiltonianSpec` chosen for an `InputHamiltonianSpec`.
- `GeneratorRow`, `inputGeneratorRow`, `inputGeneratorRows`, `GeneratorRow.encode`,
  `encodeInput_eq_generatorRows`: untyped occurrence records and exact input-tape decomposition.
- `GeneratorRow.scalarOne`, `GeneratorRow.reindex`, `generatorActive`, `generatorData`:
  data-only preprocessing predicates and transformations.
- `generatorScalarOne_input`, `generatorActive_input`, `generatorData_input`,
  `generatorReindex_input`: agreement between data-only and typed preprocessing.
- `generatorSpecRows`, `generatorSpecRows_input`: data-only specification builder and exact
  equivalence with `targetSpec`.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction

/-- Canonical compact `HamiltonianSpec` selected for a well-formed input Hamiltonian `H`:
scalar identity (`mode = 3`) takes absolute precedence, followed by scalar zero (`mode = 2`),
the small one-site fallback (`mode = 1`), and the full swap-sampler host (`mode = 0`). -/
@[expose] def targetSpec {Γ : LocalLiteralLanguage} {din : ℕ} (k n : ℕ)
    (H : InputHamiltonianSpec Γ k din n) : HamiltonianSpec :=
  if hasScalarOne H then scalarSpec true
  else if (nonemptyIndices H).length = 0 then scalarSpec false
  else if ceilRoot (activeWires H).length ^ 2 ≤ 4 * max 2 (k * swapL n) then smallSpec k n H
  else hostSpec k n H

/-- Untyped check occurrence visible on the input bit tape: its ordered list of original wire
identifiers and its raw literal bit word. -/
structure GeneratorRow where
  /-- Ordered wire indices touched by the check occurrence. -/
  wires : List ℕ
  /-- Raw literal word bytes attached to the check occurrence. -/
  word : List Bool
  deriving DecidableEq

/-- Erase the dependent `Fin n` wire bounds of check `i` in `H` to produce a `GeneratorRow`. -/
@[expose] def inputGeneratorRow {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (i : Fin H.M) : GeneratorRow :=
  ⟨List.ofFn (fun j ↦ (H.layout.wires i j).val), H.word i⟩

/-- Canonical sequence of all `H.M` check occurrences of `H` in input order, before filtering out
empty-support scalar checks. -/
@[expose] def inputGeneratorRows {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) : List GeneratorRow :=
  (List.finRange H.M).map (inputGeneratorRow H)

/-- Canonical wire encoding of a `GeneratorRow`: an Elias-gamma length-prefixed frame of wire
indices followed by the Elias-gamma word length and raw literal bits. -/
@[expose] def GeneratorRow.encode (r : GeneratorRow) : List Bool :=
  encodeFrame gammaEncode r.wires ++ gammaEncode r.word.length ++ r.word

/-- Exact decomposition of `encodeInput H` into the two header codewords (`n` and `H.M`)
followed by the flattened `GeneratorRow.encode` stream of `inputGeneratorRows H`. -/
theorem encodeInput_eq_generatorRows {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) : encodeInput H = gammaEncode n ++ gammaEncode H.M ++
      ((inputGeneratorRows H).map GeneratorRow.encode).flatten := by
  rw [encodeInput_eq_rows]
  simp only [inputGeneratorRows, List.ofFn_eq_map, List.map_map]
  congr 3
  funext i
  simp [Function.comp_def, GeneratorRow.encode, encodeFrame, encodeInputRow, inputGeneratorRow,
    List.ofFn_eq_map]

/-- Detect whether a `GeneratorRow` represents the zero-arity scalar identity (`wires = []` and
`word = [true]`) without evaluating any literal or scanning idle wires. -/
@[expose] def GeneratorRow.scalarOne (r : GeneratorRow) : Bool :=
  decide (r.wires.length = 0 ∧ r.word = [true])

/-- Serialize a nonempty `GeneratorRow` against the sorted active-wire table `active`: its arity,
dense wire indices in original operand order, and sentinel-packed literal word. -/
@[expose] def GeneratorRow.reindex (active : List ℕ) (r : GeneratorRow) : List ℕ :=
  r.wires.length :: (r.wires.map active.idxOf ++ [packedWord r.word])

/-- Strictly sorted, duplicate-free list of all wire identifiers occurring in `rows`. -/
@[expose] def generatorActive (rows : List GeneratorRow) : List ℕ :=
  (rows.flatMap GeneratorRow.wires).toFinset.sort

/-- Retain all rows with strictly positive arity, preserving occurrence order and repetitions. -/
@[expose] def generatorData (rows : List GeneratorRow) : List GeneratorRow :=
  rows.filter (fun r ↦ 0 < r.wires.length)

section TypedInput

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Data-only scalar-identity detection agrees with `hasScalarOne H` on `inputGeneratorRows H`. -/
theorem generatorScalarOne_input : (inputGeneratorRows H).any GeneratorRow.scalarOne =
    hasScalarOne H := by
  simp [inputGeneratorRows, hasScalarOne, Function.comp_def, GeneratorRow.scalarOne,
    inputGeneratorRow]

/-- Data-only active-wire extraction agrees with `activeWires H` on `inputGeneratorRows H`. -/
theorem generatorActive_input : generatorActive (inputGeneratorRows H) = activeWires H := by
  unfold generatorActive activeWires
  congr 1
  ext w
  simp only [List.mem_toFinset, List.mem_flatMap, inputGeneratorRows, List.mem_map,
    List.mem_finRange, true_and, exists_exists_eq_and]
  rw [← Finset.mem_sort (r := (· ≤ ·))]
  change _ ↔ w ∈ activeWires H
  rw [mem_activeWires]
  simp [inputGeneratorRow, List.mem_ofFn]

/-- Filtering `inputGeneratorRows H` to nonempty rows matches mapping over `nonemptyIndices H`. -/
theorem generatorData_input : generatorData (inputGeneratorRows H) =
    (nonemptyIndices H).map (inputGeneratorRow H) := by
  simp [generatorData, inputGeneratorRows, List.filter_map, Function.comp_def, inputGeneratorRow,
    nonemptyIndices]

/-- Reindexing `inputGeneratorRow H i` against `activeWires H` reproduces `reindexedRow H i`. -/
theorem generatorReindex_input (i : Fin H.M) :
    (inputGeneratorRow H i).reindex (activeWires H) = reindexedRow H i := by
  have he (j) : (reindexedPlace H i j).val = (activeWires H).idxOf (H.layout.wires i j).val := rfl
  simp [GeneratorRow.reindex, inputGeneratorRow, reindexedRow, List.ofFn_eq_map,
    Function.comp_def, he]

end TypedInput

/-- Data-only specification builder operating solely on `(k, n, rows)`, producing the compact
version-one `HamiltonianSpec` (mode and 7 numeric blocks, with 3-column `hostWalkRows` in
host mode) used to bridge the generator's two input passes with `targetSpec`. -/
@[expose] def generatorSpecRows (k n : ℕ) (rows : List GeneratorRow) : HamiltonianSpec :=
  let active := generatorActive rows
  let data := generatorData rows
  let a := active.length
  let J := data.length
  let side := ceilRoot a
  let b := max 2 (k * swapL n)
  let g : HostShape := ⟨a, J, k, swapP n, side, ceilRoot ((side * side + b - 1) / b),
    b, swapD n, swapL n, hostModulus n⟩
  let header := [[n, k, a, J, swapP n]]
  let names := active.map (fun w ↦ [w])
  let terms := data.map (GeneratorRow.reindex active)
  if rows.any GeneratorRow.scalarOne then scalarSpec true
  else if J = 0 then scalarSpec false
  else if side ^ 2 ≤ 4 * b then
    ⟨1, [header, names, terms, [], [], [], [[3, 0], [4, 0]]]⟩
  else
    ⟨0, [header, names, terms, [g.d :: g.modulus :: List.range' 1 g.L],
      hostWalkRows g, hostArcRows g, hostCheckRows g]⟩

/-- On the erased rows of any typed `InputHamiltonianSpec`, `generatorSpecRows` equals
`targetSpec k n H` verbatim. -/
theorem generatorSpecRows_input {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) :
    generatorSpecRows k n (inputGeneratorRows H) = targetSpec k n H := by
  have ht : GeneratorRow.reindex (activeWires H) ∘ inputGeneratorRow H = reindexedRow H :=
    funext (generatorReindex_input H)
  simp only [generatorSpecRows, generatorScalarOne_input, generatorActive_input,
    generatorData_input, List.length_map, List.map_map, ht, targetSpec, smallSpec, hostSpec,
    hostShape, reindexedRows]

end CombinatorialSoundness.SwapSampler

end
