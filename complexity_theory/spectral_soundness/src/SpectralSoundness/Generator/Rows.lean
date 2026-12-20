/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Frames

/-!
# Raw occurrences and the two address passes

A tape carries two gamma numbers, the ambient wire bound and the number of occurrences,
then the occurrences themselves. Only the wires named in those occurrences enter the array.
The ambient bound need not fit a loop counter. No instruction interprets a positive-arity
literal or needs a decision procedure for the language of valid literals.

* `Row.encode` and `inputBits` fix the input format. The order and multiplicity of rows matter.
* `generatorActive` sorts the distinct names. `reindex_wire` recovers the original name
  at every dense index, including repeated uses of the same wire.
* `GeneratorCmd.firstPass` collects these names and records scalar and count metadata.
  `GeneratorCmd.writeNames` and `GeneratorCmd.writeRows` stream the two tables.
  The subsequent modules prove that these commands produce the stated data.

Adapted from `combinatorial_soundness`, `SwapSampler/Construction.lean` and
`SwapSampler/Generator/Program.lean`.
-/

public section

namespace SpectralSoundness.Generator

open Complexity

/-- One occurrence in tape order. No wire bound or literal semantics is part of the record. -/
structure Row where
  /-- Ordered operands; taking a set here would lose port information. -/
  wires : List ℕ
  /-- Literal payload without its length prefix. -/
  word : List Bool
  deriving DecidableEq

/-- Frame the operand list, then prefix the raw literal by its bit length. -/
@[expose] def Row.encode (r : Row) : List Bool :=
  encodeFrame gammaEncode r.wires ++ gammaEncode r.word.length ++ r.word

/-- The second field counts every occurrence, even those with no operands. -/
@[expose] def headerBits (n m : ℕ) : List Bool := gammaEncode n ++ gammaEncode m

/-- Tape encoding of the explicit occurrence list; no space is reserved for idle wires. -/
@[expose] def inputBits (n : ℕ) (rows : List Row) : List Bool :=
  headerBits n rows.length ++ rows.flatMap Row.encode

/-- A scalar is encoded by just its rejection bit. Nonempty rows have no word restriction. -/
@[expose] def CanonicalScalars (rows : List Row) : Prop :=
  ∀ r ∈ rows, r.wires = [] → r.word = [false] ∨ r.word = [true]

/-- Test the canonical scalar-one syntax without assigning meaning to other words. -/
@[expose] def Row.scalarOne (r : Row) : Bool :=
  decide (r.wires.length = 0 ∧ r.word = [true])

/-- Numeric row with arity, dense operands in port order, and a lossless word sentinel. -/
@[expose] def Row.reindex (active : List ℕ) (r : Row) : List ℕ :=
  r.wires.length :: (r.wires.map active.idxOf ++ [packedWord r.word])

/-- Collect the identifiers that occur at least once, ignoring all other wire names. -/
@[expose] def wireSet (rows : List Row) : Finset ℕ := (rows.flatMap Row.wires).toFinset

/-- Increasing order makes the dense addresses independent of the order of discovery. -/
@[expose] def generatorActive (rows : List Row) : List ℕ := (wireSet rows).sort

/-- Keep positive-arity occurrences without deduplicating equal rows or sorting operands. -/
@[expose] def generatorData (rows : List Row) : List Row :=
  rows.filter (fun r ↦ 0 < r.wires.length)

/-- The first output block lists the original name at each dense address. -/
@[expose] def nameTable (rows : List Row) : List (List ℕ) :=
  (generatorActive rows).map fun w ↦ [w]

/-- The second output block indexes every positive-arity occurrence into the first block. -/
@[expose] def rowTable (rows : List Row) : List (List ℕ) :=
  (generatorData rows).map (Row.reindex (generatorActive rows))

/-- The address dictionary is strictly increasing, so each name has at most one address. -/
theorem generatorActive_sorted (rows : List Row) : (generatorActive rows).SortedLT :=
  Finset.sortedLT_sort _

/-- A name has an address exactly when it occurs as an operand of some input row. -/
theorem mem_generatorActive {rows : List Row} {w : ℕ} :
    w ∈ generatorActive rows ↔ ∃ r ∈ rows, w ∈ r.wires := by
  simp only [generatorActive, Finset.mem_sort, wireSet, List.mem_toFinset, List.mem_flatMap]

/-- The index used by `Row.reindex` never takes the absent-name value on an input operand. -/
theorem reindex_wire {rows : List Row} {r : Row} {w : ℕ} (hr : r ∈ rows) (hw : w ∈ r.wires) :
    let active := generatorActive rows
    active.idxOf w < active.length ∧ active[active.idxOf w]? = some w := by
  have mem := mem_generatorActive.mpr ⟨r, hr, hw⟩
  exact ⟨List.idxOf_lt_length_of_mem mem, List.getElem?_idxOf mem⟩

namespace GeneratorVar

/-- Arity limit supplied when compiling the command, not read from the tape. -/
abbrev locality : GeneratorVar := ⟨1⟩

/-- Ambient wire bound, stored as a binary number rather than traversed. -/
abbrev n : GeneratorVar := ⟨2⟩

/-- Original occurrence count, unchanged when scalars are skipped. -/
abbrev M : GeneratorVar := ⟨3⟩

/-- Cursor immediately after the two header fields, for replaying the input. -/
abbrev rowStart : GeneratorVar := ⟨5⟩

/-- Number of operand codes before the current literal. -/
abbrev arity : GeneratorVar := ⟨6⟩

/-- Latched once an empty-support occurrence with word `[true]` has been read. -/
abbrev certain : GeneratorVar := ⟨11⟩

/-- Number of retained positive-arity rows, distinct from the original denominator `M`. -/
abbrev J : GeneratorVar := ⟨12⟩

/-- Scratch cell for the scalar sentinel comparison and output row length. -/
abbrev tmp : GeneratorVar := ⟨26⟩

end GeneratorVar

namespace GeneratorCmd

/-- Parse a check arity at `pos` and verify that it fits within both `locality` and `X`. -/
@[expose] def readArity : GeneratorCmd := block [readGamma .pos .arity,
  requireLE .arity .locality, requireLE .arity .X]

/-- Initialize precisely the constants and cursor needed by the two passes. -/
@[expose] def setup (k : ℕ) : GeneratorCmd := block [assign .X .length, put .locality k,
  put .two 2, put .pos 0]

/-- Validate `M ≤ X`, latch the starting offset `rowStart` of row `0`, and zero the first-pass
accumulators `certain`, `J`, and `a`. -/
@[expose] def startRows : GeneratorCmd := block [requireLE .M .X, copy .rowStart .pos,
  put .certain 0, put .J 0, put .a 0]

/-- Parse the input header `(n, M)` and prepare the state for Pass 1. -/
@[expose] def readHeader (k : ℕ) : GeneratorCmd := (setup k).seq
  ((readGamma .pos .n).seq ((readGamma .pos .M).seq startRows))

/-- First-pass handler for one check occurrence: increments `J` and inserts all wires for
positive-arity rows, or latches `certain = 1` when an empty-arity row carries `packed = 3`
(the literal `[true]`). -/
@[expose] def scanRow : GeneratorCmd := block [readArity, branch .arity (block [inc .J,
  times .arity ((readGamma .pos .wire).seq insertWire), readWord])
  (block [readWord, put .tmp 3, binary .flag .eq .packed .tmp,
    branch .flag (put .certain 1) skip])]

/-- Pass 1: parse the header and scan all `M` check occurrences to build the sorted active-wire
table, count nonempty rows `J`, and detect any scalar-identity occurrence. -/
@[expose] def firstPass (k : ℕ) : GeneratorCmd := (readHeader k).seq (times .M scanRow)

/-- Look up the next wire identifier from the input tape inside the completed sorted active-wire
array and emit its dense index in Elias-gamma format. -/
@[expose] def writeIndex : GeneratorCmd := block [readGamma .pos .wire, copy .atIndex .a,
  forRange .scan .a (block [assign .entry (.array .scan), binary .flag .eq .entry .wire,
    branch .flag (copy .atIndex .scan) skip]), binary .flag .lt .atIndex .a,
  branch .flag (write .atIndex) halt]

/-- Pass 2: rewind `pos` to `rowStart`, emit the retained term count `J`, and stream every
nonempty occurrence in original input and operand order (skipping zero-arity rows). -/
@[expose] def writeRows : GeneratorCmd := block [copy .pos .rowStart, write .J,
  times .M (block [readArity, branch .arity (block [binary .tmp .add .arity .two,
    writes [.tmp, .arity], times .arity writeIndex, readWord, write .packed]) readWord])]

/-- Emit the sorted names as a block of singleton rows, traversing only occupied cells. -/
@[expose] def writeNames : GeneratorCmd := (write .a).seq
  (forRange .scan .a (block [constants [1], assign .entry (.array .scan), write .entry]))

/-- Build the dictionary from the raw tape and emit it followed by the dense occurrence block. -/
@[expose] def emitTables (k : ℕ) : GeneratorCmd :=
  (firstPass k).seq (writeNames.seq writeRows)

end GeneratorCmd

end SpectralSoundness.Generator

end
