/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Interface
public import SpectralSoundness.Compute.Numbers
public import SpectralSoundness.Generator.NaturalWalk
public import SpectralSoundness.Generator.PriceTable

/-!
# Unpadded active data and matrix-cell requests

The carrier indexes promised instances for the purpose of stating uniform
computations. The program itself only sees the compact bit string. Canonical
positive rows form the prefix used for all scans. The omitted scalar zeros
are neither materialized nor used as loop bounds.

All physical site indices in working tables are unary where needed as
counters. Numerical graph entries are canonical binary data. A matrix-cell
request appends two table indices, never a proof of their validity.

* `Active` retains the input as a semantic index and `tape` gives the compact bytes.
* `keyBits` and `priceBits` encode the check order and the exact weights.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Compute Input

/-- All active instances at the fixed locality and overlap parameters.
This is an index set, not data passed to an instruction. -/
structure Active (k Δ : ℕ) where
  /-- Ambient bound from the original tape. -/
  n : ℕ
  /-- Original literal semantics. -/
  language : LocalLiteralLanguage
  /-- The actual ordered occurrence list. -/
  input : InputHamiltonianSpec language k Δ n
  /-- A clear scalar latch and at least one active wire. -/
  live : (inputTables input).header.tag = .active

namespace Active

variable {k Δ : ℕ} (a : Active k Δ)

/-- The input actually used by the interpreted packet ensemble. -/
def canonical := canonicalInput a.input

/-- A program operating on a compact tape sees exactly these bits. -/
def tape : Bits := (inputTables a.input).encode

/-- Every retained occurrence, in the order of its physical record. -/
def rows : List (Fin a.canonical.M) := nonemptyIndices a.canonical

/-- Ordered addresses in physical site coordinates, one list per retained occurrence. -/
def ports : List (List ℕ) :=
  a.rows.map fun i ↦ List.ofFn fun j ↦ (walkPlace a.canonical i j).val

/-- The selected word, without the accumulation sentinel. -/
def literals : List Bits := a.rows.map a.canonical.word

/-- Colors at the retained positions in the full occurrence order. -/
def colors : List ℕ := a.rows.map fun i ↦ (rowColor a.canonical i).val

/-- Number of sites before and after the parallel repetition. -/
def sites : ℕ := activeSide a.canonical ^ 2

end Active

variable {I : Type} {size : I → ℕ}

/-- A common indexing type for all cells of a variable square table. -/
abbrev Cell (size : I → ℕ) := (i : I) × (Fin (size i) × Fin (size i))

/-- The tape followed by the two actual counters in a framed cell request. -/
def cellInput (x : I → Bits) (v : Cell size) : Bits :=
  pack (x v.1) (pack (tally v.2.1.val) (tally v.2.2.val))

/-- The natural-number entry at the requested row and column. -/
def cellOutput (a : (i : I) → CountMatrix (size i)) (v : Cell size) : Bits :=
  (a v.1 v.2.1 v.2.2).bits

/-- Encode a tagged price key with a zero prefix for a vertex and one for a pair. -/
def keyBits {N J : ℕ} (key : PriceKey N J) : Bits :=
  match ofLex key with
  | .inl v => false :: pack (tally (ofLex v).1.val) (tally (ofLex v).2.val)
  | .inr p => true :: pack (tally (ofLex p).1.val) (tally (ofLex p).2.val)

/-- Record series with an explicit key at every occurrence and no sort by value. -/
def priceBits {N J : ℕ} (table : PriceTable N J) : Bits :=
  pack table.denominator.bits
    (series (fun r ↦ pack (keyBits r.key) r.numerator.bits) table.rows)

end SpectralSoundness.Access

end
