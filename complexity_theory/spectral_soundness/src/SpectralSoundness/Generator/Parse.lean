/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Specification

/-!
# Reading the tagged tables

A prefix reader returns the suffix following the item it consumed. A count followed by that
many prefix codes is again a prefix code, so the same argument works for rows and blocks.
The reader needs neither the input instance nor a bound on the number of ambient wires.

* `readFrame_append` lifts an item reader's suffix law to the counted frame format.
* `readTables_append` recovers the transmitted fields, including the branch tag and latch.
  The parser does not sort, filter, reindex or pack any data.
* `InputTables.encode_append_inj` makes both the record and its boundary unique.
  `parseTables_encode` is the corresponding law for a complete tape with no trailing bits.
-/

public section

namespace SpectralSoundness.Generator

open Complexity

/-- Consume exactly the indicated number of items; even the empty frame preserves its tail. -/
@[expose] def readItems {α : Type} (read : List Bool → Option (α × List Bool)) :
    ℕ → List Bool → Option (List α × List Bool)
  | 0, bits => some ([], bits)
  | count + 1, bits => do
    let (x, tail) ← read bits
    let (xs, rest) ← readItems read count tail
    return (x :: xs, rest)

/-- Read a gamma count and the indicated items, leaving subsequent frames untouched. -/
@[expose] def readFrame {α : Type} (read : List Bool → Option (α × List Bool))
    (bits : List Bool) : Option (List α × List Bool) := do
  let (count, tail) ← readGammaBits bits
  readItems read count tail

-- The inductive step uses the entire remaining frame as part of the first item's suffix.
private theorem readItems_flatMap {α : Type} {write : α → List Bool}
    {read : List Bool → Option (α × List Bool)}
    (ok : ∀ x rest, read (write x ++ rest) = some (x, rest)) (xs : List α) (tail : List Bool) :
    readItems read xs.length (xs.flatMap write ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [readItems, List.append_assoc, ok, ih]

/-- Count framing preserves the prefix law, in particular when the item is itself a row. -/
theorem readFrame_append {α : Type} {write : α → List Bool}
    {read : List Bool → Option (α × List Bool)}
    (ok : ∀ x rest, read (write x ++ rest) = some (x, rest)) (xs : List α) (tail : List Bool) :
    readFrame read (encodeFrame write xs ++ tail) = some (xs, tail) := by
  simp [readFrame, encodeFrame, List.append_assoc, readGammaBits_append, readItems_flatMap ok]

/-- Read one dictionary entry, requiring its frame to contain exactly one number. -/
@[expose] def readName (bits : List Bool) : Option (ℕ × List Bool) := do
  let ([w], tail) ← readFrame readGammaBits bits | none
  return (w, tail)

-- The arity of a dictionary entry is independent of the bit length of the name.
private theorem readName_append (w : ℕ) (tail : List Bool) :
    readName (encodeFrame gammaEncode [w] ++ tail) = some (w, tail) := by
  rw [readName, readFrame_append readGammaBits_append]
  rfl

/-- Reject unknown tag codes rather than assigning a default branch. -/
@[expose] def TableTag.ofCode : ℕ → Option TableTag
  | 0 => some .zero
  | 1 => some .identity
  | 2 => some .active
  | _ => none

/-- Decode four independent header fields, rejecting a numeric latch other than zero or one. -/
@[expose] def readTableHeader (bits : List Bool) : Option (TableHeader × List Bool) := do
  let (code, tail) ← readGammaBits bits
  let tag ← TableTag.ofCode code
  let (n, tail) ← readGammaBits tail
  let (m, tail) ← readGammaBits tail
  let (b, tail) ← readGammaBits tail
  match b with
  | 0 => return (⟨tag, n, m, false⟩, tail)
  | 1 => return (⟨tag, n, m, true⟩, tail)
  | _ => none

/-- Reading the header never consumes any part of the address dictionary. -/
theorem readTableHeader_append (h : TableHeader) (tail : List Bool) :
    readTableHeader (h.encode ++ tail) = some (h, tail) := by
  obtain ⟨tag, n, m, b⟩ := h
  have tagEq : TableTag.ofCode tag.code = some tag := by cases tag <;> rfl
  cases b <;> simp [TableHeader.encode, readTableHeader, List.append_assoc,
    readGammaBits_append, tagEq]

/-- Read the two counted blocks after the header, without interpreting the packed literals. -/
@[expose] def readTables (bits : List Bool) : Option (InputTables × List Bool) := do
  let (header, bits) ← readTableHeader bits
  let (names, bits) ← readFrame readName bits
  let (rows, bits) ← readFrame (readFrame readGammaBits) bits
  return (⟨header, names, rows⟩, bits)

/-- The parser needs no size metadata from outside the stream, even for empty tables. -/
theorem readTables_append (t : InputTables) (tail : List Bool) :
    readTables (t.encode ++ tail) = some (t, tail) := by
  have names : blockBits (t.active.map fun w ↦ [w]) =
      encodeFrame (fun w ↦ encodeFrame gammaEncode [w]) t.active := by
    rw [block_bits, List.length_map, row_bits_map]
    rfl
  simp only [InputTables.encode, names, List.append_assoc, readTables, readTableHeader_append,
    Option.bind_eq_bind, Option.bind_some, readFrame_append readName_append, blockBits,
    readFrame_append (readFrame_append readGammaBits_append)]
  rfl

/-- Equal streams have the same record and boundary, regardless of what follows the record. -/
theorem InputTables.encode_append_inj {t u : InputTables} {xs ys : List Bool}
    (h : t.encode ++ xs = u.encode ++ ys) : t = u ∧ xs = ys := by
  have eq := congrArg readTables h
  rwa [readTables_append, readTables_append, Option.some.injEq, Prod.mk.injEq] at eq

/-- The serialization distinguishes every field, including row order and multiplicity. -/
theorem InputTables.encode_injective : Function.Injective InputTables.encode := by
  intro t u h
  exact (encode_append_inj (xs := []) (ys := []) (by rw [h])).1

/-- Accept a whole table stream only if the final frame exhausts the tape. -/
@[expose] def parseTables (bits : List Bool) : Option InputTables := do
  let (t, []) ← readTables bits | none
  return t

/-- The whole-tape reader rejects a nonempty suffix instead of silently ignoring it. -/
theorem parseTables_encode_append (t : InputTables) (tail : List Bool) :
    parseTables (t.encode ++ tail) = if tail = [] then some t else none := by
  rw [parseTables, readTables_append]
  cases tail <;> rfl

/-- Round trip for arbitrary records, independent of how their rows were produced. -/
theorem parseTables_encode (t : InputTables) : parseTables t.encode = some t := by
  simpa using parseTables_encode_append t []

end SpectralSoundness.Generator

end
