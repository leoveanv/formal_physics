/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Combine
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Size

/-!
# Internal transports for finite data

A count is represented by that many ones, so constructing it requires time
at least its numerical value. In contrast a natural used as data is carried
in low-bit-first binary and may be much larger than the input length.
Variable collections use a concatenation of self-delimiting frames; no
element is required to have positive payload length.

These are private working representations of algorithms. They do not
replace the prescribed external encodings of words, queries or answers.

* `tally` records a unary index; `series` frames successive payloads.
* `count_le_series` charges the number of records to their total length.
-/

@[expose] public section

namespace SpectralSoundness.Compute

/-- A counter, with no terminator inside its enclosing frame. -/
def tally (n : ℕ) : Bits := List.replicate n true

/-- A sequence of elements serialized with a frame around each element. -/
def series {A : Type} (e : A → Bits) (xs : List A) : Bits :=
  xs.flatMap fun a ↦ frame (e a)

/-- Counts have linear length. -/
theorem tally_length (n : ℕ) : (tally n).length = n := List.length_replicate ..

/-- A successor adds a single data bit. -/
theorem tally_succ (n : ℕ) : tally (n + 1) = true :: tally n := List.replicate_succ

/-- The first record and the rest of the table are an ordinary pair. -/
theorem series_cons {A : Type} (e : A → Bits) (a : A) (as : List A) :
    series e (a :: as) = pack (e a) (series e as) := rfl

/-- Splitting a serialized list does not require updating a global count. -/
theorem series_append {A : Type} (e : A → Bits) (a b : List A) :
    series e (a ++ b) = series e a ++ series e b := List.flatMap_append

/-- A list of empty words still pays for each of its delimiters. -/
theorem count_le_series {A : Type} (e : A → Bits) (a : List A) :
    a.length ≤ (series e a).length := by
  induction a with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [series_cons, pack_length, List.length_cons]
    omega

end SpectralSoundness.Compute

end
