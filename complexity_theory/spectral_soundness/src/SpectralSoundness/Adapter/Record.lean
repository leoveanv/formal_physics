/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Rows

/-!
# The scalar adapter on erased occurrence records

A scalar is identified by its empty list of ports, not by inspecting the matrix
denoted by a word. Reserve one possible fresh name per index before tagging.
A positive row retains its entire ordered list and may have an empty literal.
-/

@[expose] public section

namespace SpectralSoundness.Generator

/-- The ith promoted record keeps the payload verbatim behind one new tag. -/
def promotedRecord (n i : ℕ) (r : Row) : Row :=
  if r.wires = [] then ⟨[n + i], true :: r.word⟩ else ⟨r.wires, false :: r.word⟩

end SpectralSoundness.Generator

end
