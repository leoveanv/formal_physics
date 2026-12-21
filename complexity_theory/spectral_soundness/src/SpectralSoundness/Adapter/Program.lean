/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Adapter.Clock
import SpectralSoundness.Adapter.Emit

/-!
# A total transducer for tagged streams

The guarded counter works for every input tape. Supply the physical
emitter that reads arity and packed payload from the live cells.
This yields one program per header and body, independently of the data.
-/

public section

namespace SpectralSoundness.Generator

/-- A raw tag and the entire payload are emitted after each successful row.
On malformed tapes the program still halts within the same polynomial. -/
theorem taggedStream_clock (k : ℕ) (header body : GeneratorCmd) :
    ∃ S : PolyTime, ∀ x : List Bool,
      runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) =
        some (taggedStream k header body x) :=
  taggedStream_clock_of_emit emitTagged emitTagged_trace k header body

end SpectralSoundness.Generator

end
