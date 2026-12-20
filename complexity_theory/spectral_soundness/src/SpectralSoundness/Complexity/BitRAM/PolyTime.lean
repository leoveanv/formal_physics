/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Complexity.BitRAM.RunBitRam

/-!
# One program and one clock for all inputs

* `PolyTime` fixes a finite instruction list and a budget `C * (x.length + 1) ^ d`, with
  positive `C`. The program must halt within this budget even on malformed strings. A
  correctness theorem can specify the output only on promised inputs.

For the packet construction, the locality, overlap bound and gain can be fixed before
choosing the program. The input, its energy and a witness cannot select the program.
The clock measures work in the length of the explicit bit string: a binary count of idle
wires need not supply enough bits to pay for visiting every wire.

This is a cost model, not an implementation. A symbolic generator must still be shown to
emit the specified checks. Evaluating their entries to requested precision is a separate
task; copying a literal word does not evaluate it.

Source: `combinatorial_soundness` version 0.1.0, `Complexity/BitRAM/PolyTime.lean`.
-/

@[expose] public section

namespace SpectralSoundness

/-- A uniform polynomial-time bit-RAM algorithm: one finite program `prog` with positive clock
constant `C` and exponent `d` that halts on every bit string `x` within bit-work budget
`C * (x.length + 1) ^ d`. -/
structure PolyTime where
  prog : List BitRamInstruction
  C : Nat
  d : Nat
  C_pos : 0 < C
  total (x : List Bool) : ∃ y : List Bool,
    runBitRam prog x (C * (x.length + 1) ^ d) = some y

end SpectralSoundness

end
