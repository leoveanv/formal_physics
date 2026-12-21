/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Plan
public import SpectralSoundness.Compute.Words

/-!
# Working representations for classical circuit transformations

Separate terminated unary input fields from the working representation
used by the compiler. Every variable record is paired or framed. All
counts and indices are tallies so the representation pays for the actual
number of wires, even when none is acted on.

The rows below are classical data only. They do not carry the quantum
matrices, their entries or a witness.

* `Step.bits` and `Circuit.bits` serialize gates and their ordered arguments.
* `Plan.bits` also records the clean-wire information for the expanded computation.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open Compute History

/-- Gate code and framed operand list in gate order. -/
def gateBits (code : ℕ) (ports : List ℕ) : Bits :=
  pack (tally code) (series tally ports)

/-- Working description of an elementary step. -/
def Step.bits {d : ℕ} (g : Step d) : Bits :=
  gateBits g.gate.code (Timeline.workPorts g)

/-- Serialized gate list for a common register. -/
def stepBits {d : ℕ} (gs : List (Step d)) : Bits :=
  series Step.bits gs

/-- First the work width, then the witness width, output and the gate list. -/
def Circuit.bits (V : Circuit) : Bits :=
  pack (tally V.wires) (pack (tally V.witness) (pack (tally V.output.val) (stepBits V.gates)))

/-- The order on initialized wires is the left-to-right order of future tests. -/
def zeroBits {d : ℕ} (zs : List (Fin d)) : Bits :=
  series tally (zs.map Fin.val)

/-- Work width, initialization data, output, then the complete sequence of gates. -/
def Plan.bits {d : ℕ} (P : Plan d) : Bits :=
  pack (tally d) (pack (zeroBits P.zeros) (pack (tally P.output.val) (stepBits P.steps)))

end SpectralSoundness.Verifier

end
