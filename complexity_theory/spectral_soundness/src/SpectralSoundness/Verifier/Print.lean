/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Time
public import SpectralSoundness.Verifier.RouteCount
public import SpectralSoundness.Generator.Typed
public import SpectralSoundness.Compute.Numbers

/-!
# Internal routing records and the final wire stream

Each event produces one physical instruction and the next permutation.
A scan prefix retains the number of used targets, the complete permutation,
and the physical instructions already emitted. Initial and final layout
records additionally contain the designated output and initialized wires.

The wire stream is the actual gamma-coded gate history. It orders the four
families exactly as the occurrence equivalence does. This gives separate
interfaces for computing the stream and for identifying it with the
semantics of the printed Hamiltonian.

* `item` and `Record` describe the output and evidence for a single routing step.
* `tape` serializes the ordered records for the corresponding instance.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History Compute Generator

variable {d n : ℕ}

namespace Routing

/-- Instruction and permutation paired on output of an individual move. -/
def item (g : Step (d + n)) (r : Routing d n) : Bits := pack g.bits r.bits

/-- The subroutine receives only the data of the current event and permutation,
with the width of the logical register to locate the first fresh wire. -/
def request (r : Routing d n) (e : Event d) : Bits :=
  pack (tally d) (pack e.bits r.bits)

/-- An indexed family of valid single transitions for uniformity proofs. -/
structure Record where
  /-- Original wire count. -/
  d : ℕ
  /-- Number of available spare positions. -/
  n : ℕ
  /-- State before emission. -/
  before : Routing d n
  /-- Next event. -/
  event : Event d
  /-- Current physical operation. -/
  step : Step (d + n)
  /-- State just after emission. -/
  after : Routing d n
  /-- One actual transition. -/
  run : Emit before event step after

/-- Logical width and gate list before expansion into routing events. -/
def input (gs : List (Step d)) : Bits :=
  pack (tally d) (stepBits gs)

/-- The number of spares followed by the ordered list of events. -/
def expanded (gs : List (Step d)) : Bits :=
  pack (tally (operands gs)) (series Event.bits (gs.flatMap events))

end Routing

namespace Plan

/-- The full size and use count of the history are part of the list header. -/
noncomputable def tape (P : Plan d) (K : ℕ) : Bits :=
  let C := P.timeline K
  inputBits (P.qubits K)
    (List.ofFn fun i : Fin (Timeline.count (P.time K) P.zeros.length) ↦
      let r := Timeline.order (P.time K) P.zeros.length i
      ⟨C.ports r, (C.label r).literal⟩)

/-- The actual local Hamiltonian instance for a sparse work program. -/
noncomputable def instanceAt (P : Plan d) (K : ℕ) (sp : ∀ i, P.uses i ≤ 3) :
    InputHamiltonianSpec language 6 42 (P.qubits K) :=
  (P.timeline K).instanceAt (P.timeline_sparse K sp) (P.fits K)

end Plan

end SpectralSoundness.Verifier

end
