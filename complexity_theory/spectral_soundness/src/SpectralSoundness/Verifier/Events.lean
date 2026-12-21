/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Bits

/-!
# One fresh target for each original operand

Expand a work program into a list of elementary operations and moves.
Each elementary operation is followed by one move per port in port order.
An original SWAP is an elementary operation. A routing move, in contrast,
never generates further moves. The resulting event count is the actual
number of slots before padding, including original idles and routing moves.

A routing configuration records a permutation of the whole enlarged register.
The current location of a logical wire is its image under the permutation.
At a move the old location trades places with the next untouched target.

* `events` gives the exact move sequence for each original step.
* `Routing` records the current permutation; `fresh` tracks unused targets.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open Compute

/-- An operation on logical ports or a single relocation of a logical wire. -/
inductive Event (d : ℕ) where
  | apply (g : Step d)
  | move (w : Fin d)

variable {d n : ℕ}

/-- The move list follows the gate's operand order. -/
def events (g : Step d) : List (Event d) :=
  .apply g :: (List.ofFn fun i ↦ Event.move (g.ports i))

/-- Only moves consume fresh targets. -/
def Event.cost : Event d → ℕ
  | .apply _ => 0
  | .move _ => 1

/-- One-bit tag followed by either a gate record or an operand index. -/
def Event.bits : Event d → Bits
  | .apply g => false :: g.bits
  | .move w => true :: tally w.val

/-- All locations, including retired ones, are represented. -/
structure Routing (d n : ℕ) where
  /-- Count of targets already used. -/
  used : ℕ
  /-- Current permutation of original wires and reserved targets. -/
  perm : Equiv.Perm (Fin (d + n))

namespace Routing

/-- The enlarged circuit initially uses the original locations. -/
def start (d n : ℕ) : Routing d n := ⟨0, Equiv.refl _⟩

/-- Current location of an original logical wire. -/
def live (r : Routing d n) : Fin d ↪ Fin (d + n) :=
  (Fin.castAddEmb n).trans r.perm.toEmbedding

/-- Untouched physical targets remain fixed by the permutation. -/
def fresh (r : Routing d n) : Prop :=
  ∀ i : Fin n, r.used ≤ i.val → r.perm (Fin.natAdd d i) = Fin.natAdd d i

/-- The exact classical configuration for one routing pass. -/
def bits (r : Routing d n) : Bits :=
  pack (tally r.used) (series tally (List.ofFn fun i ↦ (r.perm i).val))

end Routing

end SpectralSoundness.Verifier

end
