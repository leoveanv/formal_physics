/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Circuits.LocalGate
public import CombinatorialSoundness.Hamiltonian.EmbedOperator

/-!
# Global matrix evaluation of a local gate sequence

This module evaluates a chronological list of `LocalGate` instructions into a global qubit
operator, with optional post-gate local insertions at each gate's active ports.

## Role in the argument

`circuitMatrix` gives the global unitary semantics of Clifford encoders (`CliffordEncoder`),
CSS logical frames (`CSSCode`), and constant-depth correction circuits (`NiceQLTC`).

## Mathematical model

Gates in `program` are applied in chronological order from index `0` to `program.length - 1`,
so their matrix product is formed in reverse order (`(...).reverse.prod`). An optional family
`post` supplies a local multiplier applied immediately after each gate on that gate's exact
ports; omitting `post` defaults to the identity, yielding the ideal circuit unitary.

## Main declarations

- `CombinatorialSoundness.circuitMatrix`: global `QuditOperator 2 wire` of a local gate sequence.
-/

public section

namespace CombinatorialSoundness

/-- Evaluate a chronological sequence `program` of local qubit gates into a global operator on
`wire` by embedding each gate (optionally followed by a local operator `post t` on the same
ports) and multiplying in reverse chronological order. The default `post := fun _ ↦ 1` gives the
ideal circuit unitary. -/
@[expose] noncomputable def circuitMatrix {wire : Type} [Fintype wire] [DecidableEq wire]
    (program : List (LocalGate wire))
    (post : (t : Fin program.length) → QuditOperator 2 (Fin (program.get t).arity) := fun _ ↦ 1) :
    QuditOperator 2 wire :=
  (List.ofFn fun t : Fin program.length ↦
    embedOperator (program.get t).ports (post t * (program.get t).unitary.1)).reverse.prod

end CombinatorialSoundness

end
