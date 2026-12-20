/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Codes.StabilizerCode
public import CombinatorialSoundness.Circuits.CircuitMatrix

/-!
# Ancilla-free Clifford encoding circuit

This module specifies a local Clifford gate circuit that maps the computational-basis single-qubit
`Z` operators onto the complete `zFrame` of a `StabilizerCode`.

## Role in the argument

`CliffordEncoder` is bundled inside `CSSCode` to relate physical check/logical Pauli frames to
unencoded qubits via an explicit local Clifford circuit.

## Mathematical model

The circuit `gates` acts on the `k + r` physical qubits without ancillas. Every gate locally
conjugates Pauli strings to signed Pauli strings (`local_clifford`), and the overall unitary
`circuitMatrix gates` conjugates the single-qubit `Z` on wire `i` to `Q.zFrame i`
(`conjugates`), establishing the logical-plus-stabilizer `Z` frame.

## Main declarations

- `CombinatorialSoundness.CliffordEncoder`: local Clifford circuit realizing `Q.zFrame`.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Ancilla-free local Clifford circuit encoding a `StabilizerCode Q`: each gate preserves the
Pauli group under conjugation (`local_clifford`), and the full circuit conjugates single-qubit
`Z` on wire `i` to `Q.zFrame i` (`conjugates`). -/
structure CliffordEncoder {k r : ℕ} (Q : StabilizerCode k r) where
  gates : List (LocalGate (Fin (k+r)))
  local_clifford : ∀ t : Fin gates.length, ∀ p : Fin (gates.get t).arity → Fin 4,
    ∃ h : Fin 4 × (Fin (gates.get t).arity → Fin 4),
      (gates.get t).unitary.1 * pauliString p * (gates.get t).unitary.1.conjTranspose =
        signedPauli h.1 h.2
  conjugates : ∀ i : Fin (k+r),
    circuitMatrix gates * pauliString (fun j ↦ if j = i then 3 else 0) *
      (circuitMatrix gates).conjTranspose = signedPauli (Q.zFrame i).1 (Q.zFrame i).2

end CombinatorialSoundness

end
