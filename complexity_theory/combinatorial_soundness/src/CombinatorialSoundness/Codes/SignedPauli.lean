/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Codes.PauliString

/-!
# Signed Pauli operators

This module equips an `n`-qubit `pauliString` with a fourth-root-of-unity phase factor
`i^s` (`s : Fin 4`).

## Role in the argument

`signedPauli` represents elements of the full `n`-qubit Pauli group used in stabilizer frames
(`StabilizerCode`), Clifford gate conjugation (`CliffordEncoder`), and CSS stabilizer
identification (`CSSCode`).

## Mathematical model

Multiplying `pauliString p` by `Complex.I ^ s.val` covers all four Pauli group phases
`1, i, -1, -i`. Restricting to Hermitian stabilizers corresponds to even phase exponents
`s.val % 2 = 0` (`±1`).

## Main declarations

- `CombinatorialSoundness.signedPauli`: `n`-qubit Pauli operator scaled by `i^s`.
-/

public section

namespace CombinatorialSoundness

/-- Signed `n`-qubit Pauli operator `i^s • pauliString p`, covering all four Pauli-group
global phases `1, i, -1, -i` via `s : Fin 4`. -/
@[expose] noncomputable def signedPauli {n : ℕ} (s : Fin 4) (p : Fin n → Fin 4) :
    QuditOperator 2 (Fin n) :=
  (Complex.I ^ s.val) • pauliString p

end CombinatorialSoundness

end
