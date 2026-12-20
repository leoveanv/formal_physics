/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Codes.SignedPauli
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Max
public import Mathlib.InformationTheory.Hamming

/-!
# Stabilizer code with complete logical-Z frame

This module defines an `[[k + r, k]]` qubit stabilizer code via a complete commuting independent
frame of `k + r` Hermitian signed Pauli operators.

## Role in the argument

`StabilizerCode` is the foundation of `CliffordEncoder` and `CSSCode`, which are carried by
the standing quantum locally testable code family interface `NiceQLTC`.

## Mathematical model

The frame `zFrame : Fin (k + r) → Fin 4 × (Fin (k + r) → Fin 4)` stores `k` logical `Z`
operators in positions `0, ..., k - 1` followed by `r` stabilizer generators in positions
`k, ..., k + r - 1` (only the final `r` impose the `+1` code-space condition). Every entry
has real sign `±1` (`real_sign`), all entries pairwise commute (`commute`), and no nonempty
subset multiplies to a scalar multiple of the identity (`independent`).

## Main declarations

- `StabilizerCode`: commuting independent Hermitian Pauli `Z`-frame on `k + r`
  qubits.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Stabilizer code encoding `k` logical qubits into `k + r` physical qubits via a complete
commuting, independent frame `zFrame` of Hermitian (`±1`-signed) Pauli operators. The first
`k` entries are logical `Z` operators; the final `r` entries generate the code stabilizer. -/
structure StabilizerCode (k r : ℕ) where
  zFrame : Fin (k+r) → Fin 4 × (Fin (k+r) → Fin 4)
  -- Every frame operator has phase `+1` or `-1`, hence is Hermitian.
  real_sign : ∀ i, (zFrame i).1.val % 2 = 0
  commute : ∀ i j, signedPauli (zFrame i).1 (zFrame i).2 * signedPauli (zFrame j).1 (zFrame j).2 =
    signedPauli (zFrame j).1 (zFrame j).2 * signedPauli (zFrame i).1 (zFrame i).2
  -- No nonempty subset of frame operators multiplies to a global phase times the identity.
  independent : ∀ A : Finset (Fin (k+r)), A.Nonempty → ∀ s : Fin 4,
    (List.ofFn fun i ↦ if i ∈ A then signedPauli (zFrame i).1 (zFrame i).2 else 1).prod ≠
      (Complex.I ^ s.val) • (1 : QuditOperator 2 (Fin (k+r)))

end CombinatorialSoundness

end
