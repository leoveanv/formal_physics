/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Reduction.LocalLiteralLanguage
public import CombinatorialSoundness.Hamiltonian.LocalLayout

/-!
# Input local Hamiltonian specifications

This module defines the syntactic input representation of a `k`-local qubit Hamiltonian of
bounded interaction degree `din` whose local terms are drawn from a fixed literal language `Γ`.

## Role in the argument

`InputHamiltonianSpec` is the input object accepted by the bit-RAM reduction (`encodeInput`),
interpreted semantically by `inputProjector` and `inputHamiltonian`, and quantified over in
the main combinatorial gap-amplification theorem.

## Mathematical model

An instance specifies `M > 0` variable-arity occurrences on `n` qubits, with each occurrence
having arity in `0, ..., k` and an ordered `LocalLayout` of degree at most `din`. Arity-0
occurrences are restricted to the two scalar literals `[false]` (global zero) and `[true]`
(global identity); positive-arity occurrences carry a bit word accepted by `Γ.recognizer` within
its polynomial clock bound on the unary-arity-prefixed input.

## Main declarations

- `CombinatorialSoundness.InputHamiltonianSpec`: syntactic description of a local qubit Hamiltonian.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Syntactic specification of an `M`-term (`M > 0`), `k`-local qubit Hamiltonian on `n`
qubits with interaction degree at most `din`, whose positive-arity terms are bit words accepted
by `Γ.recognizer` and whose arity-0 terms are the scalar literals `[false]` and `[true]`. -/
structure InputHamiltonianSpec (Γ : LocalLiteralLanguage) (k din n : Nat) where
  M : Nat
  M_pos : 0 < M
  arity : Fin M → Fin (k + 1)
  layout : LocalLayout n M din (fun i ↦ (arity i).val)
  word : Fin M → List Bool
  -- Arity 0 allows only scalar false/true; positive arity requires acceptance by `Γ.recognizer`.
  valid (i : Fin M) :
    if (arity i).val = 0 then word i = [false] ∨ word i = [true] else
      let x := List.replicate (arity i).val true ++ (false :: word i)
      runBitRam Γ.recognizer.prog x
        (Γ.recognizer.C * (x.length + 1) ^ Γ.recognizer.d) = some [true]

end CombinatorialSoundness

end
