/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Complexity.BitRAM.PolyTime
public import CombinatorialSoundness.Hamiltonian.QuditOperator
public import CombinatorialSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Parametric local literal language

This module defines the fixed presentation `Γ` of local qubit projectors over which input local
Hamiltonians are specified.

## Role in the argument

`LocalLiteralLanguage` parameterizes `InputHamiltonianSpec`, `inputProjector`,
`decodeSwapSampler`, and the top-level combinatorial gap-amplification theorem. Making the
reduction parametric in `Γ` ensures that the bit-RAM generator copies and preserves input literal
words syntactically rather than enumerating or synthesizing arbitrary dense matrices.

## Mathematical model

A language `Γ` provides a uniform polynomial-time bit-RAM `recognizer` that decides which
unary-arity-prefixed bit words are valid local projector literals, together with a `denote` map
assigning each accepted positive-arity literal a certified orthogonal projector on `a` qubits.
No universality or dense-matrix enumeration assumption is baked into the language interface.

## Main declarations

- `CombinatorialSoundness.LocalLiteralLanguage`: literal recognizer and projector denotation.
-/

@[expose] public section

namespace CombinatorialSoundness

/-- Fixed presentation of local qubit projector literals. Exact projector meanings are given
parametrically by `denote` on bit words accepted by the polynomial-time `recognizer`; no
universality or dense-matrix enumeration is assumed. -/
structure LocalLiteralLanguage where
  recognizer : PolyTime
  denote (a : Nat) (w : List Bool) (ha : 0 < a)
      (hw : let x := List.replicate a true ++ (false :: w)
            runBitRam recognizer.prog x
              (recognizer.C * (x.length + 1) ^ recognizer.d) = some [true]) :
      {P : QuditOperator 2 (Fin a) // IsOrthogonalProjector P}

end CombinatorialSoundness

end
