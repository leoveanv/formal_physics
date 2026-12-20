/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.InputHamiltonianSpec
public import CombinatorialSoundness.Hamiltonian.EmbedProjector

/-!
# Denotation of a single input projector

This module interprets one syntactic occurrence of an `InputHamiltonianSpec` as a certified
global orthogonal projector on `n` qubits.

## Role in the argument

`inputProjector` is summed by `inputHamiltonian` to define the input Hamiltonian operator and
is matched term-for-term during swap-sampler preprocessing and completeness/soundness proofs.

## Mathematical model

An arity-0 occurrence denotes the global identity projector when its word is `[true]` and the
global zero projector when its word is `[false]`. A positive-arity occurrence decodes its local
projector via `Γ.denote` (justified by `H.valid i`) and embeds it onto the ordered ports
`H.layout.wires i` using `embedProjector`.

## Main declarations

- `CombinatorialSoundness.inputProjector`: global orthogonal projector denoted by check `i` of `H`.
-/

public section

namespace CombinatorialSoundness

/-- Global orthogonal projector on `n` qubits denoted by the `i`-th occurrence of an input
specification `H`. Arity-0 literals denote global `0` or `1`; positive-arity literals are
interpreted by `Γ.denote` and embedded along `H.layout.wires i`. -/
@[expose] noncomputable def inputProjector {Γ : LocalLiteralLanguage} {k din n : Nat}
    (H : InputHamiltonianSpec Γ k din n) (i : Fin H.M) :
    {A : QuditOperator 2 (Fin n) // IsOrthogonalProjector A} := by
  classical
  by_cases ha : (H.arity i).val = 0
  · exact if H.word i = [true] then ⟨1, Matrix.isHermitian_one, one_mul _⟩
      else ⟨0, Matrix.isHermitian_zero, zero_mul _⟩
  · exact embedProjector (H.layout.wires i) (Γ.denote (H.arity i).val (H.word i)
      (Nat.pos_of_ne_zero ha) (by simpa [ha] using H.valid i))

end CombinatorialSoundness

end
