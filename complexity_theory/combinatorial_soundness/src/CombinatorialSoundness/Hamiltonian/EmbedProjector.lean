/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.EmbedOperator
public import CombinatorialSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Embedded orthogonal projectors

This module lifts a local orthogonal projector to a global register while proving that both
Hermiticity and idempotence are preserved by `embedOperator`.

## Role in the argument

Used by `SampledHamiltonian`, `InputProjector`, and `SwapSampler.Decode` so that global
check operators carry certified projector proofs derived from their local definitions rather than
postulated globally.

## Mathematical model

Because `embedOperator` conjugates `P ⊗ₖ 1` by a basis permutation, conjugate-transpose and
matrix multiplication distribute across both the reindexing equivalence and the Kronecker product,
reducing global Hermiticity and idempotence directly to the local laws on `P`.

## Main declarations

- `embedProjector`: lift a certified local orthogonal projector to a global one.
-/

public section

namespace CombinatorialSoundness

/-- Lift a local orthogonal projector `P` on `localWire` to the global register `wire` along
`place`, deriving both Hermiticity and idempotence of the embedded operator from those of `P`.
-/
@[expose] noncomputable def embedProjector {q : ℕ} {localWire wire : Type}
    [Fintype localWire] [DecidableEq localWire] [Fintype wire] [DecidableEq wire]
    (place : localWire ↪ wire)
    (P : {A : QuditOperator q localWire // IsOrthogonalProjector A}) :
    {B : QuditOperator q wire // IsOrthogonalProjector B} := by
  classical
  refine ⟨embedOperator place P.1, ?_, ?_⟩
  · -- Basis reindexing and Kronecker product with `1` preserve Hermiticity.
    unfold embedOperator
    apply Matrix.IsHermitian.submatrix
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
      P.property.1.eq, Matrix.conjTranspose_one]
  · -- Basis reindexing is an equivalence, so multiplication pulls inside `⊗ₖ`.
    let _ : DecidableEq ({x // x ∉ Set.range place} → Fin q) :=
      fun a b ↦ Classical.propDecidable (a = b)
    unfold embedOperator
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, P.property.2, Matrix.one_mul]

end CombinatorialSoundness

end
