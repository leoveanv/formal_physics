/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.EmbedOperator
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Embedding a local rejection projector

The weighted Hamiltonian uses global matrices even though each check is specified only on
its ordered ports. Tensoring with the identity preserves the two projector laws. Reindexing
by a basis equivalence preserves them as well: conjugate transpose respects the reindexing,
and in the product the index of summation runs through the whole basis.

* `embedProjector` supplies the global projector and its certificate to `sampledHamiltonian`.
  It needs no assumption about the state on the complementary wires.

The certificate is adapted from Leoveanu-Condrei Claudiu's Hamiltonian library.
-/

public section

namespace SpectralSoundness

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

end SpectralSoundness

end
