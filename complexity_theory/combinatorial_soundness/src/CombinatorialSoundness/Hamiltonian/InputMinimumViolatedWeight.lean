/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Order.Lattice.Nat
public import CombinatorialSoundness.Hamiltonian.InputProjector

/-!
# Minimum input violated weight

Each unit vector on the original qubits determines a natural number of rejected
occurrences. Taking the least such count before dividing by the original list length
keeps scalar terms and repeated projectors in the same normalization.
-/

public section

namespace CombinatorialSoundness

/-- Least fraction of input occurrences with nonzero action on a single unit vector. -/
@[expose] noncomputable def inputMinimumViolatedWeight {Γ : LocalLiteralLanguage}
    {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n) : ℝ := by
  classical
  let counts := Set.range fun ξ : {v : EuclideanSpace ℂ (Fin n → Fin 2) // ‖v‖ = 1} ↦
    (Finset.univ.filter fun i : Fin H.M ↦ (inputProjector H i).1.mulVec ξ.val ≠ 0).card
  exact ((sInf counts : ℕ) : ℝ) / (H.M : ℝ)

end CombinatorialSoundness

end
