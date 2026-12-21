/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.PromotionLayout
public import SpectralSoundness.Hamiltonian.InputHamiltonian
public import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Exact energy preservation under scalar promotion

The extra ports change the declared supports, not the action on the enlarged register.
A unary zero or identity acts globally as the same scalar, and each original positive-arity
projector embeds along the prefix inclusion without reordering. Summing this identity
lets us compare the two minima even for states entangled with the added wires.

* `inputProjector_promoteScalars` compares the two lists occurrence by occurrence.
* `inputHamiltonian_promoteScalars` and `groundEnergy_promoteScalars` identify the raw
  operator up to identity extension and the raw minima exactly.
* `normalizedEnergy_promoteScalars` retains the uniform occurrence weights.

This is a semantic comparison. Any subsequent compilation starts with the augmented list.
-/

public section

namespace SpectralSoundness.Input

open Hamiltonian

-- A zero check contributes nothing, irrespective of how many idle wires are appended.
private theorem embed_zero {a n : ℕ} (p : Fin a ↪ Fin n) :
    embedOperator p (0 : QuditOperator 2 (Fin a)) = 0 := by
  rw [embedOperator, Matrix.zero_kronecker, Matrix.submatrix_zero]
  rfl

-- The shift by one takes the identity to zero on either register.
private theorem embed_one {a n : ℕ} (p : Fin a ↪ Fin n) :
    embedOperator p (1 : QuditOperator 2 (Fin a)) = 1 := by
  have h := embedOperator_shift p (1 : QuditOperator 2 (Fin a)) 1
  rw [one_smul, sub_self, embed_zero, one_smul] at h
  exact sub_eq_zero.mp h.symm

-- Package the dependent ports and local operator together when splitting on the original arity.
private noncomputable def rowOperator {Γ : LocalLiteralLanguage} {k n : ℕ}
    (r : PositiveRow Γ k n) : QuditOperator 2 (Fin n) :=
  embedOperator r.wires (Γ.denote r.arity.val r.word r.pos r.valid).1

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    (hk : 2 ≤ k)

/-- Each promoted occurrence acts as the original projector tensored with identity
on all M new wires, including the private wire of a promoted scalar. -/
theorem inputProjector_promoteScalars (i : Fin H.M) :
    (inputProjector (promoteScalars H hk) i).1 =
      embedOperator (Fin.castAddEmb H.M) (inputProjector H i).1 := by
  have hp := promoteScalars_arity_pos H hk i
  simp only [inputProjector, dite_eq_right hp.ne']
  change rowOperator (promotedRow H hk i) =
    embedOperator (Fin.castAddEmb H.M) (inputProjector H i).1
  by_cases h : (H.arity i).val = 0
  · rw [promotedRow, dite_eq_left h]
    -- Only the scalar bit matters: both possible matrices are fixed by extension.
    by_cases hw : H.word i = [true] <;>
      simp [rowOperator, promotedLanguage, inputProjector, h, hw, embed_one, embed_zero]
  · rw [promotedRow, dite_eq_right h]
    -- A tagged original word denotes the old operator on the same ordered ports.
    simp only [inputProjector, dite_eq_right h]
    exact (embedOperator_trans (H.layout.wires i) _ (Fin.castAddEmb H.M)).symm

/-- Adding the private wires to all rows gives identity extension of the unweighted sum. -/
theorem inputHamiltonian_promoteScalars :
    (inputHamiltonian (promoteScalars H hk)).1 =
      embedOperator (Fin.castAddEmb H.M) (inputHamiltonian H).1 := by
  change (∑ i : Fin H.M, (inputProjector (promoteScalars H hk) i).1) =
    embedOperator _ (∑ i, (inputProjector H i).1)
  rw [embedOperator_sum]
  exact Finset.sum_congr rfl fun i _ ↦ inputProjector_promoteScalars H hk i

/-- The extra qubits cannot lower the minimum, even without any restriction on their state. -/
theorem groundEnergy_promoteScalars :
    groundEnergy (inputHamiltonian (promoteScalars H hk)) = groundEnergy (inputHamiltonian H) :=
  groundEnergy_embed _ _ _ (inputHamiltonian_promoteScalars H hk)

/-- Exact equality of energy densities, using each list's own row count. -/
theorem normalizedEnergy_promoteScalars :
    groundEnergy (inputHamiltonian (promoteScalars H hk)) / (promoteScalars H hk).M =
      groundEnergy (inputHamiltonian H) / H.M := by
  rw [groundEnergy_promoteScalars, promoteScalars_M]

end SpectralSoundness.Input

end
