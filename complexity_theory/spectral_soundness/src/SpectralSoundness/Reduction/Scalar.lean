/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Output
public import SpectralSoundness.Reduction.Preprocessing
public import SpectralSoundness.Amplification.Budget
import SpectralSoundness.State.Energy
import Mathlib.Tactic.NormNum

/-!
# The two scalar exits

A scalar reject projector has only two possible values. The recorded bit indicates
which. If even one scalar is the identity, the raw input minimum is at least one.
The output can reject with certainty, regardless of the other rows. If no scalar
rejects and no row has a port, both Hamiltonians are zero.

* `scalar` is one unary check with price one and no neighbors.
* `scalar_guarantees` proves both endpoints for these two exits. A positive-arity
  row is never discarded merely because its matrix happens to be scalar.
-/

public section

namespace SpectralSoundness.Output

open Hamiltonian

/-- One check on one qubit, used when the input contains an identity scalar or has
only zero scalars. No variable-sized register is stored at this site. -/
@[expose] noncomputable def scalar (reject : Bool) : Output where
  sites := 1
  dim := 2
  degree := 0
  count := 1
  checks :=
    { dim_ge_two := le_rfl
      arity := fun _ ↦ 1
      layout :=
        { wires := fun _ ↦ Function.Embedding.refl _
          degree_le := by
            intro i
            rw [Subsingleton.elim i (0 : Fin 1)]
            simp }
      term := fun _ ↦ if reject then ⟨1, Matrix.isHermitian_one, one_mul _⟩
        else ⟨0, Matrix.isHermitian_zero, zero_mul _⟩
      weight := fun _ ↦ 1
      weight_nonneg := fun _ ↦ zero_le_one
      weight_sum := by simp }

/-- The sole check rejects with probability one or zero on every unit state. -/
theorem scalar_energy (reject : Bool) :
    (scalar reject).energy = if reject then 1 else 0 := by
  let H : ProjectorEnsemble 1 2 2 0 1 := (scalar reject).checks
  change groundEnergy (sampledHamiltonian H) = _
  obtain ⟨v, _, _, hm, hE⟩ := exists_ground_sampled_rejection H
  have he (P : QuditOperator 2 (Fin 1)) :
      embedOperator (Function.Embedding.refl (Fin 1)) P = P := by
    ext x y
    rw [embedOperator_entry]
    simp [Function.comp_def]
  rw [← hE]
  cases reject
  · simp [H, scalar, embedProjector, he, mass]
  · simp [H, scalar, embedProjector, he, hm]

/-- The ceiling is at most one for every pair of input bounds. -/
theorem cap_le_one (k Δ : ℕ) : (Schedule.cap k Δ : ℝ) ≤ 1 := by
  rw [Schedule.cap_real]
  exact one_div_le_one_div_of_le zero_lt_one
    (Nat.one_le_cast.mpr (Schedule.capDenominator_pos k Δ)) |>.trans (by norm_num)

/-- A detected scalar rejection or an empty active list settles both the exact-zero
and all-state endpoints. The comparison uses the original row count throughout. -/
theorem scalar_guarantees {Γ : LocalLiteralLanguage} {k Δ n : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (G : ℕ)
    (hexit : Input.hasScalarOne H = true ∨ (Input.nonemptyIndices H).length = 0) :
    let u := groundEnergy (inputHamiltonian H) / (H.M : ℝ)
    let o := scalar (Input.hasScalarOne H)
    (u = 0 → o.energy = 0) ∧ (Schedule.cap k Δ : ℝ) * min (G * u) 1 ≤ o.energy := by
  intro u o
  have hM : 0 < (H.M : ℝ) := Nat.cast_pos.mpr H.M_pos
  dsimp only [o]
  rw [scalar_energy]
  cases h : Input.hasScalarOne H with
  | false =>
    have hempty := hexit.resolve_left (by simp [h])
    have hu : u = 0 := by
      unfold u
      rw [Input.groundEnergy_empty H h hempty, zero_div]
    simp [hu]
  | true =>
    have hu : 0 < u := div_pos (lt_of_lt_of_le zero_lt_one (Input.scalarOne_le_input H h)) hM
    simp only [ite_true]
    refine ⟨fun hz ↦ (hu.ne' hz).elim, ?_⟩
    exact (mul_le_of_le_one_right (Schedule.cap_pos k Δ).le (min_le_right _ _)).trans
      (cap_le_one k Δ)

end SpectralSoundness.Output

end
