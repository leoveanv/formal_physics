/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Projection
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Undoing a circuit at each clock time

Work in the computational basis of all work wires. Each step is a
unitary on this space. At time j remove precisely the first j gates.
The change of basis preserves the mass of each slice, turns each
propagation residual into a plain difference, and transports the last
projector by conjugation. During an initial idle interval it changes
nothing, so the individual initialization costs need no comparison.
-/

@[expose] public section

namespace SpectralSoundness.History

open Matrix
open scoped Matrix

variable {A : Type} [Fintype A] [DecidableEq A] {T : ℕ}

noncomputable section

/-- Ordered product of the gates strictly before the given time. -/
def forward (U : Fin T → unitaryGroup A ℂ) : Fin (T + 1) → unitaryGroup A ℂ :=
  Fin.induction 1 fun i V ↦ U i * V

/-- The gate acts after the preceding computation. -/
theorem forward_succ (U : Fin T → unitaryGroup A ℂ) (i : Fin T) :
    forward U i.succ = U i * forward U i.castSucc := by
  unfold forward
  rw [Fin.induction_succ]

/-- A check inside the idle prefix sees the original work coordinates. -/
theorem forward_idle (U : Fin T → unitaryGroup A ℂ) (j : Fin (T + 1))
    (idle : ∀ i : Fin T, i.val < j.val → U i = 1) : forward U j = 1 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [forward_succ, idle i (Fin.val_succ i ▸ Nat.lt_succ_self _), one_mul]
    exact ih fun r h ↦ idle r (lt_trans h (Nat.lt_succ_self _))

/-- The squared norm in coordinates, also defined for unnormalized slices. -/
def weight {B : Type} [Fintype B] (x : B → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

/-- Removing the computation from a work vector. -/
def undo (V : unitaryGroup A ℂ) (x : A → ℂ) : A → ℂ := V.valᴴ *ᵥ x

/-- The final reject test in the initial basis. -/
def pull (V : unitaryGroup A ℂ) (P : Matrix A A ℂ) : Matrix A A ℂ :=
  V.valᴴ * P * V.val

private theorem right_inverse (V : unitaryGroup A ℂ) : V.val * V.valᴴ = 1 :=
  V.property.2

/-- Conjugation preserves both Hermiticity and idempotence. -/
theorem pull_projector (V : unitaryGroup A ℂ) {P : Matrix A A ℂ}
    (h : IsOrthogonalProjector P) : IsOrthogonalProjector (pull V P) := by
  refine ⟨isHermitian_conjTranspose_mul_mul _ h.1, ?_⟩
  unfold pull
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.val, ← Matrix.mul_assoc V.val,
    right_inverse, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ P P, h.2]

/-- Uncomputation is isometric on each slice separately. -/
theorem weight_undo (V : unitaryGroup A ℂ) (x : A → ℂ) : weight (undo V x) = weight x := by
  have inv : V.valᴴᴴ * V.valᴴ = 1 := by rw [conjTranspose_conjTranspose, right_inverse]
  have h := State.mass_mul_of_isometry inv (Matrix.of fun i (_ : Unit) ↦ x i)
  simp only [mass, Fintype.sum_unique, Matrix.mul_apply, Matrix.of_apply] at h
  exact h

/-- The transported output test on an arbitrary initial vector. -/
theorem weight_pull (V : unitaryGroup A ℂ) (P : Matrix A A ℂ) (x : A → ℂ) :
    weight (pull V P *ᵥ x) = weight (P *ᵥ V.val *ᵥ x) := by
  rw [pull, ← mulVec_mulVec, ← mulVec_mulVec]
  exact weight_undo V _

/-- Evaluated on the undone terminal slice, the test charges the physical reject mass. -/
theorem weight_pull_undo (V : unitaryGroup A ℂ) (P : Matrix A A ℂ) (x : A → ℂ) :
    weight (pull V P *ᵥ undo V x) = weight (P *ᵥ x) := by
  rw [weight_pull, undo, mulVec_mulVec x, right_inverse, one_mulVec]

/-- No gate approximation or triangle inequality enters the propagation cost. -/
theorem weight_step (U : Fin T → unitaryGroup A ℂ) (i : Fin T) (x y : A → ℂ) :
    weight (undo (forward U i.succ) y - undo (forward U i.castSucc) x) =
      weight (y - (U i).val *ᵥ x) := by
  have step : undo (forward U i.succ) ((U i).val *ᵥ x) =
      undo (forward U i.castSucc) x := by
    rw [forward_succ]
    change ((U i).val * (forward U i.castSucc).val)ᴴ *ᵥ (U i).val *ᵥ x = _
    rw [conjTranspose_mul, mulVec_mulVec, Matrix.mul_assoc,
      show (U i).valᴴ * (U i).val = 1 from (U i).property.1, Matrix.mul_one]
    rfl
  rw [← step, ← weight_undo (forward U i.succ) (y - _)]
  simp only [undo, mulVec_sub]

end

end SpectralSoundness.History

end
