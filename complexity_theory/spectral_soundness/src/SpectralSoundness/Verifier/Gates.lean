/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Alphabet

/-!
# Exact identities for the verifier alphabet

The history construction uses both inverse identities for each elementary gate.
The Hadamard columns have squared entries one half and opposite cross terms.
The phase is diagonal with unit modulus, and the four classical actions are
involutions on basis assignments.

* `Gate.isometry` and `Gate.coisometry` give the column and row identities.
* `Gate.idle_step` keeps the entire register fixed during the initialization prefix.
* `Gate.code_injective` and `Gate.arity_bound` control decoding and the work-port count.
-/

public section

namespace SpectralSoundness.Verifier.Gate

open Matrix

private theorem star_scale : star scale = scale := by
  simp [scale]

private theorem scale_mul : scale * scale = 2⁻¹ := by
  rw [← sq, scale, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

-- The two conjugate factors contribute two, cancelling the square of the scale.
private theorem phase_norm : star ((1 + Complex.I) * scale) * ((1 + Complex.I) * scale) = 1 := by
  rw [mul_comm, star_mul, star_scale, star_add, star_one, Complex.star_def, Complex.conj_I,
    mul_comm scale, mul_mul_mul_comm, scale_mul, ← sub_eq_add_neg, ← sq_sub_sq, Complex.I_sq]
  norm_num

private theorem phase_isometry : phase.matrixᴴ * phase.matrix = 1 := by
  let p := fun z : Fin 1 → Fin 2 ↦ if z 0 = 0 then 1 else (1 + Complex.I) * scale
  change (diagonal p)ᴴ * diagonal p = 1
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_eq_one]
  funext z
  simp only [Pi.star_apply, Pi.one_apply, p]
  split <;> simp only [phase_norm, star_one, mul_one]

-- Evaluation at the unique port identifies one-qubit assignments with individual bits.
private theorem hadamard_isometry : hadamard.matrixᴴ * hadamard.matrix = 1 := by
  let H := Matrix.of fun z w : Fin 1 → Fin 2 ↦
    if z 0 = 1 ∧ w 0 = 1 then -scale else scale
  change Hᴴ * H = 1
  let e := Equiv.funUnique (Fin 1) (Fin 2)
  have eval (b : Fin 2) : e.symm b 0 = b := rfl
  ext x y
  have he : x = y ↔ x 0 = y 0 := e.apply_eq_iff_eq.symm
  rw [Matrix.mul_apply, Matrix.one_apply, ← e.symm.sum_comp, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, H, Matrix.of_apply, he, eval]
  generalize x 0 = i, y 0 = j
  fin_cases i <;> fin_cases j <;> norm_num [star_scale, scale_mul]

-- The column at x is supported only at f x, and distinct inputs have distinct images.
private theorem classical_isometry {m : ℕ} (f : (Fin m → Fin 2) → Fin m → Fin 2)
    (h : Function.Involutive f) : (classicalGate f)ᴴ * classicalGate f = 1 := by
  ext x y
  simp [classicalGate, Matrix.mul_apply, Matrix.one_apply, mul_ite, h.injective.eq_iff, eq_comm]

-- Both controlled actions leave their controls unchanged between the two target updates.
private theorem bit_twice : ∀ a b : Fin 2, a + b + b = a := by decide

private theorem controlled_involutive : Function.Involutive controlledAction := by
  intro z
  funext i
  by_cases h : i = 1 <;> simp [controlledAction, h, bit_twice]

private theorem toffoli_involutive : Function.Involutive toffoliAction := by
  intro z
  funext i
  by_cases h : i = 2 <;> simp [toffoliAction, h, bit_twice]

private theorem swap_involutive : Function.Involutive swapAction := by
  intro z
  funext i
  fin_cases i <;> simp [swapAction]

/-- Elementary verifier gates preserve inner products on their ordered work ports. -/
theorem isometry (g : Gate) : g.matrixᴴ * g.matrix = 1 := by
  cases g with
  | idle => simp [matrix]
  | hadamard => exact hadamard_isometry
  | phase => exact phase_isometry
  | flip =>
    exact classical_isometry (fun z i ↦ z i + 1) (fun z ↦ funext fun i ↦ bit_twice (z i) 1)
  | controlled => exact classical_isometry controlledAction controlled_involutive
  | toffoli => exact classical_isometry toffoliAction toffoli_involutive
  | swap => exact classical_isometry swapAction swap_involutive

/-- The same adjoint is a right inverse since the gate matrices are finite and square. -/
theorem coisometry (g : Gate) : g.matrix * g.matrixᴴ = 1 :=
  mul_eq_one_comm.mp g.isometry

/-- The empty work register contributes a scalar identity, even after placement. -/
theorem idle_step {d : ℕ} (g : Step d) (h : g.gate = .idle) : g.matrix = 1 := by
  rcases g with ⟨g, ports⟩
  cases h
  simp only [Step.matrix, matrix, embedOperator, Matrix.one_kronecker_one,
    Matrix.submatrix_one_equiv]

/-- The code printed for a gate determines its symbol and hence its operand count. -/
theorem code_injective : Function.Injective Gate.code := by
  intro a b
  cases a <;> cases b <;> decide

/-- At most three work ports are needed alongside the clock ports of a propagation check. -/
theorem arity_bound (g : Gate) : g.arity ≤ 3 := by
  cases g <;> decide

end SpectralSoundness.Verifier.Gate

end
