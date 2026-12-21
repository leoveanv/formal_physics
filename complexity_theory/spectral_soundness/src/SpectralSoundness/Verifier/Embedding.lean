/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Action
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# Placing a chronological verifier on a larger register

The ordered wire injection separates active assignments from spectator assignments.
In the resulting basis the local matrix is repeated once for each spectator word.
The change of basis is bijective, so matrix multiplication sums over the full basis,
even on inputs entangled with the spectator wires.

* `embed_one`, `embed_mul` and `embed_adjoint` give the block laws used by `embed_isometry`.
* `product_place` lifts an entire circuit by composing the placement with each port map.
* `execute_eq_product` and `product_append` identify chronological execution with a matrix
  product in which later steps multiply on the left.
-/

public section

namespace SpectralSoundness.Verifier

open Matrix History Hamiltonian
open scoped Matrix

variable {d n : ℕ}

-- Match the classical equality on spectator words in the general block decomposition.
-- For finite wire sets, instance search would otherwise choose pointwise decidable equality.

/-- A local identity fixes the full register, including when it has no active ports. -/
theorem embed_one (f : Fin d ↪ Fin n) : embedOperator (q := 2) f 1 = 1 := by
  let _ : DecidableEq ({x // x ∉ Set.range f} → Fin 2) :=
    fun x y ↦ Classical.propDecidable (x = y)
  rw [embedOperator_eq_block, ← Pi.one_def, blockDiagonal_one, submatrix_one_equiv]

/-- Steps placed on the same wires compose separately on each spectator word. -/
theorem embed_mul (f : Fin d ↪ Fin n) (A B : QuditOperator 2 (Fin d)) :
    embedOperator f (A * B) = embedOperator f A * embedOperator f B := by
  let _ : DecidableEq ({x // x ∉ Set.range f} → Fin 2) :=
    fun x y ↦ Classical.propDecidable (x = y)
  simp only [embedOperator_eq_block, submatrix_mul_equiv, ← blockDiagonal_mul]

/-- Taking the adjoint preserves the spectator blocks and adjoints the active matrix. -/
theorem embed_adjoint (f : Fin d ↪ Fin n) (A : QuditOperator 2 (Fin d)) :
    embedOperator f Aᴴ = (embedOperator f A)ᴴ := by
  let _ : DecidableEq ({x // x ∉ Set.range f} → Fin 2) :=
    fun x y ↦ Classical.propDecidable (x = y)
  simp only [embedOperator_eq_block, conjTranspose_submatrix, blockDiagonal_conjTranspose]

/-- A local isometry remains an isometry without any initialization of the other wires. -/
theorem embed_isometry (f : Fin d ↪ Fin n) {A : QuditOperator 2 (Fin d)}
    (h : Aᴴ * A = 1) : (embedOperator f A)ᴴ * embedOperator f A = 1 := by
  rw [← embed_adjoint, ← embed_mul, h, embed_one]

/-- Placing each step of a verifier copy has the same action as placing its full product. -/
theorem product_place (f : Fin d ↪ Fin n) (gs : List (Step d)) :
    product (gs.map (Step.place f)) = embedOperator f (product gs) := by
  induction gs with
  | nil => rw [List.map_nil, product, product, embed_one]
  | cons g gs ih =>
    rw [List.map_cons, product, ih, product, embed_mul]
    exact congrArg (embedOperator f (product gs) * ·)
      (embedOperator_trans g.ports g.gate.matrix f).symm

/-- The gate list acts on arbitrary amplitudes with its first gate rightmost. -/
theorem execute_eq_product (gs : List (Step d)) (y : Work d → ℂ) :
    execute gs y = product gs *ᵥ y := by
  induction gs generalizing y with
  | nil => rw [execute, List.foldl_nil, product, one_mulVec]
  | cons g gs ih =>
    change execute gs (g.matrix *ᵥ y) = _
    rw [ih, mulVec_mulVec, product]

/-- Appending a second circuit puts its matrix on the left of the first circuit's matrix. -/
theorem product_append (gs hs : List (Step d)) :
    product (gs ++ hs) = product hs * product gs := by
  induction gs with
  | nil => rw [List.nil_append, product, Matrix.mul_one]
  | cons g gs ih => rw [List.cons_append, product, ih, product, Matrix.mul_assoc]

end SpectralSoundness.Verifier

end
