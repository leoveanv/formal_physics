/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Validity
public import Mathlib.Logic.Equiv.Prod

/-!
# Measured reset and the invalid-symbol charge

A valid symbol leaves no record of its value. An invalid one is replaced by a fixed
logical symbol, with its old value in an orthogonal garbage register. Treating that
register as part of the reference implements the measurement without discarding mass.
For a row, each wire is processed separately, including on partly invalid inputs.

* `resetSymbol` and `resetRow` are basis injections. Applying `basisInclusion` gives
  their isometries, and `resetState` moves the garbage into the reference.
* `reset_reject_mul_invalidReject` shows that logical rejection after reset annihilates
  the physical pass space. This operator identity controls interference on arbitrary
  inputs without assuming a mixture of valid and invalid payloads.
* `mass_resetState_le` uses contractivity on the remaining branch.
  `mass_resetRow_recovery_le` compares directly with the check before recovery.
-/

public section

namespace SpectralSoundness.State

open scoped Matrix Kronecker

variable {A B C G X : Type*}

section Symbols

variable (e : A ↪ B) (d : A)

/-- A reversible record of validity: the common tag `none` keeps superpositions of good
symbols intact, and the tag `some b` separates every bad symbol from every other branch. -/
@[expose] noncomputable def resetSymbol : B ↪ A × Option B := by
  classical
  refine ⟨fun b ↦ if hb : b ∈ Set.range e then (hb.choose, none) else (d, some b), ?_⟩
  -- The old label is recoverable from the tag, or from the valid output when untagged.
  apply Function.LeftInverse.injective (g := fun y : A × Option B ↦ y.2.getD (e y.1))
  intro b
  dsimp only
  split
  next hb => exact hb.choose_spec
  next => rfl

/-- On the valid alphabet the reset is the inverse encoding with constant garbage. -/
@[simp] theorem resetSymbol_apply_image (a : A) : resetSymbol e d (e a) = (a, none) := by
  have ha : e a ∈ Set.range e := ⟨a, rfl⟩
  simp only [resetSymbol, Function.Embedding.coeFn_mk, dite_eq_left ha,
    e.injective ha.choose_spec]

/-- Every invalid output has the designated logical basis value but a distinct record. -/
theorem resetSymbol_apply_of_notMem {b : B} (hb : b ∉ Set.range e) :
    resetSymbol e d b = (d, some b) := by
  simp only [resetSymbol, Function.Embedding.coeFn_mk, dite_eq_right hb]

/-- The measured reset is implemented by an isometry, not by normalizing the good branch. -/
theorem resetSymbol_isometry [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] :
    (basisInclusion (resetSymbol e d))ᴴ * basisInclusion (resetSymbol e d) = 1 :=
  basisInclusion_conjTranspose_mul_self _

/-- Apply the symbol reset independently to each wire, then group all logical outputs
and all garbage separately. A failure at one wire never resets its neighbors. -/
@[expose] noncomputable def resetRow (k : ℕ) :
    (Fin k → B) ↪ (Fin k → A) × (Fin k → Option B) :=
  (resetSymbol e d).arrowCongrRight.trans
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ ↦ A) (fun _ ↦ Option B)).toEmbedding

variable {k : ℕ}

/-- The output and tag of one wire depend only on its own recovered symbol. -/
theorem resetRow_apply (x : Fin k → B) (i : Fin k) :
    ((resetRow e d k x).1 i, (resetRow e d k x).2 i) = resetSymbol e d (x i) :=
  rfl

/-- All valid words share one garbage word, even if the logical check entangles the wires. -/
@[simp] theorem resetRow_apply_image (x : Fin k → A) :
    resetRow e d k (e.arrowCongrRight x) = (x, fun _ ↦ none) := by
  apply Prod.ext
  · exact funext fun i ↦ congrArg Prod.fst (resetSymbol_apply_image e d (x i))
  · exact funext fun i ↦ congrArg Prod.snd (resetSymbol_apply_image e d (x i))

/-- A single invalid coordinate places the entire word in the outright rejection sector. -/
theorem notMem_range_row_of_notMem {x : Fin k → B} {i : Fin k} (hi : x i ∉ Set.range e) :
    x ∉ Set.range e.arrowCongrRight := by
  rintro ⟨y, rfl⟩
  exact hi ⟨y i, rfl⟩

end Symbols

section Measurement

variable [DecidableEq A] [DecidableEq G] [Fintype B] (s : B ↪ A × G)

/-- Apply a basis isometry and retain its garbage as a measurement record. The original
reference survives in each column, so the state need not be pure on the input register. -/
@[expose] noncomputable def resetState (ψ : Matrix B C ℂ) : Matrix A (G × C) ℂ :=
  recoverWithReference (Equiv.refl _) (basisInclusion s * ψ)

/-- A basis amplitude is routed unchanged to its output and measurement record. -/
theorem resetState_apply_image (ψ : Matrix B C ℂ) (b : B) (c : C) :
    resetState s ψ (s b).1 ((s b).2, c) = ψ b c := by
  classical
  change (basisInclusion s * ψ) (s b) c = _
  simp only [Matrix.mul_apply, basisInclusion_apply, s.injective.eq_iff, ite_mul, one_mul,
    zero_mul, Fintype.sum_ite_eq]

/-- Summing over the record includes every branch with its original probability. -/
theorem mass_resetState [Fintype A] [Fintype G] [Fintype C] (ψ : Matrix B C ℂ) :
    mass (resetState s ψ) = mass ψ := by
  rw [resetState, mass_recoverWithReference, mass_basisInclusion_mul]

end Measurement

section Comparison

variable [Fintype A] [Fintype B] [Fintype G] [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (e : A ↪ B) (s : B ↪ A × G) {g : G} (hs : ∀ a, s (e a) = (a, g))

-- Restricting the isometry to the good columns appends a fixed tag, so even a
-- non-diagonal logical check can be applied on either side of that restricted map.
include hs in
private theorem reset_valid_columns (h : Matrix A A ℂ) :
    (h ⊗ₖ (1 : Matrix G G ℂ)) * basisInclusion s * basisInclusion e =
      basisInclusion s * basisInclusion e * h := by
  rw [mul_basisInclusion s, mul_basisInclusion e, mul_basisInclusion e]
  ext ⟨a, t⟩ b
  simp only [Matrix.submatrix_apply, id_eq, hs, Matrix.kronecker_apply, Matrix.one_apply,
    Matrix.mul_apply, basisInclusion_apply, Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq, mul_ite, mul_one, mul_zero]

include hs in
/-- The physical pass space contributes zero amplitude to logical rejection after
reset. This equality is stronger than a comparison on individual basis vectors. -/
theorem reset_reject_mul_invalidReject {h : Matrix A A ℂ} (hh : IsStarProjection h) :
    (h ⊗ₖ (1 : Matrix G G ℂ)) * basisInclusion s * invalidReject e h =
      (h ⊗ₖ (1 : Matrix G G ℂ)) * basisInclusion s := by
  rw [invalidReject, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    reset_valid_columns e s hs, Matrix.mul_assoc _ h (1 - h), hh.mul_one_sub_self,
    Matrix.mul_zero, Matrix.zero_mul, sub_zero]

include hs in
/-- Test the logical register after reset, summing over all measurement records.
The invalid-rejecting test covers this cost even for a coherent superposition across
the validity boundary. -/
theorem mass_resetState_le [Fintype C] {h : Matrix A A ℂ} (hh : IsStarProjection h)
    (ψ : Matrix B C ℂ) : mass (h * resetState s ψ) ≤ mass (invalidReject e h * ψ) := by
  rw [resetState, ← mass_recoveryTest_mul]
  let H := h ⊗ₖ (1 : Matrix G G ℂ)
  change mass (H * (basisInclusion s * ψ)) ≤ _
  -- Insert the physical rejection before using contractivity, not after squaring.
  calc
    _ = mass (H * (basisInclusion s * (invalidReject e h * ψ))) := by
      simp only [H, ← Matrix.mul_assoc, reset_reject_mul_invalidReject e s hs hh]
    _ ≤ mass (basisInclusion s * (invalidReject e h * ψ)) :=
      mass_project_le (isStarProjection_kronecker_one hh) _
    _ = _ := mass_basisInclusion_mul _ _

end Comparison

section Costs

variable [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] (e : A ↪ B) (d : A)

/-- The single-symbol decoder pays at most the test that rejects every invalid label. -/
theorem mass_resetSymbol_le {h : Matrix A A ℂ} (hh : IsStarProjection h) (ψ : Matrix B C ℂ) :
    mass (h * resetState (resetSymbol e d) ψ) ≤ mass (invalidReject e h * ψ) :=
  mass_resetState_le e _ (resetSymbol_apply_image e d) hh ψ

variable {k : ℕ} {h : Matrix (Fin k → A) (Fin k → A) ℂ}

/-- For a row, the test may couple the wires arbitrarily. In particular take `A = Fin 2`
and `B` the field alphabet. Only invalid wires reset, not the entire row. -/
theorem mass_resetRow_le (hh : IsStarProjection h) (ψ : Matrix (Fin k → B) C ℂ) :
    mass (h * resetState (resetRow e d k) ψ) ≤ mass (invalidReject e.arrowCongrRight h * ψ) :=
  mass_resetState_le e.arrowCongrRight _ (resetRow_apply_image e d) hh ψ

/-- On the actual pre-recovery amplitudes, compare the wirewise decoder to the physical
test using the same recovery permutation, with no promise on malformed words. -/
theorem mass_resetRow_recovery_le [Fintype G] [DecidableEq G] [Fintype X]
    (ρ : X ≃ (Fin k → B) × G) (hh : IsStarProjection h) (ψ : Matrix X C ℂ) :
    mass (h * resetState (resetRow e d k) (recoverWithReference ρ ψ)) ≤
      mass (recoveryTest ρ (invalidReject e.arrowCongrRight h) * ψ) := by
  rw [mass_recoveryTest_mul]
  exact mass_resetRow_le e d hh _

end Costs

end SpectralSoundness.State

end
