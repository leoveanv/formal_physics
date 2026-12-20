/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Plan
public import SpectralSoundness.Hamiltonian.EnergyBounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Whole logical copies for one packet block

A basis assignment specifies a bit for each copy and wire. Only the copies factor:
within one copy the amplitude may entangle every wire. This is a construction of a
witness from its amplitudes, not a linear operation duplicating an unknown state.

* `copies_ne_zero` evaluates the tensor power at a constant tuple of words.
* `copies_slice` holds the other copies fixed and extracts a scalar multiple of the input.
* `embedOperator_copyPorts_mulVec_copies` transfers a row kernel to any one copy,
  retaining the port order used by the original matrix.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian
open scoped Matrix

variable {N G B g : ℕ} {F I : Type}

/-- The wires of copy α, in the same order as in the padded input. -/
def copyWires (N : ℕ) (α : F × F) : Fin N ↪ (F × F) × Fin N where
  toFun x := (α, x)
  inj' _ _ h := congrArg Prod.snd h

/-- The ordered qubits read by one row on one whole copy. -/
def copyPorts (p : Plan N G B g F I) (i : I) (α : F × F) :
    Fin (p.row i).arity ↪ (F × F) × Fin N :=
  (p.row i).ports.trans (copyWires N α)

/-- The tensor power indexed by field pairs, before any polynomial sharing. -/
noncomputable def copies (F : Type) [Fintype F] (ψ : (Fin N → Fin 2) → ℂ)
    (u : (F × F) × Fin N → Fin 2) : ℂ :=
  ∏ α, ψ (u ∘ copyWires N α)

variable [Fintype F] {ψ : (Fin N → Fin 2) → ℂ}

/-- A nonzero word can be used in every factor at once. -/
theorem copies_ne_zero (F : Type) [Fintype F] (hψ : ψ ≠ 0) : copies F ψ ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hψ
  refine Function.ne_iff.mpr ⟨fun w ↦ x w.2, ?_⟩
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hx

variable [DecidableEq F]

/-- At fixed spectator bits, the full vector on copy α is a scalar multiple of ψ.
The scalar is the product over precisely the other copies and may be zero. -/
theorem copies_slice (α : F × F) (ψ : (Fin N → Fin 2) → ℂ)
    (c : {w // w ∉ Set.range (copyWires N α)} → Fin 2) :
    (fun x ↦ copies F ψ ((wireBasis (copyWires N α)).symm (x, c))) =
      (∏ β : {β // β ≠ α}, ψ (fun j ↦ c ⟨(β.val, j),
        fun ⟨_, h⟩ ↦ β.property (congrArg Prod.fst h).symm⟩)) • ψ := by
  funext x
  have h := (wireBasis (q := 2) (copyWires N α)).apply_symm_apply (x, c)
  rw [copies, Fintype.prod_eq_mul_prod_subtype_ne _ α, Pi.smul_apply, smul_eq_mul, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun β _ ↦ congrArg ψ (funext fun j ↦ ?_)
    exact congrFun (congrArg Prod.snd h)
      ⟨(β.val, j), fun ⟨_, he⟩ ↦ β.property (congrArg Prod.fst he).symm⟩
  · exact congrArg ψ (congrArg Prod.fst h)

/-- Testing the original embedded rejection on any one copy still gives zero.
No row assumption is needed on any of the spectator coordinates. -/
theorem embedOperator_copyPorts_mulVec_copies (p : Plan N G B g F I) (i : I) (α : F × F)
    (hψ : embedOperator (p.row i).ports (p.row i).reject.val *ᵥ ψ = 0) :
    embedOperator (p.copyPorts i α) (p.row i).reject.val *ᵥ copies F ψ = 0 := by
  rw [copyPorts, ← embedOperator_trans, embedOperator_kernel]
  intro c
  rw [copies_slice, Matrix.mulVec_smul, hψ, smul_zero]

end SpectralSoundness.Physical.Plan

end
