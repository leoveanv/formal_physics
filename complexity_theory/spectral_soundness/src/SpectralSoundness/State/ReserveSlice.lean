/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Mass
public import SpectralSoundness.Reserve.Rejection
public import Mathlib.Logic.Equiv.Prod

/-!
# Exposing the reserved copy of a joint state

Fix a position in the word basis. Treat its symbol as the physical row and the remaining
word together with the old reference as the new column. No register is measured or dropped:
the same reindexing applies to any joint amplitudes, including a subnormalized probe branch.

* `slice` uses the inverse of `Equiv.funSplitAt` to reconstruct the original word.
* `mass_slice` is conservation of squared norm under this bijection.
* `slice_rejection_singleton_mul` identifies the full action of a test at the reserved
  position. The identity factors outside that position force the other symbols to agree.
* `mass_rejection_singleton_mul` gives the corresponding one-copy rejection cost.
-/

public section

namespace SpectralSoundness.Reserve

variable {α β : Type*} {t : ℕ}

/-- Place the reserved symbol in the row index. The column records all the other copies
in their original positions and the original reference label. -/
@[expose] def slice (r : Fin t) (ψ : Matrix (Fin t → α) β ℂ) :
    Matrix α (({j : Fin t // j ≠ r} → α) × β) ℂ :=
  Matrix.of fun a c ↦ ψ ((Equiv.funSplitAt r α).symm (a, c.1)) c.2

/-- Reading an amplitude in the new coordinates simply reconstructs its old word. -/
theorem slice_apply (r : Fin t) (ψ : Matrix (Fin t → α) β ℂ) (a : α)
    (z : {j : Fin t // j ≠ r} → α) (b : β) :
    slice r ψ a (z, b) = ψ ((Equiv.funSplitAt r α).symm (a, z)) b :=
  rfl

/-- Slicing preserves the probability of the entire branch, including zero-mass branches. -/
theorem mass_slice [Fintype α] [Fintype β] (r : Fin t) (ψ : Matrix (Fin t → α) β ℂ) :
    mass (slice r ψ) = mass ψ := by
  unfold mass
  rw [← (Equiv.funSplitAt r α).symm.sum_comp (fun x ↦ ∑ b, ‖ψ x b‖ ^ 2),
    Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, slice_apply]

variable [DecidableEq α]

-- A singleton pass is the complement of P on one symbol and identity on the rest.
-- Taking its complement leaves exactly P within each fixed remaining word.
private theorem singleton_entry (r : Fin t) (P : Matrix α α ℂ) (x y : Fin t → α) :
    rejection P {r} x y =
      if (Equiv.funSplitAt r α x).2 = (Equiv.funSplitAt r α y).2 then
        P (Equiv.funSplitAt r α x).1 (Equiv.funSplitAt r α y).1 else 0 := by
  simp only [rejection, Matrix.sub_apply, Matrix.of_apply, Finset.mem_singleton]
  by_cases h : (Equiv.funSplitAt r α x).2 = (Equiv.funSplitAt r α y).2
  · rw [ite_eq_left h]
    have hrest (j : Fin t) (hj : j ≠ r) : x j = y j := congrFun h ⟨j, hj⟩
    have hxy : x = y ↔ x r = y r := by
      refine ⟨fun e ↦ congrFun e r, fun e ↦ funext fun j ↦ ?_⟩
      by_cases hj : j = r
      · exact hj.symm ▸ e
      · exact hrest j hj
    rw [Finset.prod_eq_single_of_mem r (Finset.mem_univ _)]
    · rw [ite_eq_left rfl, Matrix.sub_apply]
      simp only [Matrix.one_apply, hxy, sub_sub_cancel]
      rfl
    · intro j _ hj
      rw [ite_eq_right hj, hrest j hj, Matrix.one_apply_eq]
  · rw [ite_eq_right h]
    -- A mismatch away from the reserve kills both the identity and the product.
    have hxy : x ≠ y := fun e ↦ h (by rw [e])
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Matrix.one_apply_ne hxy, Finset.prod_eq_zero (Finset.mem_univ j.1) ?_, sub_zero]
    rw [ite_eq_right j.2]
    exact Matrix.one_apply_ne hj

/-- Testing the reserved position acts on the sliced state by left multiplication alone.
This is a matrix identity, so it does not require the one-copy operator to be projective. -/
theorem slice_rejection_singleton_mul [Fintype α] (r : Fin t) (P : Matrix α α ℂ)
    (ψ : Matrix (Fin t → α) β ℂ) :
    slice r (rejection P {r} * ψ) = P * slice r ψ := by
  ext a ⟨z, b⟩
  rw [slice_apply, Matrix.mul_apply, ← (Equiv.funSplitAt r α).symm.sum_comp,
    Fintype.sum_prod_type, Matrix.mul_apply]
  -- In each summand the remaining word must be z, leaving only the symbol sum.
  simp only [singleton_entry, Equiv.apply_symm_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, slice_apply]

/-- Compute the rejection mass on a conditional reserve by retaining every other copy as
reference data. This identity charges the branch before any normalization. -/
theorem mass_rejection_singleton_mul [Fintype α] [Fintype β] (r : Fin t)
    (P : Matrix α α ℂ) (ψ : Matrix (Fin t → α) β ℂ) :
    mass (rejection P {r} * ψ) = mass (P * slice r ψ) := by
  rw [← slice_rejection_singleton_mul, mass_slice]

end SpectralSoundness.Reserve

end
