/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Catalog

/-!
# Orthogonal projectors for the unary history catalog

The two enabled clock slices are disjoint, whether or not either neighboring bit is
present. The work ports precede the clock ports, so the adjoint of each inclusion
simply reads amplitudes at words with the appropriate clock suffix.

* `leg_orthogonal` removes the cross terms in the residual row Gram matrix.
* `residual_norm` gives twice the identity, so `propagation_projector` verifies
  the factor of one half in the guarded propagation test.
* `rejectWord_projector` handles the diagonal tests. Together these give
  `Label.projector_of_gates` for the local list once the gate law is supplied.
-/

public section

namespace SpectralSoundness.History

open Verifier Matrix
open scoped Matrix

/-- The adjoint extracts amplitudes on the enabled clock pattern, work coordinates first. -/
theorem leg_adjoint_mulVec {a : ℕ} (l r : Bool) (b : Fin 2)
    (v : Work (a + span l r) → ℂ) (w : Work a) :
    ((leg a l r b)ᴴ *ᵥ v) w = v (Fin.append w (pattern l r b)) := by
  simp only [mulVec, dotProduct, leg, conjTranspose_apply, of_apply, apply_ite star, star_one,
    star_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

-- The first clock port records the changing bit even when both neighbors are virtual.
private theorem enabled_eq_iff {a : ℕ} (l r : Bool) (b c : Fin 2) (x y : Work a) :
    Fin.append x (pattern l r b) = Fin.append y (pattern l r c) ↔ x = y ∧ b = c := by
  constructor
  · intro h
    constructor
    · funext i
      simpa only [Fin.append_left] using congrFun h (Fin.castAdd _ i)
    · have hp := congrFun h (Fin.natAdd a (⟨0, Nat.succ_pos _⟩ : Fin (span l r)))
      rw [Fin.append_right, Fin.append_right] at hp
      exact hp
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Each enabled slice is an isometric copy of work, orthogonal to the other slice. -/
theorem leg_orthogonal (a : ℕ) (l r : Bool) (b c : Fin 2) :
    (leg a l r b)ᴴ * leg a l r c = if b = c then 1 else 0 := by
  ext x y
  change ((leg a l r b)ᴴ *ᵥ fun z ↦ leg a l r c z y) x = _
  rw [leg_adjoint_mulVec, leg, of_apply]
  by_cases h : b = c <;> simp [enabled_eq_iff, h, Matrix.one_apply]

/-- The two enabled slices contribute one identity each to the row Gram matrix. -/
theorem residual_norm {a : ℕ} {U : QuditOperator 2 (Fin a)} (h : U * Uᴴ = 1) (l r : Bool) :
    residual U l r * (residual U l r)ᴴ = (2 : ℂ) • 1 := by
  rw [residual, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose, Matrix.mul_sub, ← Matrix.mul_assoc,
    Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc U, Matrix.mul_assoc U]
  simp [leg_orthogonal, h, two_smul]

/-- Dividing the residual Gram operator by two makes the guarded test idempotent. -/
theorem propagation_projector {a : ℕ} {U : QuditOperator 2 (Fin a)}
    (h : U * Uᴴ = 1) (l r : Bool) : IsOrthogonalProjector (propagation U l r) := by
  unfold propagation
  constructor
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose,
      star_inv₀, star_ofNat]
  -- The middle pair in the square supplies exactly the missing factor of two.
  · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (residual U l r),
      residual_norm h, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

/-- Rejecting one basis word projects onto its one-dimensional span. -/
theorem rejectWord_projector {a : ℕ} (z : Work a) : IsOrthogonalProjector (rejectWord z) := by
  unfold rejectWord
  constructor
  · refine isHermitian_diagonal_iff.mpr fun w ↦ ?_
    split
    · exact IsSelfAdjoint.one ℂ
    · exact IsSelfAdjoint.zero ℂ
  · rw [diagonal_mul_diagonal]
    congr 1
    funext w
    split <;> simp only [one_mul, zero_mul]

/-- Gate coisometry suffices for every local check, including the endpoint guard choices. -/
theorem Label.projector_of_gates (unit : ∀ g : Gate, g.matrix * g.matrixᴴ = 1)
    (a : Label) : IsOrthogonalProjector a.matrix := by
  cases a with
  | format => exact rejectWord_projector _
  | initializeAt left => cases left <;> exact rejectWord_projector _
  | terminal => exact rejectWord_projector _
  | propagate g l r => exact propagation_projector (unit g) l r

end SpectralSoundness.History

end
