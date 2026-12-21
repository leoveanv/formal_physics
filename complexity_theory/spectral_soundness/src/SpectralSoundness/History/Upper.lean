/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Charges

/-!
# Trial amplitudes for the guarded clock form

Place the forward computation on the unary words and zero elsewhere.
The trial is not divided by a square root: its mass is the number of
times times the initial mass. Each legal edge has zero residual; a
guarded edge starting at an illegal clock word also ends outside the
unary basis. On clean input only the terminal rejection survives.
-/

@[expose] public section

namespace SpectralSoundness.History

open Matrix Finset Clock
open scoped Matrix

variable {T D ℓ : ℕ} (U : Fin T → unitaryGroup (Work D) ℂ) (a : Fin ℓ ↪ Fin D)
    (τ : Fin ℓ ↪ Fin (T + 1)) (R : Matrix (Work D) (Work D) ℂ) (y : Work D → ℂ)

/-- Unnormalized forward history on the physical clock basis. -/
noncomputable def trial : Slices T D := fun z ↦
  ∑ j : Fin (T + 1), if word j = z then (forward U j).val *ᵥ y else 0

/-- At each time there is exactly one summand. -/
theorem trial_word (j : Fin (T + 1)) : trial U y (word j) = (forward U j).val *ᵥ y := by
  simp only [trial, (word_injective T).eq_iff, sum_ite_eq', mem_univ, ite_true]

private theorem trial_bad (z : Fin T → Fin 2) (h : cost z ≠ 0) : trial U y z = 0 := by
  exact sum_eq_zero fun j _ ↦ ite_eq_right fun e ↦ h ((cost_zero_iff z).mpr ⟨j, e.symm⟩)

private theorem zero_weight : weight (0 : Work D → ℂ) = 0 := by
  simp [weight]

/-- Every legal slice has exactly the original mass. -/
theorem trial_mass : (∑ z, weight (trial U y z)) = ((T : ℝ) + 1) * weight y := by
  have slice (j : Fin (T + 1)) : weight (trial U y (word j)) = weight y := by
    rw [trial_word, ← weight_undo (forward U j), undo, mulVec_mulVec,
      show (forward U j).valᴴ * (forward U j).val = 1 from (forward U j).property.1, one_mulVec]
  rw [eq_legal _ (fun z hz ↦ by rw [trial_bad U y z hz, zero_weight])]
  simp only [slice, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]

-- Illegal endpoints vanish together, not just at the zero end of a guarded pair.
private theorem trial_edges (i : Fin T) : (∑ z, edge U (trial U y) i z) = 0 := by
  have off (z : Fin T → Fin 2) (h : cost z ≠ 0) : edge U (trial U y) i z = 0 := by
    unfold edge
    split
    · rename_i guard
      have nz := (guarded_update z i guard.1 1).trans_ne h
      rw [trial_bad U y _ nz, trial_bad U y z h, mulVec_zero, sub_zero, zero_weight]
    · rfl
  rw [eq_legal _ off, edge_sum, trial_word, trial_word, forward_succ, mulVec_mulVec]
  change weight ((_ - _) : Work D → ℂ) = 0
  exact (congrArg weight (sub_self _)).trans zero_weight

private theorem trial_boundary (j : Fin (T + 1)) (f : (Work D → ℂ) → ℝ) (hf : f 0 = 0) :
    (∑ z, boundary (trial U y) j f z) = f ((forward U j).val *ᵥ y) := by
  have off (z : Fin T → Fin 2) (h : cost z ≠ 0) : boundary (trial U y) j f z = 0 := by
    unfold boundary
    rw [trial_bad U y z h, hf, ite_self]
  rw [eq_legal _ off, boundary_sum, trial_word]

/-- The guarded form on a clean trial is exactly the terminal rejection mass. -/
theorem raw_trial (idle : ∀ r (i : Fin T), i.val < (τ r).val → U i = 1)
    (clean : ∀ w, (∃ i, w (a i) = 1) → y w = 0) :
    raw U a τ R (trial U y) = weight (R *ᵥ (forward U (Fin.last T)).val *ᵥ y) := by
  have format (z : Fin T → Fin 2) : (cost z : ℝ) * weight (trial U y z) = 0 := by
    by_cases h : cost z = 0
    · rw [h, Nat.cast_zero, zero_mul]
    · rw [trial_bad U y z h, zero_weight, mul_zero]
  have init (r : Fin ℓ) : (∑ z, boundary (trial U y) (τ r) (wrongBit (a r)) z) = 0 := by
    rw [trial_boundary U y _ _ (by simp [wrongBit]), forward_idle U _ (idle r)]
    change wrongBit (a r) ((1 : Matrix (Work D) (Work D) ℂ) *ᵥ y) = 0
    rw [one_mulVec, wrongBit]
    refine sum_eq_zero fun w _ ↦ ?_
    split
    · rename_i hw
      rw [clean w ⟨r, hw⟩, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    · rfl
  rw [raw, trial_boundary U y (Fin.last T) _ (by rw [mulVec_zero, zero_weight])]
  simp only [format, trial_edges, init, sum_const_zero, zero_div, zero_add]

/-- At the integer stopping condition, division by trial mass and list length
does not increase the error of a unit initial witness. -/
theorem density_upper {m n M : ℕ} (hn : 0 < n) (hM : 0 < M) (stop : n ^ 6 ≤ 2 ^ (m / 18))
    {E : ℝ} (h : E ≤ 1 / (2 : ℝ) ^ (m / 18)) (T : ℕ) :
    E / ((T : ℝ) + 1) / M ≤ 1 / (n : ℝ) ^ 6 := by
  rw [div_div]
  have denom : 1 ≤ ((T : ℝ) + 1) * M :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
      (Nat.one_le_cast.mpr hM)
  refine (div_le_div_of_nonneg_right h (zero_le_one.trans denom)).trans ?_
  rw [div_div]
  apply one_div_le_one_div_of_le (by positivity)
  exact (show (n : ℝ) ^ 6 ≤ 2 ^ (m / 18) by exact_mod_cast stop).trans
    (le_mul_of_one_le_right (by positivity) denom)

end SpectralSoundness.History

end
