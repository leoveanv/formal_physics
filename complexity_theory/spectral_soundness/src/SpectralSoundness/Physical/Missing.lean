/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure

/-!
# Averaging a missing-packet event on a projected state

The seed is chosen independently of the component projection. At each word and
reference coordinate, summing the restricted mass over seeds therefore counts
copies of the same squared amplitude. Only legal words can have nonzero weight.

* `legalFor_of_project_ne_zero` uses a zero tensor factor at any colliding port.
* `average_restrictWord_project_le` lifts a counting bound on legal words to the
  unnormalized projection, with no division by its success probability.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Finset State

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I)
    [Fintype F] [DecidableEq F] (keep : Fin N → Finset (Fin N)) (i : I)

/-- A nonzero projected amplitude certifies all port-role placements at once.
Spectator clouds may still contain collisions. -/
theorem legalFor_of_project_ne_zero (ψ : Matrix p.Word E ℂ) {c : p.Word} {e : E}
    (hc : p.project keep i ψ c e ≠ 0) : p.legalFor keep i c := by
  intro a j
  by_contra h
  apply hc
  rw [project, Matrix.mul_apply]
  refine sum_eq_zero fun d _ ↦ ?_
  rw [rowPass, wireTensor_apply, prod_eq_zero (mem_univ ((p.row i).ports a)), zero_mul]
  rw [ite_eq_left (Set.mem_range_self a)]
  exact p.componentAccept_apply_eq_zero keep _ _ _ j h

variable {S : Type} [Fintype S] (event : S → p.Word → Prop)

omit [Fintype F] [DecidableEq F] in
open Classical in
-- Fix the word before counting seeds. This identity includes zero amplitudes.
private theorem average_restrictWord_entry (φ : Matrix p.Word E ℂ) (c : p.Word) (e : E) :
    (Fintype.card S : ℝ)⁻¹ * (∑ s, ‖p.restrictWord (event s) φ c e‖ ^ 2) =
      ((univ.filter fun s ↦ event s c).card : ℝ) / Fintype.card S * ‖φ c e‖ ^ 2 := by
  have h (s : S) : ‖p.restrictWord (event s) φ c e‖ ^ 2 =
      if event s c then ‖φ c e‖ ^ 2 else 0 := by
    by_cases hs : event s c <;>
      simp only [restrictWord, Matrix.of_apply, hs, ite_true, ite_false, norm_zero,
        zero_pow (by decide : 2 ≠ 0)]
  simp only [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc, div_eq_inv_mul]

open Classical in
/-- A uniform upper bound for the seed fraction on each legal word charges the
average restricted mass against the original state, even for an impossible pass. -/
theorem average_restrictWord_project_le [Fintype E] (ψ : Matrix p.Word E ℂ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ c, p.legalFor keep i c →
      ((univ.filter fun s ↦ event s c).card : ℝ) / Fintype.card S ≤ b) :
    (Fintype.card S : ℝ)⁻¹ *
      (∑ s, mass (p.restrictWord (event s) (p.project keep i ψ))) ≤ b * mass ψ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_project_le (p.rowPass_projector keep i) ψ) hb)
  change _ ≤ b * mass (p.project keep i ψ)
  -- Take the seed sum inside both the word and the old reference sum.
  unfold mass
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun c _ ↦ ?_
  rw [sum_comm, mul_sum, mul_sum]
  refine sum_le_sum fun e _ ↦ ?_
  rw [p.average_restrictWord_entry event]
  by_cases hc : p.project keep i ψ c e = 0
  · simp only [hc, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
  exact mul_le_mul_of_nonneg_right (h c (p.legalFor_of_project_ne_zero keep i ψ hc)) (sq_nonneg _)

end SpectralSoundness.Physical.Plan

end
