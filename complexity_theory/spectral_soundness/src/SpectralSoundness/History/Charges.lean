/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Unary
public import SpectralSoundness.History.Frame

/-!
# Charges on the entire clock basis

For a fixed step, count each guarded pair once from its zero endpoint.
The corresponding quadratic form is half the squared propagation residual.
An initialization or output test at a clock boundary is diagonal in the clock.
An illegal word may enable several such checks. It is not replaced by a legal
time: its format penalty and all its enabled checks are retained.

The work gates here are full-register unitaries. These formulas do not yet
construct local projectors, prove a port bound or give a circuit reduction.
-/

@[expose] public section

namespace SpectralSoundness.History

open Matrix Finset

variable {T D ℓ : ℕ}

namespace Clock

/-- Boundary j has a one on the left and a zero on the right, with virtual sentinels. -/
def cut (z : Fin T → Fin 2) (j : Fin (T + 1)) : Prop :=
  (j.val = 0 ∨ read z (j.val - 1) = 1) ∧ read z j.val = 0

/-- Each legal word has exactly its own boundary. -/
theorem cut_word (j t : Fin (T + 1)) : cut (word t) j ↔ t = j := by
  simp only [cut, read_word, Fin.ext_iff]
  split_ifs <;> omega

/-- Count a guarded edge once, from the end at which the clock bit is zero. -/
theorem start_word (i : Fin T) (t : Fin (T + 1)) :
    enabled (word t) i ∧ word t i = 0 ↔ t = i.castSucc := by
  rw [enabled_word, word]
  simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  split <;> omega

/-- The guarded forward flip joins exactly consecutive legal times. -/
theorem advance (i : Fin T) :
    Function.update (word i.castSucc) i 1 = word i.succ := by
  funext j
  by_cases h : j = i
  · subst j
    simp [word]
  · have ne := mt Fin.ext h
    rw [Function.update_of_ne h]
    simp only [word, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

-- Reindex the zero-cost strings without counting any legal time twice.
private theorem legal_sum (f : (Fin T → Fin 2) → ℝ) :
    (∑ z with cost z = 0, f z) = ∑ t : Fin (T + 1), f (word t) := by
  have eq : univ.filter (fun z : Fin T → Fin 2 ↦ cost z = 0) =
      (univ : Finset (Fin (T + 1))).image word := by
    ext z
    simp only [mem_filter, mem_univ, true_and, cost_zero_iff, mem_image]
    exact exists_congr fun _ ↦ eq_comm
  rw [eq, sum_image (word_injective T).injOn]

/-- Every legal contribution occurs in the full sum. -/
theorem legal_le (f : (Fin T → Fin 2) → ℝ) (h : ∀ z, 0 ≤ f z) :
    (∑ t : Fin (T + 1), f (word t)) ≤ ∑ z, f z := by
  rw [← legal_sum]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ h i

/-- If the summand vanishes away from the unary basis, restriction is exact. -/
theorem eq_legal (f : (Fin T → Fin 2) → ℝ) (h : ∀ z, cost z ≠ 0 → f z = 0) :
    (∑ z, f z) = ∑ t : Fin (T + 1), f (word t) := by
  rw [← legal_sum]
  exact (sum_subset (filter_subset _ _) fun z hz hn ↦
    h z fun he ↦ hn (mem_filter.mpr ⟨hz, he⟩)).symm

/-- Each illegal slice pays its entire mass in format tests, before normalization. -/
theorem format_cover (f : (Fin T → Fin 2) → ℝ) (h : ∀ z, 0 ≤ f z) :
    (∑ z, f z) ≤ (∑ z, (cost z : ℝ) * f z) + ∑ t : Fin (T + 1), f (word t) := by
  rw [← legal_sum, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun z _ ↦ ?_
  by_cases hz : cost z = 0
  · simp [hz]
  · rw [ite_eq_right hz, add_zero]
    exact le_mul_of_one_le_left (h z) (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hz))

end Clock

open Clock

/-- Basis labels on all work qubits. -/
abbrev Work (D : ℕ) := Fin D → Fin 2

/-- Complex work amplitudes conditional on each clock string. -/
abbrev Slices (T D : ℕ) := (Fin T → Fin 2) → Work D → ℂ

noncomputable section

variable (U : Fin T → unitaryGroup (Work D) ℂ) (a : Fin ℓ ↪ Fin D)
    (τ : Fin ℓ ↪ Fin (T + 1)) (R : Matrix (Work D) (Work D) ℂ) (ψ : Slices T D)

/-- The propagation residual before the factor one half, indexed by zero endpoints. -/
def edge (i : Fin T) (z : Fin T → Fin 2) : ℝ :=
  letI : Decidable (enabled z i) := by unfold enabled; infer_instance
  if enabled z i ∧ z i = 0 then weight (ψ (Function.update z i 1) - (U i).val *ᵥ ψ z)
  else 0

/-- A diagonal clock control with the same work charge at each enabled word. -/
def boundary (j : Fin (T + 1)) (f : (Work D → ℂ) → ℝ) (z : Fin T → Fin 2) : ℝ :=
  letI : Decidable (cut z j) := by unfold cut; infer_instance
  if cut z j then f (ψ z) else 0

/-- The mass rejected by an initialization check on one wire. -/
def wrongBit (i : Fin D) (x : Work D → ℂ) : ℝ :=
  ∑ w, if w i = 1 then ‖x w‖ ^ 2 else 0

/-- Quadratic form on all work and clock amplitudes, prior to division by the count.
Gate locality and realization by a list are separate obligations. -/
def raw : ℝ :=
  (∑ z, (cost z : ℝ) * weight (ψ z)) +
    ((∑ i, ∑ z, edge U ψ i z) / 2 +
      (∑ r, ∑ z, boundary ψ (τ r) (wrongBit (a r)) z) +
      ∑ z, boundary ψ (Fin.last T) (fun x ↦ weight (R *ᵥ x)) z)

/-- The legal terms for one gate recover its squared residual, without extra factors. -/
theorem edge_sum (i : Fin T) :
    (∑ j, edge U ψ i (word j)) =
      weight (ψ (word i.succ) - (U i).val *ᵥ ψ (word i.castSucc)) := by
  simp only [edge, start_word, sum_ite_eq', mem_univ, ite_true, advance]

/-- The boundary control selects just one time on the legal subspace. -/
theorem boundary_sum (j : Fin (T + 1)) (f : (Work D → ℂ) → ℝ) :
    (∑ t, boundary ψ j f (word t)) = f (ψ (word j)) := by
  simp only [boundary, cut_word, sum_ite_eq', mem_univ, ite_true]

end

end SpectralSoundness.History

end
