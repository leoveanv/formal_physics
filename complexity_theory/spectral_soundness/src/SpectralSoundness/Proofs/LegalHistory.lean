/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.State.Projection
public import SpectralSoundness.Hamiltonian.QuditOperator
public import SpectralSoundness.Hamiltonian.IsOrthogonalProjector

/-!
# Energy of a legal history

After undoing the computation, adjacent work vectors are compared in the same basis.
For each bad basis word, transport its amplitude from its first failed input check.
The path length bound and Cauchy–Schwarz charge at most T times the squared edge cost
of that word, independently of how many checks it fails. For the output test, transport
from the last time and use contractivity of the reject projector.

The clean part of a slice satisfies the NO inequality. Removing the bad part can change
rejection, so the resulting bound pays five times the bad mass and four times the
rejected mass. Summing over the legal times requires no division by the history mass.

* `legal_history_bound` bounds the full mass by `36 (T + 1)² E`, where the raw energy
  `E` charges half the summed squared edge cost and each boundary test in full.
-/

public section

namespace SpectralSoundness.Proofs

open scoped Matrix

variable {T : ℕ} {A : Type} [Fintype A]

-- Removing the first edge leaves either a shorter path or a path needing that edge once.
private theorem path_length_bound (v : Fin (T + 1) → ℂ) (i j : Fin (T + 1)) :
    ‖v i - v j‖ ≤ ∑ t : Fin T, ‖v t.succ - v t.castSucc‖ := by
  induction T with
  | zero =>
    rw [show i = j by omega, sub_self, norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  | succ T ih =>
    rw [Fin.sum_univ_succ]
    let w := fun t : Fin (T + 1) ↦ v t.succ
    have first (k : Fin (T + 1)) :
        ‖v k.succ - v 0‖ ≤ ‖w 0 - v 0‖ + ∑ t : Fin T, ‖w t.succ - w t.castSucc‖ := by
      rw [add_comm ‖w 0 - v 0‖]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (w 0) _).trans
        (add_le_add (ih w k 0) le_rfl)
    cases i using Fin.cases <;> cases j using Fin.cases
    · rw [sub_self, norm_zero]
      exact add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · rw [norm_sub_rev]
      exact first _
    · exact first _
    · exact (ih w _ _).trans (le_add_of_nonneg_left (norm_nonneg _))

-- Cauchy–Schwarz against the constant vector charges at most T copies of each squared step.
private theorem displacement_sq_le (v : Fin (T + 1) → ℂ) (i j : Fin (T + 1)) :
    ‖v i - v j‖ ^ 2 ≤ (T : ℝ) * ∑ t : Fin T, ‖v t.succ - v t.castSucc‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (path_length_bound v i j) 2).trans ?_
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    Fintype.card_fin, mul_one] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ ↦ (1 : ℝ)) (fun t : Fin T ↦ ‖v t.succ - v t.castSucc‖)

-- A singleton reference column lets the joint-state estimates act on work vectors.
private theorem project_sub_le {Q : Matrix A A ℂ} (proj : IsOrthogonalProjector Q)
    (v w : A → ℂ) :
    (∑ z, ‖(Q *ᵥ (v - w)) z‖ ^ 2) ≤ 2 * ((∑ z, ‖(Q *ᵥ v) z‖ ^ 2) + ∑ z, ‖w z‖ ^ 2) := by
  rw [Matrix.mulVec_sub]
  have hw := State.mass_project_le (State.isOrthogonalProjector_iff_isStarProjection Q |>.mp proj)
    (Matrix.replicateCol Unit w)
  have h := (State.mass_sub_le (Q * Matrix.replicateCol Unit v)
    (Q * Matrix.replicateCol Unit w)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) zero_le_two)
  simpa only [← Matrix.replicateCol_mulVec, mass, Fintype.sum_unique, Matrix.sub_apply,
    Matrix.replicateCol_apply, Pi.sub_apply] using h

-- The clean and dirty parts are orthogonal, but their images under Q need not be.
private theorem slice_mass_le (bad : A → Prop) [DecidablePred bad]
    {Q : Matrix A A ℂ} (proj : IsOrthogonalProjector Q)
    (no : ∀ y : A → ℂ, (∀ z, bad z → y z = 0) →
      (∑ z, ‖y z‖ ^ 2) ≤ 2 * ∑ z, ‖(Q *ᵥ y) z‖ ^ 2)
    (v : A → ℂ) :
    (∑ z, ‖v z‖ ^ 2) ≤ 5 * (∑ z, ‖if bad z then v z else 0‖ ^ 2) +
      4 * ∑ z, ‖(Q *ᵥ v) z‖ ^ 2 := by
  let b := fun z ↦ if bad z then v z else 0
  have split : (∑ z, ‖v z‖ ^ 2) = (∑ z, ‖(v - b) z‖ ^ 2) + ∑ z, ‖b z‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : bad z <;> simp [b, hz]
  have clean := no (v - b) fun z hz ↦ by simp only [Pi.sub_apply, b, ite_eq_left hz, sub_self]
  linarith only [split, clean, project_sub_le proj v b]

variable {ℓ : ℕ}

-- Select the first violated wire before summing over words. Even if several tests
-- reject this word, the displacement term is charged only once.
private theorem input_word_le (p : Fin ℓ → Prop) [DecidablePred p]
    (τ : Fin ℓ ↪ Fin (T + 1)) (v : Fin (T + 1) → ℂ) (j : Fin (T + 1)) :
    ‖if ∃ i, p i then v j else 0‖ ^ 2 ≤
      2 * ((∑ i, if p i then ‖v (τ i)‖ ^ 2 else 0) +
        (T : ℝ) * ∑ t : Fin T, ‖v t.succ - v t.castSucc‖ ^ 2) := by
  have h (i : Fin ℓ) (_ : i ∈ Finset.univ) : 0 ≤ if p i then ‖v (τ i)‖ ^ 2 else 0 :=
    ite_nonneg (sq_nonneg _) le_rfl
  by_cases hp : ∃ i, p i
  · rw [ite_eq_left hp]
    let i := Fin.find p hp
    have hi : p i := Fin.find_spec hp
    have check := Finset.single_le_sum h (Finset.mem_univ i)
    rw [ite_eq_left hi] at check
    have tri := norm_le_norm_add_norm_sub (v (τ i)) (v j)
    exact (pow_le_pow_left₀ (norm_nonneg _) tri 2).trans (add_sq_le.trans
      (mul_le_mul_of_nonneg_left (add_le_add check (displacement_sq_le v (τ i) j)) zero_le_two))
  · rw [ite_eq_right hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg zero_le_two (add_nonneg (Finset.sum_nonneg h)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))

-- Interchange sums only after the estimate at one word, keeping one copy of each edge.
private theorem input_mass_le (p : A → Fin ℓ → Prop) [∀ z, DecidablePred (p z)]
    (τ : Fin ℓ ↪ Fin (T + 1)) (x : Fin (T + 1) → A → ℂ) (j : Fin (T + 1)) :
    (∑ z, ‖if ∃ i, p z i then x j z else 0‖ ^ 2) ≤
      2 * ((∑ i, ∑ z, if p z i then ‖x (τ i) z‖ ^ 2 else 0) +
        (T : ℝ) * ∑ t : Fin T, ∑ z, ‖x t.succ z - x t.castSucc z‖ ^ 2) := by
  rw [Finset.sum_comm (γ := Fin ℓ), Finset.sum_comm (γ := Fin T),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦ input_word_le (p z) τ (fun t ↦ x t z) j

-- A rejected slice is controlled by transporting from the terminal test.
private theorem output_mass_le {Q : Matrix A A ℂ} (proj : IsOrthogonalProjector Q)
    (x : Fin (T + 1) → A → ℂ) (j : Fin (T + 1)) :
    (∑ z, ‖(Q *ᵥ x j) z‖ ^ 2) ≤ 2 * ((∑ z, ‖(Q *ᵥ x (Fin.last T)) z‖ ^ 2) +
      (T : ℝ) * ∑ t : Fin T, ∑ z, ‖x t.succ z - x t.castSucc z‖ ^ 2) := by
  have h := project_sub_le proj (x (Fin.last T)) (x (Fin.last T) - x j)
  rw [sub_sub_cancel] at h
  refine h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) zero_le_two)
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ ↦ displacement_sq_le (fun t ↦ x t z) (Fin.last T) j

-- With full squared edge cost P, the two errors use at most 18 T P altogether.
-- The energy contains P / 2, which explains the factor 36.
private theorem slice_charge {b r I P O t : ℝ}
    (hb : b ≤ 2 * (I + t * P)) (hr : r ≤ 2 * (O + t * P))
    (ht : 0 ≤ t) (hP : 0 ≤ P) (hI : 0 ≤ I) (hO : 0 ≤ O) :
    5 * b + 4 * r ≤ 36 * (t + 1) * (P / 2 + I + O) := by
  linarith only [hb, hr, hP, hI, hO, mul_nonneg ht hI, mul_nonneg ht hO]

/-- Every legal history pays for its full mass, with a quadratic loss in the number of
times. The NO premise applies only to clean vectors. No normalization is required, even
when there is just one time and no propagation term. -/
theorem legal_history_bound {D ℓ T : ℕ} (a : Fin ℓ ↪ Fin D)
    (τ : Fin ℓ ↪ Fin (T + 1)) (Q : QuditOperator 2 (Fin D)) (proj : IsOrthogonalProjector Q)
    (no : ∀ y : (Fin D → Fin 2) → ℂ, (∀ z, (∃ i, z (a i) = 1) → y z = 0) →
      (∑ z, ‖y z‖ ^ 2) ≤ 2 * ∑ z, ‖(Q *ᵥ y) z‖ ^ 2)
    (x : Fin (T + 1) → (Fin D → Fin 2) → ℂ) :
    let E := (∑ j : Fin T, ∑ z, ‖x j.succ z - x j.castSucc z‖ ^ 2) / 2 +
      (∑ i : Fin ℓ, ∑ z, if z (a i) = 1 then ‖x (τ i) z‖ ^ 2 else 0) +
      ∑ z, ‖(Q *ᵥ x (Fin.last T)) z‖ ^ 2
    (∑ j, ∑ z, ‖x j z‖ ^ 2) ≤ 36 * ((T : ℝ) + 1) ^ 2 * E := by
  intro E
  let p := fun (z : Fin D → Fin 2) (i : Fin ℓ) ↦ z (a i) = 1
  calc
    _ ≤ ∑ _j : Fin (T + 1), 36 * ((T : ℝ) + 1) * E := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      refine (slice_mass_le (fun z ↦ ∃ i, p z i) proj no (x j)).trans ?_
      exact slice_charge (input_mass_le p τ x j) (output_mass_le proj x j)
        (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ ite_nonneg (sq_nonneg _) le_rfl)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one]
      ring

end SpectralSoundness.Proofs

end
