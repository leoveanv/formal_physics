/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Action
public import SpectralSoundness.Packets.Distinct
import SpectralSoundness.State.Projection

/-!
# Transporting label collisions to checked edges

A permutation sends a collision at i and j to a collision at their images. Move a given
pair to an edge of the connected slot graph and compare the transported state with the
original there. Contractivity charges only the displacement and the original edge cost.
The union bound uses ordered pairs of different slots; in particular a singleton needs
neither a neighbor nor a special convention about the cost of a loop.

* `equalLabels` tests just the labels, leaving both payloads and references intact.
* `mass_equalLabels_le` bounds the collision weight for any two distinct slots.
* `mass_one_sub_distinctLabels_le` charges global illegality to at most n² such pairs.
-/

public section

namespace SpectralSoundness.Packets

open Equiv

variable {I F A β : Type*} [Fintype I] [DecidableEq F] [DecidableEq A]

/-- The diagonal event that two designated slots bear the same label, even if their
payloads differ. It does not impose any condition on the other slots. -/
@[expose] noncomputable def equalLabels (F A : Type*) [DecidableEq F] [DecidableEq A]
    (i j : I) : Matrix (I → F × A) (I → F × A) ℂ :=
  Matrix.diagonal fun x ↦ if (x i).1 = (x j).1 then 1 else 0

variable [DecidableEq I] [Fintype F] [Fintype A]

/-- The collision event retains exactly the amplitudes in the matching rows. -/
theorem equalLabels_mul_apply (i j : I) (ψ : Matrix (I → F × A) β ℂ) (x : I → F × A)
    (r : β) : (equalLabels F A i j * ψ) x r = if (x i).1 = (x j).1 then ψ x r else 0 := by
  rw [equalLabels, Matrix.diagonal_mul, ite_mul, one_mul, zero_mul]

/-- The collision branch is an orthogonal projection, hence a contraction. -/
theorem isStarProjection_equalLabels (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (i j : I) : IsStarProjection (equalLabels F A i j) := by
  constructor
  · rw [IsIdempotentElem, equalLabels, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp only [one_mul, zero_mul]
  · apply Matrix.isHermitian_iff_isSelfAdjoint.mp
    refine Matrix.isHermitian_diagonal_iff.mpr fun x ↦ ?_
    split
    · exact IsSelfAdjoint.one ℂ
    · exact IsSelfAdjoint.zero ℂ

/-- Pulling a word back along σ reads its old slots at the forward images of i and j. -/
theorem slotPermutation_mul_equalLabels (F A : Type*) [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] (σ : Perm I) (i j : I) :
    slotPermutation (F × A) σ * equalLabels F A i j =
      equalLabels F A (σ i) (σ j) * slotPermutation (F × A) σ := by
  ext x y
  rw [equalLabels, Matrix.mul_diagonal, equalLabels_mul_apply, slotPermutation_apply]
  by_cases h : x ∘ σ = y
  · subst y
    rw [ite_eq_left rfl, one_mul]
    rfl
  · rw [ite_eq_right h, zero_mul, ite_self]

variable [Fintype β] {G : SimpleGraph I}

/-- Move a distinct pair onto a checked edge. The two costs on the right are measured
on the original state, not on successive intermediate states of a routing word. -/
theorem mass_equalLabels_le (hG : G.Connected) (ψ : Matrix (I → F × A) β ℂ)
    {e : ℝ} (he : 0 ≤ e)
    (hs : ∀ i j, G.Adj i j → mass (ψ - slotPermutation (F × A) (swap i j) * ψ) ≤ 4 * e)
    (hd : ∀ i j, G.Adj i j → mass (equalLabels F A i j * ψ) ≤ e)
    {i j : I} (hij : i ≠ j) :
    mass (equalLabels F A i j * ψ) ≤ 2 * (e + 16 * (Fintype.card I : ℝ) ^ 4 * e) := by
  obtain ⟨σ, ha⟩ := exists_perm_adj hG hij
  rw [← mass_slotPermutation_mul σ, ← Matrix.mul_assoc, slotPermutation_mul_equalLabels,
    Matrix.mul_assoc]
  refine (State.mass_project_mul_le (isStarProjection_equalLabels F A (σ i) (σ j)) _ ψ).trans
    (mul_le_mul_of_nonneg_left (add_le_add (hd _ _ ha) ?_) zero_le_two)
  rw [Matrix.sub_mul, Matrix.one_mul]
  exact mass_sub_slotPermutation_le hG ψ he hs σ

-- A bad row has a witnessing ordered pair. Charge the row with all its reference
-- columns to that one summand before bounding by the sum of all nonnegative costs.
private theorem mass_duplicate_union_le (ψ : Matrix (I → F × A) β ℂ) :
    mass ((1 - distinctLabels I F A) * ψ) ≤
      ∑ p ∈ (Finset.univ : Finset I).offDiag, mass (equalLabels F A p.1 p.2 * ψ) := by
  unfold mass
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Matrix.sub_mul, Matrix.one_mul]
  by_cases hx : Function.Injective (Prod.fst ∘ x)
  · simp only [Matrix.sub_apply, distinctLabels_mul_apply, ite_eq_left hx, sub_self,
      norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hx
  have hp : (i, j) ∈ (Finset.univ : Finset I).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩
  change (x i).1 = (x j).1 at heq
  refine le_trans ?_ (Finset.single_le_sum (f := fun p : I × I ↦
    ∑ r, ‖(equalLabels F A p.1 p.2 * ψ) x r‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hp)
  simp only [Matrix.sub_apply, distinctLabels_mul_apply, ite_eq_right hx, sub_zero,
    equalLabels_mul_apply, ite_eq_left heq, le_refl]

/-- A union bound over the off-diagonal pairs controls the mass removed by the packet
legality test. No independence of labels or factorization of amplitudes is assumed. -/
theorem mass_one_sub_distinctLabels_le (hG : G.Connected) (ψ : Matrix (I → F × A) β ℂ)
    {e : ℝ} (he : 0 ≤ e)
    (hs : ∀ i j, G.Adj i j → mass (ψ - slotPermutation (F × A) (swap i j) * ψ) ≤ 4 * e)
    (hd : ∀ i j, G.Adj i j → mass (equalLabels F A i j * ψ) ≤ e) :
    mass ((1 - distinctLabels I F A) * ψ) ≤
      (Fintype.card I : ℝ) ^ 2 * (2 * (e + 16 * (Fintype.card I : ℝ) ^ 4 * e)) := by
  refine (mass_duplicate_union_le ψ).trans ?_
  refine (Finset.sum_le_sum fun p hp ↦ mass_equalLabels_le hG ψ he hs hd
    (Finset.mem_offDiag.mp hp).2.2).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, sq]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast (Finset.univ : Finset I).offDiag.card_le_univ.trans_eq
    (Fintype.card_prod I I)

end SpectralSoundness.Packets

end
