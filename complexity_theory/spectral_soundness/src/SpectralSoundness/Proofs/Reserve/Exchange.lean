/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Sole
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.Group.End

/-!
# Exchangeability from random placement

Transport a single injection by a uniformly chosen permutation of the t physical slots.
The state stays fixed throughout. Precomposing by the transposition of two base positions
is a bijection of this sample space. It preserves the transported set and interchanges
which member is singled out. This proves exchangeability of the sole-failure costs
without exchangeability of the input.

* `sum_mass_soleFailure_eq` implements the transposition argument.
* `card_mul_sum_mass_soleFailure_le` sums over disjoint distinguished failures.
* `fresh_bound` specializes to the s probes and one reserve of each row. All uniform
  averages are written with their common permutation denominator cleared.
-/

public section

namespace SpectralSoundness.Reserve

variable {m χ s t : ℕ}

/-- The same random permutation transports the reserve and every color block. -/
@[expose] def transport (base : Option (Fin χ × Fin s) ↪ Fin t) (σ : Equiv.Perm (Fin t)) :
    Option (Fin χ × Fin s) ↪ Fin t :=
  base.trans σ.toEmbedding

/-- Transport acts on each label by the chosen permutation. -/
theorem transport_apply (base : Option (Fin χ × Fin s) ↪ Fin t) (σ : Equiv.Perm (Fin t))
    (a : Option (Fin χ × Fin s)) : transport base σ a = σ (base a) :=
  rfl

/-- The comparison block is exactly the image of the corresponding base positions. -/
theorem positions_transport (base : Option (Fin χ × Fin s) ↪ Fin t)
    (σ : Equiv.Perm (Fin t)) (c : Fin χ) :
    positions (transport base σ) c = (positions base c).image σ := by
  rw [positions, positions, probes, probes, Finset.image_insert, Finset.image_image]
  rfl

-- Swapping two members cannot change the comparison set, including when they coincide.
private theorem image_swap {U : Finset (Fin t)} {k l : Fin t} (hk : k ∈ U) (hl : l ∈ U) :
    U.image (Equiv.swap k l) = U := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [Equiv.swap_apply_def]
    split_ifs
    · exact hl
    · exact hk
    · exact hi
  · rw [Finset.card_image_of_injective _ (Equiv.swap k l).injective]

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

/-- The uniform sums agree for any distinguished members of the same comparison set.
Only the placement changes; neither the amplitudes nor the full OR are permuted. -/
theorem sum_mass_soleFailure_eq (Q : Matrix α α ℂ) (ψ : Matrix (Fin t → α) β ℂ)
    {U : Finset (Fin t)} {k l : Fin t} (hk : k ∈ U) (hl : l ∈ U) :
    ∑ σ : Equiv.Perm (Fin t), mass (soleFailure Q (U.image σ) (σ k) * ψ) =
      ∑ σ : Equiv.Perm (Fin t), mass (soleFailure Q (U.image σ) (σ l) * ψ) := by
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap k l)) _ _ fun σ ↦ ?_
  have he : U.image (σ * Equiv.swap k l) = U.image σ := by
    change U.image (σ ∘ Equiv.swap k l) = U.image σ
    rw [← Finset.image_image, image_swap hk hl]
  rw [Equiv.coe_mulRight, he, Equiv.Perm.mul_apply, Equiv.swap_apply_right]

/-- Each position pays only its equal share of the total budget for unique failures.
The latter is at most the full OR cost on each placement separately. -/
theorem card_mul_sum_mass_soleFailure_le {Q : Matrix α α ℂ} (hQ : IsStarProjection Q)
    (ψ : Matrix (Fin t → α) β ℂ) {U : Finset (Fin t)} {k : Fin t} (hk : k ∈ U) :
    (U.card : ℝ) *
        (∑ σ : Equiv.Perm (Fin t), mass (soleFailure Q (U.image σ) (σ k) * ψ)) ≤
      ∑ _ : Equiv.Perm (Fin t), mass (rejection Q Finset.univ * ψ) := by
  calc
    _ = ∑ _ ∈ U, ∑ σ : Equiv.Perm (Fin t),
        mass (soleFailure Q (U.image σ) (σ k) * ψ) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin t), ∑ l ∈ U,
        mass (soleFailure Q (U.image σ) (σ l) * ψ) := by
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ hl ↦ sum_mass_soleFailure_eq Q ψ hk hl
    _ ≤ _ := by
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      have h := sum_mass_soleFailure_le hQ ψ (U.image σ)
      rw [Finset.sum_image σ.injective.injOn] at h
      exact h

/-- A row's surviving rejection, summed over the common placement and the actual
deletion records, costs at most one share out of s + 1 of its full OR budget. -/
theorem fresh_bound (base : Option (Fin χ × Fin s) ↪ Fin t)
    {P : Fin m → Matrix α α ℂ} {color : Fin m → Fin χ} (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (i : Fin m) :
    ((s : ℝ) + 1) * (∑ σ : Equiv.Perm (Fin t), ∑ D with i ∉ D,
      mass (rejection (P i) {transport base σ none} * (outcome P color (transport base σ) D * ψ))) ≤
        ∑ _ : Equiv.Perm (Fin t), mass (rejection (P i) Finset.univ * ψ) := by
  have h := card_mul_sum_mass_soleFailure_le (hp i) ψ (reserve_mem_positions base (color i))
  rw [card_positions, Nat.cast_add, Nat.cast_one] at h
  simp_rw [sum_mass_surviving_eq_soleFailure _ hp hc, positions_transport, transport_apply]
  exact h

end SpectralSoundness.Reserve

end
