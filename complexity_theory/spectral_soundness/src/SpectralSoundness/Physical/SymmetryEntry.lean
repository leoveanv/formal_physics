/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Restriction
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Rat.BigOperators

/-!
# Rational entries of a physical symmetry check

A whole-packet multiset comparison and a distinct-label test replace each permutation
average. On a match the coefficient is the reciprocal of the block size factorial.
Empty blocks contribute one, so even though the product ranges over every wire and role,
the common denominator divides the factorial of the number of selected packet slots.

* `sum_card_slotsOn_roles` counts the slots by site, counting a loop endpoint only once.
* `symmetryDenominator_dvd_factorial` charges only those slots to the product.
* `symmetryAcceptEntry_eq` gives the joint orbit test for the rational product.
* `symmetryRejectEntry_cast` identifies its complement in the original site basis.
  The symmetry template can therefore store each reject entry as a single fraction.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Packets State

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (S : Finset (Fin N))

/-- For one role, transposing the selected blocks counts exactly B slots per site. -/
theorem sum_card_slotsOn : (∑ x, Fintype.card (p.SlotsOn S x)) = S.card * B := by
  -- Moving the membership proof to the site index leaves every offset intact.
  let e : (Σ x, p.SlotsOn S x) ≃ Σ w : ↥S, SiteSlots p.count w.val :=
    { toFun := fun s ↦ ⟨⟨s.2.val.1, s.2.property⟩, ⟨s.1, s.2.val.2⟩⟩
      invFun := fun s ↦ ⟨s.2.1, ⟨⟨s.1.val, s.2.2⟩, s.1.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_sigma, Fintype.card_congr e, Fintype.card_sigma]
  simp only [card_siteSlots p.count p.colSum, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul]

/-- Each role uses its own copy of the selected slots, including on singleton supports. -/
theorem sum_card_slotsOn_roles :
    (∑ k : Fin N × Fin (2 * G - 1), Fintype.card (p.SlotsOn S k.1)) =
      S.card * B * (2 * G - 1) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ _ : Fin (2 * G - 1), ∑ x, Fintype.card (p.SlotsOn S x)) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sum_card_slotsOn,
    Nat.mul_comm]

/-- The order of the product of the selected permutation groups, including trivial ones. -/
@[expose] def symmetryDenominator : ℕ :=
  ∏ k : Fin N × Fin (2 * G - 1), (Fintype.card (p.SlotsOn S k.1)).factorial

/-- Even the check on no sites has a positive denominator. -/
theorem symmetryDenominator_pos : 0 < p.symmetryDenominator S :=
  Nat.prod_factorial_pos _ _

/-- The multinomial coefficient is integral, so no factor depending on the total number
of wires is needed to clear the product denominator. -/
theorem symmetryDenominator_dvd_factorial :
    p.symmetryDenominator S ∣ (S.card * B * (2 * G - 1)).factorial := by
  rw [← p.sum_card_slotsOn_roles S]
  exact Nat.prod_factorial_dvd_factorial_sum _ _

variable [Fintype F] [DecidableEq F] (u v : ↥S → Fin p.dimension)

/-- Multiply the local orbit coefficients after decoding only the selected site symbols. -/
@[expose] def symmetryAcceptEntry : ℚ :=
  ∏ k : Fin N × Fin (2 * G - 1),
    packetEntry (p.regroupOn S u k.1 k.2) (p.regroupOn S v k.1 k.2)

/-- The common reciprocal occurs exactly when every block has distinct labels and
matching multisets of entire packets. Otherwise the acceptance entry vanishes. -/
theorem symmetryAcceptEntry_eq :
    p.symmetryAcceptEntry S u v =
      if ∀ k : Fin N × Fin (2 * G - 1),
          Function.Injective (Prod.fst ∘ p.regroupOn S u k.1 k.2) ∧
          packetMultiset (p.regroupOn S u k.1 k.2) = packetMultiset (p.regroupOn S v k.1 k.2)
      then (p.symmetryDenominator S : ℚ)⁻¹ else 0 := by
  simp only [symmetryAcceptEntry, packetEntry, Fintype.prod_ite_zero, Finset.prod_inv_distrib,
    symmetryDenominator, Nat.cast_prod]

/-- Complement the joint pass with the Kronecker delta on the original site words. -/
@[expose] def symmetryRejectEntry : ℚ :=
  (if u = v then 1 else 0) - p.symmetryAcceptEntry S u v

/-- Casting the single rational coefficient gives the physical reject on all basis words,
including those with illegal labels. -/
theorem symmetryRejectEntry_cast :
    (p.symmetryRejectEntry S u v : ℂ) = p.symmetryReject S u v := by
  rw [symmetryReject_eq_one_sub]
  simp only [symmetryRejectEntry, symmetryAcceptEntry, Rat.cast_sub, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero, Rat.cast_prod, Fintype.prod_prod_type, packetEntry_cast,
    Matrix.sub_apply, Matrix.one_apply, symmetryAccept, Matrix.submatrix_apply, selectedAccept,
    wireTensor_apply]

end SpectralSoundness.Physical.Plan

end
