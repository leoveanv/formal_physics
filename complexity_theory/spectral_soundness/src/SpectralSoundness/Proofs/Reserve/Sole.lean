/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Marginals

/-!
# The one-failure events

Fix a row and inspect its block together with the untouched copy. A distinguished
position fails and every other position in this set passes. No condition is imposed
outside the set. Two such events disagree at both distinguished positions, so they
are orthogonal. All lie under the original full OR.

* `sum_mass_soleFailure_le` bounds their combined probability.
* `positions` has s + 1 elements, including the reserve.
* `sum_mass_surviving_eq_soleFailure` identifies the reserve event with the actual
  surviving marginal of the joint probe measurement.
-/

public section

namespace SpectralSoundness.Reserve

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] {m χ s t : ℕ}

/-- Failure at k with all remaining members of U passing. -/
@[expose] noncomputable def soleFailure (P : Matrix α α ℂ) (U : Finset (Fin t))
    (k : Fin t) : Matrix (Fin t → α) (Fin t → α) ℂ :=
  (1 - rejection P (U.erase k)) * rejection P {k}

variable {Q : Matrix α α ℂ}

/-- The two factors of the sole-failure projector may be read in either order. -/
theorem soleFailure_eq (Q : Matrix α α ℂ) (U : Finset (Fin t)) (k : Fin t) :
    soleFailure Q U k = rejection Q {k} * (1 - rejection Q (U.erase k)) :=
  ((Commute.one_left _).sub_left (commute_rejection fun _ _ _ ↦ Commute.refl Q)).eq

/-- Each distinguished failure is a projective event. -/
theorem isStarProjection_soleFailure (hQ : IsStarProjection Q) (U : Finset (Fin t))
    (k : Fin t) : IsStarProjection (soleFailure Q U k) :=
  (isStarProjection_rejection hQ (U.erase k)).one_sub.mul
    (isStarProjection_rejection hQ {k})
    ((Commute.one_left _).sub_left (commute_rejection fun _ _ _ ↦ Commute.refl Q))

/-- The distinguished position of one event must pass in any different event. -/
theorem soleFailure_mul_of_ne (hQ : IsStarProjection Q) {U : Finset (Fin t)}
    {k l : Fin t} (hk : k ∈ U) (hne : k ≠ l) :
    soleFailure Q U k * soleFailure Q U l = 0 := by
  have hsub : ({k} : Finset (Fin t)) ⊆ U.erase l :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, hk⟩)
  rw [soleFailure, soleFailure, ← mul_assoc, mul_assoc (1 - _), mul_sub, mul_one,
    rejection_mul_of_subset hQ hsub, sub_self, mul_zero, zero_mul]

/-- Every distinguished failure is already counted by the full same-row OR. -/
theorem soleFailure_mul_full (hQ : IsStarProjection Q) (U : Finset (Fin t)) (k : Fin t) :
    soleFailure Q U k * rejection Q Finset.univ = soleFailure Q U k := by
  rw [soleFailure, mul_assoc, rejection_mul_of_subset hQ (Finset.subset_univ _)]

/-- Disjointness prevents paying once per position in the full OR bound. -/
theorem sum_mass_soleFailure_le (hQ : IsStarProjection Q) (ψ : Matrix (Fin t → α) β ℂ)
    (U : Finset (Fin t)) :
    ∑ k ∈ U, mass (soleFailure Q U k * ψ) ≤ mass (rejection Q Finset.univ * ψ) :=
  sum_mass_le_of_orthogonal ψ (isStarProjection_soleFailure hQ U)
    (fun _ hk _ _ hne ↦ soleFailure_mul_of_ne hQ hk hne)
    (isStarProjection_rejection hQ _) (soleFailure_mul_full hQ U)

/-- Positions in the comparison for one color: all probes and the reserved copy. -/
@[expose] def positions (place : Option (Fin χ × Fin s) ↪ Fin t) (c : Fin χ) :
    Finset (Fin t) :=
  insert (place none) (probes place c)

variable (place : Option (Fin χ × Fin s) ↪ Fin t)

/-- The extra coordinate contributes one new distinguished position. -/
theorem card_positions (c : Fin χ) : (positions place c).card = s + 1 := by
  rw [positions, Finset.card_insert_of_notMem (reserve_notMem_probes place c), card_probes]

/-- The untouched copy is among the distinguished positions of every row. -/
theorem reserve_mem_positions (c : Fin χ) : place none ∈ positions place c :=
  Finset.mem_insert_self _ _

/-- At the reserved position precisely the assigned block is required to pass. -/
theorem soleFailure_reserve (Q : Matrix α α ℂ) (c : Fin χ) :
    soleFailure Q (positions place c) (place none) =
      (1 - rejection Q (probes place c)) * rejection Q {place none} := by
  rw [soleFailure, positions, Finset.erase_insert (reserve_notMem_probes place c)]

/-- The actual joint measurement yields exactly the reserve sole-failure mass when
all other results are ignored. -/
theorem sum_mass_surviving_eq_soleFailure {P : Fin m → Matrix α α ℂ}
    {color : Fin m → Fin χ} (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (ψ : Matrix (Fin t → α) β ℂ) (i : Fin m) :
    ∑ D with i ∉ D, mass (rejection (P i) {place none} * (outcome P color place D * ψ)) =
      mass (soleFailure (P i) (positions place (color i)) (place none) * ψ) := by
  rw [sum_mass_surviving place hp hc, soleFailure_reserve, Matrix.mul_assoc]
  rfl

end SpectralSoundness.Reserve

end
