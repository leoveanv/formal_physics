/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Distinct
public import SpectralSoundness.State.Mass

/-!
# Uniform placements after sorting

The reference may contain other packet blocks and arbitrary entangled registers. In a
fixed label sector, keep every placement as a separate index and collect the remaining
amplitudes into a joint payload-reference matrix. Any two placements differ by a slot
permutation, so on the accepting subspace these matrices agree, not just their norms.

* `sum_mass_sortedSlice` accounts for the complete mass in a legal label sector.
* `sortedSlice_eq` proves the factorization; `projected_place_eq` gives the amplitude
  identity starting from a completely arbitrary state.
* `placement_hit_fraction` counts the placements putting one label at one slot.
* `card_mul_sum_sortedSlice_hit` charges a fixed recovery cost on the sorted data by the
  number of slots. It holds without dividing by the probability of the sector.
-/

public section

namespace SpectralSoundness.Packets

variable {I F A R : Type*} {S : Finset F}

/-- The payload-reference matrix at a fixed placement. Only the physical basis has
changed; the payload rows remain coherent across every reference column. -/
@[expose] def sortedSlice (ψ : Matrix (I → F × A) R ℂ) (e : I ≃ S) : Matrix (S → A) R ℂ :=
  Matrix.of fun a r ↦ ψ (place e a) r

/-- Reading a sorted amplitude reconstructs the original word using its placement. -/
theorem sortedSlice_apply (ψ : Matrix (I → F × A) R ℂ) (e : I ≃ S) (a : S → A) (r : R) :
    sortedSlice ψ e a r = ψ (place e a) r :=
  rfl

variable [Fintype I] [DecidableEq I] [DecidableEq F]

-- Double-count a placement charge which does not depend on the placement. Swapping
-- slots equates the fibers, and the requested label occurs in exactly one slot.
private theorem card_mul_sum_hit (i : I) (l : S) (cost : (I ≃ S) → ℝ)
    (hcost : ∀ e d, cost e = cost d) :
    (Fintype.card I : ℝ) * (∑ e : I ≃ S with e i = l, cost e) = ∑ e, cost e := by
  calc
    _ = ∑ _ : I, ∑ e : I ≃ S with e i = l, cost e := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ j : I, ∑ e : I ≃ S with e j = l, cost e := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_filter]
      let swap := Equiv.equivCongr (Equiv.swap i j) (Equiv.refl S)
      refine Fintype.sum_equiv swap _ _ fun e ↦ ?_
      have he : swap e j = e i := congrArg e (Equiv.swap_apply_right i j)
      rw [he, hcost e (swap e)]
    _ = _ := by
      simp only [Finset.sum_filter, ← Equiv.eq_symm_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ ↦ Fintype.sum_ite_eq' (e.symm l) (fun _ ↦ cost e)

/-- On a sector with the right number of labels the uniform fraction is exactly the
reciprocal slot count. The specified slot witnesses a nonempty slot type. -/
theorem placement_hit_fraction (hS : S.card = Fintype.card I) (i : I) (l : S) :
    ((Finset.univ.filter fun e : I ≃ S ↦ e i = l).card : ℝ) / Fintype.card (I ≃ S) =
      1 / Fintype.card I := by
  have : Nonempty I := ⟨i⟩
  have : Nonempty (I ≃ S) := Fintype.card_eq.mp (by rw [Fintype.card_coe, hS])
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm, one_mul]
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] using
    card_mul_sum_hit i l (fun _ ↦ 1) (fun _ _ ↦ rfl)

variable [Fintype F] [Fintype A]

/-- Retaining the placement counts every legal basis row of this sector exactly once.
No symmetry assumption is needed for the change of coordinates. -/
theorem sum_mass_sortedSlice [Fintype R] (ψ : Matrix (I → F × A) R ℂ) (S : Finset F) :
    ∑ e : I ≃ S, mass (sortedSlice ψ e) =
      ∑ x with Function.Injective (Prod.fst ∘ x) ∧ labelSet x = S, ∑ r, ‖ψ x r‖ ^ 2 := by
  let p := fun x : I → F × A ↦ Function.Injective (Prod.fst ∘ x) ∧ labelSet x = S
  rw [Finset.sum_subtype (p := p) _ (fun x ↦ by simp only [p, Finset.mem_filter,
    Finset.mem_univ, true_and]), ← (placementEquiv I A S).sum_comp, Fintype.sum_prod_type]
  rfl

variable [DecidableEq A] {ψ : Matrix (I → F × A) R ℂ}

/-- On the accepting subspace the placement register factors from the joint sorted data:
every placement carries the very same unnormalized payload-reference matrix. -/
theorem sortedSlice_eq (hψ : packetAccept I F A * ψ = ψ) (e d : I ≃ S) :
    sortedSlice ψ e = sortedSlice ψ d := by
  ext a r
  -- Travel from a slot through its label under e and back to the slot assigned by d.
  have h := ((packetAccept_mul_eq_iff ψ).mp hψ).1 (place d a) r (e.trans d.symm)
  rw [place_comp, Equiv.trans_assoc, Equiv.symm_trans_self, Equiv.trans_refl] at h
  exact h

/-- Start with arbitrary joint amplitudes. After projection, every bijective placement
of one sorted payload has the same complex amplitude at each reference value. -/
theorem projected_place_eq (ψ : Matrix (I → F × A) R ℂ) (e d : I ≃ S) (a : S → A) (r : R) :
    (packetAccept I F A * ψ) (place e a) r = (packetAccept I F A * ψ) (place d a) r := by
  have hp : packetAccept I F A * (packetAccept I F A * ψ) = packetAccept I F A * ψ := by
    rw [← Matrix.mul_assoc, (isStarProjection_packetAccept I F A).isIdempotentElem.eq]
  exact congrArg (fun M ↦ M a r) (sortedSlice_eq hp e d)

/-- Charging just placements that put l at i costs a factor of the slot count.
A single cost functional can, for example, apply a recovery and a rejection matrix and
then take squared mass. It may inspect all sorted payloads and the full reference. -/
theorem card_mul_sum_sortedSlice_hit (hψ : packetAccept I F A * ψ = ψ) (i : I) (l : S)
    (cost : Matrix (S → A) R ℂ → ℝ) :
    (Fintype.card I : ℝ) * (∑ e : I ≃ S with e i = l, cost (sortedSlice ψ e)) =
      ∑ e : I ≃ S, cost (sortedSlice ψ e) :=
  card_mul_sum_hit i l _ fun e d ↦ congrArg cost (sortedSlice_eq hψ e d)

/-- The same fraction holds with both payload and reference fixed. It is an equality
of subnormalized masses, including when that pair has zero amplitude. -/
theorem sum_place_hit_norm_sq (hψ : packetAccept I F A * ψ = ψ) (i : I) (l : S)
    (a : S → A) (r : R) :
    (∑ e : I ≃ S with e i = l, ‖ψ (place e a) r‖ ^ 2) =
      (∑ e : I ≃ S, ‖ψ (place e a) r‖ ^ 2) / Fintype.card I := by
  have : Nonempty I := ⟨i⟩
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), mul_comm]
  exact card_mul_sum_sortedSlice_hit hψ i l fun M ↦ ‖M a r‖ ^ 2

end SpectralSoundness.Packets

end
