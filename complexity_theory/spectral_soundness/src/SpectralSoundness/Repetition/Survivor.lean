/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Repetition.Regroup
public import SpectralSoundness.Reserve.Outcome
public import SpectralSoundness.State.ReserveSlice
import SpectralSoundness.Repetition.Coloring
import SpectralSoundness.Reserve.Common

/-!
# One conditional survivor of an actual repeated ensemble

The physical rows of a joint state are site assignments. Decoding the sites preserves
the mass of every projected state and turns each physical check into the full rejection
event used in the common reserve experiment. One outcome then fixes a deletion set and
a branch of positive mass. Slicing its reserved position puts all remaining copies in
the reference, alongside the old columns.

* `exists_survivor` exhibits the coloring, placement and outcome. It normalizes that
  one branch, not the surviving weights. The charge is the deleted weight plus s times
  the energy of the remaining checks, bounded by twice the physical rejection cost.
-/

public section

namespace SpectralSoundness.Repetition

variable {n q k g M s t : ℕ} {β : Type*} [Fintype β]

-- A row permutation never acts on the old reference.
private theorem mass_rows {α γ : Type*} [Fintype α] [Fintype γ] (e : α ≃ γ)
    (ψ : Matrix α β ℂ) : mass (ψ.submatrix e.symm id) = mass ψ :=
  e.symm.sum_comp (fun x ↦ ∑ b, ‖ψ x b‖ ^ 2)

-- Conjugate each embedded row, not just the average Hamiltonian. This identifies the
-- full rejection probabilities which pay for the individual deletion events.
private theorem rejection_cost (H : ProjectorEnsemble n q k g M) (ht : 0 < t)
    (ψ : Matrix (Fin n → Fin (q ^ t)) β ℂ) :
    let K := repeatedEnsemble H ht
    let z := ψ.submatrix (siteBasis q t (Fin n)).symm id
    let P := fun i ↦ (embedProjector (H.layout.wires i) (H.term i)).1
    ∑ i, H.weight i * mass (Reserve.rejection (P i) Finset.univ * z) =
      ∑ i, K.weight i * mass ((embedProjector (K.layout.wires i) (K.term i)).1 * ψ) := by
  intro K z P
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (H.weight i * ·) ?_
  unfold z P
  rw [← reindex_embedProjector_repeatedEnsemble H ht i, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, mass_rows]

-- A single positive branch probability rescales both the state and every projection.
private theorem mass_rescale {α : Type*} [Fintype α] {r : ℝ} (hr : 0 < r)
    (ψ : Matrix α β ℂ) : mass ((Real.sqrt r)⁻¹ • ψ) * r = mass ψ := by
  simp only [mass, Matrix.smul_apply, norm_smul, mul_pow, Finset.sum_mul,
    Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hr.le, inv_mul_eq_div,
    div_mul_cancel₀ _ hr.ne']

-- Cancel the branch mass only after finding a positive outcome. The survivor prices
-- stay fixed, even if the deleted set contains all positively weighted checks.
private theorem normalize_charges {α : Type*} [Fintype α] (P : Fin M → Matrix α α ℂ)
    (w : Fin M → ℝ) (D : Finset (Fin M)) (y : Matrix α β ℂ) (hy : 0 < mass y)
    {p : ℝ} (hcost : (∑ i ∈ D, w i) * mass y +
      (s : ℝ) * (∑ i ∈ Dᶜ, w i * mass (P i * y)) ≤ 2 * p * mass y) :
    let φ := (Real.sqrt (mass y))⁻¹ • y
    mass φ = 1 ∧ (∑ i ∈ D, w i) + (s : ℝ) * (∑ i ∈ Dᶜ, w i * mass (P i * φ)) ≤ 2 * p := by
  intro φ
  constructor
  · exact mul_right_cancel₀ hy.ne' ((mass_rescale hy y).trans (one_mul _).symm)
  · apply (mul_le_mul_iff_left₀ hy).mp
    rw [add_mul, mul_assoc (s : ℝ), Finset.sum_mul Dᶜ]
    simp only [φ, Matrix.mul_smul, mul_assoc (w _), mass_rescale hy]
    exact hcost

/-- For any normalized repeated state, a single positive-mass outcome yields a normalized
one-copy state for all surviving rows. The original columns and every other copy remain
as reference data. One reserve and s probes per color suffice. -/
theorem exists_survivor (H : ProjectorEnsemble n q k g M) (hs : 1 ≤ s)
    (ht : 1 + (g + 1) * s ≤ t) (ψ : Matrix (Fin n → Fin (q ^ t)) β ℂ) (hψ : mass ψ = 1) :
    let K := repeatedEnsemble H ((Nat.add_pos_left Nat.one_pos _).trans_le ht)
    let z := ψ.submatrix (siteBasis q t (Fin n)).symm id
    let P := fun i ↦ (embedProjector (H.layout.wires i) (H.term i)).1
    ∃ (color : Fin M → Fin (g + 1)) (place : Option (Fin (g + 1) × Fin s) ↪ Fin t)
        (D : Finset (Fin M)),
      let y := Reserve.slice (place none) (Reserve.outcome P color place D * z)
      let φ := (Real.sqrt (mass y))⁻¹ • y
      (∀ i j, i ≠ j → color i = color j →
        Disjoint (Finset.univ.map (H.layout.wires i)) (Finset.univ.map (H.layout.wires j))) ∧
      0 < mass y ∧ mass φ = 1 ∧
        (∑ i ∈ D, H.weight i) + (s : ℝ) * (∑ i ∈ Dᶜ, H.weight i * mass (P i * φ)) ≤
          2 * ∑ i, K.weight i * mass ((embedProjector (K.layout.wires i) (K.term i)).1 * ψ) := by
  intro K z P
  obtain ⟨color, hc⟩ := exists_disjoint_coloring H
  have hp (i : Fin M) : IsOrthogonalProjector (P i) :=
    (embedProjector (H.layout.wires i) (H.term i)).2
  have hz : mass z = 1 := (mass_rows (siteBasis q t (Fin n)) ψ).trans hψ
  obtain ⟨place, D, hpos, hcost⟩ := Reserve.common_reserve P H.weight
    (fun i ↦ (hp i).1) (fun i ↦ (hp i).2) H.weight_nonneg color
    (commute_of_same_color H hc) hs ht z hz
  let y := Reserve.slice (place none) (Reserve.outcome P color place D * z)
  have hy : 0 < mass y := by
    unfold y
    rw [Reserve.mass_slice]
    exact hpos
  refine ⟨color, place, D, hc, hy, ?_⟩
  apply normalize_charges P H.weight D y hy
  -- The singleton test on the branch is precisely the original check on its slice.
  simp only [y, Reserve.mass_slice, ← Reserve.mass_rejection_singleton_mul]
  rw [← rejection_cost H ((Nat.add_pos_left Nat.one_pos _).trans_le ht) ψ]
  exact hcost

end SpectralSoundness.Repetition

end
