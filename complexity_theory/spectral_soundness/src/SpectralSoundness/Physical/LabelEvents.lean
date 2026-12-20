/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure

/-!
# Label events in the successful readout

The logical projector can mix decoded qubits but cannot mix reference columns. Each
column determines all the component label sets, even on a collision: the fallback
record contains the original cloud. Thus restricting to a label event selects entire
columns of the tested state without disturbing coherence within a column.

* `recordLabels_successBasis` recovers the labels in either branch of the basis map.
* `successCost_eq_of_label_event` splits rejection exactly across complementary events.
* `successCost_le_available` charges the unavailable branch at its full input mass.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I)
    (keep : Fin N → Finset (Fin N)) (i : I) [DecidableEq F]

/-- Read the recorded sets on a collision-free cloud and reconstruct them from the
stored cloud on a collision. Neither operation needs the output qubit. -/
@[expose] def recordLabels (x : Fin N) (r : p.SuccessReference keep x) :
    Fin (2 * G - 1) → Finset F :=
  Sum.elim (p.componentLabels keep x) Prod.fst r

variable [Field F] (hG : 2 ≤ G) (seed : F × F)

/-- The basis map preserves the label information on its entire domain, not only
on the image of the component projector. -/
theorem recordLabels_successBasis (x : Fin N) (c : p.Cloud x) :
    p.recordLabels keep x (p.successBasis keep x hG seed c).2 = p.componentLabels keep x c := by
  simp only [successBasis, Function.Embedding.coeFn_mk]
  split <;> rfl

variable [Fintype F] (event : (Fin N → Fin (2 * G - 1) → Finset F) → Prop)

open Classical in
-- A tensor coefficient can contribute only if every local record matches the input.
private theorem readSuccess_label_event (φ : Matrix p.Word E ℂ) (b : Fin N → Fin 2)
    (r : ∀ x, p.SuccessReference keep x) (e : E) :
    p.readSuccess keep hG seed (p.restrictWord (fun c ↦ event (p.labelSets keep c)) φ)
        b (r, e) =
      if event (fun x ↦ p.recordLabels keep x (r x)) then p.readSuccess keep hG seed φ b (r, e)
      else 0 := by
  simp only [readSuccess, State.decode_apply (B := fun _ : Fin N ↦ Fin 2), Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [restrictWord, Matrix.of_apply, mul_ite, mul_zero]
  by_cases h : ∀ x, (b x, r x) = p.successBasis keep x hG seed (c x)
  · have hl : p.labelSets keep c = fun x ↦ p.recordLabels keep x (r x) := by
      funext x
      rw [show r x = _ from congrArg Prod.snd (h x), recordLabels_successBasis]
      rfl
    rw [hl]
  · obtain ⟨x, hx⟩ := not_forall.mp h
    rw [wireTensor_apply, Finset.prod_eq_zero (Finset.mem_univ x), zero_mul, ite_self, ite_self]
    rw [basisInclusion_apply, ite_eq_right hx]

variable [Fintype E]

/-- Any event determined by the recorded sets splits the row cost without a cross
term. No legality, projection or normalization is required of the input. -/
theorem successCost_eq_of_label_event (φ : Matrix p.Word E ℂ) :
    p.successCost keep i hG seed φ =
      p.successCost keep i hG seed (p.restrictWord (fun c ↦ ¬event (p.labelSets keep c)) φ) +
      p.successCost keep i hG seed (p.restrictWord (fun c ↦ event (p.labelSets keep c)) φ) := by
  classical
  simp only [successCost, logicalCost, mass, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl ?_
  rintro ⟨r, e⟩ _
  -- The logical projector leaves the reference fixed throughout its matrix sum.
  simp only [Matrix.mul_apply, p.readSuccess_label_event keep hG seed (fun l ↦ ¬event l),
    p.readSuccess_label_event keep hG seed event, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  by_cases h : event (fun x ↦ p.recordLabels keep x (r x)) <;>
    simp only [h, not_true_eq_false, not_false_eq_true, ite_true, ite_false, norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]

/-- Charge every shortage reset, keeping the exact subnormalized rejection of the
available branch for comparison with the physical vertex test. -/
theorem successCost_le_available (φ : Matrix p.Word E ℂ) :
    p.successCost keep i hG seed φ ≤
      mass (p.restrictWord (fun c ↦ ¬p.available keep i seed c) φ) +
      p.successCost keep i hG seed (p.restrictWord (p.available keep i seed) φ) := by
  rw [p.successCost_eq_of_label_event keep i hG seed
    (fun l ↦ Packets.row_active p.slope (p.row i).ports l seed)]
  refine add_le_add ?_ le_rfl
  exact (mass_project_le ((isOrthogonalProjector_iff_isStarProjection _).mp
    (p.logicalProjector i).property) _).trans_eq (p.mass_readSuccess keep hG seed _)

end SpectralSoundness.Physical.Plan

end
