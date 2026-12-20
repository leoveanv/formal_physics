/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.LabelEvents
public import SpectralSoundness.Physical.Missing

/-!
# The unavailable branch for a light input occurrence

At each port, every surviving slot contributes a distinct label in each role on
any word supported by the projection. The component size bound therefore supplies
the label counts for the affine request estimate. Summing its per-port prices
counts each retained wire once, because the port map is an embedding.

* `unavailable_average_le` charges the actual seed average of the missing branch
  to the sum of wire damages times eight divided by the gain. The common seed can
  correlate the ports, and the original state may contain any finite reference.
-/

public section

namespace SpectralSoundness.Input

open Finset Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    {j : ℕ} (D : Finset (Check H j))

-- The two slot types differ only in how they express membership of the destination.
private theorem componentSlots_ge (x : Fin (activeSide H ^ 2)) :
    fieldSize k Δ j * (1 - wireDamage H D x) ≤
      (((plan H j).componentSlots (walkComponent H D) x).card : ℝ) := by
  let e : ↥((plan H j).componentSlots (walkComponent H D) x) ≃ SurvivingSlot H D x :=
    Equiv.subtypeEquivRight ((plan H j).mem_componentSlots (walkComponent H D) x)
  rw [← Fintype.card_coe, Fintype.card_congr e]
  exact card_survivingSlot_ge H D x

open Classical in
-- The affine estimate uses the fraction of labels, not the fraction of slots.
private theorem labelSets_ge (i : LightRow H D) (c : (plan H j).Word)
    (hc : (plan H j).legalFor (walkComponent H D) i.val c)
    (a : Fin ((plan H j).row i.val).arity) (r : Fin (2 * 2 ^ j - 1)) :
    let x := ((plan H j).row i.val).ports a
    (1 - wireDamage H D x) * Fintype.card (alphabet k Δ j) ≤
      (((plan H j).labelSets (walkComponent H D) c x r).card : ℝ) := by
  dsimp only
  rw [Physical.Plan.labelSets, Physical.Plan.card_componentLabels _ _ _ _ _ (hc a r),
    card_alphabet, mul_comm]
  exact componentSlots_ge H D _

variable (hk : 2 ≤ k) (hj : 0 < j) (i : LightRow H D)
include hk hj

open Classical in
-- The same label tables are fixed for the entire seed count, including both field coordinates.
private theorem unavailable_fraction_le (c : (plan H j).Word)
    (hc : (plan H j).legalFor (walkComponent H D) i.val c) :
    ((univ.filter fun s ↦ ¬Packets.row_active (plan H j).slope ((plan H j).row i.val).ports
      ((plan H j).labelSets (walkComponent H D) c) s).card : ℝ) /
      Fintype.card (alphabet k Δ j × alphabet k Δ j) ≤
        8 / (↑(2 ^ j : ℕ) : ℝ) * (∑ x ∈ retainedWires H i.val, wireDamage H D x) := by
  let ports := ((plan H j).row i.val).ports
  have light (a : Fin ((plan H j).row i.val).arity) : ports a ∉ heavyWires H D :=
    disjoint_left.mp i.property ((mem_retainedWires_iff H j i.val _).mpr ⟨a, rfl⟩)
  have h := Packets.row_unavailable_fraction (plan H j).slope ports
    ((plan H j).labelSets (walkComponent H D) c) (gain_ge_two hj) (wireDamage H D)
    (fun a ↦ wireDamage_nonneg H D (ports a))
    (fun a ↦ wireDamage_le_quarter H D hk (light a)) (labelSets_ge H D i c hc)
  -- Replace the ordered sum by the support sum, with no wire multiplicity loss.
  refine h.trans_eq ?_
  rw [retainedWires, walkSupport_eq_map, sum_map, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_div_right_comm _ _ _

open Classical in
/-- The expected missing mass on the projected physical input is paid entirely by
wire damage. The state is normalized before projection and is never renormalized. -/
theorem unavailable_average_le {E : Type} [Fintype E]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) E ℂ) (hψ : mass ψ = 1) :
    (Fintype.card (alphabet k Δ j × alphabet k Δ j) : ℝ)⁻¹ *
      (∑ seed, mass ((plan H j).restrictWord
        (fun c ↦ ¬(plan H j).available (walkComponent H D) i.val seed c)
        ((plan H j).project (walkComponent H D) i.val ((plan H j).regroupState ψ)))) ≤
      8 / (↑(2 ^ j : ℕ) : ℝ) * (∑ x ∈ retainedWires H i.val, wireDamage H D x) := by
  have hb : 0 ≤ 8 / (↑(2 ^ j : ℕ) : ℝ) * (∑ x ∈ retainedWires H i.val, wireDamage H D x) :=
    mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))
      (sum_nonneg fun x _ ↦ wireDamage_nonneg H D x)
  refine le_trans ((plan H j).average_restrictWord_project_le (walkComponent H D) i.val
    (fun seed c ↦ ¬(plan H j).available (walkComponent H D) i.val seed c)
    ((plan H j).regroupState ψ) hb ?_) ?_
  · intro c hc
    refine le_trans (le_of_eq ?_) (unavailable_fraction_le H D hk hj i c hc)
    -- The concrete activation test and the abstract event count the same seed set.
    congr 3
    unfold Physical.Plan.available
    exact filter_congr_decidable _ _ _
  · rw [Physical.Plan.mass_regroupState, hψ, mul_one]

end SpectralSoundness.Input

end
