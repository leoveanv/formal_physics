/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Block
import SpectralSoundness.Physical.Failure
import SpectralSoundness.Physical.Hit
import SpectralSoundness.Physical.Match
import SpectralSoundness.Physical.Target
import SpectralSoundness.Physical.Unavailable
import Mathlib.Tactic.Ring

/-!
# Rejection of a light occurrence after repair

For one common seed, separate the failed projection and the missing requests from
the available branch. On that last branch, exposing the requested packets at the
common site costs at most one field-size factor per request. Its color check
matches the decoder or rejects illegal labels. In the bound only the missing mass
varies with the seed: the projected state and the site are fixed.

* `logicalCost_repairedState_le_of_light` averages over seeds and returns to the
  original physical state. The resulting vertex and symmetry costs are precisely
  the two local charges needed for summation over the input list.
-/

public section

namespace SpectralSoundness.Input

open Schedule

-- A common physical charge survives the seed average without a cardinality factor.
private theorem average_le_missing_add {S : Type} [Fintype S] [Nonempty S]
    {cost missing : S → ℝ} {a b : ℝ}
    (hm : (Fintype.card S : ℝ)⁻¹ * (∑ s, missing s) ≤ a)
    (h : ∀ s, cost s ≤ missing s + b) :
    (Fintype.card S : ℝ)⁻¹ * (∑ s, cost s) ≤ a + b := by
  have hn : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ h s)
    (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card S)))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  exact add_le_add hm le_rfl

-- Projection loss is charged once for resets and again in the comparison of the
-- projected vertex test with its cost before projection.
private theorem loss_add_projected_le {X loss projected vertex budget : ℝ} (hX : 0 ≤ X)
    (hp : projected ≤ 2 * (vertex + loss)) (hl : loss ≤ budget) :
    loss + X * projected ≤ 2 * X * vertex + (1 + 2 * X) * budget := by
  have h := hp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl) zero_le_two)
  refine (add_le_add hl (mul_le_mul_of_nonneg_left h hX)).trans_eq ?_
  ring

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    (D : Finset (Check H j)) (hk : 2 ≤ k) (hj : 0 < j) (i : LightRow H D)
    {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ)

open Classical in
-- On the available branch the target slots all lie at the same surviving check.
-- Project only this row's wires and retain the reference through the comparison.
private theorem decodedRowCost_le_missing_add (seed : alphabet k Δ j × alphabet k Δ j) :
    let p := plan H j
    let keep := walkComponent H D
    let φ := p.project keep i.val (p.regroupState ψ)
    p.decodedRowCost (gain_ge_two hj) (heavyWires H D) keep i.val seed (p.regroupState ψ) ≤
      mass (p.restrictWord (fun c ↦ ¬p.available keep i.val seed c) φ) +
        (p.loss keep i.val ψ + (fieldSize k Δ j : ℝ) ^ (k * 2 ^ j) *
          packetCost H hj (p.projectSites keep i.val ψ) (vertexRow H D hk hj i)) := by
  intro p keep φ
  have light (a : Fin (p.row i.val).arity) : (p.row i.val).ports a ∉ heavyWires H D :=
    Finset.disjoint_left.mp i.property ((mem_retainedWires_iff H j i.val _).mpr ⟨a, rfl⟩)
  refine (p.decodedRowCost_le (gain_ge_two hj) (heavyWires H D) keep i.val seed ψ light).trans ?_
  have hs := p.successCost_le_available keep i.val (gain_ge_two hj) seed φ
  refine (add_le_add le_rfl hs).trans ?_
  rw [add_left_comm]
  refine add_le_add le_rfl (add_le_add le_rfl ?_)
  -- Symmetry makes all placements of the requested packets equally costly.
  have hφ := p.rowPass_project keep i.val (p.regroupState ψ)
  refine (p.available_le_exposed keep i.val (gain_ge_two hj) seed
    (targets H D hk hj i) φ hφ).trans ?_
  have ha : (p.row i.val).arity ≤ k :=
    Nat.le_of_lt_succ (H.arity ((nonemptyIndices H).get i.val)).isLt
  have hB : 1 ≤ (fieldSize k Δ j : ℝ) := Nat.one_le_cast.mpr (Nat.two_pow_pos _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hB (Nat.mul_le_mul_right (2 ^ j) ha)) (packetCost_nonneg H hj _ _))
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _)
  rw [vertex_cost]
  exact p.exposed_le_vertex (plan_proper H j) keep i.val seed (gain_ge_two hj)
    (commonSite H D hk hj i) (targets H D hk hj i) (targets_site H D hk hj i) φ hφ

/-- Each light occurrence of the one jointly repaired state pays for missing requests
at the wire damage rate. Only its surviving color and symmetry checks incur the
exposure factor, and both are evaluated on the original state. -/
theorem logicalCost_repairedState_le_of_light (hψ : mass ψ = 1) :
    (plan H j).logicalCost i.val (repairedState H hj D ψ) ≤
      8 / (↑(2 ^ j : ℕ) : ℝ) * (∑ x ∈ retainedWires H i.val, wireDamage H D x) +
        2 * (fieldSize k Δ j : ℝ) ^ (k * 2 ^ j) * packetCost H hj ψ (vertexRow H D hk hj i) +
        (1 + 2 * (fieldSize k Δ j : ℝ) ^ (k * 2 ^ j)) * 100 * k * roles j *
          (fieldSize k Δ j : ℝ) ^ 6 * ∑ r ∈ symmetryRows H D i, packetCost H hj ψ r := by
  classical
  have havg := average_le_missing_add (unavailable_average_le H D hk hj i ψ hψ)
    (decodedRowCost_le_missing_add H D hk hj i ψ)
  -- The seed register is shared by all rows, not chosen again after seeing this row.
  rw [← Physical.Plan.mass_embedOperator_uniformDecode] at havg
  refine havg.trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hX := pow_nonneg (Nat.cast_nonneg (α := ℝ) (fieldSize k Δ j)) (k * 2 ^ j)
  simpa only [mul_assoc] using loss_add_projected_le hX (projected_cost_le H D hk hj i ψ)
    (loss_le H hk hj D i ψ)

end SpectralSoundness.Input

end
