/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Projection
import SpectralSoundness.Physical.Union
import SpectralSoundness.Physical.EdgeCost
import Mathlib.Tactic.Positivity

/-!
# Projection loss of a light occurrence

On each wire in the row, the surviving slots form a connected graph of checked
exchanges. The same sum of actual symmetry rejections controls all its edges.
Each role therefore contributes at most 100 times the sixth power of the field
size times that sum. The tensor union bound adds over roles and at most k wires.

* `loss_le` bounds the discarded mass on the original site state. It requires no
  normalization, product assumption or bound on the total weight of deletions.
-/

public section

namespace SpectralSoundness.Input

open Schedule

-- Only this counting step uses the arity bound. The cost inside the sum is common
-- to every block, because the charged rows were combined by a set union.
private theorem sum_block_prices_le {X : Type} (s : Finset X) {k : ℕ} (R B : ℕ)
    (hs : s.card ≤ k) {e : ℝ} (he : 0 ≤ e) :
    (∑ _ ∈ s, ∑ _ : Fin R, 100 * (B : ℝ) ^ 6 * e) ≤
      100 * (k : ℝ) * R * (B : ℝ) ^ 6 * e := by
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity)).trans_eq ?_
  simp only [mul_left_comm, mul_comm]

open Classical in
/-- For a light row, charge at most 100 k R B⁶ times the unweighted rejection
sum of its surviving symmetry checks. A shared check occurs only once in the sum. -/
theorem loss_le {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    {j : ℕ} (hk : 2 ≤ k) (hj : 0 < j) (D : Finset (Check H j)) (i : LightRow H D)
    {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ) :
    (plan H j).loss (walkComponent H D) i.val ψ ≤
      100 * (k : ℝ) * roles j * (fieldSize k Δ j : ℝ) ^ 6 *
        ∑ r ∈ symmetryRows H D i, packetCost H hj ψ r := by
  refine (loss_le_sum_blocks (plan H j) (walkComponent H D) i.val (retainedWires H i.val)
    (mem_retainedWires_iff H j i.val) ψ).trans ?_
  have he := sum_symmetryRows_nonneg H hj D i ψ
  refine le_trans ?_ (sum_block_prices_le _ (roles j) (fieldSize k Δ j)
    (card_retainedWires H i.val).2 he)
  refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun t _ ↦ ?_
  -- Lightness is needed only for connectivity. Each edge has its own surviving check.
  have hc := slotGraph_connected H D hk (Finset.disjoint_left.mp i.property hx)
  exact (plan H j).mass_component_le_of_pair_checks (walkComponent H D x) x t ψ hc he
    (mass_exchange_le_symmetryRows H hj D i ψ hx)

end SpectralSoundness.Input

end
