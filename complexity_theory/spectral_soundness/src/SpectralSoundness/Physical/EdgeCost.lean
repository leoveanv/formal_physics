/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Block
import SpectralSoundness.Proofs.Reserve.Born

/-!
# Paying for a connected slot block from the actual checks

The same unweighted sum over surviving symmetry rows bounds every allowed exchange
in an incident component. The component estimate needs a uniform budget per edge,
not the sum of those budgets over edges. Thus multiple edges or roles using the
same check cause no extra multiplicity inside the budget.

* `globalCheck_exchangeRow` identifies the physical operator for an exchange, even
  when both offsets are at one site.
* `mass_exchange_le_symmetryRows` charges each edge to its index in the union of
  surviving checks, without changing the state.
-/

public section

namespace SpectralSoundness.Input

open Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
    {j : ℕ} (hj : 0 < j) (D : Finset (Check H j))
    {x : Fin (activeSide H ^ 2)}

open Classical in
/-- Both endpoints of an exchange are tested together. Equal sites use the vertex
symmetry tag, so this statement does not require the pair loop to survive. -/
theorem globalCheck_exchangeRow (a b : SurvivingSlot H D x) :
    (plan H j).globalCheck (gain_ge_two hj) (plan_proper H j) (exchangeRow H D a b) =
      embedOperator (Function.Embedding.subtype (· ∈ ({a.val.1, b.val.1} : Finset _)))
        ((plan H j).symmetryReject {a.val.1, b.val.1}) := by
  -- Restore the row's own support before inspecting the tag, including the sorted pair.
  rw [← rowSites_exchangeRow H D a b]
  unfold exchangeRow
  by_cases hab : a.val.1 = b.val.1
  · rw [ite_eq_left hab]
    exact (plan H j).globalCheck_zero (Q := walkLaw H j) (gain_ge_two hj)
      (plan_proper H j) a.val.1
  · rw [ite_eq_right hab]
    exact (plan H j).globalCheck_pair (gain_ge_two hj) (plan_proper H j) (slotPair H D a b)

variable (i : LightRow H D) {β : Type} [Fintype β]
    (ψ : Matrix (Fin (activeSide H ^ 2) → Fin (plan H j).dimension) β ℂ)

-- Every summand is an absolute branch mass, with no division by the mass of ψ.
private theorem symmetryCost_nonneg (r : Check H j) : 0 ≤ packetCost H hj ψ r := by
  rw [packetCost_eq]
  exact Reserve.mass_nonneg _

/-- The row's common symmetry budget is nonnegative, including on zero input. -/
theorem sum_symmetryRows_nonneg : 0 ≤ ∑ r ∈ symmetryRows H D i, packetCost H hj ψ r :=
  Finset.sum_nonneg fun r _ ↦ symmetryCost_nonneg H hj ψ r

open Classical in
/-- Each slot edge of an observed wire is covered by the same budget, even when
the slots share a site. Other sites and the reference stay intact. -/
theorem mass_exchange_le_symmetryRows (hx : x ∈ retainedWires H i.val)
    (a b : SurvivingSlot H D x) (hab : (slotGraph H D x).Adj a b) :
    mass (embedOperator (Function.Embedding.subtype (· ∈ ({a.val.1, b.val.1} : Finset _)))
        ((plan H j).symmetryReject {a.val.1, b.val.1}) * ψ) ≤
      ∑ r ∈ symmetryRows H D i, packetCost H hj ψ r := by
  -- Adjacency certifies membership in the union, regardless of the other wires.
  have hm := exchangeRow_mem_symmetryRows H D i hx hab
  refine le_trans ?_ (Finset.single_le_sum (fun r _ ↦ symmetryCost_nonneg H hj ψ r) hm)
  rw [packetCost_eq, globalCheck_exchangeRow H hj D a b]

end SpectralSoundness.Input

end
