/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Two incidence counts for the packet deletion estimate

A row touching a heavy wire costs at most one. Give every heavy wire one unit of credit
and every wire its erasure allowance. Their sum over a row pays all but its local check
costs. Those costs occur only for light rows: even if no check survives, a row touching a
heavy wire never needs a dummy check assignment.

* `sum_incident_le` changes the order of summation to charge by column multiplicity.
* `sum_decoded_le_wire_add` pays for heavy rows and erasures using the wire degree.
* `sum_check_charges_le` charges two families of uses at the original surviving prices.

The coefficients remain free here so that `Packets.Accounting` can specialize them
without repeating either count.
-/

public section

namespace SpectralSoundness.Packets

variable {I U J : Type*} [Fintype I]

/-- A nonnegative column cost can be charged once per incident row. Only columns in
`active` need a multiplicity bound, since all other columns are unused. -/
theorem sum_incident_le [DecidableEq U] (active : Finset U) (uses : I → Finset U)
    (cost : U → ℝ) {degree : ℕ} (hcost : ∀ x ∈ active, 0 ≤ cost x)
    (huses : ∀ i, uses i ⊆ active)
    (hdegree : ∀ x ∈ active, (Finset.univ.filter fun i ↦ x ∈ uses i).card ≤ degree) :
    (∑ i, ∑ x ∈ uses i, cost x) ≤ degree * ∑ x ∈ active, cost x := by
  calc
    _ = ∑ x ∈ active, ∑ i with x ∈ uses i, cost x := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm (s := active)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (huses i)]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdegree x hx)) (hcost x hx)

/-- The extra cost is indexed only by rows avoiding the heavy set. A row meeting more
than one heavy wire may be overpaid, but no wire pays more often than its degree. -/
theorem sum_decoded_le_wire_add [Fintype U] [DecidableEq U]
    (wires : I → Finset U) (heavy : Finset U) (f : U → ℝ) (decoded : I → ℝ)
    (extra : {i // Disjoint (wires i) heavy} → ℝ) {g : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ x, 0 ≤ f x)
    (hdegree : ∀ x, (Finset.univ.filter fun i ↦ x ∈ wires i).card ≤ g)
    (hheavy : ∀ i, ¬Disjoint (wires i) heavy → decoded i ≤ 1)
    (hlight : ∀ i : {i // Disjoint (wires i) heavy},
      decoded i ≤ a * (∑ x ∈ wires i, f x) + extra i) :
    (∑ i, decoded i) ≤ g * ((heavy.card : ℝ) + a * ∑ x, f x) + ∑ i, extra i := by
  let charge := fun x ↦ (if x ∈ heavy then (1 : ℝ) else 0) + a * f x
  have hbase (x) : a * f x ≤ charge x := by
    apply le_add_of_nonneg_left
    split <;> simp only [zero_le_one, le_refl]
  have hnonneg (x) : 0 ≤ charge x := (mul_nonneg ha (hf x)).trans (hbase x)
  have htotal : (∑ x, charge x) = heavy.card + a * ∑ x, f x := by
    unfold charge
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.mul_sum]
  rw [← htotal]
  refine le_trans ?_ (add_le_add_left (sum_incident_le Finset.univ wires charge
    (fun x _ ↦ hnonneg x) (fun i ↦ (wires i).subset_univ) (fun x _ ↦ hdegree x)) _)
  -- Split both row sums the same way, keeping the check term entirely on light rows.
  let light := fun i ↦ Disjoint (wires i) heavy
  rw [← Fintype.sum_subtype_add_sum_subtype light decoded,
    ← Fintype.sum_subtype_add_sum_subtype light (fun i ↦ ∑ x ∈ wires i, charge x),
    add_right_comm _ _ (∑ i, extra i), ← Finset.sum_add_distrib]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ (hlight i).trans ?_)
    (Finset.sum_le_sum fun i _ ↦ (hheavy i i.property).trans ?_)
  · rw [Finset.mul_sum]
    exact add_le_add_left (Finset.sum_le_sum fun x _ ↦ hbase x) _
  · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp i.property
    refine le_trans ?_ (Finset.single_le_sum (f := charge) (fun y _ ↦ hnonneg y) hx)
    unfold charge
    rw [ite_eq_left hx']
    exact le_add_of_nonneg_right (mul_nonneg ha (hf x))

/-- A light row uses one vertex check and a set of symmetry checks. Separate reuse
bounds suffice, even when both families draw from the same surviving list. The price
floor converts the unweighted rejections without conditioning on survival. -/
theorem sum_check_charges_le [DecidableEq J] (surviving : Finset J)
    (vertex : I → J) (symmetry : I → Finset J) (weight cost : J → ℝ)
    {m : ℕ} {D v s : ℝ} (hD : 0 < D) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hcost : ∀ j ∈ surviving, 0 ≤ cost j)
    (hprice : ∀ j ∈ surviving, 1 / D ≤ weight j)
    (hvertex : ∀ i, vertex i ∈ surviving) (hsymmetry : ∀ i, symmetry i ⊆ surviving)
    (hvuse : ∀ j ∈ surviving, (Finset.univ.filter fun i ↦ vertex i = j).card ≤ m)
    (hsuse : ∀ j ∈ surviving, (Finset.univ.filter fun i ↦ j ∈ symmetry i).card ≤ m) :
    (∑ i, (v * cost (vertex i) + s * ∑ j ∈ symmetry i, cost j)) ≤
      (v + s) * (m * (D * ∑ j ∈ surviving, weight j * cost j)) := by
  have hweight : (∑ j ∈ surviving, cost j) ≤ D * ∑ j ∈ surviving, weight j * cost j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (hcost j hj) ((div_le_iff₀' hD).mp (hprice j hj))
  have hsingle : (∑ i, cost (vertex i)) ≤ m * ∑ j ∈ surviving, cost j := by
    have h := sum_incident_le surviving (fun i ↦ {vertex i}) cost (degree := m) hcost
      (fun i ↦ Finset.singleton_subset_iff.mpr (hvertex i)) (by
        intro j hj
        simpa only [Finset.mem_singleton, eq_comm] using hvuse j hj)
    simpa only [Finset.sum_singleton] using h
  have hset := sum_incident_le surviving symmetry cost hcost hsymmetry hsuse
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hweight (Nat.cast_nonneg m)) (add_nonneg hv hs))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hsingle hv) (mul_le_mul_of_nonneg_left hset hs)

end SpectralSoundness.Packets

end
