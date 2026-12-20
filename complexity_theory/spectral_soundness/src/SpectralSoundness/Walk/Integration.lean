/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Walk.DamageBound
public import SpectralSoundness.Walk.Meeting

/-!
# Surviving packet sites for the original row occurrences

The walk register serves both as the domain of padded wires and as the ordered set of
packet sites. Each wire selects its largest surviving component once for a deletion set;
there is no choice of component per occurrence or per state. For a nonempty light row,
one of its own wires supplies a common first step of weight at least the reciprocal
degree. The remaining positive walk lengths put a common site in all the components.
In particular, no vertex check there was deleted.

* `sum_walkLaw_rowPrice` and `walkLaw_incident_le` give the check budget and site incidence.
* `walkComponent_mass_ge` accounts for the labels outside the chosen component by damage.
* `exists_walk_common_site` gives a simultaneous meeting point with every local color alive.
* `walk_row_cases` separates zero-arity rows from heavy and light nonempty occurrences.
-/

public section

namespace SpectralSoundness.Input

open Finset Schedule

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

section Prices

variable (j : ℕ)

/-- At most one field's worth of origin wires can place packets at a given site. -/
theorem walkLaw_positive_column_le (w : Fin (activeSide H ^ 2)) :
    #{x | 0 < walkLaw H j x w} ≤ fieldSize k din j :=
  Walk.card_positive_column_le (Nat.two_pow_pos _) (walkLaw_nonneg H j) (walkLaw_symm H j)
    (sum_walkLaw H j) (walkLaw_int H j) w

/-- Count local and supported pair checks, counting each loop just once at its endpoint. -/
theorem walkLaw_incident_le (w : Fin (activeSide H ^ 2)) :
    #{r : Walk.PacketRow (walkLaw H j) (din + 2) | w ∈ Walk.rowSites r} ≤
      din + 2 + fieldSize k din j ^ 2 :=
  Walk.card_incident_le _ (Nat.two_pow_pos _) (walkLaw_nonneg H j) (walkLaw_symm H j)
    (sum_walkLaw H j) (walkLaw_int H j) w

/-- All vertex and supported pair checks together have total price one. -/
theorem sum_walkLaw_rowPrice : ∑ r, Walk.rowPrice (walkLaw H j) (din + 2) r = 1 := by
  let : Nonempty (Fin (activeSide H ^ 2)) := ⟨⟨0, walkSites_pos H⟩⟩
  exact Walk.sum_rowPrice (Nat.succ_pos _) (walkLaw_nonneg H j) (walkLaw_symm H j)
    (sum_walkLaw H j)

/-- Each price is at least one unit of the common grid, with the original padded area. -/
theorem one_div_le_walkLaw_rowPrice (r : Walk.PacketRow (walkLaw H j) (din + 2)) :
    1 / (2 * ((activeSide H ^ 2 : ℕ) : ℝ) * (↑(din + 2 : ℕ) : ℝ) *
      (fieldSize k din j : ℝ) ^ 2) ≤ Walk.rowPrice (walkLaw H j) (din + 2) r := by
  let : Nonempty (Fin (activeSide H ^ 2)) := ⟨⟨0, walkSites_pos H⟩⟩
  simpa only [Fintype.card_fin] using Walk.one_div_le_rowPrice
    (F := fieldSize k din j) (Nat.two_pow_pos _) (Nat.succ_pos _) (walkLaw_int H j) r

/-- Any two support points of a wire have a pair check, including a repeated endpoint. -/
theorem walkLaw_sq_pos_of_support {x y z : Fin (activeSide H ^ 2)}
    (hy : 0 < walkLaw H j x y) (hz : 0 < walkLaw H j x z) :
    0 < (walkLaw H j ^ 2) y z :=
  Walk.sq_pos_of_support (walkLaw_nonneg H j) (walkLaw_symm H j) hy hz

end Prices

variable {j : ℕ} (D : Finset (Walk.PacketRow (walkLaw H j) (din + 2)))

/-- The selected component is a function only of the wire, walk and deleted checks. -/
@[expose] noncomputable def walkComponent (x : Fin (activeSide H ^ 2)) :
    Finset (Fin (activeSide H ^ 2)) :=
  Walk.largestComponent (walkLaw H j) (Walk.damaged D) (Walk.marked D) x

/-- A component site hosts packets of its wire and retains every local check. -/
theorem walkComponent_survives {x w : Fin (activeSide H ^ 2)} (hw : w ∈ walkComponent H D x) :
    0 < walkLaw H j x w ∧ ∀ t : Fin (din + 2), Sum.inl (w, t) ∉ D := by
  unfold walkComponent at hw
  obtain ⟨hp, hm⟩ := Walk.pos_and_not_marked_of_mem_largestComponent hw
  exact ⟨hp, fun t ht ↦ hm ⟨t, ht⟩⟩

/-- Any two component sites are connected inside the component using undamaged links. -/
theorem walkComponent_connected {x u v : Fin (activeSide H ^ 2)}
    (hu : u ∈ walkComponent H D x) (hv : v ∈ walkComponent H D x) :
    Relation.ReflTransGen (fun y z ↦ y ∈ walkComponent H D x ∧ z ∈ walkComponent H D x ∧
      ¬ Walk.damaged D y z) u v := by
  unfold walkComponent at hu hv ⊢
  exact Walk.largestComponent_connected (fun y z ↦ (Walk.damaged_comm D y z).mp) hu hv

/-- The law of a wire loses at most its two-draw damage outside its chosen component. -/
theorem walkComponent_mass_ge (x : Fin (activeSide H ^ 2)) :
    1 - wireDamage H D x ≤ ∑ w ∈ walkComponent H D x, walkLaw H j x w := by
  classical
  exact Walk.one_sub_damage_le_largestComponent_mass
    (fun y z ↦ (Walk.damaged_comm D y z).mp) (fun _ _ h ↦ .inr (.inl h))
    (marked := Walk.marked D) (walkLaw_nonneg H j) (sum_walkLaw H j) x

/-- Every wire in a light occurrence obeys the cutoff in the common-measure estimate. -/
theorem wireDamage_le_of_light {i : Fin H.M}
    (hlight : Disjoint (walkSupport H i) (heavyWires H D)) {x : Fin (activeSide H ^ 2)}
    (hx : x ∈ walkSupport H i) :
    wireDamage H D x ≤ 1 / (4 * k * degree k din : ℝ) := by
  rw [← lightCutoff_eq, ← notMem_heavyWires_iff]
  exact disjoint_left.mp hlight hx

/-- Every nonempty light occurrence has a site belonging to all its selected components,
with the symmetry check and all color checks surviving there. No deletion cap is needed. -/
theorem exists_walk_common_site (hk : 2 ≤ k) (hj : 0 < j) {i : Fin H.M}
    (hi : 0 < (H.arity i).val) (hlight : Disjoint (walkSupport H i) (heavyWires H D)) :
    ∃ w, (∀ x ∈ walkSupport H i, w ∈ walkComponent H D x) ∧
      ∀ t : Fin (din + 2), Sum.inl (w, t) ∉ D := by
  classical
  have hsize : (walkSupport H i).card ≤ k := by
    rw [card_walkSupport]
    exact Nat.le_of_lt_succ (H.arity i).isLt
  -- A port of this very occurrence, not an arbitrary square vertex, is the common target.
  obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (walkSupport H i).card by rwa [card_walkSupport])
  obtain ⟨w, hw⟩ := Walk.exists_common_site_of_walk
    (Q := walkLaw H j) (G := 2 ^ j) (marked := Walk.marked D)
    (fun u v ↦ (Walk.damaged_comm D u v).mp) (fun _ _ h ↦ .inr (.inl h))
    (transition_nonneg H) (sum_transition H) (by omega : 0 < k)
    (show 0 < degree k din from Nat.two_pow_pos _) (Nat.one_lt_two_pow hj.ne') rfl
    hsize (fun _ hx ↦ wireDamage_le_of_light H D hlight hx)
    (fun _ hx ↦ one_div_le_transition H hx hy)
  exact ⟨w, hw, (walkComponent_survives H D (hw y hy)).2⟩

/-- Split the original occurrence list without inventing a meeting site for scalar rows.
A nonempty occurrence is either charged outright or has a common surviving color site. -/
theorem walk_row_cases (hk : 2 ≤ k) (hj : 0 < j) (i : Fin H.M) :
    ((H.arity i).val = 0 ∧ walkSupport H i = ∅) ∨
    (0 < (H.arity i).val ∧ i ∈ heavyRows H D) ∨
    (0 < (H.arity i).val ∧ Disjoint (walkSupport H i) (heavyWires H D) ∧
      ∃ w, (∀ x ∈ walkSupport H i, w ∈ walkComponent H D x) ∧
        ∀ t : Fin (din + 2), Sum.inl (w, t) ∉ D) := by
  rcases Nat.eq_zero_or_pos (H.arity i).val with hi | hi
  · exact .inl ⟨hi, (walkSupport_eq_empty_iff H i).mpr hi⟩
  right
  by_cases h : Disjoint (walkSupport H i) (heavyWires H D)
  · exact .inr ⟨hi, h, exists_walk_common_site H D hk hj hi h⟩
  · left
    unfold heavyRows
    exact ⟨hi, mem_filter.mpr ⟨mem_univ _, h⟩⟩

end SpectralSoundness.Input

end
