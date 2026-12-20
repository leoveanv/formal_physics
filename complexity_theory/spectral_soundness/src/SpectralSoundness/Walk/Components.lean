/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Surviving components of a walk row

The sites available to a wire are its positive-probability, unmarked endpoints. Two sites
are linked when their pair was not damaged. Connectivity must hold inside the chosen component:
later exchanges may only use the surviving checks there.

* `supportComponent` records reachability inside a specified set of sites.
* `largestComponent` selects a component of maximum row mass once per wire, not once per
  input row.
* `sum_component_mass_sq` groups two independent samples by the component of the first.
  Every undamaged pair of positive mass occurs in this sum of squares. Each square is at
  most the largest mass times the component mass.
* `one_sub_damage_le_largestComponent_mass` supplies the resulting bound for the meeting
  argument. It does not need symmetry of the walk, only symmetry of damage.
-/

public section

namespace SpectralSoundness.Walk

open Finset Relation

variable {V : Type} [DecidableEq V]

/-- Sites reachable from a root by undamaged steps inside `s`. A root outside `s` has
empty component, so that a deleted site never contributes even a singleton. -/
@[expose] noncomputable def supportComponent (s : Finset V) (D : V → V → Prop) (a : V) :
    Finset V := by
  classical
  exact s.filter fun b ↦ a ∈ s ∧ ReflTransGen (fun u v ↦ u ∈ s ∧ v ∈ s ∧ ¬ D u v) a b

variable {s : Finset V} {D : V → V → Prop} {a b c : V}

/-- Membership includes both endpoints and a path, allowing the zero-step path at a
surviving root even if its loop check was deleted. -/
theorem mem_supportComponent :
    b ∈ supportComponent s D a ↔
      b ∈ s ∧ a ∈ s ∧ ReflTransGen (fun u v ↦ u ∈ s ∧ v ∈ s ∧ ¬ D u v) a b := by
  classical
  exact mem_filter

-- Reverse the steps of a path without changing its allowed sites.
omit [DecidableEq V] in
private theorem reverse_path (hD : ∀ u v, D u v → D v u)
    (h : ReflTransGen (fun u v ↦ u ∈ s ∧ v ∈ s ∧ ¬ D u v) a b) :
    ReflTransGen (fun u v ↦ u ∈ s ∧ v ∈ s ∧ ¬ D u v) b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.head ⟨e.2.1, e.1, mt (hD _ _) e.2.2⟩

/-- Changing the root to another member preserves the entire component. -/
theorem supportComponent_eq_of_mem (hD : ∀ u v, D u v → D v u)
    (hb : b ∈ supportComponent s D a) : supportComponent s D b = supportComponent s D a := by
  obtain ⟨hb, ha, hab⟩ := mem_supportComponent.mp hb
  ext c
  rw [mem_supportComponent, mem_supportComponent]
  exact ⟨fun ⟨hc, _, hbc⟩ ↦ ⟨hc, ha, hab.trans hbc⟩,
    fun ⟨hc, _, hac⟩ ↦ ⟨hc, hb, (reverse_path hD hab).trans hac⟩⟩

/-- Two sites in one component are linked by a path that never exits that component. -/
theorem supportComponent_connected (hD : ∀ u v, D u v → D v u)
    (hb : b ∈ supportComponent s D a) (hc : c ∈ supportComponent s D a) :
    ReflTransGen (fun u v ↦ u ∈ supportComponent s D a ∧ v ∈ supportComponent s D a ∧
      ¬ D u v) b c := by
  rw [← supportComponent_eq_of_mem hD hb] at hc ⊢
  have hb' := (mem_supportComponent.mp hb).1
  replace hc := (mem_supportComponent.mp hc).2.2
  -- Every prefix of the path already witnesses membership of its last site.
  induction hc with
  | refl => exact .refl
  | tail h e ih =>
    exact ih.tail ⟨mem_supportComponent.mpr ⟨e.1, hb', h⟩,
      mem_supportComponent.mpr ⟨e.2.1, hb', h.tail e⟩, e.2.2⟩

variable [Fintype V]

-- The fibers of the component map are exactly the components on surviving sites.
private theorem component_fiber (hD : ∀ u v, D u v → D v u) (ha : a ∈ s) :
    univ.filter (fun b ↦ supportComponent s D b = supportComponent s D a) =
      supportComponent s D a := by
  ext b
  rw [mem_filter, and_iff_right (mem_univ b)]
  refine ⟨fun h ↦ ?_, supportComponent_eq_of_mem hD⟩
  have ha' : a ∈ supportComponent s D b := h.symm ▸ mem_supportComponent.mpr ⟨ha, ha, .refl⟩
  obtain ⟨_, hb, hba⟩ := mem_supportComponent.mp ha'
  exact mem_supportComponent.mpr ⟨hb, ha, reverse_path hD hba⟩

/-- Group first endpoints by their component. The possible empty component contributes
zero, while each nonempty component contributes its mass squared, exactly once. -/
theorem sum_component_mass_sq (s : Finset V) (hD : ∀ u v, D u v → D v u) (μ : V → ℝ) :
    ∑ C ∈ univ.image (supportComponent s D), (∑ z ∈ C, μ z) ^ 2 =
      ∑ y, μ y * ∑ z ∈ supportComponent s D y, μ z := by
  apply sum_image'
  intro a _
  rw [sq]
  by_cases ha : a ∈ s
  · rw [component_fiber hD ha, sum_mul]
    exact sum_congr rfl fun b hb ↦ by rw [supportComponent_eq_of_mem hD hb]
  · have he : supportComponent s D a = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h ↦ ha (mem_supportComponent.mp h).2.1
    rw [he, sum_empty, zero_mul]
    symm
    apply sum_eq_zero
    intro b hb
    rw [(mem_filter.mp hb).2, sum_empty, mul_zero]

/-- Live sites for a single wire. Positive support ensures there are packets to exchange. -/
@[expose] noncomputable def survivingSites (μ : V → ℝ) (marked : V → Prop) : Finset V := by
  classical
  exact univ.filter fun w ↦ 0 < μ w ∧ ¬ marked w

omit [DecidableEq V] in
/-- The two conditions for a site to participate in the exchange graph. -/
theorem mem_survivingSites {μ : V → ℝ} {marked : V → Prop} :
    a ∈ survivingSites μ marked ↔ 0 < μ a ∧ ¬ marked a := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ a))

/-- The heaviest surviving component for wire `x`. We maximize over all possible roots,
including inactive roots of mass zero, so the definition also covers complete deletion. -/
@[expose] noncomputable def largestComponent (Q : Matrix V V ℝ) (D : V → V → Prop)
    (marked : V → Prop) (x : V) : Finset V :=
  let C := supportComponent (survivingSites (Q x) marked) D
  C (univ.exists_max_image (fun a ↦ ∑ z ∈ C a, Q x z) ⟨x, mem_univ x⟩).choose

variable {Q : Matrix V V ℝ} {marked : V → Prop} {x : V}

/-- Each rooted component has at most the selected mass. -/
theorem le_largestComponent_mass (Q : Matrix V V ℝ) (D : V → V → Prop) (marked : V → Prop)
    (x a : V) :
    ∑ z ∈ supportComponent (survivingSites (Q x) marked) D a, Q x z ≤
      ∑ z ∈ largestComponent Q D marked x, Q x z := by
  let C := supportComponent (survivingSites (Q x) marked) D
  exact (univ.exists_max_image (fun a ↦ ∑ z ∈ C a, Q x z)
    ⟨x, mem_univ x⟩).choose_spec.2 a (mem_univ a)

/-- The selected sites carry positive row mass and retain every vertex check. -/
theorem pos_and_not_marked_of_mem_largestComponent (ha : a ∈ largestComponent Q D marked x) :
    0 < Q x a ∧ ¬ marked a :=
  mem_survivingSites.mp (mem_supportComponent.mp ha).1

/-- Rooting at a meeting site recovers the full selected component, not merely a
connected subset of it. -/
theorem supportComponent_eq_largestComponent (hD : ∀ u v, D u v → D v u)
    (ha : a ∈ largestComponent Q D marked x) :
    supportComponent (survivingSites (Q x) marked) D a = largestComponent Q D marked x :=
  supportComponent_eq_of_mem hD ha

/-- All links on the connecting path stay in the selected component and avoid damage. -/
theorem largestComponent_connected (hD : ∀ u v, D u v → D v u)
    (ha : a ∈ largestComponent Q D marked x) (hb : b ∈ largestComponent Q D marked x) :
    ReflTransGen (fun u v ↦ u ∈ largestComponent Q D marked x ∧
      v ∈ largestComponent Q D marked x ∧ ¬ D u v) a b :=
  supportComponent_connected hD ha hb

/-- Symmetry of the walk makes the source wire a positive intermediate term in every
pair check on its support, including loops. -/
theorem sq_pos_of_support (hQ : ∀ u v, 0 ≤ Q u v) (hsymm : ∀ u v, Q u v = Q v u)
    (ha : 0 < Q x a) (hb : 0 < Q x b) : 0 < (Q ^ 2) a b := by
  rw [sq, Matrix.mul_apply]
  exact (mul_pos (hsymm x a ▸ ha : 0 < Q a x) hb).trans_le
    (single_le_sum (fun y _ ↦ mul_nonneg (hQ a y) (hQ y b)) (mem_univ x))

variable [DecidableRel D]

-- An undamaged pair of positive weight forces both endpoints to survive and supplies
-- its own one-step path. Null pairs are harmless even outside the support.
private theorem surviving_pair_le (hD : ∀ u v, D u v → D v u)
    (hmark : ∀ u v, marked u → D u v) {μ : V → ℝ} (hμ : ∀ u, 0 ≤ μ u) (y z : V) :
    μ y * μ z - μ y * μ z * (if D y z then 1 else 0) ≤
      if z ∈ supportComponent (survivingSites μ marked) D y then μ y * μ z else 0 := by
  by_cases hyz : D y z
  · rw [ite_eq_left hyz, mul_one, sub_self]
    split
    · exact mul_nonneg (hμ y) (hμ z)
    · exact le_rfl
  rw [ite_eq_right hyz, mul_zero, sub_zero]
  rcases (hμ y).eq_or_lt with hy | hy
  · simp only [← hy, zero_mul, ite_self, le_refl]
  rcases (hμ z).eq_or_lt with hz | hz
  · simp only [← hz, mul_zero, ite_self, le_refl]
  have hy' : y ∈ survivingSites μ marked := mem_survivingSites.mpr ⟨hy, mt (hmark y z) hyz⟩
  have hz' : z ∈ survivingSites μ marked :=
    mem_survivingSites.mpr ⟨hz, mt (hmark z y) (mt (hD z y) hyz)⟩
  exact le_of_eq (ite_eq_left (mem_supportComponent.mpr
    ⟨hz', hy', .single ⟨hy', hz', hyz⟩⟩)).symm

/-- Sampling two independent endpoints, all undamaged mass is captured by the sum of
squared component masses. Paths can capture additional mass from deleted direct links. -/
theorem one_sub_damage_le_sum_component_sq (hD : ∀ u v, D u v → D v u)
    (hmark : ∀ u v, marked u → D u v) {μ : V → ℝ} (hμ : ∀ u, 0 ≤ μ u)
    (hsum : ∑ u, μ u = 1) :
    1 - (∑ y, ∑ z, μ y * μ z * (if D y z then 1 else 0)) ≤
      ∑ C ∈ univ.image (supportComponent (survivingSites μ marked) D), (∑ z ∈ C, μ z) ^ 2 := by
  have htotal : ∑ y, ∑ z, μ y * μ z = 1 := by
    simp_rw [← mul_sum, hsum, mul_one, hsum]
  conv_lhs => lhs; rw [← htotal]
  rw [sum_component_mass_sq _ hD, ← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  rw [← sum_sub_distrib, mul_sum, ← sum_ite_mem_eq (supportComponent _ _ _)]
  exact sum_le_sum fun z _ ↦ surviving_pair_le hD hmark hμ y z

/-- The largest component contains at least one minus the damage probability.
In particular, this is a positive lower bound at every light wire. -/
theorem one_sub_damage_le_largestComponent_mass (hD : ∀ u v, D u v → D v u)
    (hmark : ∀ u v, marked u → D u v) (hQ : ∀ u v, 0 ≤ Q u v)
    (hrow : ∀ u, ∑ v, Q u v = 1) (x : V) :
    1 - (∑ y, ∑ z, Q x y * Q x z * (if D y z then 1 else 0)) ≤
      ∑ z ∈ largestComponent Q D marked x, Q x z := by
  refine (one_sub_damage_le_sum_component_sq hD hmark (hQ x) (hrow x)).trans ?_
  rw [sum_component_mass_sq _ hD]
  -- Bound the second factor by the maximum before summing over first endpoints.
  calc
    _ ≤ ∑ y, Q x y * ∑ z ∈ largestComponent Q D marked x, Q x z :=
      sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left
        (le_largestComponent_mass Q D marked x y) (hQ x y)
    _ = _ := by rw [← sum_mul, hrow, one_mul]

/-- As soon as undamaged pairs have positive probability, the maximizing root cannot
be inactive. In particular a light wire has a genuine nonempty component. -/
theorem largestComponent_nonempty_of_damage_lt_one (hD : ∀ u v, D u v → D v u)
    (hmark : ∀ u v, marked u → D u v) (hQ : ∀ u v, 0 ≤ Q u v)
    (hrow : ∀ u, ∑ v, Q u v = 1)
    (h : (∑ y, ∑ z, Q x y * Q x z * (if D y z then 1 else 0)) < 1) :
    (largestComponent Q D marked x).Nonempty :=
  nonempty_of_sum_ne_zero ((sub_pos.mpr h).trans_le
    (one_sub_damage_le_largestComponent_mass hD hmark hQ hrow x)).ne'

end SpectralSoundness.Walk

end
