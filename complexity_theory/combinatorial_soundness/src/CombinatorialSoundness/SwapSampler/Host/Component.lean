/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Sampling
public import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Host cut expansion and giant intact component under vertex deletion

This module derives edge-boundary expansion for the degree-8 affine-square host graph from the
mean-zero Rayleigh bound `adjAvg_rayleigh`, and uses it to prove that deleting a small set `B`
of failing host sites always leaves a unique giant connected component `C` of intact sites.

## Role in the argument

In the soundness proof a state violating an `ε`-fraction of checks marks at most `24 * ε * t²`
host sites: one or two endpoints per violation. For `ε ≤ 1 / 25344`, `giant_component_removal`
finds an unmarked component `C` missing at most `792 * ε * t²` sites. Swaps along its edges and
local slot rotations give the symmetry used in `Host.Symmetry`. With `b * t² ≤ 4 * N` and at
most `b * (t² - C.card)` missing source-grid addresses, `slot_deficit` bounds their density by
`setDensity T ≤ 3168 * ε ≤ 1 / 8`. This is the hypothesis needed by `sampler_variance_bound_le`,
and relies on the size of `C`, not just connectivity.

## Mathematical model and key estimates

- **Labeled edge expansion (`cut_expansion`)**: counting directed labeled crossings
  `outgoingArcs s hs K` with multigraph multiplicity expresses `|(outgoingArcs s hs K)|` as the
  Dirichlet form `8 * (‖g‖² - ⟨g, adjAvg g⟩)` of the centered indicator `g` (`cut_identity`,
  `centered_cut`). Applying `adjAvg_rayleigh` (`≤ 15 / 16`) for `2 * K.card ≤ s * s` yields
  `K.card / 4 ≤ (outgoingArcs s hs K).card`.
- **Small components bounded by marked boundary (`smallHostSites_bound`)**: every arc leaving a
  connected component of `unmarkedGraph` must enter `B` (`crossing_into_marked`). Because each
  marked site has exactly `8` incoming labeled arcs (`incoming_count`) and distinct components
  are pairwise disjoint (`disjoint_smallComponents`), summing `cut_expansion` componentwise over
  `smallHostComponents` bounds `smallHostSites.card ≤ 32 * B.card`, hence
  `(B ∪ smallHostSites).card ≤ 33 * B.card` (`marked_union_small_bound`).
- **Unique giant component (`giant_component_removal`)**: when `B.card ≤ 24 * ε * t²` and
  `ε ≤ 1 / 25344`, `33 * 24 * ε = 792 * ε ≤ 1 / 32 < 1`, so at least one vertex lies outside
  `B ∪ smallHostSites`. Its component `C` strictly exceeds half the host (`t² < 2 * C.card`),
  is therefore unique (`large_components_eq`), contains all sites outside `B ∪ smallHostSites`,
  and satisfies `t² - C.card ≤ 792 * ε * t²`.

## Main declarations

- `outgoingArcs`, `sum_adjAvg`, `cut_expansion`: labeled cut size and edge-expansion lower bound.
- `hostAdj`, `hostAdj_symm`, `unmarkedGraph`: undirected host adjacency and induced loopless
  intact subgraph.
- `hostComponent`, `mem_hostComponent`, `hostComponent_self`, `hostComponent_unmarked`,
  `hostComponent_eq_of_mem`, `hostComponent_path`: connected components of intact sites.
- `smallHostComponents`, `smallHostSites`, `smallHostSites_bound`, `marked_union_small_bound`:
  union of half-or-smaller intact components and its linear bound in `B.card`.
- `IntactHostComponent`, `IntactHostComponent.unmarked`: witness structure for a maximal
  connected intact host component.
- `giant_component_removal`, `slot_deficit`: giant intact component existence and conversion of
  site deficit to missing-share density.
-/

public section

namespace CombinatorialSoundness.SwapSampler

noncomputable section

-- Restriction of `invLabel` to active step labels `Fin 8`.
private def flipEight (i : Fin 8) : Fin 8 := ⟨invLabel i.val, by
  have := i.isLt
  unfold invLabel
  split_ifs <;> omega⟩

variable {s : ℕ} (hs : 0 < s)

/-- Directed labeled crossings leaving `K`: pairs `(v, l)` with `v ∈ K` and
`stepFin t ht l v ∉ K`, counted with the decoder's label multiplicities. -/
@[expose] def outgoingArcs (t : ℕ) (ht : 0 < t) (K : Finset (Fin (t * t))) :
    Finset (Fin (t * t) × Fin 8) :=
  Finset.univ.filter fun q ↦ q.1 ∈ K ∧ stepFin t ht q.2.val q.1 ∉ K

/-- The normalized adjacency operator `adjAvg` preserves the total sum of a function. -/
theorem sum_adjAvg (f : Fin (s * s) → ℝ) : ∑ v, adjAvg s hs f v = ∑ v, f v := by
  unfold adjAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [Equiv.sum_comp (stepFin s hs _) f]
  simp

-- Express the directed cut size as the uncentered Dirichlet form of `setIndicator K`.
private theorem cut_identity (K : Finset (Fin (s * s))) :
    ((outgoingArcs s hs K).card : ℝ) =
      8 * ∑ v, ((setIndicator K v) ^ 2 - setIndicator K v * adjAvg s hs (setIndicator K) v) := by
  let i := setIndicator K
  have he (v) (l : Fin 8) :
      (if v ∈ K ∧ stepFin s hs l.val v ∉ K then (1 : ℝ) else 0) =
        (i v) ^ 2 - i v * i (stepFin s hs l.val v) := by
    by_cases h : v ∈ K <;> by_cases hj : stepFin s hs l.val v ∈ K <;>
      simp [i, setIndicator, h, hj]
  unfold outgoingArcs
  rw [← Finset.sum_boole, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp_rw [he]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
  change 8 * (i v) ^ 2 - i v * ∑ l : Fin 8, i (stepFin s hs l.val v) =
    8 * ((i v) ^ 2 - i v * ((∑ l : Fin 8, i (stepFin s hs l.val v)) / 8))
  ring

-- Shifting by the constant `setDensity K` preserves the Dirichlet form because `adjAvg` fixes
-- constants and preserves total sum.
private theorem centered_cut (K : Finset (Fin (s * s))) :
    let g := fun v ↦ setIndicator K v - setDensity K
    ((outgoingArcs s hs K).card : ℝ) = 8 * ((∑ v, (g v) ^ 2) - ∑ v, g v * adjAvg s hs g v) := by
  let i := setIndicator K
  let t := setDensity K
  let a := adjAvg s hs i
  have ha (v) : adjAvg s hs (fun x ↦ i x - t) v = a v - t := by
    simp [a, adjAvg, Finset.sum_sub_distrib, sub_div]
  have h (v) : (i v - t) ^ 2 - (i v - t) * (a v - t) =
      ((i v) ^ 2 - i v * a v) + t * (a v - i v) := by ring
  change _ = 8 * ((∑ v, (i v - t) ^ 2) - ∑ v, (i v - t) * adjAvg s hs (fun x ↦ i x - t) v)
  rw [cut_identity, ← Finset.sum_sub_distrib]
  simp_rw [ha, h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib a i, sum_adjAvg hs i,
    sub_self, mul_zero, add_zero]

private theorem density_mul {n : ℕ} (hn : 0 < n) (T : Finset (Fin n)) :
    (n : ℝ) * setDensity T = T.card := by
  unfold setDensity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Labeled edge-expansion bound: every subset `K` covering at most half of the host has at least
`K.card / 4` outgoing labeled arcs. -/
theorem cut_expansion (K : Finset (Fin (s * s))) (hK : 2 * K.card ≤ s * s) :
    (K.card : ℝ) / 4 ≤ (outgoingArcs s hs K).card := by
  have hn := Nat.mul_pos hs hs
  have h₁ := adjAvg_rayleigh hs _ (centered_indicator_sum hn K)
  have he := centered_cut hs K
  dsimp only at he
  rw [centered_indicator_norm hn, density_mul hn] at he h₁
  have hd : setDensity K ≤ 1 / 2 := by
    apply (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < ↑(s * s))).mpr
    have hk' : (2 : ℝ) * K.card ≤ ↑(s * s) := by exact_mod_cast hK
    linarith
  have hk₀ : (0 : ℝ) ≤ K.card := by positivity
  linarith only [he, h₁, mul_nonneg hk₀ (sub_nonneg.mpr hd)]

/-- Undirected host adjacency predicate recording whether some active label `l : Fin 8` carries
`u` to `v`. -/
@[expose] def hostAdj (t : ℕ) (ht : 0 < t) (u v : Fin (t * t)) : Prop :=
  ∃ l : Fin 8, stepFin t ht l.val u = v

/-- Symmetry of `hostAdj`, witnessed by inverting the active label via `invLabel`. -/
theorem hostAdj_symm {u v : Fin (s * s)} (h : hostAdj s hs u v) : hostAdj s hs v u := by
  obtain ⟨l, rfl⟩ := h
  exact ⟨flipEight l, (stepFin s hs l.val).symm_apply_apply u⟩

/-- Loopless adjacency relation on the unmarked host vertices outside `B`, kept on the original
vertex type `Fin (t * t)`. -/
@[expose] def unmarkedGraph (t : ℕ) (ht : 0 < t) (B : Finset (Fin (t * t)))
    (u v : Fin (t * t)) : Prop :=
  u ∉ B ∧ v ∉ B ∧ u ≠ v ∧ hostAdj t ht u v

private theorem reverse_path {α : Type*} {r : α → α → Prop}
    (h : ∀ {u v}, r u v → r v u) {x y : α} (p : Relation.ReflTransGen r x y) :
    Relation.ReflTransGen r y x := by
  induction p with
  | refl => exact .refl
  | tail _ he ih => exact ih.head (h he)

/-- Connected component of `x` in the unmarked host subgraph outside `B`, or empty if `x ∈ B`. -/
@[expose] def hostComponent (t : ℕ) (ht : 0 < t) (B : Finset (Fin (t * t))) (x : Fin (t * t)) :
    Finset (Fin (t * t)) := by
  classical
  exact Finset.univ.filter fun y ↦ x ∉ B ∧ Relation.ReflTransGen (unmarkedGraph t ht B) x y

/-- Membership in `hostComponent s hs B x` means `x` is unmarked and reaches `y` by a path in
`unmarkedGraph s hs B`. -/
theorem mem_hostComponent {B : Finset (Fin (s * s))} {x y : Fin (s * s)} :
    y ∈ hostComponent s hs B x ↔ x ∉ B ∧ Relation.ReflTransGen (unmarkedGraph s hs B) x y := by
  simp [hostComponent]

/-- Every unmarked vertex `x ∉ B` belongs to its own component `hostComponent s hs B x`. -/
theorem hostComponent_self {B : Finset (Fin (s * s))} {x : Fin (s * s)} (hx : x ∉ B) :
    x ∈ hostComponent s hs B x := (mem_hostComponent hs).mpr ⟨hx, .refl⟩

/-- Every vertex in `hostComponent s hs B x` is unmarked (`∉ B`). -/
theorem hostComponent_unmarked {B : Finset (Fin (s * s))} {x y : Fin (s * s)}
    (hy : y ∈ hostComponent s hs B x) : y ∉ B := by
  obtain ⟨hx, p⟩ := (mem_hostComponent hs).mp hy
  cases p with
  | refl => exact hx
  | tail _ he => exact he.2.1

/-- Any two vertices in the same `hostComponent` name the exact same component finset. -/
theorem hostComponent_eq_of_mem {B : Finset (Fin (s * s))} {x y : Fin (s * s)}
    (hy : y ∈ hostComponent s hs B x) : hostComponent s hs B y = hostComponent s hs B x := by
  obtain ⟨hx, p⟩ := (mem_hostComponent hs).mp hy
  have pr := reverse_path (r := unmarkedGraph s hs B)
    (fun h ↦ ⟨h.2.1, h.1, h.2.2.1.symm, hostAdj_symm hs h.2.2.2⟩) p
  ext z
  rw [mem_hostComponent, mem_hostComponent]
  exact ⟨fun h ↦ ⟨hx, p.trans h.2⟩, fun h ↦ ⟨hostComponent_unmarked hs hy, pr.trans h.2⟩⟩

private theorem path_in_component {B : Finset (Fin (s * s))} {x y : Fin (s * s)}
    (hx : x ∉ B) (p : Relation.ReflTransGen (unmarkedGraph s hs B) x y) :
    Relation.ReflTransGen (fun u v ↦ u ∈ hostComponent s hs B x ∧ v ∈ hostComponent s hs B x ∧
      u ≠ v ∧ hostAdj s hs u v) x y := by
  induction p with
  | refl => exact .refl
  | tail h he ih =>
    exact ih.tail ⟨(mem_hostComponent hs).mpr ⟨hx, h⟩, (mem_hostComponent hs).mpr ⟨hx, h.tail he⟩,
      he.2.2⟩

/-- Any two vertices in `hostComponent s hs B r` are joined by a loopless path whose vertices
stay inside `hostComponent s hs B r` and whose edges are active host steps. -/
theorem hostComponent_path {B : Finset (Fin (s * s))} {r x y : Fin (s * s)}
    (hx : x ∈ hostComponent s hs B r) (hy : y ∈ hostComponent s hs B r) :
    Relation.ReflTransGen (fun u v ↦ u ∈ hostComponent s hs B r ∧ v ∈ hostComponent s hs B r ∧
      u ≠ v ∧ hostAdj s hs u v) x y := by
  have he := hostComponent_eq_of_mem hs hx
  rw [← he] at hy ⊢
  obtain ⟨hx', p⟩ := (mem_hostComponent hs).mp hy
  exact path_in_component hs hx' p

-- Every outgoing arc from a connected intact component must land in the marked set `B`.
private theorem crossing_into_marked {B : Finset (Fin (s * s))} {x : Fin (s * s)}
    {q : Fin (s * s) × Fin 8} (hq : q ∈ outgoingArcs s hs (hostComponent s hs B x)) :
    stepFin s hs q.2.val q.1 ∈ B := by
  obtain ⟨hv, hout⟩ := (Finset.mem_filter.mp hq).2
  obtain ⟨hx, p⟩ := (mem_hostComponent hs).mp hv
  by_contra hb
  apply hout
  by_cases loop : q.1 = stepFin s hs q.2.val q.1
  · rwa [← loop]
  · exact (mem_hostComponent hs).mpr
      ⟨hx, p.tail ⟨hostComponent_unmarked hs hv, hb, loop, q.2, rfl⟩⟩

/-- Deduplicated collection of intact connected components of size at most half the host
(`2 * C.card ≤ t * t`). -/
@[expose] def smallHostComponents (t : ℕ) (ht : 0 < t) (B : Finset (Fin (t * t))) :
    Finset (Finset (Fin (t * t))) :=
  ((Finset.univ \ B).image (hostComponent t ht B)).filter fun C ↦ 2 * C.card ≤ t * t

/-- Union of all intact host vertices lying in components of size at most half the host. -/
@[expose] def smallHostSites (t : ℕ) (ht : 0 < t) (B : Finset (Fin (t * t))) :
    Finset (Fin (t * t)) :=
  (smallHostComponents t ht B).biUnion id

private theorem mem_smallComponents {B C : Finset (Fin (s * s))} :
    C ∈ smallHostComponents s hs B ↔
      (∃ x, x ∉ B ∧ hostComponent s hs B x = C) ∧ 2 * C.card ≤ s * s := by
  simp [smallHostComponents]

private theorem disjoint_smallComponents (B : Finset (Fin (s * s))) :
    (↑(smallHostComponents s hs B) : Set (Finset (Fin (s * s)))).PairwiseDisjoint id := by
  intro C hC D hD hne
  obtain ⟨⟨c, _, rfl⟩, _⟩ := (mem_smallComponents hs).mp hC
  obtain ⟨⟨d, _, rfl⟩, _⟩ := (mem_smallComponents hs).mp hD
  exact Finset.disjoint_left.mpr fun _ h h' ↦
    hne ((hostComponent_eq_of_mem hs h).symm.trans (hostComponent_eq_of_mem hs h'))

-- Because each `stepFin s hs l` is a bijection, exactly `8 * B.card` labeled arcs enter `B`.
private theorem incoming_count (B : Finset (Fin (s * s))) :
    (Finset.univ.filter fun q : Fin (s * s) × Fin 8 ↦ stepFin s hs q.2.val q.1 ∈ B).card =
      8 * B.card := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have h (l : Fin 8) : (∑ v, if stepFin s hs l.val v ∈ B then 1 else 0) = B.card := by
    rw [Equiv.sum_comp (stepFin s hs l.val) (fun v ↦ if v ∈ B then (1 : ℕ) else 0)]
    simp
  simp_rw [h]
  simp

private theorem small_crossings_le (B : Finset (Fin (s * s))) :
    ∑ C ∈ smallHostComponents s hs B, (outgoingArcs s hs C).card ≤ 8 * B.card := by
  let D := smallHostComponents s hs B
  have hd : (↑D : Set (Finset (Fin (s * s)))).PairwiseDisjoint (outgoingArcs s hs) := by
    intro C hC E hE hne
    apply Finset.disjoint_left.mpr
    intro q hq hq'
    exact Finset.disjoint_left.mp (disjoint_smallComponents hs B hC hE hne)
      (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq').2.1
  have hsub : D.biUnion (outgoingArcs s hs) ⊆
      Finset.univ.filter (fun q : Fin (s * s) × Fin 8 ↦ stepFin s hs q.2.val q.1 ∈ B) := by
    intro q hq
    obtain ⟨C, hC, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨⟨_, _, rfl⟩, _⟩ := (mem_smallComponents hs).mp hC
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, crossing_into_marked hs hq⟩
  simpa only [Finset.card_biUnion hd, incoming_count] using Finset.card_le_card hsub

/-- Total number of intact sites in half-or-smaller components is at most `32 * B.card`,
obtained by summing `cut_expansion` componentwise (the union itself may exceed half). -/
theorem smallHostSites_bound (B : Finset (Fin (s * s))) :
    ((smallHostSites s hs B).card : ℝ) ≤ 32 * (B.card : ℝ) := by
  let D := smallHostComponents s hs B
  have hc := Finset.sum_le_sum (s := D) (fun C hC ↦ cut_expansion hs C
    ((mem_smallComponents hs).mp hC).2)
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum] at hc
  have hb : ((∑ C ∈ D, (outgoingArcs s hs C).card : ℕ) : ℝ) ≤ 8 * (B.card : ℝ) := by
    exact_mod_cast small_crossings_le hs B
  rw [smallHostSites, Finset.card_biUnion (disjoint_smallComponents hs B)]
  change ((∑ C ∈ D, C.card : ℕ) : ℝ) ≤ _
  linarith

/-- Together, the marked set `B` and all half-or-smaller intact components contain at most
`33 * B.card` host sites. -/
theorem marked_union_small_bound (B : Finset (Fin (s * s))) :
    ((B ∪ smallHostSites s hs B).card : ℝ) ≤ 33 * (B.card : ℝ) := by
  have hu : ((B ∪ smallHostSites s hs B).card : ℝ) ≤ B.card + ((smallHostSites s hs B).card : ℝ) :=
    by exact_mod_cast Finset.card_union_le B (smallHostSites s hs B)
  linarith only [hu, smallHostSites_bound hs B]

-- Any vertex outside `B ∪ smallHostSites` is unmarked and belongs to a component exceeding half.
private theorem large_of_outside_small {B : Finset (Fin (s * s))} {x : Fin (s * s)}
    (hx : x ∉ B ∪ smallHostSites s hs B) :
    x ∉ B ∧ s * s < 2 * (hostComponent s hs B x).card := by
  have hn : x ∉ B := fun h ↦ hx (Finset.mem_union_left _ h)
  refine ⟨hn, lt_of_not_ge fun h ↦ hx (Finset.mem_union_right _ ?_)⟩
  exact Finset.mem_biUnion.mpr ⟨hostComponent s hs B x,
    (mem_smallComponents hs).mpr ⟨⟨x, hn, rfl⟩, h⟩, hostComponent_self hs hn⟩

-- Two components strictly larger than half the host must overlap and therefore coincide.
private theorem large_components_eq {B : Finset (Fin (s * s))} {x y : Fin (s * s)}
    (hx : s * s < 2 * (hostComponent s hs B x).card)
    (hy : s * s < 2 * (hostComponent s hs B y).card) :
    hostComponent s hs B x = hostComponent s hs B y := by
  let C := hostComponent s hs B x
  let D := hostComponent s hs B y
  have h : ¬ Disjoint C D := by
    intro hd
    have hu := Finset.card_le_univ (C ∪ D)
    rw [Finset.card_union_of_disjoint hd, Fintype.card_fin] at hu
    change s * s < 2 * C.card at hx
    change s * s < 2 * D.card at hy
    omega
  obtain ⟨v, h₁, h₂⟩ := Finset.not_disjoint_iff.mp h
  exact (hostComponent_eq_of_mem hs h₁).symm.trans (hostComponent_eq_of_mem hs h₂)

/-- Witness that `C` is a nonempty, maximal connected component of unmarked host sites outside
`B`, with internal loopless paths along active host steps. -/
structure IntactHostComponent (t : ℕ) (ht : 0 < t) (B C : Finset (Fin (t * t))) : Prop where
  /-- `C` equals the full unmarked component of some unmarked root vertex `x ∉ B`. -/
  isComponent : ∃ x ∉ B, C = hostComponent t ht B x
  /-- `C` contains at least one intact site. -/
  nonempty : C.Nonempty
  /-- Every site of `C` lies outside the marked set `B`. -/
  disjoint : Disjoint C B
  /-- Any two sites in `C` are joined by a loopless path inside `C` using active host arcs. -/
  path : ∀ x ∈ C, ∀ y ∈ C,
    Relation.ReflTransGen (fun u v ↦ u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ hostAdj t ht u v) x y

/-- Every member of an `IntactHostComponent` lies outside the marked set `B`. -/
theorem IntactHostComponent.unmarked {ht : 0 < s} {B C : Finset (Fin (s * s))}
    (h : IntactHostComponent s ht B C) {x : Fin (s * s)} (hx : x ∈ C) : x ∉ B :=
  Finset.disjoint_left.mp h.disjoint hx

/-- Giant intact component under vertex deletion: if `B.card ≤ 24 * ε * t²` and
`ε ≤ 1 / 25344`, then `Fin (t * t) \ B` contains a unique giant `IntactHostComponent` `C` with
`t² < 2 * C.card`, site deficit at most `792 * ε * t²`, and `2 ≤ C.card` whenever `4 ≤ t²`. -/
theorem giant_component_removal {t : ℕ} (ht : 0 < t) (B : Finset (Fin (t * t)))
    {ε : ℝ} (hB : (B.card : ℝ) ≤ 24 * ε * (t * t : ℝ)) (hsmall : ε ≤ 1 / 25344) :
    ∃ C : Finset (Fin (t * t)), IntactHostComponent t ht B C ∧
      ((t * t - C.card : ℕ) : ℝ) ≤ 792 * ε * (t * t : ℝ) ∧ t * t < 2 * C.card ∧
      (4 ≤ t * t → 2 ≤ C.card) := by
  let U := B ∪ smallHostSites t ht B
  have hU : (U.card : ℝ) ≤ 792 * ε * (t * t : ℝ) := by
    linarith only [marked_union_small_bound ht B, hB]
  have hV : (0 : ℝ) < t * t := by exact_mod_cast Nat.mul_pos ht ht
  have hless : (U.card : ℝ) < (t * t : ℝ) := by
    have := mul_le_mul_of_nonneg_right hsmall hV.le
    linarith
  have hu : U.card < (Finset.univ : Finset (Fin (t * t))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hless
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  obtain ⟨hxB, hxL⟩ := large_of_outside_small ht hx
  let C := hostComponent t ht B x
  have hc : C.Nonempty := ⟨x, hostComponent_self ht hxB⟩
  have hd : Disjoint C B := Finset.disjoint_left.mpr fun _ ↦ hostComponent_unmarked ht
  refine ⟨C, ⟨⟨x, hxB, rfl⟩, hc, hd, fun _ hx' _ hy' ↦ hostComponent_path ht hx' hy'⟩,
    ?_, hxL, by change t * t < 2 * C.card at hxL; omega⟩
  -- The component of each site outside `U` has size `> t² / 2`, so it coincides with `C`.
  have hsub : Cᶜ ⊆ U := by
    intro y hy
    by_contra hyU
    obtain ⟨hyB, hyL⟩ := large_of_outside_small ht hyU
    have he := large_components_eq ht hxL hyL
    apply Finset.mem_compl.mp hy
    change y ∈ hostComponent t ht B x
    rw [he]
    exact hostComponent_self ht hyB
  have := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin] at this
  exact le_trans (by exact_mod_cast this) hU

/-- Converts a host site deficit `t² - C.card ≤ 792 * ε * t²` and slot-capacity bound
`b * t² ≤ 4 * N` into the missing real-share density bounds `setDensity T ≤ 3168 * ε` and
`setDensity T ≤ 1 / 8`. -/
theorem slot_deficit {t N b : ℕ} (hN : 0 < N) (hcap : b * (t * t) ≤ 4 * N)
    (C : Finset (Fin (t * t))) {ε : ℝ} (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 25344)
    (hC : ((t * t - C.card : ℕ) : ℝ) ≤ 792 * ε * (t * t : ℝ)) (T : Finset (Fin N))
    (hT : T.card ≤ b * (t * t - C.card)) : setDensity T ≤ 3168 * ε ∧ setDensity T ≤ 1 / 8 := by
  have hc : (b : ℝ) * (t * t : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hcap
  have h₁ : (T.card : ℝ) ≤ (b : ℝ) * ↑(t * t - C.card) := by exact_mod_cast hT
  have H : setDensity T ≤ 3168 * ε := by
    apply (div_le_iff₀ (by exact_mod_cast hN : (0 : ℝ) < ↑N)).mpr
    linarith only [h₁, mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) b),
      mul_le_mul_of_nonneg_left hc hε]
  exact ⟨H, by linarith⟩

end

end CombinatorialSoundness.SwapSampler

end
