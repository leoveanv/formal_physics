/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Checks
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Host violation accounting, giant intact component, and slot-permutation symmetry

This module converts a small fraction of violated checks on the swap-sampler host into a giant
connected component `C` of intact sites, full permutation symmetry on all slots over `C`,
injective in-range slot addressing on every nonzero branch, and a linear bound on missing real
buckets.

## Role in the argument

In the NO-instance soundness proof, any candidate host state `ψ` violating fewer than a
`1 / 25344` fraction of the `12 * V` uniform checks leaves a giant intact component `C`.
Downstream:

- `SwapSampler.Host.WitnessRecovery` consumes `IntactSlot`, `intact_component_symmetry`,
  `pack_intact_slots`, `intact_addresses`, and `missingBuckets` to pack any accessible term's
  shares into a single intact readout site without altering amplitudes.
- `SwapSampler.Host.Soundness` consumes `uniformViolation`,
  `host_violatedWeight_eq_uniformViolation`, `intact_passing_component`, `intact_addresses`,
  `missingBuckets`, and `missingBuckets_card` to convert the missing-bucket deficit into a
  quantitative combinatorial energy lower bound with no reweighting loss.

## Mathematical objects and key invariants

- **Exact uniform violation accounting (`violatedOccurrences`, `uniformViolation`,
  `host_violatedWeight_eq_uniformViolation`)**: because every check in `hostOutput` carries exact
  uniform weight `1 / (12 * g.V)` (`host_weight_eq`), the ensemble `violatedWeight` equals the
  unweighted occurrence fraction `uniformViolation` identically.
- **Giant passing component (`intact_passing_component`)**: marking both endpoints of every
  violated expander-arc check and the anchor of every violated unary check yields a marked vertex
  set `B` of size at most `24 * ε * V`. Whenever `ε ≤ 1 / 25344`, `giant_component_removal`
  produces a connected intact component `C` of size at least `2`, missing at most `792 * ε * V`
  sites, on which `ψ` passes all 12 checks at every site `j ∈ C`.
- **Full intact-slot symmetry (`slotStabilizer`, `IntactSlot`, `intact_component_symmetry`)**:
  conjugating slot-`0` swaps across active host arcs (`tags 1..8`) by local cyclic slot rotations
  (`tag = 0`) produces every transposition between adjacent intact sites (`neighbor_swaps`), and
  chaining transpositions along internal paths in `C` generates every transposition on
  `IntactSlot g C` (`component_swaps`), hence the entire symmetric group on intact slots.
- **Global address injectivity and missing buckets (`pack_intact_slots`, `intact_addresses`,
  `missingBuckets`, `missingBuckets_card`)**: because `2 ≤ g.b`, any two intact slots can be
  packed into the same intact site via an intact-slot permutation; tag `9` at that site then
  forces all intact slot addresses on any nonzero branch `ψ x ≠ 0` to lie below `b * V` and be
  pairwise distinct, leaving at most `b * (V - C.card)` missing real buckets in `Fin g.N`.

## Main declarations

- `violatedOccurrences`, `uniformViolation`, `host_violatedWeight_eq_uniformViolation`:
  occurrence-level violation counting and exact equality with `violatedWeight`.
- `intact_passing_component`: extraction of a giant connected component passing all 12 tags.
- `permHostConfig_mul`, `permHostConfig_one`, `slotStabilizer`: slot-permutation action and
  amplitude stabilizer subgroup.
- `IntactSlot`, `intact_component_symmetry`: full symmetric-group invariance on intact slots.
- `pack_intact_slots`, `intact_addresses`, `missingBuckets`, `missingBuckets_card`: slot
  packing, global address injectivity, and missing real-bucket cardinality bound.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian
open scoped Matrix

noncomputable section

/-- Finset of check occurrence indices `i : Fin M` in `H` whose embedded projector fails to
annihilate `ψ` (counted by table occurrence, not deduplicated by matrix or support). -/
@[expose] def violatedOccurrences {n q k d M : ℕ} (H : ProjectorEnsemble n q k d M)
    (ψ : (Fin n → Fin q) → ℂ) : Finset (Fin M) := by
  classical
  exact Finset.univ.filter fun i ↦ embedOperator (H.layout.wires i) (H.term i).1 *ᵥ ψ ≠ 0

/-- Fraction of table occurrences in `H` violated by `ψ` under uniform occurrence sampling. -/
@[expose] def uniformViolation {n q k d M : ℕ} (H : ProjectorEnsemble n q k d M)
    (ψ : (Fin n → Fin q) → ℂ) : ℝ := ((violatedOccurrences H ψ).card : ℝ) / M

section Table

variable (g : HostShape) (hv : 0 < g.V) (hb : 2 ≤ g.b) (hd : 0 < g.d) (hL : 0 < g.L)
variable (terms : List (DataTerm g.a))

/-- Exact equality between ensemble `violatedWeight` and `uniformViolation` on `hostOutput`:
because every check carries exact uniform weight `1 / (12 * g.V)` (`host_weight_eq`), the two
violation measures are identical with no reweighting loss. -/
theorem host_violatedWeight_eq_uniformViolation (ψ : EuclideanSpace ℂ g.Config) :
    let o := hostOutput g hv hb hd hL terms
    violatedWeight o.checks ψ = uniformViolation o.checks ψ := by
  intro o
  let s := violatedOccurrences o.checks ψ
  change ∑ i ∈ s, o.checks.weight i = (s.card : ℝ) / ↑(g.V * 12)
  calc
    _ = ∑ _ ∈ s, (1 / (12 * (g.V : ℝ))) :=
      Finset.sum_congr rfl fun i _ ↦ host_weight_eq g hv hb hd hL terms i
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_comm (12 : ℝ) (g.V : ℝ)]
      ring

end Table

variable {g : HostShape}

-- Mark both endpoints of a violated expander-arc check; unary checks mark only their anchor site.
private def markedPorts (ht : 0 < g.t) (i : Fin (g.V * 12)) : Finset (Fin g.V) :=
  let (j, tag) := finProdFinEquiv.symm i
  if 0 < tag.val ∧ tag.val ≤ 8 then {j, stepFin g.t ht (tag.val - 1) j} else {j}

private theorem markedPorts_source (ht : 0 < g.t) (j : Fin g.V) (u : Fin 12) :
    j ∈ markedPorts ht (hostKey g j u) := by
  simp only [markedPorts, hostKey, Equiv.symm_apply_apply]
  split <;> simp

private theorem markedPorts_card (ht : 0 < g.t) (i : Fin (g.V * 12)) :
    (markedPorts (g := g) ht i).card ≤ 2 := by
  obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [markedPorts, Equiv.symm_apply_apply]
  split
  · exact Finset.card_le_two
  · simp

/-- Whenever `ψ` violates at most a `1 / 25344` fraction of host checks, deleting all endpoints of
violated checks leaves an `IntactHostComponent` `C` of size at least `2` with site deficit at
most `792 * ε * V` such that `ψ` passes all `12` tags at every site `j ∈ C`. -/
theorem intact_passing_component [NeZero g.V] [NeZero g.b]
    (ht : 0 < g.t) (hv : 9 ≤ g.V) (hb : 2 ≤ g.b)
    (hd : 0 < g.d) (hL : 0 < g.L) (terms : List (DataTerm g.a)) (ψ : g.Config → ℂ)
    (hsmall : uniformViolation (hostOutput g (by omega) hb hd hL terms).checks ψ ≤ 1 / 25344) :
    let ε := uniformViolation (hostOutput g (by omega) hb hd hL terms).checks ψ
    ∃ B C, IntactHostComponent g.t ht B C ∧ 2 ≤ C.card ∧
      ((g.V - C.card : ℕ) : ℝ) ≤ 792 * ε * (g.t * g.t : ℝ) ∧
      ∀ j ∈ C, ∀ u, HostPasses g terms j u ψ := by
  classical
  let hv' : 0 < g.V := by omega
  let o := hostOutput g hv' hb hd hL terms
  let s := violatedOccurrences o.checks ψ
  let B := s.biUnion (markedPorts (g := g) ht)
  let ε := uniformViolation o.checks ψ
  -- Each violated check marks at most `2` host vertices, so `B.card ≤ 2 * s.card = 24 * ε * V`.
  have hc : B.card ≤ 2 * s.card := by
    apply Finset.card_biUnion_le.trans
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s := s) (fun i _ ↦ markedPorts_card ht i)
  have he : ε * (g.t * g.t : ℝ) * 12 = s.card := by
    have hvR : (g.V : ℝ) ≠ 0 := by exact_mod_cast hv'.ne'
    change ((s.card : ℝ) / ↑(g.V * 12)) * (g.t * g.t : ℝ) * 12 = _
    rw [← Nat.cast_mul, ← show g.V = g.t * g.t from rfl, Nat.cast_mul g.V 12]
    push_cast
    field_simp
  have hB : (B.card : ℝ) ≤ 24 * ε * (g.t * g.t : ℝ) := by
    have hc' : (B.card : ℝ) ≤ 2 * s.card := by exact_mod_cast hc
    linarith only [hc', he]
  obtain ⟨C, hC, hdef, _, hcard⟩ := giant_component_removal ht B hB hsmall
  refine ⟨B, C, hC, hcard (by change 4 ≤ g.V; omega), hdef, ?_⟩
  intro j hj u
  apply (host_passes_iff g hv' hb hd hL terms j u ψ).mp
  by_contra hn
  have hi : hostKey g j u ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
  exact hC.unmarked hj (Finset.mem_biUnion.mpr ⟨_, hi, markedPorts_source ht j u⟩)

/-- `permHostConfig` respects multiplication of slot permutations as a left group action. -/
theorem permHostConfig_mul (σ τ : Equiv.Perm g.Position) (x : g.Config) :
    permHostConfig g (σ * τ) x = permHostConfig g σ (permHostConfig g τ x) := by
  apply (globalEquiv g).injective
  apply Prod.ext
  · funext i
    change globalSlots g _ i = globalSlots g _ i
    simp only [globalSlots_perm]
    rfl
  · change globalSel g _ = globalSel g _
    simp only [globalSel_perm]

/-- The identity slot permutation acts trivially on every host configuration. -/
theorem permHostConfig_one (x : g.Config) : permHostConfig g 1 x = x := by
  apply (globalEquiv g).injective
  apply Prod.ext
  · funext i
    exact globalSlots_perm g 1 x i
  · exact globalSel_perm g 1 x

/-- Subgroup of global slot permutations `Equiv.Perm g.Position` leaving the wavefunction `ψ`
pointwise invariant on all host configurations. -/
@[expose] def slotStabilizer (g : HostShape) (ψ : g.Config → ℂ) :
    Subgroup (Equiv.Perm g.Position) where
  carrier := {σ | ∀ x, ψ (permHostConfig g σ x) = ψ x}
  one_mem' := fun x ↦ congrArg ψ (permHostConfig_one x)
  mul_mem' {σ τ} hσ hτ x := by rw [permHostConfig_mul, hσ, hτ]
  inv_mem' {σ} hσ x := by
    have h := hσ (permHostConfig g σ⁻¹ x)
    rwa [← permHostConfig_mul, mul_inv_cancel, permHostConfig_one, eq_comm] at h

-- Transitivity of transpositions inside a permutation subgroup via conjugation `τ * σ * τ`.
private theorem swap_chain {α : Type} [DecidableEq α] (G : Subgroup (Equiv.Perm α)) {x y z : α}
    (hxy : Equiv.swap x y ∈ G) (hyz : Equiv.swap y z ∈ G) : Equiv.swap x z ∈ G := by
  by_cases he : x = y
  · simpa only [he] using hyz
  by_cases he' : x = z
  · rw [he', Equiv.swap_self]; exact G.one_mem
  rw [Equiv.swap_comm, ← Equiv.swap_mul_swap_mul_swap he he']
  exact G.mul_mem (G.mul_mem hyz hxy) hyz

-- Repeatedly conjugate a cross-site swap by `(siteCyclePerm g j)⁻¹` to reach any local slot `r`.
open Fin.NatCast in
private theorem slide_swap [NeZero g.b] (G : Subgroup (Equiv.Perm g.Position))
    {j z : Fin g.V} (hjz : j ≠ z) (v : Fin g.b) (hc : siteCyclePerm g j ∈ G)
    (h : Equiv.swap (j, 0) (z, v) ∈ G) (r : Fin g.b) : Equiv.swap (j, r) (z, v) ∈ G := by
  have aux (n : ℕ) : Equiv.swap (j, (n : Fin g.b)) (z, v) ∈ G := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using h
    | succ n ih =>
      let σ := (siteCyclePerm g j)⁻¹
      have hm : Equiv.swap (σ (j, (n : Fin g.b))) (σ (z, v)) ∈ G := by
        rw [Equiv.swap_apply_apply]
        exact G.mul_mem (G.mul_mem (G.inv_mem hc) ih) (G.inv_mem (G.inv_mem hc))
      simpa [σ, siteCyclePerm, Ne.symm hjz] using hm
  simpa using aux r.val

/-- Subtype of global slot positions `(site, slot)` whose site belongs to the intact component `C`.
-/
abbrev IntactSlot (g : HostShape) (C : Finset (Fin g.V)) := {p : g.Position // p.1 ∈ C}

-- Any pair of slots across an active host edge inside `C` can be transposed in `slotStabilizer`.
private theorem neighbor_swaps [NeZero g.V] [NeZero g.b] {ht : 0 < g.t}
    {terms : List (DataTerm g.a)} {ψ : g.Config → ℂ} {C : Finset (Fin g.V)}
    (pass : ∀ j ∈ C, ∀ u, HostPasses g terms j u ψ) {j z : Fin g.V}
    (hj : j ∈ C) (hz : z ∈ C) (hne : j ≠ z) (ha : hostAdj g.t ht j z) (r v : Fin g.b) :
    Equiv.swap (j, r) (z, v) ∈ slotStabilizer g ψ := by
  obtain ⟨l, rfl⟩ := ha
  have h₀ := (host_swap_kernel g ht terms j l hne ψ).mp (pass j hj _)
  have hc (i : Fin g.V) (hi : i ∈ C) : siteCyclePerm g i ∈ slotStabilizer g ψ :=
    (host_rotation_kernel g terms i ψ).mp (pass i hi _)
  apply slide_swap _ hne _ (hc j hj)
  rw [Equiv.swap_comm]
  apply slide_swap _ hne.symm _ (hc _ hz)
  rw [Equiv.swap_comm]
  exact h₀

-- Extend adjacent-site transpositions to arbitrary pairs of intact slots along paths in `C`
-- (using `2 ≤ C.card` so same-site swaps can bounce off a distinct neighbor in `C`).
private theorem component_swaps [NeZero g.V] [NeZero g.b] {ht : 0 < g.t}
    {terms : List (DataTerm g.a)} {ψ : g.Config → ℂ} {B C : Finset (Fin g.V)}
    (hC : IntactHostComponent g.t ht B C) (hc : 2 ≤ C.card)
    (pass : ∀ j ∈ C, ∀ u, HostPasses g terms j u ψ) (x y : IntactSlot g C) :
    Equiv.swap x.val y.val ∈ slotStabilizer g ψ := by
  obtain ⟨⟨j, r⟩, hj⟩ := x
  obtain ⟨⟨z, v⟩, hz⟩ := y
  obtain ⟨t, htm, htj⟩ := Finset.exists_mem_ne hc j
  obtain h | ⟨w, hw, _⟩ := (hC.path j hj t htm).cases_head
  · exact False.elim (htj h.symm)
  have same (u : Fin g.b) : Equiv.swap (j, r) (j, u) ∈ slotStabilizer g ψ :=
    swap_chain _ (neighbor_swaps pass hj hw.2.1 hw.2.2.1 hw.2.2.2 r 0)
      (neighbor_swaps pass hw.2.1 hj hw.2.2.1.symm (hostAdj_symm ht hw.2.2.2) 0 u)
  have path := hC.path j hj z hz
  change Equiv.swap (j, r) (z, v) ∈ slotStabilizer g ψ
  induction path with
  | refl => exact same v
  | tail _ he ih => exact swap_chain _ (ih he.1) (neighbor_swaps pass he.1 he.2.1 he.2.2.1
      he.2.2.2 v v)

/-- Full symmetric-group symmetry on intact slots: when `ψ` passes all checks on a connected
intact component `C` with `2 ≤ C.card`, every permutation `σ` of `IntactSlot g C` (extended by
the identity outside `C`) lies in `slotStabilizer g ψ`. -/
theorem intact_component_symmetry [NeZero g.V] [NeZero g.b] {ht : 0 < g.t}
    {terms : List (DataTerm g.a)} {ψ : g.Config → ℂ} {B C : Finset (Fin g.V)}
    (hC : IntactHostComponent g.t ht B C) (hc : 2 ≤ C.card)
    (pass : ∀ j ∈ C, ∀ u, HostPasses g terms j u ψ) (σ : Equiv.Perm (IntactSlot g C)) :
    Equiv.Perm.ofSubtype σ ∈ slotStabilizer g ψ := by
  refine Equiv.Perm.swap_induction_on (motive := fun τ ↦
    Equiv.Perm.ofSubtype τ ∈ slotStabilizer g ψ) σ ?_ ?_
  · rw [map_one]; exact (slotStabilizer g ψ).one_mem
  · intro τ x y _ ih
    rw [map_mul, Equiv.Perm.ofSubtype_swap_eq]
    exact (slotStabilizer g ψ).mul_mem (component_swaps hC hc pass x y) ih

/-- Any subset `s` of at most `g.b` intact slots can be transported simultaneously into a single
intact target site `j ∈ C` by a permutation of `IntactSlot g C`. -/
theorem pack_intact_slots {C : Finset (Fin g.V)} {j : Fin g.V} (hj : j ∈ C)
    (s : Finset (IntactSlot g C)) (hs : s.card ≤ g.b) :
    ∃ σ : Equiv.Perm (IntactSlot g C), ∀ p ∈ s, (σ p).val.1 = j := by
  let f : s ↪ Fin g.b := (Fintype.equivFin s).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hs))
  let target (p : s) : IntactSlot g C := ⟨(j, f p), hj⟩
  have ht : Function.Injective target := fun _ _ he ↦ f.injective (congrArg (·.val.2) he)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val target
    Subtype.val_injective ht
  exact ⟨σ, fun p hp ↦ congrArg (·.val.1) (hσ ⟨p, hp⟩)⟩

private theorem moved_address {C : Finset (Fin g.V)} (σ : Equiv.Perm (IntactSlot g C))
    (x : g.Config) (p : IntactSlot g C) :
    globalAddr g (permHostConfig g (Equiv.Perm.ofSubtype σ) x) (σ p).val = globalAddr g x p := by
  rw [← Equiv.Perm.ofSubtype_apply_coe σ p]
  simp only [globalAddr, globalSlots_perm, Equiv.symm_apply_apply]

/-- Global address validity and injectivity on intact slots: on any nonzero configuration `ψ x ≠ 0`
of a state passing all checks on `C`, every intact slot carries an address `< b * V` and no two
intact slots share an address. -/
theorem intact_addresses [NeZero g.V] [NeZero g.b] {ht : 0 < g.t}
    {terms : List (DataTerm g.a)} {ψ : g.Config → ℂ} {B C : Finset (Fin g.V)}
    (hC : IntactHostComponent g.t ht B C) (hc : 2 ≤ C.card) (hb : 2 ≤ g.b)
    (pass : ∀ j ∈ C, ∀ u, HostPasses g terms j u ψ) (x : g.Config) (hx : ψ x ≠ 0) :
    (∀ p : IntactSlot g C, (globalAddr g x p.val).val < g.b * g.V) ∧
      Function.Injective (fun p : IntactSlot g C ↦ globalAddr g x p.val) := by
  refine ⟨fun p ↦ ((host_address_kernel g terms _ ψ).mp (pass _ p.prop 9) x hx).2 _, ?_⟩
  -- Pack any colliding pair `(p, q)` into a single intact site `j` and invoke tag `9` there.
  intro p q he
  obtain ⟨j, hj⟩ := hC.nonempty
  change Fin g.V at j
  obtain ⟨σ, hσ⟩ := pack_intact_slots hj {p, q} (Finset.card_le_two.trans hb)
  let y := permHostConfig g (Equiv.Perm.ofSubtype σ) x
  have hy : ψ y ≠ 0 := by
    change ψ (permHostConfig g _ x) ≠ 0
    rw [show ψ (permHostConfig g _ x) = ψ x from intact_component_symmetry hC hc pass σ x]
    exact hx
  have hp := hσ p (by simp)
  have hq := hσ q (by simp)
  have he' : globalAddr g y (σ p).val = globalAddr g y (σ q).val :=
    (moved_address σ x p).trans (he.trans (moved_address σ x q).symm)
  obtain ⟨a, ha⟩ := (host_address_kernel g terms j ψ).mp (pass _ hj _) y hy
  have H := (List.nodup_map_iff_inj_on (List.nodup_finRange g.b)).mp a
  apply σ.injective
  apply Subtype.ext
  apply Prod.ext (hp.trans hq.symm)
  apply H _ (List.mem_finRange _) _ (List.mem_finRange _)
  have hpair (r : IntactSlot g C) (hr : r.val.1 = j) : (j, r.val.2) = r.val :=
    Prod.ext hr.symm rfl
  change (globalAddr g y (j, (σ p).val.2)).val = (globalAddr g y (j, (σ q).val.2)).val
  exact congrArg Fin.val ((congrArg (globalAddr g y) (hpair _ hp)).trans
    (he'.trans (congrArg (globalAddr g y) (hpair _ hq).symm)))

/-- Finset of real source-grid addresses in `Fin g.N` absent from every intact slot of `x` over
`C` (dummy addresses `≥ g.N` are excluded). -/
@[expose] def missingBuckets (g : HostShape) (C : Finset (Fin g.V)) (x : g.Config) :
    Finset (Fin g.N) := by
  classical
  exact Finset.univ.filter fun i ↦ ¬ ∃ p : IntactSlot g C, (globalAddr g x p.val).val = i.val

private theorem intact_card (C : Finset (Fin g.V)) :
    Fintype.card (IntactSlot g C) = g.b * C.card := by
  let e : IntactSlot g C ≃ C × Fin g.b :=
    ⟨fun p ↦ (⟨p.val.1, p.prop⟩, p.val.2), fun p ↦ ⟨(p.1.val, p.2), p.1.prop⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Nat.mul_comm]

/-- Because intact slot addresses inject into `Fin (g.b * g.V)` and occupy `g.b * C.card`
distinct addresses, at most `g.b * (g.V - C.card)` real buckets in `Fin g.N` can be missing. -/
theorem missingBuckets_card (C : Finset (Fin g.V)) (x : g.Config) (hN : g.N ≤ g.b * g.V)
    (valid : ∀ p : IntactSlot g C, (globalAddr g x p.val).val < g.b * g.V)
    (inj : Function.Injective (fun p : IntactSlot g C ↦ globalAddr g x p.val)) :
    (missingBuckets g C x).card ≤ g.b * (g.V - C.card) := by
  classical
  let a : IntactSlot g C ↪ Fin (g.b * g.V) :=
    ⟨fun p ↦ ⟨_, valid p⟩, fun _ _ he ↦
      inj (Fin.ext (congrArg (Fin.val (n := g.b * g.V)) he))⟩
  let T := missingBuckets g C x
  let S := Finset.univ.map a
  have hsub : T.map (Fin.castLEEmb hN) ⊆ Sᶜ := by
    intro i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    apply Finset.mem_compl.mpr
    rintro h
    obtain ⟨p, _, hp⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hr).2 ⟨p, congrArg Fin.val hp⟩
  have h := Finset.card_le_card hsub
  simpa only [S, Finset.card_map, Finset.card_compl, Fintype.card_fin, Finset.card_univ,
    intact_card, Nat.mul_sub] using h

end

end CombinatorialSoundness.SwapSampler

end
