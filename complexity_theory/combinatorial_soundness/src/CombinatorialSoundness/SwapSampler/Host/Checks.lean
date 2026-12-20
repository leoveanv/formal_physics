/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Specification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Host check indexing, uniform weights, degree bound, and kernel characterizations

This module characterizes the 12 check families of `hostOutput` — their exact uniform weight
`1 / (12 * V)`, interaction degree bound `≤ 38`, and exact nullspace conditions across all 12
tags (`0..11`).

## Role in the argument

`SwapSampler.Host.Specification` constructs the `V × 12` check table and identifies it with
`decodeSwapSampler Γ (hostSpec k n H)`. This module translates each embedded check projector into
concrete algebraic invariants on global host wavefunctions `ψ : g.Config → ℂ`. Downstream:

- `SwapSampler.Resources` consumes `host_degree_le` (`degree ≤ 38`) to certify resource bounds.
- `SwapSampler.Host.Completeness` consumes the kernel characterizations for tags `0..11` to verify
  that the encoded ground wavefunction lies in the common kernel of all `12 * V` checks.
- The soundness modules consume `host_weight_eq`, `host_passes_iff`, and the tag-by-tag kernel
  characterizations to turn small violated weight into permutation symmetry and consistent
  erasure readout on an intact giant component.

## Mathematical objects and key invariants

- **Uniform table indexing (`hostKey`, `arcTag`, `host_check_matrix`, `host_weight_eq`)**:
  indexes the `V * 12` checks by `(site, tag)` via `finProdFinEquiv`. Every check has exact
  uniform weight `1 / (12 * g.V)`.
- **Constant interaction degree (`host_degree_le`)**: each site `x` participates in at most `12`
  checks anchored at `x` plus `8` incoming expander-arc checks (`incidentKeys_card`, total `≤ 20`),
  so every 1-local or 2-local check overlaps at most `2 * 19 = 38` other checks.
- **Tag-by-tag kernel semantics (`HostPasses`)**:
  - Tag `0` (`host_rotation_kernel`): invariance under cyclic slot rotation `siteCyclePerm g j`
    at site `j`.
  - Tags `1..8` (`host_loop_zero`, `host_swap_kernel`): zero on self-loop arcs, and invariance
    under swapping slot `0` of `j` with slot `0` of `stepFin g.t ht l j` otherwise.
  - Tag `9` (`host_address_kernel`): every configuration in the support of `ψ` has `b` distinct
    address tags in `0 .. b * V - 1` at site `j`.
  - Tag `10` (`host_selector_kernel`): amplitude invariance under arbitrary updates to site `j`'s
    stationary selector (`updateSiteSelector`).
  - Tag `11` (`host_readout_kernel`): for every configuration `x` whose site-`j` control activates
    `hostAction g terms ctrl = some P`, the payload slice `w ↦ ψ (updateSitePayload g x j w)`
    lies in `ker P`.

## Main declarations

- `hostKey`, `arcTag`, `hostRowMatrix`, `host_check_matrix`, `host_weight_eq`, `host_degree_le`:
  indexed check matrices, uniform weights, and the `≤ 38` interaction degree bound.
- `replacePorts`, `replacePorts_on`, `replacePorts_off`, `replacePorts_self`,
  `embed_kernel_replace`: port-substitution helpers for embedded local operators.
- `HostPasses`, `host_passes_iff`, `updateSiteSelector`, `updateSitePayload`: embedded-kernel
  predicate and local site update operations.
- `siteCyclePerm`, `rotateSlots`, `cycle_kernel`, `swap_kernel`: slot-rotation and swap
  invariance lemmas.
- `host_rotation_kernel`, `host_loop_zero`, `host_swap_kernel`, `host_address_kernel`,
  `host_selector_kernel`, `host_readout_kernel`: complete kernel characterizations for tags `0..11`.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian
open scoped Matrix

variable (g : HostShape)

noncomputable section

/-- Pack a host site `j : Fin g.V` and tag `u : Fin 12` into its linear check index in
`Fin (g.V * 12)`. -/
@[expose] def hostKey (j : Fin g.V) (u : Fin 12) : Fin (g.V * 12) := finProdFinEquiv (j, u)

/-- Map an 8-way expander arc label `l : Fin 8` to its host check tag `l + 1 ∈ 1..8`. -/
@[expose] def arcTag (l : Fin 8) : Fin 12 := ⟨l.val + 1, by omega⟩

/-- Globally embedded `v`-site matrix corresponding to a single local `HostRow`. -/
@[expose] def hostRowMatrix {v d : ℕ} (r : HostRow v d) : QuditOperator d (Fin v) :=
  embedOperator r.2.1 r.2.2.1

section PackInterface

variable (hv : 0 < g.V) (hb : 2 ≤ g.b) (hd : 0 < g.d) (hL : 0 < g.L)
variable (terms : List (DataTerm g.a))

/-- The embedded global matrix of check `hostKey g j u` in `hostOutput` equals the embedded
matrix of table entry `hostTable g terms j u`. -/
theorem host_check_matrix [NeZero g.V] [NeZero g.b] (j : Fin g.V) (u : Fin 12) :
    let o := hostOutput g hv hb hd hL terms
    let i := hostKey g j u
    embedOperator (o.checks.layout.wires i) (o.checks.term i).1 =
      hostRowMatrix (hostTable g terms j u) := by
  change hostRowMatrix (hostTable g terms
    (finProdFinEquiv.symm (finProdFinEquiv (j, u))).1 _) = _
  simp only [hostKey, Equiv.symm_apply_apply]

/-- Every check in the `V × 12` host ensemble carries exact uniform weight `1 / (12 * g.V)`. -/
theorem host_weight_eq (i : Fin (g.V * 12)) :
    (hostOutput g hv hb hd hL terms).checks.weight i = 1 / (12 * (g.V : ℝ)) := by
  change 1 / ((g.V : ℝ) * ((12 : ℕ) : ℝ)) = 1 / (12 * (g.V : ℝ))
  push_cast
  ring

end PackInterface

-- Site support of a single `HostRow`.
private def hostSupport {v d : ℕ} (r : HostRow v d) : Finset (Fin v) := Finset.univ.map r.2.1

private theorem unary_port {v d : ℕ} (j : Fin v) (P : HostProj (Fin d)) {x : Fin v}
    (hx : x ∈ hostSupport (hostUnary j P)) : x = j := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
  rfl

-- Superset of all checks touching site `x`: the 12 checks anchored at `x` together with the
-- 8 arc-swap checks whose target is `x` (self-loops contribute at most once).
private def incidentKeys (ht : 0 < g.t) (x : Fin g.V) : Finset (Fin (g.V * 12)) :=
  Finset.univ.image (hostKey g x) ∪
    Finset.univ.image (fun l : Fin 8 ↦ hostKey g ((stepFin g.t ht l.val).symm x) (arcTag l))

private theorem incidentKeys_card (ht : 0 < g.t) (x : Fin g.V) :
    (incidentKeys g ht x).card ≤ 20 := by
  apply Finset.card_union_le .. |>.trans
  exact Nat.add_le_add
    (Finset.card_image_le.trans (show (Finset.univ : Finset (Fin 12)).card ≤ 12 by simp))
    (Finset.card_image_le.trans (show (Finset.univ : Finset (Fin 8)).card ≤ 8 by simp))

-- Every check touching site `x` belongs to `incidentKeys g ht x`.
private theorem table_ports [NeZero g.V] [NeZero g.b] (ht : 0 < g.t)
    (terms : List (DataTerm g.a)) (j : Fin g.V) (u : Fin 12) {x : Fin g.V}
    (hx : x ∈ hostSupport (hostTable g terms j u)) : hostKey g j u ∈ incidentKeys g ht x := by
  let : NeZero (g.t * g.t) := (inferInstance : NeZero g.V)
  have own (he : x = j) : hostKey g j u ∈ incidentKeys g ht x := by
    subst x
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  unfold hostTable at hx
  split at hx
  · exact own (unary_port _ _ hx)
  split at hx
  · rename_i h0 h8
    let l : Fin 8 := ⟨u.val - 1, by omega⟩
    have hu : u = arcTag l := Fin.ext (by change u.val = u.val - 1 + 1; omega)
    dsimp only at hx
    split at hx
    · exact own (unary_port _ _ hx)
    · obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hx
      fin_cases r
      · exact own rfl
      · apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        exact ⟨l, Finset.mem_univ l, congrArg₂ (hostKey g)
          (by change (stepFin g.t ht l.val).symm (Fin.ofNat g.V _) = j
              exact (stepFin g.t ht l.val).symm_apply_eq.mpr (ofNat_stepNat ht l.val j)) hu.symm⟩
  split at hx
  · exact own (unary_port _ _ hx)
  split at hx <;> exact own (unary_port _ _ hx)

/-- Constant interaction degree bound for the swap-sampler host: every check has support size
at most `2`, and each site belongs to at most `20` checks, so every check overlaps at most
`2 * 19 = 38` other checks. -/
theorem host_degree_le (hv : 0 < g.V) (hb : 2 ≤ g.b) (hd : 0 < g.d) (hL : 0 < g.L)
    (terms : List (DataTerm g.a)) : (hostOutput g hv hb hd hL terms).degree ≤ 38 := by
  classical
  let : NeZero g.V := ⟨hv.ne'⟩
  let : NeZero g.b := ⟨by omega⟩
  have ht : 0 < g.t := Nat.pos_of_mul_pos_left (show 0 < g.t * g.t from hv)
  let support (i : Fin (g.V * 12)) := hostSupport (hostTable g terms
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
  have inc (i : Fin (g.V * 12)) (x : Fin g.V) (hx : x ∈ support i) :
      i ∈ incidentKeys g ht x := by
    obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective i
    exact table_ports g ht terms j u (by simpa only [support, Equiv.symm_apply_apply] using hx)
  change Finset.univ.sup
    (fun i ↦ ((Finset.univ.erase i).filter fun l ↦ ¬Disjoint (support i) (support l)).card) ≤ 38
  apply Finset.sup_le
  intro i _
  let f (x : Fin g.V) := (incidentKeys g ht x).erase i
  apply (Finset.card_le_card (t := (support i).biUnion f) ?_).trans
  · apply Finset.card_biUnion_le.trans
    have hcard : (support i).card ≤ 2 := by
      simp only [support, hostSupport, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact Nat.le_of_lt_succ (hostTable g terms _ _).1.isLt
    calc
      _ ≤ ∑ _ ∈ support i, 19 := Finset.sum_le_sum fun x hx ↦ by
        have := incidentKeys_card g ht x
        change ((incidentKeys g ht x).erase i).card ≤ 19
        rw [Finset.card_erase_of_mem (inc i x hx)]
        omega
      _ ≤ 38 := by simp; omega
  · intro l hl
    obtain ⟨hne, hn⟩ := Finset.mem_filter.mp hl
    obtain ⟨x, hxi, hxl⟩ := Finset.not_disjoint_iff.mp hn
    exact Finset.mem_biUnion.mpr ⟨x, hxi, Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hne).1, inc l x hxl⟩⟩

/-- Replace the coordinates of configuration `x` on the ports `Set.range p` by `y`, leaving all
exterior wires outside `Set.range p` unchanged. -/
@[expose] def replacePorts {q : ℕ} {ι κ : Type} (p : ι ↪ κ) (x : κ → Fin q)
    (y : ι → Fin q) := (wireBasis p).symm (y, (wireBasis p x).2)

/-- Evaluating `replacePorts p x y` at a port `p i` yields `y i`. -/
theorem replacePorts_on {q : ℕ} {ι κ : Type} (p : ι ↪ κ) (x : κ → Fin q)
    (y : ι → Fin q) (i : ι) : replacePorts p x y (p i) = y i :=
  congrFun (congrArg Prod.fst ((wireBasis p).apply_symm_apply (y, (wireBasis p x).2))) i

/-- Evaluating `replacePorts p x y` off `Set.range p` returns the original coordinate `x i`. -/
theorem replacePorts_off {q : ℕ} {ι κ : Type} (p : ι ↪ κ) (x : κ → Fin q)
    (y : ι → Fin q) (i : κ) (hi : i ∉ Set.range p) : replacePorts p x y i = x i :=
  congrFun (congrArg Prod.snd ((wireBasis p).apply_symm_apply (y, (wireBasis p x).2))) ⟨i, hi⟩

/-- Replacing the ports of `x` with their existing values `x ∘ p` recovers `x`. -/
theorem replacePorts_self {q : ℕ} {ι κ : Type} (p : ι ↪ κ) (x : κ → Fin q) :
    replacePorts p x (x ∘ p) = x := (wireBasis p).symm_apply_apply x

/-- Slice characterization of an embedded operator kernel: `embedOperator p A *ᵥ ψ = 0` iff `A`
annihilates every port slice `y ↦ ψ (replacePorts p x y)`. -/
theorem embed_kernel_replace {q : ℕ} [NeZero q] {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (p : ι ↪ κ) (A : QuditOperator q ι) (ψ : (κ → Fin q) → ℂ) :
    embedOperator p A *ᵥ ψ = 0 ↔ ∀ x, A *ᵥ (fun y ↦ ψ (replacePorts p x y)) = 0 := by
  rw [embedOperator_kernel]
  constructor
  · exact fun h x ↦ h (wireBasis p x).2
  · intro h c
    simpa only [replacePorts, Equiv.apply_symm_apply] using h ((wireBasis p).symm (0, c))

-- Kernel of a 1-site check at site `j` in terms of `Function.update x j`.
private theorem unary_kernel {v d : ℕ} [NeZero d] (j : Fin v) (P : HostProj (Fin d))
    (ψ : (Fin v → Fin d) → ℂ) :
    hostRowMatrix (hostUnary j P) *ᵥ ψ = 0 ↔
      ∀ x, P.1 *ᵥ (fun s ↦ ψ (Function.update x j s)) = 0 := by
  let p : Fin 1 ↪ Fin v := (hostUnary j P).2.1
  let e := Equiv.funUnique (Fin 1) (Fin d)
  change embedOperator p (P.1.submatrix e e) *ᵥ ψ = 0 ↔ _
  rw [embed_kernel_replace]
  apply forall_congr' fun x ↦ ?_
  rw [pull_kernel]
  have hs (s : Fin d) : replacePorts p x (e.symm s) = Function.update x j s := by
    funext i
    by_cases hi : i = j
    · subst i; rw [Function.update_self]
      exact replacePorts_on p x (e.symm s) 0
    · rw [Function.update_of_ne hi]
      exact replacePorts_off p x _ _ (fun ⟨_, he⟩ ↦ hi he.symm)
  simp only [Function.comp_def, hs]

-- Kernel of a block-diagonal 1-site check controlled on `C` at site `j`.
private theorem unary_blocks {v d : ℕ} [NeZero d] {D C : Type} [Fintype D] [Fintype C]
    [DecidableEq C] (j : Fin v) (e : Fin d ≃ D × C) (P : C → HostProj D)
    (ψ : (Fin v → Fin d) → ℂ) :
    hostRowMatrix (hostUnary j (hostPull e (hostBlock P))) *ᵥ ψ = 0 ↔
      ∀ x, (P (e (x j)).2).1 *ᵥ
        (fun s ↦ ψ (Function.update x j (e.symm (s, (e (x j)).2)))) = 0 := by
  rw [unary_kernel]
  change (∀ x, (Matrix.blockDiagonal (fun c ↦ (P c).1)).submatrix e e *ᵥ _ = 0) ↔ _
  simp only [pull_kernel, blockDiagonal_kernel, Function.comp_apply]
  constructor
  · exact fun h x ↦ h x _
  · intro h x c
    simpa only [Function.update_self, Equiv.apply_symm_apply, Function.update_idem] using
      h (Function.update x j (e.symm ((e (x j)).1, c)))

/-- Every host shape has strictly positive local site dimension `g.dim`. -/
instance : NeZero g.dim := ⟨by
  unfold HostShape.dim HostShape.slotDim HostShape.A
  positivity⟩

/-- Global kernel predicate asserting that wavefunction `ψ` is annihilated by the embedded check
at site `j` and tag `u`. -/
@[expose] def HostPasses [NeZero g.V] [NeZero g.b] (terms : List (DataTerm g.a))
    (j : Fin g.V) (u : Fin 12) (ψ : g.Config → ℂ) : Prop :=
  hostRowMatrix (hostTable g terms j u) *ᵥ ψ = 0

/-- Identify the kernel of check `hostKey g j u` in `hostOutput` with `HostPasses g terms j u`. -/
theorem host_passes_iff [NeZero g.V] [NeZero g.b] (hv : 0 < g.V) (hb : 2 ≤ g.b)
    (hd : 0 < g.d) (hL : 0 < g.L) (terms : List (DataTerm g.a)) (j : Fin g.V) (u : Fin 12)
    (ψ : g.Config → ℂ) :
    let o := hostOutput g hv hb hd hL terms
    let i := hostKey g j u
    embedOperator (o.checks.layout.wires i) (o.checks.term i).1 *ᵥ ψ = 0 ↔
      HostPasses g terms j u ψ := by
  dsimp only
  rw [host_check_matrix g hv hb hd hL terms j u]; rfl

/-- Overwrite only site `j`'s stationary selector register with `s`, keeping all movable slots
across the entire host unchanged. -/
@[expose] def updateSiteSelector (x : g.Config) (j : Fin g.V) (s : g.Sel) : g.Config :=
  Function.update x j ((hostParts g).symm ((hostParts g (x j)).1, s))

/-- Overwrite only site `j`'s binary payload register with `w`, keeping its slot addresses, its
stationary selector, and all other sites unchanged. -/
@[expose] def updateSitePayload (x : g.Config) (j : Fin g.V) (w : g.W → Fin 2) : g.Config :=
  Function.update x j ((hostFlat g).symm (w, (hostFlat g (x j)).2))

section Tags

variable [NeZero g.V] [NeZero g.b] (terms : List (DataTerm g.a)) (j : Fin g.V)
variable (ψ : g.Config → ℂ)

/-- Tag `9` (address validity) kernel characterization: `ψ` passes tag `9` at site `j` iff every
configuration in its support has `b` pairwise distinct address tags strictly below `b * V`. -/
theorem host_address_kernel :
    HostPasses g terms j 9 ψ ↔ ∀ x, ψ x ≠ 0 →
      ((List.finRange g.b).map fun r ↦ (globalAddr g x (j, r)).val).Nodup ∧
        ∀ r : Fin g.b, (globalAddr g x (j, r)).val < g.b * g.V := by
  change hostRowMatrix (hostUnary j (hostBoolP (hostAddrBad g))) *ᵥ ψ = 0 ↔ _
  rw [unary_kernel]
  change (∀ x, Matrix.diagonal (fun s ↦ if hostAddrBad g s then (1 : ℂ) else 0) *ᵥ _ = 0) ↔ _
  simp only [diagonal_kernel, ne_eq, ite_eq_right_iff, one_ne_zero,
    imp_false, Bool.not_eq_true, Bool.not_eq_false]
  have ha (x : g.Config) : hostAddrBad g (x j) = false ↔
      ((List.finRange g.b).map fun r ↦ (globalAddr g x (j, r)).val).Nodup ∧
        ∀ r : Fin g.b, (globalAddr g x (j, r)).val < g.b * g.V := by
    unfold hostAddrBad
    simp [globalAddr, globalSlots, globalEquiv, hostFlat, hostDataEquiv]
  constructor
  · intro h x hx
    apply (ha x).mp
    cases he : hostAddrBad g (x j) with
    | false => rfl
    | true => exact False.elim (hx (by simpa using h x (x j) he))
  · intro h x s hs
    by_contra hne
    have := (ha (Function.update x j s)).mpr (h _ hne)
    simp_all

/-- Tag `10` (selector readiness) kernel characterization: `ψ` passes tag `10` at site `j` iff its
amplitude is invariant under arbitrary changes to site `j`'s stationary selector. -/
theorem host_selector_kernel :
    HostPasses g terms j 10 ψ ↔ ∀ x s, ψ (updateSiteSelector g x j s) = ψ x := by
  let e := (hostParts g).trans (Equiv.prodComm _ _)
  change hostRowMatrix (hostUnary j (hostPull e
    (hostBlock fun _ : g.Slots ↦ hostSelector g.selBits))) *ᵥ ψ = 0 ↔ _
  rw [unary_blocks]
  change (∀ x, (1 - Matrix.of (fun _ _ ↦ ((2 : ℂ) ^ g.selBits)⁻¹)) *ᵥ
    (fun s ↦ ψ (updateSiteSelector g x j s)) = 0) ↔ _
  simp only [selector_kernel]
  constructor
  · intro h x s
    obtain ⟨z, hz⟩ := h x
    have he := (hz s).trans (hz (globalSel g x j)).symm
    simpa only [updateSiteSelector, show globalSel g x j = (hostParts g (x j)).2 from rfl,
      Prod.mk.eta, Equiv.symm_apply_apply, Function.update_eq_self] using he
  · exact fun h x ↦ ⟨ψ x, h x⟩

/-- Tag `11` (erasure readout) kernel characterization: `ψ` passes tag `11` at site `j` iff for
every configuration `x` whose site-`j` control triggers an active projector `P`, the payload slice
`w ↦ ψ (updateSitePayload g x j w)` lies in `ker P`. -/
theorem host_readout_kernel :
    HostPasses g terms j 11 ψ ↔ ∀ x P, hostAction g terms (hostFlat g (x j)).2 = some P →
      P.1 *ᵥ (fun w ↦ ψ (updateSitePayload g x j w)) = 0 := by
  change hostRowMatrix (hostUnary j (hostPull (hostFlat g)
    (hostBlock fun c ↦ (hostAction g terms c).getD hostZeroP))) *ᵥ ψ = 0 ↔ _
  rw [unary_blocks]
  apply forall_congr' fun x ↦ ?_
  cases hostAction g terms (hostFlat g (x j)).2 <;> simp [hostZeroP, updateSitePayload]

end Tags

/-- Permutation of `g.Position` that cyclically shifts the `b` slots at site `j` by `-1` (so the
induced pullback on slot configurations reads slot `r + 1`) and fixes all other sites. -/
@[expose] def siteCyclePerm [NeZero g.b] (j : Fin g.V) : Equiv.Perm g.Position :=
  Equiv.prodCongrRight fun u ↦ if u = j then (Equiv.addRight (1 : Fin g.b)).symm else Equiv.refl _

/-- Cyclic slot shift by `j` on `Fin b → S`, mapping `x ↦ (fun i ↦ x (i + j))`. -/
@[expose] def rotateSlots {S : Type} {b : ℕ} [NeZero b] (j : Fin b) :
    Equiv.Perm (Fin b → S) where
  toFun x i := x (i + j)
  invFun x i := x (i - j)
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

private theorem rotate_add {S : Type} {b : ℕ} [NeZero b] (i j : Fin b) (x : Fin b → S) :
    rotateSlots i (rotateSlots j x) = rotateSlots (i + j) x := by
  funext t; exact congrArg x (add_assoc ..)

open Fin.NatCast in
/-- Kernel of `hostCycle b`: a vector on `Fin b → S` is annihilated by `hostCycle b` iff it is
invariant under the single-step cyclic shift `rotateSlots 1`. -/
theorem cycle_kernel {b : ℕ} [NeZero b] {S : Type} [Fintype S] [DecidableEq S]
    (ψ : (Fin b → S) → ℂ) : (hostCycle b).1 *ᵥ ψ = 0 ↔ ∀ x, ψ (rotateSlots 1 x) = ψ x := by
  let R (i : Fin b) := (rotateSlots (S := S) i).permMatrix ℂ
  change (1 - (b : ℝ)⁻¹ • ∑ i, R i) *ᵥ ψ = 0 ↔ _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.smul_mulVec,
    Matrix.sum_mulVec]
  have eval (x : Fin b → S) :
      ((b : ℝ)⁻¹ • ∑ i, R i *ᵥ ψ) x = (b : ℂ)⁻¹ * ∑ i, ψ (rotateSlots i x) := by
    simp [R, Matrix.permMatrix_mulVec, Complex.real_smul]
  constructor
  · intro h x
    have h₁ := congrFun h (rotateSlots 1 x)
    have h₀ := congrFun h x
    rw [eval] at h₁ h₀
    rw [h₁, h₀]
    simp only [rotate_add]
    exact congrArg ((b : ℂ)⁻¹ * ·) (Equiv.sum_comp (Equiv.addRight (1 : Fin b))
      (fun i ↦ ψ (rotateSlots i x)))
  · intro h
    have allRot (i : ℕ) (x : Fin b → S) : ψ (rotateSlots (i : Fin b) x) = ψ x := by
      induction i with
      | zero => simp [rotateSlots]
      | succ i ih =>
        rw [Nat.cast_succ, add_comm, ← rotate_add, h, ih]
    have hi (i : Fin b) (x : Fin b → S) : ψ (rotateSlots i x) = ψ x := by
      simpa using allRot i.val x
    funext x
    rw [eval]
    simp [hi, nsmul_eq_mul, Nat.cast_ne_zero.mpr (NeZero.ne b)]

/-- Kernel of `hostSwapP e he`: a vector on `D` is annihilated by `(1 - S_e) / 2` iff it is
invariant under the involutive permutation `e`. -/
theorem swap_kernel {D : Type} [Fintype D] [DecidableEq D] (e : Equiv.Perm D) (he : e * e = 1)
    (ψ : D → ℂ) : (hostSwapP e he).1 *ᵥ ψ = 0 ↔ ∀ x, ψ (e x) = ψ x := by
  change ((1 / 2 : ℝ) • (1 - e.permMatrix ℂ)) *ᵥ ψ = 0 ↔ _
  simp only [Matrix.smul_mulVec, smul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
    false_or, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.permMatrix_mulVec]
  exact ⟨fun h x ↦ (congrFun h x).symm, fun h ↦ funext fun x ↦ (h x).symm⟩

-- Lift a local permutation-invariance kernel characterization through a block-diagonal pullback.
private theorem block_invariant {B D C : Type} [Fintype B] [Fintype D] [Fintype C]
    [DecidableEq C] (e : B ≃ D × C) (P : HostProj D) (E : D → D)
    (hP : ∀ v, P.1 *ᵥ v = 0 ↔ ∀ s, v (E s) = v s) (ψ : B → ℂ) :
    (hostPull e (hostBlock fun _ : C ↦ P)).1 *ᵥ ψ = 0 ↔
      ∀ x, ψ (e.symm (E (e x).1, (e x).2)) = ψ x := by
  change (Matrix.blockDiagonal (fun _ : C ↦ P.1)).submatrix e e *ᵥ ψ = 0 ↔ _
  rw [pull_kernel, blockDiagonal_kernel]
  simp only [hP, Function.comp_apply]
  constructor
  · intro h x
    simpa using h (e x).2 (e x).1
  · intro h c d
    simpa using h (e.symm (d, c))

-- Lift a local permutation-invariance kernel characterization through `embedOperator`.
private theorem embedded_invariant {v d a : ℕ} (p : Fin a ↪ Fin v)
    (P : HostProj (Fin a → Fin d)) (E : (Fin a → Fin d) → Fin a → Fin d)
    (hP : ∀ w, P.1 *ᵥ w = 0 ↔ ∀ y, w (E y) = w y) (ψ : (Fin v → Fin d) → ℂ) :
    embedOperator p P.1 *ᵥ ψ = 0 ↔ ∀ x, ψ (replacePorts p x (E (x ∘ p))) = ψ x := by
  rw [embedOperator_kernel]
  simp only [hP]
  constructor
  · intro h x
    exact (h (wireBasis p x).2 (x ∘ p)).trans (congrArg ψ (replacePorts_self p x))
  · intro h c y
    have hh := h ((wireBasis p).symm (y, c))
    change ψ ((wireBasis p).symm
      (E (wireBasis p ((wireBasis p).symm (y, c))).1, (wireBasis p ((wireBasis p).symm (y, c))).2))
      = _ at hh
    simpa only [Equiv.apply_symm_apply] using hh

/-- Tag `0` (slot rotation) kernel characterization: `ψ` passes tag `0` at site `j` iff it is
invariant under `permHostConfig g (siteCyclePerm g j)`. -/
theorem host_rotation_kernel [NeZero g.V] [NeZero g.b] (terms : List (DataTerm g.a))
    (j : Fin g.V) (ψ : g.Config → ℂ) :
    HostPasses g terms j 0 ψ ↔ ∀ x, ψ (permHostConfig g (siteCyclePerm g j) x) = ψ x := by
  let P := hostPull (hostParts g) (hostBlock fun _ : g.Sel ↦ hostCycle g.b)
  change hostRowMatrix (hostUnary j P) *ᵥ ψ = 0 ↔ _
  rw [unary_kernel]
  have hP := block_invariant (hostParts g) (hostCycle g.b) (rotateSlots 1) cycle_kernel
  simp only [P, hP]
  let move (y : Fin g.dim) := (hostParts g).symm
    (rotateSlots 1 (hostParts g y).1, (hostParts g y).2)
  -- Applying `move` locally at site `j` agrees with `permHostConfig g (siteCyclePerm g j)`.
  have he (x : g.Config) : Function.update x j (move (x j)) =
      permHostConfig g (siteCyclePerm g j) x := by
    apply (globalEquiv g).injective
    apply Prod.ext
    · funext ⟨u, r⟩
      change globalSlots g _ (u, r) = globalSlots g _ (u, r)
      rw [globalSlots_perm]
      change (hostParts g (Function.update x j (move (x j)) u)).1 r = _
      by_cases hu : u = j
      · subst u; simp [globalSlots, globalEquiv, siteCyclePerm, move, rotateSlots]
      · simp [globalSlots, globalEquiv, siteCyclePerm, hu]
    · funext u
      change globalSel g _ u = globalSel g _ u
      rw [globalSel_perm]
      change (hostParts g (Function.update x j (move (x j)) u)).2 = (hostParts g (x u)).2
      by_cases hu : u = j <;> simp [hu, move]
  change (∀ x y, ψ (Function.update x j (move y)) = ψ (Function.update x j y)) ↔ _
  constructor
  · intro h x; simpa [← he] using h x (x j)
  · intro h x y; simpa [← he] using h (Function.update x j y)

-- Two-site swap row on distinct host vertices `j ≠ z`.
private def swapRow [NeZero g.b] {j z : Fin g.V} (hj : j ≠ z) : HostRow g.V g.dim :=
  ⟨2, Function.Embedding.twoEmbeddingEquiv.symm ⟨(j, z), hj⟩,
    hostPull (hostPair g) (hostBlock fun _ : Fin 2 → g.Sel ↦ hostSwapP _ (pairSwap_sq g))⟩

open Classical in
private theorem arc_row [NeZero g.V] [NeZero g.b] (ht : 0 < g.t) (terms : List (DataTerm g.a))
    (j : Fin g.V) (l : Fin 8) :
    hostTable g terms j (arcTag l) = if hj : j = (stepFin g.t ht l.val j : Fin g.V)
      then hostUnary j hostZeroP else swapRow g hj := by
  let : NeZero (g.t * g.t) := (inferInstance : NeZero g.V)
  have he : Fin.ofNat g.V (stepNat g.t l.val j.val) = stepFin g.t ht l.val j :=
    ofNat_stepNat ht l.val j
  unfold hostTable
  rw [dite_eq_right (show (arcTag l).val ≠ 0 from Nat.succ_ne_zero _),
    dite_eq_left (show (arcTag l).val ≤ 8 by change l.val + 1 ≤ 8; omega)]
  change (if hj : j = Fin.ofNat g.V (stepNat g.t l.val j.val) then hostUnary j hostZeroP
    else swapRow g hj) = _
  rw [he]
  split <;> rfl

/-- Self-loop expander arcs (`stepFin g.t ht l j = j`) decode to the zero matrix. -/
theorem host_loop_zero [NeZero g.V] [NeZero g.b] (ht : 0 < g.t) (terms : List (DataTerm g.a))
    (j : Fin g.V) (l : Fin 8) (hj : j = stepFin g.t ht l.val j) :
    hostRowMatrix (hostTable g terms j (arcTag l)) = 0 := by
  rw [arc_row g ht, dite_eq_left hj]
  ext x y
  change embedOperator _ (hostPull _ (hostZeroP (ι := Fin g.dim))).1 x y = 0
  simp [embedOperator_entry, hostPull, hostZeroP]

-- Replacing the pair `(j, z)` by `pairSwap` agrees globally with `Equiv.swap (j, 0) (z, 0)`.
private theorem pair_move [NeZero g.b] {j z : Fin g.V} (hj : j ≠ z) (x : g.Config) :
    let p := Function.Embedding.twoEmbeddingEquiv.symm ⟨(j, z), hj⟩
    let e := hostPair g
    let y := x ∘ p
    replacePorts p x (e.symm (pairSwap g (e y).1, (e y).2)) =
      permHostConfig g (Equiv.swap (j, 0) (z, 0)) x := by
  intro p e y
  let loc := e.symm (pairSwap g (e y).1, (e y).2)
  have hloc := e.apply_symm_apply (pairSwap g (e y).1, (e y).2)
  have hs (i : Fin 2) (r : Fin g.b) :
      (hostParts g (loc i)).1 r = (e y).1 ((Equiv.swap (0, 0) (1, 0)) (i, r)) :=
    congrFun (congrArg Prod.fst hloc) (i, r)
  have hc (i : Fin 2) : (hostParts g (loc i)).2 = (hostParts g (y i)).2 :=
    congrFun (congrArg Prod.snd hloc) i
  have off (u : Fin g.V) (hu : u ≠ j) (hz : u ≠ z) : replacePorts p x loc u = x u := by
    apply replacePorts_off
    rintro ⟨i, hi⟩
    fin_cases i
    · exact hu hi.symm
    · exact hz hi.symm
  have hj' : replacePorts p x loc j = loc 0 := replacePorts_on p x loc 0
  have hz' : replacePorts p x loc z = loc 1 := replacePorts_on p x loc 1
  apply (globalEquiv g).injective
  apply Prod.ext
  · funext ⟨u, r⟩
    change globalSlots g _ (u, r) = globalSlots g _ (u, r)
    rw [globalSlots_perm, Equiv.symm_swap]
    change (hostParts g (replacePorts p x loc u)).1 r = _
    by_cases h₁ : u = j
    · subst u; rw [hj', hs]
      by_cases hr : r = 0 <;> simp [Equiv.swap_apply_def, hr, hj, e, y, p,
        hostPair, globalSlots, globalEquiv] <;> rfl
    by_cases h₂ : u = z
    · subst u; rw [hz', hs]
      by_cases hr : r = 0 <;> simp [Equiv.swap_apply_def, hr, hj.symm, e, y, p,
        hostPair, globalSlots, globalEquiv] <;> rfl
    rw [off u h₁ h₂, Equiv.swap_apply_of_ne_of_ne (by simp [h₁]) (by simp [h₂])]
    rfl
  · funext u
    change globalSel g _ u = globalSel g _ u
    rw [globalSel_perm]
    change (hostParts g (replacePorts p x loc u)).2 = (hostParts g (x u)).2
    by_cases h₁ : u = j
    · subst u; exact (congrArg (fun s ↦ (hostParts g s).2) hj').trans (hc 0)
    by_cases h₂ : u = z
    · subst u; exact (congrArg (fun s ↦ (hostParts g s).2) hz').trans (hc 1)
    rw [off u h₁ h₂]

/-- Tags `1..8` (non-loop expander arc swaps) kernel characterization: when
`j ≠ stepFin g.t ht l j`, `ψ` passes tag `arcTag l` at site `j` iff it is invariant under swapping
slot `0` of site `j` with slot `0` of `stepFin g.t ht l j`. -/
theorem host_swap_kernel [NeZero g.V] [NeZero g.b] (ht : 0 < g.t) (terms : List (DataTerm g.a))
    (j : Fin g.V) (l : Fin 8) (hj : j ≠ stepFin g.t ht l.val j) (ψ : g.Config → ℂ) :
    HostPasses g terms j (arcTag l) ψ ↔
      ∀ x, ψ (permHostConfig g (Equiv.swap (j, 0) (stepFin g.t ht l.val j, 0)) x) = ψ x := by
  unfold HostPasses
  rw [arc_row g ht, dite_eq_right hj]
  let e := hostPair g
  let E (y : Fin 2 → Fin g.dim) := e.symm (pairSwap g (e y).1, (e y).2)
  let P := hostPull e (hostBlock fun _ : Fin 2 → g.Sel ↦ hostSwapP _ (pairSwap_sq g))
  let p := Function.Embedding.twoEmbeddingEquiv.symm ⟨(_, _), hj⟩
  have hP := block_invariant e (hostSwapP _ (pairSwap_sq g)) (pairSwap g)
    (swap_kernel _ (pairSwap_sq g))
  change embedOperator p P.1 *ᵥ ψ = 0 ↔ _
  rw [embedded_invariant p P E hP]
  exact forall_congr' fun x ↦ by rw [show replacePorts p x (E (x ∘ p)) = _ from pair_move g hj x]

end

end CombinatorialSoundness.SwapSampler

end
