/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Component
public import CombinatorialSoundness.SwapSampler.Fallback
public import CombinatorialSoundness.SwapSampler.ShareCode.ErasureReadout
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Swap-sampler host specification, coordinate maps, and canonical decoding

This module defines the geometric parameters, compact numeric blocks, register coordinate
equivalences, local check table, and canonical decoded output of the full swap-sampler host
(`mode = 0`), and proves that `decodeSwapSampler` decodes `hostSpec k n H` to `decodedHost H`.

## Role in the argument

When an input `InputHamiltonianSpec Γ k din n` has no scalar-one term, at least one nonempty term
(`0 < J`), and padded active-wire grid `N = ⌈√a⌉² > 4 * b`, the reduction emits the compact
specification `hostSpec k n H`. Downstream modules (`SwapSampler.Host.Checks`,
`SwapSampler.Resources`, `SwapSampler.Host.Completeness`, and the soundness modules) analyze the
exact 2-local ensemble `hostOutput` identified here rather than unfolding `decodeSwapSampler`
repeatedly.

## Mathematical objects and key invariants

- **Host geometry (`HostShape`, `hostShape`, `host_packing`, `host_geometry`)**: packs `N = side²`
  padded logical sources into `b = max 2 (k * swapL n)` movable slots per vertex on a `t × t`
  affine-square expander grid (`V = t²`), where `t = ceilRoot ((N + b - 1) / b)`. Whenever
  `4 * b < N`, ceiling-square packing satisfies `3 ≤ t`, `9 ≤ V`, `N ≤ b * V ≤ 4 * N`, and
  `V ≤ 10 * n`.
- **Compact numeric tables (`hostWalkRows`, `hostArcRows`, `hostCheckRows`, `hostSpec`)**:
  the header, active wires and reindexed terms are followed by field data, walk rows
  `[src, w, walkNat side p src w]`, eight labeled arcs and twelve check descriptors per site.
  The field data include the degree, modulus and evaluation points. No dense matrices are sent.
- **Site coordinates and slot permutations (`hostParts`, `hostSlotSplit`, `hostFlat`, `globalEquiv`,
  `permHostConfig`)**: decomposes each site qudit of dimension
  `2^selBits * ((2^d)^L * 2^addrBits)^b` into `b` movable slots (each carrying `L` binary-field
  symbols of width `d` plus an address tag) and a stationary selector register (`nIdx` term-index
  bits plus `k * L` erasure-mask bits). `permHostConfig σ` permutes whole slots across
  `Fin V × Fin b` while leaving selectors fixed.
- **Uniform 12-tag check table (`hostPack`, `hostTable`, `hostOutput`)**: each vertex anchors a
  cyclic slot shift (tag `0`), eight arc checks (tags `1..8`, slot-`0` swaps except for zero
  projectors on loops), address validity (tag `9`), selector readiness (tag `10`) and erasure
  readout (tag `11`). Flattening this `V × 12` table gives each check weight `1 / (12 * V)`,
  including repeated edges and loops.
- **Exact decoder identification (`decodeSwapSampler_host_eq`, `decodedHost`,
  `decodeSwapSampler_host`)**: establishes definitional agreement between `hostOutput` and the
  internal `host` builder of `decodeSwapSampler`.

## Main declarations

- `hostModulus`, `leastModulus_host`: deterministic irreducible binary modulus for `GF(2^d)`.
- `HostShape`, `hostShape`, `hostWalkRows`, `hostArcRows`, `hostCheckRows`, `hostSpec`:
  host parameters and compact mode-0 specification builder.
- `host_packing`, `host_geometry`: grid size, slot capacity, and `V ≤ 10 * n` bounds.
- `hostParts`, `hostSlotSplit`, `hostDataEquiv`, `hostFlat`, `globalEquiv`, `globalSlots`,
  `globalSel`, `globalAddr`, `globalPayload`, `permHostConfig`: site and global coordinate maps.
- `HostProj`, `hostZeroP`..`hostSwapP`, `HostRow`, `hostUnary`, `hostPack`, `hostAddrBad`..
  `hostAction`, `hostPair`, `pairSwap`, `hostTable`, `hostOutput`: check-table combinators and
  decoded host ensemble.
- `decodeSwapSampler_host_eq`, `decodedHost`, `decodeSwapSampler_host`: canonical decoding theorem.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity
open scoped Matrix

/-- Deterministically chosen irreducible binary polynomial of degree `swapD n`, represented as a
little-endian natural-number bit mask. -/
@[expose] def hostModulus (n : ℕ) : ℕ := (leastModulus (swapD n)).getD 0

/-- `leastModulus (swapD n)` always succeeds and returns `hostModulus n`. -/
theorem leastModulus_host (n : ℕ) : leastModulus (swapD n) = some (hostModulus n) := by
  obtain ⟨m, hm, _⟩ := exists_leastModulus (swapD n) (Nat.succ_pos _)
  simp [hostModulus, hm]

/-- Integer parameters of a swap-sampler host. Field descriptions below refer to the canonical
host branch; the record itself does not impose the bounds or equations proved for `hostShape`. -/
structure HostShape where
  /-- Number of active input qubits (`a > 0`). -/
  a : ℕ
  /-- Number of retained nonempty-arity input terms (`J > 0`). -/
  J : ℕ
  /-- Maximum locality bound `k` of the input Hamiltonian. -/
  k : ℕ
  /-- Walk length parameter `p = swapP n`. -/
  p : ℕ
  /-- Side length `⌈√a⌉` of the padded source grid. -/
  side : ℕ
  /-- Side length `⌈√⌈N / b⌉⌉` of the host expander grid. -/
  t : ℕ
  /-- Number of movable slots per host site (`b ≥ 2`). -/
  b : ℕ
  /-- Degree `4 * p + 1` of the binary extension field `GF(2^d)`. -/
  d : ℕ
  /-- Number of walk words / share lanes `L = 16^p`. -/
  L : ℕ
  /-- Little-endian bit mask of the irreducible degree-`d` binary modulus. -/
  modulus : ℕ

namespace HostShape

variable (g : HostShape)

/-- Padded source-grid cardinality `N = side²`. -/
@[expose] def N := g.side * g.side

/-- Number of host sites `V = t²` on the degree-8 affine-square expander. -/
@[expose] def V := g.t * g.t

/-- Bit width `⌈log₂(b * V)⌉` of the per-slot address tag register. -/
@[expose] def addrBits := ceilLog (g.b * g.V)

/-- Capacity `2^addrBits` of one slot's address tag alphabet. -/
@[expose] def A := 2 ^ g.addrBits

/-- Bit width `⌈log₂ J⌉` of the term-index prefix inside a site selector. -/
@[expose] def nIdx := ceilLog g.J

/-- Total selector bit width `nIdx + k * L` (term index plus `k` erasure masks of length `L`). -/
@[expose] def selBits := g.nIdx + g.k * g.L

/-- Local Hilbert-space dimension `(2^d)^L * A` of a single movable slot. -/
@[expose] def slotDim := (2 ^ g.d) ^ g.L * g.A

/-- Total local qudit dimension `2^selBits * slotDim^b` of one host site. -/
@[expose] def dim := 2 ^ g.selBits * g.slotDim ^ g.b

/-- Configuration of all `b` movable slots residing at a single host site. -/
abbrev Slots := Fin g.b → Fin g.slotDim

/-- Computational basis of the stationary selector register at a single host site. -/
abbrev Sel := Fin (2 ^ g.selBits)

/-- Wire index `(slot, lane, bit)` addressing one binary payload qubit within a single site. -/
abbrev W := Fin g.b × (Fin g.L × Fin g.d)

/-- Classical control data at one site: the `b` slot address tags and the stationary selector. -/
abbrev Control := (Fin g.b → Fin g.A) × g.Sel

/-- Global computational basis configuration assigning a local basis state to each of the `V`
host sites. -/
abbrev Config := Fin g.V → Fin g.dim

/-- Global slot position `(site, slotIndex)` ranging over all `V * b` physical slots. -/
abbrev Position := Fin g.V × Fin g.b

end HostShape

variable {Γ : LocalLiteralLanguage} {k din n : ℕ}

/-- Derive the canonical `HostShape` of an input specification `H` on `n` qubits of locality `k`. -/
@[expose] def hostShape (k n : ℕ) (H : InputHamiltonianSpec Γ k din n) : HostShape :=
  let a := (activeWires H).length
  let side := ceilRoot a
  let b := max 2 (k * swapL n)
  ⟨a, (nonemptyIndices H).length, k, swapP n, side, ceilRoot ((side * side + b - 1) / b),
    b, swapD n, swapL n, hostModulus n⟩

/-- Compact 3-column walk table enumerating `[src, w, walkNat side p src w]` across all padded
sources `src < N` and walk words `w < L`. -/
@[expose] def hostWalkRows (g : HostShape) : List (List ℕ) :=
  (List.range g.N).flatMap fun src ↦
    (List.range g.L).map fun w ↦ [src, w, walkNat g.side g.p src w]

/-- Compact arc table enumerating `[j, l, stepNat t l j]` for every site `j < V` and expander
direction `l < 8`. -/
@[expose] def hostArcRows (g : HostShape) : List (List ℕ) :=
  (List.range g.V).flatMap fun j ↦ (List.range 8).map fun l ↦ [j, l, stepNat g.t l j]

/-- Compact check-descriptor table listing the 12 checks anchored at each host site `j < V`:
rotation (`0`), eight expander-arc swaps (`1`), address validity (`2`), selector readiness (`3`),
and erasure readout (`4`). -/
@[expose] def hostCheckRows (g : HostShape) : List (List ℕ) :=
  (List.range g.V).flatMap fun j ↦ [[0, j]] ++
    ((List.range 8).map fun l ↦ [1, j, l, stepNat g.t l j]) ++ [[2, j], [3, j], [4, j]]

/-- Canonical compact host specification (`mode = 0`) emitted for `H` in the large-grid regime.
Only compact numeric metadata, active wire ids, reindexed literal rows, field modulus, walks,
expander arcs, and check descriptors are recorded. -/
@[expose] def hostSpec (k n : ℕ) (H : InputHamiltonianSpec Γ k din n) : HamiltonianSpec :=
  let g := hostShape k n H
  ⟨0, [[[n, k, g.a, g.J, g.p]], (activeWires H).map (fun x ↦ [x]), reindexedRows H,
    [g.d :: g.modulus :: List.range' 1 g.L], hostWalkRows g, hostArcRows g, hostCheckRows g]⟩

/-- Ceiling-square packing bounds: when `2 ≤ b` and `4 * b < N`, choosing
`t = ceilRoot ((N + b - 1) / b)` guarantees `3 ≤ t`, `9 ≤ t²`, and `N ≤ b * t² ≤ 4 * N`. -/
theorem host_packing {N b : ℕ} (hb : 2 ≤ b) (hN : 4 * b < N) :
    let t := ceilRoot ((N + b - 1) / b)
    3 ≤ t ∧ 9 ≤ t * t ∧ N ≤ b * (t * t) ∧ b * (t * t) ≤ 4 * N := by
  let c := (N + b - 1) / b
  let t := ceilRoot c
  have hb' : 0 < b := by omega
  have hc : 5 ≤ c := (Nat.le_div_iff_mul_le hb').mpr (by omega)
  have hcN : N ≤ c * b := by
    have := (Nat.div_le_iff_le_mul hb').mp (le_refl c)
    omega
  have ht := le_ceilRoot_sq c
  change c ≤ t ^ 2 at ht
  have ht3 : 3 ≤ t := by
    by_contra! h
    have := Nat.mul_self_le_mul_self (show t ≤ 2 by omega)
    rw [sq] at ht
    omega
  -- Strict lower endpoint of `ceilRoot`: `(t - 1)² < c`, so `(t - 1)² * b < N`.
  have hprev : (t - 1) * (t - 1) < c := by
    have hs := Nat.sqrt_le c
    have hp := Nat.sqrt_pos.mpr (show 0 < c by omega)
    dsimp [t, ceilRoot]
    split
    · rename_i he
      have hh : c.sqrt = c.sqrt - 1 + 1 := by omega
      nlinarith only [he, hh, Nat.sub_add_cancel (show 1 ≤ c.sqrt by omega)]
    · simpa only [Nat.add_sub_cancel] using lt_of_le_of_ne hs (by assumption)
  have hfloor := (Nat.lt_div_iff_mul_lt hb').mp hprev
  have hprevN : (t - 1) * (t - 1) * b < N := by omega
  have hdouble : t ≤ 2 * (t - 1) := by omega
  have hquad := Nat.mul_self_le_mul_self hdouble
  refine ⟨ht3, Nat.mul_self_le_mul_self ht3, ?_, ?_⟩
  · rw [Nat.mul_comm b]
    exact hcN.trans (Nat.mul_le_mul_right _ (by simpa only [sq] using ht))
  · calc
      b * (t * t) ≤ b * (2 * (t - 1) * (2 * (t - 1))) := Nat.mul_le_mul_left b hquad
      _ = 4 * ((t - 1) * (t - 1) * b) := by ring
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hprevN.le

/-- Host geometry bounds in the large-grid regime (`4 * b < ⌈√a⌉²`): the expander grid satisfies
`3 ≤ t`, `9 ≤ V`, `N ≤ b * V ≤ 4 * N`, and total site count `V ≤ 10 * n`. -/
theorem host_geometry (H : InputHamiltonianSpec Γ k din n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) :
    let g := hostShape k n H
    3 ≤ g.t ∧ 9 ≤ g.V ∧ g.N ≤ g.b * g.V ∧ g.b * g.V ≤ 4 * g.N ∧ g.V ≤ 10 * n := by
  let g := hostShape k n H
  have hb : 2 ≤ g.b := le_max_left ..
  have hN' : 4 * g.b < g.N := by simpa only [g, hostShape, HostShape.N, sq] using hN
  obtain ⟨ht, hv, hlo, hhi⟩ := host_packing hb hN'
  refine ⟨ht, hv, hlo, hhi, ?_⟩
  -- Since `b ≥ 2` and `N ≤ 4 * a ≤ 4 * n`, `2 * V ≤ b * V ≤ 4 * N ≤ 16 * n`, giving `V ≤ 10 * n`.
  have hpad : g.N ≤ 4 * (activeWires H).length := by
    simpa only [g, hostShape, HostShape.N, sq] using ceilRoot_sq_le _ (activeWires_pos H hJ)
  have hmul := Nat.mul_le_mul_right g.V hb
  have hn := activeWires_le_n H
  change g.V ≤ 10 * n
  change g.b * g.V ≤ 4 * g.N at hhi
  omega

variable (g : HostShape)

/-- Decompose a site basis state into its `b` movable slots and its stationary selector. -/
@[expose] def hostParts : Fin g.dim ≃ g.Slots × g.Sel := finProdFinEquiv.symm.trans
  (((Equiv.refl _).prodCongr finFunctionFinEquiv.symm).trans (Equiv.prodComm _ _))

/-- Decompose a single slot basis state into its `L × d` binary-field payload bits and its
address tag in `Fin g.A`. -/
@[expose] def hostSlotSplit : Fin g.slotDim ≃ (Fin g.L → Fin g.d → Fin 2) × Fin g.A :=
  finProdFinEquiv.symm.trans ((finFunctionFinEquiv.symm.trans
    (Equiv.piCongrRight fun _ ↦ finFunctionFinEquiv.symm)).prodCongr (Equiv.refl _))

/-- Flatten the nested `(slot, lane, bit)` payload register of one site into a function on `g.W`. -/
@[expose] def hostDataEquiv : (Fin g.b → Fin g.L → Fin g.d → Fin 2) ≃ (g.W → Fin 2) :=
  (Equiv.piCongrRight fun _ ↦ (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm

/-- Decompose a site basis state into its flattened binary payload register `g.W → Fin 2` and its
classical control record `g.Control` (slot addresses and stationary selector). -/
@[expose] def hostFlat : Fin g.dim ≃ (g.W → Fin 2) × g.Control :=
  let slots := (Equiv.piCongrRight fun _ ↦ hostSlotSplit g).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)
  let bits := slots.trans ((hostDataEquiv g).prodCongr (Equiv.refl _))
  (hostParts g).trans ((bits.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- Decompose a global host configuration into all `V * b` movable slot states and all `V`
stationary site selectors. -/
@[expose] def globalEquiv : g.Config ≃ (g.Position → Fin g.slotDim) × (Fin g.V → g.Sel) :=
  ((Equiv.piCongrRight fun _ ↦ hostParts g).trans (Equiv.arrowProdEquivProdArrow _ _ _)).trans
    ((Equiv.curry _ _ _).symm.prodCongr (Equiv.refl _))

/-- Extract the global table of all `V * b` movable slot states from a host configuration. -/
@[expose] def globalSlots (x : g.Config) := (globalEquiv g x).1

/-- Extract the stationary site selectors from a global host configuration. -/
@[expose] def globalSel (x : g.Config) := (globalEquiv g x).2

/-- Extract the address tag stored at slot position `i` of a global host configuration. -/
@[expose] def globalAddr (x : g.Config) (i : g.Position) := (hostSlotSplit g (globalSlots g x i)).2

/-- Extract the `L × d` binary-field payload stored at slot position `i` of a global host
configuration. -/
@[expose] def globalPayload (x : g.Config) (i : g.Position) :=
  (hostSlotSplit g (globalSlots g x i)).1

/-- Permute entire movable slots (addresses and payloads together) across `g.Position` by `σ`,
keeping every site's stationary selector fixed. -/
@[expose] def permHostConfig (σ : Equiv.Perm g.Position) : Equiv.Perm g.Config :=
  (globalEquiv g).trans (((σ.arrowCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).trans
    (globalEquiv g).symm)

/-- Applying `permHostConfig g σ` pulls back `globalSlots` along `σ.symm`. -/
@[simp] theorem globalSlots_perm (σ : Equiv.Perm g.Position) (x : g.Config) (i : g.Position) :
    globalSlots g (permHostConfig g σ x) i = globalSlots g x (σ.symm i) := by
  simp [globalSlots, permHostConfig]

/-- Applying `permHostConfig g σ` leaves all site selectors invariant. -/
@[simp] theorem globalSel_perm (σ : Equiv.Perm g.Position) (x : g.Config) :
    globalSel g (permHostConfig g σ x) = globalSel g x := by simp [globalSel, permHostConfig]

noncomputable section

/-- Orthogonal projector on the finite computational basis `ι`, mirroring the internal `Proj` type
of `decodeSwapSampler`. -/
abbrev HostProj (ι : Type) [Fintype ι] := {P : Matrix ι ι ℂ // IsOrthogonalProjector P}

/-- Zero orthogonal projector on `ι`. -/
@[expose] def hostZeroP {ι : Type} [Fintype ι] : HostProj ι :=
  ⟨0, Matrix.isHermitian_zero, mul_zero _⟩

/-- Conjugate an orthogonal projector `P` by a basis equivalence `e : ι ≃ κ`. -/
@[expose] def hostPull {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (P : HostProj κ) :
    HostProj ι :=
  ⟨P.1.submatrix e e, P.2.1.submatrix e, by rw [Matrix.submatrix_mul_equiv, P.2.2]⟩

/-- Orthogonal complement `1 - P` of an orthogonal projector `P`. -/
@[expose] def hostCompl {ι : Type} [Fintype ι] [DecidableEq ι] (P : HostProj ι) : HostProj ι :=
  ⟨1 - P.1, Matrix.isHermitian_one.sub P.2.1, by
    simp only [sub_mul, mul_sub, one_mul, mul_one, P.2.2, sub_self, sub_zero]⟩

/-- Block-diagonal controlled orthogonal projector indexed by classical control value `c : C`. -/
@[expose] def hostBlock {D C : Type} [Fintype D] [Fintype C] [DecidableEq C]
    (P : C → HostProj D) : HostProj (D × C) :=
  ⟨Matrix.blockDiagonal (fun c ↦ (P c).1), by
      change (Matrix.blockDiagonal _).conjTranspose = _
      simp only [Matrix.blockDiagonal_conjTranspose, (P _).2.1.eq],
    by rw [← Matrix.blockDiagonal_mul]; simp only [(P _).2.2]⟩

/-- Diagonal orthogonal projector rejecting basis states `x` with `bad x = true`. -/
@[expose] def hostBoolP {ι : Type} [Fintype ι] [DecidableEq ι] (bad : ι → Bool) :
    HostProj ι := by
  let d := fun x ↦ if bad x then (1 : ℂ) else 0
  refine ⟨Matrix.diagonal d, Matrix.isHermitian_diagonal_iff.mpr fun x ↦ ?_, ?_⟩
  · by_cases h : bad x <;> simp [d, h, isSelfAdjoint_iff]
  · rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    by_cases h : bad x <;> simp [d, h]

/-- Orthogonal projector `1 - |+⟩⟨+|` rejecting states orthogonal to the uniform superposition on
`s` selector bits. -/
@[expose] def hostSelector (s : Nat) : HostProj (Fin (2^s)) := by
  let c := ((2 : ℂ)^s)⁻¹
  let U : Matrix (Fin (2^s)) (Fin (2^s)) ℂ := fun _ _ ↦ c
  apply hostCompl
  refine ⟨U, ?_, ?_⟩
  · ext i j
    change star c = c
    simp [c]
  · ext i j
    change (∑ _ : Fin (2^s), c * c) = c
    simp [c, nsmul_eq_mul]

/-- Orthogonal projector onto the subspace orthogonal to cyclic-shift-invariant states across `b`
slots with alphabet `S`. -/
@[expose] def hostCycle {S : Type} [Fintype S] [DecidableEq S] (b : Nat) [NeZero b] :
    HostProj (Fin b → S) := by
  let rot (j : Fin b) : Equiv.Perm (Fin b → S) :=
    { toFun := fun x i ↦ x (i + j), invFun := fun x i ↦ x (i - j)
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp }
  let R (j : Fin b) := (rot j).permMatrix ℂ
  have hi (j : Fin b) : (R j).conjTranspose = R (-j) := by
    rw [show (R j).conjTranspose = ((rot j)⁻¹).permMatrix ℂ from
      Matrix.conjTranspose_permMatrix _]
    congr 1
    ext x i
    change x (i - j) = x (i + -j)
    rw [sub_eq_add_neg]
  have hm (i j : Fin b) : R i * R j = R (i + j) := by
    change (rot i).permMatrix ℂ * (rot j).permMatrix ℂ = _
    rw [← Matrix.permMatrix_mul]
    congr 1
    ext x t
    change x (t + j + i) = x (t + (i + j))
    rw [add_right_comm, add_assoc]
  let T := ∑ i, R i
  have hT : T.IsHermitian := by
    change (∑ i, R i).conjTranspose = _
    rw [Matrix.conjTranspose_sum]
    simp only [hi]
    exact Equiv.sum_comp (Equiv.neg (Fin b)) R
  have hM : T * T = (b : ℂ) • T := by
    change (∑ i, R i) * (∑ j, R j) = _
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, hm]
    have h (i : Fin b) : ∑ j, R (i + j) = T := Equiv.sum_comp (Equiv.addLeft i) R
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    exact (Nat.cast_smul_eq_nsmul ℂ b T).symm
  have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  apply hostCompl
  refine ⟨(b : ℝ)⁻¹ • T, hT.smul (IsSelfAdjoint.all _), ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, hM]
  ext x y
  simp [Matrix.smul_apply, Complex.real_smul, hb]

/-- Antisymmetric orthogonal projector `(1 - S) / 2` enforcing invariance under an involutive basis
permutation `e` (`e * e = 1`). -/
@[expose] def hostSwapP {ι : Type} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι)
    (h : e * e = 1) : HostProj ι := by
  let S := e.permMatrix ℂ
  have hi : e⁻¹ = e := inv_eq_of_mul_eq_one_right h
  have hS : S.IsHermitian := by change (e.permMatrix ℂ).conjTranspose = _; simp [hi, S]
  have h2 : S * S = 1 := by simp [S, ← Matrix.permMatrix_mul, h]
  refine ⟨(1/2 : ℝ) • (1-S), (Matrix.isHermitian_one.sub hS).smul (IsSelfAdjoint.all _), ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, one_mul, mul_sub, mul_one, h2,
    smul_smul, show 1 - S - (S - 1) = (1-S)+(1-S) by abel, ← two_smul ℝ, smul_smul]
  norm_num

/-- One local check entry in a `v`-site, `d`-dimensional 2-local host table: arity `a ≤ 2`,
site embedding `Fin a ↪ Fin v`, and local orthogonal projector on `a` qudits. -/
abbrev HostRow (v d : Nat) := (a : Fin 3) × (Fin a.val ↪ Fin v) × HostProj (Fin a.val → Fin d)

/-- Package a 1-site orthogonal projector `P` on site `j` as a `HostRow`. -/
@[expose] def hostUnary {v d : Nat} (j : Fin v) (P : HostProj (Fin d)) : HostRow v d :=
  ⟨1, ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) ..⟩,
    hostPull (Equiv.funUnique (Fin 1) _) P⟩

/-- Flatten a `v × cols` vertex-indexed table of local checks into a `DecodedHamiltonian` assigning
exact uniform weight `1 / (v * cols)` to every check, matching `pack` inside `decodeSwapSampler`
definitionally. -/
@[expose] def hostPack (v d cols : Nat) (hv : 0 < v) (hd : 2 ≤ d) (hc : 0 < cols)
    (table : Fin v → Fin cols → HostRow v d) : DecodedHamiltonian := by
  let e : Fin (v * cols) ≃ Fin v × Fin cols := finProdFinEquiv.symm
  let row := fun i ↦ table (e i).1 (e i).2
  let wires := fun i ↦ (row i).2.1
  let overlap := fun i ↦ ((Finset.univ.erase i).filter fun j ↦
    ¬ Disjoint (Finset.univ.map (wires i)) (Finset.univ.map (wires j))).card
  let degree := Finset.univ.sup overlap
  let layout : LocalLayout v (v * cols) degree (fun i ↦ (row i).1.val) :=
    ⟨wires, fun i ↦ Finset.le_sup (f := overlap) (Finset.mem_univ i)⟩
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hc' : (cols : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  let checks : ProjectorEnsemble v d 2 degree (v * cols) :=
    { dim_ge_two := hd, arity := fun i ↦ (row i).1, layout := layout
      term := fun i ↦ (row i).2.2, weight := fun _ ↦ 1 / ((v : ℝ) * (cols : ℝ))
      weight_nonneg := fun _ ↦ by positivity
      weight_sum := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul]
        exact mul_one_div_cancel (mul_ne_zero hv' hc') }
  exact ⟨v, d, degree, v * cols, checks⟩

/-- Address-rejection predicate at a single host site: returns `true` iff two local slots carry
duplicate address tags or any slot carries an address `≥ b * V`. -/
@[expose] def hostAddrBad (x : Fin g.dim) : Bool :=
  let ids := (List.finRange g.b).map fun j ↦ ((hostFlat g x).2.1 j).val
  !(decide ids.Nodup) || ids.any (fun z ↦ g.b * g.V ≤ z)

/-- Kept lane indices selected by the `i`-th erasure mask inside selector value `sel`. -/
@[expose] def hostKept (sel i : ℕ) : List (Fin g.L) :=
  (List.finRange g.L).filter fun w ↦ sel.testBit (g.nIdx + i * g.L + w.val)

/-- Locate the unique local slot `j` at a site whose address `< N` unwalks along word `w` to
active qubit `q`, returning `(j, w)` if unique and `none` otherwise. -/
@[expose] def hostFetch (addr : Fin g.b → Fin g.A) (q : Fin g.a) (w : Fin g.L) :
    Option (Fin g.b × Fin g.L) := do
  let [j] := (List.finRange g.b).filter (fun j ↦ (addr j).val < g.N &&
    unwalkNat g.side g.p (addr j).val w.val == q.val) | none
  return (j, w)

/-- Flatten the supplied `(slot, lane)` pairs in list order, low bit first within each symbol.
In a readout plan, `hostKept` supplies the lanes in increasing order. -/
@[expose] def hostWireList (lanes : List (Fin g.b × Fin g.L)) : List g.W :=
  lanes.flatMap fun (j, w) ↦ (List.finRange g.d).map fun z ↦ (j, w, z)

/-- Decoded target wire (receiving the recovered logical bit) paired with the reversible wire
permutation for one operand of a readout check. -/
abbrev HostShape.PlanPair (g : HostShape) := g.W × Equiv.Perm (g.W → Fin 2)

/-- Build the reversible erasure-decoding plan for the `i`-th operand (`q`) under site control
`ctrl`: checks that the mask retains `L - L / 4` lanes, fetches each unique local slot, and
synthesizes `decodeLanesPerm`. -/
@[expose] def hostPlan (ctrl : g.Control) (i : ℕ) (q : Fin g.a) : Option g.PlanPair := do
  let kept := hostKept g ctrl.2.val i
  guard (kept.length = g.L - g.L / 4)
  let lanes ← kept.mapM (hostFetch g ctrl.1 q)
  let ws := hostWireList g lanes
  let first :: _ := ws | none
  return (first, decodeLanesPerm g.d g.L g.modulus (kept.map Fin.val) ws)

/-- Compose the reversible lane-decoding permutations of all operands in a readout check. -/
@[expose] def hostFold (plans : List g.PlanPair) : Equiv.Perm (g.W → Fin 2) :=
  plans.foldl (fun e plan ↦ e.trans plan.2) (Equiv.refl _)

/-- Controlled readout projector on `g.W → Fin 2` for site control `ctrl`: selects term
`ctrl.2 % 2^nIdx`, builds disjoint erasure-decoding plans for its operands, and conjugates the
embedded input literal projector by `hostFold`. Returns `none` (decoded as `0`) when inactive. -/
@[expose] def hostAction (terms : List (DataTerm g.a)) (ctrl : g.Control) :
    Option (HostProj (g.W → Fin 2)) := do
  let term ← terms[ctrl.2.val % 2 ^ g.nIdx]?
  match term with
  | ⟨h, op, P⟩ => do
    let plans ← (List.finRange h).mapM fun i ↦ hostPlan g ctrl i.val (op i)
    let place ← readEmbedding h (plans.map Prod.fst)
    return hostPull (hostFold g plans) (embedProjector place P)

/-- Split a 2-site basis configuration into the combined `2 × b` slot register and the pair of
stationary site selectors. -/
@[expose] def hostPair : (Fin 2 → Fin g.dim) ≃
    ((Fin 2 × Fin g.b) → Fin g.slotDim) × (Fin 2 → g.Sel) :=
  (((Equiv.refl (Fin 2)).arrowCongr (hostParts g)).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)).trans
    ((Equiv.curry (Fin 2) (Fin g.b) (Fin g.slotDim)).symm.prodCongr (Equiv.refl _))

/-- Permutation exchanging slot `0` of site `0` with slot `0` of site `1` on a 2-site pair. -/
@[expose] def pairSwap [NeZero g.b] : Equiv.Perm (Fin 2 × Fin g.b → Fin g.slotDim) :=
  (Equiv.swap (0, 0) (1, 0)).arrowCongr (Equiv.refl _)

/-- `pairSwap` is an involution (`pairSwap * pairSwap = 1`), certifying `hostSwapP`. -/
theorem pairSwap_sq [NeZero g.b] : pairSwap g * pairSwap g = 1 := by
  apply Equiv.ext
  intro x
  funext j
  change x ((Equiv.swap (0, 0) (1, 0)).symm ((Equiv.swap (0, 0) (1, 0)).symm j)) = x j
  simp

/-- Complete `V × 12` check table of the swap-sampler host: cyclic slot rotation (`tag = 0`),
eight slot-0 swaps along the affine-square arcs (`tag = 1..8`, with self-loops mapped to `0`),
address validity (`tag = 9`), uniform selector readiness (`tag = 10`), and reversible erasure
readout (`tag = 11`). -/
@[expose] def hostTable [NeZero g.V] [NeZero g.b] (terms : List (DataTerm g.a))
    (j : Fin g.V) (tag : Fin 12) : HostRow g.V g.dim :=
  if _ : tag.val = 0 then hostUnary j
    (hostPull (hostParts g) (hostBlock fun _ : g.Sel ↦ hostCycle g.b))
  else if _ : tag.val ≤ 8 then
    let z := Fin.ofNat g.V (stepNat g.t (tag.val - 1) j.val)
    if hj : j = z then hostUnary j hostZeroP
    else ⟨2, Function.Embedding.twoEmbeddingEquiv.symm ⟨(j, z), hj⟩,
      hostPull (hostPair g) (hostBlock fun _ : Fin 2 → g.Sel ↦ hostSwapP _ (pairSwap_sq g))⟩
  else if _ : tag.val = 9 then hostUnary j (hostBoolP (hostAddrBad g))
  else if _ : tag.val = 10 then hostUnary j (hostPull ((hostParts g).trans (Equiv.prodComm _ _))
    (hostBlock fun _ : g.Slots ↦ hostSelector g.selBits))
  else hostUnary j (hostPull (hostFlat g)
    (hostBlock fun ctrl ↦ (hostAction g terms ctrl).getD hostZeroP))

/-- Assembled `DecodedHamiltonian` for a host shape `g` and parsed term list `terms`, assigning
uniform weight `1 / (12 * g.V)` to every check in `hostTable g terms`. -/
@[expose] def hostOutput (hv : 0 < g.V) (hb : 2 ≤ g.b) (hd : 0 < g.d) (hL : 0 < g.L)
    (terms : List (DataTerm g.a)) : DecodedHamiltonian := by
  letI : NeZero g.V := ⟨hv.ne'⟩
  letI : NeZero g.b := ⟨by omega⟩
  have hq : 2 ≤ 2 ^ g.d := le_self_pow₀ (by decide : 1 ≤ (2 : ℕ)) hd.ne'
  have hslot : 2 ≤ g.slotDim := (hq.trans (le_self_pow₀ (by omega) hL.ne')).trans
    (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  have hdim : 2 ≤ g.dim := (hslot.trans (le_self_pow₀ (by omega) (NeZero.ne g.b))).trans
    (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
  exact hostPack g.V g.dim 12 hv hdim (by decide) (hostTable g terms)

-- Post-validation continuation of `decodeSwapSampler` on the host branch (`mode = 0`).
private def hostPost (g : HostShape) (hb : 2 ≤ g.b) (hd : 0 < g.d) (hL : 0 < g.L)
    (terms : List (DataTerm g.a)) (m : ℕ) : Option DecodedHamiltonian := do
  guard ([g.d :: g.modulus :: List.range' 1 g.L] = [g.d :: m :: List.range' 1 g.L])
  guard (hostWalkRows g = hostWalkRows g)
  let h ← witness (0 < g.V)
  guard (hostArcRows g = hostArcRows g)
  guard (hostCheckRows g = hostCheckRows g)
  return hostOutput {g with modulus := m} h.down hb hd hL terms

private theorem hostPost_ok (g : HostShape) (hv : 0 < g.V) (hb : 2 ≤ g.b) (hd : 0 < g.d)
    (hL : 0 < g.L) (terms : List (DataTerm g.a)) :
    hostPost g hb hd hL terms g.modulus = some (hostOutput g hv hb hd hL terms) := by
  simp [hostPost, guard, witness, hv]

-- Unfold `decodeSwapSampler` on `hostSpec k n H` to `validateTables` followed by `hostPost`.
private theorem host_decode_eq (H : InputHamiltonianSpec Γ k din n) :
    let g := hostShape k n H
    decodeSwapSampler Γ (hostSpec k n H) = validateTables Γ n k g.a g.J g.p
      ((activeWires H).map (fun x ↦ [x])) (reindexedRows H) (fun _ terms ↦
        if g.N ≤ 4 * g.b then none else (leastModulus g.d).bind
          (hostPost g (le_max_left ..) (Nat.succ_pos _) (pow_pos (by decide) _) terms)) := by
  delta decodeSwapSampler
  dsimp -zeta -zetaUnused only
  extract_lets
  expose_names
  have hout (a J k p side t b d L m : ℕ) (hv : 0 < t * t) (hb : 2 ≤ b) (hd : 0 < d)
      (hL : 0 < L) (terms : List (DataTerm a)) :
      host a J k p side t b d L m hv hb hd hL terms =
        hostOutput ⟨a, J, k, p, side, t, b, d, L, m⟩ hv hb hd hL terms := by
    conv_lhs => dsimp -zeta only [host]
    extract_lets
    expose_names
    let shape : HostShape := ⟨a, J, k, p, side, t, b, d, L, m⟩
    let : NeZero shape.V := ⟨hv.ne'⟩
    let : NeZero shape.b := ⟨by change b ≠ 0; omega⟩
    have ht : table = hostTable shape terms := by rfl'
    rw [ht]
    rfl
  simp only [hout]
  rfl'

/-- Exact decoder identification on the host branch: whenever `0 < J` and `4 * b < ⌈√a⌉²`,
`decodeSwapSampler Γ (hostSpec k n H)` succeeds and equals `hostOutput` on `hostShape k n H` and
`dataTerms H`. -/
theorem decodeSwapSampler_host_eq (H : InputHamiltonianSpec Γ k din n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) :
    let g := hostShape k n H
    let hv := Nat.lt_of_lt_of_le (by decide : 0 < 9) (host_geometry H hJ hN).2.1
    decodeSwapSampler Γ (hostSpec k n H) = some (hostOutput g hv (le_max_left ..)
      (Nat.succ_pos _) (pow_pos (by decide) _) (dataTerms H)) := by
  classical
  let g := hostShape k n H
  have hv : 0 < g.V := (by decide : 0 < 9).trans_le (host_geometry H hJ hN).2.1
  rw [host_decode_eq]
  change validateTables Γ n k (activeWires H).length (nonemptyIndices H).length (swapP n)
    ((activeWires H).map (fun x ↦ [x])) (reindexedRows H) _ = _
  erw [validateTables_canonical H hJ]
  change (if g.N ≤ 4 * g.b then _ else (leastModulus (swapD n)).bind _) = _
  rw [ite_eq_right (not_le.mpr (show 4 * g.b < g.N by
    simpa only [g, hostShape, HostShape.N, sq] using hN)), leastModulus_host]
  exact hostPost_ok g hv _ _ _ (dataTerms H)

/-- Canonical `DecodedHamiltonian` produced on the full host branch (`mode = 0`). -/
@[expose] def decodedHost (H : InputHamiltonianSpec Γ k din n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) : DecodedHamiltonian :=
  let hv := Nat.lt_of_lt_of_le (by decide : 0 < 9) (host_geometry H hJ hN).2.1
  hostOutput (hostShape k n H) hv (le_max_left ..) (Nat.succ_pos _) (pow_pos (by decide) _)
    (dataTerms H)

/-- Existential form of `decodeSwapSampler_host_eq`: `decodeSwapSampler Γ (hostSpec k n H)`
decodes to `decodedHost H hJ hN`. -/
theorem decodeSwapSampler_host (H : InputHamiltonianSpec Γ k din n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) :
    ∃ o, decodeSwapSampler Γ (hostSpec k n H) = some o ∧ o = decodedHost H hJ hN :=
  ⟨_, decodeSwapSampler_host_eq H hJ hN, rfl⟩

end

end CombinatorialSoundness.SwapSampler

end
