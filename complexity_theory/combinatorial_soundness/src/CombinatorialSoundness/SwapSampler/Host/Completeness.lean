/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Checks
public import CombinatorialSoundness.Hamiltonian.SampledHamiltonian
import Mathlib.Data.List.Forall2
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases

/-!
# Exact completeness of the swap-sampler host

This module constructs an explicit global ground wavefunction `hostWave C φ` lifting any active
input zero-energy state `φ` to the swap-sampler host, and proves that `groundEnergy
(inputHamiltonian H) = 0` implies `groundEnergy (sampledHamiltonian o.checks) = 0` for the
decoded host output `o` (`host_yes_completeness`).

## Role in the argument

For a zero-energy input on the host branch, we lift the entire ground vector `φ`, not each
logical basis vector separately. For each basis word `z` the lift assigns amplitude `φ z` to
all its encodings, ranging over slot permutations, site selectors and polynomial coefficients.
The first eleven tags respect the symmetry of these encodings. For the readout check it is
essential to retain the relative amplitudes of different `z`: an individual basis word need
not satisfy the input projector.

## Mathematical objects and key proof ideas

- **Coding validity (`HostCoding`, `host_coding`)**: collects the arithmetic hypotheses needed to
  interpret host slots as `GF(2^d)` share codewords (`side > 0`, `a ≤ N ≤ b * V`, `4 ≤ L < 2^d`,
  `2 ≤ d`, and `leastModulus d = some modulus`).
- **Logical representation (`Represents`, `represents_unique`, `hostWave`)**: a host configuration
  `x` represents a logical word `z : Fin a → Fin 2` when its slot addresses form a global bijection
  `e : Position ≃ Fin (b * V)` and every slot stores the polynomial share `codedLane C z c (e i)`
  for some per-qubit coefficient array `c`. Injectivity of `encodeCodeword`
  (`encodeCodeword_injective`) ensures that `z` is uniquely determined by `x` (`represents_unique`),
  so `hostWave C φ x` — equal to `φ z` whenever `Represents C x z` and `0` otherwise — is well
  defined and nonzero whenever `φ ≠ 0` (`hostWave_ne_zero`).
- **Non-readout check invariance (`hostWave_nonReadout`)**: `Represents C x z` is invariant under
  slot permutations (`hostWave_perm`) and selector updates (`selector_slots`), and forces every
  site's addresses to be distinct and `< b * V`. Hence `hostWave C φ` automatically passes tags
  `0..10` at every site.
- **Disentangled erasure readout (`SelectedPlan`, `hostAction_certificate`, `decoded_recode`,
  `represents_slice`, `hostWave_readout`)**: whenever a readout check activates at site `j`,
  `hostAction_certificate` recovers disjoint `SelectedPlan`s for the `h` operands. By
  `decodeLanesPerm_decouples`, simultaneously changing the `h` logical bits of `z` while holding
  each operand's `targetEquiv` environment fixed (`refit`) leaves all omitted shares
  (`omitted_unchanged`), all exterior sites (`same_unread_lane`), and all non-first decoder output
  wires invariant (`decoded_recode`). Each nonzero decoded slice is therefore the logical
  column `y ↦ φ (replacePorts op z y)` (`represents_slice`). Since the embedded projector
  annihilates `φ`, its local matrix annihilates that column (`embed_kernel_replace`).

## Main declarations

- `HostCoding`, `host_coding`: arithmetic hypotheses certifying the host erasure code.
- `laneSource`, `codedLane`, `Represents`, `honestConfig`, `represents_honest`,
  `encodeCodeword_injective`, `represents_unique`: logical codeword representation and uniqueness.
- `hostWave`, `hostWave_of_represents`, `represents_of_hostWave_ne`, `hostWave_ne_zero`,
  `hostWave_perm`, `hostWave_nonReadout`: encoded host wavefunction and tags `0..10` invariance.
- `SelectedPlan`, `hostAction_certificate`, `decodedSliceConfig`, `hostWave_readout`:
  certified erasure readout plans and tag-`11` annihilation.
- `host_yes_completeness`: exact zero ground energy of `sampledHamiltonian o.checks` on the host
  branch whenever `groundEnergy (inputHamiltonian H) = 0`.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity
open scoped Matrix
open Polynomial

/-- Arithmetic conditions certifying that a `HostShape` supports a well-defined `GF(2^d)`
polynomial erasure code on `a` active sources in a grid of size `N`, with `L` lanes per source. -/
structure HostCoding (g : HostShape) : Prop where
  /-- Source grid side length is positive (`side > 0`). -/
  side_pos : 0 < g.side
  /-- Every active qubit index fits inside the padded `side × side` source grid. -/
  active_le : g.a ≤ g.N
  /-- All `N` padded sources fit inside the `b * V` physical slots of the host. -/
  fits : g.N ≤ g.b * g.V
  /-- At least `4` lanes per slot so quarter-erasure decoding is nontrivial. -/
  lanes_ge : 4 ≤ g.L
  /-- Extension field degree is at least `2` (`2 ≤ d`). -/
  bits_ge : 2 ≤ g.d
  /-- Distinct evaluation points `1 .. L` fit strictly inside `GF(2^d)`. -/
  field_large : g.L < 2 ^ g.d
  /-- `g.modulus` is the deterministic irreducible binary modulus of degree `g.d`. -/
  modulus_eq : leastModulus g.d = some g.modulus

/-- Every canonical host shape in the large-grid regime satisfies `HostCoding`. -/
theorem host_coding {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2) :
    HostCoding (hostShape k n H) := by
  let g := hostShape k n H
  have ha : g.a ≤ g.N := by simpa only [g, hostShape, HostShape.N, sq] using le_ceilRoot_sq g.a
  have hp : 1 ≤ swapP n := le_max_left ..
  refine ⟨?_, ha, (host_geometry H hJ hN).2.2.1, (by decide : 4 ≤ 16).trans (swapL_ge n),
    ?_, ?_, leastModulus_host n⟩
  · have hpos : 0 < g.a := activeWires_pos H hJ
    exact Nat.pos_of_mul_pos_left (hpos.trans_le ha)
  · change 2 ≤ 4 * swapP n + 1
    omega
  · change 16 ^ swapP n < 2 ^ (4 * swapP n + 1)
    rw [pow_succ, show 16 = 2 ^ 4 by decide, ← pow_mul]
    have := Nat.two_pow_pos (4 * swapP n)
    omega

variable {g : HostShape} (C : HostCoding g)

/-- Logical bit-string basis on the `g.a` active input qubits. -/
abbrev HostShape.Logical (g : HostShape) := Fin g.a → Fin 2

/-- Random polynomial coefficients (degrees `1 .. (L - 1) / 2`) for one logical qubit's share
encoding over `GF(2^d)`. -/
abbrev HostShape.Coeff (g : HostShape) := Fin ((g.L - 1) / 2) → Fin (2 ^ g.d)

/-- Global bijection assigning a unique address in `Fin (g.b * g.V)` to every physical slot. -/
abbrev HostShape.Addresses (g : HostShape) := g.Position ≃ Fin (g.b * g.V)

/-- Determine which active input qubit (if any) supplies lane `w` of a slot with address `addr`:
unwalks `addr` backwards along `w` on the `side × side` grid and checks whether the source `< a`. -/
@[expose] def laneSource (g : HostShape) (addr : ℕ) (w : Fin g.L) : Option (Fin g.a) :=
  if addr < g.N then readIndex g.a (unwalkNat g.side g.p addr w.val) else none

private theorem laneSource_some_iff (addr : ℕ) (w : Fin g.L) (q : Fin g.a) :
    laneSource g addr w = some q ↔ addr < g.N ∧ unwalkNat g.side g.p addr w.val = q.val := by
  unfold laneSource readIndex
  split
  · rename_i h
    split
    · simp [h, Fin.ext_iff]
    · rename_i he
      constructor
      · intro hh; contradiction
      · rintro ⟨_, heq⟩; exact (he (heq ▸ q.isLt)).elim
  · simp_all

-- Because `unwalkNat` is bijective for fixed `w`, at most one address carries `(q, w)`.
include C in
private theorem source_unique (addr addr' : ℕ) (w : Fin g.L) (q : Fin g.a)
    (h : laneSource g addr w = some q) (h' : laneSource g addr' w = some q) : addr = addr' := by
  obtain ⟨ha, he⟩ := (laneSource_some_iff ..).mp h
  obtain ⟨ha', he'⟩ := (laneSource_some_iff ..).mp h'
  rw [← walkNat_unwalkNat C.side_pos g.p w.val ha, he, ← he', walkNat_unwalkNat C.side_pos _ _ ha']

/-- Honest binary-field symbol stored in lane `w` of a slot with address `addr` for logical word
`z` and share randomness `c` (zero on dummy addresses or inactive padded sources). -/
@[expose] noncomputable def codedLane (z : g.Logical) (c : Fin g.a → g.Coeff) (addr : ℕ)
    (w : Fin g.L) : Fin g.d → Fin 2 :=
  match laneSource g addr w with
  | none => 0
  | some q => encodeCodeword (by have := C.bits_ge; omega) C.modulus_eq g.L (z q) (c q) w

/-- Predicate stating that host configuration `x` honestly encodes logical word `z`: its slot
addresses form a global bijection `e : Position ≃ Fin (b * V)`, and every slot stores the
corresponding `codedLane` shares for some randomness `c`. -/
@[expose] def Represents (x : g.Config) (z : g.Logical) : Prop :=
  ∃ (e : g.Addresses) (c : Fin g.a → g.Coeff), ∀ i : g.Position,
    (globalAddr g x i).val = (e i).val ∧ globalPayload g x i = codedLane C z c (e i).val

/-- Construct the concrete honest host configuration with address bijection `e`, site selectors
`s`, logical word `z`, and share randomness `c`. -/
@[expose] noncomputable def honestConfig (e : g.Addresses) (s : Fin g.V → g.Sel)
    (z : g.Logical) (c : Fin g.a → g.Coeff) : g.Config :=
  (globalEquiv g).symm (fun i ↦ (hostSlotSplit g).symm
    (codedLane C z c (e i).val, (e i).castLE (le_pow_ceilLog _)), s)

/-- Every `honestConfig C e s z c` represents `z`. -/
theorem represents_honest (e : g.Addresses) (s : Fin g.V → g.Sel)
    (z : g.Logical) (c : Fin g.a → g.Coeff) : Represents C (honestConfig C e s z c) z := by
  refine ⟨e, c, fun i ↦ ?_⟩
  simp [globalAddr, globalPayload, globalSlots, honestConfig]
  rfl

/-- Evaluating a degree-`≤ (L - 1) / 2` code polynomial at all `L` distinct points `1 .. L`
uniquely determines both the constant logical bit `z` and all higher coefficients `c`. -/
theorem encodeCodeword_injective {d m L : ℕ} (hd : 0 < d) (hm : leastModulus d = some m)
    (hL : 0 < L) (hq : L < 2 ^ d) {z z' : Fin 2} {c c' : Fin ((L - 1) / 2) → Fin (2 ^ d)}
    (he : ∀ w, encodeCodeword hd hm L z c w = encodeCodeword hd hm L z' c' w) :
    z = z' ∧ c = c' := by
  let pts := List.range' 1 L
  have hr {i : ℕ} (hi : i ∈ pts) : 1 ≤ i ∧ i ≤ L := by
    have := List.mem_range'_1.mp hi; omega
  have hn : pts.toFinset.card = L := by
    rw [List.toFinset_card_of_nodup (List.nodup_range' 1), List.length_range']
  have hb : ∀ i ∈ pts, i < 2 ^ d := fun _ hi ↦ (hr hi).2.trans_lt hq
  -- Two polynomials of degree `< L` agreeing on `L` distinct field points are identical.
  have hp : codePolynomial hd hm z c = codePolynomial hd hm z' c' := by
    apply eq_of_degrees_lt_of_eval_index_eq pts.toFinset (gfValue_injOn hd hm pts hb)
    · rw [hn]; exact (codePolynomial_degree ..).trans_le (by exact_mod_cast
        (by omega : (L - 1) / 2 + 1 ≤ L))
    · rw [hn]; exact (codePolynomial_degree ..).trans_le (by exact_mod_cast
        (by omega : (L - 1) / 2 + 1 ≤ L))
    · intro i hi
      have hb' := hr (List.mem_toFinset.mp hi)
      have hh := symbolBits_inj hd hm (he ⟨i - 1, by omega⟩)
      simpa only [Nat.sub_add_cancel hb'.1] using hh
  have he0 := congrArg (fun f : Polynomial (GF hd hm) ↦ f.eval 0) hp
  rw [codePolynomial_zero, codePolynomial_zero] at he0
  refine ⟨?_, funext fun i ↦ (gfEquiv hd hm).injective ?_⟩
  · fin_cases z <;> fin_cases z' <;> simp_all
  · simpa only [codePolynomial_coeff_succ] using
      congrArg (fun f : Polynomial (GF hd hm) ↦ f.coeff (i.val + 1)) hp

/-- A host configuration represents at most one logical bit string `z`. -/
theorem represents_unique {x : g.Config} {z z' : g.Logical} (h : Represents C x z)
    (h' : Represents C x z') : z = z' := by
  obtain ⟨e, c, hc⟩ := h
  obtain ⟨e', c', hc'⟩ := h'
  have ee : e = e' := Equiv.ext fun i ↦ Fin.ext ((hc i).1.symm.trans (hc' i).1)
  subst e'
  funext q
  apply (encodeCodeword_injective (by have := C.bits_ge; omega) C.modulus_eq
    (by have := C.lanes_ge; omega) C.field_large (c := c q) (c' := c' q) ?_).1
  intro w
  let dest := walkNat g.side g.p q.val w.val
  have hq := q.isLt.trans_le C.active_le
  have hdst : dest < g.N := walkNat_lt C.side_pos _ _ hq
  have hs : laneSource g dest w = some q := (laneSource_some_iff ..).mpr
    ⟨hdst, unwalkNat_walkNat C.side_pos _ _ hq⟩
  let i := e.symm ⟨dest, hdst.trans_le C.fits⟩
  have hi : (e i).val = dest := congrArg Fin.val (e.apply_symm_apply _)
  have he := congrFun ((hc i).2.symm.trans (hc' i).2) w
  simpa only [codedLane, hi, hs] using he

open Classical in
/-- Encoded global host wavefunction lifting an active logical state `φ : g.Logical → ℂ`: assigns
amplitude `φ z` to every configuration `x` satisfying `Represents C x z`, and `0` to all
non-codeword configurations. -/
@[expose] noncomputable def hostWave (φ : g.Logical → ℂ) (x : g.Config) : ℂ :=
  if h : ∃ z, Represents C x z then φ h.choose else 0

/-- On any configuration `x` representing `z`, `hostWave C φ x` equals `φ z`. -/
theorem hostWave_of_represents {x : g.Config} {z : g.Logical} (φ : g.Logical → ℂ)
    (h : Represents C x z) : hostWave C φ x = φ z := by
  have hx : ∃ z, Represents C x z := ⟨z, h⟩
  rw [hostWave, dite_eq_left hx, represents_unique C hx.choose_spec h]

/-- Every configuration in the support of `hostWave C φ` represents some logical word `z`. -/
theorem represents_of_hostWave_ne {φ : g.Logical → ℂ} {x : g.Config} (hx : hostWave C φ x ≠ 0) :
    ∃ z, Represents C x z := by
  by_contra he
  exact hx (by simp [hostWave, he])

/-- Lifting a nonzero logical state `φ ≠ 0` produces a nonzero host wavefunction. -/
theorem hostWave_ne_zero {φ : g.Logical → ℂ} (hφ : φ ≠ 0) : hostWave C φ ≠ 0 := by
  let e : g.Addresses := (Equiv.prodComm _ _).trans finProdFinEquiv
  intro h; apply hφ
  funext z
  exact (hostWave_of_represents C φ (represents_honest C e 0 z 0)).symm.trans (congrFun h _)

private theorem wave_congr {x y : g.Config} (φ : g.Logical → ℂ)
    (he : ∀ z, Represents C x z ↔ Represents C y z) : hostWave C φ x = hostWave C φ y := by
  by_cases hx : ∃ z, Represents C x z
  · obtain ⟨z, hz⟩ := hx
    rw [hostWave_of_represents C φ hz, hostWave_of_represents C φ ((he z).mp hz)]
  · have hy : ¬∃ z, Represents C y z := fun ⟨z, hz⟩ ↦ hx ⟨z, (he z).mpr hz⟩
    simp [hostWave, hx, hy]

/-- `hostWave C φ` is strictly symmetric under all global slot permutations `permHostConfig g σ`. -/
theorem hostWave_perm (φ : g.Logical → ℂ) (σ : Equiv.Perm g.Position) (x : g.Config) :
    hostWave C φ (permHostConfig g σ x) = hostWave C φ x := by
  apply wave_congr C
  intro z
  constructor
  · rintro ⟨e, c, he⟩
    refine ⟨σ.trans e, c, fun i ↦ ?_⟩
    simpa [globalAddr, globalPayload] using he (σ i)
  · rintro ⟨e, c, he⟩
    refine ⟨σ.symm.trans e, c, fun i ↦ ?_⟩
    simpa [globalAddr, globalPayload] using he (σ.symm i)

private theorem selector_slots (x : g.Config) (j : Fin g.V) (s : g.Sel) (i : g.Position) :
    globalSlots g (updateSiteSelector g x j s) i = globalSlots g x i := by
  rcases i with ⟨u, r⟩
  by_cases hu : u = j <;> simp [globalSlots, globalEquiv, updateSiteSelector, hu]

/-- `hostWave C φ` passes every non-readout check (tags `0..10`: rotation, expander-arc swaps,
address validity, and selector readiness) at every host site `j`. -/
theorem hostWave_nonReadout [NeZero g.V] [NeZero g.b] (terms : List (DataTerm g.a))
    (φ : g.Logical → ℂ) (j : Fin g.V) (u : Fin 12) (hu : u ≠ 11) :
    HostPasses g terms j u (hostWave C φ) := by
  have ht := Nat.pos_of_mul_pos_left (NeZero.pos g.V : 0 < g.t * g.t)
  by_cases h0 : u = 0
  · subst u; exact (host_rotation_kernel ..).mpr (hostWave_perm C φ _)
  by_cases h8 : u.val ≤ 8
  · let l : Fin 8 := ⟨u.val - 1, by omega⟩
    have he : u = arcTag l := Fin.ext (by change u.val = u.val - 1 + 1; omega)
    rw [he]
    by_cases hj : j = stepFin g.t ht l.val j
    · unfold HostPasses
      rw [host_loop_zero g ht terms j l hj, Matrix.zero_mulVec]
    · exact (host_swap_kernel g ht terms j l hj _).mpr (hostWave_perm C φ _)
  have htags : u = 9 ∨ u = 10 := by
    have ha := u.isLt
    have hb : u.val ≠ 11 := fun h ↦ hu (Fin.ext h)
    rcases (by omega : u.val = 9 ∨ u.val = 10) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases htags with rfl | rfl
  · apply (host_address_kernel ..).mpr
    intro x hx
    obtain ⟨z, e, c, hc⟩ := represents_of_hostWave_ne C hx
    have haddr (r : Fin g.b) := (hc (j, r)).1
    simp only [haddr]
    refine ⟨(List.nodup_finRange _).map ?_, fun _ ↦ Fin.isLt _⟩
    exact fun r r' h ↦ congrArg Prod.snd (e.injective (Fin.ext h))
  · apply (host_selector_kernel ..).mpr
    intro x s
    apply wave_congr C
    intro z
    simp only [Represents, globalAddr, globalPayload, selector_slots]

/-- Typed certificate of a successful single-operand erasure readout plan, preserving the
canonical increasing-lane, low-bit-first wire order. -/
structure SelectedPlan (g : HostShape) where
  /-- Valid quarter-erasure mask selecting `L - L / 4` retained lanes. -/
  mask : ErasureMask g.L
  /-- Local slot at the site holding each retained lane. -/
  slot : Fin mask.kept.length → Fin g.b
  /-- First payload wire, receiving the recovered logical bit after decoding. -/
  first : g.W
  /-- Remaining `mask.kept.length * d - 1` payload wires of this operand. -/
  rest : List g.W
  /-- Canonical wire ordering matching `hostWireList`. -/
  listed : first :: rest = List.ofFn (fun k : Fin (mask.kept.length * g.d) ↦
    let iw := finProdFinEquiv.symm k
    (slot iw.1, mask.keptLane iw.1, iw.2))

namespace SelectedPlan

variable (p : SelectedPlan g)

/-- Complete ordered wire list `p.first :: p.rest` read by this operand plan. -/
@[expose] def wires := p.first :: p.rest

/-- Reversible lane-decoding wire permutation synthesized for `p`. -/
@[expose] def decoder := decodeLanesPerm g.d g.L g.modulus p.mask.kept p.wires

/-- Target wire and decoder permutation packaged as a `HostShape.PlanPair`. -/
@[expose] def pair : g.PlanPair := (p.first, p.decoder)

/-- Predicate stating that every retained lane in `p` resolves under `addr` to active qubit `q`. -/
@[expose] def Fetches (addr : Fin g.b → Fin g.A) (q : Fin g.a) : Prop :=
  ∀ i, laneSource g (addr (p.slot i)).val (p.mask.keptLane i) = some q

/-- The wire list `p.wires` has exact length `p.mask.kept.length * g.d`. -/
theorem width : p.wires.length = p.mask.kept.length * g.d := by
  rw [wires, p.listed, List.length_ofFn]

/-- Indexing into `p.wires` at `(i, b)` yields `(p.slot i, p.mask.keptLane i, b)`. -/
theorem get_wire (i : Fin p.mask.kept.length) (b : Fin g.d) :
    p.wires.get (Fin.cast p.width.symm (finProdFinEquiv (i, b))) =
      (p.slot i, p.mask.keptLane i, b) := by
  simp only [wires, List.get_eq_getElem]
  simp only [p.listed, List.getElem_ofFn]
  let ix := finProdFinEquiv.symm (finProdFinEquiv (i, b))
  change (p.slot ix.1, p.mask.keptLane ix.1, ix.2) = _
  dsimp only [ix]
  simp only [Equiv.symm_apply_apply]

/-- Membership characterization for `p.wires`. -/
theorem wire_mem (v : g.W) : v ∈ p.wires ↔
    ∃ (i : Fin p.mask.kept.length) (b : Fin g.d), v = (p.slot i, p.mask.keptLane i, b) := by
  rw [wires, p.listed, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨i, b, rfl⟩; exact ⟨finProdFinEquiv (i, b), by simp⟩

/-- All wires in `p.wires` are pairwise distinct because the retained lane indices are distinct. -/
theorem nodup : p.wires.Nodup := by
  rw [wires, p.listed]
  apply List.nodup_ofFn_ofInjective
  intro i j he
  apply finProdFinEquiv.symm.injective
  apply Prod.ext
  · apply (List.nodup_iff_injective_get.mp p.mask.nodup)
    exact congrArg (fun v : g.W ↦ v.2.1.val) he
  · exact congrArg (fun v : g.W ↦ v.2.2) he

/-- Every wire `v ∈ p.wires` belongs to a `(slot, lane)` pair whose source is `q`. -/
theorem source_of_mem {addr : Fin g.b → Fin g.A} {q : Fin g.a} (hf : p.Fetches addr q)
    {v : g.W} (hv : v ∈ p.wires) : laneSource g (addr v.1).val v.2.1 = some q := by
  obtain ⟨i, b, rfl⟩ := (p.wire_mem v).mp hv
  exact hf i

end SelectedPlan

private theorem mapM_indexed {α β : Type} {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) : ∃ t : Fin xs.length → β,
      ys = List.ofFn t ∧ ∀ i, f (xs.get i) = some (t i) := by
  obtain ⟨hl, he⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp h)
  refine ⟨fun i ↦ ys.get (i.cast hl), ?_, fun i ↦ he _ _ _⟩
  apply List.ext_getElem
  · simpa using hl.symm
  · intro i hi hj; simp

private theorem mapM_finRange {h : ℕ} {β : Type} {ys : List β} {f : Fin h → Option β}
    (he : (List.finRange h).mapM f = some ys) : ∃ t : Fin h → β,
      ys = List.ofFn t ∧ ∀ i, f i = some (t i) := by
  obtain ⟨l, rfl, hl⟩ := mapM_indexed he
  have hlen : (List.finRange h).length = h := List.length_finRange
  refine ⟨fun i ↦ l (i.cast hlen.symm), ?_, fun i ↦ ?_⟩
  · apply List.ext_getElem <;> simp
  · simpa using hl (i.cast hlen.symm)

private theorem fetch_some {addr : Fin g.b → Fin g.A} {q : Fin g.a} {w : Fin g.L}
    {v : Fin g.b × Fin g.L} (h : hostFetch g addr q w = some v) :
    v.2 = w ∧ laneSource g (addr v.1).val w = some q := by
  unfold hostFetch at h
  split at h
  · rename_i r hr
    obtain rfl := Option.some.inj h
    have hm : r ∈ (List.finRange g.b).filter (fun j ↦ (addr j).val < g.N &&
        unwalkNat g.side g.p (addr j).val w.val == q.val) := by rw [hr]; simp
    refine ⟨rfl, (laneSource_some_iff ..).mpr ?_⟩
    simpa using (List.mem_filter.mp hm).2
  · contradiction

private theorem wire_list_ofFn {a : ℕ} (lane : Fin a → Fin g.b × Fin g.L) :
    hostWireList g (List.ofFn lane) = List.ofFn (fun k : Fin (a * g.d) ↦
      let iw := finProdFinEquiv.symm k
      ((lane iw.1).1, (lane iw.1).2, iw.2)) := by
  rw [List.ofFn_mul]
  simp only [hostWireList, List.flatMap_def, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [List.ofFn_eq_map]
  apply List.map_congr_left
  intro j _
  have he (hi : i.val * g.d + j.val < a * g.d) :
      (⟨_, hi⟩ : Fin (a * g.d)) = finProdFinEquiv (i, j) := by
    apply Fin.ext; change _ = j.val + g.d * i.val; ac_rfl
  simp only [he, Equiv.symm_apply_apply]

-- Invert `hostPlan` into a typed `SelectedPlan` fetching active qubit `q`.
private theorem certify_plan (ctrl : g.Control) (i : ℕ) (q : Fin g.a) (pair : g.PlanPair)
    (hp : hostPlan g ctrl i q = some pair) :
    ∃ p : SelectedPlan g, p.Fetches ctrl.1 q ∧ p.pair = pair := by
  let ks := hostKept g ctrl.2.val i
  by_cases hs : ks.length = g.L - g.L / 4
  · change (do
      guard (ks.length = g.L - g.L / 4)
      let lanes ← ks.mapM (hostFetch g ctrl.1 q)
      let first :: _ := hostWireList g lanes | none
      return (first, decodeLanesPerm g.d g.L g.modulus (ks.map Fin.val)
        (hostWireList g lanes))) = some pair at hp
    simp only [guard, ite_eq_left hs, pure, bind, Option.bind_some] at hp
    obtain ⟨lanes, hlanes, hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨lane, rfl, hlane⟩ := mapM_indexed hlanes
    let mask : ErasureMask g.L := ⟨ks.map Fin.val,
      ((List.nodup_finRange _).filter _).map Fin.val_injective, by simpa using hs,
      fun v hv ↦ by obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv; exact w.isLt⟩
    have hlen : mask.kept.length = ks.length := List.length_map _
    let pos (j : Fin mask.kept.length) := (lane (j.cast hlen)).1
    have hw (j : Fin mask.kept.length) : mask.keptLane j = ks.get (j.cast hlen) := by
      apply Fin.ext
      simp [ErasureMask.keptLane, mask]
    have hrep (j : Fin mask.kept.length) :=
      fetch_some (hlane (j.cast hlen))
    cases hws : hostWireList g (List.ofFn lane) with
    | nil => simp [hws] at hp
    | cons first rest =>
      let p : SelectedPlan g := ⟨mask, pos, first, rest, by
        rw [← hws, wire_list_ofFn]
        apply List.ext_getElem
        · simp [hlen]
        · intro j hj hj'
          simp only [List.getElem_ofFn]
          have he : (finProdFinEquiv.symm (⟨j, by simpa using hj⟩ : Fin (ks.length * g.d))).1 =
              ((finProdFinEquiv.symm
                (⟨j, by simpa using hj'⟩ : Fin (mask.kept.length * g.d))).1.cast hlen) := rfl
          rw [he, (hrep _).1, hw]
          rfl⟩
      refine ⟨p, fun j ↦ ?_, ?_⟩
      · change laneSource g _ (mask.keptLane j) = some q
        rw [hw]; exact (hrep j).2
      · change (first, decodeLanesPerm g.d g.L g.modulus (ks.map Fin.val) (first :: rest)) = pair
        simpa only [hws, Option.some.injEq] using hp
  · have hs' : (hostKept g ctrl.2.val i).length ≠ g.L - g.L / 4 := hs
    simp [hostPlan, guard, hs'] at hp

private theorem readEmbedding_eq {α : Type} [DecidableEq α] {h : ℕ} (f : Fin h → α)
    (p : Fin h ↪ α) (he : readEmbedding h (List.ofFn f) = some p) : ∀ i, p i = f i := by
  by_cases hn : (List.ofFn f).Nodup
  · simp only [readEmbedding, witness, List.length_ofFn, dite_true, hn, pure, bind, Option.bind,
      Option.some.injEq] at he
    intro i; rw [← he]; simp
  · simp [readEmbedding, witness, hn] at he

/-- Structural decomposition of an active readout block: whenever `hostAction g terms ctrl` returns
`some B`, there is a term `⟨h, op, P⟩ ∈ terms`, a family of `SelectedPlan`s fetching each operand
`op i`, and a wire embedding `place` placing port `i` on `(plans i).first`, such that `B` is the
pullback of `embedProjector place P` along `hostFold`. -/
theorem hostAction_certificate {terms : List (DataTerm g.a)} {ctrl : g.Control}
    {B : HostProj (g.W → Fin 2)} (hh : hostAction g terms ctrl = some B) :
    ∃ (h : ℕ) (op : Fin h ↪ Fin g.a) (P : HostProj (Fin h → Fin 2)), ⟨h, op, P⟩ ∈ terms ∧
      ∃ (plans : Fin h → SelectedPlan g) (place : Fin h ↪ g.W),
        (∀ i, (plans i).Fetches ctrl.1 (op i)) ∧ (∀ i, place i = (plans i).first) ∧
        B = hostPull (hostFold g (List.ofFn fun i ↦ (plans i).pair)) (embedProjector place P) := by
  obtain ⟨⟨h, op, P⟩, hterm, hh⟩ := Option.bind_eq_some_iff.mp
    (show (terms[ctrl.2.val % 2 ^ g.nIdx]?).bind _ = some B from hh)
  refine ⟨h, op, P, List.mem_of_getElem? hterm, ?_⟩
  obtain ⟨xs, hxs, hh⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨place, hplace, hB⟩ := Option.bind_eq_some_iff.mp hh
  obtain ⟨t, rfl, ht⟩ := mapM_finRange hxs
  have cert (i : Fin h) := certify_plan ctrl i.val (op i) (t i) (ht i)
  let plans (i : Fin h) := (cert i).choose
  have he' : (fun i ↦ (plans i).pair) = t := funext fun i ↦ (cert i).choose_spec.2
  refine ⟨plans, place, fun i ↦ (cert i).choose_spec.1, ?_, ?_⟩
  · rw [← he', List.map_ofFn] at hplace
    exact readEmbedding_eq _ _ hplace
  · rw [he']; exact (Option.some.inj hB).symm

section Fold

variable {h : ℕ} (p : Fin h → SelectedPlan g)

private def runPlans (ls : List (Fin h)) (x : g.W → Fin 2) : g.W → Fin 2 :=
  ls.foldl (fun w i ↦ (p i).decoder w) x

private theorem hostFold_run (x : g.W → Fin 2) :
    hostFold g (List.ofFn fun i ↦ (p i).pair) x = runPlans p (List.finRange h) x := by
  let seq := List.finRange h
  change _ = runPlans p seq x
  rw [List.ofFn_eq_map]
  unfold hostFold
  rw [List.foldl_map]
  generalize he : Equiv.refl (g.W → Fin 2) = E
  suffices hh : ∀ (ls : List (Fin h)) (e : Equiv.Perm (g.W → Fin 2)),
      (ls.foldl (fun t i ↦ t.trans (p i).decoder) e) x = runPlans p ls (e x) by
    subst E; exact hh seq _
  intro ls
  induction ls with
  | nil => exact fun _ ↦ rfl
  | cons i ls ih => exact fun e ↦ ih (e.trans (p i).decoder)

private theorem runPlans_out (ls : List (Fin h)) (w : g.W) (hw : ∀ i ∈ ls, w ∉ (p i).wires)
    (x : g.W → Fin 2) : runPlans p ls x w = x w := by
  induction ls generalizing x with
  | nil => rfl
  | cons i ls ih =>
    change runPlans p ls ((p i).decoder x) w = _
    rw [ih (fun l hl ↦ hw l (List.mem_cons_of_mem _ hl))]
    exact decodeLanesPerm_of_notMem _ _ _ _ _ (hw _ List.mem_cons_self) _

-- When operand wire lists are pairwise disjoint, each operand's decoder acts independently on
-- its own wires inside `runPlans`.
private theorem runPlans_in (dis : ∀ i j, i ≠ j → Disjoint (p i).wires.toFinset
      (p j).wires.toFinset) (ls : List (Fin h)) (hn : ls.Nodup) {i : Fin h} (hi : i ∈ ls)
    (w : g.W) (hw : w ∈ (p i).wires) (x : g.W → Fin 2) :
    runPlans p ls x w = (p i).decoder x w := by
  induction ls generalizing x with
  | nil => contradiction
  | cons j ls ih =>
    obtain ⟨hj, hls⟩ := List.nodup_cons.mp hn
    change runPlans p ls ((p j).decoder x) w = _
    rcases List.mem_cons.mp hi with rfl | hi
    · apply runPlans_out
      intro l hl hh
      exact Finset.disjoint_left.mp (dis i l (fun he ↦ hj (he.symm ▸ hl)))
        (List.mem_toFinset.mpr hw) (List.mem_toFinset.mpr hh)
    · rw [ih hls hi]
      exact (decodeLanesPerm_disjoint_apply _ _ _ _ _ _ _ _ _ _
        (dis j i (fun he ↦ hj (he ▸ hi))) x).2.1 w hw

end Fold

section Recode

variable {h : ℕ} (op : Fin h ↪ Fin g.a) (plans : Fin h → SelectedPlan g)
variable (z z' : g.Logical) (c : Fin g.a → g.Coeff)

include C in
private theorem posBits : 0 < g.d := (by decide : 0 < 2).trans_le C.bits_ge

-- Share-code environment coordinates of operand `i` preserved during logical re-encoding.
private noncomputable def environment (i : Fin h) : g.Coeff :=
  targetEquiv (posBits C) C.modulus_eq (plans i).mask C.field_large (z (op i)) (c (op i))

-- Re-encode each measured operand `op i` with new logical bit `z' (op i)` while preserving its
-- `targetEquiv` environment (which fixes all omitted shares and non-first decoder output bits).
open Classical in
private noncomputable def refit (q : Fin g.a) : g.Coeff :=
  if hi : q ∈ Set.range op then
    (targetEquiv (posBits C) C.modulus_eq (plans hi.choose).mask C.field_large (z' q)).symm
      (environment C op plans z c hi.choose)
  else c q

private theorem refit_on (i : Fin h) : refit C op plans z z' c (op i) =
    (targetEquiv (posBits C) C.modulus_eq (plans i).mask C.field_large (z' (op i))).symm
      (environment C op plans z c i) := by
  have hi : op i ∈ Set.range op := ⟨i, rfl⟩
  rw [refit, dite_eq_left hi, op.injective hi.choose_spec]

private theorem refit_off {q : Fin g.a} (hq : q ∉ Set.range op) :
    refit C op plans z z' c q = c q := by rw [refit, dite_eq_right hq]

private noncomputable def siteBits (e : g.Addresses) (j : Fin g.V) (v : g.W) : Fin 2 :=
  codedLane C z c (e (j, v.1)).val v.2.1 v.2.2

private theorem plan_holds {addr : Fin g.b → Fin g.A} {e : g.Addresses} {j : Fin g.V}
    (ha : ∀ r, (addr r).val = (e (j, r)).val) (p : SelectedPlan g) {q : Fin g.a}
    (hf : p.Fetches addr q) :
    HoldsCodeword (posBits C) C.modulus_eq p.mask p.wires p.width (siteBits C z c e j)
      (z q) (c q) := by
  intro i b
  rw [p.get_wire]
  have hs := hf i
  rw [ha] at hs
  simp [siteBits, codedLane, hs]

private theorem plan_disjoint {addr : Fin g.b → Fin g.A}
    (hf : ∀ i, (plans i).Fetches addr (op i)) :
    ∀ i j, i ≠ j → Disjoint (plans i).wires.toFinset (plans j).wires.toFinset := by
  intro i j hij
  apply Finset.disjoint_left.mpr
  intro v hi hj
  have he := (plans i).source_of_mem (hf i) (List.mem_toFinset.mp hi)
  have he' := (plans j).source_of_mem (hf j) (List.mem_toFinset.mp hj)
  exact hij (op.injective (Option.some.inj (he.symm.trans he')))

private theorem omitted_unchanged (i : Fin h) (w : Fin g.L) (hw : w.val ∉ (plans i).mask.kept) :
    encodeCodeword (posBits C) C.modulus_eq g.L (z' (op i)) (refit C op plans z z' c (op i)) w =
      encodeCodeword (posBits C) C.modulus_eq g.L (z (op i)) (c (op i)) w := by
  let u := environment C op plans z c i
  obtain ⟨a, ha⟩ := encodeCodeword_omitted (posBits C) C.modulus_eq (plans i).mask C.field_large hw
  rw [refit_on, ha]
  exact (by simpa only [u, environment, Equiv.symm_apply_apply] using (ha (z (op i)) u).symm)

-- Every lane not read by any operand plan at site `j` keeps the exact same bit after `refit`.
private theorem same_unread_lane {addr : Fin g.b → Fin g.A} {e : g.Addresses} {j : Fin g.V}
    (ha : ∀ r, (addr r).val = (e (j, r)).val) (hf : ∀ i, (plans i).Fetches addr (op i))
    (hoff : ∀ q ∉ Set.range op, z' q = z q) (v : g.Position) (w : Fin g.L) (b : Fin g.d)
    (hunread : ∀ i, v.1 = j → (v.2, w, b) ∉ (plans i).wires) :
    codedLane C z' (refit C op plans z z' c) (e v).val w b = codedLane C z c (e v).val w b := by
  unfold codedLane
  cases hs : laneSource g (e v).val w with
  | none => rfl
  | some q =>
    by_cases hq : q ∈ Set.range op
    · obtain ⟨i, rfl⟩ := hq
      apply congrFun (omitted_unchanged C op plans z z' c i w ?_) b
      intro hm
      obtain ⟨a, he⟩ := List.get_of_mem hm
      have hw : (plans i).mask.keptLane a = w := Fin.ext he
      have hg := hf i a
      rw [ha, hw] at hg
      have hv : v = (j, (plans i).slot a) := e.injective (Fin.ext (source_unique C _ _ _ _ hs hg))
      apply hunread i (congrArg Prod.fst hv)
      exact ((plans i).wire_mem _).mpr ⟨a, b, by rw [hv, hw]⟩
    · dsimp only
      rw [refit_off C op plans z z' c hq, hoff q hq]

-- Simultaneously updating the `h` measured logical bits via `refit` changes only the `h` target
-- wires `place i = (plans i).first` after `hostFold`, leaving every other bit fixed.
private theorem decoded_recode {addr : Fin g.b → Fin g.A} {e : g.Addresses} {j : Fin g.V}
    (ha : ∀ r, (addr r).val = (e (j, r)).val) (hf : ∀ i, (plans i).Fetches addr (op i))
    (place : Fin h ↪ g.W) (hp : ∀ i, place i = (plans i).first) (y : Fin h → Fin 2) :
    let E := hostFold g (List.ofFn fun i ↦ (plans i).pair)
    let fresh := replacePorts op z y
    E (siteBits C fresh (refit C op plans z fresh c) e j) =
      replacePorts place (E (siteBits C z c e j)) y := by
  intro E fresh
  let c' := refit C op plans z fresh c
  let old := siteBits C z c e j
  let new := siteBits C fresh c' e j
  have dec (i : Fin h) (word : g.Logical) (coeff : Fin g.a → g.Coeff)
      (u : g.Coeff) (hu : coeff (op i) =
        (targetEquiv (posBits C) C.modulus_eq (plans i).mask C.field_large (word (op i))).symm u) :
      let bits := siteBits C word coeff e j
      (plans i).decoder bits (plans i).first = word (op i) ∧
        ∀ v ∈ (plans i).rest, (plans i).decoder bits v =
          environmentBit u ((plans i).wires.idxOf v) := by
    have hh := plan_holds C word coeff ha (plans i) (hf i)
    rw [hu] at hh
    have he := (decodeLanesPerm_decouples (posBits C) C.modulus_eq (plans i).mask
      C.bits_ge C.lanes_ge C.field_large (plans i).first (plans i).rest (plans i).nodup
      (plans i).width).2 _ _ _ hh
    exact ⟨he.1, he.2.1⟩
  have d0 (i : Fin h) := dec i z c (environment C op plans z c i)
    (by simp [environment])
  have d1 (i : Fin h) := dec i fresh c' (environment C op plans z c i)
    (refit_on C op plans z fresh c i)
  have dis := plan_disjoint op plans hf
  have hin (i : Fin h) (w : g.W) (hw : w ∈ (plans i).wires) (bits : g.W → Fin 2) :
      E bits w = (plans i).decoder bits w := by
    rw [show E bits = _ from hostFold_run plans bits]
    exact runPlans_in plans dis _ (List.nodup_finRange _) (List.mem_finRange i) w hw bits
  have hout (w : g.W) (hw : ∀ i, w ∉ (plans i).wires) (bits : g.W → Fin 2) :
      E bits w = bits w := by
    rw [show E bits = _ from hostFold_run plans bits]
    exact runPlans_out plans _ w (fun i _ ↦ hw i) bits
  funext w
  change E new w = replacePorts place (E old) y w
  by_cases hw : w ∈ Set.range place
  · obtain ⟨i, rfl⟩ := hw
    rw [replacePorts_on, hp i, hin i _ List.mem_cons_self, (d1 i).1]
    exact replacePorts_on op z y i
  rw [replacePorts_off _ _ _ _ hw]
  by_cases hl : ∃ i, w ∈ (plans i).wires
  · obtain ⟨i, hi⟩ := hl
    have hr : w ∈ (plans i).rest := (List.mem_cons.mp hi).resolve_left
      (fun he ↦ hw ⟨i, (hp i).trans he.symm⟩)
    exact (hin i w hi new).trans (((d1 i).2 w hr).trans (((d0 i).2 w hr).symm.trans
      (hin i w hi old).symm))
  · have hn (i : Fin h) : w ∉ (plans i).wires := fun hi ↦ hl ⟨i, hi⟩
    rw [hout w hn, hout w hn]
    exact same_unread_lane C op plans z fresh c ha hf (replacePorts_off op z y) (j, w.1)
      w.2.1 w.2.2 (fun i _ ↦ hn i)

end Recode

/-- Host configuration obtained by replacing site `j`'s payload with `E⁻¹` applied to
`replacePorts place exterior y`, keeping all addresses, selectors, and other sites fixed. -/
@[expose] noncomputable def decodedSliceConfig {h : ℕ} (x : g.Config) (j : Fin g.V)
    (E : Equiv.Perm (g.W → Fin 2)) (place : Fin h ↪ g.W) (exterior : g.W → Fin 2)
    (y : Fin h → Fin 2) : g.Config :=
  updateSitePayload g x j (E.symm (replacePorts place exterior y))

private theorem update_addr (x : g.Config) (j : Fin g.V) (w : g.W → Fin 2) (i : g.Position) :
    globalAddr g (updateSitePayload g x j w) i = globalAddr g x i := by
  rcases i with ⟨u, r⟩
  change (hostFlat g (Function.update x j _ u)).2.1 r = (hostFlat g (x u)).2.1 r
  by_cases hu : u = j <;> simp [hu]

private theorem update_payload_off (x : g.Config) (j : Fin g.V) (w : g.W → Fin 2)
    (i : g.Position) (hi : i.1 ≠ j) :
    globalPayload g (updateSitePayload g x j w) i = globalPayload g x i := by
  rcases i with ⟨u, r⟩
  change (hostSlotSplit g ((hostParts g (Function.update x j _ u)).1 r)).1 = _
  rw [Function.update_of_ne hi]
  rfl

private theorem update_flat (x : g.Config) (j : Fin g.V) (w : g.W → Fin 2) :
    (hostFlat g (updateSitePayload g x j w j)).1 = w := by
  simp [updateSitePayload]

private theorem replacePorts_overwrite {d : ℕ} {ι κ : Type} (p : ι ↪ κ) (x : κ → Fin d)
    (y z : ι → Fin d) : replacePorts p (replacePorts p x y) z = replacePorts p x z := by
  simp only [replacePorts, Equiv.apply_symm_apply]

-- If one point `X y₀` of a decoded slice represents `z`, then every point `X y` represents
-- `replacePorts op z y` via the environment-preserving `refit` codeword.
private theorem represents_slice {h : ℕ} (op : Fin h ↪ Fin g.a) (plans : Fin h → SelectedPlan g)
    (place : Fin h ↪ g.W) (hp : ∀ i, place i = (plans i).first) (x : g.Config) (j : Fin g.V)
    (hf : ∀ i, (plans i).Fetches (hostFlat g (x j)).2.1 (op i)) (w : g.W → Fin 2)
    (y₀ : Fin h → Fin 2) (z : g.Logical) (y : Fin h → Fin 2) :
    let E := hostFold g (List.ofFn fun i ↦ (plans i).pair)
    let X := decodedSliceConfig x j E place w
    Represents C (X y₀) z → Represents C (X y) (replacePorts op z y) := by
  intro E X hx
  obtain ⟨e, c, hc⟩ := hx
  let fresh := replacePorts op z y
  let c' := refit C op plans z fresh c
  have ha (r : Fin g.b) : ((hostFlat g (x j)).2.1 r).val = (e (j, r)).val := by
    change (globalAddr g x (j, r)).val = _
    simpa only [X, decodedSliceConfig, update_addr] using (hc (j, r)).1
  have hOld : siteBits C z c e j = E.symm (replacePorts place w y₀) := by
    funext ⟨r, l, b⟩
    have hh := congrFun (congrFun (hc (j, r)).2 l) b
    change (hostFlat g (X y₀ j)).1 (r, l, b) = _ at hh
    rw [show (hostFlat g (X y₀ j)).1 = _ from update_flat ..] at hh
    exact hh.symm
  have hNew : siteBits C fresh c' e j = E.symm (replacePorts place w y) := by
    apply E.injective
    rw [E.apply_symm_apply, show E (siteBits C fresh c' e j) = _ from
      decoded_recode C op plans z c ha hf place hp y, hOld, E.apply_symm_apply,
      replacePorts_overwrite]
  refine ⟨e, c', fun i ↦ ⟨?_, ?_⟩⟩
  · simpa only [X, decodedSliceConfig, update_addr] using (hc i).1
  · rcases i with ⟨u, r⟩
    by_cases hu : u = j
    · subst u; funext l b
      change (hostFlat g (X y j)).1 (r, l, b) = siteBits C fresh c' e j (r, l, b)
      rw [show (hostFlat g (X y j)).1 = _ from update_flat .., hNew]
    · have h₀ := (hc (u, r)).2
      have hne : (u, r).1 ≠ j := hu
      simp only [X, decodedSliceConfig, update_payload_off _ _ _ _ hne] at h₀ ⊢
      rw [h₀]; funext l b
      exact (same_unread_lane C op plans z fresh c ha hf (replacePorts_off op z y) (u, r) l b
        (fun _ he ↦ (hu he).elim)).symm

/-- Tag `11` (erasure readout) annihilation: if `φ` lies in the kernel of every embedded term in
`terms`, then `hostWave C φ` passes tag `11` at every host site `j`. -/
theorem hostWave_readout [NeZero g.V] [NeZero g.b] (terms : List (DataTerm g.a))
    (φ : g.Logical → ℂ) (hφ : ∀ T ∈ terms, (embedProjector T.2.1 T.2.2).1 *ᵥ φ = 0)
    (j : Fin g.V) : HostPasses g terms j 11 (hostWave C φ) := by
  apply (host_readout_kernel ..).mpr
  intro x B hB
  obtain ⟨h, op, P, hm, plans, place, hf, hp, rfl⟩ := hostAction_certificate hB
  let E := hostFold g (List.ofFn fun i ↦ (plans i).pair)
  change (embedOperator place P.1).submatrix E E *ᵥ _ = 0
  rw [pull_kernel, embed_kernel_replace]
  intro w
  let X := decodedSliceConfig x j E place w
  change P.1 *ᵥ (fun y ↦ hostWave C φ (X y)) = 0
  -- A nonzero slice matches a full logical slice of `φ`; an identically zero slice is trivial.
  by_cases hn : ∃ y₀, hostWave C φ (X y₀) ≠ 0
  · obtain ⟨y₀, hy₀⟩ := hn
    obtain ⟨z, hz⟩ := represents_of_hostWave_ne C hy₀
    have hslice : (fun y ↦ hostWave C φ (X y)) = (fun y ↦ φ (replacePorts op z y)) :=
      funext fun y ↦ hostWave_of_represents C φ (represents_slice C op plans place hp x j hf
        w y₀ z y hz)
    rw [hslice]
    exact (embed_kernel_replace op P.1 φ).mp (hφ ⟨h, op, P⟩ hm) z
  · have hzero : (fun y ↦ hostWave C φ (X y)) = 0 :=
      funext fun y ↦ not_ne_iff.mp (fun h ↦ hn ⟨y, h⟩)
    rw [hzero, Matrix.mulVec_zero]

-- Any nonzero vector annihilated by every embedded check of `o.checks` certifies zero ground
-- energy of `sampledHamiltonian o.checks`.
private theorem sampled_zero_of_kernel (o : DecodedHamiltonian)
    (ψ : (Fin o.sites → Fin o.dim) → ℂ) (hn : ψ ≠ 0)
    (hψ : ∀ i, embedOperator (o.checks.layout.wires i) (o.checks.term i).1 *ᵥ ψ = 0) :
    letI := output_dim_ne_zero o
    groundEnergy (sampledHamiltonian o.checks) = 0 := by
  let _ := output_dim_ne_zero o
  let P (i : Fin o.count) := embedProjector (o.checks.layout.wires i) (o.checks.term i)
  have he : sampledHamiltonian o.checks = weightedProjectors P o.checks.weight := by
    apply Subtype.ext; rfl
  rw [he, weightedProjectors_groundEnergy_zero_iff P o.checks.weight o.checks.weight_nonneg]
  exact ⟨ψ, hn, fun i _ ↦ hψ i⟩

/-- Exact completeness on the swap-sampler host branch (`mode = 0`): for any `H` without a
scalar-one term, with `0 < J` and `4 * b < ⌈√a⌉²`, if `decodeSwapSampler Γ (hostSpec k n H) =
some o` and `groundEnergy (inputHamiltonian H) = 0`, then
`groundEnergy (sampledHamiltonian o.checks) = 0`. -/
theorem host_yes_completeness {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hS : hasScalarOne H = false)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    (o : DecodedHamiltonian) (ho : decodeSwapSampler Γ (hostSpec k n H) = some o) :
    groundEnergy (inputHamiltonian H) = 0 →
      (letI := output_dim_ne_zero o; groundEnergy (sampledHamiltonian o.checks) = 0) := by
  intro he
  rw [groundEnergy_active_eq H hS, active_groundEnergy_zero_iff] at he
  obtain ⟨φ, hn, hφ⟩ := he
  let g := hostShape k n H
  let C := host_coding H hJ hN
  have hv : 0 < g.V := (by decide : 0 < 9).trans_le (host_geometry H hJ hN).2.1
  have hb : 2 ≤ g.b := le_max_left ..
  let : NeZero g.V := ⟨hv.ne'⟩
  let : NeZero g.b := ⟨by omega⟩
  have hterms (T : DataTerm g.a) (hm : T ∈ dataTerms H) :
      (embedProjector T.2.1 T.2.2).1 *ᵥ φ = 0 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
    exact hφ i
  have hout := Option.some.inj (ho.symm.trans (decodeSwapSampler_host_eq H hJ hN))
  subst o
  apply sampled_zero_of_kernel _ (hostWave C φ) (hostWave_ne_zero C hn)
  intro i
  obtain ⟨⟨j, u⟩, rfl⟩ := finProdFinEquiv.surjective (i : Fin (g.V * 12))
  have hm := host_check_matrix g hv hb (Nat.succ_pos _) (pow_pos (by decide) _) (dataTerms H) j u
  apply (congrArg (· *ᵥ hostWave C φ) hm).trans
  by_cases hu : u = 11
  · subst u; exact hostWave_readout C (dataTerms H) φ hterms j
  · exact hostWave_nonReadout C (dataTerms H) φ j u hu

end CombinatorialSoundness.SwapSampler

end
