/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.Symmetry
import Mathlib.Data.Nat.BinaryRec
import Mathlib.GroupTheory.Perm.Support

/-!
# Intact readout compression and common logical witness extraction

This module constructs a single nonzero pure logical state `φ : (Fin g.a → Fin 2) → ℂ` from a
fixed nonzero configuration `x` of a host wavefunction `ψ` that passes all checks on a giant
intact component `C`, and proves that `φ` lies simultaneously in the kernel of every input term
whose operands are all accessible (`common_witness_extraction`).

## Role in the argument

`SwapSampler.Host.Symmetry` provides full symmetric-group invariance on `IntactSlot g C` and
injective intact addressing on any nonzero branch `ψ x ≠ 0`. This module converts that symmetry
and the local erasure-readout checks (`tag = 11`) on `C` into a common logical witness `φ`,
which `SwapSampler.Host.Soundness` then plugs into the active Hamiltonian's Rayleigh quotient to
bound `groundEnergy (activeHamiltonian H)` by the number of terms touching inaccessible sources.

## Mathematical objects and key proof ideas

- **Fixed per-qubit lane routing (`IntactRoutes`, `routes_exist`)**: on the fixed address branch
  `x`, every accessible active qubit `q` has at least `L - L / 4` walk lanes outside
  `missingBuckets g C x`. Choosing one `L - L / 4`-element lane subset `R.mask q` and one intact
  slot `R.slot q w` per surviving lane once and for all avoids any term-dependent choices.
  Because `unwalkNat` determines `q` from `(addr, w)`, distinct qubits own pairwise disjoint
  `(position, lane)` pairs (`IntactRoutes.owner_unique`).
- **Coherent spectator section (`IntactRoutes.sectionBits`, `IntactRoutes.branch`)**: for each
  qubit `q`, decoding its canonical lane payload via `R.decode q` defines a branch seed bit
  `R.logicalSeed q`. Varying only the decoded first bit while holding every other decoded
  spectator bit, all unowned lanes, all addresses, and all selectors fixed at `x` yields a map
  `z ↦ R.branch z` satisfying `R.branch R.logicalSeed = x` (`branch_seed`). Hence the pure
  logical slice `φ z = ψ (R.branch z)` is automatically nonzero (`φ R.logicalSeed = ψ x ≠ 0`).
- **Simultaneous slot packing (`Placement`, `placement_exists`)**: for any term of arity
  `h ≤ k` with `k * L ≤ b`, all intact slots appearing across the `h` operands have total size
  at most `h * L ≤ b`, so `pack_intact_slots` transports them simultaneously into a single intact
  readout site `A.site ∈ C` via an intact-slot permutation `A.perm`.
- **Readout compression (`Placement.action`, `Placement.fold_replace`, `Placement.staged_replace`,
  `intact_readout_compression`)**: staging the term index and operand masks in site `A.site`'s
  selector (`select_rows`) leaves amplitudes invariant by selector readiness (`tag = 10`) and
  intact symmetry (`intact_component_symmetry`), and triggers the exact readout block
  `hostPull (hostFold g A.plans) (embedProjector (A.place hp) P)`. Because varying the `h`
  logical operand bits via `replacePorts op z y` changes only the `h` decoded target wires
  `A.place hp i` while holding every other site and wire fixed, passing tag `11` at `A.site`
  forces `embedOperator op P.1 *ᵥ φ = 0` for every accessible term simultaneously.

## Main declarations

- `IntactRoutes`: global choice of surviving lane masks and intact slots per active qubit on a
  fixed nonzero address branch.
- `Placement`: witness packing all surviving operand slots of one input term into a single intact
  readout site.
- `common_witness_extraction`: existence of a single nonzero logical witness `φ` annihilated by
  every accessible term's embedded projector.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian
open scoped Matrix

noncomputable section

variable {g : HostShape}

section Routing

variable {C : Finset (Fin g.V)} {x : g.Config}

/-- Fixed global routing table on an intact address branch `x`, choosing one surviving lane mask
and one intact slot per selected lane once for each active qubit `q`. -/
structure IntactRoutes (g : HostShape) (C : Finset (Fin g.V)) (x : g.Config) where
  /-- Surviving share-lane mask chosen for each active qubit `q`. -/
  mask : Fin g.a → Finset (Fin g.L)
  /-- Intact slot for `(q, w)`, required to carry that share only when `w ∈ mask q`. -/
  slot : Fin g.a → Fin g.L → IntactSlot g C
  /-- Soundness of each chosen route: for `w ∈ mask q`, `slot q w` carries an address `< g.N`
  that unwalks along `w` back to `q`. -/
  back : ∀ q w, w ∈ mask q →
    (globalAddr g x (slot q w)).val < g.N ∧
      unwalkNat g.side g.p (globalAddr g x (slot q w)).val w.val = q.val

-- Every accessible active qubit retains at least `g.L - g.L / 4` intact lanes, yielding an
-- `IntactRoutes` table of exact mask cardinality on all accessible sources.
private theorem routes_exist (hs : 0 < g.side) (ha : g.a ≤ g.N) (hL : g.L = 16 ^ g.p)
    (hC : C.Nonempty) [NeZero g.b] :
    ∃ R : IntactRoutes g C x, ∀ q : Fin g.a,
      accessible g.side hs g.p (missingBuckets g C x) (q.castLE ha) →
        (R.mask q).card = g.L - g.L / 4 := by
  classical
  let T := missingBuckets g C x
  let avail (q : Fin g.a) := Finset.univ.filter fun w : Fin g.L ↦
    walkFin g.side hs g.p w.val (q.castLE ha) ∉ T
  have count (q : Fin g.a) (hq : accessible g.side hs g.p T (q.castLE ha)) :
      g.L - g.L / 4 ≤ (avail q).card := by
    let F (m : ℕ) := (Finset.univ.filter fun w : Fin m ↦
      walkFin g.side hs g.p w.val (q.castLE ha) ∉ T).card
    change g.L - g.L / 4 ≤ F g.L
    rw [hL]
    apply hq.trans (le_of_eq ?_)
    apply congrArg Finset.card
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl'
  have sel (q : Fin g.a) : ∃ K ⊆ avail q, accessible g.side hs g.p T (q.castLE ha) →
      K.card = g.L - g.L / 4 := by
    by_cases h : accessible g.side hs g.p T (q.castLE ha)
    · obtain ⟨K, hK, hcard⟩ := Finset.exists_subset_card_eq (count q h)
      exact ⟨K, hK, fun _ ↦ hcard⟩
    · exact ⟨∅, Finset.empty_subset _, fun h' ↦ (h h').elim⟩
  choose K hsub hcard using sel
  obtain ⟨j, hj⟩ := hC
  have slots (q : Fin g.a) (w : Fin g.L) : ∃ p : IntactSlot g C, w ∈ K q →
      (globalAddr g x p).val < g.N ∧
        unwalkNat g.side g.p (globalAddr g x p).val w.val = q.val := by
    by_cases hw : w ∈ K q
    · have hnot := (Finset.mem_filter.mp (hsub q hw)).2
      let v := walkFin g.side hs g.p w.val (q.castLE ha)
      have h : ∃ p : IntactSlot g C, (globalAddr g x p).val = v.val := by
        by_contra hn
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
      obtain ⟨p, hp⟩ := h
      refine ⟨p, fun _ ↦ ?_⟩
      rw [hp]
      exact ⟨v.isLt, (unwalkNat_eq_iff hs g.p w.val (q.castLE ha) v).mpr rfl⟩
    · exact ⟨⟨(j, 0), hj⟩, fun h ↦ (hw h).elim⟩
  choose slot back using slots
  exact ⟨⟨K, slot, back⟩, hcard⟩

-- Canonical increasing list of lanes belonging to a finset mask `K`.
private def orderedMask {L : ℕ} (K : Finset (Fin L)) : List (Fin L) :=
  (List.finRange L).filter fun w ↦ decide (w ∈ K)

private theorem orderedMask_mem {L : ℕ} (K : Finset (Fin L)) (w : Fin L) :
    w ∈ orderedMask K ↔ w ∈ K := by simp [orderedMask]

private theorem orderedMask_length {L : ℕ} (K : Finset (Fin L)) :
    (orderedMask K).length = K.card := by
  have hn : (orderedMask K).Nodup := (List.nodup_finRange L).filter _
  rw [← List.toFinset_card_of_nodup hn]
  congr 1
  ext w
  exact List.mem_toFinset.trans (orderedMask_mem K w)

-- Pack an `n`-bit boolean predicate into a natural number `< 2 ^ n`.
private theorem pack_bits (n : ℕ) (f : ℕ → Bool) :
    ∃ b < 2 ^ n, ∀ i < n, b.testBit i = f i := by
  induction n generalizing f with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb, he⟩ := ih (fun i ↦ f (i + 1))
    refine ⟨Nat.bit (f 0) b, ?_, ?_⟩
    · cases h : f 0 <;> simp only [Nat.bit_true, Nat.bit_false, pow_succ] <;> omega
    · intro i hi
      cases i with
      | zero => exact Nat.testBit_bit_zero _ _
      | succ i => exact (Nat.testBit_bit_succ ..).trans (he i (by omega))

-- Synthesize a site selector `s` encoding term index `idx` in its low `g.nIdx` bits and each
-- operand's mask `K i` in disjoint `g.L`-bit rows above it.
private theorem select_rows {h : ℕ} (hk : h ≤ g.k) (hL : 0 < g.L) (idx : Fin g.J)
    (K : Fin h → Finset (Fin g.L)) :
    ∃ s : g.Sel, s.val % 2 ^ g.nIdx = idx.val ∧ ∀ i : Fin h,
      hostKept g s.val i.val = orderedMask (K i) := by
  classical
  let bit (j : ℕ) := decide (∃ (i : Fin h) (w : Fin g.L), j = i.val * g.L + w.val ∧ w ∈ K i)
  obtain ⟨a, ha, he⟩ := pack_bits (g.k * g.L) bit
  have hidx : idx.val < 2 ^ g.nIdx := idx.isLt.trans_le (le_pow_ceilLog g.J)
  let s := 2 ^ g.nIdx * a + idx.val
  have hs : s < 2 ^ g.selBits := by
    rw [HostShape.selBits, pow_add]
    have := Nat.mul_le_mul_left (2 ^ g.nIdx) (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at this
    dsimp [s]; omega
  refine ⟨⟨s, hs⟩, by simp [s, Nat.mod_eq_of_lt hidx], fun i ↦ ?_⟩
  unfold hostKept orderedMask
  apply List.filter_congr
  intro w _
  have bound : i.val * g.L + w.val < g.k * g.L := by
    have := Nat.mul_le_mul_right g.L ((Nat.succ_le_of_lt i.isLt).trans hk)
    rw [Nat.succ_mul] at this; omega
  simp only [s, Nat.testBit_two_pow_mul_add _ hidx, Nat.add_assoc,
    Nat.not_lt_of_ge (Nat.le_add_right ..), ite_false, Nat.add_sub_cancel_left, he _ bound]
  change decide (∃ (l : Fin h) (v : Fin g.L),
    i.val * g.L + w.val = l.val * g.L + v.val ∧ v ∈ K l) = decide (w ∈ K i)
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨l, v, eq, hv⟩
    have rem := congrArg (· % g.L) eq
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt w.isLt,
      Nat.mod_eq_of_lt v.isLt] at rem
    obtain rfl : w = v := Fin.ext rem
    obtain rfl : i = l := Fin.ext (Nat.eq_of_mul_eq_mul_right hL (Nat.add_right_cancel eq))
    exact hv
  · exact fun hw ↦ ⟨i, w, rfl, hw⟩

end Routing

section Payload

variable {C : Finset (Fin g.V)} {x : g.Config} [NeZero g.b] [NeZero g.L] [NeZero g.d]

-- Payload wire list for mask `K` when lane `w` resides at local slot `f w`.
private def laneWires (g : HostShape) (K : Finset (Fin g.L)) (f : Fin g.L → Fin g.b) :
    List g.W := hostWireList g ((orderedMask K).map fun w ↦ (f w, w))

omit [NeZero g.b] [NeZero g.L] [NeZero g.d] in
private theorem laneWires_mem (K : Finset (Fin g.L)) (f : Fin g.L → Fin g.b) (v : g.W) :
    v ∈ laneWires g K f ↔ v.2.1 ∈ K ∧ v.1 = f v.2.1 := by
  obtain ⟨j, w, d⟩ := v
  simp only [laneWires, hostWireList, List.mem_flatMap, List.mem_map, orderedMask_mem,
    List.mem_finRange, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨_, ⟨w', hw', rfl⟩, d', eq, rfl, rfl⟩
    exact ⟨hw', eq.symm⟩
  · rintro ⟨hw, rfl⟩
    exact ⟨_, ⟨w, hw, rfl⟩, d, rfl, rfl, rfl⟩

-- Involutive wire relabeling moving each lane `w` between canonical slot `0` and local slot `f w`.
private def laneRename (g : HostShape) [NeZero g.b] (f : Fin g.L → Fin g.b) : Equiv.Perm g.W where
  toFun v := (Equiv.swap 0 (f v.2.1) v.1, v.2)
  invFun v := (Equiv.swap 0 (f v.2.1) v.1, v.2)
  left_inv v := by simp
  right_inv v := by simp

omit [NeZero g.L] [NeZero g.d] in
private theorem laneWires_rename (K : Finset (Fin g.L)) (f : Fin g.L → Fin g.b) :
    laneWires g K f = (laneWires g K (fun _ ↦ 0)).map (laneRename g f) := by
  simp [laneWires, hostWireList, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, laneRename]

namespace IntactRoutes

variable (R : IntactRoutes g C x)

private def canonical (q : Fin g.a) := laneWires g (R.mask q) fun _ ↦ 0

private def firstWire (q : Fin g.a) : g.W := (R.canonical q).headD (0, 0, 0)

private def decode (q : Fin g.a) := decodeLanesPerm g.d g.L g.modulus
  ((orderedMask (R.mask q)).map Fin.val) (R.canonical q)

private def initial (q : Fin g.a) (v : g.W) := globalPayload g x (R.slot q v.2.1) v.2.1 v.2.2

private def logicalSeed (q : Fin g.a) := R.decode q (R.initial q) (R.firstWire q)

-- Vary only the decoded first bit of qubit `q`, holding every other decoded coordinate fixed at
-- its branch value from `x`.
private def sectionBits (q : Fin g.a) (v : Fin 2) : g.W → Fin 2 :=
  (R.decode q).symm (Function.update (R.decode q (R.initial q)) (R.firstWire q) v)

private theorem section_seed (q : Fin g.a) : R.sectionBits q (R.logicalSeed q) = R.initial q := by
  simp [sectionBits, logicalSeed]

private theorem decoded_section (q : Fin g.a) (v : Fin 2) :
    R.decode q (R.sectionBits q v) =
      Function.update (R.decode q (R.initial q)) (R.firstWire q) v :=
  (R.decode q).apply_symm_apply _

-- Qubit `q` owns `(p, w)` when `w ∈ R.mask q` and `p` is the intact slot chosen for `(q, w)`.
private def Owns (q : Fin g.a) (p : g.Position) (w : Fin g.L) : Prop :=
  w ∈ R.mask q ∧ (R.slot q w).val = p

-- Unwalking the address at `p` along `w` uniquely determines the owning qubit `q`.
omit [NeZero g.b] [NeZero g.L] [NeZero g.d] in
private theorem owner_unique {q r : Fin g.a} {p : g.Position} {w : Fin g.L}
    (hq : R.Owns q p w) (hr : R.Owns r p w) : q = r := by
  have he := (R.back q w hq.1).2
  rw [hq.2, ← hr.2, (R.back r w hr.1).2] at he
  exact Fin.ext he.symm

-- Payload bit at `(p, w, d)` along the logical section `z`: governed by `R.sectionBits q (z q)`
-- when `(p, w)` is owned by `q`, and fixed at `x`'s payload otherwise.
private def varies (z : Fin g.a → Fin 2) (p : g.Position) (w : Fin g.L) (d : Fin g.d) :
    Fin 2 := by
  classical
  exact if h : ∃ q, R.Owns q p w then R.sectionBits h.choose (z h.choose) (0, w, d)
    else globalPayload g x p w d

private theorem varies_owned (z : Fin g.a → Fin 2) {q : Fin g.a} {p : g.Position} {w : Fin g.L}
    (hw : R.Owns q p w) (d : Fin g.d) :
    R.varies z p w d = R.sectionBits q (z q) (0, w, d) := by
  classical
  have he : ∃ q, R.Owns q p w := ⟨q, hw⟩
  rw [varies, dite_eq_left he, R.owner_unique he.choose_spec hw]

private theorem varies_congr {z y : Fin g.a → Fin 2} {p : g.Position} {w : Fin g.L}
    (he : ∀ q, R.Owns q p w → z q = y q) (d : Fin g.d) :
    R.varies z p w d = R.varies y p w d := by
  unfold varies
  split
  · rename_i h
    rw [he _ h.choose_spec]
  · rfl

private theorem varies_seed (p : g.Position) (w : Fin g.L) (d : Fin g.d) :
    R.varies R.logicalSeed p w d = globalPayload g x p w d := by
  unfold varies
  split
  · rename_i h
    rw [R.section_seed]
    change globalPayload g x (R.slot h.choose w) w d = _
    rw [h.choose_spec.2]
  · rfl

-- Full host configuration parameterized by logical assignment `z`, keeping all addresses,
-- selectors, and unowned payload coordinates fixed at the original branch `x`.
private def branch (z : Fin g.a → Fin 2) : g.Config :=
  (globalEquiv g).symm (fun p ↦ (hostSlotSplit g).symm (R.varies z p, globalAddr g x p),
    globalSel g x)

private theorem branch_addr (z : Fin g.a → Fin 2) (p : g.Position) :
    globalAddr g (R.branch z) p = globalAddr g x p := by
  simp [globalAddr, globalSlots, branch]

private theorem branch_payload (z : Fin g.a → Fin 2) (p : g.Position) :
    globalPayload g (R.branch z) p = R.varies z p := by
  simp [globalPayload, globalSlots, branch]

-- Evaluating the logical section at `R.logicalSeed` recovers the original nonzero branch `x`.
private theorem branch_seed : R.branch R.logicalSeed = x := by
  apply (globalEquiv g).injective
  simp only [branch, Equiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  funext p
  apply (hostSlotSplit g).injective
  rw [Equiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  exact funext fun w ↦ funext fun d ↦ R.varies_seed p w d

end IntactRoutes

end Payload

section Compression

variable {C : Finset (Fin g.V)} {x : g.Config} {h : ℕ} {R : IntactRoutes g C x}
variable {op : Fin h ↪ Fin g.a}

/-- Witness transporting all intact slots supporting the operands `op : Fin h ↪ Fin g.a` into a
single intact readout site `site ∈ C`. Because whole slots are permuted, any address shared by
multiple operand lanes consumes only one local slot. -/
structure Placement (R : IntactRoutes g C x) (op : Fin h ↪ Fin g.a) where
  /-- Intact host vertex receiving all slots of the operand family. -/
  site : Fin g.V
  /-- Proof that the chosen readout site lies in the intact component `C`. -/
  mem : site ∈ C
  /-- Permutation of intact slots packing the operands' surviving slots into `site`. -/
  perm : Equiv.Perm (IntactSlot g C)
  /-- Packing guarantee: every retained lane `w ∈ R.mask (op i)` lands at `site` under `perm`. -/
  packed : ∀ i w, w ∈ R.mask (op i) → (perm (R.slot (op i) w)).val.1 = site

-- Whenever `h * g.L ≤ g.b`, the union of intact slots across the `h` operands fits in one site.
private theorem placement_exists (R : IntactRoutes g C x) (op : Fin h ↪ Fin g.a)
    (hC : C.Nonempty) (hcap : h * g.L ≤ g.b) : Nonempty (Placement R op) := by
  obtain ⟨j, hj⟩ := hC
  let row (i : Fin h) := (R.mask (op i)).image (R.slot (op i))
  let s := Finset.univ.biUnion row
  have hc : s.card ≤ g.b := by
    refine (Finset.card_biUnion_le_card_mul _ _ g.L (fun i _ ↦ ?_)).trans ?_
    · exact Finset.card_image_le.trans ((R.mask (op i)).card_le_univ.trans_eq (Fintype.card_fin _))
    · simpa only [Finset.card_univ, Fintype.card_fin] using hcap
  obtain ⟨σ, hσ⟩ := pack_intact_slots hj s hc
  exact ⟨⟨j, hj, σ, fun i w hw ↦ hσ _ (Finset.mem_biUnion.mpr
    ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩)⟩⟩

private theorem flat_coords (y : g.Config) (j : Fin g.V) :
    hostFlat g (y j) = (fun v ↦ globalPayload g y (j, v.1) v.2.1 v.2.2,
      fun r ↦ globalAddr g y (j, r), globalSel g y j) := rfl

private theorem flat_selector (y : g.Config) (j : Fin g.V) (s : g.Sel) :
    hostFlat g (updateSiteSelector g y j s j) =
      ((hostFlat g (y j)).1, (hostFlat g (y j)).2.1, s) := by
  simp [updateSiteSelector, hostFlat]

private theorem globalPayload_perm (σ : Equiv.Perm g.Position) (y : g.Config) (p : g.Position) :
    globalPayload g (permHostConfig g σ y) p = globalPayload g y (σ.symm p) := by
  simp [globalPayload]

namespace Placement

variable (A : Placement R op)

private def move : Equiv.Perm g.Position :=
  Equiv.Perm.ofSubtype (p := fun p : g.Position ↦ p.1 ∈ C) A.perm

private def atSlot (i : Fin h) (w : Fin g.L) : Fin g.b := (A.perm (R.slot (op i) w)).val.2

private def addr (r : Fin g.b) := globalAddr g x (A.move.symm (A.site, r))

private theorem pre_atSlot (i : Fin h) (w : Fin g.L) (hw : w ∈ R.mask (op i)) :
    A.move.symm (A.site, A.atSlot i w) = (R.slot (op i) w).val := by
  apply A.move.symm_apply_eq.mpr
  rw [move, Equiv.Perm.ofSubtype_apply_coe]
  exact Prod.ext (A.packed i w hw).symm rfl

private theorem mem_pre (r : Fin g.b) : (A.move.symm (A.site, r)).1 ∈ C := by
  have he : A.move.symm (A.site, r) = (A.perm.symm ⟨(A.site, r), A.mem⟩).val := by
    apply A.move.symm_apply_eq.mpr
    rw [move, Equiv.Perm.ofSubtype_apply_coe, Equiv.apply_symm_apply]
  rw [he]; exact (A.perm.symm ⟨(A.site, r), A.mem⟩).prop

private theorem owns_iff_mem (i : Fin h) (v : g.W) :
    R.Owns (op i) (A.move.symm (A.site, v.1)) v.2.1 ↔
      v ∈ laneWires g (R.mask (op i)) (A.atSlot i) := by
  rw [laneWires_mem]
  refine ⟨fun ho ↦ ⟨ho.1, ?_⟩, fun hv ↦ ⟨hv.1, ?_⟩⟩
  · have he := (A.move.eq_symm_apply.mp ho.2)
    simpa only [move, Equiv.Perm.ofSubtype_apply_coe, atSlot] using (congrArg Prod.snd he).symm
  · rw [hv.2, A.pre_atSlot i _ hv.1]

-- Because intact addresses are globally injective on `C`, `hostFetch` at the packed site `A.site`
-- uniquely recovers `(A.atSlot i w, w)` for every retained lane `w ∈ R.mask (op i)`.
private theorem fetch (hs : 0 < g.side)
    (hinj : Function.Injective (fun p : IntactSlot g C ↦ globalAddr g x p.val))
    (i : Fin h) (w : Fin g.L) (hw : w ∈ R.mask (op i)) :
    hostFetch g A.addr (op i) w = some (A.atSlot i w, w) := by
  let f (r : Fin g.b) := decide ((A.addr r).val < g.N) &&
    (unwalkNat g.side g.p (A.addr r).val w.val == (op i).val)
  have he (r : Fin g.b) : f r = true ↔ r = A.atSlot i w := by
    simp only [f, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    have hb := R.back (op i) w hw
    constructor
    · rintro ⟨hr, hq⟩
      have eq : (A.addr r).val = (globalAddr g x (R.slot (op i) w)).val := by
        rw [← walkNat_unwalkNat hs g.p w.val hr, hq, ← hb.2,
          walkNat_unwalkNat hs g.p w.val hb.1]
      have h := hinj (a₁ := ⟨A.move.symm (A.site, r), A.mem_pre r⟩) (a₂ := R.slot (op i) w)
        (Fin.ext eq)
      have hh := congrArg (fun p : IntactSlot g C ↦ (A.move p.val).2) h
      simpa only [Equiv.apply_symm_apply, move, Equiv.Perm.ofSubtype_apply_coe, atSlot] using hh
    · rintro rfl
      simpa only [addr, A.pre_atSlot i w hw] using hb
  have hf : (List.finRange g.b).filter f = [A.atSlot i w] := by
    apply List.Perm.eq_singleton
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (by simp)).mpr
    intro r
    simp [he]
  change (match (List.finRange g.b).filter f with
    | [r] => some (r, w)
    | _ => none) = _
  rw [hf]

variable [NeZero g.b] [NeZero g.L] [NeZero g.d]

private def localBits (z : Fin g.a → Fin 2) (v : g.W) :=
  R.varies z (A.move.symm (A.site, v.1)) v.2.1 v.2.2

-- Configuration obtained from `R.branch z` by applying `A.move` and setting `A.site`'s selector
-- to `s`.
private def staged (s : g.Sel) (z : Fin g.a → Fin 2) : g.Config :=
  updateSiteSelector g (permHostConfig g A.move (R.branch z)) A.site s

private theorem staged_flat (s : g.Sel) (z : Fin g.a → Fin 2) :
    hostFlat g (A.staged s z A.site) = (A.localBits z, A.addr, s) := by
  rw [staged, flat_selector, flat_coords]
  simp only [globalPayload_perm, IntactRoutes.branch_payload, Prod.mk.injEq, and_true]
  refine ⟨rfl, ?_⟩
  apply funext
  intro r
  simp only [globalAddr, globalSlots_perm]
  exact R.branch_addr z _

private def renamed (i : Fin h) : Equiv.Perm g.W := laneRename g (A.atSlot i)

private def port (i : Fin h) : g.W := A.renamed i (R.firstWire (op i))

private def ws (i : Fin h) := laneWires g (R.mask (op i)) (A.atSlot i)

private def decoder (i : Fin h) := decodeLanesPerm g.d g.L g.modulus
  ((orderedMask (R.mask (op i))).map Fin.val) (A.ws i)

omit [NeZero g.L] [NeZero g.d] in
private theorem ws_map (i : Fin h) : A.ws i = (R.canonical (op i)).map (A.renamed i) :=
  laneWires_rename _ _

private theorem first_mem (i : Fin h) (hpos : 0 < (R.mask (op i)).card) :
    R.firstWire (op i) ∈ R.canonical (op i) := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hv : (0, w, (0 : Fin g.d)) ∈ R.canonical (op i) :=
    (laneWires_mem _ _ _).mpr ⟨hw, rfl⟩
  unfold IntactRoutes.firstWire
  cases hws : R.canonical (op i) with
  | nil => rw [hws] at hv; contradiction
  | cons a t => exact List.mem_cons_self

private theorem port_mem (i : Fin h) (hpos : 0 < (R.mask (op i)).card) : A.port i ∈ A.ws i := by
  rw [A.ws_map]
  exact List.mem_map_of_mem (first_mem i hpos)

-- Distinct operands `i ≠ j` own disjoint wire lists at `A.site` because `op` is injective.
omit [NeZero g.b] [NeZero g.L] [NeZero g.d] in
private theorem disjoint_ws {i j : Fin h} (hne : i ≠ j) {v : g.W} (hi : v ∈ A.ws i) :
    v ∉ A.ws j := fun hj ↦ hne (op.injective (R.owner_unique ((A.owns_iff_mem i v).mpr hi)
      ((A.owns_iff_mem j v).mpr hj)))

-- On operand `i`'s packed wires, `A.decoder i` recovers the updated canonical decoded vector
-- carrying `z (op i)` at `A.port i` and `x`'s fixed spectator bits elsewhere.
private theorem decoded_bits (z : Fin g.a → Fin 2) (i : Fin h) {v : g.W} (hv : v ∈ A.ws i) :
    A.decoder i (A.localBits z) v =
      (Function.update (R.decode (op i) (R.initial (op i))) (R.firstWire (op i)) (z (op i)))
        ((A.renamed i).symm v) := by
  let rename := (A.renamed i).arrowCongr (Equiv.refl (Fin 2))
  let bits := R.sectionBits (op i) (z (op i))
  have agree (u : g.W) (hu : u ∈ A.ws i) : A.localBits z u = rename bits u := by
    have ho := (A.owns_iff_mem i u).mpr hu
    have hslot := ((laneWires_mem _ _ _).mp hu).2
    change R.varies z _ _ _ = bits ((A.renamed i).symm u)
    rw [R.varies_owned z ho]
    exact congrArg bits (by simp [renamed, laneRename, hslot])
  have he := decodeLanesPerm_eqOn g.d g.L g.modulus
    ((orderedMask (R.mask (op i))).map Fin.val) (A.ws i) _ _ agree v hv
  change A.decoder i (A.localBits z) v = A.decoder i (rename bits) v at he
  rw [he]
  unfold decoder
  rw [A.ws_map, decodeLanesPerm_map]
  change rename (R.decode (op i) (rename.symm (rename bits))) v = _
  rw [rename.symm_apply_apply]
  change R.decode (op i) (R.sectionBits (op i) _) _ = _
  rw [R.decoded_section]

private theorem mapM_prescribed {α β : Type} (ls : List α) (f : α → Option β) (v : α → β)
    (ok : ∀ a ∈ ls, f a = some (v a)) : ls.mapM f = some (ls.map v) := by
  induction ls with
  | nil => rfl
  | cons a t ih => simp only [List.mapM_cons, ok _ List.mem_cons_self,
      ih (fun i hi ↦ ok _ (List.mem_cons_of_mem _ hi)), List.map_cons]; rfl

private theorem plan (s : g.Sel) (i : Fin h) (hs : 0 < g.side)
    (hinj : Function.Injective (fun p : IntactSlot g C ↦ globalAddr g x p.val))
    (hkept : hostKept g s.val i.val = orderedMask (R.mask (op i)))
    (hnum : (R.mask (op i)).card = g.L - g.L / 4) (hp : 0 < (R.mask (op i)).card) :
    hostPlan g (A.addr, s) i.val (op i) = some (A.port i, A.decoder i) := by
  let K := R.mask (op i)
  have he := mapM_prescribed (orderedMask K) (hostFetch g A.addr (op i))
    (fun w ↦ (A.atSlot i w, w)) (fun w hw ↦ A.fetch hs hinj i w ((orderedMask_mem _ _).mp hw))
  have hl : (orderedMask K).length = g.L - g.L / 4 := (orderedMask_length K).trans hnum
  dsimp only [K] at hl he
  unfold hostPlan
  simp only [hkept, hl, guard, ite_true, pure, bind, Option.bind_some, he]
  have hw : ∃ t, A.ws i = A.port i :: t := by
    rw [A.ws_map]
    cases hws : R.canonical (op i) with
    | nil =>
      have hh := first_mem (R := R) (op := op) i hp
      rw [hws] at hh
      contradiction
    | cons a t => simp [port, IntactRoutes.firstWire, hws]
  obtain ⟨t, ht⟩ := hw
  have hfull : hostWireList g ((orderedMask (R.mask (op i))).map fun w ↦ (A.atSlot i w, w)) =
      A.port i :: t := ht
  rw [hfull, decoder, ht]

private def place (hp : ∀ i, 0 < (R.mask (op i)).card) : Fin h ↪ g.W where
  toFun := A.port
  inj' := by
    intro i j he
    by_contra hn
    exact A.disjoint_ws hn (A.port_mem i (hp i)) (he ▸ A.port_mem j (hp j))

private def plans := List.ofFn fun i : Fin h ↦ (A.port i, A.decoder i)

private theorem read_ports {α : Type} [DecidableEq α] (p : Fin h ↪ α) :
    readEmbedding h (List.ofFn p) = some p := by
  have hn := List.nodup_ofFn_ofInjective p.injective
  simp only [readEmbedding, witness, List.length_ofFn, dite_true, hn, pure]
  ext i
  simp

-- Under selector `s` matching `idx` and `R.mask (op i)`, `hostAction` activates the exact
-- conjugated input projector `hostPull (hostFold g A.plans) (embedProjector (A.place hp) P)`.
private theorem action (s : g.Sel) (idx : Fin g.J) (hs : 0 < g.side)
    (hinj : Function.Injective (fun p : IntactSlot g C ↦ globalAddr g x p.val))
    (hidx : s.val % 2 ^ g.nIdx = idx.val) (hk : ∀ i, hostKept g s.val i.val =
      orderedMask (R.mask (op i))) (hn : ∀ i, (R.mask (op i)).card = g.L - g.L / 4)
    (hp : ∀ i, 0 < (R.mask (op i)).card) {terms : List (DataTerm g.a)}
    {P : HostProj (Fin h → Fin 2)} (hrow : terms[idx.val]? = some ⟨h, op, P⟩) :
    hostAction g terms (A.addr, s) =
      some (hostPull (hostFold g A.plans) (embedProjector (A.place hp) P)) := by
  have he : (List.finRange h).mapM (fun i ↦ hostPlan g (A.addr, s) i.val (op i)) =
      some A.plans := by
    rw [plans, List.ofFn_eq_map]
    exact mapM_prescribed _ _ _ (fun i _ ↦ A.plan s i hs hinj (hk i) (hn i) (hp i))
  have hw : A.plans.map Prod.fst = List.ofFn (A.place hp) := by rw [plans, List.map_ofFn]; rfl
  unfold hostAction
  simp only [hidx, hrow, bind, Option.bind_some, he, hw, read_ports]
  rfl

private def run (ls : List (Fin h)) (v : g.W → Fin 2) := ls.foldl (fun w i ↦ A.decoder i w) v

private theorem fold_run (v : g.W → Fin 2) :
    hostFold g A.plans v = A.run (List.finRange h) v := by
  rw [hostFold, plans, List.ofFn_eq_map, List.foldl_map]
  suffices hh : ∀ (ls : List (Fin h)) (e : Equiv.Perm (g.W → Fin 2)),
      (ls.foldl (fun t i ↦ t.trans (A.decoder i)) e) v = A.run ls (e v) by
    exact hh _ _
  intro ls
  induction ls with
  | nil => exact fun _ ↦ rfl
  | cons i t ih => exact fun e ↦ ih (e.trans (A.decoder i))

omit [NeZero g.b] [NeZero g.L] [NeZero g.d] in
private theorem run_off (ls : List (Fin h)) (v : g.W → Fin 2) {w : g.W}
    (hoff : ∀ i ∈ ls, w ∉ A.ws i) : A.run ls v w = v w := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih =>
    change A.run ls (A.decoder i v) w = _
    rw [ih _ (fun l hl ↦ hoff l (List.mem_cons_of_mem _ hl))]
    exact decodeLanesPerm_of_notMem _ _ _ _ _ (hoff _ List.mem_cons_self) _

-- Disjoint operand wire lists ensure each operand's decoder acts independently inside `A.run`.
omit [NeZero g.b] [NeZero g.L] [NeZero g.d] in
private theorem run_on (ls : List (Fin h)) (hn : ls.Nodup) {i : Fin h} (hi : i ∈ ls)
    {w : g.W} (hw : w ∈ A.ws i) (v : g.W → Fin 2) : A.run ls v w = A.decoder i v w := by
  induction ls generalizing v with
  | nil => contradiction
  | cons j ls ih =>
    obtain ⟨hj, hls⟩ := List.nodup_cons.mp hn
    change A.run ls (A.decoder j v) w = _
    rcases List.mem_cons.mp hi with rfl | hi
    · exact A.run_off ls _ (fun l hl ↦ A.disjoint_ws (i := i) (j := l)
        (fun he ↦ hj (he.symm ▸ hl)) hw)
    · rw [ih hls hi]
      exact decodeLanesPerm_eqOn _ _ _ _ _ _ _
        (fun u hu ↦ decodeLanesPerm_of_notMem _ _ _ _ _ (A.disjoint_ws (i := i) (j := j)
          (fun he ↦ hj (he ▸ hi)) hu) v) w hw

private theorem varies_off (z : Fin g.a → Fin 2) (y : Fin h → Fin 2) (p : g.Position)
    (w : Fin g.L) (d : Fin g.d) (hoff : ∀ i, ¬ R.Owns (op i) p w) :
    R.varies (replacePorts op z y) p w d = R.varies z p w d :=
  R.varies_congr (fun q hq ↦ replacePorts_off op z y q (fun ⟨i, hi⟩ ↦ hoff i (hi ▸ hq))) d

-- Replacing the `h` logical bits of `z` along `op` commutes with `hostFold g A.plans`,
-- updating only the `h` target ports `A.place hp` in the decoded site payload.
private theorem fold_replace (hp : ∀ i, 0 < (R.mask (op i)).card)
    (z : Fin g.a → Fin 2) (y : Fin h → Fin 2) :
    hostFold g A.plans (A.localBits (replacePorts op z y)) =
      replacePorts (A.place hp) (hostFold g A.plans (A.localBits z)) y := by
  classical
  funext w
  have on (i : Fin h) (hi : w ∈ A.ws i) (b : Fin g.a → Fin 2) :
      hostFold g A.plans (A.localBits b) w = A.decoder i (A.localBits b) w := by
    rw [A.fold_run]
    exact A.run_on _ (List.nodup_finRange _) (List.mem_finRange i) hi _
  by_cases hit : ∃ i, w = A.place hp i
  · obtain ⟨i, rfl⟩ := hit
    rw [replacePorts_on, on _ (A.port_mem i (hp i))]
    change A.decoder i (A.localBits _) (A.port i) = _
    rw [A.decoded_bits _ _ (A.port_mem i (hp i))]
    change Function.update _ _ _ ((A.renamed i).symm (A.renamed i _)) = _
    rw [Equiv.symm_apply_apply, Function.update_self, replacePorts_on]
  rw [replacePorts_off _ _ _ _ (fun ⟨i, hi⟩ ↦ hit ⟨i, hi.symm⟩)]
  by_cases hs : ∃ i, w ∈ A.ws i
  · obtain ⟨i, hi⟩ := hs
    have hne : (A.renamed i).symm w ≠ R.firstWire (op i) :=
      fun he ↦ hit ⟨i, (A.renamed i).symm_apply_eq.mp he⟩
    rw [on i hi, on i hi, A.decoded_bits _ i hi, A.decoded_bits _ i hi,
      Function.update_of_ne hne, Function.update_of_ne hne]
  · have off (i : Fin h) : w ∉ A.ws i := fun hi ↦ hs ⟨i, hi⟩
    rw [A.fold_run, A.fold_run, A.run_off _ _ (fun i _ ↦ off i),
      A.run_off _ _ (fun i _ ↦ off i)]
    exact varies_off z y _ _ _ (fun i ho ↦ off i ((A.owns_iff_mem i w).mp ho))

-- Because every slot owned by `op i` has been packed into `A.site`, updating `z` along `op`
-- modifies only site `A.site`'s payload register in the staged configuration.
private theorem staged_replace (s : g.Sel) (z : Fin g.a → Fin 2) (y : Fin h → Fin 2) :
    A.staged s (replacePorts op z y) =
      updateSitePayload g (A.staged s z) A.site (A.localBits (replacePorts op z y)) := by
  funext j
  by_cases hj : j = A.site
  · subst j
    apply (hostFlat g).injective
    simp only [updateSitePayload, Function.update_self, Equiv.apply_symm_apply, A.staged_flat]
  · simp only [updateSitePayload, staged, updateSiteSelector, Function.update_of_ne hj]
    apply (hostFlat g).injective
    rw [flat_coords, flat_coords]
    simp only [Prod.mk.injEq, globalPayload_perm, IntactRoutes.branch_payload, globalSel_perm]
    refine ⟨funext (fun v ↦ varies_off z y _ _ _ (fun i ho ↦ ?_)), ?_, ?_⟩
    · have he := A.move.eq_symm_apply.mp ho.2
      have hh := congrArg Prod.fst he
      rw [move, Equiv.Perm.ofSubtype_apply_coe, A.packed i _ ho.1] at hh
      exact hj hh.symm
    · funext r
      simp only [globalAddr, globalSlots_perm]
      exact (R.branch_addr _ _).trans (R.branch_addr _ _).symm
    · simp [IntactRoutes.branch, globalSel]

end Placement

end Compression

section Witness

variable {C B : Finset (Fin g.V)} {x : g.Config} {ht : 0 < g.t} [NeZero g.V] [NeZero g.b]
variable [NeZero g.L] [NeZero g.d] {terms : List (DataTerm g.a)} {ψ : g.Config → ℂ}
variable {h : ℕ} {R : IntactRoutes g C x} {op : Fin h ↪ Fin g.a}

-- Intact readout compression: packing term `idx`'s operands into `A.site` via `A`, staging its
-- selector `s`, and invoking tags `10` and `11` at `A.site` together with intact-component
-- symmetry shows that the logical section `z ↦ ψ (R.branch z)` lies in `ker (embedOperator op P)`.
private theorem intact_readout_compression (A : Placement R op) (idx : Fin g.J)
    (hC : IntactHostComponent g.t ht B C) (hc : 2 ≤ C.card)
    (pass : ∀ j ∈ C, ∀ tag, HostPasses g terms j tag ψ) (hs : 0 < g.side)
    (hinj : Function.Injective (fun p : IntactSlot g C ↦ globalAddr g x p.val)) (hk : h ≤ g.k)
    (hn : ∀ i, (R.mask (op i)).card = g.L - g.L / 4) (P : HostProj (Fin h → Fin 2))
    (hrow : terms[idx.val]? = some ⟨h, op, P⟩) :
    embedOperator op P.1 *ᵥ (fun z ↦ ψ (R.branch z)) = 0 := by
  have hL : 0 < g.L := NeZero.pos _
  have hp (i : Fin h) : 0 < (R.mask (op i)).card := by rw [hn]; omega
  obtain ⟨s, hidx, hmask⟩ := select_rows hk hL idx (fun i ↦ R.mask (op i))
  have hact := A.action s idx hs hinj hidx hmask hn hp hrow
  -- Tag `10` and intact slot symmetry keep `ψ (A.staged s z) = ψ (R.branch z)`.
  have inv (z : Fin g.a → Fin 2) : ψ (A.staged s z) = ψ (R.branch z) := by
    rw [Placement.staged, (host_selector_kernel g terms A.site ψ).mp (pass _ A.mem 10)]
    exact intact_component_symmetry hC hc pass A.perm _
  apply (embed_kernel_replace op P.1 _).mpr
  intro z
  let e := hostFold g A.plans
  let v (w : g.W → Fin 2) := ψ (updateSitePayload g (A.staged s z) A.site w)
  have rejected := (host_readout_kernel g terms A.site ψ).mp (pass _ A.mem 11) (A.staged s z)
    _ (by rw [A.staged_flat]; exact hact)
  have unpulled : embedOperator (A.place hp) P.1 *ᵥ (v ∘ e.symm) = 0 :=
    (pull_kernel e _ v).mp rejected
  have row := (embed_kernel_replace (A.place hp) P.1 _).mp unpulled (e (A.localBits z))
  have fed (y : Fin h → Fin 2) :
      (v ∘ e.symm) (replacePorts (A.place hp) (e (A.localBits z)) y) =
        ψ (R.branch (replacePorts op z y)) := by
    rw [← A.fold_replace hp z y]
    change v (e.symm (e _)) = _
    rw [e.symm_apply_apply]
    change ψ (updateSitePayload g _ _ _) = _
    rw [← A.staged_replace, inv]
  simpa only [fed] using row

/-- Common logical witness extraction: from any nonzero branch `ψ x ≠ 0` of a host state passing
all checks on a connected intact component `C` with `2 ≤ C.card`, there exists a single nonzero
pure logical state `φ : (Fin g.a → Fin 2) → ℂ` simultaneously annihilated by every term in `terms`
whose operands are all accessible relative to `missingBuckets g C x`. -/
theorem common_witness_extraction (hC : IntactHostComponent g.t ht B C) (hc : 2 ≤ C.card)
    (hb : 2 ≤ g.b) (pass : ∀ j ∈ C, ∀ tag, HostPasses g terms j tag ψ) (hx : ψ x ≠ 0)
    (hs : 0 < g.side) (ha : g.a ≤ g.N) (hL : g.L = 16 ^ g.p) (hcap : g.k * g.L ≤ g.b) :
    ∃ φ ≠ (0 : (Fin g.a → Fin 2) → ℂ), ∀ (idx : Fin g.J) (h : ℕ)
      (op : Fin h ↪ Fin g.a) (P : HostProj (Fin h → Fin 2)), h ≤ g.k →
      terms[idx.val]? = some ⟨h, op, P⟩ →
      (∀ i, accessible g.side hs g.p (missingBuckets g C x) ((op i).castLE ha)) →
      embedOperator op P.1 *ᵥ φ = 0 := by
  obtain ⟨R, hR⟩ := routes_exist (x := x) hs ha hL hC.nonempty
  have hinj := (intact_addresses hC hc hb pass x hx).2
  refine ⟨fun z ↦ ψ (R.branch z), ?_, ?_⟩
  · intro he
    have hh := congrFun he R.logicalSeed
    exact hx (by simpa only [R.branch_seed, Pi.zero_apply] using hh)
  · intro idx h op P hk hrow good
    obtain ⟨A⟩ := placement_exists R op hC.nonempty ((Nat.mul_le_mul_right _ hk).trans hcap)
    exact intact_readout_compression A idx hC hc pass hs hinj hk (fun i ↦ hR _ (good i)) P hrow

end Witness

end

end CombinatorialSoundness.SwapSampler

end
