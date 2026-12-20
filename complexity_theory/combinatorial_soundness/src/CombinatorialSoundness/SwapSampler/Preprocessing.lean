/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Hamiltonian.InputHamiltonian
public import CombinatorialSoundness.Hamiltonian.EnergyBounds
public import CombinatorialSoundness.Complexity.IntegerArithmetic
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic.Linarith

/-!
# Active-wire preprocessing and dense reindexing for the swap sampler

This module preprocesses an arbitrary `InputHamiltonianSpec Γ k din n` by separating scalar
empty-support terms from nonempty-support terms and densely reindexing the active qubits.

## Role in the argument

An input Hamiltonian on `n` qubits may contain:

1. zero-arity scalar identity terms (`arity = 0`, `word = [true]`), which immediately force
   `groundEnergy (inputHamiltonian H) ≥ 1`,
2. zero-arity scalar zero terms (`arity = 0`, `word ≠ [true]`), which contribute `0` to the
   unweighted Hamiltonian sum, and
3. idle wires never touched by any nonempty term.

Because the wire count `n` may vastly exceed the number of terms `M`, the swap-sampler reduction
first strips scalar zero rows and idle wires, retaining only the `J = (nonemptyIndices H).length`
nonempty occurrences in input order and the `a = (activeWires H).length` distinct active wires in
strictly increasing order. Both `SwapSampler.Fallback` (small-instance and scalar branches) and
the main swap-sampler host (`SwapSampler.Host.Specification`, `SwapSampler.Host.Completeness`,
and `SwapSampler.Host.Soundness`) operate on this dense `a`-qubit register.

## Mathematical objects and key invariants

- **Scalar priority (`hasScalarOne`)**: if any zero-arity term evaluates to `1`, the reduction
  emits the scalar-identity output (`scalarOne_le_input` certifies ground energy `≥ 1`). If no
  scalar-identity term exists and `nonemptyIndices H` is empty, `inputHamiltonian H` is `0`
  (`groundEnergy_empty`).
- **Dense wire reindexing (`activeWires`, `activeWire`, `reindexedPlace`)**: the active wires are
  computed by taking the union over nonempty occurrences (avoiding an `O(n)` scan) and sorting
  strictly upward. Composing `reindexedPlace H i` with `activeWire H` recovers the original port
  embedding `H.layout.wires i` (`reindexedPlace_trans`).
- **Cardinality and degree bounds**: each term touches at most `k` wires (`activeWires_le_kJ`),
  and each active wire belongs to at most `din + 1` terms (`incident_count_le`), giving
  `J ≤ (din + 1) * a` (`nonemptyIndices_le_degree_mul_active`).
- **Exact spectral preservation**: because the input Hamiltonian is an *unweighted* sum, removing
  idle wires and scalar zero terms preserves the exact ground energy with no renormalization
  (`groundEnergy_active_eq`). When an energy density promise `groundEnergy / H.M = u` is supplied,
  `active_energy_of_density` recovers the active numerator `u * H.M` using the *original* term
  count `H.M`.

## Main declarations

- `hasScalarOne`, `nonemptyIndices`, `termWires`, `activeSet`, `activeWires`: scalar detection
  and active-wire extraction.
- `activeWire`, `reindexedPlace`, `reindexedRow`, `reindexedRows`: dense register embedding and
  compact row serialization.
- `all_reindexed_used`, `activeWires_le_kJ`, `nonemptyIndices_le_degree_mul_active`,
  `padded_square_le`: coverage and quantitative size bounds.
- `scalarOne_le_input`, `groundEnergy_empty`, `input_groundEnergy_zero_iff`: spectral criteria on
  the original `inputHamiltonian`.
- `retainedLiteral`, `activeProjector`, `activeHamiltonian`, `groundEnergy_active_eq`,
  `active_energy_of_density`: dense active Hamiltonian and exact ground-energy equality.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity
open scoped Matrix ComplexOrder

section Preprocess

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Detect whether `H` contains a zero-arity scalar identity term (`arity = 0` and
`word = [true]`). Scalar identity takes priority over both data-carrying branches. -/
@[expose] def hasScalarOne : Bool :=
  (List.finRange H.M).any (fun i ↦ decide ((H.arity i).val = 0 ∧ H.word i = [true]))

/-- Ordered list of term indices in `H` with strictly positive arity. The relative order here is
preserved as the order of the selector's readout blocks. -/
@[expose] def nonemptyIndices : List (Fin H.M) :=
  (List.finRange H.M).filter (fun i ↦ 0 < (H.arity i).val)

/-- Membership criterion for `nonemptyIndices H`: a term index is retained iff its arity is
strictly positive. -/
theorem mem_nonemptyIndices (i : Fin H.M) : i ∈ nonemptyIndices H ↔ 0 < (H.arity i).val := by
  simp [nonemptyIndices, List.mem_finRange]

/-- The retained nonempty term indices contain no duplicates. -/
theorem nonemptyIndices_nodup : (nonemptyIndices H).Nodup := (List.nodup_finRange _).filter _

/-- Finite set of original qubit wires acted upon by term `i`. -/
@[expose] def termWires (i : Fin H.M) : Finset (Fin n) := Finset.univ.map (H.layout.wires i)

/-- Finite set of all active qubit wires touched by at least one nonempty term of `H`. Taking the
union over occurrences avoids scanning all `n` potentially idle wires. -/
@[expose] def activeSet : Finset (Fin n) := (nonemptyIndices H).toFinset.biUnion (termWires H)

/-- Distinct active wire indices in strictly increasing order, matching the active-wire table
serialized in compact swap-sampler specifications. -/
@[expose] def activeWires : List ℕ := ((activeSet H).map Fin.valEmbedding).sort

/-- A natural number `x` appears in `activeWires H` iff some term `i` has a port `j` mapped to
wire `x`. -/
theorem mem_activeWires (x : ℕ) :
    x ∈ activeWires H ↔ ∃ i j, (H.layout.wires i j).val = x := by
  simp only [activeWires, Finset.mem_sort, Finset.mem_map, activeSet, Finset.mem_biUnion,
    List.mem_toFinset, mem_nonemptyIndices, termWires, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, _, j, rfl⟩, rfl⟩
    exact ⟨i, j, rfl⟩
  · rintro ⟨i, j, rfl⟩
    exact ⟨_, ⟨i, Nat.zero_lt_of_lt j.isLt, j, rfl⟩, rfl⟩

/-- `activeWires H` is strictly increasing. -/
theorem activeWires_sorted : (activeWires H).Pairwise (· < ·) :=
  ((activeSet H).map Fin.valEmbedding).sortedLT_sort.pairwise

/-- Every wire index listed in `activeWires H` is strictly less than the ambient wire bound `n`. -/
theorem activeWires_lt {x : ℕ} (hx : x ∈ activeWires H) : x < n := by
  obtain ⟨i, j, rfl⟩ := (mem_activeWires H _).mp hx
  exact (H.layout.wires i j).isLt

/-- The length of `activeWires H` equals the cardinality of `activeSet H`. -/
theorem activeWires_length : (activeWires H).length = (activeSet H).card := by simp [activeWires]

/-- There are at most `n` active wires. -/
theorem activeWires_le_n : (activeWires H).length ≤ n := by
  simpa [activeWires_length] using (activeSet H).card_le_univ

/-- Whenever at least one nonempty-arity term exists, at least one wire is active. -/
theorem activeWires_pos (hJ : 0 < (nonemptyIndices H).length) : 0 < (activeWires H).length := by
  let i := (nonemptyIndices H).get ⟨0, hJ⟩
  have hi := (mem_nonemptyIndices H i).mp (List.get_mem ..)
  exact List.length_pos_of_mem ((mem_activeWires H _).mpr ⟨i, ⟨0, hi⟩, rfl⟩)

/-- Strictly increasing embedding of the dense active register `Fin (activeWires H).length` back
into the original `n`-qubit register `Fin n`. -/
@[expose] def activeWire : Fin (activeWires H).length ↪ Fin n where
  toFun j := ⟨(activeWires H).get j, activeWires_lt H (List.get_mem ..)⟩
  inj' _ _ h := List.nodup_iff_injective_get.mp
    (((activeSet H).map Fin.valEmbedding).sort_nodup (· ≤ ·)) (congrArg Fin.val h)

/-- Port embedding of term `i` into the dense active register `Fin (activeWires H).length`,
preserving the exact port order of `H.layout.wires i`. -/
@[expose] def reindexedPlace (i : Fin H.M) : Fin (H.arity i).val ↪ Fin (activeWires H).length := by
  let f (j : Fin (H.arity i).val) : Fin (activeWires H).length :=
    ⟨(activeWires H).idxOf (H.layout.wires i j).val,
      List.idxOf_lt_length_of_mem ((mem_activeWires H _).mpr ⟨i, j, rfl⟩)⟩
  have hf (j) : activeWire H (f j) = H.layout.wires i j :=
    Fin.ext (List.getElem_idxOf (f j).isLt)
  exact ⟨f, fun j l h ↦ (H.layout.wires i).injective
    ((hf j).symm.trans ((congrArg _ h).trans (hf l)))⟩

/-- Composing the dense port embedding `reindexedPlace H i` with `activeWire H` recovers the
original port embedding `H.layout.wires i`. -/
theorem reindexedPlace_trans (i : Fin H.M) :
    (reindexedPlace H i).trans (activeWire H) = H.layout.wires i := by
  ext j
  exact List.getElem_idxOf ((reindexedPlace H i j).isLt)

/-- Compact numeric row serialized for term `i`: its arity, followed by its dense port indices in
order, followed by its sentinel-packed literal word `packedWord (H.word i)`. -/
@[expose] def reindexedRow (i : Fin H.M) : List ℕ :=
  (H.arity i).val :: (List.finRange (H.arity i).val).map (fun j ↦ (reindexedPlace H i j).val) ++
    [packedWord (H.word i)]

/-- Complete term-row block serialized for a non-scalar swap-sampler specification, retaining all
nonempty-arity occurrences in input order. -/
@[expose] def reindexedRows : List (List ℕ) := (nonemptyIndices H).map (reindexedRow H)

/-- Every dense wire index `0, …, a - 1` is referenced by at least one port in the reindexed
nonempty occurrences, satisfying the decoder's active-wire coverage check. -/
theorem all_reindexed_used : (List.range (activeWires H).length).all
    ((nonemptyIndices H).flatMap (fun i ↦
      (List.finRange (H.arity i).val).map (fun j ↦ (reindexedPlace H i j).val))).contains := by
  rw [List.all_eq_true]
  intro x hx
  let j : Fin (activeWires H).length := ⟨x, List.mem_range.mp hx⟩
  obtain ⟨i, l, hl⟩ := (mem_activeWires H _).mp ((activeWires H).get_mem j)
  have he : reindexedPlace H i l = j := by
    apply (activeWire H).injective
    exact (DFunLike.congr_fun (reindexedPlace_trans H i) l).trans (Fin.ext hl)
  apply List.contains_iff_mem.mpr
  exact List.mem_flatMap.mpr ⟨i, (mem_nonemptyIndices H i).mpr (Nat.zero_lt_of_lt l.isLt),
    List.mem_map.mpr ⟨l, List.mem_finRange _, congrArg Fin.val he⟩⟩

/-- The number of retained nonempty terms is at most the original term count `H.M`. -/
theorem nonemptyIndices_le_M : (nonemptyIndices H).length ≤ H.M := by
  simpa [nonemptyIndices] using List.length_filter_le (fun i ↦ decide (0 < (H.arity i).val))
    (List.finRange H.M)

/-- Because each term has locality at most `k`, the number of active wires is at most
`k * (nonemptyIndices H).length`. -/
theorem activeWires_le_kJ : (activeWires H).length ≤ k * (nonemptyIndices H).length := by
  have h := Finset.card_biUnion_le_card_mul (nonemptyIndices H).toFinset (termWires H) k
    (fun i _ ↦ by simpa [termWires] using (Nat.le_of_lt_succ (H.arity i).isLt))
  simpa [activeWires_length, activeSet, List.toFinset_card_of_nodup (nonemptyIndices_nodup H),
    Nat.mul_comm] using h

/-- At most `din + 1` terms of `H` can contain any single qubit wire `x`, because all other terms
sharing `x` with one chosen incident term are distinct neighbors in the interaction graph. -/
theorem incident_count_le (x : Fin n) :
    (Finset.univ.filter (fun i ↦ x ∈ termWires H i)).card ≤ din + 1 := by
  classical
  let s := Finset.univ.filter (fun i ↦ x ∈ termWires H i)
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi⟩ := hs
    have hb : s.erase i ⊆ (Finset.univ.erase i).filter (fun j ↦
        ¬ Disjoint (termWires H i) (termWires H j)) := by
      intro j hj
      obtain ⟨hne, hj⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
        Finset.not_disjoint_iff.mpr ⟨x, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩⟩
    have h := (Finset.card_le_card hb).trans (H.layout.degree_le i)
    rw [Finset.card_erase_of_mem hi] at h
    change s.card ≤ din + 1
    omega
  · change s.card ≤ din + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

/-- Bounding each wire's incident terms by `din + 1` shows that the number of nonempty terms is
at most `(din + 1) * (activeWires H).length`. -/
theorem nonemptyIndices_le_degree_mul_active :
    (nonemptyIndices H).length ≤ (din + 1) * (activeWires H).length := by
  classical
  let s := (nonemptyIndices H).toFinset
  let fibers := fun x ↦ Finset.univ.filter (fun i ↦ x ∈ termWires H i)
  -- Assign each nonempty term to the fiber of its first port wire in `activeSet H`.
  have hs : s ⊆ (activeSet H).biUnion fibers := by
    intro i hi
    have hi' := (mem_nonemptyIndices H i).mp (List.mem_toFinset.mp hi)
    let j : Fin (H.arity i).val := ⟨0, hi'⟩
    have hj : H.layout.wires i j ∈ termWires H i := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_biUnion.mpr ⟨i, hi, hj⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have h := (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ (din + 1)
    (fun x _ ↦ incident_count_le H x))
  simpa [s, List.toFinset_card_of_nodup (nonemptyIndices_nodup H), activeWires_length,
    Nat.mul_comm] using h

/-- Corollary: the number of nonempty terms is at most `(din + 1) * n`. -/
theorem nonemptyIndices_le_degree_mul_n : (nonemptyIndices H).length ≤ (din + 1) * n :=
  (nonemptyIndices_le_degree_mul_active H).trans (Nat.mul_le_mul_left _ (activeWires_le_n H))

/-- Corollary: the number of active wires is at most `k * H.M`. -/
theorem activeWires_le_kM : (activeWires H).length ≤ k * H.M :=
  (activeWires_le_kJ H).trans (Nat.mul_le_mul_left _ (nonemptyIndices_le_M H))

/-- The padded square grid size `⌈√a⌉²` of active wires is at most `4 * (k * H.M)`. -/
theorem padded_square_le (hJ : 0 < (nonemptyIndices H).length) :
    ceilRoot (activeWires H).length ^ 2 ≤ 4 * (k * H.M) :=
  (ceilRoot_sq_le _ (activeWires_pos H hJ)).trans (Nat.mul_le_mul_left _ (activeWires_le_kM H))

/-- Characterization of `hasScalarOne H = true` as the existence of a zero-arity term whose
literal word is `[true]`. -/
theorem scalarOne_iff : hasScalarOne H = true ↔ ∃ i, (H.arity i).val = 0 ∧ H.word i = [true] := by
  simp [hasScalarOne, List.any_eq_true, List.mem_finRange]

/-- When `hasScalarOne H = false`, every zero-arity term of `H` evaluates to the zero projector. -/
theorem scalarZero_term (h : hasScalarOne H = false) {i : Fin H.M} (hi : (H.arity i).val = 0) :
    (inputProjector H i).1 = 0 := by
  have hw : H.word i ≠ [true] := fun he ↦ by
    have := (scalarOne_iff H).mpr ⟨i, hi, he⟩
    simp_all
  simp [inputProjector, hi, hw]

/-- Any scalar identity term forces the unweighted input ground energy to be at least `1`. -/
theorem scalarOne_le_input (h : hasScalarOne H = true) : 1 ≤ groundEnergy (inputHamiltonian H) := by
  obtain ⟨i, hi, hw⟩ := (scalarOne_iff H).mp h
  have hP : (inputProjector H i).1 = 1 := by simp [inputProjector, hi, hw]
  apply (le_groundEnergy_iff _ _).mpr
  change ((∑ j, (inputProjector H j).1) - (1 : ℝ) • 1).PosSemidef
  rw [one_smul, ← hP, ← Finset.sum_erase_add _ _ (Finset.mem_univ i), add_sub_cancel_right]
  exact Matrix.posSemidef_sum _ fun j _ ↦ projector_posSemidef (inputProjector H j).2

/-- When `H` has neither a scalar identity term nor any nonempty-arity term, `inputHamiltonian H`
is the zero operator. -/
theorem inputHamiltonian_empty (h : hasScalarOne H = false) (hJ : (nonemptyIndices H).length = 0) :
    (inputHamiltonian H).1 = 0 := by
  change (∑ i, (inputProjector H i).1) = 0
  apply Finset.sum_eq_zero
  intro i _
  apply scalarZero_term H h
  by_contra! hi
  have hm := (mem_nonemptyIndices H i).mpr (Nat.pos_of_ne_zero hi)
  simp [(List.length_eq_zero_iff.mp hJ)] at hm

/-- When `H` has neither a scalar identity term nor any nonempty-arity term, its ground-state
energy is `0`. -/
theorem groundEnergy_empty (h : hasScalarOne H = false) (hJ : (nonemptyIndices H).length = 0) :
    groundEnergy (inputHamiltonian H) = 0 :=
  groundEnergy_of_zero _ (inputHamiltonian_empty H h hJ)

/-- Frustration-free characterization of `inputHamiltonian H`: ground energy is `0` iff some
nonzero state lies in the common kernel of every `inputProjector H i`. -/
theorem input_groundEnergy_zero_iff : groundEnergy (inputHamiltonian H) = 0 ↔
    ∃ v ≠ (0 : (Fin n → Fin 2) → ℂ), ∀ i, (inputProjector H i).1 *ᵥ v = 0 := by
  have he : inputHamiltonian H = weightedProjectors (inputProjector H) (fun _ ↦ 1) := by
    apply Subtype.ext; simp [inputHamiltonian, weightedProjectors]
  rw [he, weightedProjectors_groundEnergy_zero_iff _ _ (fun _ ↦ zero_le_one)]
  simp

/-- Unit-vector version of `input_groundEnergy_zero_iff`: the common zero-energy witness may be
chosen with unit Euclidean norm, even when the projectors do not commute. -/
theorem input_groundEnergy_zero_unit_iff : groundEnergy (inputHamiltonian H) = 0 ↔
    ∃ v : EuclideanSpace ℂ (Fin n → Fin 2), ‖v‖ = 1 ∧ ∀ i, (inputProjector H i).1 *ᵥ ⇑v = 0 := by
  constructor
  · intro hz
    obtain ⟨v, hv, he⟩ := groundEnergy_eigenvector (inputHamiltonian H)
    have hk := psd_sum_kernel (fun i ↦ (inputProjector H i).1) (fun _ ↦ (1 : ℝ))
      (fun i ↦ projector_posSemidef (inputProjector H i).2) (fun _ ↦ zero_le_one) ⇑v
    simp only [one_smul, zero_lt_one, forall_const] at hk
    rw [hz, zero_smul] at he
    exact ⟨v, hv, hk.mp he⟩
  · rintro ⟨v, hv, he⟩
    exact (input_groundEnergy_zero_iff H).mpr ⟨⇑v, (WithLp.ofLp_eq_zero 2).ne.mpr
      (norm_ne_zero_iff.mp (by rw [hv]; norm_num)), he⟩

/-- Local orthogonal projector denoted by the `j`-th nonempty term of `H`, acting on its own
arity register. -/
@[expose] noncomputable def retainedLiteral (j : Fin (nonemptyIndices H).length) :
    let i := (nonemptyIndices H).get j
    {A : QuditOperator 2 (Fin (H.arity i).val) // IsOrthogonalProjector A} := by
  let i := (nonemptyIndices H).get j
  have hp := (mem_nonemptyIndices H i).mp (List.get_mem ..)
  exact Γ.denote (H.arity i).val (H.word i) hp (by simpa [hp.ne'] using H.valid i)

/-- The `j`-th retained local projector embedded onto the dense active data register (without any
selector qubits). -/
@[expose] noncomputable def activeProjector (j : Fin (nonemptyIndices H).length) :
    {A : QuditOperator 2 (Fin (activeWires H).length) // IsOrthogonalProjector A} :=
  embedProjector (reindexedPlace H ((nonemptyIndices H).get j)) (retainedLiteral H j)

/-- Unweighted sum of all `activeProjector H j` on the dense active register. No renormalization
occurs when deleting idle wires and scalar zero rows. -/
@[expose] noncomputable def activeHamiltonian :
    {A : QuditOperator 2 (Fin (activeWires H).length) // A.IsHermitian} :=
  weightedProjectors (activeProjector H) (fun _ ↦ 1)

/-- Frustration-free characterization of `activeHamiltonian H` on the dense active register. -/
theorem active_groundEnergy_zero_iff : groundEnergy (activeHamiltonian H) = 0 ↔
    ∃ v ≠ (0 : (Fin (activeWires H).length → Fin 2) → ℂ),
      ∀ j, (activeProjector H j).1 *ᵥ v = 0 := by
  rw [activeHamiltonian, weightedProjectors_groundEnergy_zero_iff _ _ (fun _ ↦ zero_le_one)]
  simp

/-- Embedding `activeProjector H j` back into the original `n`-qubit register along `activeWire H`
recovers the original `inputProjector` of the corresponding nonempty term. -/
theorem embed_activeProjector (j : Fin (nonemptyIndices H).length) :
    embedOperator (activeWire H) (activeProjector H j).1 =
      (inputProjector H ((nonemptyIndices H).get j)).1 := by
  let i := (nonemptyIndices H).get j
  have hp := (mem_nonemptyIndices H i).mp (List.get_mem ..)
  change embedOperator _ (embedOperator _ (retainedLiteral H j).1) = (inputProjector H i).1
  rw [embedOperator_trans, reindexedPlace_trans]
  simp only [inputProjector, dite_eq_right hp.ne']; rfl

/-- When `hasScalarOne H = false`, embedding `activeHamiltonian H` along `activeWire H` reproduces
the full `inputHamiltonian H` because all omitted indices are zero projectors. -/
theorem embed_activeHamiltonian (h : hasScalarOne H = false) :
    embedOperator (activeWire H) (activeHamiltonian H).1 = (inputHamiltonian H).1 := by
  change embedOperator _ (∑ i, (1 : ℝ) • (activeProjector H i).1) = ∑ i, (inputProjector H i).1
  simp only [one_smul, embedOperator_sum, embed_activeProjector]
  apply Finset.sum_of_injOn (nonemptyIndices H).get
    (List.nodup_iff_injective_get.mp (nonemptyIndices_nodup H)).injOn (fun _ _ ↦ Finset.mem_univ _)
  · intro i _ hi
    apply scalarZero_term H h
    by_contra! hp
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((mem_nonemptyIndices H i).mpr (Nat.pos_of_ne_zero hp))
    exact hi ⟨j, Finset.mem_univ _, hj⟩
  · intro _ _; rfl

/-- Exact spectral preservation under preprocessing: when `hasScalarOne H = false`, deleting idle
wires and scalar zero rows leaves `groundEnergy` unchanged. -/
theorem groundEnergy_active_eq (h : hasScalarOne H = false) :
    groundEnergy (inputHamiltonian H) = groundEnergy (activeHamiltonian H) :=
  groundEnergy_embed _ _ _ (embed_activeHamiltonian H h).symm

/-- Reconstruct the unweighted active ground energy from an energy density promise `u` stated
with respect to the *original* term count `H.M`. -/
theorem active_energy_of_density (h : hasScalarOne H = false) {u : ℝ}
    (hu : groundEnergy (inputHamiltonian H) / H.M = u) :
    groundEnergy (activeHamiltonian H) = u * H.M := by
  rw [← groundEnergy_active_eq H h]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr H.M_pos.ne')).mp hu

end Preprocess

end CombinatorialSoundness.SwapSampler

end
