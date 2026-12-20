/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Preprocessing
public import CombinatorialSoundness.SwapSampler.Schedule
public import CombinatorialSoundness.SwapSampler.Decode
public import CombinatorialSoundness.Hamiltonian.SampledHamiltonian
import Mathlib.Data.List.FinRange

/-!
# Scalar and small one-site fallback outputs of the swap sampler

This module handles the degenerate and small-instance regimes of the swap-sampler reduction, as
well as the shared table-parsing prefix used by both the small one-site branch (`mode = 1`) and
the full swap-sampler host (`mode = 0`).

## Role in the argument

The full swap-sampler host (`mode = 0`) places logical shares across a `t × t` expander grid and
requires the padded active-wire grid `N = ⌈√a⌉²` to exceed `4 * b`, where `b = max 2 (k * swapL n)`
is the per-site slot capacity. Three cases fall outside that regime and are discharged here:

1. **Scalar zero (`mode = 2`, `scalarSpec false`)**: when `hasScalarOne H = false` and there are
   no nonempty-arity terms, `inputHamiltonian H = 0`, and `scalar_zero` certifies that the 1-site,
   1-check, 2-dimensional decoded output has `groundEnergy (sampledHamiltonian o.checks) = 0`.
2. **Scalar identity (`mode = 3`, `scalarSpec true`)**: when `hasScalarOne H = true`,
   `inputHamiltonian H` has ground energy `≥ 1`, and `scalar_certain` certifies that the 1-site,
   1-check, 2-dimensional output achieves `HasCombinatorialEnergy o.checks 1`.
3. **Small fallback (`mode = 1`)**: with no scalar identity, `0 < J` and `⌈√a⌉² ≤ 4 * b`, all
   `a` active qubits fit inside a single qudit of dimension `2^s * 2^a` alongside an `s`-bit
   selector (`s = ceilLog J`). Two checks of equal weight `1/2` — selector uniformity (`ready`)
   and selector-controlled term evaluation (`readout`) — yield exact completeness and `1/2`
   combinatorial soundness (`small_fallback`).

In addition, `parseDataTerm`, `dataTerms`, and `validateTables_canonical` factor out the exact
active-wire and term-row parsing prefix shared with `SwapSampler.Host.Specification`.

## Mathematical objects and key invariants

- **Coherent selector on every data slice**: `smallReadyMatrix s a` projects orthogonal to the
  uniform superposition `|+⟩^⊗s` on each fixed `a`-bit data slice (even when `s = 0`, where the
  projector is `0` and every state is trivially constant across `Fin 1`). Thus its kernel consists
  precisely of lifted data states `dataLift s a φ` (`ready_kernel`).
- **Selector padding preserves the common kernel**: unused selector values have zero readout
  blocks. Under `dataLift`, the common kernel of the active terms corresponds exactly to the
  joint kernel of `ready` and `readout` (`read_lift_kernel`, `pair_kernel_iff`).
- **Half-weight combinatorial soundness**: whenever `groundEnergy (inputHamiltonian H) > 0`, no
  nonzero state lies in the joint kernel of the two checks, so every unit vector violates at least
  one of the two weight-`1/2` checks (`pair_sound`).

## Main declarations

- `scalarSpec`, `scalarOutput`, `decodeSwapSampler_scalar`, `scalar_resources`, `scalar_zero`,
  `scalar_certain`: scalar fallback specifications, decoding, and exact completeness/soundness.
- `output_dim_ne_zero`: `NeZero o.dim` instance witness for any `DecodedHamiltonian`.
- `ceilLog`, `le_pow_ceilLog`: binary selector bit-width `⌈log₂ J⌉`.
- `smallSpec`, `DataTerm`, `witness`, `readIndex`, `readEmbedding`, `parseDataTerm`, `dataTerms`,
  `parse_reindexedRows`, `dataTerms_used`, `singletonId`, `validateTables`,
  `validateTables_canonical`: shared specification parser and canonical decoding lemmas.
- `small_fallback`: end-to-end decoding, resource bounds, exact completeness, and `1/2`
  combinatorial soundness for the small one-site regime.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity
open scoped Matrix

/-- Scalar fallback specification (`mode = 3` for scalar identity, `mode = 2` for scalar zero),
carrying no body blocks. -/
@[expose] def scalarSpec (certain : Bool) : HamiltonianSpec := ⟨if certain then 3 else 2, []⟩

/-- Exact decoded output of `scalarSpec certain` obtained directly from `decodeSwapSampler`
without introducing a fallback default value. -/
@[expose] noncomputable def scalarOutput (Γ : LocalLiteralLanguage) (certain : Bool) :
    DecodedHamiltonian := (decodeSwapSampler Γ (scalarSpec certain)).get (by cases certain <;> rfl)

/-- Decoding `scalarSpec certain` via `decodeSwapSampler` succeeds with `scalarOutput`. -/
theorem decodeSwapSampler_scalar (Γ : LocalLiteralLanguage) (certain : Bool) :
    decodeSwapSampler Γ (scalarSpec certain) = some (scalarOutput Γ certain) := by
  cases certain <;> rfl

/-- Both scalar outputs have one site of dimension `2`. Their stored degree bound is `1`,
although the only check has no neighbors. -/
theorem scalar_resources (Γ : LocalLiteralLanguage) (certain : Bool) :
    (scalarOutput Γ certain).sites = 1 ∧ (scalarOutput Γ certain).dim = 2 ∧
      (scalarOutput Γ certain).degree = 1 := by cases certain <;> exact ⟨rfl, rfl, rfl⟩

/-- Every `DecodedHamiltonian` has nonzero local dimension (`dim ≥ 2`), supplying the `NeZero`
instance required by `groundEnergy`. -/
theorem output_dim_ne_zero (o : DecodedHamiltonian) : NeZero o.dim :=
  ⟨by have := o.checks.dim_ge_two; omega⟩

/-- Exact completeness for the scalar zero output: its sampled Hamiltonian has ground-state
energy `0`. -/
theorem scalar_zero (Γ : LocalLiteralLanguage) :
    let o := scalarOutput Γ false
    letI := output_dim_ne_zero o
    groundEnergy (sampledHamiltonian o.checks) = 0 := by
  let _ := output_dim_ne_zero (scalarOutput Γ false)
  apply groundEnergy_of_zero
  change ∑ _ : Fin 1, (1 : ℝ) • embedOperator (Function.Embedding.refl (Fin 1))
    (0 : QuditOperator 2 (Fin 1)) = 0
  simp [embedOperator]

-- Any embedding `Fin 1 ↪ Fin 1` is the identity, so embedding a 1-site operator leaves it intact.
private theorem oneWire_embed {q : ℕ} (p : Fin 1 ↪ Fin 1) (A : QuditOperator q (Fin 1)) :
    embedOperator p A = A := by
  have hp : p = Function.Embedding.refl _ := DFunLike.ext _ _ fun _ ↦ Subsingleton.elim ..
  subst p
  ext x y
  rw [embedOperator_entry]
  simp [Function.comp_def]

/-- Exact combinatorial soundness for the scalar identity output: every unit state violates the
sole check (total violated weight `1`). -/
theorem scalar_certain (Γ : LocalLiteralLanguage) :
    HasCombinatorialEnergy (scalarOutput Γ true).checks 1 := by
  classical
  change ∀ v : EuclideanSpace ℂ (Fin 1 → Fin 2), ‖v‖ = 1 →
    1 ≤ ∑ _ ∈ Finset.univ.filter (fun _ : Fin 1 ↦
      (embedOperator (Function.Embedding.refl (Fin 1))
        (1 : QuditOperator 2 (Fin 1))).mulVec v ≠ 0),
      (1 : ℝ)
  intro v hv
  have h : ⇑v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
  simp [oneWire_embed, h]

/-- Binary selector width `⌈log₂ J⌉` (with `ceilLog 0 = ceilLog 1 = 0`), matching the selector
register size in `decodeSwapSampler`. -/
@[expose] def ceilLog (J : ℕ) : ℕ := if J ≤ 1 then 0 else (J - 1).log2 + 1

/-- The selector register of width `ceilLog J` has at least `J` computational basis states. -/
theorem le_pow_ceilLog (J : ℕ) : J ≤ 2 ^ ceilLog J := by
  unfold ceilLog
  split
  · simpa
  · have := Nat.lt_log2_self (n := J - 1); omega

/-- Small-instance fallback specification (`mode = 1`). Active wire indices are encoded as
singleton rows `[x]` followed by the compact term-row block `reindexedRows H`. -/
@[expose] def smallSpec {Γ : LocalLiteralLanguage} {din : ℕ} (k n : ℕ)
    (H : InputHamiltonianSpec Γ k din n) : HamiltonianSpec :=
  ⟨1, [[[n, k, (activeWires H).length, (nonemptyIndices H).length, swapP n]],
    (activeWires H).map (fun x ↦ [x]), reindexedRows H, [], [], [], [[3, 0], [4, 0]]]⟩

/-- Typed parse result of one swap-sampler data row: arity `h`, dense port embedding into `Fin a`,
and local orthogonal projector on `h` qubits. -/
abbrev DataTerm (a : ℕ) :=
  (h : ℕ) × (Fin h ↪ Fin a) × {A : QuditOperator 2 (Fin h) // IsOrthogonalProjector A}

/-- Reflect a decidable proposition into `Option (PLift P)`, retaining the proof witness in the
`some` branch. -/
@[expose] def witness (P : Prop) [Decidable P] : Option (PLift P) :=
  if h : P then some ⟨h⟩ else none

/-- Parse a natural number `x` as a bounded port index in `Fin a`. -/
@[expose] def readIndex (a x : ℕ) : Option (Fin a) := if h : x < a then some ⟨x, h⟩ else none

/-- Recover an ordered embedding `Fin n ↪ α` from a duplicate-free list `xs` of length `n`,
preserving port order without sorting. -/
@[expose] def readEmbedding {α : Type} [DecidableEq α] (n : ℕ) (xs : List α) :
    Option (Fin n ↪ α) := do
  let h ← witness (n = xs.length)
  let hn ← witness xs.Nodup
  return ⟨fun i ↦ xs.get (i.cast h.down),
    (List.nodup_iff_injective_get.mp hn.down).comp (finCongr h.down).injective⟩

/-- Named copy of the swap-sampler term-row parser; `small_fallback` and host-decoding theorems
match it definitionally against the parser inside `decodeSwapSampler`. -/
@[expose] noncomputable def parseDataTerm (Γ : LocalLiteralLanguage) (k a : ℕ)
    (row : List ℕ) : Option (DataTerm a) := do
  let h :: tail := row | none
  let positive ← witness (0 < h)
  guard (h ≤ k ∧ tail.length = h + 1)
  let ops ← (tail.take h).mapM (readIndex a)
  let place ← readEmbedding h ops
  let packed ← tail[h]?
  guard (0 < packed)
  let word := (List.range packed.log2).reverse.map packed.testBit
  let x := List.replicate h true ++ (false :: word)
  let ok ← witness (runBitRam Γ.recognizer.prog x
    (Γ.recognizer.C * (x.length + 1) ^ Γ.recognizer.d) = some [true])
  return ⟨h, place, Γ.denote h word positive.down ok.down⟩

-- Pointwise `Option.mapM` reduction over a mapped list.
private theorem mapM_of_pointwise {α β γ : Type} (f : α → β) (g : β → Option γ) (t : α → γ)
    (h : ∀ i, g (f i) = some (t i)) (l : List α) : (l.map f).mapM g = some (l.map t) := by
  rw [List.mapM_map, show g ∘ f = (fun x ↦ pure (t x)) from funext h, List.mapM_pure]; rfl

-- `readEmbedding` inverts `List.ofFn` on any embedding `p : Fin h ↪ α`.
private theorem readEmbedding_ofFn {α : Type} [DecidableEq α] {h : ℕ} (p : Fin h ↪ α) :
    readEmbedding h (List.ofFn p) = some p := by
  have hn := List.nodup_ofFn_ofInjective p.injective
  simp only [readEmbedding, witness, List.length_ofFn, dite_true, hn, pure]
  ext i
  simp

-- Roundtrip proof for `parseDataTerm` on a canonically encoded row.
private theorem parseDataTerm_row (Γ : LocalLiteralLanguage) {k a h : ℕ} (p : Fin h ↪ Fin a)
    (w : List Bool) (hh : 0 < h) (hk : h ≤ k)
    (hv : let x := List.replicate h true ++ (false :: w)
      runBitRam Γ.recognizer.prog x (Γ.recognizer.C * (x.length + 1) ^ Γ.recognizer.d) =
        some [true]) :
    parseDataTerm Γ k a (h :: (List.finRange h).map (fun i ↦ (p i).val) ++ [packedWord w]) =
      some ⟨h, p, Γ.denote h w hh hv⟩ := by
  let xs := (List.finRange h).map (fun i ↦ (p i).val)
  have hl : xs.length = h := by simp [xs]
  have hround := packedWord_roundtrip w
  rw [List.map_reverse] at hround
  have hlen : (packedWord w).log2 = w.length := by simpa using congrArg List.length hround
  rw [hlen] at hround
  have hrec := hv
  simp only [List.length_append, List.length_replicate, List.length_cons] at hrec
  have hm : xs.mapM (readIndex a) = some (List.ofFn p) := by
    rw [List.ofFn_eq_map]
    exact mapM_of_pointwise _ _ _ (fun i ↦ by simp [readIndex, (p i).isLt]) _
  change parseDataTerm Γ k a (h :: xs ++ [packedWord w]) = _
  rw [List.cons_append]
  simp [parseDataTerm, witness, hh, guard, hl, hk, List.take_left' hl, hm, readEmbedding_ofFn,
    packedWord_pos, hround, hlen, hrec]

section Inputs

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- Parsed term table of `H` indexed by the dense selector `0, …, J - 1`, in exactly the
serialized occurrence order. -/
@[expose] noncomputable def dataTerms : List (DataTerm (activeWires H).length) :=
  List.ofFn fun j : Fin (nonemptyIndices H).length ↦
    let i := (nonemptyIndices H).get j
    ⟨(H.arity i).val, reindexedPlace H i, retainedLiteral H j⟩

/-- Parsing the serialized row block `reindexedRows H` with `parseDataTerm` succeeds and yields
`dataTerms H`. -/
theorem parse_reindexedRows :
    (reindexedRows H).mapM (parseDataTerm Γ k (activeWires H).length) = some (dataTerms H) := by
  unfold reindexedRows dataTerms
  conv_lhs => rw [← List.ofFn_get (nonemptyIndices H), List.ofFn_eq_map, List.map_map]
  rw [List.ofFn_eq_map]
  apply mapM_of_pointwise
  intro j
  let i := (nonemptyIndices H).get j
  have hp := (mem_nonemptyIndices H i).mp (List.get_mem ..)
  exact parseDataTerm_row Γ (reindexedPlace H i) (H.word i) hp (Nat.le_of_lt_succ (H.arity i).isLt)
    (by simpa [hp.ne'] using H.valid i)

/-- Every dense active wire index appears in at least one parsed term of `dataTerms H`. -/
theorem dataTerms_used : (List.range (activeWires H).length).all
    ((dataTerms H).flatMap (fun ⟨h, op, _⟩ ↦
      (List.finRange h).map (fun j ↦ (op j).val))).contains := by
  unfold dataTerms
  rw [List.ofFn_eq_map, List.flatMap_map]
  have he := all_reindexed_used H
  conv at he =>
    lhs
    arg 2
    rw [← List.ofFn_get (nonemptyIndices H), List.ofFn_eq_map, List.flatMap_map]
  exact he

end Inputs

/-- Parse a singleton active-wire table row `[x]` into its wire identifier `x`. -/
@[expose] def singletonId : List ℕ → Option ℕ
  | [x] => some x
  | _ => none

/-- Common validation and parsing prefix shared by both non-scalar modes (`mode = 0` and
`mode = 1`) of `decodeSwapSampler`. On success, it passes the positivity witness `0 < a` and the
parsed `List (DataTerm a)` to the continuation `next`. -/
@[expose] noncomputable def validateTables {β : Type} (Γ : LocalLiteralLanguage)
    (n k a J p : ℕ) (active rows : List (List ℕ))
    (next : PLift (0 < a) → List (DataTerm a) → Option β) : Option β := do
  let ha ← witness (0 < a)
  guard (0 < J ∧ rows.length = J ∧ active.length = a)
  let ids ← active.mapM singletonId
  guard (ids.Pairwise (· < ·) ∧ ids.all (· < n))
  guard (p = max 1 ((n + 2).size.log2 / 16))
  let terms ← rows.mapM (parseDataTerm Γ k a)
  let used := terms.flatMap fun ⟨h, op, _⟩ ↦ (List.finRange h).map (fun i ↦ (op i).val)
  guard ((List.range a).all used.contains)
  next ha terms

/-- Canonical reduction of `validateTables` on the preprocessed active-wire and term-row tables
of any `InputHamiltonianSpec` with at least one nonempty term. -/
theorem validateTables_canonical {β : Type} {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hJ : 0 < (nonemptyIndices H).length)
    (next : PLift (0 < (activeWires H).length) →
      List (DataTerm (activeWires H).length) → Option β) :
    validateTables Γ n k (activeWires H).length (nonemptyIndices H).length (swapP n)
      ((activeWires H).map (fun x ↦ [x])) (reindexedRows H) next =
        next ⟨activeWires_pos H hJ⟩ (dataTerms H) := by
  have hm : ((activeWires H).map (fun x ↦ [x])).mapM singletonId = some (activeWires H) := by
    simpa using mapM_of_pointwise (fun x ↦ [x]) singletonId id (fun _ ↦ rfl) (activeWires H)
  have he : (activeWires H).all (· < n) := List.all_eq_true.mpr
    fun x hx ↦ decide_eq_true (activeWires_lt H hx)
  have hr : (reindexedRows H).length = (nonemptyIndices H).length := List.length_map _
  simp only [validateTables, witness, dite_eq_left (activeWires_pos H hJ), guard, hJ, hr,
    List.length_map, and_self, ite_true, hm, activeWires_sorted, he, swapP, parse_reindexedRows,
    dataTerms_used, pure, bind, Option.bind]

-- Computational basis of the 1-site small fallback qudit (`s` selector bits and `a` data qubits).
private abbrev SiteBasis (s a : ℕ) := Fin 1 → Fin (2 ^ s * 2 ^ a)

-- Split a 1-site basis element into its `(selector, data)` pair.
private def siteParts (s a : ℕ) : SiteBasis s a ≃ Fin (2 ^ s) × Fin (2 ^ a) :=
  (Equiv.funUnique (Fin 1) _).trans finProdFinEquiv.symm

-- Selector-readiness projector `1 - |+⟩⟨+|` on the selector register, tensored with identity on
-- data (or `0` when `s = 0`).
private noncomputable def smallReadyMatrix (s a : ℕ) : Matrix (SiteBasis s a) (SiteBasis s a) ℂ :=
  let U : Matrix (Fin (2 ^ s)) (Fin (2 ^ s)) ℂ := fun _ _ ↦ ((2 : ℂ) ^ s)⁻¹
  let block := Matrix.blockDiagonal fun _ : Fin (2 ^ a) ↦ 1 - U
  let R := if s = 0 then 0 else block.submatrix finProdFinEquiv.symm finProdFinEquiv.symm
  R.submatrix (Equiv.funUnique (Fin 1) _) (Equiv.funUnique (Fin 1) _)

-- Data-register matrix for selector index `j` (padded with `0` for `j ≥ ts.length`).
private noncomputable def readBlock {a : ℕ} (ts : List (DataTerm a)) (j : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
  match ts[j]? with
  | none => 0
  | some ⟨_, p, P⟩ => (embedProjector p P).1.submatrix finFunctionFinEquiv.symm
      finFunctionFinEquiv.symm

-- Packaged orthogonal-projector version of `readBlock`, matching `decodeSwapSampler`.
private noncomputable def readCheck {a : ℕ} (ts : List (DataTerm a)) (j : ℕ) :
    {B : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ // IsOrthogonalProjector B} :=
  match ts[j]? with
  | none => ⟨0, Matrix.isHermitian_zero, mul_zero _⟩
  | some ⟨_, p, P⟩ =>
    let A := embedProjector p P
    let e := finFunctionFinEquiv.symm
    ⟨A.1.submatrix e e, A.2.1.submatrix e, by rw [Matrix.submatrix_mul_equiv, A.2.2]⟩

private theorem readCheck_val {a : ℕ} (ts : List (DataTerm a)) (j : ℕ) :
    (readCheck ts j).1 = readBlock ts j := by unfold readCheck readBlock; split <;> rfl

-- Selector-controlled readout matrix applying `readBlock ts j` on the `j`-th selector branch.
private noncomputable def smallReadMatrix (s a : ℕ) (ts : List (DataTerm a)) :
    Matrix (SiteBasis s a) (SiteBasis s a) ℂ :=
  let block := Matrix.blockDiagonal fun j : Fin (2 ^ s) ↦ readBlock ts j.val
  let e := (siteParts s a).trans (Equiv.prodComm _ _)
  block.submatrix e e

-- Lift an `a`-qubit data state `φ` to the product state `|+⟩^⊗s ⊗ φ` (unnormalized by `2^(s/2)`).
private def dataLift (s a : ℕ) (φ : (Fin a → Fin 2) → ℂ) (x : SiteBasis s a) : ℂ :=
  φ (finFunctionFinEquiv.symm ((siteParts s a x).2))

private theorem dataLift_ne_zero (s a : ℕ) (φ : (Fin a → Fin 2) → ℂ) :
    dataLift s a φ ≠ 0 ↔ φ ≠ 0 := by
  apply not_congr
  constructor
  · intro h
    funext x
    simpa [dataLift] using congrFun h ((siteParts s a).symm (0, finFunctionFinEquiv x))
  · intro h; subst φ; rfl

-- The kernel of `smallReadyMatrix s a` is precisely the image of `dataLift s a`.
private theorem ready_kernel (s a : ℕ) (v : SiteBasis s a → ℂ) :
    smallReadyMatrix s a *ᵥ v = 0 ↔ ∃ φ, v = dataLift s a φ := by
  let e := siteParts s a
  let select (i : Fin (2 ^ s)) (x : Fin (2 ^ a)) := v (e.symm (i, x))
  have hflat : (∃ φ, v = dataLift s a φ) ↔ ∀ x, ∃ z, ∀ i, select i x = z := by
    constructor
    · rintro ⟨φ, rfl⟩ x
      exact ⟨φ (finFunctionFinEquiv.symm x), fun i ↦ by simp [select, e, dataLift]⟩
    · intro h
      refine ⟨fun y ↦ select 0 (finFunctionFinEquiv y), ?_⟩
      funext y
      obtain ⟨z, hz⟩ := h (e y).2
      have hy := (hz (e y).1).trans (hz 0).symm
      simpa [select, dataLift, e] using hy
  rw [hflat]
  by_cases hs : s = 0
  · subst s
    simp only [smallReadyMatrix, ite_true, Matrix.submatrix_zero, Pi.zero_apply, Matrix.zero_mulVec,
      true_iff]
    exact fun x ↦ ⟨select 0 x, fun i ↦
      congrArg (fun j ↦ select j x) (Subsingleton.elim (α := Fin 1) i 0)⟩
  · simp only [smallReadyMatrix, ite_eq_right hs, pull_kernel, blockDiagonal_kernel]
    exact forall_congr' fun x ↦ selector_kernel s (fun i ↦ select i x)

-- On lifted data states, the readout check annihilates `dataLift s a φ` iff every retained active
-- projector annihilates `φ`.
private theorem read_lift_kernel {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (s : ℕ) (hs : (nonemptyIndices H).length ≤ 2 ^ s)
    (φ : (Fin (activeWires H).length → Fin 2) → ℂ) :
    let a := (activeWires H).length
    smallReadMatrix s a (dataTerms H) *ᵥ dataLift s a φ = 0 ↔ ∀ j, (activeProjector H j).1 *ᵥ φ = 0
    := by
  let a := (activeWires H).length
  change (smallReadMatrix s a (dataTerms H) *ᵥ dataLift s a φ = 0) ↔ _
  unfold smallReadMatrix
  rw [pull_kernel, blockDiagonal_kernel]
  simp only [Function.comp_apply, Equiv.symm_trans_apply, Equiv.prodComm_symm,
    Equiv.prodComm_apply, dataLift, Equiv.apply_symm_apply]
  constructor
  · intro h j
    have hb := h ⟨j.val, j.isLt.trans_le hs⟩
    simpa [readBlock, dataTerms, List.getElem?_ofFn, j.isLt, pull_kernel, Function.comp_def,
      activeProjector] using hb
  · intro h i
    by_cases hi : i.val < (nonemptyIndices H).length
    · simpa [readBlock, dataTerms, List.getElem?_ofFn, hi, pull_kernel, Function.comp_def,
        activeProjector] using h ⟨i.val, hi⟩
    · simp [readBlock, dataTerms, hi]

-- Global matrix of check `i` in a 1-site, 2-check ensemble.
private noncomputable def globalMatrix {d g : ℕ} (K : ProjectorEnsemble 1 d 2 g 2) (i : Fin 2) :
    QuditOperator d (Fin 1) := embedOperator (K.layout.wires i) (K.term i).1

-- The two-check small fallback has a nonzero common kernel iff `inputHamiltonian H` has zero
-- ground energy.
private theorem pair_kernel_iff {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) (hS : hasScalarOne H = false) {g : ℕ}
    (K : ProjectorEnsemble 1 (2 ^ ceilLog (nonemptyIndices H).length * 2 ^ (activeWires H).length)
      2 g 2)
    (h₀ : globalMatrix K 0 = smallReadyMatrix (ceilLog (nonemptyIndices H).length)
      (activeWires H).length)
    (h₁ : globalMatrix K 1 = smallReadMatrix (ceilLog (nonemptyIndices H).length)
      (activeWires H).length (dataTerms H)) :
    (∃ v ≠ 0, ∀ i, globalMatrix K i *ᵥ v = 0) ↔ groundEnergy (inputHamiltonian H) = 0 := by
  let s := ceilLog (nonemptyIndices H).length
  let a := (activeWires H).length
  rw [groundEnergy_active_eq H hS, active_groundEnergy_zero_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    obtain ⟨φ, rfl⟩ := (ready_kernel s a v).mp (h₀ ▸ he 0)
    exact ⟨φ, (dataLift_ne_zero s a φ).mp hv,
      (read_lift_kernel H s (le_pow_ceilLog _) φ).mp (h₁ ▸ he 1)⟩
  · rintro ⟨φ, hφ, he⟩
    refine ⟨dataLift s a φ, (dataLift_ne_zero s a φ).mpr hφ, ?_⟩
    rw [Fin.forall_fin_two]
    exact ⟨h₀ ▸ (ready_kernel s a _).mpr ⟨φ, rfl⟩,
      h₁ ▸ (read_lift_kernel H s (le_pow_ceilLog _) φ).mpr he⟩

-- Relate zero ground energy of `sampledHamiltonian K` to the joint kernel of the two checks.
private theorem pair_sampled_zero_iff {d g : ℕ} [NeZero d] (K : ProjectorEnsemble 1 d 2 g 2)
    (hw : ∀ i, K.weight i = 1 / 2) :
    groundEnergy (sampledHamiltonian K) = 0 ↔ ∃ v ≠ 0, ∀ i, globalMatrix K i *ᵥ v = 0 := by
  let P := fun i ↦ embedProjector (K.layout.wires i) (K.term i)
  have he : sampledHamiltonian K = weightedProjectors P K.weight := by
    apply Subtype.ext; rfl
  rw [he, weightedProjectors_groundEnergy_zero_iff _ _ K.weight_nonneg]
  simp only [hw, one_div, inv_pos, Nat.ofNat_pos, forall_const]; rfl

-- Absence of a common zero-energy state yields `1/2` combinatorial energy for two equal-weight
-- checks.
private theorem pair_sound {d g : ℕ} (K : ProjectorEnsemble 1 d 2 g 2)
    (hw : ∀ i, K.weight i = 1 / 2) (hk : ¬∃ v ≠ 0, ∀ i, globalMatrix K i *ᵥ v = 0) :
    HasCombinatorialEnergy K (1 / 2) := by
  classical
  intro v hv
  have hn : ⇑v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (norm_ne_zero_iff.mp (by rw [hv]; norm_num))
  have he : ¬∀ i, globalMatrix K i *ᵥ ⇑v = 0 := fun h ↦ hk ⟨_, hn, h⟩
  obtain ⟨i, hi⟩ := Classical.not_forall.mp he
  rw [← hw i]
  exact Finset.single_le_sum (fun j _ ↦ K.weight_nonneg j)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- End-to-end guarantee for the small one-site fallback (`mode = 1`): when
`hasScalarOne H = false`, `0 < J`, and `⌈√a⌉² ≤ 4 * max 2 (k * swapL n)`, `decodeSwapSampler`
decodes `smallSpec k n H` to a 1-site, degree-`≤ 1`, dimension-`2^(ceilLog J) * 2^a` Hamiltonian
with exact completeness and half-weight (`1/2`) combinatorial soundness whenever
`groundEnergy (inputHamiltonian H) > 0`. -/
theorem small_fallback {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)
    (hS : hasScalarOne H = false) (hJ : 0 < (nonemptyIndices H).length)
    (hN : ceilRoot (activeWires H).length ^ 2 ≤ 4 * max 2 (k * swapL n)) :
    ∃ o, decodeSwapSampler Γ (smallSpec k n H) = some o ∧ o.sites = 1 ∧ o.degree ≤ 1 ∧
      o.dim = 2 ^ ceilLog (nonemptyIndices H).length * 2 ^ (activeWires H).length ∧
      (letI := output_dim_ne_zero o
       groundEnergy (sampledHamiltonian o.checks) = 0 ↔
         groundEnergy (inputHamiltonian H) = 0) ∧
      (0 < groundEnergy (inputHamiltonian H) → HasCombinatorialEnergy o.checks (1 / 2)) := by
  classical
  let a := (activeWires H).length
  let J := (nonemptyIndices H).length
  let s := ceilLog J
  let d := 2 ^ s * 2 ^ a
  -- Unfold `decodeSwapSampler` through `validateTables` and the small-regime guard.
  change ∃ o, validateTables Γ n k a J (swapP n) ((activeWires H).map (fun x ↦ [x]))
    (reindexedRows H) _ = some o ∧ _
  rw [validateTables_canonical H hJ]
  change ∃ o, (if ceilRoot a * ceilRoot a ≤ 4 * max 2 (k * swapL n) then _ else _) = some o ∧ _
  rw [ite_eq_left (by simpa only [← sq] using hN)]
  change let t : DecodedHamiltonian := _; ∃ o, some t = some o ∧ _
  intro t
  let K : ProjectorEnsemble 1 d 2 t.degree 2 := t.checks
  have hw (i : Fin 2) : K.weight i = 1 / 2 := by
    change 1 / (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) = 1 / 2
    norm_num
  -- Identify the two decoded checks with `smallReadyMatrix` and `smallReadMatrix`.
  have h₀ : globalMatrix K 0 = smallReadyMatrix s a := by
    change embedOperator (_ : Fin 1 ↪ Fin 1) (_ : QuditOperator d (Fin 1)) = _
    rw [oneWire_embed]
    let e := Equiv.funUnique (Fin 1) (Fin d)
    change (if s = 0 then _ else _ :
      {P : Matrix (Fin d) (Fin d) ℂ // IsOrthogonalProjector P}).val.submatrix e e = _
    by_cases h : s = 0 <;> simp only [smallReadyMatrix, h, ite_true, ite_false] <;> rfl
  have h₁ : globalMatrix K 1 = smallReadMatrix s a (dataTerms H) := by
    change embedOperator (_ : Fin 1 ↪ Fin 1) (_ : QuditOperator d (Fin 1)) = _
    rw [oneWire_embed]
    let e := (siteParts s a).trans (Equiv.prodComm _ _)
    change (Matrix.blockDiagonal (fun j : Fin (2 ^ s) ↦
      (readCheck (dataTerms H) j.val).1)).submatrix e e = _
    simp only [readCheck_val]; rfl
  have hk := pair_kernel_iff H hS K h₀ h₁
  refine ⟨t, rfl, rfl, ?_, rfl, ?_, fun he ↦ pair_sound K hw (fun hv ↦ he.ne' (hk.mp hv))⟩
  · change (Finset.univ : Finset (Fin 2)).sup (fun i ↦ ((Finset.univ.erase i).filter _).card) ≤ 1
    apply Finset.sup_le
    intro i _
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    simp
  · let _ := output_dim_ne_zero t
    exact (pair_sampled_zero_iff K hw).trans hk

end CombinatorialSoundness.SwapSampler

end
