/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Reconstruct
public import SpectralSoundness.Generator.LinearInput
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.GCongr

/-!
# Reading, restoring and validating the active dictionary

The producer's halt charge bounds the emitted tape, but its length alone need not pay
for the missing scalar occurrences. The original tape pays for every occurrence. The
restored tape has exactly that length because canonicalization permutes whole records.

* `traceFields_encode` follows the gamma reads through both levels of framing. Include
  the suffix length check on every read, even when it entails a fresh traversal.
* `unpackVisits` counts dictionary prefixes and the bits below each literal sentinel.
  `validationVisits` scans the restored records, including the scalar suffix.
* `guardedInput_eq` implements the finite part of the assembly promise by direct tests.
* `replay_eq_reconstruct` implements the final numeric comparison by recompiling the
  restored tape. Thus the original clocked sorter and reindexer suffice for validation.
* `restoreScanWork_le` bounds the scans apart from those two machine clocks. The graph
  interpreter adds the clocks and the shared graph passes.

The bounds concern these scheduled scans, not Lean evaluation time. They assume cached
row and port vectors, a quadratic bit charge per word operation and cached tape lengths.
The visit counts are accounting annotations, not unevaluated subroutines run a second
time. Only the positive word promise remains semantic: no recognizer is assumed.
-/

public section

namespace SpectralSoundness.Generator

open Input Complexity Complexity.BitRAM

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

/-- Scalar positions move without changing a field, padding a word or losing a duplicate. -/
theorem encodeInput_canonicalInput_length :
    (encodeInput (canonicalInput H)).length = (encodeInput H).length := by
  have perm : (inputRows (canonicalInput H)).Perm (inputRows H) := by
    change ((List.finRange _).map (inputRow H ∘ canonicalIndex H)).Perm _
    rw [← List.map_map, map_canonicalIndex]
    exact (canonicalIndices_perm H).map _
  rw [encodeInput_eq_inputBits, encodeInput_eq_inputBits, inputBits, inputBits,
    List.length_append, List.length_append, perm.length_eq,
    (perm.flatMap_right Row.encode).length_eq]

-- At halt the squared configuration charge covers all bits already on the output tape.
private theorem runFrom_length_le {p : List BitRamInstruction} {x out : List Bool}
    {t f : ℕ} {s : BitRamState} (h : runFrom p x t f s = some out) : out.length ≤ f := by
  induction t generalizing f s with
  | zero => contradiction
  | succ t ih =>
    change (do
      let i ← p[s.pc]?
      let cost := (ramWork p x.length s + 1) ^ 2
      if f < cost then none else
        if i.op.val = 0 then some s.revOut.reverse else
          runFrom p x t (f - cost) (ramNext x i s)) = some out at h
    cases he : p[s.pc]? with
    | none => rw [he] at h; contradiction
    | some i =>
      simp only [he, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · contradiction
      next paid =>
        split at h
        · obtain rfl := Option.some.inj h
          rw [List.length_reverse]
          refine le_trans ?_ (Nat.le_of_not_gt paid)
          refine le_trans ?_ (Nat.le_self_pow (by decide : 2 ≠ 0) _)
          unfold ramWork
          omega
        · exact (ih h).trans (Nat.sub_le ..)

/-- The clock on the original input pays for every bit available to the decoder. -/
theorem inputTables_encode_length_le :
    (inputTables H).encode.length ≤ dictionaryClock k (encodeInput H).length :=
  runFrom_length_le (t := dictionaryClock k (encodeInput H).length)
    (s := ⟨0, fun _ ↦ 0, [], []⟩) (p := (tableCompiler k).prog) (x := encodeInput H)
    (tableCompiler_output H)

/-- Every scalar reinserted by the active reader is financed by an explicit input row. -/
theorem restore_count_le :
    (inputTables H).header.M ≤ (encodeInput H).length ∧
      (inputTables H).header.M - (inputTables H).rows.length ≤ (encodeInput H).length :=
  ⟨occurrences_le_length H, (Nat.sub_le H.M _).trans (occurrences_le_length H)⟩

/-- All the calls to the gamma reader, including both block counts and every row length. -/
@[expose] def InputTables.fields (t : InputTables) : List ℕ :=
  [t.header.tag.code, t.header.n, t.header.M, t.header.scalarOne.toNat, t.active.length] ++
    t.active.flatMap (fun w ↦ [1, w]) ++
    (t.rows.length :: t.rows.flatMap fun r ↦ r.length :: r)

/-- Flattening the frame boundaries preserves exactly the supplied tape. -/
theorem InputTables.fields_encode (t : InputTables) :
    t.fields.flatMap gammaEncode = t.encode := by
  simp only [fields, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.flatMap_assoc, List.append_nil, encode, TableHeader.encode, blockBits, encodeFrame,
    List.length_map, List.flatMap_map, List.length_cons, List.length_nil, List.append_assoc]
  rfl

/-- Result of tracing consecutive primitive field reads, before interpreting their framing. -/
structure FieldTrace where
  /-- Read values in tape order, including all lengths. -/
  values : List ℕ
  /-- Unconsumed suffix, empty for an entire table. -/
  rest : List Bool
  /-- Visits to bits and frame bookkeeping operations. -/
  visits : ℕ

/-- Charge a full remaining-tape length scan and eight passes on the consumed prefix
for zero counting, dropping, taking and folding. Frame control costs twelve per field. -/
@[expose] def traceFields : ℕ → List Bool → Option FieldTrace
  | 0, bits => some ⟨[], bits, 1⟩
  | count + 1, bits => do
    let (a, tail) ← readGammaBits bits
    let r ← traceFields count tail
    return ⟨a :: r.values, r.rest, 12 + bits.length + 8 * (bits.length - tail.length) + r.visits⟩

/-- The suffix at each gamma field is the encoding of the remaining list of fields. -/
@[expose] def fieldVisits : List ℕ → ℕ
  | [] => 1
  | a :: xs =>
    12 + ((a :: xs).flatMap gammaEncode).length + 8 * (gammaEncode a).length + fieldVisits xs

-- The frame counts prescribe the number of reads; the trace never guesses a field boundary.
private theorem traceFields_flatMap (xs : List ℕ) :
    traceFields xs.length (xs.flatMap gammaEncode) = some ⟨xs, [], fieldVisits xs⟩ := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons, List.flatMap_cons, traceFields, readGammaBits_append,
      Option.bind_eq_bind, Option.bind_some, ih, fieldVisits, List.length_append,
      Nat.add_sub_cancel]
    rfl

/-- The frame parser and the charged sequence of primitive calls exhaust the same bits. -/
theorem traceFields_encode (t : InputTables) :
    parseTables t.encode = some t ∧
      traceFields t.fields.length t.encode = some ⟨t.fields, [], fieldVisits t.fields⟩ := by
  refine ⟨parseTables_encode _, ?_⟩
  rw [← t.fields_encode]
  exact traceFields_flatMap _

-- At least one bit per field, including for zero and the lengths of empty frames.
private theorem fieldVisits_le (xs : List ℕ) {b : ℕ} (hb : (xs.flatMap gammaEncode).length ≤ b) :
    fieldVisits xs ≤ (xs.flatMap gammaEncode).length * (12 + 9 * b) + 1 := by
  induction xs with
  | nil => simp only [fieldVisits, List.flatMap_nil, List.length_nil, zero_mul, zero_add, le_rfl]
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_append] at hb
    have step := ih (by omega)
    have one := Nat.mul_le_mul_right (12 + 9 * b) (gammaEncode_length a).1
    rw [one_mul] at one
    simp only [fieldVisits, List.flatMap_cons, List.length_append, add_mul]
    omega

/-- Even the packed words and original names fit within the emitted bit budget.
The bound concerns widths, not the numerical values of the names. -/
theorem InputTables.field_size_le (t : InputTables) {a : ℕ} (ha : a ∈ t.fields) :
    a.size ≤ t.encode.length := by
  rw [← t.fields_encode]
  obtain ⟨xs, ys, h⟩ := List.append_of_mem ha
  have : a.size ≤ (a + 1).size := Nat.size_le_size (Nat.le_succ a)
  have := (gammaEncode_length a).1
  have := (gammaEncode_length a).2.1
  rw [h, List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append]
  omega

-- Uniform bound for a list of variable-length visits, counting repetitions.
private theorem scan_sum_le {α : Type} (xs : List α) (f : α → ℕ) {b : ℕ}
    (h : ∀ a ∈ xs, f a ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  have ht := List.sum_le_length_nsmul (xs.map f) b fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    exact h a ha
  simpa only [List.length_map, smul_eq_mul] using ht

/-- Prefixes visited by the successive list lookups in `unpackRow`. Include the matched cell. -/
@[expose] def lookupVisits (names ports : List ℕ) : ℕ :=
  (ports.map fun i ↦ (names.take (i + 1)).length).sum

/-- Count arity and shape tests, drop/take and port writes, dictionary visits, and
range generation, reversal and bit extraction below the sentinel. -/
@[expose] def unpackVisits (names : List ℕ) : List ℕ → ℕ
  | [] => 1
  | a :: body =>
    let ports := body.take a
    8 + 4 * ports.length + lookupVisits names ports +
      match body.drop a with
      | [u] => 4 * (List.range u.log2).length
      | _ => 0

-- No literal, however many leading zeros it contains, exceeds its original tape.
private theorem word_length_le (r : Row) (hr : r ∈ inputRows H) :
    r.word.length ≤ (encodeInput H).length := by
  obtain ⟨xs, ys, h⟩ := List.append_of_mem hr
  rw [encodeInput_eq_inputBits, inputBits, h, List.flatMap_append, List.flatMap_cons,
    Row.encode]
  simp only [List.length_append]
  omega

-- The number of testBit calls follows from the sentinel round trip, not its numeric value.
private theorem unpackVisits_le (i : Fin H.M) :
    let l := (encodeInput H).length
    unpackVisits (activeWires H) (reindexedRow H i) ≤ 8 + 4 * k + k * l + 4 * l := by
  let ps := (List.finRange (H.arity i).val).map fun p ↦ (reindexedPlace H i p).val
  have len : ps.length = (H.arity i).val := by
    rw [List.length_map, List.length_finRange]
  have ar := Nat.le_of_lt_succ (H.arity i).isLt
  have word : (H.word i).length ≤ (encodeInput H).length :=
    word_length_le H (inputRow H i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  have bits := congrArg List.length (packedWord_roundtrip (H.word i))
  rw [List.length_map, List.length_reverse] at bits
  have visits : lookupVisits (activeWires H) ps ≤ ps.length * (activeWires H).length :=
    scan_sum_le _ _ fun _ _ ↦ List.length_take_le' _ _
  dsimp only
  change unpackVisits _ ((H.arity i).val :: (ps ++ [packedWord (H.word i)])) ≤ _
  rw [unpackVisits, List.take_left' len, List.drop_left' len]
  dsimp only
  rw [bits]
  have hp := len.le.trans ar
  refine Nat.add_le_add (Nat.add_le_add ?_ (visits.trans ?_)) ?_
  · gcongr
  · exact Nat.mul_le_mul hp (active_lt_length H).le
  · gcongr

/-- Compare ordered port pairs directly, without allocating an ambient register bitmap. -/
@[expose] def BoundedRow.intersects (r s : BoundedRow k n) : Bool :=
  (List.finRange r.arity.val).any fun i ↦
    (List.finRange s.arity.val).any fun j ↦ r.wires i == s.wires j

/-- A shared port is exactly a witness to the overlap condition in the partial domain. -/
theorem BoundedRow.intersects_iff (r s : BoundedRow k n) :
    r.intersects s = true ↔
      ¬ Disjoint (Finset.univ.map r.wires) (Finset.univ.map s.wires) := by
  simp only [intersects, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq,
    Finset.not_disjoint_iff, Finset.mem_map, Finset.mem_univ]
  constructor
  · rintro ⟨i, j, h⟩
    exact ⟨_, ⟨i, rfl⟩, j, h.symm⟩
  · rintro ⟨_, ⟨i, rfl⟩, j, h⟩
    exact ⟨i, j, h.symm⟩

/-- After `boundRow` checks the embeddings, test positivity, the degree bound and the
scalar syntax. Count neighboring indices rather than distinct words or shared ports. -/
@[expose] def numericValidation {m : ℕ} (Δ : ℕ) (row : Fin m → BoundedRow k n) : Bool :=
  decide (0 < m ∧
    (∀ i, ((Finset.univ.erase i).filter fun j ↦ (row i).intersects (row j)).card ≤ Δ) ∧
    ∀ i, (row i).arity.val = 0 → (row i).word = [false] ∨ (row i).word = [true])

/-- Perform all numeric checks before appealing to the promised positive literals. -/
@[expose] def guardedInput (Γ : LocalLiteralLanguage) (Δ : ℕ) {k n : ℕ}
    (m : ℕ) (row : Fin m → BoundedRow k n) : Part (InputHamiltonianSpec Γ k Δ n) :=
  if numericValidation Δ row then assembleInput Γ Δ m row else Part.none

/-- The extra guard is the finite part of the domain, hence cannot reject a valid assembly. -/
theorem guardedInput_eq (Γ : LocalLiteralLanguage) (k Δ n : ℕ) :
    @guardedInput Γ Δ k n = @assembleInput Γ Δ k n := by
  funext m row
  unfold guardedInput
  split
  · rfl
  next failed =>
    symm
    apply Part.eq_none_iff'.mpr
    intro valid
    apply failed
    simp only [numericValidation, decide_eq_true_eq, BoundedRow.intersects_iff]
    refine ⟨valid.1, valid.2.1, fun i hi ↦ ?_⟩
    simpa only [ite_eq_left hi] using valid.2.2 i

/-- Inspect all ports for range and all ordered port pairs for injectivity. Test overlap
against every other occurrence by full Cartesian scans, counting each neighbor at most
once. Include a self comparison and visits to scalar and copied literal bits. -/
@[expose] def validationVisits (rows : List Row) : ℕ :=
  (rows.map fun r ↦ 12 + 4 * r.wires.length + r.wires.length ^ 2 + 2 * r.word.length +
    (rows.map fun s ↦ 4 + r.wires.length * (1 + s.wires.length)).sum).sum

-- The numeric degree guard scans restored occurrences, not all ambient wires.
private theorem validationVisits_le :
    let l := (encodeInput H).length
    validationVisits (inputRows H) ≤
      l * (12 + 4 * k + k ^ 2 + 2 * l + l * (4 + k * (1 + k))) := by
  have count := (inputRows_length H).le.trans (occurrences_le_length H)
  refine le_trans ?_ (Nat.mul_le_mul_right _ count)
  apply scan_sum_le
  intro r hr
  have ar := inputRows_arity H r hr
  have word := word_length_le H r hr
  refine Nat.add_le_add ?_ (le_trans ?_ (Nat.mul_le_mul_right _ count))
  · gcongr
  · apply scan_sum_le
    intro s hs
    have := inputRows_arity H s hs
    gcongr

/-- Validate the numeric records by running the same clocked sorting and reindexing
passes on the restored instance and comparing the resulting bits with the supplied tape. -/
@[expose] def InputTables.replay (t : InputTables) (Γ : LocalLiteralLanguage)
    (k Δ n : ℕ) (bits : List Bool) : Part (InputHamiltonianSpec Γ k Δ n) :=
  (Part.ofOption (t.restoreRows n)).bind fun rows ↦
    let checked := (Part.ofOption (rows.mapM (boundRow k n))).bind
      (List.ofFnRec (C := fun _ ↦ Part (InputHamiltonianSpec Γ k Δ n)) (guardedInput Γ Δ))
    checked.bind fun K ↦
      let x := encodeInput K
      if runBitRam (tableCompiler k).prog x (dictionaryClock k x.length) = some bits then
        Part.some K
      else Part.none

/-- Bit comparison implements precisely the final record comparison in reconstruction.
The equality holds on arbitrary tables, not only those produced from valid inputs. -/
theorem replay_eq_reconstruct (t : InputTables) (Γ : LocalLiteralLanguage) (k Δ n : ℕ) :
    t.replay Γ k Δ n t.encode = t.reconstruct Γ k Δ n := by
  unfold InputTables.replay InputTables.reconstruct
  refine congrArg (Part.bind (Part.ofOption (t.restoreRows n))) ?_
  funext rows
  rw [guardedInput_eq]
  refine congrArg (Part.bind (assembleRows Γ k Δ n rows)) ?_
  funext K
  have run : runBitRam (tableCompiler k).prog (encodeInput K)
      (dictionaryClock k (encodeInput K).length) = some (inputTables K).encode :=
    tableCompiler_output K
  simp only [run, Option.some.injEq, InputTables.encode_injective.eq_iff]

/-- Check the header and lengths, restore each positive occurrence, then append
the scalar-zero suffix. Writing it is charged separately at two visits per appended row. -/
@[expose] def InputTables.restoreVisits (t : InputTables) : ℕ :=
  8 + 4 * t.rows.length + (t.rows.map (unpackVisits t.active)).sum +
    2 * (List.replicate (t.header.M - t.rows.length) Row.scalarZero).length

-- Charge each decoded row to one retained occurrence, even if its code is repeated.
private theorem restoreVisits_le :
    let l := (encodeInput H).length
    (inputTables H).restoreVisits ≤ 8 + 4 * l + l * (8 + 4 * k + k * l + 4 * l) + 2 * l := by
  have count : (inputTables H).rows.length ≤ (encodeInput H).length := by
    change ((nonemptyIndices H).map (reindexedRow H)).length ≤ _
    rw [List.length_map]
    exact (nonemptyIndices_le_M H).trans (occurrences_le_length H)
  dsimp only [InputTables.restoreVisits]
  rw [List.length_replicate]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (Nat.mul_le_mul_left _ (restore_count_le H).2)
  · gcongr
  · refine le_trans ?_ (Nat.mul_le_mul_right _ count)
    apply scan_sum_le
    intro row hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp (show row ∈ (nonemptyIndices H).map _ from hr)
    exact unpackVisits_le H i

/-- Reader work apart from the two machine clocks. The two tape lengths charge
serialization of the restored tape and comparison of the replay against the original
output. Both also enter the word width for binary fields and list counters. -/
@[expose] def InputTables.restoreScanWork (t : InputTables) (k Δ : ℕ) (rows : List Row) : ℕ :=
  let b := t.encode.length
  let l := (inputBits t.header.n rows).length
  let visits := fieldVisits t.fields + t.restoreVisits + validationVisits rows + 4 * l + 2 * b
  visits * (32 + k + Δ + b + l) ^ 2

open Polynomial

/-- Polynomial clock of the machine shared by the producer and the validation replay. -/
@[expose] noncomputable def dictionaryPolynomial (k : ℕ) : Polynomial ℕ :=
  C (tableCompiler k).C * (X + 1) ^ (tableCompiler k).d

/-- Evaluating the clock polynomial recovers exactly the compiler's fuel parameter. -/
theorem dictionaryPolynomial_eval (k l : ℕ) :
    (dictionaryPolynomial k).eval l = dictionaryClock k l := by
  rw [dictionaryPolynomial, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rfl

/-- Separate the possibly long prefix-reader scans from the restored-row passes.
Only the header, fields and comparison are bounded using the emitted tape budget. -/
@[expose] noncomputable def restoreScanPolynomial (k Δ : ℕ) : Polynomial ℕ :=
  let b := dictionaryPolynomial k
  let parse := b * (12 + 9 * b) + 1
  let restore := 8 + 4 * X + X * (8 + 4 * C k + C k * X + 4 * X) + 2 * X
  let validate := X * (12 + 4 * C k + C k ^ 2 + 2 * X + X * (4 + C k * (1 + C k)))
  (parse + restore + validate + 4 * X + 2 * b) * (C (32 + k + Δ) + b + X) ^ 2

/-- Polynomial reader bound on the actual emitted fields and reconstructed occurrences.
No count of zero rows or arity test is bounded by the compact tape length alone. -/
theorem restoreScanWork_le :
    (inputTables H).restoreScanWork k Δ (inputRows (canonicalInput H)) ≤
      (restoreScanPolynomial k Δ).eval (encodeInput H).length := by
  have hb := inputTables_encode_length_le H
  have parse := fieldVisits_le (inputTables H).fields
    (b := dictionaryClock k (encodeInput H).length) (by rwa [InputTables.fields_encode])
  rw [InputTables.fields_encode] at parse
  have validate := validationVisits_le (canonicalInput H)
  rw [encodeInput_canonicalInput_length] at validate
  have length : (inputBits (inputTables H).header.n (inputRows (canonicalInput H))).length =
      (encodeInput H).length := by
    change (inputBits n (inputRows (canonicalInput H))).length = _
    rw [← encodeInput_eq_inputBits, encodeInput_canonicalInput_length]
  simp only [InputTables.restoreScanWork, length, restoreScanPolynomial, eval_add, eval_mul,
    eval_pow, eval_C, eval_X, eval_one, eval_ofNat, dictionaryPolynomial_eval]
  refine Nat.mul_le_mul (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (parse.trans ?_) (restoreVisits_le H)) validate)
    le_rfl) ?_) ?_ <;> gcongr

end SpectralSoundness.Generator

end
