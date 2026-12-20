/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Generator.Frames
import Mathlib.Tactic.Tauto

/-!
# Exactness of the generator's two input passes and shared wire prefix

This module proves exact functional correctness of the two input-scanning passes of the
swap-sampler bit-RAM generator: Pass 1 (`GeneratorCmd.firstPass`), Pass 2
(`GeneratorCmd.writeRows`), and the shared non-scalar specification prefix
(`GeneratorCmd.writePrefix`).

## Role in the argument

The generator stores the sorted active wires rather than all terms. It scans the input rows
once for scalar outputs and twice for non-scalar ones. A scan need not take linear time:

1. **Pass 1 (`first_pass`)**: parses the header `(n, M)` via `eval_generatorHeader`, scans all
   `M` check occurrences, inserts every distinct active wire identifier into the sorted dynamic
   array, counts positive-arity rows `J`, and latches `certain = 1` iff a zero-arity row
   carries the literal `[true]` (`packedWord [true] = 3`).
2. **Pass 2 (`write_rows`)**: on non-scalar branches the generator resets the cursor to
   `rowStart`, emits `J`, skips scalar rows and replaces each port `w` by `active.idxOf w`.
   A single lookup may scan the whole active-wire table.
3. **Shared prefix (`write_prefix`)**: `prefixBits` covers the envelope and singleton header
   framing `[1, mode, 7, 1, 5]`, metadata `[n, k, a, J, p]`, the `a` active-wire singleton
   rows `[w]`, and the block of reindexed terms emitted by Pass 2.

Downstream, `SwapSampler.Generator.Correctness` composes `first_pass` and `write_prefix` with
`SwapSampler.Generator.HostTables` to close the end-to-end exactness theorem.

## Mathematical objects and key invariants

- **Active-wire headroom (`activeWires_lt_input_length`)**: because each wire index consumes
  at least one Elias-gamma bit and the header `(n, M)` consumes at least two bits, the number
  of distinct active wires satisfies `(activeWires H).length < (encodeInput H).length`,
  guaranteeing that `insertWire` never triggers its `a < X` capacity guard.
- **Pass 1 invariant (`ScanFacts`)**: after scanning prefix `pre` of the input rows, the
  dynamic array holds `(wireSet pre).sort`, `J = (generatorData pre).length`, and
  `certain = (pre.any GeneratorRow.scalarOne).toNat`.
- **Rewindable input snapshot (`Records`, `RowsReady`, `input_records`)**: packages the parsed
  rows, wire pool, `rowStart` offset, and post-Pass-1 scalar variables needed by Pass 2 and
  mode dispatch.

## Main declarations

- `activeWires_lt_input_length`: strict input-length headroom for the active-wire table.
- `wireSet`, `ScanFacts`, `ScanFacts.frame`, `first_pass`: Pass 1 invariant and exactness.
- `Records`, `RowsReady`, `RowsReady.frame`, `input_records`: Pass 2 state snapshot.
- `write_rows`: exactness of Pass 2 dense row serialization.
- `prefixBits`, `write_prefix`: exactness of the shared non-scalar wire prefix.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction Complexity.BitRAM

/-! ## Input-length headroom and tape-reading helpers -/

-- Each Elias-gamma natural consumes at least one bit on the tape.
private theorem count_codes (ws : List ℕ) : ws.length ≤ (ws.flatMap gammaEncode).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have := (gammaEncode_length w).1
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

-- Total wire occurrences across `rs` cannot exceed the bit length of their encodings.
private theorem count_wire_codes (rs : List GeneratorRow) :
    (rs.flatMap GeneratorRow.wires).length ≤ (rs.flatMap GeneratorRow.encode).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have := count_codes r.wires
    simp only [List.flatMap_cons, GeneratorRow.encode, encodeFrame, List.length_append,
      ← List.flatMap_def]
    omega

/-- The number of distinct active wires is strictly smaller than the input bit-tape length,
because the leading header codewords `(n, H.M)` occupy additional bits beyond the wire codes. -/
theorem activeWires_lt_input_length {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) : (activeWires H).length < (encodeInput H).length := by
  rw [← generatorActive_input, generatorActive, Finset.length_sort, encodeInput_eq_generatorRows]
  have := List.toFinset_card_le (l := (inputGeneratorRows H).flatMap GeneratorRow.wires)
  have := count_wire_codes (inputGeneratorRows H)
  have := (gammaEncode_length n).1
  simp only [List.length_append, ← List.flatMap_def]
  omega

-- Unread suffix of input tape `x` starting at cursor `s.get .pos`.
private abbrev unread (s : GeneratorState) (x : List Bool) : List Bool := x.drop (s.get .pos)

-- Advancing a drop offset past a matched prefix leaves the trailing suffix.
private theorem drop_prefix {α : Type} {x bs tl : List α} {p : ℕ} (h : x.drop p = bs ++ tl) :
    x.drop (p + bs.length) = tl := by rw [← List.drop_drop, h, List.drop_left]

-- Stepping rule for `GeneratorCmd.readGamma .pos v` on a matched prefix `gammaEncode n ++ tail`.
private theorem gamma_run (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (v : GeneratorVar) (n : ℕ) (ne : GeneratorVar.pos.slot ≠ v.slot)
    (hx : unread s x = gammaEncode n ++ tail) : Runs k d x (.readGamma .pos v) s (fun z ↦
      z.get v = n ∧ unread z x = tail) := by
  refine ⟨_, eval_readGamma_code k d x tail s .pos v n hx, ?_, ?_⟩
  · simp only [get_put, ↓reduceIte]
  · simpa only [unread, get_put, ite_eq_right ne, ↓reduceIte] using drop_prefix hx

-- Stepping rule for `GeneratorCmd.readWord` on a matched literal bit word.
private theorem word_run (k d : ℕ) (x tail word : List Bool) (s : GeneratorState)
    (hX : s.get .X = x.length) (h₂ : s.get .two = 2)
    (hx : unread s x = gammaEncode word.length ++ word ++ tail) :
    Runs k d x .readWord s (fun z ↦ z.get .packed = packedWord word ∧ unread z x = tail) := by
  obtain ⟨z, r, pos, packed, _, _⟩ := eval_generatorWord k d x tail word s _ rfl hX h₂ hx
  refine ⟨z, r, packed, ?_⟩
  rw [unread, show z.get .pos = _ from pos, Nat.add_assoc, ← List.length_append]
  exact drop_prefix hx

-- Passing `GeneratorCmd.requireLE u v` clears `flag` without halting.
private theorem guarded_le (k d : ℕ) (x : List Bool) (s : GeneratorState) (u v : GeneratorVar)
    (h : s.get u ≤ s.get v) : (GeneratorCmd.requireLE u v).eval k d x s =
      (false, s.put GeneratorVar.flag.slot 0) := by
  have no := not_lt.mpr h
  have hw : (0 : ℕ).size ≤ generatorWidth k x.length := Nat.zero_le _
  simp only [GeneratorCmd.requireLE, GeneratorCmd.binary, GeneratorCmd.eval, val_binary,
    GeneratorBinary.value, decide_eq_false no, Bool.toNat_false, ite_eq_left hw]
  rfl

-- Stepping rule for `GeneratorCmd.readArity` when `n ≤ locality` and `n ≤ X`.
private theorem arity_run (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (n : ℕ)
    (hk : n ≤ s.get .locality) (hl : n ≤ s.get .X) (hx : unread s x = gammaEncode n ++ tail) :
    Runs k d x .readArity s (fun z ↦ z.get .arity = n ∧ unread z x = tail) := by
  apply bind_run (gamma_run k d x tail s .arity n (by decide) hx)
  intro z ⟨ar, remn⟩ frame
  have ok₁ := guarded_le k d x z .arity .locality (by
    rw [ar, frame.var .locality (by decide)]; exact hk)
  refine next_run ok₁ ?_
  have cap : n ≤ (z.put GeneratorVar.flag.slot 0).get .X := by
    change n ≤ z.get .X; rwa [frame.var .X (by decide)]
  refine next_run (guarded_le k d x _ .arity .X (ar ▸ cap)) ?_
  exact skip_run ⟨ar, remn⟩

/-! ## Pass 1: active-wire collection and scalar-identity detection -/

/-- Finite set of all wire identifiers occurring across a list of erased input rows `rs`. -/
@[expose] def wireSet (rs : List GeneratorRow) : Finset ℕ :=
  (rs.flatMap GeneratorRow.wires).toFinset

private theorem wireSet_concat (rs : List GeneratorRow) (r : GeneratorRow) :
    wireSet (rs ++ [r]) = wireSet rs ∪ r.wires.toFinset := by simp [wireSet, List.toFinset_append]

private theorem wireSet_sub (pre : List GeneratorRow) (row : GeneratorRow)
    (rest : List GeneratorRow) :
    wireSet pre ∪ row.wires.toFinset ⊆ wireSet (pre ++ row :: rest) := by
  rw [← wireSet_concat, show pre ++ row :: rest = (pre ++ [row]) ++ rest by simp]
  simp only [wireSet, List.flatMap_append, List.toFinset_append]
  exact Finset.subset_union_left

-- Scan and insert `ws.length` wire identifiers from the tape into the active-wire array.
private theorem scan_wires (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (ws : List ℕ)
    (set : Finset ℕ) (pool : WirePool k x.length) (sub : set ∪ ws.toFinset ⊆ pool.all)
    (names : Names set s) (ha : s.get .arity = ws.length) (hX : s.get .X = x.length)
    (cap : ws.length ≤ x.length) (hx : unread s x = ws.flatMap gammaEncode ++ tail) :
    Runs k d x (.times .arity ((GeneratorCmd.readGamma .pos .wire).seq .insertWire)) s
      (fun z ↦ Names (set ∪ ws.toFinset) z ∧ unread z x = tail) := by
  let inv := fun (pre rest : List ℕ) (st : GeneratorState) ↦ Names (set ∪ pre.toFinset) st ∧
    unread st x = rest.flatMap gammaEncode ++ tail
  have W := width_input k x.length
  have run := traverse (k := k) (d := d) (x := x) (v := .arity)
    (c := (GeneratorCmd.readGamma .pos .wire).seq .insertWire)
    ws s inv ha (by omega) (by simpa [inv] using And.intro names hx) (fun _ _ _ _ ⟨h, r⟩ ↦
      ⟨h.counter .., by simpa only [unread, get_counter] using r⟩) (by
        intro pre w rest eq st h frame
        obtain ⟨hs, tape⟩ := h
        apply bind_run (gamma_run k (d + 1) x (rest.flatMap gammaEncode ++ tail) st .wire w
          (by decide) (by simpa only [List.flatMap_cons, List.append_assoc] using tape))
        intro z ⟨atW, restEq⟩ f
        have hs' := hs.frame f (by decide) (by decide)
        have old : set ∪ pre.toFinset ⊆ pool.all := by
          intro u hu
          apply sub
          rw [← eq]
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_append, List.mem_cons] at hu ⊢
          tauto
        obtain ⟨out, ok, names⟩ := insert_name k (d + 1) x z _ w pool old hs' atW
          ((f.var .X (by decide)).trans ((frame.var .X (by decide)).trans hX))
        refine ⟨out, ok, ?_, ?_⟩
        · simpa [List.toFinset_append, Finset.union_assoc, Finset.union_left_comm,
            Finset.union_comm] using names
        · simpa only [unread, (frame_run ok).var .pos (by decide)] using restEq)
  obtain ⟨z, r, h, tailEq⟩ := run
  exact ⟨z, r, h, by simpa using tailEq⟩

-- Sentinel-packed value `3` (`0b11`) uniquely identifies the single-bit literal `[true]`.
private theorem packed_three (word : List Bool) : packedWord word = 3 ↔ word = [true] := by
  constructor
  · intro h
    rw [← packedWord_roundtrip word, h]; rfl
  · rintro rfl; rfl

-- Zero-arity row tail checking `packed = 3` and latching `certain = 1`.
private def scalarTag : GeneratorCmd := .block [.put .tmp 3, .binary .flag .eq .packed .tmp,
  .branch .flag (.put .certain 1) .skip]

private theorem scalar_tag (k d : ℕ) (x : List Bool) (s : GeneratorState) (word : List Bool)
    (b : Bool) (hb : s.get .certain = b.toNat) (hp : s.get .packed = packedWord word) :
    Runs k d x scalarTag s (fun z ↦ z.get .certain = (b || decide (word = [true])).toNat) := by
  refine next_run (assign_eval 3) ?_
  refine next_run (assign_eval (decide (packedWord word = 3)).toNat) ?_
  apply run_tail
  by_cases eq : word = [true]
  · have yes := (packed_three word).mpr eq
    apply branch_yes (by simp [get_put, yes])
    refine ⟨_, assign_eval 1, ?_⟩
    simp [get_put, eq]
  · have no := mt (packed_three word).mp eq
    apply branch_no (by simp [get_put, no]); apply skip_run
    simp +decide [get_put, hb, eq]

/-- Pass 1 loop invariant after scanning prefix `pre` of the input check occurrences. -/
structure ScanFacts (pre : List GeneratorRow) (s : GeneratorState) : Prop where
  /-- Active-wire array holds `(wireSet pre).sort` with count in `a`. -/
  names : Names (wireSet pre) s
  /-- Variable `J` counts the positive-arity rows seen so far. -/
  nonempty : s.get .J = (generatorData pre).length
  /-- Variable `certain` records whether any scanned row is the scalar identity. -/
  certain : s.get .certain = (pre.any GeneratorRow.scalarOne).toNat

/-- Preserve `ScanFacts pre` across commands untouched on `a`, the dynamic array, `J`, and
`certain`. -/
theorem ScanFacts.frame {pre : List GeneratorRow} {s z : GeneratorState} {c : GeneratorCmd}
    (h : ScanFacts pre s) (f : Frame c s z) (v : (GeneratorView.var .a).clean c = true)
    (a : (GeneratorView.arr 0).clean c = true) (j : (GeneratorView.var .J).clean c = true)
    (b : (GeneratorView.var .certain).clean c = true) : ScanFacts pre z :=
  ⟨h.names.frame f v a, (f.var _ j).trans h.nonempty, (f.var _ b).trans h.certain⟩

-- A row encoded on the remaining tape cannot have arity larger than the total tape length.
private theorem row_arity_cap (x tail : List Bool) (s : GeneratorState) (r : GeneratorRow)
    (hx : unread s x = r.encode ++ tail) : r.wires.length ≤ x.length := by
  have h := congrArg List.length hx
  simp only [unread, GeneratorRow.encode, encodeFrame, List.length_append, List.length_drop,
    ← List.flatMap_def] at h
  have := count_codes r.wires
  omega

-- Opening a row reads its arity and leaves its wire stream, word, and trailing rows on the tape.
private theorem row_open (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (r : GeneratorRow)
    (hX : s.get .X = x.length) (hK : r.wires.length ≤ s.get .locality)
    (hx : unread s x = r.encode ++ tail) : Runs k d x .readArity s (fun z ↦
      z.get .arity = r.wires.length ∧ unread z x = r.wires.flatMap gammaEncode ++
        (gammaEncode r.word.length ++ r.word ++ tail)) := by
  apply arity_run _ _ _ _ _ _ hK (hX ▸ row_arity_cap x tail s r hx)
  simpa only [GeneratorRow.encode, encodeFrame, ← List.flatMap_def, List.append_assoc] using hx

-- Positive-arity branch of `GeneratorCmd.scanRow`.
private theorem scan_nonempty (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (pre : List GeneratorRow) (r : GeneratorRow) (pool : WirePool k x.length)
    (facts : ScanFacts pre s) (sub : wireSet pre ∪ r.wires.toFinset ⊆ pool.all)
    (hX : s.get .X = x.length) (h₂ : s.get .two = 2) (ha : s.get .arity = r.wires.length)
    (pos : 0 < r.wires.length) (cap : r.wires.length ≤ x.length) (len : pre.length ≤ x.length)
    (hx : unread s x = r.wires.flatMap gammaEncode ++
      (gammaEncode r.word.length ++ r.word ++ tail)) :
    Runs k d x (.block [.inc .J,
      .times .arity ((GeneratorCmd.readGamma .pos .wire).seq .insertWire),
      .readWord]) s (fun z ↦ ScanFacts (pre ++ [r]) z ∧ unread z x = tail) := by
  let j := (generatorData pre).length
  have bound : j ≤ x.length := (List.length_filter_le ..).trans len
  have hj : s.get .J = j := facts.nonempty
  refine next_run (assign_eval (j + 1)) ?_
  let init := s.put GeneratorVar.J.slot (j + 1)
  have names : Names (wireSet pre) init := ⟨facts.names.count, fun i h ↦
    (entry_put ..).trans (facts.names.table i h)⟩
  apply bind_run (scan_wires k d x _ init _ _ pool sub names ha hX cap hx)
  intro z ⟨names', remn⟩ frame
  apply run_tail
  apply post_run (word_run k d x tail r.word z ((frame.var .X (by decide)).trans hX)
    ((frame.var .two (by decide)).trans h₂) remn)
  intro out ⟨_, tape⟩ f
  refine ⟨⟨?_, ?_, ?_⟩, tape⟩
  · rw [wireSet_concat]; exact names'.frame f (by decide) (by decide)
  · rw [f.var .J (by decide), frame.var .J (by decide)]
    simp [j, init, get_put, generatorData, pos]
  · rw [f.var .certain (by decide), frame.var .certain (by decide)]
    simpa +decide [init, get_put, GeneratorRow.scalarOne, Nat.ne_of_gt pos] using facts.certain

-- Zero-arity branch of `GeneratorCmd.scanRow`: skips wire insertion and checks `packed = 3`.
private theorem scan_empty (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (pre : List GeneratorRow) (r : GeneratorRow) (facts : ScanFacts pre s) (nil : r.wires = [])
    (hX : s.get .X = x.length) (h₂ : s.get .two = 2)
    (hx : unread s x = gammaEncode r.word.length ++ r.word ++ tail) :
    Runs k d x (GeneratorCmd.readWord.seq scalarTag) s
      (fun z ↦ ScanFacts (pre ++ [r]) z ∧ unread z x = tail) := by
  apply bind_run (word_run k d x tail r.word s hX h₂ hx)
  intro z ⟨packed, remn⟩ f
  have old := facts.frame f (by decide) (by decide) (by decide) (by decide)
  apply post_run (scalar_tag k d x z r.word _ old.certain packed)
  intro out tag g
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [wireSet_concat, nil] using old.names.frame g (by decide) (by decide)
  · simpa [generatorData, nil] using (g.var .J (by decide)).trans old.nonempty
  · simpa [GeneratorRow.scalarOne, nil] using tag
  · simpa only [unread, g.var .pos (by decide)] using remn

-- Exactness of one `GeneratorCmd.scanRow` step.
private theorem scan_row (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (pre : List GeneratorRow) (r : GeneratorRow) (pool : WirePool k x.length)
    (facts : ScanFacts pre s) (sub : wireSet pre ∪ r.wires.toFinset ⊆ pool.all)
    (hX : s.get .X = x.length) (h₂ : s.get .two = 2) (hK : r.wires.length ≤ s.get .locality)
    (len : pre.length ≤ x.length) (hx : unread s x = r.encode ++ tail) :
    Runs k d x .scanRow s (fun z ↦ ScanFacts (pre ++ [r]) z ∧ unread z x = tail) := by
  have cap := row_arity_cap x tail s r hx
  apply bind_run (row_open k d x tail s r hX hK hx)
  intro z ⟨ar, remn⟩ f
  have old := facts.frame f (by decide) (by decide) (by decide) (by decide)
  have X := (f.var .X (by decide)).trans hX
  have two := (f.var .two (by decide)).trans h₂
  apply run_tail
  by_cases nil : r.wires = []
  · apply branch_no (by simp [ar, nil])
    exact scan_empty k d x tail z pre r old nil X two (by simpa only [nil, List.flatMap_nil,
      List.nil_append] using remn)
  · have pos := List.length_pos_iff.mpr nil
    apply branch_yes (ar ▸ Nat.ne_of_gt pos)
    exact scan_nonempty k d x tail z pre r pool old sub X two ar pos cap len remn

-- Construct the `WirePool` witness for any typed `InputHamiltonianSpec`.
private theorem pool_input {Γ : LocalLiteralLanguage} {n k din : ℕ}
    (H : InputHamiltonianSpec Γ k din n) :
    ∃ pool : WirePool k (encodeInput H).length, pool.all = wireSet (inputGeneratorRows H) := by
  let all := wireSet (inputGeneratorRows H)
  have names : all.sort = activeWires H := generatorActive_input H
  have cap : all.card < (encodeInput H).length := by
    rw [← Finset.length_sort (r := (· ≤ ·)), names]; exact activeWires_lt_input_length H
  refine ⟨⟨all, cap, ?_⟩, rfl⟩
  intro w hw
  have mem : w ∈ activeWires H := by rw [← names]; simpa using hw
  obtain ⟨i, j, wire⟩ := (mem_activeWires H w).mp mem
  have lt : w < n := by omega
  exact (Nat.size_le_size (show w ≤ n + 1 by omega)).trans
    ((encodeInput_size_bounds H).2.trans (by have := width_input k (encodeInput H).length; omega))

/-- Exactness of Pass 1 (`GeneratorCmd.firstPass k`): starting from `generatorInitial` on
`encodeInput H`, parses the header `(n, H.M)`, builds the sorted active-wire table, counts
nonempty occurrences `J`, detects scalar identity in `certain`, and emits no output bits yet. -/
theorem first_pass {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) :
    let x := encodeInput H
    let rows := inputGeneratorRows H
    let start := (gammaEncode n ++ gammaEncode H.M).length
    Runs k 0 x (.firstPass k) generatorInitial (fun s ↦ ScanFacts rows s ∧ s.get .X = x.length ∧
      s.get .locality = k ∧ s.get .n = n ∧ s.get .M = rows.length ∧ s.get .rowStart = start ∧
      s.get .one = 1 ∧ s.get .two = 2 ∧ s.get .eight = 8 ∧ s.get .sixteen = 16 ∧ s.sent = []) := by
  intro x rows start
  have enc : x = (gammaEncode n ++ gammaEncode H.M) ++ rows.flatMap GeneratorRow.encode :=
    encodeInput_eq_generatorRows H
  have m : rows.length = H.M := by simp [rows, inputGeneratorRows]
  have hm := (encodeInput_size_bounds H).1
  obtain ⟨s, header, ready⟩ := eval_generatorHeader k 0 n H.M (rows.flatMap GeneratorRow.encode)
    (enc ▸ hm)
  have run : (GeneratorCmd.readHeader k).eval k 0 x generatorInitial = (false, s) := enc ▸ header
  apply next_run run
  have init : ScanFacts [] s := ⟨⟨ready.active, by simp [ArrayHolds, wireSet]⟩,
    ready.nonempty, ready.certain⟩
  have tape : unread s x = rows.flatMap GeneratorRow.encode := by
    rw [unread, show s.get .pos = start from ready.cursor.trans List.length_append.symm, enc]
    exact List.drop_left
  obtain ⟨pool, hpool⟩ := pool_input H
  let inv := fun (pre rest : List GeneratorRow) (st : GeneratorState) ↦ ScanFacts pre st ∧
    unread st x = rest.flatMap GeneratorRow.encode
  have W := width_input k x.length
  have rowBound (r : GeneratorRow) (hr : r ∈ rows) : r.wires.length ≤ k := by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simpa [inputGeneratorRow] using Nat.le_of_lt_succ (H.arity i).isLt
  have r := traverse (k := k) (d := 0) (x := x) (v := .M) (c := .scanRow) rows s inv
    (ready.occurrences.trans m.symm) (by change H.M ≤ x.length at hm; omega) ⟨init, tape⟩
    (fun _ _ _ _ ⟨h, r⟩ ↦ ⟨⟨h.names.counter .., (get_counter ..).trans h.nonempty,
      (get_counter ..).trans h.certain⟩, by simpa only [unread, get_counter] using r⟩) (by
        intro pre row rest eq st h f
        have rowMem : row ∈ rows := by rw [← eq]; simp
        have oldLen := congrArg List.length eq
        have sub : wireSet pre ∪ row.wires.toFinset ⊆ pool.all := by
          rw [hpool]; change _ ⊆ wireSet rows; rw [← eq]
          exact wireSet_sub ..
        apply scan_row k 1 x _ st pre row pool h.1 sub
          ((f.var .X (by decide)).trans (enc ▸ ready.inputLength))
          ((f.var .two (by decide)).trans ready.two)
        · rw [f.var .locality (by decide), show s.get .locality = k from ready.locality]
          exact rowBound row rowMem
        · simp only [List.length_append, List.length_cons] at oldLen
          change H.M ≤ x.length at hm; omega
        · simpa only [List.flatMap_cons] using h.2)
  apply post_run r
  intro z h f
  exact ⟨h.1, (f.var .X (by decide)).trans (enc ▸ ready.inputLength),
    (f.var .locality (by decide)).trans ready.locality,
    (f.var .n (by decide)).trans ready.wireBound,
    (f.var .M (by decide)).trans (ready.occurrences.trans m.symm),
    (f.var .rowStart (by decide)).trans (ready.rowStart.trans List.length_append.symm),
    (f.var .one (by decide)).trans ready.one, (f.var .two (by decide)).trans ready.two,
    (f.var .eight (by decide)).trans ready.eight, (f.var .sixteen (by decide)).trans ready.sixteen,
    (f.bits (by decide)).trans (by simp [GeneratorState.sent, ready.output])⟩

/-! ## Pass 2: dense reindexing and shared non-scalar prefix -/

-- Linear lookup inside the completed active-wire array recovers `names.idxOf w`.
private theorem index_scan (k d : ℕ) (x : List Bool) (s : GeneratorState) (names : List ℕ) (w : ℕ)
    (ha : s.get .a = names.length) (ht : s.get .atIndex = names.length) (hw : s.get .wire = w)
    (tab : ArrayHolds s names) (uniq : names.Nodup) (mem : w ∈ names)
    (cap : names.length ≤ generatorWidth k x.length)
    (sized : ∀ u ∈ names, u.size ≤ generatorWidth k x.length) :
    Runs k d x (.forRange .scan .a (.block [.assign .entry (.array .scan),
      .binary .flag .eq .entry .wire, .branch .flag (.copy .atIndex .scan) .skip])) s
      (fun z ↦ z.get .atIndex = names.idxOf w) := by
  let idx := names.idxOf w
  let inv := fun i (st : GeneratorState) ↦ st.get .atIndex = cutAt names.length idx i
  have bound : idx < names.length := List.idxOf_lt_length_of_mem mem
  have run := framed_range (k := k) (d := d) (x := x) (v := .scan) (lim := .a)
    (c := .block [.assign .entry (.array .scan), .binary .flag .eq .entry .wire,
      .branch .flag (.copy .atIndex .scan) .skip]) inv (by decide) ha cap
    (show inv 0 _ by simpa +decide [inv, cutAt, get_put] using ht)
    (fun _ _ _ h ↦ (get_counter ..).trans h) (by
      intro i hi st atI h f
      have read := (f.arr (by decide) i).trans (tab i hi)
      have wire := (f.var .wire (by decide)).trans hw
      have fit := sized _ (List.getElem_mem hi)
      have small := hi.le.trans cap
      have pos : st.get .atIndex = cutAt names.length idx i := h
      refine next_run (assign_eval names[i]) ?_
      refine next_run (assign_eval (decide (names[i] = w)).toNat) ?_
      apply run_tail
      by_cases eq : names[i] = w
      · have here : idx = i := by simpa only [idx, ← eq] using uniq.idxOf_getElem i hi
        apply branch_yes (by simp [get_put, eq])
        refine ⟨_, assign_eval i, ?_⟩
        simp +decide [get_put, inv, cutAt, here, atI]
      · have other : idx ≠ i := fun e ↦ eq (by simpa only [← e] using List.getElem_idxOf bound)
        have same : cutAt names.length idx i = cutAt names.length idx (i + 1) := by
          unfold cutAt; split <;> split <;> omega
        apply branch_no (by simp [get_put, eq]); apply skip_run
        simp +decide [get_put, atI, inv, pos, same])
  obtain ⟨z, r, h⟩ := run
  exact ⟨z, r, by simpa only [inv, cutAt, ite_eq_left bound] using h⟩

-- Exactness of `GeneratorCmd.writeIndex`: reads wire `w` and emits its dense index.
private theorem write_index (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (w : ℕ)
    (pool : WirePool k x.length) (names : Names pool.all s) (mem : w ∈ pool.all)
    (hx : unread s x = gammaEncode w ++ tail) : Runs k d x .writeIndex s (fun z ↦
      z.sent = s.sent ++ gammaEncode (pool.all.sort.idxOf w) ∧ unread z x = tail) := by
  apply bind_run (gamma_run k d x tail s .wire w (by decide) hx)
  intro z ⟨wire, remn⟩ f
  have old := names.frame f (by decide) (by decide)
  have cap := pool.capacity
  have W := width_input k x.length
  have count := old.count
  refine next_run (assign_eval pool.all.card) ?_
  let init := z.put GeneratorVar.atIndex.slot pool.all.card
  have count' : init.get .a = pool.all.sort.length := count.trans (Finset.length_sort ..).symm
  have start : init.get .atIndex = pool.all.sort.length := (Finset.length_sort ..).symm
  have tab : ArrayHolds init pool.all.sort := fun i hi ↦ (entry_put ..).trans (old.table i hi)
  have inNames : w ∈ pool.all.sort := by simpa using mem
  have length : pool.all.sort.length = pool.all.card := Finset.length_sort ..
  have idx := List.idxOf_lt_length_of_mem inNames
  apply bind_run (index_scan k d x init pool.all.sort w count' start wire tab (Finset.sort_nodup ..)
    inNames (by omega) (fun u hu ↦ pool.sized u (by simpa using hu)))
  intro out atW g
  have size := (g.var .a (by decide)).trans count'
  have below := idx.trans_le length.le
  refine next_run (assign_eval 1) ?_
  apply run_tail
  apply branch_yes (by simp [get_put])
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [sent_send, sent_put, g.bits (by decide)]
    simp only [init, sent_put, f.bits (by decide), get_put, atW]
    rfl
  · change x.drop (out.get .pos) = _
    rw [g.var .pos (by decide)]; exact remn

private def idxBits (active : List ℕ) (w : ℕ) := gammaEncode (active.idxOf w)

-- Stream the dense indices of all wires in one positive-arity row.
private theorem write_indices (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (ws : List ℕ)
    (pool : WirePool k x.length) (names : Names pool.all s) (sub : ws.toFinset ⊆ pool.all)
    (ha : s.get .arity = ws.length) (cap : ws.length ≤ x.length)
    (hx : unread s x = ws.flatMap gammaEncode ++ tail) :
    Runs k d x (.times .arity .writeIndex) s (fun z ↦
      z.sent = s.sent ++ ws.flatMap (idxBits pool.all.sort) ∧ unread z x = tail) := by
  let inv := fun (pre rest : List ℕ) (st : GeneratorState) ↦
    st.sent = s.sent ++ pre.flatMap (idxBits pool.all.sort) ∧
      unread st x = rest.flatMap gammaEncode ++ tail
  have W := width_input k x.length
  have r := traverse (k := k) (d := d) (x := x) (v := .arity) (c := .writeIndex) ws s inv
    ha (by omega) (by simp [inv, hx]) (fun _ _ _ _ ⟨h, r⟩ ↦ ⟨h,
      by simpa only [unread, get_counter] using r⟩) (by
        intro pre w rest eq st ⟨out, remn⟩ f
        have mem : w ∈ pool.all := sub (by rw [← eq]; simp)
        apply post_run (write_index k (d + 1) x (rest.flatMap gammaEncode ++ tail) st w pool
          (names.frame f (by decide) (by decide)) mem (by
            simpa only [List.flatMap_cons, List.append_assoc] using remn))
        intro z ⟨bits, hz⟩ _
        exact ⟨by simp [bits, out, idxBits, List.append_assoc], hz⟩)
  obtain ⟨z, r, bits, hz⟩ := r
  exact ⟨z, r, bits, by simpa using hz⟩

private def dataBits (active : List ℕ) (rs : List GeneratorRow) :=
  (generatorData rs).flatMap (fun r ↦ encodeFrame gammaEncode (r.reindex active))

private def writeRowBody : GeneratorCmd := .block [.readArity, .branch .arity (.block [
  .binary .tmp .add .arity .two, .writes [.tmp, .arity], .times .arity .writeIndex, .readWord,
  .write .packed]) .readWord]

-- Exactness of one Pass 2 row step: skips zero-arity rows and reindexes nonempty rows.
private theorem write_row (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (r : GeneratorRow)
    (pool : WirePool k x.length) (names : Names pool.all s) (sub : r.wires.toFinset ⊆ pool.all)
    (hX : s.get .X = x.length) (h₂ : s.get .two = 2) (hk : r.wires.length ≤ s.get .locality)
    (hx : unread s x = r.encode ++ tail) : Runs k d x writeRowBody s (fun z ↦
      z.sent = s.sent ++ dataBits pool.all.sort [r] ∧ unread z x = tail) := by
  have cap := row_arity_cap x tail s r hx
  apply bind_run (row_open k d x tail s r hX hk hx)
  intro z ⟨ar, remn⟩ f
  have X := (f.var .X (by decide)).trans hX
  have two := (f.var .two (by decide)).trans h₂
  have out := f.bits (by decide)
  apply run_tail
  by_cases nil : r.wires = []
  · apply branch_no (by simp [ar, nil])
    apply post_run (word_run k d x tail r.word z X two (by simpa only [nil, List.flatMap_nil,
      List.nil_append] using remn))
    intro u ⟨_, tape⟩ g
    exact ⟨by simp [g.bits (by decide), out, dataBits, generatorData, nil], tape⟩
  · have pos := List.length_pos_iff.mpr nil
    apply branch_yes (ar ▸ Nat.ne_of_gt pos)
    refine next_run (assign_eval (r.wires.length + 2)) ?_
    refine writes_next (ns := [r.wires.length + 2, r.wires.length]) (by
      simp +decide [get_put, ar]) ?_
    let init := (z.put GeneratorVar.tmp.slot (r.wires.length + 2)).send
      ([r.wires.length + 2, r.wires.length].flatMap gammaEncode)
    have old := names.frame f (by decide) (by decide)
    have tab : Names pool.all init := ⟨old.count, fun i h ↦ (entry_put ..).trans (old.table i h)⟩
    apply bind_run (write_indices k d x _ init r.wires pool tab sub ar cap remn)
    intro u ⟨bits, tailEq⟩ g
    apply bind_run (word_run k d x tail r.word u ((g.var .X (by decide)).trans X)
      ((g.var .two (by decide)).trans two) tailEq)
    intro v ⟨packed, endEq⟩ f'
    refine write_next packed (skip_run ⟨?_, endEq⟩)
    have endOut := f'.bits (by decide)
    simp [sent_send, endOut, bits, init, sent_put, out, dataBits, generatorData, pos,
      GeneratorRow.reindex, encodeFrame, List.append_assoc, List.flatMap_def, Function.comp_def]
    rfl

/-- Parsed input-tape snapshot consumed by Pass 2 and mode dispatch: packages the sequence of
encoded `GeneratorRow` records, their active-wire pool, and the tape offset `start` right after
the `(n, M)` header. -/
structure Records (k : ℕ) (x : List Bool) where
  /-- All `M` check occurrences on the input tape in original order. -/
  rows : List GeneratorRow
  /-- Active-wire pool covering every wire in `rows` with headroom `< x.length`. -/
  pool : WirePool k x.length
  /-- Exact match between `pool.all` and `wireSet rows`. -/
  active : pool.all = wireSet rows
  /-- Bit offset of the first row on tape `x`. -/
  start : ℕ
  /-- Suffix of `x` from `start` equals the flattened row encodings. -/
  suffix : x.drop start = rows.flatMap GeneratorRow.encode
  /-- Header length does not exceed the input tape length. -/
  startBound : start ≤ x.length
  /-- Number of rows does not exceed the input tape length. -/
  countBound : rows.length ≤ x.length
  /-- Every row respects the family locality bound `k`. -/
  locality : ∀ r ∈ rows, r.wires.length ≤ k

/-- Package any typed `InputHamiltonianSpec` into a `Records` snapshot for `encodeInput H`. -/
theorem input_records {Γ : LocalLiteralLanguage} {k din n : ℕ}
    (H : InputHamiltonianSpec Γ k din n) : ∃ rs : Records k (encodeInput H),
    rs.rows = inputGeneratorRows H ∧ rs.start = (gammaEncode n ++ gammaEncode H.M).length := by
  obtain ⟨pool, h⟩ := pool_input H
  have enc : encodeInput H = (gammaEncode n ++ gammaEncode H.M) ++
      (inputGeneratorRows H).flatMap GeneratorRow.encode := encodeInput_eq_generatorRows H
  refine ⟨⟨_, pool, h, _, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
  · rw [enc]; exact List.drop_left
  · rw [enc]; simp only [List.length_append]; omega
  · simpa only [inputGeneratorRows, List.length_map, List.length_finRange] using
      (encodeInput_size_bounds H).1
  · intro r hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    simpa [inputGeneratorRow] using Nat.le_of_lt_succ (H.arity i).isLt

/-- State precondition for Pass 2 (`writeRows`): scalar metadata and the completed sorted
active-wire array match `rs`. -/
structure RowsReady {k : ℕ} {x : List Bool} (rs : Records k x) (s : GeneratorState) : Prop where
  /-- Stored input length equals `x.length`. -/
  length : s.get .X = x.length
  /-- Constant slot `two = 2`. -/
  two : s.get .two = 2
  /-- Stored locality bound equals `k`. -/
  locality : s.get .locality = k
  /-- Stored row count `M` equals `rs.rows.length`. -/
  count : s.get .M = rs.rows.length
  /-- Stored nonempty-row count `J` equals `(generatorData rs.rows).length`. -/
  dataCount : s.get .J = (generatorData rs.rows).length
  /-- Saved rewind offset `rowStart` equals `rs.start`. -/
  start : s.get .rowStart = rs.start
  /-- Completed active-wire array holds `rs.pool.all.sort`. -/
  names : Names rs.pool.all s

/-- Preserve `RowsReady rs` across any command clean on its metadata scalars and the array. -/
theorem RowsReady.frame {k : ℕ} {x : List Bool} {rs : Records k x} {c : GeneratorCmd}
    {s z : GeneratorState} (h : RowsReady rs s) (f : Frame c s z)
    (ok : [GeneratorVar.X, .two, .locality, .M, .J, .rowStart, .a].all
      (fun v ↦ (GeneratorView.var v).clean c) = true) (tab : (GeneratorView.arr 0).clean c = true) :
    RowsReady rs z :=
  have keep := List.all_eq_true.mp ok
  ⟨(f.var _ (keep _ (by decide))).trans h.length, (f.var _ (keep _ (by decide))).trans h.two,
    (f.var _ (keep _ (by decide))).trans h.locality, (f.var _ (keep _ (by decide))).trans h.count,
    (f.var _ (keep _ (by decide))).trans h.dataCount, (f.var _ (keep _ (by decide))).trans h.start,
    h.names.frame f (keep _ (by decide)) tab⟩

/-- Exactness of Pass 2 (`GeneratorCmd.writeRows`): rewinds to `rowStart`, emits `J`, and
streams the length-prefixed block of densely reindexed positive-arity check rows. -/
theorem write_rows (k d : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (ready : RowsReady rs s) : Runs k d x .writeRows s (fun z ↦ z.sent = s.sent ++
      encodeFrame (encodeFrame gammaEncode) ((generatorData rs.rows).map
        (GeneratorRow.reindex rs.pool.all.sort))) := by
  have start := ready.start
  have bound := rs.startBound
  refine next_run (assign_eval rs.start) ?_
  refine write_next (v := .J) (n := (generatorData rs.rows).length) ready.dataCount ?_
  let init := (s.put GeneratorVar.pos.slot rs.start).send
    (gammaEncode (generatorData rs.rows).length)
  let inv := fun (pre rest : List GeneratorRow) (st : GeneratorState) ↦ st.sent = init.sent ++
    dataBits rs.pool.all.sort pre ∧ unread st x = rest.flatMap GeneratorRow.encode
  have W := width_input k x.length
  have count := rs.countBound
  have initNames : Names rs.pool.all init := ⟨ready.names.count, fun i hi ↦
    (entry_put ..).trans (ready.names.table i hi)⟩
  have r := traverse (k := k) (d := d) (x := x) (v := .M) (c := writeRowBody) rs.rows init inv
    ready.count (by omega) (by simpa [inv, dataBits, generatorData, unread, init, get_send, get_put]
      using rs.suffix) (fun _ _ _ _ ⟨bits, tape⟩ ↦ ⟨bits,
        by simpa only [unread, get_counter] using tape⟩) (by
          intro pre row rest eq st ⟨bits, tape⟩ f
          have mem : row ∈ rs.rows := by rw [← eq]; simp
          have sub : row.wires.toFinset ⊆ rs.pool.all := by
            intro w hw; rw [rs.active]; apply List.mem_toFinset.mpr
            exact List.mem_flatMap.mpr ⟨row, mem, List.mem_toFinset.mp hw⟩
          apply post_run (write_row k (d + 1) x _ st row rs.pool
            (initNames.frame f (by decide) (by decide)) sub
            ((f.var .X (by decide)).trans ready.length)
            ((f.var .two (by decide)).trans ready.two) (by
              rw [f.var .locality (by decide), show init.get .locality = k from ready.locality]
              exact rs.locality row mem) (by simpa only [List.flatMap_cons] using tape))
          intro z ⟨out, remn⟩ _
          exact ⟨by simp only [dataBits, generatorData, List.filter_append, List.flatMap_append,
            out, bits, List.append_assoc], remn⟩)
  apply run_tail
  apply post_run r
  intro z h _
  simp only [h.1, init, sent_send, sent_put, encodeFrame, List.length_map, List.map_map,
    ← List.flatMap_def, List.append_assoc, dataBits, Function.comp_def]

/-- Shared bit-level wire prefix emitted for both non-scalar modes (`mode = 0` and `mode = 1`):
version `1`, `mode`, block count `7`, singleton header block `[[n, k, a, J, p]]`, active-wire
singleton block, and densely reindexed term block. -/
@[expose] def prefixBits (mode n k p : ℕ) (active : List ℕ) (terms : List (List ℕ)) : List Bool :=
  [1, mode, 7].flatMap gammaEncode ++ blockBits [[n, k, active.length, terms.length, p]] ++
    blockBits (active.map fun w ↦ [w]) ++ blockBits terms

private def nameBody : GeneratorCmd := .block [.constants [1], .assign .entry (.array .scan),
  .write .entry]

-- Emit the `a` singleton active-wire rows `[w]` from the sorted dynamic array.
private theorem write_names (k d : ℕ) (x : List Bool) (s : GeneratorState)
    (pool : WirePool k x.length) (names : Names pool.all s) :
    Runs k d x (.forRange .scan .a nameBody) s (fun z ↦
      z.sent = s.sent ++ pool.all.sort.flatMap (fun w ↦ encodeFrame gammaEncode [w])) := by
  have W := width_input k x.length
  have count : pool.all.sort.length = pool.all.card := Finset.length_sort ..
  have cap := pool.capacity
  apply emit_list (k := k) (d := d) (x := x) (v := .scan) (lim := .a) (c := nameBody) s
    (pool.all.sort (· ≤ ·)) (fun w ↦ encodeFrame gammaEncode [w]) (by decide) (by decide)
    (names.count.trans count.symm) (by omega)
  intro i hi st atI f
  have h := (f.arr (by decide) i).trans (names.table i hi)
  have sized := pool.sized (pool.all.sort[i]) (by
    simpa only [Finset.mem_sort] using List.getElem_mem hi)
  have guard : i ≤ generatorWidth k x.length := by omega
  refine next_run (c := .constants [1]) (by rfl) ?_
  refine next_run (assign_eval pool.all.sort[i]) ?_
  refine write_next (v := .entry) (n := pool.all.sort[i]) rfl (skip_run ?_)
  simp [sent_send, sent_put, encodeFrame, List.append_assoc]

/-- Exactness of `GeneratorCmd.writePrefix mode`: emits `prefixBits mode n k p` for the
completed Pass 1 active-wire table and Pass 2 reindexed term block. -/
theorem write_prefix (k d mode n p : ℕ) (x : List Bool) (s : GeneratorState)
    (rs : Records k x) (h : RowsReady rs s) (hn : s.get .n = n) (hp : s.get .p = p) :
    Runs k d x (.writePrefix mode) s (fun z ↦ z.sent = s.sent ++ prefixBits mode n k p
      rs.pool.all.sort ((generatorData rs.rows).map (GeneratorRow.reindex rs.pool.all.sort))) := by
  let a := rs.pool.all.card
  let j := (generatorData rs.rows).length
  let bs := [1, mode, 7, 1, 5].flatMap gammaEncode
  let hdr := [n, k, a, j, p].flatMap gammaEncode
  let init := ((s.send bs).send hdr).send (gammaEncode a)
  refine next_run (c := .constants _) (by rfl) ?_
  refine writes_next (ns := [n, k, a, j, p]) (by
    simp only [List.map_cons, List.map_nil, get_send, hn, h.locality, h.names.count,
      h.dataCount, hp]; rfl) ?_
  refine write_next (v := .a) (n := a) h.names.count ?_
  have names : Names rs.pool.all init := ⟨h.names.count, h.names.table⟩
  apply bind_run (write_names k d x init rs.pool names)
  intro z bits f
  have ready : RowsReady rs init := ⟨h.length, h.two, h.locality, h.count, h.dataCount,
    h.start, names⟩
  apply run_tail
  apply post_run (write_rows k d x z rs (ready.frame f (by decide) (by decide)))
  intro out endOut _
  simp only [endOut, bits, init, bs, hdr, a, j, sent_send, prefixBits, blockBits, encodeFrame,
    List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.length_map,
    Finset.length_sort, List.map_map, List.flatMap_def, List.append_assoc, Function.comp_def]

end CombinatorialSoundness.SwapSampler

end
