/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Records
import Mathlib.Tactic.Tauto

/-!
# First pass: active names, multiplicities and scalar bits

Each step extends a prefix of the explicit input, not a prefix of the ambient wires. At a
positive arity the machine inserts the operand names into a sorted array and increments
the retained count once, even if every name is already present. At zero arity it checks
for the sentinel value three. Packing is injective, so this test finds exactly `[true]`.

* `ScanFacts` relates the three accumulators to the scanned prefix.
* `ScanFacts.certain_zero_iff` uses the canonical scalar convention only to interpret
  the absence of a scalar one as all scalar bits being zero.
* `first_pass` yields `RowsReady` for the emission pass. In particular `M` still holds the
  original count. The arity limit is the only premise about the input list.

The prefix traversal adapts `SwapSampler/Generator/InputPasses.lean` from
`combinatorial_soundness`, with capacity established directly from the raw tape.
-/

public section

namespace SpectralSoundness.Generator

open Complexity

-- Adding an occurrence can enlarge the support only by names in its own operand list.
private theorem wireSet_concat (rs : List Row) (r : Row) :
    wireSet (rs ++ [r]) = wireSet rs ∪ r.wires.toFinset := by simp [wireSet, List.toFinset_append]

private theorem wireSet_sub (pre : List Row) (row : Row) (rest : List Row) :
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
structure ScanFacts (pre : List Row) (s : GeneratorState) : Prop where
  /-- Active-wire array holds `(wireSet pre).sort` with count in `a`. -/
  names : Names (wireSet pre) s
  /-- Variable `J` counts the positive-arity rows seen so far. -/
  nonempty : s.get .J = (generatorData pre).length
  /-- The latch records exactly the zero-arity word `[true]`. -/
  certain : s.get .certain = (pre.any Row.scalarOne).toNat

/-- Preserve `ScanFacts pre` across commands untouched on `a`, the dynamic array, `J`, and
`certain`. -/
theorem ScanFacts.frame {pre : List Row} {s z : GeneratorState} {c : GeneratorCmd}
    (h : ScanFacts pre s) (f : Frame c s z) (v : (GeneratorView.var .a).clean c = true)
    (a : (GeneratorView.arr 0).clean c = true) (j : (GeneratorView.var .J).clean c = true)
    (b : (GeneratorView.var .certain).clean c = true) : ScanFacts pre z :=
  ⟨h.names.frame f v a, (f.var _ j).trans h.nonempty, (f.var _ b).trans h.certain⟩

/-- Only the single-bit word on a row with no operands can set the scalar latch. -/
theorem ScanFacts.certain_one_iff {rows : List Row} {s : GeneratorState} (h : ScanFacts rows s) :
    s.get .certain = 1 ↔ ∃ r ∈ rows, r.wires = [] ∧ r.word = [true] := by
  simp only [h.certain, Bool.toNat_eq_one, List.any_eq_true, Row.scalarOne,
    decide_eq_true_eq, List.length_eq_zero_iff]

/-- For canonical scalar words the unset latch means every scalar bit was zero. -/
theorem ScanFacts.certain_zero_iff {rows : List Row} {s : GeneratorState} (h : ScanFacts rows s)
    (canonical : CanonicalScalars rows) :
    s.get .certain = 0 ↔ ∀ r ∈ rows, r.wires = [] → r.word = [false] := by
  simp only [h.certain, Bool.toNat_eq_zero, List.any_eq_false, Row.scalarOne,
    decide_eq_true_eq, List.length_eq_zero_iff]
  constructor
  · intro no r hr empty
    exact (canonical r hr empty).resolve_right (fun one ↦ no r hr ⟨empty, one⟩)
  · rintro zero r hr ⟨empty, one⟩
    rw [zero r hr empty] at one
    contradiction

/-- An empty dictionary distinguishes scalar-only input, including the empty list. -/
theorem ScanFacts.no_active_iff {rows : List Row} {s : GeneratorState} (h : ScanFacts rows s) :
    s.get .a = 0 ↔ ∀ r ∈ rows, r.wires = [] := by
  rw [h.names.count, Finset.card_eq_zero, wireSet, List.toFinset_eq_empty_iff,
    List.flatMap_eq_nil_iff]

-- Positive-arity branch of `GeneratorCmd.scanRow`.
private theorem scan_nonempty (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (pre : List Row) (r : Row) (pool : WirePool k x.length)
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
    simpa +decide [init, get_put, Row.scalarOne, Nat.ne_of_gt pos] using facts.certain

-- Zero-arity branch of `GeneratorCmd.scanRow`: skips wire insertion and checks `packed = 3`.
private theorem scan_empty (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (pre : List Row) (r : Row) (facts : ScanFacts pre s) (nil : r.wires = [])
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
  · simpa [Row.scalarOne, nil] using tag
  · simpa only [unread, g.var .pos (by decide)] using remn

-- Exactness of one `GeneratorCmd.scanRow` step.
private theorem scan_row (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (pre : List Row) (r : Row) (pool : WirePool k x.length)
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

/-- The post-scan state retains both header fields and a rewind point alongside the array. -/
structure RowsReady (k n : ℕ) (rows : List Row) (s : GeneratorState) : Prop where
  /-- Sorted active names, retained row count and scalar latch. -/
  scan : ScanFacts rows s
  /-- Input length for replay guards. -/
  length : s.get .X = (inputBits n rows).length
  /-- The compiled arity bound remains available for replay. -/
  locality : s.get .locality = k
  /-- Ambient bound from the first header code. -/
  wireBound : s.get .n = n
  /-- The original denominator is not replaced by the number of positive-arity rows. -/
  count : s.get .M = rows.length
  /-- Replay starts immediately after the two header codes. -/
  start : s.get .rowStart = (headerBits n rows.length).length
  /-- Constant used by the word reader and output framing. -/
  two : s.get .two = 2

/-- Commands that avoid the saved metadata and array can precede or follow a replay. -/
theorem RowsReady.frame {k n : ℕ} {rows : List Row} {c : GeneratorCmd} {s z : GeneratorState}
    (h : RowsReady k n rows s) (f : Frame c s z)
    (ok : [GeneratorVar.X, .two, .locality, .n, .M, .J, .rowStart, .a, .certain].all
      (fun v ↦ (GeneratorView.var v).clean c) = true) (tab : (GeneratorView.arr 0).clean c = true) :
    RowsReady k n rows z :=
  have keep := List.all_eq_true.mp ok
  ⟨h.scan.frame f (keep _ (by simp)) tab (keep _ (by simp)) (keep _ (by simp)),
    (f.var _ (keep _ (by simp))).trans h.length,
    (f.var _ (keep _ (by simp))).trans h.locality,
    (f.var _ (keep _ (by simp))).trans h.wireBound,
    (f.var _ (keep _ (by simp))).trans h.count,
    (f.var _ (keep _ (by simp))).trans h.start,
    (f.var _ (keep _ (by simp))).trans h.two⟩

/-- Parse the header and build the sorted address table from scratch, emitting no bits.
No recognizer, precomputed support, or per-wire bound is required. -/
theorem first_pass (k n : ℕ) (rows : List Row) (rowBound : ∀ r ∈ rows, r.wires.length ≤ k) :
    Runs k 0 (inputBits n rows) (.firstPass k) generatorInitial
      (fun s ↦ RowsReady k n rows s ∧ s.sent = []) := by
  let x := inputBits n rows
  have hm : rows.length ≤ x.length := count_le_input_length n rows
  obtain ⟨s, header, ready⟩ := eval_generatorHeader k 0 n rows.length (rows.flatMap Row.encode) hm
  apply next_run header
  have init : ScanFacts [] s := ⟨⟨ready.active, by simp [ArrayHolds, wireSet]⟩,
    ready.nonempty, ready.certain⟩
  have tape : unread s x = rows.flatMap Row.encode := by
    rw [unread, ready.cursor]
    exact List.drop_left
  let pool := inputPool k n rows
  let inv := fun (pre rest : List Row) (st : GeneratorState) ↦ ScanFacts pre st ∧
    unread st x = rest.flatMap Row.encode
  have W := width_input k x.length
  have run := traverse (k := k) (d := 0) (x := x) (v := .M) (c := .scanRow) rows s inv
    ready.occurrences (by omega) ⟨init, tape⟩
    (fun _ _ _ _ ⟨h, r⟩ ↦ ⟨⟨h.names.counter .., (get_counter ..).trans h.nonempty,
      (get_counter ..).trans h.certain⟩, by simpa only [unread, get_counter] using r⟩) (by
        intro pre row rest eq st h f
        have rowMem : row ∈ rows := by rw [← eq]; simp
        have oldLen := congrArg List.length eq
        have sub : wireSet pre ∪ row.wires.toFinset ⊆ pool.all := by
          change _ ⊆ wireSet rows; rw [← eq]
          exact wireSet_sub ..
        apply scan_row k 1 x _ st pre row pool h.1 sub
          ((f.var .X (by decide)).trans ready.inputLength)
          ((f.var .two (by decide)).trans ready.two)
        · rw [f.var .locality (by decide), show s.get .locality = k from ready.locality]
          exact rowBound row rowMem
        · simp only [List.length_append, List.length_cons] at oldLen
          omega
        · simpa only [List.flatMap_cons] using h.2)
  apply post_run run
  intro z h f
  exact ⟨⟨h.1, (f.var .X (by decide)).trans ready.inputLength,
    (f.var .locality (by decide)).trans ready.locality,
    (f.var .n (by decide)).trans ready.wireBound,
    (f.var .M (by decide)).trans ready.occurrences,
    (f.var .rowStart (by decide)).trans ready.rowStart,
    (f.var .two (by decide)).trans ready.two⟩, (f.bits (by decide)).trans ready.output⟩

end SpectralSoundness.Generator

end
