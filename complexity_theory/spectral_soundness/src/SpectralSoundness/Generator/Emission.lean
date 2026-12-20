/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Scan

/-!
# Streaming the sorted dictionary and dense occurrence table

The second pass rewinds to the saved cursor and reads all `M` rows, although it emits only
`J` rows. Each operand triggers a scan of the completed dictionary. Strict ordering makes
the matching slot unique. A positive-arity word becomes one gamma-encoded sentinel number;
no interpretation of its bits is involved.

* `write_names` and `write_rows` identify the appended blocks, including their counts.
* `emit_tables` starts with empty memory and preserves the original header, dictionary,
  counts and scalar classification for use by a subsequent command.
* `emit_tables_output` identifies the bits produced by the compiled, clocked machine.

The lookup and replay invariants adapt `SwapSampler/Generator/InputPasses.lean` from
`combinatorial_soundness`. No additional output format or application-specific pass is assumed.
-/

public section

namespace SpectralSoundness.Generator

open Complexity

open Complexity.BitRAM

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

-- Bits contributed by a prefix of occurrences, excluding the block count.
private def dataBits (active : List ℕ) (rs : List Row) :=
  (generatorData rs).flatMap (fun r ↦ encodeFrame gammaEncode (r.reindex active))

-- Replay consumes the word even on the branch that emits no row.
private def writeRowBody : GeneratorCmd := .block [.readArity, .branch .arity (.block [
  .binary .tmp .add .arity .two, .writes [.tmp, .arity], .times .arity .writeIndex, .readWord,
  .write .packed]) .readWord]

-- Exactness of one Pass 2 row step: skips zero-arity rows and reindexes nonempty rows.
private theorem write_row (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (r : Row)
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
      Row.reindex, encodeFrame, List.append_assoc, List.flatMap_def, Function.comp_def]
    rfl

/-- Rewind and emit precisely the positive-arity table, with a count of retained occurrences
rather than the count of all input rows. The loop itself still runs over the latter. -/
theorem write_rows (k d n : ℕ) (rows : List Row) (s : GeneratorState)
    (rowBound : ∀ r ∈ rows, r.wires.length ≤ k) (ready : RowsReady k n rows s) :
    Runs k d (inputBits n rows) .writeRows s (fun z ↦
      z.sent = s.sent ++ blockBits (rowTable rows)) := by
  let x := inputBits n rows
  let pool := inputPool k n rows
  let start := (headerBits n rows.length).length
  have rewind : s.get .rowStart = start := ready.start
  have bound : start ≤ x.length := by simp [start, x, inputBits]
  have suffix : x.drop start = rows.flatMap Row.encode := List.drop_left
  have fits : start.size ≤ generatorWidth k x.length := short_size (by omega)
  refine next_run (assign_eval start (congrArg some rewind) fits) ?_
  refine write_next (v := .J) (n := (generatorData rows).length) ready.scan.nonempty ?_
  let init := (s.put GeneratorVar.pos.slot start).send (gammaEncode (generatorData rows).length)
  let inv := fun (pre rest : List Row) (st : GeneratorState) ↦ st.sent = init.sent ++
    dataBits pool.all.sort pre ∧ unread st x = rest.flatMap Row.encode
  have W := width_input k x.length
  have count : rows.length ≤ x.length := count_le_input_length n rows
  have initNames : Names pool.all init := ⟨ready.scan.names.count, fun i hi ↦
    (entry_put ..).trans (ready.scan.names.table i hi)⟩
  have r := traverse (k := k) (d := d) (x := x) (v := .M) (c := writeRowBody) rows init inv
    ready.count (by omega) (by simpa [inv, dataBits, generatorData, unread, init, get_send, get_put]
      using suffix) (fun _ _ _ _ ⟨bits, tape⟩ ↦ ⟨bits,
        by simpa only [unread, get_counter] using tape⟩) (by
          intro pre row rest eq st ⟨bits, tape⟩ f
          have mem : row ∈ rows := by rw [← eq]; simp
          have sub : row.wires.toFinset ⊆ pool.all := by
            intro w hw; apply List.mem_toFinset.mpr
            exact List.mem_flatMap.mpr ⟨row, mem, List.mem_toFinset.mp hw⟩
          apply post_run (write_row k (d + 1) x _ st row pool
            (initNames.frame f (by decide) (by decide)) sub
            ((f.var .X (by decide)).trans ready.length)
            ((f.var .two (by decide)).trans ready.two) (by
              rw [f.var .locality (by decide), show init.get .locality = k from ready.locality]
              exact rowBound row mem) (by simpa only [List.flatMap_cons] using tape))
          intro z ⟨out, remn⟩ _
          exact ⟨by simp only [dataBits, generatorData, List.filter_append, List.flatMap_append,
            out, bits, List.append_assoc], remn⟩)
  apply run_tail
  apply post_run r
  intro z h _
  rw [h.1, block_bits, rowTable, row_bits_map, List.length_map]
  simp only [init, sent_send, sent_put, List.append_assoc]
  rfl

-- Each active name occupies one singleton row, so its frame length is always one.
private def nameBody : GeneratorCmd := .block [.constants [1], .assign .entry (.array .scan),
  .write .entry]

-- Emit the `a` singleton active-wire rows `[w]` from the sorted dynamic array.
private theorem write_name_body (k d : ℕ) (x : List Bool) (s : GeneratorState)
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

/-- Emit the sorted dictionary using its actual length, not the ambient wire count. -/
theorem write_names (k d n : ℕ) (rows : List Row) (s : GeneratorState)
    (names : Names (wireSet rows) s) :
    Runs k d (inputBits n rows) .writeNames s (fun z ↦
      z.sent = s.sent ++ blockBits (nameTable rows)) := by
  let pool := inputPool k n rows
  refine write_next names.count ?_
  let init := s.send (gammaEncode (wireSet rows).card)
  apply post_run (write_name_body k d _ init pool ⟨names.count, names.table⟩)
  intro z bits _
  unfold init at bits
  rw [bits, sent_send, block_bits, nameTable, row_bits_map, List.length_map,
    generatorActive, Finset.length_sort, List.append_assoc]
  rfl

/-- The two passes emit the dictionary followed by the dense table and retain the metadata.
In particular, `RowsReady.count` still gives the original denominator after emission. -/
theorem emit_tables (k n : ℕ) (rows : List Row) (rowBound : ∀ r ∈ rows, r.wires.length ≤ k) :
    Runs k 0 (inputBits n rows) (.emitTables k) generatorInitial (fun z ↦
      z.sent = blockBits (nameTable rows) ++ blockBits (rowTable rows) ∧ RowsReady k n rows z) := by
  apply bind_run (first_pass k n rows rowBound)
  intro s ⟨ready, empty⟩ _
  apply bind_run (write_names k 0 n rows s ready.scan.names)
  intro u names f
  have saved := ready.frame f (by decide) (by decide)
  apply post_run (write_rows k 0 n rows u rowBound saved)
  intro z bits g
  exact ⟨by rw [bits, names, empty, List.nil_append], saved.frame g (by decide) (by decide)⟩

/-- Canonical zero-arity words make the final scalar flag an exact two-way classification,
independent of how many positive-arity rows were emitted. -/
theorem emit_tables_canonical (k n : ℕ) (rows : List Row)
    (rowBound : ∀ r ∈ rows, r.wires.length ≤ k) (canonical : CanonicalScalars rows) :
    Runs k 0 (inputBits n rows) (.emitTables k) generatorInitial (fun z ↦
      z.sent = blockBits (nameTable rows) ++ blockBits (rowTable rows) ∧
      z.get .M = rows.length ∧ z.get .J = (generatorData rows).length ∧
      (z.get .certain = 1 ↔ ∃ r ∈ rows, r.wires = [] ∧ r.word = [true]) ∧
      (z.get .certain = 0 ↔ ∀ r ∈ rows, r.wires = [] → r.word = [false])) := by
  obtain ⟨z, run, bits, ready⟩ := emit_tables k n rows rowBound
  exact ⟨z, run, bits, ready.count, ready.scan.nonempty, ready.scan.certain_one_iff,
    ready.scan.certain_zero_iff canonical⟩

/-- The clocked bit-RAM, with no supplied table, emits exactly the two framed blocks. -/
theorem emit_tables_output (k n : ℕ) (rows : List Row) (rowBound : ∀ r ∈ rows, r.wires.length ≤ k) :
    let machine := (GeneratorCmd.emitTables k).toPolyTime k
    let x := inputBits n rows
    runBitRam machine.prog x (machine.C * (x.length + 1) ^ machine.d) =
      some (blockBits (nameTable rows) ++ blockBits (rowTable rows)) := by
  obtain ⟨z, run, bits, _⟩ := emit_tables k n rows rowBound
  intro machine x
  have actual := (GeneratorCmd.emitTables k).toPolyTime_output k (inputBits n rows)
  rw [run] at actual
  exact actual.trans (congrArg some bits)

end SpectralSoundness.Generator

end
