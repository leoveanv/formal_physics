/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Adapter.Record
public import SpectralSoundness.Adapter.Stream
import SpectralSoundness.Generator.Records

/-!
# Scalar promotion on the original occurrence tape

The header emits the enlarged wire bound and the unchanged record count. The current
fresh name starts at the old binary wire bound and advances once per record. The loop
counts records, not names: only the size of the enlarged bound needs a width estimate.

* A nonempty port list is copied in order. A scalar instead takes the current fresh name.
* The sentinel contributes one bit to the size of the packed word, precisely the length
  increase due to the tag. The original arity selects that tag at the raw output step.
* `promotion_stream` identifies the result of the tagged stream with the entire promoted
  tape, so the clocked transducer can be used before the dictionary compiler.
-/

public section

namespace SpectralSoundness.Generator

open Complexity

-- Reversing the accumulator recovers even a run of zeros immediately after the sentinel.
private theorem packed_bits (word : List Bool) :
    (packedWord word).bits.reverse = true :: word := by
  induction word using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih =>
    have step : packedWord (w ++ [b]) = Nat.bit b (packedWord w) := by
      unfold packedWord
      rw [List.foldl_append]
      cases b <;> rfl
    rw [step, Nat.bits_append_bit _ _ (fun h ↦ False.elim ((packedWord_pos w).ne' h)),
      List.reverse_cons, ih, List.cons_append]

-- The count fits numerically, whereas only the bit width of the ambient bound must fit.
private theorem promoted_size (k n : ℕ) (rows : List Row) :
    (n + rows.length).size ≤ generatorWidth k (inputBits n rows).length := by
  let X := (inputBits n rows).length
  have hn : n.size ≤ X := by
    have := Nat.size_le_size (show n ≤ n + 1 from Nat.le_succ n)
    have := (gammaEncode_length n).2.1
    simp only [X, inputBits, headerBits, List.length_append]
    omega
  have hm : rows.length ≤ X := count_le_input_length n rows
  refine le_trans (b := X + 1) ?_ ((show X + 1 ≤ 128 * (X + 1) by omega).trans
    (width_input k X))
  rw [Nat.size_le, Nat.pow_succ]
  have := Nat.size_le.mp hn
  have : X < 2 ^ X := Nat.lt_two_pow_self
  omega

-- A port is decoded and re-encoded with no renumbering or deduplication.
private def copyPort : GeneratorCmd :=
  (GeneratorCmd.readGamma .pos .wire).seq (.write .wire)

private theorem copy_ports (k : ℕ) (x tail : List Bool) (s : GeneratorState) (ws : List ℕ)
    (arity : s.get .arity = ws.length) (cap : ws.length ≤ x.length)
    (tape : unread s x = ws.flatMap gammaEncode ++ tail) :
    Runs k 1 x (.times .arity copyPort) s (fun z ↦
      z.sent = s.sent ++ ws.flatMap gammaEncode ∧ unread z x = tail) := by
  let inv := fun (pre rest : List ℕ) (st : GeneratorState) ↦
    st.sent = s.sent ++ pre.flatMap gammaEncode ∧
      unread st x = rest.flatMap gammaEncode ++ tail
  have := width_input k x.length
  apply post_run (traverse (k := k) (d := 1) (x := x) (v := .arity) (c := copyPort)
    ws s inv arity (by omega) ⟨(List.append_nil _).symm, tape⟩
    (fun _ _ _ _ h ↦ h) ?_)
  · intro z h _
    exact ⟨h.1, h.2⟩
  intro pre w rest _ st ⟨sent, remn⟩ _
  apply bind_run (gamma_run k 2 x (rest.flatMap gammaEncode ++ tail) st .wire w
    (by decide) (by simpa only [List.flatMap_cons, List.append_assoc] using remn))
  intro z ⟨wire, remn'⟩ f
  refine ⟨z.send (gammaEncode (z.get .wire)), rfl, ?_, remn'⟩
  rw [sent_send, wire, f.bits (by decide), sent, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

-- Only the scalar branch inserts a port. Neither branch changes the tag's source register.
private def promotePorts : GeneratorCmd :=
  .branch .arity ((GeneratorCmd.write .arity).seq (.times .arity copyPort))
    (.block [.constants [1], .write .n])

private theorem promote_ports (k n : ℕ) (x tail : List Bool) (s : GeneratorState) (r : Row)
    (name : s.get .n = n) (arity : s.get .arity = r.wires.length)
    (cap : r.wires.length ≤ x.length) (tape : unread s x = r.wires.flatMap gammaEncode ++ tail) :
    Runs k 1 x promotePorts s (fun z ↦
      z.sent = s.sent ++ encodeFrame gammaEncode (promotedRecord n 0 r).wires ∧
      unread z x = tail) := by
  by_cases nil : r.wires = []
  · apply branch_no (by rw [arity, nil]; rfl)
    refine next_run (z := s.send ([1].flatMap gammaEncode)) rfl ?_
    refine write_next (n := n) (by exact name) ?_
    apply skip_run
    constructor
    · simp [sent_send, promotedRecord, nil, encodeFrame, List.append_assoc]
    · change unread s x = _
      simpa only [nil, List.flatMap_nil, List.nil_append] using tape
  · apply branch_yes (arity ▸ (List.length_pos_iff.mpr nil).ne')
    apply write_next arity
    apply post_run (copy_ports k x tail (s.send (gammaEncode r.wires.length)) r.wires
      arity cap tape)
    intro z ⟨sent, remn⟩ _
    exact ⟨by rw [sent, sent_send, List.append_assoc, promotedRecord, ite_eq_right nil]; rfl, remn⟩

-- The sentinel contributes exactly the bit needed for the tag in the new length field.
private def promoteBody : GeneratorCmd := .block [
  .readArity, promotePorts, .readWord, .unary .tmp .size .packed, .write .tmp, .inc .n]

private theorem promoted_encoding (n : ℕ) (r : Row) :
    (promotedRecord n 0 r).encode =
      encodeFrame gammaEncode (promotedRecord n 0 r).wires ++
        gammaEncode (r.word.length + 1) ++ ((r.wires.length == 0) :: r.word) := by
  by_cases nil : r.wires = [] <;> simp [Row.encode, promotedRecord, nil]

-- Stop the ordinary command after the length field. The next step uses the original
-- arity and the entire packed word to append the raw, not gamma-encoded, suffix.
private theorem promote_body (k n : ℕ) (x tail : List Bool) (s : GeneratorState) (r : Row)
    (hX : s.get .X = x.length) (two : s.get .two = 2) (name : s.get .n = n)
    (fit : (n + 1).size ≤ generatorWidth k x.length)
    (hk : r.wires.length ≤ s.get .locality) (tape : unread s x = r.encode ++ tail) :
    Runs k 1 x promoteBody s (fun z ↦
      z.get .n = n + 1 ∧ unread z x = tail ∧
      (z.send (taggedSuffix z)).sent = s.sent ++ (promotedRecord n 0 r).encode) := by
  have cap := row_arity_cap x tail s r tape
  have len : r.word.length ≤ x.length := by
    have := congrArg List.length tape
    simp only [unread, List.length_drop, Row.encode, List.length_append] at this
    omega
  apply bind_run (row_open k 1 x tail s r hX hk tape)
  intro u ⟨arity, ports⟩ f
  apply bind_run (promote_ports k n x _ u r ((f.var .n (by decide)).trans name) arity cap ports)
  intro v ⟨sent, word⟩ g
  have X := (g.var .X (by decide)).trans ((f.var .X (by decide)).trans hX)
  have mark := (g.var .two (by decide)).trans ((f.var .two (by decide)).trans two)
  apply bind_run (word_run k 1 x tail r.word v X mark word)
  intro z ⟨packed, remn⟩ h
  have size : (packedWord r.word).size = r.word.length + 1 := by
    simpa only [List.length_reverse, Nat.size_eq_bits_len, List.length_cons] using
      congrArg List.length (packed_bits r.word)
  have old := (h.var .n (by decide)).trans ((g.var .n (by decide)).trans
    ((f.var .n (by decide)).trans name))
  have tag := (h.var .arity (by decide)).trans ((g.var .arity (by decide)).trans arity)
  refine next_run (assign_eval (r.word.length + 1)) ?_
  refine write_next (n := r.word.length + 1) rfl ?_
  refine next_run (assign_eval (n + 1)) ?_
  apply skip_run
  refine ⟨rfl, remn, ?_⟩
  simp +decide only [sent_send, sent_put, taggedSuffix, get_put, get_send, ↓reduceIte,
    tag, packed, packed_bits, List.drop_succ_cons, List.drop_zero, h.bits (by decide), sent,
    f.bits (by decide), promoted_encoding, List.append_assoc]

-- Advancing one occurrence also advances the first available name for the suffix.
private theorem promoted_shift (n : ℕ) :
    (fun i ↦ promotedRecord n (i + 1)) = promotedRecord (n + 1) := by
  funext i r
  rw [promotedRecord, promotedRecord, Nat.add_comm i 1, Nat.add_assoc]

-- The counter update changes no scalar slot. All unvisited fresh names are bounded by
-- the same final value, so the bit-width budget is independent of the current row.
private theorem promote_rows (k n : ℕ) (x : List Bool) (rows : List Row) (s : GeneratorState)
    (bound : ∀ r ∈ rows, r.wires.length ≤ k)
    (fit : (n + rows.length).size ≤ generatorWidth k x.length)
    (hX : s.get .X = x.length) (two : s.get .two = 2) (locality : s.get .locality = k)
    (name : s.get .n = n) (tape : unread s x = rows.flatMap Row.encode) :
    (generatorIter (taggedStep k promoteBody x) 1 rows.length s).2.sent =
      s.sent ++ (rows.mapIdx (promotedRecord n)).flatMap Row.encode := by
  induction rows generalizing n s with
  | nil => simp only [List.length_nil, generatorIter, List.mapIdx_nil, List.flatMap_nil,
      List.append_nil]
  | cons r rs ih =>
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm] at fit
    have next := (Nat.size_le_size (Nat.le_add_right (n + 1) rs.length)).trans fit
    have hk : r.wires.length ≤ s.get .locality := locality ▸ bound r List.mem_cons_self
    rw [List.flatMap_cons] at tape
    obtain ⟨z, run, fresh, remn, sent⟩ := promote_body k n x _ s r hX two name next hk tape
    have frame := frame_run run
    have rest := ih (n + 1) ((z.send (taggedSuffix z)).put 1 rs.length)
      (fun a ha ↦ bound a (List.mem_cons_of_mem _ ha)) fit
      ((frame.var .X (by decide)).trans hX) ((frame.var .two (by decide)).trans two)
      ((frame.var .locality (by decide)).trans locality) fresh remn
    rw [sent_put, sent, List.append_assoc] at rest
    simpa only [List.length_cons, generatorIter, taggedStep, run, List.mapIdx_cons,
      promoted_shift, List.flatMap_cons] using rest

-- Keep the starting name in n while publishing the final bound from a scratch cell.
private def promoteHeader (k : ℕ) : GeneratorCmd :=
  .block [.readHeader k, .binary .tmp .add .n .M, .write .tmp, .write .M]

/-- One fixed pair of commands implements the exact tape rewrite for every list of
bounded-arity records, without a restriction on scalar words or on the ambient wire count. -/
theorem promotion_stream (k : ℕ) :
    ∃ header body : GeneratorCmd, ∀ (n : ℕ) (rows : List Row),
      (∀ r ∈ rows, r.wires.length ≤ k) →
      taggedStream k header body (inputBits n rows) =
        inputBits (n + rows.length) (rows.mapIdx (promotedRecord n)) := by
  refine ⟨promoteHeader k, promoteBody, ?_⟩
  intro n rows bound
  let x := inputBits n rows
  have count : rows.length ≤ x.length := count_le_input_length n rows
  obtain ⟨s, read, ready⟩ := eval_generatorHeader k 0 n rows.length (rows.flatMap Row.encode) count
  have fit : (n + rows.length).size ≤ generatorWidth k x.length := promoted_size k n rows
  let start := ((s.put GeneratorVar.tmp.slot (n + rows.length)).send
    (gammaEncode (n + rows.length))).send (gammaEncode rows.length)
  have header : (promoteHeader k).eval k 0 x generatorInitial = (false, start) := by
    suffices Runs k 0 x (promoteHeader k) generatorInitial (· = start) by
      obtain ⟨_, run, rfl⟩ := this
      exact run
    refine next_run read ?_
    have name := ready.wireBound
    have length := ready.occurrences
    refine next_run (assign_eval (n + rows.length)) ?_
    refine write_next (n := n + rows.length) rfl ?_
    refine write_next (n := rows.length) (by exact length) ?_
    exact skip_run rfl
  have hm : start.get .M = rows.length := ready.occurrences
  have guard : rows.length ≤ generatorWidth k x.length := by
    have := width_input k x.length
    omega
  have suffix : unread s x = rows.flatMap Row.encode := by
    rw [unread, ready.cursor]
    exact List.drop_left
  have run := promote_rows k n x rows (start.put 1 rows.length) bound fit ready.inputLength
    ready.two ready.locality ready.wireBound suffix
  have output : start.sent = headerBits (n + rows.length) rows.length := by
    simp only [start, sent_send, sent_put, ready.output, List.nil_append, headerBits]
  rw [sent_put, output] at run
  change taggedStream k (promoteHeader k) promoteBody x = _
  simpa only [taggedStream, header, hm, ite_eq_left guard, inputBits, List.length_mapIdx] using run

end SpectralSoundness.Generator

end
