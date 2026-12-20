/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Rows

/-!
# Input bounds and cursor rules for raw occurrence records

The tape pays for its own counters. Each record contains an arity code, and each operand
has a gamma code at least as long as its binary width. The header leaves strict headroom
for insertion even when all names are distinct. These estimates do not require a bound on
the numeric value of a name in terms of the tape length, or even a comparison with `n`.

* `inputPool` supplies the proof of headroom and cell width used by both passes.
* `eval_generatorHeader` locates the first record and saves the cursor for replay.
* `row_open`, `gamma_run`, and `word_run` expose the exact unread suffix at each field.

The cursor rules adapt `SwapSampler/Generator/InputPasses.lean` and the header calculation
in `SwapSampler/Generator/Runtime.lean` from `combinatorial_soundness`.
-/

public section

namespace SpectralSoundness.Generator

open Complexity

-- Each Elias-gamma natural consumes at least one bit on the tape.
private theorem count_codes (ws : List ℕ) : ws.length ≤ (ws.flatMap gammaEncode).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have := (gammaEncode_length w).1
    simp only [List.flatMap_cons, List.length_cons, List.length_append]
    omega

-- Total wire occurrences across `rs` cannot exceed the bit length of their encodings.
private theorem count_wire_codes (rs : List Row) :
    (rs.flatMap Row.wires).length ≤ (rs.flatMap Row.encode).length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have := count_codes r.wires
    simp only [List.flatMap_cons, Row.encode, encodeFrame, List.length_append]
    omega

-- Even a scalar row with an empty word has a nonempty arity field.
private theorem count_rows (rows : List Row) : rows.length ≤ (rows.flatMap Row.encode).length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have := (gammaEncode_length r.wires.length).1
    simp only [List.flatMap_cons, List.length_cons, Row.encode, encodeFrame, List.length_append]
    omega

/-- The occurrence count in the second header field passes the loop guard on the raw tape. -/
theorem count_le_input_length (n : ℕ) (rows : List Row) :
    rows.length ≤ (inputBits n rows).length := by
  rw [inputBits, List.length_append]
  exact (count_rows rows).trans (Nat.le_add_left ..)

/-- The header leaves a strict margin for inserting a new name into the active array. -/
theorem active_lt_input_length (n : ℕ) (rows : List Row) :
    (wireSet rows).card < (inputBits n rows).length := by
  have cap := List.toFinset_card_le (l := rows.flatMap Row.wires)
  have := count_wire_codes rows
  have := (gammaEncode_length n).1
  simp only [inputBits, headerBits, List.length_append, wireSet]
  omega

-- A field cannot consume more bits than the concatenation in which it occurs.
private theorem field_bound {α : Type} {a : α} {xs : List α} (f : α → List Bool) (ha : a ∈ xs) :
    (f a).length ≤ (xs.flatMap f).length := by
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem ha
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

/-- Even a large binary name fits in a cell: its gamma code occurs inside a record. -/
theorem wire_size_le_input_length (n : ℕ) (rows : List Row) (w : ℕ) (hw : w ∈ wireSet rows) :
    w.size ≤ (inputBits n rows).length := by
  obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  have size := Nat.size_le_size (show w ≤ w + 1 from Nat.le_succ w)
  have gamma := (gammaEncode_length w).2.1
  have wire := field_bound gammaEncode hwr
  have row := field_bound Row.encode hr
  simp only [inputBits, Row.encode, encodeFrame, List.length_append] at row ⊢
  omega

/-- A proof-side capacity witness. The machine constructs the array by reading the tape. -/
@[expose] def inputPool (k n : ℕ) (rows : List Row) : WirePool k (inputBits n rows).length where
  all := wireSet rows
  capacity := active_lt_input_length n rows
  sized w hw := (wire_size_le_input_length n rows w hw).trans (by
    have := width_input k (inputBits n rows).length
    omega)

/-- Metadata and empty accumulators established before traversing the row stream. -/
structure HeaderReady (k n m start X : ℕ) (s : GeneratorState) : Prop where
  /-- Input length used in subsequent guards. -/
  inputLength : s.get .X = X
  /-- Fixed arity bound, independent of the tape contents. -/
  locality : s.get .locality = k
  /-- First header field, retained without a traversal of the ambient wires. -/
  wireBound : s.get .n = n
  /-- Second header field, including scalar rows. -/
  occurrences : s.get .M = m
  /-- First unread bit is the start of the row stream. -/
  cursor : s.get .pos = start
  /-- Saved copy of the cursor for replay. -/
  rowStart : s.get .rowStart = start
  /-- No scalar-one occurrence has been seen. -/
  certain : s.get .certain = 0
  /-- No positive-arity occurrence has been seen. -/
  nonempty : s.get .J = 0
  /-- The active array starts empty. -/
  active : s.get .a = 0
  /-- End-of-tape marker used when reading literal bits. -/
  two : s.get .two = 2
  /-- Parsing the header sends no bits. -/
  output : s.sent = []

-- Setup uses only the word reader's constant and the fixed arity limit.
private def initialCursor (k X : ℕ) : GeneratorState :=
  let s := (generatorInitial.put GeneratorVar.X.slot X).put GeneratorVar.locality.slot k
  (s.put GeneratorVar.two.slot 2).put GeneratorVar.pos.slot 0

private theorem eval_setup (k d : ℕ) (x : List Bool) :
    (GeneratorCmd.setup k).eval k d x generatorInitial = (false, initialCursor k x.length) := by
  have bound := width_budget k x.length
  have fit : k.size ≤ generatorWidth k x.length :=
    (size_le_self k).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos x.length)).trans
      ((Nat.mul_le_mul_right _ (show k ≤ 128 * (k + 1) by omega)).trans bound))
  have hw (n : ℕ) (h : n ≤ 128 * (x.length + 1)) := short_size (k := k) h
  simp only [GeneratorCmd.setup, GeneratorCmd.block, List.foldr_cons, List.foldr_nil,
    GeneratorCmd.put, GeneratorCmd.eval, GeneratorExpr.value, ite_eq_left fit,
    ite_eq_left (hw x.length (by omega)), ite_eq_left (hw 2 (by omega)),
    ite_eq_left (hw 0 (by omega)), initialCursor]

-- Separate header parsing from the guard and counter initialization at the saved offset.
private theorem start_rows (k d n m start : ℕ) (x : List Bool) (s : GeneratorState)
    (hX : s.get .X = x.length) (hk : s.get .locality = k) (hn : s.get .n = n)
    (hm : s.get .M = m) (hp : s.get .pos = start) (ht : s.get .two = 2)
    (ho : s.sent = []) (count : m ≤ x.length) (hstart : start ≤ x.length) :
    Runs k d x .startRows s (HeaderReady k n m start x.length) := by
  have bound : s.get .M ≤ s.get .X := by rwa [hm, hX]
  refine next_run (eval_requireLE .M .X s bound) ?_
  have fits : start.size ≤ generatorWidth k x.length := short_size (by omega)
  have zero : (0 : ℕ).size ≤ generatorWidth k x.length := Nat.zero_le _
  refine next_run (assign_eval start (congrArg some hp) fits) ?_
  refine next_run (assign_eval 0 rfl zero) ?_
  refine next_run (assign_eval 0 rfl zero) ?_
  refine next_run (assign_eval 0 rfl zero) ?_
  apply skip_run
  constructor <;> simp +decide only [get_put, sent_put, hX, hk, hn, hm, hp, ht, ho, ↓reduceIte]

/-- On any suffix following the two header codes, the header guard needs only `m ≤ X`. -/
theorem eval_generatorHeader (k d n m : ℕ) (tail : List Bool) :
    let x := headerBits n m ++ tail
    m ≤ x.length → Runs k d x (.readHeader k) generatorInitial
      (HeaderReady k n m (headerBits n m).length x.length) := by
  intro x hm
  let start := (gammaEncode n).length + (gammaEncode m).length
  let s₀ := initialCursor k x.length
  let s₁ := (s₀.put GeneratorVar.pos.slot (gammaEncode n).length).put GeneratorVar.n.slot n
  let s₂ := (s₁.put GeneratorVar.pos.slot start).put GeneratorVar.M.slot m
  have rn : (GeneratorCmd.readGamma .pos .n).eval k d x s₀ = (false, s₁) := by
    have h := eval_readGamma_code k d x (gammaEncode m ++ tail) s₀ .pos .n n
      (by change x.drop 0 = _; simp [x, headerBits, List.append_assoc])
    simpa only [show s₀.cells GeneratorVar.pos.slot = 0 by rfl, Nat.zero_add] using h
  have rm := eval_readGamma_code k d x tail s₁ .pos .M m (by
    change x.drop (gammaEncode n).length = _
    simp [x, headerBits, List.append_assoc])
  change (GeneratorCmd.readGamma .pos .M).eval k d x s₁ = (false, s₂) at rm
  have hstart : start ≤ x.length := by simp [start, x, headerBits]
  refine next_run (eval_setup k d x) ?_
  refine next_run rn ?_
  refine next_run rm ?_
  rw [headerBits, List.length_append]
  apply start_rows k d n m start x s₂ _ _ _ _ _ _ _ hm hstart
  all_goals simp +decide only [s₂, s₁, s₀, initialCursor, get_put, sent_put, ↓reduceIte]

/-- Suffix starting at the moving cursor, not the saved rewind offset. -/
abbrev unread (s : GeneratorState) (x : List Bool) : List Bool := x.drop (s.get .pos)

-- Advancing a drop offset past a matched prefix leaves the trailing suffix.
private theorem drop_prefix {α : Type} {x bs tl : List α} {p : ℕ} (h : x.drop p = bs ++ tl) :
    x.drop (p + bs.length) = tl := by rw [← List.drop_drop, h, List.drop_left]

/-- A successful gamma read consumes just one field when the destination is not the cursor. -/
theorem gamma_run (k d : ℕ) (x tail : List Bool) (s : GeneratorState)
    (v : GeneratorVar) (n : ℕ) (ne : GeneratorVar.pos.slot ≠ v.slot)
    (hx : unread s x = gammaEncode n ++ tail) : Runs k d x (.readGamma .pos v) s (fun z ↦
      z.get v = n ∧ unread z x = tail) := by
  refine ⟨_, eval_readGamma_code k d x tail s .pos v n hx, ?_, ?_⟩
  · simp only [get_put, ↓reduceIte]
  · simpa only [unread, get_put, ite_eq_right ne, ↓reduceIte] using drop_prefix hx

/-- Read an arbitrary literal into the sentinel register, leaving the next record untouched. -/
theorem word_run (k d : ℕ) (x tail word : List Bool) (s : GeneratorState)
    (hX : s.get .X = x.length) (h₂ : s.get .two = 2)
    (hx : unread s x = gammaEncode word.length ++ word ++ tail) :
    Runs k d x .readWord s (fun z ↦ z.get .packed = packedWord word ∧ unread z x = tail) := by
  obtain ⟨z, r, pos, packed, _, _⟩ := eval_generatorWord k d x tail word s _ rfl hX h₂ hx
  refine ⟨z, r, packed, ?_⟩
  rw [unread, show z.get .pos = _ from pos, Nat.add_assoc, ← List.length_append]
  exact drop_prefix hx

-- Stepping rule for `GeneratorCmd.readArity` when `n ≤ locality` and `n ≤ X`.
private theorem arity_run (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (n : ℕ)
    (hk : n ≤ s.get .locality) (hl : n ≤ s.get .X) (hx : unread s x = gammaEncode n ++ tail) :
    Runs k d x .readArity s (fun z ↦ z.get .arity = n ∧ unread z x = tail) := by
  apply bind_run (gamma_run k d x tail s .arity n (by decide) hx)
  intro z ⟨ar, remn⟩ frame
  have ok₁ := eval_requireLE (k := k) (depth := d) (x := x) .arity .locality z (by
    change z.get .arity ≤ z.get .locality
    rw [ar, frame.var .locality (by decide)]; exact hk)
  refine next_run ok₁ ?_
  have cap : n ≤ (z.put GeneratorVar.flag.slot 0).get .X := by
    change n ≤ z.get .X; rwa [frame.var .X (by decide)]
  refine next_run (eval_requireLE .arity .X _ (ar.le.trans cap)) ?_
  exact skip_run ⟨ar, remn⟩

/-- A whole encoded record on the unread suffix guarantees enough room for its arity loop. -/
theorem row_arity_cap (x tail : List Bool) (s : GeneratorState) (r : Row)
    (hx : unread s x = r.encode ++ tail) : r.wires.length ≤ x.length := by
  have h := congrArg List.length hx
  simp only [unread, Row.encode, encodeFrame, List.length_append, List.length_drop] at h
  have := count_codes r.wires
  omega

/-- Read a bounded arity and expose the wire stream followed by the length-prefixed word. -/
theorem row_open (k d : ℕ) (x tail : List Bool) (s : GeneratorState) (r : Row)
    (hX : s.get .X = x.length) (hK : r.wires.length ≤ s.get .locality)
    (hx : unread s x = r.encode ++ tail) : Runs k d x .readArity s (fun z ↦
      z.get .arity = r.wires.length ∧ unread z x = r.wires.flatMap gammaEncode ++
        (gammaEncode r.word.length ++ r.word ++ tail)) := by
  apply arity_run _ _ _ _ _ _ hK (hX ▸ row_arity_cap x tail s r hx)
  simpa only [Row.encode, encodeFrame, List.append_assoc] using hx

end SpectralSoundness.Generator

end
