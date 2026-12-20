/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Generator.Runtime

/-!
# Framing, stepping combinators, and active-wire array invariants

This module establishes the abstract reasoning layer above `GeneratorCmd.eval` shared by all
functional-correctness proofs of the swap-sampler generator: width-guard budgets, cell and
output-buffer rewrite laws, syntactic frame preservation, loop-induction and streaming
combinators, halting judgments, and exactness of sorted dynamic-array insertion.

## Role in the argument

`SwapSampler.Generator.Runtime` reduces bit-RAM execution of `swapGeneratorPolyTime` to the
total functional evaluator `GeneratorCmd.eval`. Rather than unfolding `GeneratorCmd.eval`
repeatedly in `InputPasses`, `Arithmetic`, `HostTables`, and `Correctness`, this module
provides compositional Hoare-style stepping combinators (`Runs`, `Stops`, `Frame`) and proves
that `GeneratorCmd.insertWire` maintains a strictly sorted, duplicate-free active-wire table
in the dynamic array slots `4 * i + 2`.

## Mathematical objects and key invariants

- **Word-width budgets (`width_budget`, `width_input`, `short_size`)**: every logical cell
  reserves `generatorWidth k X ≥ 128 * (k + 1) * (X + 1)` bits, so all loop indices, wire
  counts, grid coordinates, and intermediate arithmetic values pass runtime width guards.
- **Syntactic frame preservation (`GeneratorView`, `Frame`, `frame_run`)**: a boolean static
  analysis (`GeneratorView.clean`) certifies when a command cannot modify a scalar variable,
  the dynamic array, or the output buffer, letting downstream proofs discharge preservation
  side conditions automatically via `by decide`.
- **Loop and streaming combinators (`framed_times`, `framed_range`, `traverse`, `down_fold`,
  `emit_list`, `emit_range`)**: package counted loops, list traversals, descending folds (for
  polynomial long division and hexadecimal walk extraction), and table-row serialization
  against `blockBits` and `rowBits`.
- **Sorted active-wire insertion (`insertSorted`, `ArrayHolds`, `WirePool`, `Names`,
  `eval_insertWire`, `insert_name`)**: proves that `GeneratorCmd.insertWire` preserves strict
  ascending order without duplicates in the dynamic array, matching `Finset.sort` on the
  collected set of active wire identifiers.

## Main declarations

- `size_le_self`, `width_budget`, `width_input`, `short_size`, `fits_bool`, `size_succ_bound`,
  `size_mul_bound`, `ceil_sq_budget`: runtime width and bit-size bounds.
- `GeneratorState.get`, `GeneratorState.entry`, `GeneratorState.sent` and rewrite lemmas
  (`cell_put`, `get_put`, `entry_put`, `sent_send`, `send_join`, etc.): cell and output
  accessors.
- `GeneratorView`, `Frame`, `frame_run`, `Frame.var`, `Frame.arr`, `Frame.bits`: static
  framing over scalars, dynamic array entries, and output bits.
- `Runs`, `bind_run`, `next_run`, `skip_run`, `branch_no`, `branch_yes`, `run_tail`,
  `post_run`, `store_next`, `assign_eval`, `writes_next`, `write_next`: straight-line stepping.
- `framed_times`, `framed_range`, `traverse`, `down_fold`, `emit_list`, `emit_range`,
  `blockBits`, `rowBits`: loop and output-streaming combinators.
- `block_append_eval`, `Stops`, `stops_append`, `stop_yes`, `stop_no`, `stop_first`: halting
  branch combinators.
- `firstGreater`, `insertSorted`, `insert_mem`, `insert_pairwise`, `insert_sort`, `cutAt`,
  `ArrayHolds`, `eval_insertWire`, `WirePool`, `Names`, `insert_name`: sorted dynamic-array
  invariants.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction Complexity.BitRAM

/-! ## Word-width budgets and elementary bit-size bounds -/

/-- Every natural number bounds its own binary bit-width `n.size ≤ n`. -/
theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

/-- Bilinear lower bound `128 * (k + 1) * (X + 1) ≤ generatorWidth k X` on the runtime cell
width in terms of locality `k` and input length `X`. -/
theorem width_budget (k X : ℕ) : 128 * (k + 1) * (X + 1) ≤ generatorWidth k X := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 128 (Nat.lt_size_self k)) (Nat.lt_size_self X)
  simpa only [generatorWidth, Nat.pow_add, Nat.mul_comm 128] using h

/-- Linear lower bound `128 * (X + 1) ≤ generatorWidth k X` independent of `k`. -/
theorem width_input (k X : ℕ) : 128 * (X + 1) ≤ generatorWidth k X :=
  (Nat.mul_le_mul_right (X + 1) (show 128 ≤ 128 * (k + 1) by omega)).trans (width_budget k X)

/-- Any value at most `128 * (X + 1)` has bit-width within `generatorWidth k X`. -/
theorem short_size {k X n : ℕ} (h : n ≤ 128 * (X + 1)) :
    n.size ≤ generatorWidth k X := (size_le_self n).trans (h.trans (width_input ..))

/-- Any boolean flag `b.toNat` fits comfortably inside `generatorWidth k X`. -/
theorem fits_bool (b : Bool) (k X : ℕ) : b.toNat.size ≤ generatorWidth k X := by
  cases b
  · exact short_size (by simp)
  · exact short_size (by change 1 ≤ _; omega)

/-- Incrementing a natural number adds at most one binary digit. -/
theorem size_succ_bound (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le, Nat.pow_succ]
  have := Nat.lt_size_self n
  omega

/-- Subadditivity of binary bit-width under multiplication: `(a * b).size ≤ a.size + b.size`. -/
theorem size_mul_bound (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- Coarse ceiling-square bound `ceilRoot a ^ 2 ≤ 4 * a` valid for all `a` including `0`. -/
theorem ceil_sq_budget (a : ℕ) : ceilRoot a ^ 2 ≤ 4 * a := by
  cases a with
  | zero => decide
  | succ a => exact ceilRoot_sq_le _ (Nat.succ_pos a)

/-! ## State accessors and cell/buffer rewrite laws -/

/-- Read named scalar variable `v` from abstract generator state `s`. -/
abbrev GeneratorState.get (s : GeneratorState) (v : GeneratorVar) : ℕ := s.cells v.slot

/-- Read dynamic active-wire array entry `i` (logical cell `4 * i + 2`) from `s`. -/
abbrev GeneratorState.entry (s : GeneratorState) (i : ℕ) : ℕ := s.cells (4 * i + 2)

/-- Forward-order output bit stream emitted so far by `s`. -/
abbrev GeneratorState.sent (s : GeneratorState) : List Bool := s.output.reverse

/-- Pointwise lookup after updating logical cell `key` to `val`. -/
theorem cell_put (s : GeneratorState) (key val i : ℕ) :
    (s.put key val).cells i = if i = key then val else s.cells i := by
  by_cases h : i = key <;> simp [GeneratorState.put, Function.update, h]

/-- Reading scalar variable `u` after writing scalar variable `v`. -/
theorem get_put (s : GeneratorState) (v : GeneratorVar) (n : ℕ) (u : GeneratorVar) :
    (s.put v.slot n).get u = if u.slot = v.slot then n else s.get u := cell_put ..

/-- Writing a lexical loop counter cell (`1 mod 4`) preserves every scalar variable (`0 mod 4`). -/
theorem get_counter (s : GeneratorState) (d n : ℕ) (u : GeneratorVar) :
    (s.put (4 * d + 1) n).get u = s.get u := by
  simp only [GeneratorState.get, cell_put, GeneratorVar.slot]; split <;> omega

/-- Writing a lexical loop counter cell (`1 mod 4`) preserves every array entry (`2 mod 4`). -/
theorem entry_counter (s : GeneratorState) (d n i : ℕ) :
    (s.put (4 * d + 1) n).entry i = s.entry i := by
  simp only [GeneratorState.entry, cell_put]; split <;> omega

/-- Writing a scalar variable (`0 mod 4`) preserves every dynamic array entry (`2 mod 4`). -/
theorem entry_put (s : GeneratorState) (v : GeneratorVar) (n i : ℕ) :
    (s.put v.slot n).entry i = s.entry i := by
  simp only [GeneratorState.entry, cell_put, GeneratorVar.slot]; split <;> omega

/-- Writing a dynamic array entry (`2 mod 4`) preserves every scalar variable (`0 mod 4`). -/
theorem get_store (s : GeneratorState) (i n : ℕ) (v : GeneratorVar) :
    (s.put (4 * i + 2) n).get v = s.get v := by
  simp only [GeneratorState.get, cell_put, GeneratorVar.slot]; split <;> omega

/-- Reading dynamic array entry `j` after writing entry `i`. -/
theorem entry_store (s : GeneratorState) (i n j : ℕ) :
    (s.put (4 * i + 2) n).entry j = if j = i then n else s.entry j := by
  simp only [GeneratorState.entry, cell_put]; split <;> split <;> omega

/-- Appending bits to the output buffer extends `sent` on the right. -/
theorem sent_send (s : GeneratorState) (bs : List Bool) :
    (s.send bs).sent = s.sent ++ bs := by simp [GeneratorState.sent, GeneratorState.send]

/-- Updating a logical cell leaves the output stream unchanged. -/
theorem sent_put (s : GeneratorState) (i n : ℕ) : (s.put i n).sent = s.sent := rfl

/-- Emitting output bits leaves every scalar variable unchanged. -/
theorem get_send (s : GeneratorState) (bs : List Bool) (v : GeneratorVar) :
    (s.send bs).get v = s.get v := rfl

/-- Emitting output bits leaves every dynamic array entry unchanged. -/
theorem entry_send (s : GeneratorState) (bs : List Bool) (i : ℕ) :
    (s.send bs).entry i = s.entry i := rfl

/-- Consecutive `GeneratorState.send` emissions coalesce into a single append. -/
theorem send_join (s : GeneratorState) (a b : List Bool) :
    (s.send a).send b = s.send (a ++ b) := by simp [GeneratorState.send, List.append_assoc]

/-- Emitting the empty bit list leaves the generator state unchanged. -/
theorem send_empty (s : GeneratorState) : s.send [] = s := by simp [GeneratorState.send]

/-! ## Observation views and syntactic frame preservation -/

/-- Observable projection of a `GeneratorState`: a single scalar variable, a single dynamic
array entry, or the emitted output bit stream. -/
inductive GeneratorView where
  /-- Observe scalar variable `v`. -/
  | var (v : GeneratorVar)
  /-- Observe dynamic active-wire array entry `i`. -/
  | arr (i : ℕ)
  /-- Observe the forward-order output bit stream. -/
  | bits

/-- Value type produced by reading a `GeneratorView`. -/
@[expose] def GeneratorView.Result : GeneratorView → Type
  | .var _ | .arr _ => ℕ
  | .bits => List Bool

/-- Evaluate observation `f` on generator state `s`. -/
@[expose] def GeneratorView.read (s : GeneratorState) : (f : GeneratorView) → f.Result
  | .var v => s.get v
  | .arr i => s.entry i
  | .bits => s.sent

/-- Boolean check certifying that observation `f` is disjoint from scalar variable `v`. -/
@[expose] def GeneratorView.away (f : GeneratorView) (v : GeneratorVar) : Bool :=
  match f with | .var u => u.slot != v.slot | _ => true

/-- Syntactic non-interference check: `f.clean c = true` guarantees that `c` never writes to
the component observed by `f`. -/
@[expose] def GeneratorView.clean (f : GeneratorView) : GeneratorCmd → Bool
  | .skip | .halt => true
  | .assign v _ => f.away v
  | .store _ _ => match f with | .arr _ => false | _ => true
  | .readGamma v w => f.away v && f.away w
  | .constants _ | .write _ => match f with | .bits => false | _ => true
  | .seq a b | .branch _ a b => f.clean a && f.clean b
  | .times _ b => f.clean b

-- Updating scalar slot `v` preserves any view disjoint from `v`.
private theorem GeneratorView.read_put (f : GeneratorView) (s : GeneratorState)
    (v : GeneratorVar) (n : ℕ) (ok : f.away v = true) :
    f.read (s.put v.slot n) = f.read s := by
  cases f with
  | var u => exact (get_put ..).trans (ite_eq_right (by simpa [away] using ok))
  | arr i => exact entry_put ..
  | bits => rfl

-- Updating a lexical loop counter cell (`4 * d + 1`) preserves every observable view.
private theorem GeneratorView.read_counter (f : GeneratorView) (s : GeneratorState) (d n : ℕ) :
    f.read (s.put (4 * d + 1) n) = f.read s := by
  cases f with
  | var u => exact get_counter ..
  | arr i => exact entry_counter ..
  | bits => rfl

-- Iterating a view-preserving step function preserves the view across all iterations.
private theorem GeneratorView.read_iter (f : GeneratorView) (d : ℕ)
    (g : GeneratorState → Bool × GeneratorState) (hg : ∀ s, f.read (g s).2 = f.read s)
    (n : ℕ) (s : GeneratorState) : f.read (generatorIter g (4 * d + 1) n s).2 = f.read s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨stop, z, eq⟩ : ∃ stop z, g s = (stop, z) := ⟨_, _, rfl⟩
    have he := hg s
    rw [eq] at he
    cases stop <;> simpa only [generatorIter, eq, ih, read_counter] using he

-- Soundness of the syntactic non-interference check `GeneratorView.clean`.
private theorem GeneratorView.read_eval (f : GeneratorView) (k d : ℕ) (x : List Bool)
    (c : GeneratorCmd) (ok : f.clean c = true) (s : GeneratorState) :
    f.read (c.eval k d x s).2 = f.read s := by
  induction c generalizing d s with
  | skip | halt => rfl
  | assign v e =>
    simp only [GeneratorCmd.eval]
    split
    · rfl
    · split
      · exact f.read_put _ _ _ ok
      · rfl
  | store i v =>
    simp only [GeneratorCmd.eval]
    split
    · cases f with
      | var u => exact get_store ..
      | arr i => contradiction
      | bits => rfl
    · rfl
  | readGamma v w =>
    obtain ⟨hv, hw⟩ := Bool.and_eq_true_iff.mp ok
    simp only [GeneratorCmd.eval]
    split
    · rfl
    · exact (f.read_put _ _ _ hw).trans (f.read_put _ _ _ hv)
  | write | constants => cases f <;> first | rfl | contradiction
  | seq a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [GeneratorCmd.eval]
    split
    · next z he => simpa only [he] using ia d ha s
    · next z he => exact (ib d hb z).trans (by simpa only [he] using ia d ha s)
  | branch v a b ia ib =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    simp only [GeneratorCmd.eval]
    split
    · exact ib d hb s
    · exact ia d ha s
  | times v body ih =>
    simp only [GeneratorCmd.eval]
    split
    · exact (f.read_iter _ _ (ih _ ok) _ _).trans (f.read_counter ..)
    · rfl

/-- Frame relation: every view untouched by command `c` agrees between `s` and `z`. -/
@[expose] def Frame (c : GeneratorCmd) (s z : GeneratorState) : Prop :=
  ∀ f : GeneratorView, f.clean c = true → f.read z = f.read s

/-- Every execution of command `c` (whether normal or early-halting) satisfies `Frame c s z`. -/
theorem frame_run {k d : ℕ} {x : List Bool} {c : GeneratorCmd} {s z : GeneratorState}
    {stop : Bool} (run : c.eval k d x s = (stop, z)) : Frame c s z :=
  fun f ok ↦ by simpa only [run] using f.read_eval k d x c ok s

/-- Specialize a `Frame` witness to scalar variable `v`. -/
theorem Frame.var {c : GeneratorCmd} {s z : GeneratorState} (h : Frame c s z)
    (v : GeneratorVar) (ok : (GeneratorView.var v).clean c = true) : z.get v = s.get v := h _ ok

/-- Specialize a `Frame` witness to dynamic array entry `i` via the uniform `arr 0` check. -/
theorem Frame.arr {c : GeneratorCmd} {s z : GeneratorState} (h : Frame c s z)
    (ok : (GeneratorView.arr 0).clean c = true) (i : ℕ) : z.entry i = s.entry i := by
  have same (b : GeneratorCmd) : (GeneratorView.arr i).clean b = (GeneratorView.arr 0).clean b := by
    induction b <;> simp_all [GeneratorView.clean, GeneratorView.away]
  exact h _ ((same c).trans ok)

/-- Specialize a `Frame` witness to the emitted output bit stream. -/
theorem Frame.bits {c : GeneratorCmd} {s z : GeneratorState} (h : Frame c s z)
    (ok : GeneratorView.bits.clean c = true) : z.sent = s.sent := h _ ok

/-! ## Command-stepping, loop, streaming, and halting combinators -/

/-- Normal-termination judgment: evaluating `c` from `s` does not halt early and satisfies
postcondition `post`. -/
abbrev Runs (k d : ℕ) (x : List Bool) (c : GeneratorCmd) (s : GeneratorState)
    (post : GeneratorState → Prop) : Prop :=
  ∃ z, c.eval k d x s = (false, z) ∧ post z

/-- Sequential composition of `Runs` exposing both the intermediate postcondition and the
syntactic `Frame` of the first command. -/
theorem bind_run {k d : ℕ} {x : List Bool} {c b : GeneratorCmd} {s : GeneratorState}
    {p q : GeneratorState → Prop} (run : Runs k d x c s p)
    (cont : ∀ z, p z → Frame c s z → Runs k d x b z q) : Runs k d x (c.seq b) s q := by
  obtain ⟨z, r, h⟩ := run
  obtain ⟨w, t, hw⟩ := cont z h (frame_run r)
  exact ⟨w, by simpa only [GeneratorCmd.eval, r] using t, hw⟩

/-- Prepend a single concrete normal-termination step onto a `Runs` continuation. -/
theorem next_run {k d : ℕ} {x : List Bool} {c b : GeneratorCmd} {s z : GeneratorState}
    {q : GeneratorState → Prop} (run : c.eval k d x s = (false, z)) (next : Runs k d x b z q) :
    Runs k d x (c.seq b) s q := by
  simpa only [Runs, GeneratorCmd.eval, run] using next

/-- Base rule for `GeneratorCmd.skip`. -/
theorem skip_run {k d : ℕ} {x : List Bool} {s : GeneratorState} {p : GeneratorState → Prop}
    (h : p s) : Runs k d x .skip s p := ⟨s, rfl, h⟩

/-- Take the zero (`no`) branch of `GeneratorCmd.branch`. -/
theorem branch_no {k d : ℕ} {x : List Bool} {v : GeneratorVar} {a b : GeneratorCmd}
    {s : GeneratorState} {q : GeneratorState → Prop} (h : s.get v = 0) (r : Runs k d x b s q) :
    Runs k d x (.branch v a b) s q := by
  simpa only [Runs, GeneratorCmd.eval, h, ↓reduceIte] using r

/-- Take the nonzero (`yes`) branch of `GeneratorCmd.branch`. -/
theorem branch_yes {k d : ℕ} {x : List Bool} {v : GeneratorVar} {a b : GeneratorCmd}
    {s : GeneratorState} {q : GeneratorState → Prop} (h : s.get v ≠ 0) (r : Runs k d x a s q) :
    Runs k d x (.branch v a b) s q := by
  simpa only [Runs, GeneratorCmd.eval, ite_eq_right h] using r

/-- Discharge the trailing `.skip` produced by `GeneratorCmd.block`. -/
theorem run_tail {k d : ℕ} {x : List Bool} {c : GeneratorCmd} {s : GeneratorState}
    {p : GeneratorState → Prop} (r : Runs k d x c s p) : Runs k d x (c.seq .skip) s p :=
  bind_run r fun _ h _ ↦ skip_run h

/-- Weaken the postcondition of `Runs`, with access to the command's `Frame`. -/
theorem post_run {k d : ℕ} {x : List Bool} {c : GeneratorCmd} {s : GeneratorState}
    {p q : GeneratorState → Prop} (r : Runs k d x c s p)
    (h : ∀ z, p z → Frame c s z → q z) : Runs k d x c s q := by
  obtain ⟨z, r, hz⟩ := r
  exact ⟨z, r, h z hz (frame_run r)⟩

/-- Step past a guarded dynamic-array store `GeneratorCmd.store v u` when `idx ≤ generatorWidth`. -/
theorem store_next {k d idx n : ℕ} {x : List Bool} {v u : GeneratorVar} {c : GeneratorCmd}
    {s : GeneratorState} {p : GeneratorState → Prop} (hi : s.get v = idx) (hn : s.get u = n)
    (hw : idx ≤ generatorWidth k x.length) (next : Runs k d x c (s.put (4 * idx + 2) n) p) :
    Runs k d x ((GeneratorCmd.store v u).seq c) s p :=
  next_run (by simp only [GeneratorCmd.eval, hi, hn, ite_eq_left hw]) next

/-- Evaluation law for constant expressions. -/
theorem val_const (k : ℕ) (x : List Bool) (s : GeneratorState) (n : ℕ) :
    (GeneratorExpr.constant n).value k x s.cells = some n := rfl

/-- Evaluation law for scalar variable expressions. -/
theorem val_var (k : ℕ) (x : List Bool) (s : GeneratorState) (v : GeneratorVar) :
    (GeneratorExpr.variable v).value k x s.cells = some (s.get v) := rfl

/-- Evaluation law for unary expressions. -/
theorem val_unary (k : ℕ) (x : List Bool) (s : GeneratorState) (op : GeneratorUnary)
    (v : GeneratorVar) : (GeneratorExpr.unary op v).value k x s.cells =
      some (op.value x (s.get v)) := rfl

/-- Evaluation law for binary expressions. -/
theorem val_binary (k : ℕ) (x : List Bool) (s : GeneratorState) (op : GeneratorBinary)
    (v w : GeneratorVar) : (GeneratorExpr.binary op v w).value k x s.cells =
      some (op.value (s.get v) (s.get w)) := rfl

/-- Evaluation law for guarded dynamic-array reads. -/
theorem val_arr (k : ℕ) (x : List Bool) (s : GeneratorState) (v : GeneratorVar) :
    (GeneratorExpr.array v).value k x s.cells =
      if s.get v ≤ generatorWidth k x.length then some (s.entry (s.get v)) else none := rfl

/-- Automated single-step evaluation rule for `GeneratorCmd.assign v e`: evaluates `e` to `n`
and discharges the runtime width guard `n.size ≤ generatorWidth k x.length` via default
tactics whenever the ambient hypotheses suffice. -/
theorem assign_eval {k d : ℕ} {x : List Bool} {v : GeneratorVar} {e : GeneratorExpr}
    {s : GeneratorState} (n : ℕ)
    (val : e.value k x s.cells = some n := by
      simp +decide -failIfUnchanged only [val_const, val_var,
        val_unary, val_binary, val_arr, GeneratorUnary.value, GeneratorBinary.value, get_put,
        entry_put, get_counter, entry_counter, get_store, entry_store, sent_put, sent_send,
        get_send, entry_send, *, ↓reduceIte, decide_true, decide_false, Bool.toNat_true,
        Bool.toNat_false] <;> rfl)
    (fit : n.size ≤ generatorWidth k x.length := by
      first | assumption | exact fits_bool .. | exact short_size (by omega)
            | exact (size_le_self _).trans (by omega)) :
    (GeneratorCmd.assign v e).eval k d x s = (false, s.put v.slot n) := by
  simp only [GeneratorCmd.eval, val, ite_eq_left fit]

/-- Exact evaluation of `GeneratorCmd.writes vs`, streaming each variable in Elias-gamma code. -/
theorem writes_eval (k d : ℕ) (x : List Bool) (vs : List GeneratorVar) (s : GeneratorState) :
    (GeneratorCmd.writes vs).eval k d x s =
      (false, s.send ((vs.map s.get).flatMap gammaEncode)) := by
  induction vs generalizing s with
  | nil => simp only [List.map_nil, List.flatMap_nil, send_empty]; rfl
  | cons v vs ih =>
    change ((GeneratorCmd.write v).seq (.writes vs)).eval k d x s = _
    simp only [GeneratorCmd.eval, ih, List.map_cons, List.flatMap_cons, send_join]
    rfl

/-- Step past a multi-variable output write `GeneratorCmd.writes vs`. -/
theorem writes_next {k d : ℕ} {x : List Bool} {vs : List GeneratorVar} {ns : List ℕ}
    {c : GeneratorCmd} {s : GeneratorState} {p : GeneratorState → Prop} (h : vs.map s.get = ns)
    (next : Runs k d x c (s.send (ns.flatMap gammaEncode)) p) :
    Runs k d x ((GeneratorCmd.writes vs).seq c) s p :=
  next_run ((writes_eval ..).trans (h ▸ rfl)) next

/-- Step past a single-variable output write `GeneratorCmd.write v`. -/
theorem write_next {k d n : ℕ} {x : List Bool} {v : GeneratorVar} {c : GeneratorCmd}
    {s : GeneratorState} {p : GeneratorState → Prop} (h : s.get v = n)
    (next : Runs k d x c (s.send (gammaEncode n)) p) :
    Runs k d x ((GeneratorCmd.write v).seq c) s p :=
  next_run (h ▸ rfl) next

/-- Framed loop induction for `GeneratorCmd.times`: automatically threads `Frame c s st`
from the pre-loop state `s` into every iteration `i < n`. -/
theorem framed_times {k d n : ℕ} {x : List Bool} {v : GeneratorVar} {c : GeneratorCmd}
    {s : GeneratorState} (inv : ℕ → GeneratorState → Prop) (hn : s.get v = n)
    (hw : n ≤ generatorWidth k x.length) (start : inv 0 s)
    (hidden : ∀ i st m, inv i st → inv i (st.put (4 * d + 1) m))
    (step : ∀ i, i < n → ∀ st, inv i st → Frame c s st → Runs k (d + 1) x c st (inv (i + 1))) :
    Runs k d x (.times v c) s (inv n) := by
  let pred := fun i st ↦ inv i st ∧ Frame c s st
  obtain ⟨z, r, hz⟩ := eval_times_invariant k d x v c n s pred hn hw
    ⟨start, fun _ _ ↦ rfl⟩ (fun i st m ⟨h, hf⟩ ↦ ⟨hidden i st m h,
      fun f ok ↦ (f.read_counter ..).trans (hf f ok)⟩) (fun i hi st ⟨h, hf⟩ ↦ by
        obtain ⟨z, r, hz⟩ := step i hi st h hf
        exact ⟨z, r, hz, fun f ok ↦ (frame_run r f ok).trans (hf f ok)⟩)
  exact ⟨z, r, hz.1⟩

/-- Framed ascending-range induction for `GeneratorCmd.forRange`: threads both the current
index `st.get v = i` and `Frame (.forRange v lim c) s st` into each iteration. -/
theorem framed_range {k d n : ℕ} {x : List Bool} {v lim : GeneratorVar} {c : GeneratorCmd}
    {s : GeneratorState} (inv : ℕ → GeneratorState → Prop) (hv : lim.slot ≠ v.slot)
    (hn : s.get lim = n) (hw : n ≤ generatorWidth k x.length) (start : inv 0 (s.put v.slot 0))
    (hidden : ∀ i st m, inv i st → inv i (st.put (4 * d + 1) m))
    (step : ∀ i, i < n → ∀ st, st.get v = i → inv i st → Frame (.forRange v lim c) s st →
      Runs k (d + 1) x c st (fun z ↦ z.get v = i ∧ inv (i + 1) (z.put v.slot (i + 1)))) :
    Runs k d x (.forRange v lim c) s (inv n) := by
  let loop := GeneratorCmd.forRange v lim c
  let pred := fun i st ↦ inv i st ∧ Frame loop s st
  have parts (f : GeneratorView) (h : f.clean loop = true) :
      f.away v = true ∧ f.clean c = true := by
    change (f.away v && (f.clean c && f.away v)) = true at h
    simp only [Bool.and_eq_true_iff] at h
    exact ⟨h.1, h.2.1⟩
  obtain ⟨z, r, _, hz⟩ := eval_forRange_invariant k d x v lim c n s pred hv hn hw
    ⟨start, fun f ok ↦ f.read_put _ _ _ (parts f ok).1⟩ (fun i st m ⟨h, hf⟩ ↦ ⟨hidden i st m h,
      fun f ok ↦ (f.read_counter ..).trans (hf f ok)⟩) (fun i hi st atI ⟨h, hf⟩ ↦ by
        obtain ⟨z, r, he, hz⟩ := step i hi st atI h hf
        exact ⟨z, r, he, hz, fun f ok ↦ (f.read_put _ _ _ (parts f ok).1).trans
          ((frame_run r f (parts f ok).2).trans (hf f ok))⟩)
  exact ⟨z, r, hz.1⟩

/-- Prefix/suffix list traversal rule for `GeneratorCmd.times` over a list `items` whose length
is stored in `v`. -/
theorem traverse {α : Type} {k d : ℕ} {x : List Bool} {v : GeneratorVar} {c : GeneratorCmd}
    (items : List α) (s : GeneratorState) (p : List α → List α → GeneratorState → Prop)
    (hn : s.get v = items.length) (hw : items.length ≤ generatorWidth k x.length)
    (start : p [] items s)
    (hidden : ∀ pre rest st m, p pre rest st → p pre rest (st.put (4 * d + 1) m))
    (step : ∀ pre a rest, pre ++ a :: rest = items → ∀ st, p pre (a :: rest) st → Frame c s st →
      Runs k (d + 1) x c st (p (pre ++ [a]) rest)) : Runs k d x (.times v c) s (p items []) := by
  let key := 4 * d + 1
  have loop (pre rest : List α) (eq : pre ++ rest = items) (st : GeneratorState)
      (h : p pre rest st) (frame : Frame c s st) : ∃ z,
      generatorIter (c.eval k (d + 1) x) key rest.length st = (false, z) ∧ p items [] z := by
    induction rest generalizing pre st with
    | nil => exact ⟨st, rfl, (by simpa only [List.append_nil] using eq : pre = items) ▸ h⟩
    | cons a rest ih =>
      obtain ⟨z, r, hz⟩ := step pre a rest eq st h frame
      obtain ⟨out, rr, done⟩ := ih (pre ++ [a]) (by simpa using eq) _
        (hidden _ _ _ rest.length hz) (fun f ok ↦ (f.read_counter ..).trans
          ((frame_run r f ok).trans (frame f ok)))
      exact ⟨out, by simpa only [generatorIter, List.length_cons, r] using rr, done⟩
  simpa only [Runs, GeneratorCmd.eval, hn, ite_eq_left hw, key] using loop [] items rfl _
    (hidden _ _ _ items.length start) (fun f _ ↦ f.read_counter ..)

/-- Descending fold rule for `GeneratorCmd.times`: decrements `idx` from `n` down to `0`,
computing `(List.range n).reverse.foldl f acc` in accumulator `v`. Used for both `GF(2)[X]`
polynomial long division and most-significant-digit-first walk evaluation. -/
theorem down_fold {k d n acc : ℕ} {x : List Bool} {lim idx v : GeneratorVar}
    {c : GeneratorCmd} (s : GeneratorState) (f : ℕ → ℕ → ℕ) (valid : ℕ → Prop)
    (hn : s.get lim = n) (hp : s.get idx = n) (hv : s.get v = acc) (ha : valid acc)
    (cap : n ≤ generatorWidth k x.length)
    (step : ∀ i, i < n → ∀ st u, st.get idx = i + 1 → st.get v = u → valid u → Frame c s st →
      Runs k (d + 1) x c st (fun z ↦ z.get idx = i ∧ z.get v = f u i ∧ valid (f u i))) :
    Runs k d x (.times lim c) s (fun z ↦ z.get v = (List.range n).reverse.foldl f acc) := by
  let key := 4 * d + 1
  have loop (i : ℕ) (hi : i ≤ n) (st : GeneratorState) (u : ℕ) (p : st.get idx = i)
      (val : st.get v = u) (ok : valid u) (frame : Frame c s st) : ∃ z,
      generatorIter (c.eval k (d + 1) x) key i st = (false, z) ∧
      z.get v = (List.range i).reverse.foldl f u := by
    induction i generalizing st u with
    | zero => exact ⟨st, rfl, val⟩
    | succ i ih =>
      obtain ⟨z, r, p', u', h'⟩ := step i hi st u p val ok frame
      obtain ⟨w, rr, done⟩ := ih (by omega) _ _ ((get_counter ..).trans p')
        ((get_counter ..).trans u') h' (fun g clean ↦ (g.read_counter ..).trans
          ((frame_run r g clean).trans (frame g clean)))
      exact ⟨w, by simpa only [generatorIter, r] using rr, by simpa [List.range_succ] using done⟩
  simpa only [Runs, GeneratorCmd.eval, hn, ite_eq_left cap, key] using loop n le_rfl _ acc
    ((get_counter ..).trans hp) ((get_counter ..).trans hv) ha (fun g _ ↦ g.read_counter ..)

/-- Output-streaming rule for `GeneratorCmd.forRange` over a list `items`: accumulates
`items.flatMap render` onto the output stream. -/
theorem emit_list {α : Type} {k d : ℕ} {x : List Bool} {v lim : GeneratorVar}
    {c : GeneratorCmd} (s : GeneratorState) (items : List α) (render : α → List Bool)
    (ne : lim.slot ≠ v.slot) (clean : (GeneratorView.var v).clean c = true)
    (hn : s.get lim = items.length) (cap : items.length ≤ generatorWidth k x.length)
    (step : ∀ i (hi : i < items.length), ∀ st, st.get v = i →
      Frame (.forRange v lim c) s st →
      Runs k (d + 1) x c st (fun z ↦ z.sent = st.sent ++ render items[i])) :
    Runs k d x (.forRange v lim c) s (fun z ↦ z.sent = s.sent ++ items.flatMap render) := by
  let inv := fun i (st : GeneratorState) ↦ st.sent = s.sent ++ (items.take i).flatMap render
  have run := framed_range (c := c) (k := k) (d := d) (x := x) inv ne hn cap
    (show inv 0 _ by simp only [inv, List.take_zero, List.flatMap_nil, List.append_nil, sent_put])
    (fun _ _ _ h ↦ h) (by
      intro i hi st atI h frame
      apply post_run (step i hi st atI frame)
      intro z bits f
      exact ⟨(f.var _ clean).trans atI, by
        simp only [inv, sent_put, List.take_succ_eq_append_getElem
        hi, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, bits, h,
        List.append_assoc]⟩)
  exact post_run run (fun _ h _ ↦ by simpa only [inv, List.take_length] using h)

/-- Output-streaming rule for `GeneratorCmd.forRange` over `0, …, n - 1`: accumulates
`(List.range n).flatMap render` onto the output stream. -/
theorem emit_range {k d : ℕ} {x : List Bool} {v lim : GeneratorVar} {c : GeneratorCmd}
    (s : GeneratorState) (n : ℕ) (render : ℕ → List Bool) (ne : lim.slot ≠ v.slot)
    (clean : (GeneratorView.var v).clean c = true) (hn : s.get lim = n)
    (cap : n ≤ generatorWidth k x.length)
    (step : ∀ i, i < n → ∀ st, st.get v = i → Frame (.forRange v lim c) s st →
      Runs k (d + 1) x c st (fun z ↦ z.sent = st.sent ++ render i)) :
    Runs k d x (.forRange v lim c) s (fun z ↦ z.sent = s.sent ++
      (List.range n).flatMap render) := by
  apply emit_list s (List.range n) render ne clean (hn.trans (List.length_range ..).symm)
    (by simpa using cap)
  intro i hi st atI f
  simpa only [List.getElem_range] using step i (by simpa using hi) st atI f

/-- Wire encoding of one numeric table block (`List (List ℕ)`): length-prefixed sequence of
length-prefixed Elias-gamma rows. -/
abbrev blockBits : List (List ℕ) → List Bool := encodeFrame (encodeFrame gammaEncode)

/-- Wire encoding of a list of numeric rows without the outer block-length prefix. -/
@[expose] def rowBits (rows : List (List ℕ)) : List Bool :=
  rows.flatMap (encodeFrame gammaEncode)

/-- Split `blockBits rows` into its leading row-count codeword and `rowBits rows`. -/
theorem block_bits (rows : List (List ℕ)) :
    blockBits rows = gammaEncode rows.length ++ rowBits rows := rfl

/-- `rowBits` distributes across `List.flatMap`. -/
theorem row_bits_flatMap {α : Type} (ls : List α) (f : α → List (List ℕ)) :
    rowBits (ls.flatMap f) = ls.flatMap (fun a ↦ rowBits (f a)) := by
  simp only [rowBits, List.flatMap_assoc]

/-- `rowBits` over a mapped list of single rows simplifies to `List.flatMap`. -/
theorem row_bits_map {α : Type} (ls : List α) (f : α → List ℕ) :
    rowBits (ls.map f) = ls.flatMap (fun a ↦ encodeFrame gammaEncode (f a)) := by
  simp only [rowBits, List.flatMap_map]

/-- Length of `ls.flatMap f` when every image `f a` has uniform length `n`. -/
theorem len_uniform {α β : Type} (ls : List α) (f : α → List β) (n : ℕ)
    (h : ∀ a, (f a).length = n) : (ls.flatMap f).length = ls.length * n := by
  induction ls with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, h, ih,
      Nat.succ_mul, Nat.add_comm]

/-- Evaluating `GeneratorCmd.block (cs ++ ds)` factors sequentially into `block cs` followed
by `block ds`. -/
theorem block_append_eval (k d : ℕ) (x : List Bool) (cs ds : List GeneratorCmd)
    (s : GeneratorState) : (GeneratorCmd.block (cs ++ ds)).eval k d x s =
      ((GeneratorCmd.block cs).seq (.block ds)).eval k d x s := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨stop, z, eq⟩ : ∃ stop z, c.eval k d x s = (stop, z) := ⟨_, _, rfl⟩
    cases stop <;> simp only [List.cons_append, GeneratorCmd.block, List.foldr_cons,
      GeneratorCmd.eval, eq]
    exact ih z

/-- Halting-termination judgment: evaluating `c` from `s` executes an explicit `halt` with final
forward-order output stream `bits`. -/
@[expose] def Stops (k d : ℕ) (x : List Bool) (c : GeneratorCmd) (s : GeneratorState)
    (bits : List Bool) : Prop := ∃ z, c.eval k d x s = (true, z) ∧ z.sent = bits

/-- Compose a normal-terminating prefix block `cs` with a halting suffix block `ds`. -/
theorem stops_append {k d : ℕ} {x : List Bool} {cs ds : List GeneratorCmd}
    {s : GeneratorState} {bits : List Bool} {p : GeneratorState → Prop}
    (run : Runs k d x (.block cs) s p) (finish : ∀ z, p z → Frame (.block cs) s z →
      Stops k d x (.block ds) z bits) : Stops k d x (.block (cs ++ ds)) s bits := by
  obtain ⟨z, r, hz⟩ := run
  obtain ⟨w, rr, out⟩ := finish z hz (frame_run r)
  exact ⟨w, by simpa only [block_append_eval, GeneratorCmd.eval, r] using rr, out⟩

/-- Take the nonzero (`yes`) branch of `GeneratorCmd.branch` under `Stops`. -/
theorem stop_yes {k d : ℕ} {x bits : List Bool} {v : GeneratorVar} {c b : GeneratorCmd}
    {s : GeneratorState} (yes : s.get v ≠ 0) (r : Stops k d x c s bits) :
    Stops k d x (.branch v c b) s bits := by
  simpa only [Stops, GeneratorCmd.eval, ite_eq_right yes] using r

/-- Take the zero (`no`) branch of `GeneratorCmd.branch` under `Stops`. -/
theorem stop_no {k d : ℕ} {x bits : List Bool} {v : GeneratorVar} {c b : GeneratorCmd}
    {s : GeneratorState} (no : s.get v = 0) (r : Stops k d x b s bits) :
    Stops k d x (.branch v c b) s bits := by
  simpa only [Stops, GeneratorCmd.eval, no, ↓reduceIte] using r

/-- Propagate an early halt from the first command of `c.seq b`. -/
theorem stop_first {k d : ℕ} {x bits : List Bool} {c b : GeneratorCmd} {s : GeneratorState}
    (r : Stops k d x c s bits) : Stops k d x (c.seq b) s bits := by
  obtain ⟨z, r, hz⟩ := r
  exact ⟨z, by simp only [GeneratorCmd.eval, r], hz⟩

/-! ## Sorted insertion and active-wire array invariants -/

/-- Index of the first element strictly greater than `w` in `xs` (or `xs.length` if none). -/
@[expose] def firstGreater (xs : List ℕ) (w : ℕ) : ℕ := xs.findIdx (fun u ↦ decide (w < u))

/-- Pure functional model of `GeneratorCmd.insertWire`: returns `xs` unchanged when `w ∈ xs`,
and otherwise inserts `w` immediately before the first strictly greater entry. -/
@[expose] def insertSorted (xs : List ℕ) (w : ℕ) : List ℕ :=
  if w ∈ xs then xs else xs.insertIdx (xs.findIdx (fun u ↦ decide (w < u))) w

/-- Membership characterization for `insertSorted`. -/
theorem insert_mem (xs : List ℕ) (w u : ℕ) : u ∈ insertSorted xs w ↔ u = w ∨ u ∈ xs := by
  unfold insertSorted
  split
  · rename_i h
    grind
  · rw [List.mem_insertIdx List.findIdx_le_length]

/-- `insertSorted` preserves strict ascending order. -/
theorem insert_pairwise (xs : List ℕ) (w : ℕ) (hs : xs.Pairwise (· < ·)) :
    (insertSorted xs w).Pairwise (· < ·) := by
  by_cases hm : w ∈ xs
  · simpa only [insertSorted, ite_eq_left hm] using hs
  · induction xs with
    | nil => simp [insertSorted]
    | cons u xs ih =>
      have hn : w ∉ xs := fun h ↦ hm (.tail u h)
      have ne : w ≠ u := fun h ↦ hm (h ▸ List.mem_cons_self)
      have sort := List.pairwise_cons.mp hs
      by_cases hl : w < u
      · simp only [insertSorted, ite_eq_right hm, List.findIdx_cons, decide_eq_true hl,
          ↓reduceIte, List.insertIdx_zero, List.pairwise_cons]
        exact ⟨fun v hv ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hl)
          (fun h ↦ hl.trans (sort.1 _ h)), sort⟩
      · rw [insertSorted, ite_eq_right hm, List.findIdx_cons]
        simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte, List.insertIdx_succ_cons]
        change (u :: xs.insertIdx _ w).Pairwise _
        rw [← show insertSorted xs w = xs.insertIdx _ w from ite_eq_right hn, List.pairwise_cons]
        exact ⟨fun v hv ↦ (insert_mem xs w v |>.mp hv).elim (fun eq ↦ by omega)
          (sort.1 v), ih sort.2 hn⟩

/-- Inserting `w` into the sorted list of a finite set agrees with sorting `insert w set`. -/
theorem insert_sort (set : Finset ℕ) (w : ℕ) :
    insertSorted set.sort w = (insert w set).sort := by
  apply (insert_pairwise _ _ set.sortedLT_sort.pairwise).sortedLT.eq_of_mem_iff
    (Finset.sortedLT_sort _)
  simp [insert_mem]

/-- Latching scan index invariant: remains at sentinel `a` until index `i` passes target `t`. -/
@[expose] def cutAt (a t i : ℕ) : ℕ := if t < i then t else a

/-- Representation invariant stating that the dynamic array entries `0, …, xs.length - 1` of
state `s` hold the list `xs` verbatim. -/
@[expose] def ArrayHolds (s : GeneratorState) (xs : List ℕ) : Prop :=
  ∀ i (hi : i < xs.length), s.entry i = xs[i]

-- Loop body of the linear search inside `GeneratorCmd.insertWire`.
private def seekBody : GeneratorCmd := .block [.assign .entry (.array .scan),
  .binary .flag .eq .entry .wire, .branch .flag (.put .found 1) (.block [
    .binary .flag .lt .wire .entry, .branch .flag (.block [.binary .flag .eq .atIndex .a,
      .branch .flag (.copy .atIndex .scan) .skip]) .skip])]

-- One iteration of `seekBody` updates `found` on equality and latches the first `w < u` index.
private theorem seek_body (k d : ℕ) (x : List Bool) (s : GeneratorState) (a i w u f t : ℕ)
    (ha : s.get .a = a) (hi : s.get .scan = i) (hw : s.get .wire = w)
    (hu : s.entry i = u) (hf : s.get .found = f) (ht : s.get .atIndex = t)
    (hb : i ≤ generatorWidth k x.length) (hfit : u.size ≤ generatorWidth k x.length) :
    Runs k d x seekBody s (fun z ↦ z.get .found = (if u = w then 1 else f) ∧
      z.get .atIndex = if w < u ∧ t = a then i else t) := by
  refine next_run (assign_eval u) ?_
  refine next_run (assign_eval (decide (u = w)).toNat) ?_
  apply run_tail
  by_cases eq : u = w
  · apply branch_yes (by simp [get_put, eq])
    refine ⟨_, assign_eval 1, ?_⟩
    simp +decide [get_put, eq, ht]
  · apply branch_no (by simp [get_put, eq])
    refine next_run (assign_eval (decide (w < u)).toNat) ?_
    apply run_tail
    by_cases lt : w < u
    · apply branch_yes (by simp [get_put, lt])
      refine next_run (assign_eval (decide (t = a)).toNat) ?_
      apply run_tail
      by_cases atEnd : t = a
      · apply branch_yes (by simp [get_put, atEnd])
        refine ⟨_, assign_eval i, ?_⟩
        simp +decide [get_put, eq, lt, atEnd, hf]
      · apply branch_no (by simp [get_put, atEnd]); apply skip_run
        simp +decide [get_put, eq, lt, atEnd, hf, ht]
    · apply branch_no (by simp [get_put, lt]); apply skip_run
      simp +decide [get_put, eq, lt, hf, ht]

-- Advance the latching index invariant across element `xs[i]`.
private theorem cut_step (xs : List ℕ) (w i : ℕ) (hi : i < xs.length) :
    let t := firstGreater xs w
    (if w < xs[i] ∧ cutAt xs.length t i = xs.length then i else cutAt xs.length t i) =
      cutAt xs.length t (i + 1) := by
  intro t
  rcases lt_trichotomy i t with h | h | h
  · have no : ¬ w < xs[i] := of_decide_eq_false (List.not_of_lt_findIdx h)
    simp [cutAt, no, show ¬ t < i by omega, show ¬ t < i + 1 by omega]
  · have ht : t < xs.length := by omega
    have eq : w < xs[t] := of_decide_eq_true (@List.findIdx_getElem _
      (fun u ↦ decide (w < u)) xs ht)
    simp [cutAt, h, eq]
  · simp [cutAt, h, show t ≠ xs.length by omega, show t < i + 1 by omega]

-- Scanning the active-wire array detects membership of `w` and locates `firstGreater xs w`.
private theorem seek_array (k d : ℕ) (x : List Bool) (s : GeneratorState) (xs : List ℕ) (w : ℕ)
    (ha : s.get .a = xs.length) (hw : s.get .wire = w) (hf : s.get .found = 0)
    (ht : s.get .atIndex = xs.length) (tab : ArrayHolds s xs)
    (len : xs.length ≤ generatorWidth k x.length)
    (sized : ∀ u ∈ xs, u.size ≤ generatorWidth k x.length) :
    Runs k d x (.forRange .scan .a seekBody) s (fun z ↦
      z.get .found = (decide (w ∈ xs)).toNat ∧ z.get .atIndex = firstGreater xs w) := by
  let t := firstGreater xs w
  let inv := fun i (st : GeneratorState) ↦ st.get .found = (decide (w ∈ xs.take i)).toNat ∧
    st.get .atIndex = cutAt xs.length t i
  have r : Runs k d x (.forRange .scan .a seekBody) s (inv xs.length) := by
    apply framed_range inv (by decide) ha len
    · simp +decide [inv, cutAt, get_put, hf, ht]
    · intro i st m ⟨h, g⟩; exact ⟨(get_counter ..).trans h, (get_counter ..).trans g⟩
    · intro i hi st atI h frame
      obtain ⟨z, r, found, pos⟩ := seek_body k (d + 1) x st xs.length i w xs[i] _ _
        ((frame.var .a (by decide)).trans ha) atI ((frame.var .wire (by decide)).trans hw)
        ((frame.arr (by decide) i).trans (tab i hi)) h.1 h.2 (hi.le.trans len)
        (sized _ (List.getElem_mem ..))
      refine ⟨z, r, ((frame_run r).var .scan (by decide)).trans atI, ?_⟩
      change _ ∧ _
      constructor
      · rw [List.take_succ_eq_append_getElem hi]
        by_cases eq : xs[i] = w
        · simp +decide only [get_put, found, eq, ↓reduceIte,
            List.mem_append, List.mem_singleton, or_true, decide_true, Bool.toNat_true]
        · simp +decide only [get_put, found, eq, Ne.symm eq, ↓reduceIte,
            List.mem_append, List.mem_singleton, or_false]
      · exact (show (z.put GeneratorVar.scan.slot (i + 1)).get .atIndex = z.get .atIndex from rfl)
          |>.trans (pos.trans (cut_step xs w i hi))
  obtain ⟨z, r, hf, ht⟩ := r
  refine ⟨z, r, by simpa using hf, ?_⟩
  have le : t ≤ xs.length := List.findIdx_le_length
  unfold cutAt at ht
  split at ht <;> omega

-- Loop body shifting array entries `[t, …, a - 1]` up by one slot from high to low.
private def shiftBody : GeneratorCmd := .block [.unary .fromIndex .dec .toIndex,
  .assign .entry (.array .fromIndex), .store .toIndex .entry, .copy .toIndex .fromIndex]

-- Mid-shift array invariant after `i` upward copies from the high end of `xs`.
private structure Shifted (xs : List ℕ) (i : ℕ) (s : GeneratorState) : Prop where
  cursor : s.get .toIndex = xs.length - i
  low (j : ℕ) (hj : j < xs.length) (hj' : j ≤ xs.length - i) : s.entry j = xs[j]
  high (j : ℕ) (hj : xs.length - i < j) (hj' : j ≤ xs.length) :
    s.entry j = xs[j - 1]'(by omega)

-- Shifting `xs.length - t` entries opens a free slot at index `t`.
private theorem shift_array (k d : ℕ) (x : List Bool) (s : GeneratorState) (xs : List ℕ) (t : ℕ)
    (ht : t ≤ xs.length) (hn : s.get .shifts = xs.length - t) (ha : s.get .toIndex = xs.length)
    (tab : ArrayHolds s xs) (cap : xs.length ≤ generatorWidth k x.length)
    (sized : ∀ u ∈ xs, u.size ≤ generatorWidth k x.length) :
    Runs k d x (.times .shifts shiftBody) s (Shifted xs (xs.length - t)) := by
  apply framed_times (Shifted xs) hn (by omega)
  · exact ⟨ha, fun j hj _ ↦ tab j hj, fun j h h' ↦ by omega⟩
  · intro i st m h
    exact ⟨(get_counter ..).trans h.cursor,
      fun j hj hj' ↦ (entry_counter ..).trans (h.low j hj hj'),
      fun j hj hj' ↦ (entry_counter ..).trans (h.high j hj hj')⟩
  · intro i hi st h _
    let dest := xs.length - i
    let src := dest - 1
    have pos : 0 < dest := by dsimp [dest]; omega
    have srcLt : src < xs.length := by dsimp [src, dest]; omega
    have getDst : st.get .toIndex = dest := h.cursor
    have getSrc : st.entry src = xs[src] := h.low _ srcLt (Nat.sub_le ..)
    have fit := sized _ (List.getElem_mem srcLt)
    have small : src ≤ generatorWidth k x.length := srcLt.le.trans cap
    refine next_run (assign_eval src) ?_
    refine next_run (assign_eval xs[src]) ?_
    refine store_next (idx := dest) (n := xs[src]) getDst
      rfl (by dsimp [dest]; omega) ?_
    refine next_run (assign_eval src) ?_
    apply skip_run
    have next : xs.length - (i + 1) = src := by dsimp [src, dest]; omega
    refine { cursor := next.symm, low := ?_, high := ?_ }
    · intro j hj low
      have ne : j ≠ dest := by dsimp [dest] at *; omega
      have old := h.low j hj (by omega)
      simp only [entry_put, entry_store, ite_eq_right ne, old]
    · intro j high hj
      by_cases eq : j = dest
      · subst j; simp only [entry_put, entry_store, ↓reduceIte]; rfl
      · have old := h.high j (by dsimp [src, dest] at *; omega) hj
        simp only [entry_put, entry_store, ite_eq_right eq, old]

-- Unseen-wire insertion tail: checks `a < X`, shifts entries `[t, …, a - 1]`, stores `w`, inc `a`.
private def insertTail : GeneratorCmd := .block [.binary .flag .lt .a .X, .branch .flag .skip .halt,
  .binary .shifts .sub .a .atIndex, .copy .toIndex .a, .times .shifts shiftBody,
  .store .atIndex .wire, .inc .a]

-- Exactness of `insertTail` for inserting `w` at position `t ≤ xs.length`.
private theorem insert_tail (k d : ℕ) (x : List Bool) (s : GeneratorState) (xs : List ℕ) (w t : ℕ)
    (ht : t ≤ xs.length) (ha : s.get .a = xs.length) (hX : s.get .X = x.length)
    (hw : s.get .wire = w) (hi : s.get .atIndex = t) (tab : ArrayHolds s xs)
    (room : xs.length < x.length) (sized : ∀ u ∈ xs, u.size ≤ generatorWidth k x.length) :
    Runs k d x insertTail s (fun z ↦ z.get .a = (xs.insertIdx t w).length ∧
      ArrayHolds z (xs.insertIdx t w)) := by
  have cap := width_input k x.length
  refine next_run (assign_eval 1) ?_
  refine next_run (c := .branch .flag .skip .halt) (z := _) (by rfl) ?_
  refine next_run (assign_eval (xs.length - t)) ?_
  refine next_run (assign_eval xs.length) ?_
  let init := (((s.put GeneratorVar.flag.slot 1).put GeneratorVar.shifts.slot (xs.length - t)).put
    GeneratorVar.toIndex.slot xs.length)
  have rows : ArrayHolds init xs := fun j hj ↦ by simpa only [init, entry_put] using tab j hj
  apply bind_run (shift_array k d x init xs t ht rfl rfl rows (by omega) sized)
  intro z sh frame
  have hz : z.get .atIndex = t := (frame.var .atIndex (by decide)).trans hi
  have hzw : z.get .wire = w := (frame.var .wire (by decide)).trans hw
  have hza : z.get .a = xs.length := (frame.var .a (by decide)).trans ha
  refine store_next hz hzw (by omega) ?_
  refine next_run (assign_eval (xs.length + 1)) ?_
  apply skip_run
  refine ⟨(List.length_insertIdx_of_le_length ht w).symm, ?_⟩
  intro j hj
  have bound := List.length_insertIdx_of_le_length ht w
  have off : xs.length - (xs.length - t) = t := by omega
  rw [entry_put, entry_store]
  rcases lt_trichotomy j t with lt | eq | gt
  · rw [ite_eq_right lt.ne, List.getElem_insertIdx_of_lt lt]
    exact sh.low j (by omega) (by omega)
  · subst j; simp [List.getElem_insertIdx_self]
  · rw [ite_eq_right gt.ne', List.getElem_insertIdx_of_gt gt]
    exact sh.high j (by omega) (by omega)

/-- Exactness of `GeneratorCmd.insertWire`: given a sorted dynamic array holding `xs` with room
`xs.length < x.length`, inserts `w` into the array so the updated state holds
`insertSorted xs w` with length in `a`. -/
theorem eval_insertWire (k d : ℕ) (x : List Bool) (s : GeneratorState)
    (xs : List ℕ) (w : ℕ) (ha : s.get .a = xs.length) (hw : s.get .wire = w)
    (hX : s.get .X = x.length) (tab : ArrayHolds s xs) (room : xs.length < x.length)
    (sized : ∀ u ∈ xs, u.size ≤ generatorWidth k x.length) :
    Runs k d x .insertWire s (fun z ↦ z.get .a = (insertSorted xs w).length ∧
      ArrayHolds z (insertSorted xs w)) := by
  refine next_run (assign_eval xs.length) ?_
  refine next_run (assign_eval 0) ?_
  let init := (s.put GeneratorVar.atIndex.slot xs.length).put GeneratorVar.found.slot 0
  have rows : ArrayHolds init xs := fun j hj ↦ by simpa only [init, entry_put] using tab j hj
  have cap := width_input k x.length
  apply bind_run (seek_array k d x init xs w ha hw rfl rfl rows (by omega) sized)
  intro z ⟨found, pos⟩ frame
  have rows' : ArrayHolds z xs := fun j hj ↦ (frame.arr (by decide) j).trans (rows j hj)
  have aza : z.get .a = xs.length := (frame.var .a (by decide)).trans ha
  apply run_tail
  by_cases hm : w ∈ xs
  · apply branch_yes (by
      simpa only [found, decide_eq_true hm, Bool.toNat_true] using Nat.one_ne_zero)
    apply skip_run
    simpa only [insertSorted, ite_eq_left hm] using And.intro aza rows'
  · apply branch_no (by simp only [found, decide_eq_false hm, Bool.toNat_false])
    rw [show insertSorted xs w = xs.insertIdx (firstGreater xs w) w from ite_eq_right hm]
    exact insert_tail k d x z xs w (firstGreater xs w) List.findIdx_le_length aza
      ((frame.var .X (by decide)).trans hX)
      ((frame.var .wire (by decide)).trans hw) pos rows' room sized

/-- Universe of distinct wire identifiers appearing on an input tape of length `X`, certifying
both cardinality headroom (`all.card < X`) and per-entry cell width fitting. -/
structure WirePool (k X : ℕ) where
  /-- Complete finite set of active wire identifiers present in the input. -/
  all : Finset ℕ
  /-- Strict headroom ensuring every insertion passes the `a < X` guard. -/
  capacity : all.card < X
  /-- Every wire identifier fits in a single `generatorWidth k X`-bit logical cell. -/
  sized : ∀ u ∈ all, u.size ≤ generatorWidth k X

/-- Active-wire table invariant: scalar `a` holds `set.card` and the dynamic array holds
`set.sort` in strictly increasing order. -/
structure Names (set : Finset ℕ) (s : GeneratorState) : Prop where
  /-- Length variable `a` matches the cardinality of `set`. -/
  count : s.get .a = set.card
  /-- Dynamic array entries `0, …, set.card - 1` hold `set.sort`. -/
  table : ArrayHolds s set.sort

/-- Preserve `Names set` across any command that leaves `a` and the dynamic array untouched. -/
theorem Names.frame {set : Finset ℕ} {s z : GeneratorState} {c : GeneratorCmd}
    (h : Names set s) (f : Frame c s z) (v : (GeneratorView.var .a).clean c = true)
    (a : (GeneratorView.arr 0).clean c = true) : Names set z :=
  ⟨(f.var _ v).trans h.count, fun i hi ↦ (f.arr a i).trans (h.table i hi)⟩

/-- Updating a lexical loop counter cell preserves `Names set`. -/
theorem Names.counter {set : Finset ℕ} {s : GeneratorState} (h : Names set s) (d n : ℕ) :
    Names set (s.put (4 * d + 1) n) :=
  ⟨(get_counter ..).trans h.count, fun i hi ↦ (entry_counter ..).trans (h.table i hi)⟩

/-- Set-level specification of `GeneratorCmd.insertWire`: inserting `w` transitions `Names set`
to `Names (insert w set)` whenever `set ⊆ pool.all`. -/
theorem insert_name (k d : ℕ) (x : List Bool) (s : GeneratorState) (set : Finset ℕ) (w : ℕ)
    (pool : WirePool k x.length) (sub : set ⊆ pool.all) (names : Names set s)
    (hw : s.get .wire = w) (hX : s.get .X = x.length) :
    Runs k d x .insertWire s (Names (insert w set)) := by
  have h := eval_insertWire k d x s set.sort w (names.count.trans (Finset.length_sort ..).symm)
    hw hX names.table (by
      rw [Finset.length_sort]; exact (Finset.card_le_card sub).trans_lt pool.capacity)
    (fun u hu ↦ pool.sized u (sub (by simpa using hu)))
  obtain ⟨z, r, hz, tab⟩ := h
  rw [insert_sort, Finset.length_sort] at hz
  rw [insert_sort] at tab
  exact ⟨z, r, hz, tab⟩

end CombinatorialSoundness.SwapSampler

end
