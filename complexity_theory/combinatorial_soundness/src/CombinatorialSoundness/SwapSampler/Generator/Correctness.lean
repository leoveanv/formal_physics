/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Generator.HostTables
public import CombinatorialSoundness.SwapSampler.Generator.InputPasses

/-!
# End-to-end functional correctness of the swap-sampler bit-RAM generator

This module closes the generator verification chain by assembling Pass 1 (`first_pass`),
Pass 2 and the shared non-scalar prefix (`write_prefix`), schedule and field search
(`eval_schedule`, `find_field`), and host-table streaming (`write_field`, `write_walks`,
`write_arcs`, `write_checks`) into the four-way dispatch proof (`eval_dispatch`) and the two
top-level public theorems `swapGeneratorPolyTime_exact` and `swapGeneratorPolyTime_parses`.

## Role in the argument

The main theorem asks for a uniform clocked machine whose output parses and decodes to an
ensemble satisfying the claimed bounds. Here we prove a more specific fact: on `encodeInput H`
the machine emits the canonical stream for `targetSpec k n H`. The clock bound concerns total
bit work, not just the number of instructions.
`SwapSampler.Generator.Runtime` establishes `swapGeneratorPolyTime k : PolyTime` and reduces
its `runBitRam` execution to `(GeneratorCmd.generator k).eval`; this module proves that the
emitted bits equal `encodeSpecBits (targetSpec k n H)` verbatim and therefore parse back to
`targetSpec k n H` via `parseHamiltonianSpec_encodeSpecBits`.

## Mathematical objects and key invariants

- **Compact 7-block assembly (`bodySpec`, `body_bits`)**: factors `encodeSpecBits` on both
  non-scalar modes (`mode = 1` small fallback and `mode = 0` full swap-sampler host) into
  `prefixBits` followed by the four blocks `field`, `walks`, `arcs`, and `checks`.
- **Host preparation (`host_prep`, `host_tables`, `emit_host`)**: runs `findField`, computes
  the `t × t` host expander dimensions (`t = ceilRoot ((N + b - 1) / b)`, `V = t²`), upgrades
  the state to `GraphArgs`, and streams blocks 0–6 before halting.
- **Four-way dispatch (`eval_dispatch`)**: matches `generatorSpecRows` branch for branch:
  1. `certain = 1` emits the gamma codes for `[1, 3, 0]` (`scalarSpec true`) and halts.
  2. `certain = 0, J = 0` emits the gamma codes for `[1, 2, 0]` (`scalarSpec false`) and halts.
  3. With `certain = 0, J > 0`, `active_of_data` gives `a > 0`. After `schedule`, the program
     selects `emitHost` (`mode = 0`) if `4 * b < N`, and `emitSmall` (`mode = 1`) otherwise.

## Main declarations

- `swapGeneratorPolyTime_exact`: bit-for-bit equality between the clocked bit-RAM output of
  `swapGeneratorPolyTime k` on `encodeInput H` and `encodeSpecBits (targetSpec k n H)`.
- `swapGeneratorPolyTime_parses`: existential generator-parser soundness theorem certifying
  `parseHamiltonianSpec out = some (targetSpec k n H)` with no trailing bits.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction Complexity.BitRAM

/-! ## Dispatch branches and non-scalar assembly -/

private abbrev shape {k : ℕ} {x : List Bool} (rs : Records k x) (n : ℕ) :=
  gridShape k n rs.pool.all.card (generatorData rs.rows).length

private abbrev terms {k : ℕ} {x : List Bool} (rs : Records k x) :=
  (generatorData rs.rows).map (GeneratorRow.reindex rs.pool.all.sort)

-- Seven-block `HamiltonianSpec` envelope shared by small-fallback (`mode = 1`) and host (`0`).
private def bodySpec (mode : Fin 4) (n k p : ℕ) (active : List ℕ) (data : List (List ℕ))
    (field walks arcs checks : List (List ℕ)) : HamiltonianSpec :=
  ⟨mode, [[[n, k, active.length, data.length, p]], active.map (fun w ↦ [w]), data,
    field, walks, arcs, checks]⟩

private theorem body_bits (mode : Fin 4) (n k p : ℕ) (active : List ℕ) (data : List (List ℕ))
    (field walks arcs checks : List (List ℕ)) :
    encodeSpecBits (bodySpec mode n k p active data field walks arcs checks) =
      prefixBits mode.val n k p active data ++ blockBits field ++ blockBits walks ++
        blockBits arcs ++ blockBits checks := by
  simp only [encodeSpecBits, bodySpec, prefixBits, blockBits, encodeFrame, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private abbrev smallOut {k : ℕ} {x : List Bool} (rs : Records k x) (n : ℕ) :=
  bodySpec 1 n k (swapP n) rs.pool.all.sort (terms rs) [] [] [] [[3, 0], [4, 0]]

private abbrev hostOut {k : ℕ} {x : List Bool} (rs : Records k x) (n : ℕ) :=
  let g := shape rs n
  bodySpec 0 n k g.p rs.pool.all.sort (terms rs) [g.d :: g.modulus :: List.range' 1 g.L]
    (hostWalkRows g) (hostArcRows g) (hostCheckRows g)

-- Rewrite `generatorSpecRows` in terms of `scalarSpec`, `smallOut`, and `hostOut`.
private theorem spec_cases {k : ℕ} {x : List Bool} (rs : Records k x) (n : ℕ) :
    generatorSpecRows k n rs.rows =
      (if rs.rows.any GeneratorRow.scalarOne then scalarSpec true
      else if (generatorData rs.rows).length = 0 then scalarSpec false
      else if (shape rs n).N ≤ 4 * (shape rs n).b then smallOut rs n else hostOut rs n) := by
  simp only [generatorSpecRows, shape, gridShape, HostShape.N, sq, smallOut, hostOut, bodySpec,
    terms, generatorActive, rs.active, wireSet, Finset.length_sort, List.length_map]

-- Post-Pass-1 scalar invariant combining `RowsReady` with `n` and the small constants `1, 8, 16`.
private structure InputReady {k : ℕ} {x : List Bool} (rs : Records k x) (n : ℕ)
    (s : GeneratorState) : Prop extends RowsReady rs s where
  ambient : s.get .n = n
  one : s.get .one = 1
  eight : s.get .eight = 8
  sixteen : s.get .sixteen = 16

private theorem InputReady.frame {k n : ℕ} {x : List Bool} {rs : Records k x}
    {s z : GeneratorState} {c : GeneratorCmd} (h : InputReady rs n s) (f : Frame c s z)
    (clears : [GeneratorVar.X, .two, .locality, .M, .J, .rowStart, .a].all
      (fun v ↦ (GeneratorView.var v).clean c) = true)
    (tab : (GeneratorView.arr 0).clean c = true)
    (ok : [GeneratorVar.n, .one, .eight, .sixteen].all
      (fun v ↦ (GeneratorView.var v).clean c) = true) :
    InputReady rs n z :=
  have keep := List.all_eq_true.mp ok
  ⟨h.toRowsReady.frame f clears tab, (f.var _ (keep _ (by decide))).trans h.ambient,
    (f.var _ (keep _ (by decide))).trans h.one, (f.var _ (keep _ (by decide))).trans h.eight,
    (f.var _ (keep _ (by decide))).trans h.sixteen⟩

-- Combine `InputReady`, `Scheduled`, and host-prep outputs `(modulus, t, V)` into `GraphArgs`.
private theorem graph_args {k n : ℕ} {x : List Bool} {rs : Records k x} {s : GeneratorState}
    (ready : InputReady rs n s) (scheduled : Scheduled (shape rs n) s)
    (hm : s.get .modulus = hostModulus n) (ht : s.get .t = (shape rs n).t)
    (hV : s.get .V = (shape rs n).V) : GraphArgs (shape rs n) s := by
  intro v hv
  simp only [graphVars, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ready.one | exact ready.two | exact ready.eight | exact ready.sixteen
          | exact scheduled.power | exact scheduled.lanes
          | exact scheduled.side | exact scheduled.sites
          | exact scheduled.degree | exact hm | exact ht | exact hV

private def prepCommands : List GeneratorCmd := [.findField, .binary .tmp .add .N .b, .dec .tmp,
  .binary .tmp .div .tmp .b, .unary .t .root .tmp, .binary .V .mul .t .t]

-- Host-mode preparation: locates `hostModulus n` and computes host grid dimensions `t` and `V`.
private theorem host_prep (k d n : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (bounds : GridBounds k x.length (shape rs n)) (args : InputReady rs n s)
    (sched : Scheduled (shape rs n) s) : Runs k d x (.block prepCommands) s (fun z ↦
      z.get .modulus = hostModulus n ∧ z.get .t = (shape rs n).t ∧ z.get .V = (shape rs n).V) := by
  let g := shape rs n
  have W := width_input k x.length
  have L : swapL n ≤ 16 * (x.length + 1) := bounds.lanes
  have fieldCap : 2 ^ (swapD n + 1) ≤ generatorWidth k x.length := by
    rw [pow_succ, field_order]; omega
  apply bind_run (find_field k d n x s sched.degree args.two fieldCap)
  intro z mod f
  have N : z.get .N = g.N := (f.var .N (by decide)).trans sched.sites
  have b : z.get .b = g.b := (f.var .b (by decide)).trans sched.batch
  have sum := (geometry_budget k x.length g bounds).1
  have cap := Nat.div_le_self (g.N + g.b - 1) g.b
  have tv : g.t ≤ g.V := Nat.le_mul_self _
  have V : g.V ≤ 16 * x.length := bounds.hosts
  refine next_run (assign_eval (g.N + g.b)) ?_
  refine next_run (assign_eval (g.N + g.b - 1)) ?_
  refine next_run (assign_eval ((g.N + g.b - 1) / g.b)) ?_
  refine next_run (assign_eval g.t) ?_
  refine next_run (assign_eval g.V) ?_
  exact skip_run ⟨mod, rfl, rfl⟩

private def hostTables : List GeneratorCmd := [.writePrefix 0, .writeField, .writeWalks,
  .writeArcs, .writeChecks]

-- Stream all seven compact blocks of `hostOut rs n`.
private theorem host_tables (k d n : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (bounds : GridBounds k x.length (shape rs n)) (ready : InputReady rs n s)
    (args : GraphArgs (shape rs n) s) : Runs k d x (.block hostTables) s (fun z ↦
      z.sent = s.sent ++ encodeSpecBits (hostOut rs n)) := by
  let g := shape rs n
  apply bind_run (write_prefix k d 0 n g.p x s rs ready.toRowsReady ready.ambient
    (args .p (by decide)))
  intro z hdr f
  have args₁ := args.frame f (by decide)
  apply bind_run (write_field k d x z g args₁ bounds)
  intro u field f₁
  have args₂ := args₁.frame f₁ (by decide)
  apply bind_run (write_walks k d x u g bounds args₂)
  intro v walk f₂
  have args₃ := args₂.frame f₂ (by decide)
  apply bind_run (write_arcs k d x v g bounds args₃)
  intro w arc f₃
  apply run_tail
  apply post_run (write_checks k d x w g bounds (args₃.frame f₃ (by decide)))
  intro out check _
  simp only [check, arc, walk, field, hdr, hostOut, body_bits, List.append_assoc]; rfl

-- Exactness of `GeneratorCmd.emitHost`: prepares the host geometry/field, streams blocks 0–6,
-- and halts.
private theorem emit_host (k d n : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (bounds : GridBounds k x.length (shape rs n)) (ready : InputReady rs n s)
    (sched : Scheduled (shape rs n) s) : Stops k d x .emitHost s
      (s.sent ++ encodeSpecBits (hostOut rs n)) := by
  change Stops _ _ _ (.block (prepCommands ++ (hostTables ++ [GeneratorCmd.halt]))) s _
  apply stops_append (ds := hostTables ++ [GeneratorCmd.halt])
    (host_prep k d n x s rs bounds ready sched)
  intro z ⟨hm, ht, hV⟩ f
  have old := ready.frame f (by decide) (by decide) (by decide)
  have graph := graph_args old (sched.frame f (by decide)) hm ht hV
  apply stops_append (ds := [.halt]) (host_tables k d n x z rs bounds old graph)
  intro u bits _
  exact ⟨u, rfl, by simpa only [f.bits (by decide)] using bits⟩

-- Exactness of `GeneratorCmd.emitSmall`: streams the shared prefix and the 1-site check tail.
private theorem emit_small (k d n : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (ready : InputReady rs n s) (sched : Scheduled (shape rs n) s) : Stops k d x .emitSmall s
      (s.sent ++ encodeSpecBits (smallOut rs n)) := by
  obtain ⟨z, r, bits⟩ := write_prefix k d 1 n (swapP n) x s rs ready.toRowsReady ready.ambient
    sched.power
  let tail := [0, 0, 0, 2, 2, 3, 0, 2, 4, 0].flatMap gammaEncode
  refine ⟨z.send tail, ?_, ?_⟩
  · change ((GeneratorCmd.writePrefix 1).seq _).eval k d x s = _
    rw [GeneratorCmd.eval, r]; rfl
  · rw [sent_send, bits, smallOut, body_bits]
    simp only [List.append_assoc]; rfl

private def selectPrep : List GeneratorCmd := [.schedule, .unary .tmp .twice .b,
  .unary .tmp .twice .tmp, .binary .flag .lt .tmp .N]

-- Compute `Scheduled` and set `flag = decide (4 * b < N)` to select between host and small modes.
private theorem prepare_selection (k d n : ℕ) (x : List Bool) (s : GeneratorState)
    (rs : Records k x) (ready : InputReady rs n s) (hn : (n + 1).size ≤ x.length) :
    let g := shape rs n
    Runs k d x (.block selectPrep) s (fun z ↦ Scheduled g z ∧
      z.get .flag = (decide (4 * g.b < g.N)).toNat) := by
  intro g
  have cap := rs.pool.capacity.le
  have bounds := shape_bounds k n rs.pool.all.card (generatorData rs.rows).length x.length hn cap
  apply bind_run (eval_schedule k d n rs.pool.all.card (generatorData rs.rows).length x s
    ready.ambient ready.names.count ready.locality ready.two ready.sixteen hn cap)
  intro z sched _
  have b : z.get .b = g.b := sched.batch
  have N : z.get .N = g.N := sched.sites
  have limit := (geometry_budget k x.length g bounds).2
  refine next_run (assign_eval (2 * g.b)) ?_
  refine next_run (assign_eval (4 * g.b) (by
    simp +decide only [val_unary, GeneratorUnary.value, get_put, *, ↓reduceIte]; congr 1; omega)) ?_
  refine next_run (assign_eval (decide (4 * g.b < g.N)).toNat) ?_
  exact skip_run ⟨⟨sched.power, sched.lanes, sched.degree, sched.batch, sched.side, sched.sites⟩,
    rfl⟩

-- Non-scalar branch combining `selectPrep` with `emitHost` vs `emitSmall`.
private theorem emit_data (k d n : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (ready : InputReady rs n s) (hn : (n + 1).size ≤ x.length) :
    let g := shape rs n
    Stops k d x (.block (selectPrep ++ [.branch .flag .emitHost .emitSmall])) s
      (s.sent ++ encodeSpecBits (if g.N ≤ 4 * g.b then smallOut rs n else hostOut rs n)) := by
  intro g
  apply stops_append (prepare_selection k d n x s rs ready hn)
  intro z ⟨sc, flag⟩ f
  change z.get .flag = (decide (4 * g.b < g.N)).toNat at flag
  have old := ready.frame f (by decide) (by decide) (by decide)
  have prior := f.bits (by decide)
  apply stop_first
  by_cases small : g.N ≤ 4 * g.b
  · rw [ite_eq_left small]
    apply stop_no (by simp only [flag, decide_eq_false (not_lt.mpr small), Bool.toNat_false])
    simpa only [prior] using emit_small k d n x z rs old sc
  · rw [ite_eq_right small]
    apply stop_yes (by rw [flag, decide_eq_true (lt_of_not_ge small)]; decide)
    have bounds := shape_bounds k n rs.pool.all.card (generatorData rs.rows).length x.length hn
      rs.pool.capacity.le
    simpa only [prior] using emit_host k d n x z rs bounds old sc

-- Any nonempty `generatorData rs.rows` guarantees at least one active wire in `rs.pool.all`.
private theorem active_of_data {k : ℕ} {x : List Bool} (rs : Records k x)
    (h : (generatorData rs.rows).length ≠ 0) : rs.pool.all.card ≠ 0 := by
  obtain ⟨row, mem⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero h)
  obtain ⟨member, num⟩ := List.mem_filter.mp mem
  obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos (of_decide_eq_true num)
  apply Nat.ne_of_gt (Finset.card_pos.mpr ⟨w, ?_⟩)
  rw [rs.active]; exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨row, member, hw⟩)

-- Exactness of `GeneratorCmd.dispatch` across all four regimes (`scalarSpec`, `smallOut`,
-- `hostOut`).
private theorem eval_dispatch (k d n : ℕ) (x : List Bool) (s : GeneratorState) (rs : Records k x)
    (ready : InputReady rs n s) (hn : (n + 1).size ≤ x.length)
    (hc : s.get .certain = (rs.rows.any GeneratorRow.scalarOne).toNat) :
    Stops k d x .dispatch s (s.sent ++ encodeSpecBits (generatorSpecRows k n rs.rows)) := by
  rw [spec_cases]
  cases yes : rs.rows.any GeneratorRow.scalarOne with
  | true =>
    simp only [↓reduceIte]
    apply stop_yes (by rw [hc, yes]; decide)
    exact ⟨_, rfl, sent_send ..⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply stop_no (by rw [hc, yes]; rfl)
    by_cases empty : (generatorData rs.rows).length = 0
    · rw [ite_eq_left empty]
      apply stop_no (ready.dataCount.trans empty)
      exact ⟨_, rfl, sent_send ..⟩
    · rw [ite_eq_right empty]
      apply stop_yes (ready.dataCount ▸ empty)
      apply stop_yes (ready.names.count ▸ active_of_data rs empty)
      exact emit_data k d n x s rs ready hn

/-! ## Top-level bit-RAM generator correctness theorems -/

/-- Exact bit-for-bit correctness of the uniform polynomial-time swap-sampler generator: on
every well-formed input Hamiltonian `H`, running `swapGeneratorPolyTime k` on `encodeInput H`
under its explicit polynomial bit-work clock returns `encodeSpecBits (targetSpec k n H)`. -/
theorem swapGeneratorPolyTime_exact {Γ : LocalLiteralLanguage} {din : ℕ} (k n : ℕ)
    (H : InputHamiltonianSpec Γ k din n) :
    let x := encodeInput H
    runBitRam (swapGeneratorPolyTime k).prog x
      ((swapGeneratorPolyTime k).C * (x.length + 1) ^ (swapGeneratorPolyTime k).d) =
      some (encodeSpecBits (targetSpec k n H)) := by
  intro x
  obtain ⟨rs, rows, header⟩ := input_records H
  obtain ⟨s, pass, facts, length, locality, ambient, count, start,
    one, two, eight, sixteen, bits⟩ :=
    first_pass H
  have scan : ScanFacts rs.rows s := rows ▸ facts
  have ready : InputReady rs n s := ⟨⟨length, two, locality, rows ▸ count, scan.nonempty,
    start.trans header.symm, rs.active ▸ scan.names⟩, ambient, one, eight, sixteen⟩
  obtain ⟨z, run, finish⟩ :=
    eval_dispatch k 0 n x s rs ready (encodeInput_size_bounds H).2 scan.certain
  rw [swapGeneratorPolyTime_eval, GeneratorCmd.generator, GeneratorCmd.eval, pass]
  change some (GeneratorCmd.dispatch.eval k 0 x s).2.sent = _
  rw [run]; change some z.sent = _
  rw [finish, bits, List.nil_append, rows, generatorSpecRows_input]

/-- End-to-end generator-parser soundness for the compact swap-sampler reduction: on every
encoded input `H`, `swapGeneratorPolyTime k` halts within its polynomial bit-work clock and
outputs a wire stream that `parseHamiltonianSpec` recovers verbatim as `targetSpec k n H` with
no trailing bits. -/
theorem swapGeneratorPolyTime_parses {Γ : LocalLiteralLanguage} {din : ℕ} (k n : ℕ)
    (H : InputHamiltonianSpec Γ k din n) :
    ∃ out : List Bool,
      let x := encodeInput H
      runBitRam (swapGeneratorPolyTime k).prog x
        ((swapGeneratorPolyTime k).C * (x.length + 1) ^ (swapGeneratorPolyTime k).d) =
        some out ∧
      parseHamiltonianSpec out = some (targetSpec k n H) :=
  ⟨_, swapGeneratorPolyTime_exact k n H, parseHamiltonianSpec_encodeSpecBits _⟩

end CombinatorialSoundness.SwapSampler

end
