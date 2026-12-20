/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Generator.Arithmetic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Exactness of expander walk evaluation and host-mode table serialization

This module proves exact functional correctness for every table-emitting subroutine on the
host branch (`mode = 0`) of the swap-sampler generator: single affine-square steps
(`GeneratorCmd.step`), hexadecimal lazy walks (`GeneratorCmd.walk`), the `GF(2^d)` field block
(`GeneratorCmd.writeField`), the compact 3-column walk table (`GeneratorCmd.writeWalks`),
expander arc steps and table (`GeneratorCmd.arcStep`, `GeneratorCmd.writeArcs`), and the
12-check-per-site host check descriptors (`GeneratorCmd.writeChecks`).

## Role in the argument

Once `SwapSampler.Generator.Arithmetic` establishes the host shape `g` and irreducible modulus
`hostModulus n`, the host branch streams the four host-specific numeric blocks (blocks 3–6)
in ascending order directly to the output tape without buffering them in heap memory. This
module certifies that each streaming command emits the exact bit string encoded by
`blockBits` on the corresponding pure table from `SwapSampler.Host.Specification`, feeding
directly into `SwapSampler.Generator.Correctness`.

## Mathematical objects and key invariants

- **Affine-square step agreement (`eval_step`)**: proves that the bit-level coordinate update
  in `GeneratorCmd.step` matches `stepNat S l p` for all 8 active directions `l < 8` (via
  case analysis on `l`) and holds `p` fixed for lazy directions `l ≥ 8`.
- **Most-significant-digit-first walk folding (`eval_walk`)**: applies `down_fold` across
  the `p` hexadecimal digits of `word < L = 16^p`, maintaining `cur < N` via `stepNat_lt` to
  match `walkNat g.side g.p src word`.
- **Shared host-parameter frame (`graphVars`, `graphValue`, `GraphArgs`)**: bundles the 12
  read-only host constants (`one`, `two`, `eight`, `sixteen`, `p`, `L`, `side`, `N`, `d`,
  `modulus`, `t`, `V`) so frame preservation across nested streaming loops discharges via a
  single `by decide`.
- **Compact 3-column walk table (`write_walks`)**: streams `N * L` rows of length `3`
  (`[src, w, walkNat g.side g.p src w]`), matching `hostWalkRows g` verbatim.
- **Arc and check tables (`write_arcs`, `write_checks`)**: streams `8 * V` arc rows
  `hostArcRows g` and `12 * V` check-descriptor rows `hostCheckRows g` by reusing `arc_step`
  for the eight expander-arc swap tags at every host site `j < V`.

## Main declarations

- `eval_step`: exactness of `GeneratorCmd.step` against `stepNat`.
- `graphVars`, `graphValue`, `GraphArgs`, `GraphArgs.frame`, `GraphArgs.put`: read-only host
  parameter invariant.
- `eval_walk`: exactness of `GeneratorCmd.walk` against `walkNat`.
- `write_field`: exactness of `GeneratorCmd.writeField` (block 3).
- `write_walks`: exactness of `GeneratorCmd.writeWalks` against `hostWalkRows` (block 4).
- `arc_step`, `write_arcs`: exactness of `GeneratorCmd.arcStep` and `GeneratorCmd.writeArcs`
  against `hostArcRows` (block 5).
- `write_checks`: exactness of `GeneratorCmd.writeChecks` against `hostCheckRows` (block 6).
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction Complexity.BitRAM

/-! ## Affine-square expander step and hexadecimal walk evaluation -/

-- Coordinate axis selected by parity of expander label `l` (x-axis when even, y-axis when odd).
private def axis (l x y : ℕ) := if l % 2 = 0 then x else y

private def offsetOf (l x y : ℕ) := 2 * axis l y x + (l.testBit 1).toNat

private def signedOffset (S l x y : ℕ) := if l.testBit 2 then S - offsetOf l x y % S
  else offsetOf l x y

private def moved (S l x y : ℕ) := (axis l x y + signedOffset S l x y) % S

private def affine (S l x y : ℕ) :=
  axis l (moved S l x y) x * S + axis l y (moved S l x y)

-- Case check showing the bit-factored affine update agrees with `stepNat` for every `l < 8`.
private theorem affine_step (S l p : ℕ) (hl : l < 8) :
    affine S l (p / S) (p % S) = stepNat S l p := by
  interval_cases l <;> simp +decide +ground [affine, moved, axis, signedOffset, offsetOf,
    stepNat, Nat.add_assoc]

private theorem axis_lt {S : ℕ} (l : ℕ) {x y : ℕ} (hx : x < S) (hy : y < S) : axis l x y < S := by
  unfold axis; split <;> assumption

private def baseCode := GeneratorCmd.branch .changeY (.block [.copy .baseCoord .cy,
  .unary .offset .twice .cx]) (.block [.copy .baseCoord .cx, .unary .offset .twice .cy])

private theorem base_code (k d l a b : ℕ) (x : List Bool) (s : GeneratorState)
    (hy : s.get .changeY = l % 2) (ha : s.get .cx = a) (hb : s.get .cy = b)
    (ax : a ≤ 16 * x.length) (bx : b ≤ 16 * x.length) : Runs k d x baseCode s (fun z ↦
      z.get .baseCoord = axis l a b ∧ z.get .offset = 2 * axis l b a) := by
  by_cases eq : l % 2 = 0
  · apply branch_no (hy.trans eq)
    refine next_run (assign_eval a) ?_
    refine next_run (assign_eval (2 * b)) ?_
    exact skip_run (by simp +decide [get_put, axis, eq])
  · apply branch_yes (hy ▸ eq)
    refine next_run (assign_eval b) ?_
    refine next_run (assign_eval (2 * a)) ?_
    exact skip_run (by simp +decide [get_put, axis, eq])

private theorem bump_offset (k d l a b : ℕ) (x : List Bool) (s : GeneratorState)
    (hf : s.get .flag = (l.testBit 1).toNat) (ho : s.get .offset = 2 * axis l b a)
    (bound : axis l b a ≤ 16 * x.length) :
    Runs k d x (.branch .flag (.inc .offset) .skip) s (fun z ↦ z.get .offset = offsetOf l a b) := by
  cases bit : l.testBit 1 with
  | false =>
    apply branch_no (by simp [hf, bit])
    exact skip_run (by simp [ho, offsetOf, bit])
  | true =>
    apply branch_yes (by simp [hf, bit])
    refine ⟨_, assign_eval (2 * axis l b a + 1), ?_⟩
    simp [get_put, offsetOf, bit]

private theorem sign_offset (k d S l a b : ℕ) (x : List Bool) (s : GeneratorState)
    (hf : s.get .flag = (l.testBit 2).toNat) (ho : s.get .offset = offsetOf l a b)
    (hs : s.get .stepSide = S) (bound : S ≤ 16 * x.length) (pos : 0 < S) :
    Runs k d x (.branch .flag (.block [.binary .offset .mod .offset .stepSide,
      .binary .offset .sub .stepSide .offset]) .skip) s
      (fun z ↦ z.get .offset = signedOffset S l a b) := by
  cases bit : l.testBit 2 with
  | false =>
    apply branch_no (by simp [hf, bit])
    exact skip_run (by simp [ho, signedOffset, bit])
  | true =>
    apply branch_yes (by simp [hf, bit])
    have remn := Nat.mod_lt (offsetOf l a b) pos
    refine next_run (assign_eval (offsetOf l a b % S)) ?_
    refine next_run (assign_eval (S - offsetOf l a b % S)) ?_
    exact skip_run (by simp [get_put, signedOffset, bit])

private def commitCoord :=
  GeneratorCmd.branch .changeY (.copy .cy .baseCoord) (.copy .cx .baseCoord)

private theorem commit_coord (k d S l a b : ℕ) (x : List Bool) (s : GeneratorState)
    (hy : s.get .changeY = l % 2) (ha : s.get .cx = a) (hb : s.get .cy = b)
    (hm : s.get .baseCoord = moved S l a b) (hs : S ≤ 16 * x.length) (pos : 0 < S) :
    Runs k d x commitCoord s (fun z ↦ z.get .cx = axis l (moved S l a b) a ∧
      z.get .cy = axis l b (moved S l a b)) := by
  have low : moved S l a b < S := Nat.mod_lt _ pos
  by_cases eq : l % 2 = 0
  · apply branch_no (hy.trans eq)
    refine ⟨_, assign_eval (moved S l a b), ?_⟩
    simp +decide [get_put, axis, eq, hb]
  · apply branch_yes (hy ▸ eq)
    refine ⟨_, assign_eval (moved S l a b), ?_⟩
    simp +decide [get_put, axis, eq, ha]

private theorem apply_offset (k d S l a b : ℕ) (x : List Bool) (s : GeneratorState)
    (hs : s.get .stepSide = S) (hy : s.get .changeY = l % 2) (ha : s.get .cx = a)
    (hb : s.get .cy = b) (hc : s.get .baseCoord = axis l a b)
    (ho : s.get .offset = signedOffset S l a b) (al : a < S) (bl : b < S)
    (cap : S * S ≤ 16 * x.length) :
    Runs k d x (.block [.binary .baseCoord .add .baseCoord .offset,
      .binary .baseCoord .mod .baseCoord .stepSide, commitCoord,
      .binary .destSite .mul .cx .stepSide,
      .binary .destSite .add .destSite .cy]) s (fun z ↦ z.get .destSite = affine S l a b) := by
  have sc := (Nat.le_mul_self S).trans cap
  have pos : 0 < S := by omega
  have l₁ := axis_lt l al bl
  have l₂ := axis_lt l bl al
  have one : (l.testBit 1).toNat ≤ 1 := by cases l.testBit 1 <;> decide
  have off : signedOffset S l a b ≤ 2 * S + 1 := by unfold signedOffset offsetOf; split <;> omega
  let coord := axis l a b + signedOffset S l a b
  have modLt := Nat.mod_lt coord pos
  refine next_run (assign_eval coord) ?_
  refine next_run (assign_eval (coord % S)) ?_
  let init := (s.put GeneratorVar.baseCoord.slot coord).put GeneratorVar.baseCoord.slot (coord % S)
  apply bind_run (commit_coord k d S l a b x init hy ha hb rfl sc pos)
  intro z ⟨cx, cy⟩ f
  have side := (f.var .stepSide (by decide)).trans hs
  have m : moved S l a b < S := Nat.mod_lt _ pos
  have grid := grid_index_lt (axis_lt l m al) (axis_lt l bl m)
  have all : affine S l a b < S * S := grid
  have W := width_input k x.length
  refine next_run (assign_eval (axis l (moved S l a b) a * S)) ?_
  refine next_run (assign_eval (affine S l a b)) ?_
  exact skip_run rfl

private def activeStep := GeneratorCmd.block [.binary .cx .div .stepSrc .stepSide,
  .binary .cy .mod .stepSrc .stepSide, .binary .changeY .mod .label .two, baseCode,
  .binary .flag .test .label .one, .branch .flag (.inc .offset) .skip,
  .binary .flag .test .label .two, .branch .flag (.block [.binary .offset .mod .offset .stepSide,
    .binary .offset .sub .stepSide .offset]) .skip, .binary .baseCoord .add .baseCoord .offset,
  .binary .baseCoord .mod .baseCoord .stepSide, commitCoord, .binary .destSite .mul .cx .stepSide,
  .binary .destSite .add .destSite .cy]

private theorem active_step (k d S l p : ℕ) (x : List Bool) (s : GeneratorState)
    (hs : s.get .stepSide = S) (hl : s.get .label = l) (hp : s.get .stepSrc = p)
    (h₁ : s.get .one = 1) (h₂ : s.get .two = 2) (lt : l < 8) (src : p < S * S)
    (cap : S * S ≤ 16 * x.length) :
    Runs k d x activeStep s (fun z ↦ z.get .destSite = stepNat S l p) := by
  let a := p / S
  let b := p % S
  have pos : 0 < S := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at src
  have al : a < S := (Nat.div_lt_iff_lt_mul pos).mpr src
  have bl : b < S := Nat.mod_lt _ pos
  have sc := (Nat.le_mul_self S).trans cap
  have parity := Nat.mod_lt l (by decide : 0 < 2)
  refine next_run (assign_eval a) ?_
  refine next_run (assign_eval b) ?_
  refine next_run (assign_eval (l % 2)) ?_
  let init := ((s.put GeneratorVar.cx.slot a).put GeneratorVar.cy.slot b).put
    GeneratorVar.changeY.slot (l % 2)
  apply bind_run (base_code k d l a b x init rfl rfl rfl (by omega) (by omega))
  intro z ⟨base, offset⟩ f
  have label := (f.var .label (by decide)).trans hl
  have one := (f.var .one (by decide)).trans h₁
  refine next_run (assign_eval (l.testBit 1).toNat) ?_
  let z' := z.put GeneratorVar.flag.slot (l.testBit 1).toNat
  apply bind_run (bump_offset k d l a b x z' rfl offset ((axis_lt l bl al).le.trans sc))
  intro u bump g
  have label' := (g.var .label (by decide)).trans label
  have two := (g.var .two (by decide)).trans ((f.var .two (by decide)).trans h₂)
  refine next_run (assign_eval (l.testBit 2).toNat) ?_
  let u' := u.put GeneratorVar.flag.slot (l.testBit 2).toNat
  have us := (g.var .stepSide (by decide)).trans ((f.var .stepSide (by decide)).trans hs)
  apply bind_run (sign_offset k d S l a b x u' rfl bump us sc pos)
  intro v signed last
  rw [← affine_step S l p lt]
  apply apply_offset k d S l a b x v ((last.var .stepSide (by decide)).trans us)
  · exact (last.var .changeY (by decide)).trans ((g.var .changeY (by decide)).trans
      (f.var .changeY (by decide)))
  · exact (last.var .cx (by decide)).trans ((g.var .cx (by decide)).trans (f.var .cx (by decide)))
  · exact (last.var .cy (by decide)).trans ((g.var .cy (by decide)).trans (f.var .cy (by decide)))
  · exact (last.var .baseCoord (by decide)).trans ((g.var .baseCoord (by decide)).trans base)
  · exact signed
  · exact al
  · exact bl
  · exact cap

/-- Exactness of `GeneratorCmd.step`: evaluates `stepNat S l p` into `destSite` for both active
expander labels (`l < 8`) and lazy stay-in-place labels (`l ≥ 8`). -/
theorem eval_step (k d S l p : ℕ) (x : List Bool) (s : GeneratorState)
    (hs : s.get .stepSide = S) (hl : s.get .label = l) (hp : s.get .stepSrc = p)
    (h₁ : s.get .one = 1) (h₂ : s.get .two = 2) (h₈ : s.get .eight = 8)
    (src : p < S * S) (cap : S * S ≤ 16 * x.length) :
    Runs k d x .step s (fun z ↦ z.get .destSite = stepNat S l p) := by
  refine next_run (assign_eval (decide (l < 8)).toNat) ?_
  apply run_tail
  by_cases lt : l < 8
  · apply branch_yes (by simp [get_put, lt])
    exact active_step k d S l p x (s.put GeneratorVar.flag.slot (decide (l < 8)).toNat)
      hs hl hp h₁ h₂ lt src cap
  · apply branch_no (by simp [get_put, lt])
    refine ⟨_, assign_eval p, ?_⟩
    simp [get_put, stepNat_hold _ _ _ (by omega : 8 ≤ l)]

/-- List of the 12 read-only host parameters held constant across blocks 3–6 emission. -/
@[expose] def graphVars : List GeneratorVar :=
  [GeneratorVar.one, .two, .eight, .sixteen, .p, .L, .side, .N, .d, .modulus, .t, .V]

/-- Expected value of each host-parameter variable in `graphVars` for host shape `g`. -/
@[expose] def graphValue (g : HostShape) : GeneratorVar → ℕ
  | .one => 1 | .two => 2 | .eight => 8 | .sixteen => 16 | .p => g.p | .L => g.L
  | .side => g.side | .N => g.N | .d => g.d | .modulus => g.modulus | .t => g.t | .V => g.V
  | _ => 0

/-- State invariant asserting that every scalar variable in `graphVars` matches `graphValue g`. -/
@[expose] def GraphArgs (g : HostShape) (s : GeneratorState) : Prop :=
  ∀ v ∈ graphVars, s.get v = graphValue g v

/-- Preserve `GraphArgs g` across any command clean on all variables in `graphVars`. -/
theorem GraphArgs.frame {g : HostShape} {s z : GeneratorState} {c : GeneratorCmd}
    (h : GraphArgs g s) (f : Frame c s z)
    (ok : graphVars.all (fun v ↦ (GeneratorView.var v).clean c) = true) :
    GraphArgs g z := fun v hv ↦ (f.var _ (List.all_eq_true.mp ok v hv)).trans (h v hv)

/-- Preserve `GraphArgs g` across a scalar update to any variable disjoint from `graphVars`. -/
theorem GraphArgs.put {g : HostShape} {s : GeneratorState} (h : GraphArgs g s)
    (u : GeneratorVar) (n : ℕ) (ok : graphVars.all (fun v ↦ v.slot != u.slot) = true) :
    GraphArgs g (s.put u.slot n) := fun v hv ↦ (get_put ..).trans
      ((ite_eq_right (bne_iff_ne.mp (List.all_eq_true.mp ok v hv))).trans (h v hv))

private def walkBody := GeneratorCmd.block [.dec .digit, .unary .exp .twice .digit,
  .unary .exp .twice .exp, .powerTwo .scaled .exp, .binary .label .div .word .scaled,
  .binary .label .mod .label .sixteen, .copy .stepSrc .cur, .step, .copy .cur .destSite]

/-- Exactness of `GeneratorCmd.walk`: folds `p` hexadecimal letters most-significant digit
first into `cur = walkNat g.side g.p src word`. -/
theorem eval_walk (k d src word : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) (hs : s.get .walkSource = src)
    (hw : s.get .word = word) (srcLt : src < g.N) (wordLt : word < g.L) :
    Runs k d x .walk s (fun z ↦ z.get .cur = walkNat g.side g.p src word) := by
  have W := width_input k x.length
  have N := bounds.sites
  have L := bounds.lanes
  have p := bounds.steps
  have power : s.get .p = g.p := args .p (by decide)
  have side : s.get .side = g.side := args .side (by decide)
  have sideFit : g.side ≤ g.N := Nat.le_mul_self _
  have pos : 0 < g.side := by
    by_contra! h; simp [HostShape.N, Nat.eq_zero_of_le_zero h] at srcLt
  refine next_run (assign_eval src) ?_
  refine next_run (assign_eval g.p) ?_
  refine next_run (assign_eval g.side) ?_
  let init := ((s.put GeneratorVar.cur.slot src).put GeneratorVar.digit.slot g.p).put
    GeneratorVar.stepSide.slot g.side
  apply run_tail
  apply down_fold (c := walkBody) (lim := .p) (idx := .digit) (v := .cur) init
    (fun u i ↦ stepNat g.side (word / 16 ^ i % 16) u) (· < g.N) (n := g.p) (acc := src)
    power rfl rfl srcLt (by omega)
  intro i hi st u digit cur valid f
  refine next_run (assign_eval i (by simp [val_unary, GeneratorUnary.value, *])) ?_
  refine next_run (assign_eval (2 * i)) ?_
  refine next_run (assign_eval (4 * i) (by
    simp +decide only [val_unary, GeneratorUnary.value, get_put, *, ↓reduceIte]; congr 1; omega)) ?_
  let st' := ((st.put GeneratorVar.digit.slot i).put GeneratorVar.exp.slot (2 * i)).put
    GeneratorVar.exp.slot (4 * i)
  obtain ⟨z, r, scale, _, _⟩ := eval_generatorPowerTwo k (d + 1) x .scaled .exp st' (4 * i)
    (by decide) rfl (by omega)
  apply next_run r
  have f' := frame_run r
  have sc : z.get .scaled = 16 ^ i := scale.trans (by rw [Nat.pow_mul])
  clear scale
  have wz := (f'.var .word (by decide)).trans ((f.var .word (by decide)).trans hw)
  have div := Nat.div_le_self word (16 ^ i)
  refine next_run (assign_eval (word / 16 ^ i)) ?_
  let label := word / 16 ^ i % 16
  have lcap := Nat.mod_lt (word / 16 ^ i) (by decide : 0 < 16)
  have six : z.get .sixteen = 16 := (f'.var .sixteen (by decide)).trans
    ((f.var .sixteen (by decide)).trans (args .sixteen (by decide)))
  refine next_run (assign_eval label) ?_
  have uz := (f'.var .cur (by decide)).trans cur
  refine next_run (assign_eval u) ?_
  let inp := ((z.put GeneratorVar.label.slot (word / 16 ^ i)).put GeneratorVar.label.slot label).put
    GeneratorVar.stepSrc.slot u
  have side' : inp.get .stepSide = g.side := (f'.var .stepSide (by decide)).trans
    (f.var .stepSide (by decide))
  have static (v : GeneratorVar) (ok : v ∈ [GeneratorVar.one, .two, .eight]) :
      inp.get v = graphValue g v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ok
    rcases ok with rfl | rfl | rfl <;> exact (f'.var _ (by decide)).trans
      ((f.var _ (by decide)).trans (args _ (by decide)))
  apply bind_run (eval_step k (d + 1) g.side label u x inp side' rfl rfl (static .one (by decide))
    (static .two (by decide)) (static .eight (by decide)) valid (by change g.N ≤ _; omega))
  intro w dest keep
  have bound := stepNat_lt pos label valid
  change stepNat g.side label u < g.N at bound
  refine next_run (assign_eval (stepNat g.side label u)) ?_
  exact skip_run ⟨(keep.var .digit (by decide)).trans (f'.var .digit (by decide)), rfl, bound⟩

/-! ## Host table serialization (blocks 3–6) -/

/-- Exactness of `GeneratorCmd.writeField`: emits block 3 as the singleton row
`[g.d, g.modulus, 1, …, g.L]`. -/
theorem write_field (k d : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (args : GraphArgs g s) (bounds : GridBounds k x.length g) : Runs k d x .writeField s (fun z ↦
      z.sent = s.sent ++ blockBits [g.d :: g.modulus :: List.range' 1 g.L]) := by
  have W := width_input k x.length
  have bound := bounds.lanes
  have L : s.get .L = g.L := args _ (by decide)
  have two : s.get .two = 2 := args _ (by decide)
  have deg : s.get .d = g.d := args _ (by decide)
  have mod : s.get .modulus = g.modulus := args _ (by decide)
  refine next_run (c := .constants [1]) (by rfl) ?_
  refine next_run (assign_eval (g.L + 2)) ?_
  refine writes_next (ns := [g.L + 2, g.d, g.modulus]) (by
    simp +decide [get_put, get_send, deg, mod]) ?_
  refine next_run (assign_eval 1) ?_
  let init := (((s.send ([1].flatMap gammaEncode)).put GeneratorVar.tmp.slot (g.L + 2)).send
    ([g.L + 2, g.d, g.modulus].flatMap gammaEncode)).put GeneratorVar.scan.slot 1
  let inv := fun i (st : GeneratorState) ↦ st.get .scan = 1 + i ∧ st.sent = init.sent ++
    (List.range' 1 i).flatMap gammaEncode
  have run := framed_times (k := k) (d := d) (x := x)
    (c := (GeneratorCmd.write .scan).seq (.inc .scan))
    (n := g.L) (s := init) inv (v := .L) L (by omega) (by simp [inv, init, get_put])
    (fun _ _ _ ⟨i, bits⟩ ↦ ⟨(get_counter ..).trans i, bits⟩) (by
      intro i hi st ⟨atI, bits⟩ _
      apply write_next atI
      refine ⟨_, assign_eval (1 + i + 1), ?_⟩
      refine ⟨rfl, ?_⟩
      simp only [sent_put, sent_send, bits, List.range'_1_concat, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc])
  apply run_tail
  apply post_run run
  intro z h _
  simp [h.2, init, blockBits, encodeFrame, sent_put, sent_send, List.append_assoc, List.flatMap_def]

-- Compact 3-column walk entry matching `GeneratorCmd.writeWalks` and `hostWalkRows`.
private def walkEntry := GeneratorCmd.block [.walk, .constants [3],
  .writes [.walkSource, .word, .cur]]

private def walkRow (g : HostShape) (src w : ℕ) := [src, w, walkNat g.side g.p src w]

private theorem walk_entry (k d src w : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) (hs : s.get .walkSource = src)
    (hw : s.get .word = w) (srcLt : src < g.N) (wLt : w < g.L) :
    Runs k d x walkEntry s (fun z ↦ z.sent = s.sent ++
      encodeFrame gammaEncode (walkRow g src w)) := by
  apply bind_run (eval_walk k d src w x s g bounds args hs hw srcLt wLt)
  intro z cur f
  refine next_run (c := .constants [3]) (by rfl) ?_
  refine writes_next (ns := walkRow g src w) (by simp [walkRow, get_send, cur,
    f.var .word (by decide), f.var .walkSource (by decide), hs, hw]) ?_
  exact skip_run (by simp [sent_send, f.bits (by decide), walkRow, encodeFrame, List.append_assoc])

private theorem walk_words (k d src : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) (hs : s.get .walkSource = src)
    (srcLt : src < g.N) : Runs k d x (.forRange .word .L walkEntry) s (fun z ↦
      z.sent = s.sent ++ rowBits ((List.range g.L).map (walkRow g src))) := by
  have W := width_input k x.length
  have L := bounds.lanes
  rw [row_bits_map]
  apply emit_range s g.L _ (by decide) (by decide) (args _ (by decide)) (by omega)
  intro w wLt st atW f
  exact walk_entry k (d + 1) src w x st g bounds (args.frame f (by decide))
    ((f.var .walkSource (by decide)).trans hs) atW srcLt wLt

/-- Exactness of `GeneratorCmd.writeWalks`: emits block 4 as the `N * L` compact 3-column walk
rows `hostWalkRows g`. -/
theorem write_walks (k d : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) : Runs k d x .writeWalks s (fun z ↦
      z.sent = s.sent ++ blockBits (hostWalkRows g)) := by
  have W := width_input k x.length
  have N := bounds.sites
  have L := bounds.lanes
  have nv : s.get .N = g.N := args _ (by decide)
  have lv : s.get .L = g.L := args _ (by decide)
  have fit : (g.N * g.L).size ≤ generatorWidth k x.length := (size_mul_bound ..).trans (by
    have := size_le_self g.N; have := size_le_self g.L; omega)
  refine next_run (assign_eval (g.N * g.L)) ?_
  apply write_next (v := .tmp) (n := g.N * g.L) rfl
  let init := (s.put GeneratorVar.tmp.slot (g.N * g.L)).send (gammaEncode (g.N * g.L))
  have ready : GraphArgs g init := args.put .tmp _ (by decide)
  apply run_tail
  let rows := fun src ↦ (List.range g.L).map (walkRow g src)
  have len : (hostWalkRows g).length = g.N * g.L := by
    change ((List.range g.N).flatMap rows).length = _
    rw [len_uniform _ _ g.L (by simp [rows]), List.length_range]
  rw [block_bits, len]
  change Runs _ _ _ _ _ (fun z ↦ z.sent = s.sent ++ (gammaEncode (g.N * g.L) ++
    rowBits ((List.range g.N).flatMap rows)))
  rw [row_bits_flatMap]
  have run := emit_range (k := k) (d := d) (x := x) (v := .walkSource) (lim := .N)
    (c := .forRange .word .L walkEntry) init g.N (fun src ↦ rowBits (rows src)) (by decide)
    (by decide) nv (by omega) (fun src lt st hs f ↦ walk_words k (d + 1) src x st g bounds
      (ready.frame f (by decide)) hs lt)
  exact post_run run (fun z hz _ ↦ by simpa only [init, sent_send, sent_put, List.append_assoc]
    using hz)

/-- Exactness of `GeneratorCmd.arcStep`: evaluates one host-expander arc `stepNat g.t l j`
into `destSite`. -/
theorem arc_step (k d j l : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) (hj : s.get .hostIndex = j)
    (hl : s.get .arcLabel = l) (jLt : j < g.V) (lLt : l < 8) :
    Runs k d x .arcStep s (fun z ↦ z.get .destSite = stepNat g.t l j) := by
  have V := bounds.hosts
  have t := (Nat.le_mul_self g.t).trans V
  have side : s.get .t = g.t := args _ (by decide)
  refine next_run (assign_eval j) ?_
  refine next_run (assign_eval l) ?_
  refine next_run (assign_eval g.t) ?_
  apply run_tail
  exact eval_step k d g.t l j x _ rfl rfl rfl (args .one (by decide)) (args .two (by decide))
    (args .eight (by decide)) jLt V

private def arcRow (g : HostShape) (tag : Bool) (j l : ℕ) :=
  (if tag then [1] else []) ++ [j, l, stepNat g.t l j]

private def arcEntry (tag : Bool) := GeneratorCmd.block [.arcStep,
  .constants (if tag then [4, 1] else [3]), .writes [.hostIndex, .arcLabel, .destSite]]

-- Shared entry proof covering both untagged arc rows (`tag = false`) and swap check rows (`true`).
private theorem arc_entry (k d j l : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (tag : Bool) (bounds : GridBounds k x.length g) (args : GraphArgs g s)
    (hj : s.get .hostIndex = j) (hl : s.get .arcLabel = l) (jLt : j < g.V) (lLt : l < 8) :
    Runs k d x (arcEntry tag) s (fun z ↦ z.sent = s.sent ++
      encodeFrame gammaEncode (arcRow g tag j l)) := by
  apply bind_run (arc_step k d j l x s g bounds args hj hl jLt lLt)
  intro z dest f
  refine next_run (c := .constants _) (by rfl) ?_
  refine writes_next (ns := [j, l, stepNat g.t l j]) (by simp [get_send, dest,
    f.var .hostIndex (by decide), f.var .arcLabel (by decide), hj, hl]) ?_
  apply skip_run
  cases tag <;> simp [sent_send, f.bits (by decide), arcRow, encodeFrame, List.append_assoc]

private def arcGroup (g : HostShape) (tag : Bool) (j : ℕ) := (List.range 8).map (arcRow g tag j)

private theorem arc_labels (k d j : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (tag : Bool) (bounds : GridBounds k x.length g) (args : GraphArgs g s)
    (hj : s.get .hostIndex = j) (jLt : j < g.V) :
    Runs k d x (.forRange .arcLabel .eight (arcEntry tag)) s (fun z ↦
      z.sent = s.sent ++ rowBits (arcGroup g tag j)) := by
  have W := width_input k x.length
  rw [arcGroup, row_bits_map]
  cases tag <;>
    apply emit_range s 8 _ (by decide) (by decide) (args .eight (by decide)) (by omega) <;>
    intro l lLt st atL f <;>
    exact arc_entry k (d + 1) j l x st g _ bounds (args.frame f (by decide))
      ((f.var .hostIndex (by decide)).trans hj) atL jLt lLt

private theorem emit_sites {k d : ℕ} {x : List Bool} {c : GeneratorCmd} (s : GeneratorState)
    (g : HostShape) (rows : ℕ → List (List ℕ)) (bounds : GridBounds k x.length g)
    (args : GraphArgs g s) (clean : (GeneratorView.var .hostIndex).clean c = true)
    (step : ∀ j, j < g.V → ∀ st, st.get .hostIndex = j → Frame (.forRange .hostIndex .V c) s st →
      Runs k (d + 1) x c st (fun z ↦ z.sent = st.sent ++ rowBits (rows j))) :
    Runs k d x (.forRange .hostIndex .V c) s (fun z ↦
      z.sent = s.sent ++ rowBits ((List.range g.V).flatMap rows)) := by
  have W := width_input k x.length
  have V := bounds.hosts
  rw [row_bits_flatMap]
  exact emit_range s g.V _ (by decide) clean (args .V (by decide)) (by omega) step

/-- Exactness of `GeneratorCmd.writeArcs`: emits block 5 as the `8 * V` expander-arc rows
`hostArcRows g`. -/
theorem write_arcs (k d : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) : Runs k d x .writeArcs s (fun z ↦
      z.sent = s.sent ++ blockBits (hostArcRows g)) := by
  have V := bounds.hosts
  have hv : s.get .V = g.V := args _ (by decide)
  have he : s.get .eight = 8 := args _ (by decide)
  refine next_run (assign_eval (g.V * 8)) ?_
  apply write_next (v := .tmp) (n := g.V * 8) rfl
  let init := (s.put GeneratorVar.tmp.slot (g.V * 8)).send (gammaEncode (g.V * 8))
  have ready : GraphArgs g init := args.put .tmp _ (by decide)
  have len : (hostArcRows g).length = g.V * 8 := by
    change ((List.range g.V).flatMap (arcGroup g false)).length = _
    rw [len_uniform _ _ 8 (by simp [arcGroup]), List.length_range]
  apply run_tail
  apply post_run (emit_sites (k := k) (d := d) (x := x) (c := .forRange .arcLabel .eight
    (arcEntry false)) init g (arcGroup g false) bounds ready (by decide) (fun j lt st atJ f ↦
      arc_labels k (d + 1) j x st g false bounds (ready.frame f (by decide)) atJ lt))
  intro z bits _
  exact bits.trans (by
    rw [block_bits, len]; simp only [init, sent_send, sent_put, List.append_assoc]; rfl)

private def checkGroup (g : HostShape) (j : ℕ) := [[0, j]] ++ arcGroup g true j ++
  [[2, j], [3, j], [4, j]]

private def checkBody := GeneratorCmd.block [.constants [2, 0], .write .hostIndex,
  .forRange .arcLabel .eight (arcEntry true), .constants [2, 2], .write .hostIndex,
  .constants [2, 3], .write .hostIndex, .constants [2, 4], .write .hostIndex]

private theorem check_body (k d j : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) (hj : s.get .hostIndex = j)
    (jLt : j < g.V) :
    Runs k d x checkBody s (fun z ↦ z.sent = s.sent ++ rowBits (checkGroup g j)) := by
  refine next_run (c := .constants [2, 0]) (by rfl) ?_
  refine write_next (v := .hostIndex) (n := j) (by exact hj) ?_
  let init := (s.send ([2, 0].flatMap gammaEncode)).send (gammaEncode j)
  apply bind_run (arc_labels k d j x init g true bounds args hj jLt)
  intro u bits f
  have atJ := (f.var .hostIndex (by decide)).trans hj
  refine next_run (c := .constants [2, 2]) (by rfl) ?_
  refine write_next (v := .hostIndex) (n := j) (by exact atJ) ?_
  refine next_run (c := .constants [2, 3]) (by rfl) ?_
  refine write_next (v := .hostIndex) (n := j) (by exact atJ) ?_
  refine next_run (c := .constants [2, 4]) (by rfl) ?_
  refine write_next (v := .hostIndex) (n := j) (by exact atJ) ?_
  apply skip_run
  simp only [checkGroup, List.flatMap_append, sent_send, init, bits, rowBits, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, encodeFrame, List.length_cons, List.length_nil,
    List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_assoc]

/-- Exactness of `GeneratorCmd.writeChecks`: emits block 6 as the `12 * V` host check
descriptors `hostCheckRows g`. -/
theorem write_checks (k d : ℕ) (x : List Bool) (s : GeneratorState) (g : HostShape)
    (bounds : GridBounds k x.length g) (args : GraphArgs g s) : Runs k d x .writeChecks s (fun z ↦
      z.sent = s.sent ++ blockBits (hostCheckRows g)) := by
  have V := bounds.hosts
  have hv : s.get .V = g.V := args _ (by decide)
  have fit : (g.V * 12).size ≤ generatorWidth k x.length := (size_mul_bound ..).trans
    (by have := size_le_self g.V; have := width_input k x.length; change g.V.size + 4 ≤ _; omega)
  refine next_run (assign_eval 12) ?_
  refine next_run (assign_eval (g.V * 12)) ?_
  apply write_next (v := .tmp) (n := g.V * 12) rfl
  let init := ((s.put GeneratorVar.tmp.slot 12).put GeneratorVar.tmp.slot (g.V * 12)).send
    (gammaEncode (g.V * 12))
  have ready : GraphArgs g init := (args.put .tmp 12 (by decide)).put .tmp _ (by decide)
  have len : (hostCheckRows g).length = g.V * 12 := by
    change ((List.range g.V).flatMap (checkGroup g)).length = _
    rw [len_uniform _ _ 12 (by simp [checkGroup, arcGroup]), List.length_range]
  apply run_tail
  apply post_run (emit_sites (k := k) (d := d) (x := x) (c := checkBody) init g (checkGroup g)
    bounds ready (by decide) (fun j lt st atJ f ↦ check_body k (d + 1) j x st g bounds
      (ready.frame f (by decide)) atJ lt))
  intro z bits _
  exact bits.trans (by
    rw [block_bits, len]; simp only [init, sent_send, sent_put, List.append_assoc]; rfl)

end CombinatorialSoundness.SwapSampler

end
