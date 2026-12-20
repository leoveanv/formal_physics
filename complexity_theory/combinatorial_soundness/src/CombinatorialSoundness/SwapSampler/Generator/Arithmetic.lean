/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Generator.Frames
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exactness of schedule arithmetic, binary polynomial division, and field search

This module proves exact functional correctness for the arithmetic subroutines of the
swap-sampler generator: walk-schedule and grid-geometry computation (`GeneratorCmd.schedule`),
`GF(2)[X]` polynomial remainder (`GeneratorCmd.polynomialRemainder`), and deterministic
irreducible modulus search (`GeneratorCmd.findField`).

## Role in the argument

After Pass 1 determines the active-wire count `a` and nonempty-row count `J`, the generator
computes the walk schedule `(p, L, d, b, side, N)` to decide between the small fallback and
the full swap-sampler host. On the host branch, it then searches deterministically for the
least monic degree-`d` irreducible binary polynomial `hostModulus n` (`leastModulus (swapD n)`)
by testing trial divisors of degree `1 .. d / 2` via binary polynomial long division. This
module establishes the quantitative size bounds (`GridBounds`, `shape_bounds`,
`geometry_budget`) and exact functional contracts (`eval_schedule`, `polynomial_remainder`,
`find_field`) consumed by `SwapSampler.Generator.HostTables` and
`SwapSampler.Generator.Correctness`.

## Mathematical objects and key invariants

- **Host shape and runtime headroom (`gridShape`, `GridBounds`, `shape_bounds`,
  `geometry_budget`)**: bounds `L ≤ 16 * (X + 1)`, `b ≤ 16 * (k + 1) * (X + 1)`,
  `N ≤ 4 * X`, and `V ≤ 16 * X` directly from `(n + 1).size ≤ X` and `a ≤ X`, certifying that
  every intermediate product, power of two, and grid index passes the runtime width guards.
- **Schedule postcondition (`Scheduled`, `eval_schedule`)**: certifies that
  `GeneratorCmd.schedule` writes `p = swapP n`, `L = swapL n`, `d = swapD n`,
  `b = max 2 (k * swapL n)`, `side = ceilRoot a`, and `N = side * side`.
- **Descending `GF(2)[X]` long division (`polynomial_remainder`)**: uses `down_fold` over bit
  positions `m.log2` down to `0`, maintaining `r < 2 ^ D` under aligned XOR shifts to match
  `polyRem m v` identically.
- **First-passing modulus search (`find_field`)**: scans monic degree-`d` candidates in
  `[2^d, 2^(d + 1))` and latches the first candidate with nonzero remainder against every
  divisor `2 ≤ v < 2^(d / 2 + 1)`, matching `leastModulus_host n`.

## Main declarations

- `gridShape`, `lanes_pow`, `field_order`: canonical `HostShape` and power-of-two identities.
- `GridBounds`, `shape_bounds`, `geometry_budget`: uniform input-length bounds on all host
  dimensions.
- `Scheduled`, `Scheduled.frame`, `eval_schedule`: exactness of `GeneratorCmd.schedule`.
- `polynomial_remainder`: exactness of `GeneratorCmd.polynomialRemainder` against `polyRem`.
- `find_field`: exactness of `GeneratorCmd.findField` against `hostModulus n`.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction Complexity.BitRAM

/-! ## Host shape parameters and runtime width bounds -/

/-- Canonical `HostShape` determined by `(k, n, a, j)` matching both `hostShape` and
`generatorSpecRows`. -/
@[expose] def gridShape (k n a j : ℕ) : HostShape :=
  let side := ceilRoot a
  let b := max 2 (k * swapL n)
  ⟨a, j, k, swapP n, side, ceilRoot ((side * side + b - 1) / b), b, swapD n, swapL n,
    hostModulus n⟩

/-- Power-of-two identity `2 ^ (4 * swapP n) = swapL n`. -/
theorem lanes_pow (n : ℕ) : 2 ^ (4 * swapP n) = swapL n := by
  rw [swapL, Nat.pow_mul]

/-- Binary field cardinality identity `2 ^ swapD n = 2 * swapL n`. -/
theorem field_order (n : ℕ) : 2 ^ swapD n = 2 * swapL n := by
  rw [swapD, Nat.pow_succ, lanes_pow, Nat.mul_comm]

/-- Uniform upper bounds on all geometric and field parameters of `g` in terms of locality `k`
and input bit-tape length `X`. -/
structure GridBounds (k X : ℕ) (g : HostShape) : Prop where
  /-- Walk-bit count `4 * p` is strictly below the lane count `L = 16^p`. -/
  steps : 4 * g.p < g.L
  /-- Lane count grows at most linearly in `X + 1`. -/
  lanes : g.L ≤ 16 * (X + 1)
  /-- Per-site slot capacity grows at most bilinearly in `(k + 1) * (X + 1)`. -/
  batch : g.b ≤ 16 * (k + 1) * (X + 1)
  /-- Padded source-grid size `N = side²` is at most `4 * X`. -/
  sites : g.N ≤ 4 * X
  /-- Host expander-grid size `V = t²` is at most `16 * X`. -/
  hosts : g.V ≤ 16 * X
  /-- Field order `2^d` equals `2 * L`. -/
  order : 2 ^ g.d = 2 * g.L
  /-- Extension degree equals `4 * p + 1`. -/
  degree : g.d = 4 * g.p + 1

/-- Derive `GridBounds k X (gridShape k n a j)` from the two basic input-tape bounds
`(n + 1).size ≤ X` and `a ≤ X`. -/
theorem shape_bounds (k n a j X : ℕ) (hn : (n + 1).size ≤ X) (ha : a ≤ X) :
    GridBounds k X (gridShape k n a j) := by
  let side := ceilRoot a
  let N := side * side
  let b := max 2 (k * swapL n)
  have raw : (n + 2).size ≤ (n + 1).size + 1 := size_succ_bound _
  have lanes : swapL n ≤ 16 * (X + 1) := (swapL_size_bound n).trans (by omega)
  have sites : N ≤ 4 * X := by
    simpa only [N, side, sq] using (ceil_sq_budget a).trans (Nat.mul_le_mul_left 4 ha)
  have hb : 2 ≤ b := le_max_left ..
  have div : (N + b - 1) / b ≤ N := by
    apply (Nat.div_le_iff_le_mul (by omega : 0 < b)).mpr
    have := Nat.le_mul_of_pos_right N (by omega : 0 < b)
    omega
  refine ⟨?_, lanes, ?_, sites, ?_, field_order n, rfl⟩
  · change 4 * swapP n < swapL n
    rw [← lanes_pow]; exact Nat.lt_two_pow_self
  · change max 2 (k * swapL n) ≤ _
    apply max_le (by nlinarith only [Nat.zero_le k, Nat.zero_le X, Nat.zero_le (k * X)])
    calc
      _ ≤ (k + 1) * (16 * (X + 1)) := Nat.mul_le_mul (Nat.le_succ k) lanes
      _ = _ := by ring
  · change ceilRoot ((N + b - 1) / b) * ceilRoot ((N + b - 1) / b) ≤ _
    rw [← sq]; exact (ceil_sq_budget _).trans (Nat.mul_le_mul_left 4 div |>.trans (by omega))

/-- Runtime width headroom for the host-geometry expressions `N + b` and `4 * b`. -/
theorem geometry_budget (k X : ℕ) (g : HostShape) (bounds : GridBounds k X g) :
    g.N + g.b ≤ generatorWidth k X ∧ 4 * g.b ≤ generatorWidth k X := by
  have W := width_budget k X
  have B := bounds.batch
  rw [Nat.mul_assoc] at W B
  have N := bounds.sites
  have h : X + 1 ≤ (k + 1) * (X + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
  omega

/-! ## Schedule computation exactness -/

-- Clamp scalar variable `v` below at `1` (`max 1 n`).
private theorem max_one_run (k d : ℕ) (x : List Bool) (s : GeneratorState) (v : GeneratorVar)
    (n : ℕ) (h : s.get v = n) : Runs k d x (.branch v .skip (.put v 1)) s (fun z ↦
      z.get v = max 1 n) := by
  by_cases eq : n = 0
  · apply branch_no (h.trans eq)
    exact ⟨_, assign_eval 1 rfl, by simp [get_put, eq]⟩
  · apply branch_yes (h ▸ eq); exact skip_run (by omega)

/-- Postcondition of `GeneratorCmd.schedule`: records the six computed schedule and source-grid
dimensions of `g` in their scalar variables. -/
structure Scheduled (g : HostShape) (s : GeneratorState) : Prop where
  /-- Walk length `p = g.p`. -/
  power : s.get .p = g.p
  /-- Lane count `L = g.L`. -/
  lanes : s.get .L = g.L
  /-- Field degree `d = g.d`. -/
  degree : s.get .d = g.d
  /-- Slot capacity `b = g.b`. -/
  batch : s.get .b = g.b
  /-- Source-grid side `side = g.side`. -/
  side : s.get .side = g.side
  /-- Padded source count `N = g.N`. -/
  sites : s.get .N = g.N

/-- Preserve `Scheduled g` across any command clean on `p, L, d, b, side, N`. -/
theorem Scheduled.frame {g : HostShape} {s z : GeneratorState} {c : GeneratorCmd}
    (h : Scheduled g s) (f : Frame c s z) (ok : [GeneratorVar.p, .L, .d, .b, .side, .N].all
      (fun v ↦ (GeneratorView.var v).clean c) = true) : Scheduled g z :=
  have keep := List.all_eq_true.mp ok
  ⟨(f.var _ (keep _ (by decide))).trans h.power, (f.var _ (keep _ (by decide))).trans h.lanes,
    (f.var _ (keep _ (by decide))).trans h.degree, (f.var _ (keep _ (by decide))).trans h.batch,
    (f.var _ (keep _ (by decide))).trans h.side, (f.var _ (keep _ (by decide))).trans h.sites⟩

-- Second half of `GeneratorCmd.schedule`: computes `d`, `b = max 2 (k * L)`, `side`, and `N`.
private theorem schedule_end (k d n a j : ℕ) (x : List Bool) (s : GeneratorState)
    (bounds : GridBounds k x.length (gridShape k n a j)) (ha : s.get .a = a)
    (hk : s.get .locality = k) (h₂ : s.get .two = 2) (hp : s.get .p = swapP n)
    (he : s.get .exp = 4 * swapP n) (hL : s.get .L = swapL n) :
    Runs k d x (.block [.unary .d .inc .exp, .binary .b .mul .locality .L,
      .binary .flag .lt .b .two,
      .branch .flag (.put .b 2) .skip, .unary .side .root .a, .binary .N .mul .side .side]) s
      (Scheduled (gridShape k n a j)) := by
  have W := width_input k x.length
  have W' := width_budget k x.length
  have lanes : swapL n ≤ 16 * (x.length + 1) := bounds.lanes
  have exp : 4 * swapP n < swapL n := bounds.steps
  have sites : ceilRoot a * ceilRoot a ≤ 4 * x.length := bounds.sites
  have side : ceilRoot a ≤ ceilRoot a * ceilRoot a := Nat.le_mul_self _
  have B : max 2 (k * swapL n) ≤ 16 * (k + 1) * (x.length + 1) := bounds.batch
  have limit : k * swapL n ≤ generatorWidth k x.length := (le_max_right ..).trans (B.trans (by
    gcongr; decide)) |>.trans W'
  refine next_run (assign_eval (4 * swapP n + 1)) ?_
  refine next_run (assign_eval (k * swapL n)) ?_
  refine next_run (assign_eval (decide (k * swapL n < 2)).toNat) ?_
  let init := ((s.put GeneratorVar.d.slot (4 * swapP n + 1)).put GeneratorVar.b.slot
    (k * swapL n)).put GeneratorVar.flag.slot (decide (k * swapL n < 2)).toNat
  have fix : Runs k d x (.branch .flag (.put .b 2) .skip) init (fun z ↦
      z.get .b = max 2 (k * swapL n)) := by
    by_cases small : k * swapL n < 2
    · apply branch_yes (by simpa only [init, get_put, ↓reduceIte, decide_eq_true small,
        Bool.toNat_true] using Nat.one_ne_zero)
      exact ⟨_, assign_eval 2 rfl, by simp [get_put, max_eq_left small.le]⟩
    · exact branch_no (by simp [init, get_put, small])
        (skip_run (max_eq_right (le_of_not_gt small)).symm)
  apply bind_run fix
  intro z batch f
  have atA := (f.var .a (by decide)).trans ha
  refine next_run (assign_eval (ceilRoot a)) ?_
  refine next_run (assign_eval (ceilRoot a * ceilRoot a)) ?_
  apply skip_run
  exact ⟨(f.var .p (by decide)).trans hp, (f.var .L (by decide)).trans hL,
    f.var .d (by decide), batch, rfl, rfl⟩

/-- Exactness of `GeneratorCmd.schedule`: computes `p = swapP n`, `L = swapL n`, `d = swapD n`,
`b = max 2 (k * swapL n)`, `side = ceilRoot a`, and `N = side²` matching `gridShape k n a j`. -/
theorem eval_schedule (k d n a j : ℕ) (x : List Bool) (s : GeneratorState)
    (hn : s.get .n = n) (ha : s.get .a = a) (hk : s.get .locality = k) (h₂ : s.get .two = 2)
    (h₁₆ : s.get .sixteen = 16) (ns : (n + 1).size ≤ x.length) (len : a ≤ x.length) :
    Runs k d x .schedule s (Scheduled (gridShape k n a j)) := by
  have bounds := shape_bounds k n a j x.length ns len
  have W := width_input k x.length
  have nfit : (n + 2).size ≤ (n + 1).size + 1 := size_succ_bound _
  have logfit := Nat.log2_le_self (n + 2).size
  have exp : 4 * swapP n < swapL n := bounds.steps
  have L : swapL n ≤ 16 * (x.length + 1) := bounds.lanes
  have fitsN : (n + 2).size ≤ generatorWidth k x.length := by omega
  refine next_run (assign_eval (n + 2)) ?_
  refine next_run (assign_eval (n + 2).size) ?_
  refine next_run (assign_eval (n + 2).size.log2) ?_
  refine next_run (assign_eval ((n + 2).size.log2 / 16)) ?_
  apply bind_run (max_one_run k d x _ .p ((n + 2).size.log2 / 16) rfl)
  intro z p f
  change z.get .p = swapP n at p
  refine next_run (assign_eval (2 * swapP n)) ?_
  refine next_run (assign_eval (4 * swapP n) (by
    simp +decide only [val_unary, GeneratorUnary.value, get_put, *, ↓reduceIte]; congr 1; omega)) ?_
  let init := (z.put GeneratorVar.exp.slot (2 * swapP n)).put GeneratorVar.exp.slot (4 * swapP n)
  obtain ⟨u, run, pow, _, _⟩ := eval_generatorPowerTwo k d x .L .exp init (4 * swapP n)
    (by decide) rfl (by omega)
  apply next_run run
  have g := frame_run run
  apply schedule_end k d n a j x u bounds
  · exact (g.var .a (by decide)).trans ((f.var .a (by decide)).trans ha)
  · exact (g.var .locality (by decide)).trans ((f.var .locality (by decide)).trans hk)
  · exact (g.var .two (by decide)).trans ((f.var .two (by decide)).trans h₂)
  · exact (g.var .p (by decide)).trans p
  · exact g.var .exp (by decide)
  · exact pow.trans (lanes_pow n)

/-! ## Binary polynomial division and irreducible modulus search -/

-- Repeated doubling loop computing `base * 2 ^ count` in place.
private theorem double_loop (k d : ℕ) (x : List Bool) (s : GeneratorState) (v e : GeneratorVar)
    (base count : ℕ) (hv : s.get v = base) (he : s.get e = count)
    (cap : count ≤ generatorWidth k x.length)
    (bound : base * 2 ^ count ≤ generatorWidth k x.length) :
    Runs k d x (.times e (.unary v .twice v)) s (fun z ↦ z.get v = base * 2 ^ count) := by
  apply framed_times (fun i st ↦ st.get v = base * 2 ^ i) he cap (by simpa using hv)
    (fun _ _ _ h ↦ (get_counter ..).trans h)
  intro i hi st h _
  have fit : base * 2 ^ (i + 1) ≤ generatorWidth k x.length := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) hi)).trans bound
  refine ⟨_, assign_eval (base * 2 ^ (i + 1)) ?_, ?_⟩
  · rw [val_unary]; change some (2 * st.get v) = _
    rw [h, pow_succ]; congr 1; ring
  · simp [get_put]

-- Single bit-position reduction step matching the fold body of `polyRem`.
private def reduceBit (divisor r i : ℕ) : ℕ :=
  if i ≥ divisor.log2 && r.testBit i then r ^^^ (divisor <<< (i - divisor.log2)) else r

private def xorAligned : GeneratorCmd := .block [.binary .exp .sub .posBit .degree,
  .copy .aligned .divisor, .times .exp (.unary .aligned .twice .aligned),
  .binary .remainder .xor .remainder .aligned]

-- Align `divisor` to bit position `i` and XOR into `remainder`, preserving `< 2 ^ D`.
private theorem xor_aligned (k d D i v r : ℕ) (x : List Bool) (s : GeneratorState)
    (hr : s.get .remainder = r) (hd : s.get .divisor = v) (hg : s.get .degree = v.log2)
    (hp : s.get .posBit = i) (lo : v.log2 ≤ i) (hi : i < D) (bound : r < 2 ^ D)
    (cap : 2 ^ D ≤ generatorWidth k x.length) :
    Runs k d x xorAligned s (fun z ↦ z.get .remainder = r ^^^ (v <<< (i - v.log2)) ∧
      r ^^^ (v <<< (i - v.log2)) < 2 ^ D) := by
  have raw : v * 2 ^ (i - v.log2) < 2 ^ D := calc
    _ < 2 ^ (v.log2 + 1) * 2 ^ (i - v.log2) := Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self
      (Nat.two_pow_pos _)
    _ ≤ _ := by rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have fit := raw.le.trans cap
  have ecap := (Nat.lt_two_pow_self (n := D)).le.trans cap
  have vf : v ≤ generatorWidth k x.length :=
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans fit
  refine next_run (assign_eval (i - v.log2)) ?_
  refine next_run (assign_eval v) ?_
  apply bind_run (double_loop k d x _ .aligned .exp v (i - v.log2) rfl rfl (by omega) fit)
  intro z aligned f
  have remn := (f.var .remainder (by decide)).trans hr
  have ok := Nat.xor_lt_two_pow bound raw
  refine next_run (assign_eval (r ^^^ (v * 2 ^ (i - v.log2)))) ?_
  apply skip_run; rw [Nat.shiftLeft_eq]; exact ⟨rfl, ok⟩

private def reduceIf : GeneratorCmd := .block [.binary .flag .lt .posBit .degree,
  .branch .flag .skip (.block [.binary .flag .test .remainder .posBit,
    .branch .flag xorAligned .skip])]

-- Guarded bit reduction step at position `i`: skips when `i < v.log2` or bit `i` is clear.
private theorem reduce_if (k d D i v r : ℕ) (x : List Bool) (s : GeneratorState)
    (hr : s.get .remainder = r) (hd : s.get .divisor = v) (hg : s.get .degree = v.log2)
    (hp : s.get .posBit = i) (hi : i < D) (bound : r < 2 ^ D)
    (cap : 2 ^ D ≤ generatorWidth k x.length) :
    Runs k d x reduceIf s (fun z ↦ z.get .remainder = reduceBit v r i ∧
      reduceBit v r i < 2 ^ D) := by
  refine next_run (assign_eval (decide (i < v.log2)).toNat) ?_
  apply run_tail
  by_cases lt : i < v.log2
  · apply branch_yes (by simp [get_put, lt]); apply skip_run
    simp +decide [get_put, hr, reduceBit, not_le.mpr lt, bound]
  · apply branch_no (by simp [get_put, lt])
    refine next_run (assign_eval (r.testBit i).toNat) ?_
    apply run_tail
    have ge := le_of_not_gt lt
    cases bit : r.testBit i with
    | false =>
      apply branch_no (by simp [get_put]); apply skip_run
      simp +decide [get_put, hr, reduceBit, bit, bound]
    | true =>
      apply branch_yes (by simp [get_put])
      simpa only [reduceBit, decide_eq_true ge, bit, Bool.and_self, ↓reduceIte] using
        xor_aligned k d D i v r x ((s.put GeneratorVar.flag.slot (decide (i < v.log2)).toNat).put
          GeneratorVar.flag.slot true.toNat) hr hd hg hp ge hi bound cap

private def remainderBody : GeneratorCmd := (GeneratorCmd.dec .posBit).seq reduceIf

/-- Exactness of `GeneratorCmd.polynomialRemainder`: computes `polyRem m v` into `remainder`
whenever `m ≠ 0` and both `m, v < 2 ^ D ≤ generatorWidth k x.length`. -/
theorem polynomial_remainder (k d D m v : ℕ) (x : List Bool) (s : GeneratorState)
    (hm : s.get .candidate = m) (hv : s.get .divisor = v) (pos : m ≠ 0)
    (mc : m < 2 ^ D) (vc : v < 2 ^ D) (cap : 2 ^ D ≤ generatorWidth k x.length) :
    Runs k d x .polynomialRemainder s (fun z ↦ z.get .remainder = polyRem m v) := by
  have mlog := (Nat.log2_lt pos).mpr mc
  have vlog := Nat.log2_le_self v
  have Dc := (Nat.lt_two_pow_self (n := D)).le.trans cap
  refine next_run (assign_eval m) ?_
  refine next_run (assign_eval v.log2) ?_
  refine next_run (assign_eval m.log2) ?_
  refine next_run (assign_eval (m.log2 + 1)) ?_
  refine next_run (assign_eval (m.log2 + 1)) ?_
  let init := ((((s.put GeneratorVar.remainder.slot m).put GeneratorVar.degree.slot v.log2).put
    GeneratorVar.bitCount.slot m.log2).put GeneratorVar.bitCount.slot (m.log2 + 1)).put
      GeneratorVar.posBit.slot (m.log2 + 1)
  apply run_tail
  apply down_fold (c := remainderBody) (lim := .bitCount) (idx := .posBit) (v := .remainder)
    init (reduceBit v) (fun u ↦ u < 2 ^ D) (n := m.log2 + 1) (acc := m) rfl rfl rfl mc (by omega)
  intro i hi st u cursor val ub f
  refine next_run (assign_eval i (by simp [val_unary, GeneratorUnary.value, *])) ?_
  apply post_run (reduce_if k (d + 1) D i v u x (st.put GeneratorVar.posBit.slot i) val
    ((f.var .divisor (by decide)).trans hv)
    (f.var .degree (by decide)) rfl (by omega) ub cap)
  intro z ⟨r, ok⟩ g
  exact ⟨g.var .posBit (by decide), r, ok⟩

-- Boolean irreducibility test against the first `count` trial divisors `2, …, count + 1`.
private def goodMask (m count : ℕ) := (List.range' 2 count).all (fun v ↦ polyRem m v != 0)

private theorem good_succ (m i : ℕ) : goodMask m (i + 1) =
    (goodMask m i && (polyRem m (2 + i) != 0)) := by simp [goodMask, List.range'_1_concat]

private def testDivisor := GeneratorCmd.branch .good (GeneratorCmd.polynomialRemainder.seq
  (.branch .remainder .skip (.put .good 0))) .skip

-- Short-circuiting divisibility test for one divisor `v`.
private theorem test_divisor (k d D m v : ℕ) (x : List Bool) (s : GeneratorState) (good : Bool)
    (hm : s.get .candidate = m) (hv : s.get .divisor = v) (hg : s.get .good = good.toNat)
    (pos : m ≠ 0) (mc : m < 2 ^ D) (vc : v < 2 ^ D) (cap : 2 ^ D ≤ generatorWidth k x.length) :
    Runs k d x testDivisor s (fun z ↦ z.get .good = (good && (polyRem m v != 0)).toNat) := by
  cases good with
  | false => exact branch_no hg (skip_run hg)
  | true =>
    apply branch_yes (hg ▸ Nat.one_ne_zero)
    apply bind_run (polynomial_remainder k d D m v x s hm hv pos mc vc cap)
    intro z remn f
    by_cases zero : polyRem m v = 0
    · apply branch_no (remn.trans zero)
      exact ⟨_, assign_eval 0 rfl, by simp [zero, get_put]⟩
    · apply branch_yes (remn ▸ zero)
      have nz : (polyRem m v != 0) = true := bne_iff_ne.mpr zero
      exact skip_run (by simpa [nz] using (f.var .good (by decide)).trans hg)

private def divisorBody := GeneratorCmd.block [testDivisor, .inc .divisor]

-- Test candidate `m` against all trial divisors `2, …, count + 1`.
private theorem all_divisors (k d D m count : ℕ) (x : List Bool) (s : GeneratorState)
    (hm : s.get .candidate = m) (hc : s.get .halfCount = count) (hg : s.get .good = 1)
    (hv : s.get .divisor = 2) (pos : m ≠ 0) (mc : m < 2 ^ D) (vc : 2 + count ≤ 2 ^ D)
    (cap : 2 ^ D ≤ generatorWidth k x.length) : Runs k d x (.times .halfCount divisorBody) s
      (fun z ↦ z.get .good = (goodMask m count).toNat) := by
  let inv := fun i (st : GeneratorState) ↦
    st.get .good = (goodMask m i).toNat ∧ st.get .divisor = 2 + i
  have run := framed_times (k := k) (d := d) (x := x) (c := divisorBody) inv hc (by omega)
    (show inv 0 s from ⟨hg, hv⟩) (fun _ _ _ ⟨g, v⟩ ↦
      ⟨(get_counter ..).trans g, (get_counter ..).trans v⟩) (by
        intro i hi st h f
        apply bind_run (test_divisor k (d + 1) D m (2 + i) x st (goodMask m i)
          ((f.var .candidate (by decide)).trans hm) h.2 h.1 pos mc (by omega) cap)
        intro z good g
        have read := (g.var .divisor (by decide)).trans h.2
        refine next_run (assign_eval (2 + i + 1)) ?_
        apply skip_run
        exact ⟨(good_succ m i ▸ good), rfl⟩)
  exact post_run run (fun _ h _ ↦ h.1)

private def candidateCheck := GeneratorCmd.block [.put .good 1, .put .divisor 2,
  .times .halfCount divisorBody, .branch .good (.copy .modulus .candidate) .skip]

-- Check one monic degree-`d` candidate `m` and latch it into `modulus` if irreducible.
private theorem candidate_check (k d D m count : ℕ) (x : List Bool) (s : GeneratorState)
    (hm : s.get .candidate = m) (hc : s.get .halfCount = count) (hz : s.get .modulus = 0)
    (pos : m ≠ 0) (mc : m < 2 ^ D) (vc : 2 + count ≤ 2 ^ D)
    (cap : 2 ^ D ≤ generatorWidth k x.length) :
    Runs k d x candidateCheck s (fun z ↦ z.get .modulus = if goodMask m count then m else 0) := by
  refine next_run (assign_eval 1) ?_
  refine next_run (assign_eval 2) ?_
  let init := (s.put GeneratorVar.good.slot 1).put GeneratorVar.divisor.slot 2
  apply bind_run (all_divisors k d D m count x init hm hc rfl rfl pos mc vc cap)
  intro z good f
  apply run_tail
  cases val : goodMask m count with
  | false => exact branch_no (good.trans (val ▸ rfl)) (skip_run (by
      simpa only [val, Bool.false_eq_true, ↓reduceIte] using (f.var .modulus (by decide)).trans hz))
  | true =>
    apply branch_yes (by rw [good, val]; decide)
    have read := (f.var .candidate (by decide)).trans hm
    exact ⟨_, assign_eval m, by simp [get_put]⟩

private def maskBody := GeneratorCmd.block [.branch .modulus .skip candidateCheck, .inc .candidate]

private def halfRange (D : ℕ) := 2 ^ (D / 2 + 1) - 2

-- Outer search loop over `[2^D, 2^(D+1))` latches the first passing modulus `hostModulus n`.
private theorem select_mask (k d n : ℕ) (x : List Bool) (s : GeneratorState)
    (hq : s.get .q = 2 ^ swapD n) (hc : s.get .halfCount = halfRange (swapD n))
    (hz : s.get .modulus = 0) (hm : s.get .candidate = 2 ^ swapD n)
    (cap : 2 ^ (swapD n + 1) ≤ generatorWidth k x.length) :
    Runs k d x (.times .q maskBody) s (fun z ↦ z.get .modulus = hostModulus n) := by
  let D := swapD n
  let q := 2 ^ D
  let H := halfRange D
  let m := hostModulus n
  have pos : 0 < D := Nat.succ_pos _
  have qpos : 0 < q := Nat.two_pow_pos _
  have half : 2 + H ≤ q := by
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) (show D / 2 + 1 ≤ D by omega)
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ D / 2 + 1 by omega)
    dsimp [H, halfRange, q]; omega
  have eq : 2 ^ (D + 1) = q + q := by simp [q, pow_succ, Nat.mul_two]
  have cap' : q + q ≤ generatorWidth k x.length := eq ▸ cap
  have sel : (List.range' q q).find? (fun v ↦ goodMask v H) = some m := leastModulus_host n
  obtain ⟨yes, mem, before⟩ := List.find?_range'_eq_some.mp sel
  obtain ⟨lo, hi⟩ := List.mem_range'_1.mp mem
  let inv := fun i (st : GeneratorState) ↦
    st.get .candidate = q + i ∧ st.get .modulus = if m < q + i then m else 0
  have init : inv 0 s := ⟨hm, by simpa only [Nat.add_zero, ite_eq_right (not_lt.mpr lo)] using hz⟩
  have run := framed_times (k := k) (d := d) (x := x) (c := maskBody) (n := q) inv hq
    (by omega) init
    (fun _ _ _ ⟨a, b⟩ ↦ ⟨(get_counter ..).trans a, (get_counter ..).trans b⟩) (by
      intro i lt st h f
      have val : st.get .candidate = q + i := h.1
      have check : Runs k (d + 1) x (.branch .modulus .skip candidateCheck) st (fun z ↦
          z.get .modulus = if m < q + (i + 1) then m else 0) := by
        by_cases hit : m < q + i
        · have next : m < q + (i + 1) := by omega
          have active : st.get .modulus = m := h.2.trans (ite_eq_left hit)
          exact branch_yes (by omega) (skip_run (active.trans (ite_eq_left next).symm))
        · have old := h.2.trans (ite_eq_right hit)
          apply branch_no old
          apply post_run (candidate_check k (d + 1) (D + 1) (q + i) H x st val
            ((f.var .halfCount (by decide)).trans hc) old (by omega) (by omega) (by omega) cap)
          intro z tested _
          by_cases atM : q + i = m
          · have next : m < q + (i + 1) := by omega
            simpa only [atM, yes, ite_true, ite_eq_left next] using tested
          · have off := before (q + i) (by omega) (by omega)
            have no : goodMask (q + i) H = false := Bool.not_eq_true' _ |>.mp off
            simpa only [no, Bool.false_eq_true, ↓reduceIte,
              ite_eq_right (show ¬m < q + (i + 1) by omega)] using tested
      apply bind_run check
      intro z mod g
      have v := (g.var .candidate (by decide)).trans val
      refine next_run (assign_eval (q + i + 1)) ?_
      exact skip_run ⟨rfl, mod⟩)
  apply post_run run
  intro z h _
  exact h.2.trans (ite_eq_left hi)

/-- Exactness of `GeneratorCmd.findField`: deterministically finds and stores `hostModulus n`
(the unique result of `leastModulus (swapD n)`) into `modulus` whenever
`2 ^ (swapD n + 1) ≤ generatorWidth k x.length`. -/
theorem find_field (k d n : ℕ) (x : List Bool) (s : GeneratorState)
    (hd : s.get .d = swapD n) (h₂ : s.get .two = 2)
    (cap : 2 ^ (swapD n + 1) ≤ generatorWidth k x.length) :
    Runs k d x .findField s (fun z ↦ z.get .modulus = hostModulus n) := by
  let D := swapD n
  have pos : 0 < D := Nat.succ_pos _
  have capD := (Nat.lt_two_pow_self (n := D + 1)).trans_le cap
  have hpow : 2 ^ (D / 2 + 1) ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have cap' : 2 ^ (D + 1) ≤ generatorWidth k x.length := cap
  have halfFit := hpow.trans cap'
  have qcap := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ D)).trans cap'
  obtain ⟨z, r, q, _, _⟩ := eval_generatorPowerTwo k d x .q .d s D (by decide) hd (by omega)
  apply next_run r
  have f := frame_run r
  have dz : z.get .d = D := (f.var .d (by decide)).trans hd
  refine next_run (assign_eval (D / 2)) ?_
  refine next_run (assign_eval (D / 2 + 1)) ?_
  let init := (z.put GeneratorVar.exp.slot (D / 2)).put GeneratorVar.exp.slot (D / 2 + 1)
  obtain ⟨u, r', half, _, _⟩ := eval_generatorPowerTwo k d x .halfCount .exp init (D / 2 + 1)
    (by decide) rfl (by omega)
  apply next_run r'
  have g := frame_run r'
  have two := (g.var .two (by decide)).trans ((f.var .two (by decide)).trans h₂)
  have qv := (g.var .q (by decide)).trans q
  change u.get .halfCount = 2 ^ (D / 2 + 1) at half
  refine next_run (assign_eval (2 ^ (D / 2 + 1) - 2)) ?_
  refine next_run (assign_eval 0) ?_
  refine next_run (assign_eval (2 ^ D)) ?_
  apply run_tail
  exact select_mask k d n x _ qv rfl rfl rfl cap

end CombinatorialSoundness.SwapSampler

end
