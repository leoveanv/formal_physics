/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Generator.Program
public import CombinatorialSoundness.Complexity.BitRAM.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional semantics, polynomial bit-work clock, and execution helpers for the generator

This module proves that the lowered bit-RAM code `GeneratorCmd.code` faithfully simulates the
high-level total functional semantics `GeneratorCmd.eval` on every input bit string (including
malformed inputs) within a uniform polynomial bit-work budget, packages the resulting uniform
polynomial-time algorithm `swapGeneratorPolyTime`, and exports the compositional evaluation
helpers consumed by the functional-correctness proofs.

## Role in the argument

`SwapSampler.Generator.Program` defines the finite two-pass generator AST and its lowering to
bit-RAM statements. Here we bridge that lowering all the way to `PolyTime` and `runBitRam`:

1. Prove execution contracts for dynamic array pointers (`stmtActivePtr_exec`), runtime width
   guards (`stmtGuardWidth_exec`), and pure expressions (`generatorExpr_exec`).
2. Define the total abstract evaluator `GeneratorCmd.eval` over `GeneratorState` and prove by
   structural induction that every command executes within `generatorStepBase ^ c.rank` physical
   steps and `generatorCap` heap addresses (`generatorCmd_exec`), with lexical counter framing
   (`generatorCmd_frame`).
3. Transfer the whole-program trace through `generatorCompiled_exact` to obtain
   `swapGeneratorPolyTime : PolyTime` and its exact bit-for-bit evaluation law
   `swapGeneratorPolyTime_eval` across all finite bit strings.
4. Provide reusable abstract-level evaluation lemmas (`eval_readGamma_code`, `HeaderReady`,
   `eval_generatorHeader`, `wordScratch`, `eval_generatorWord`, `eval_times_invariant`,
   `eval_generatorPowerTwo`, `eval_forRange_invariant`) so downstream correctness modules reason
   purely in terms of `GeneratorCmd.eval` without ever touching bit-RAM instructions again.

## Mathematical objects and key invariants

- **Uniform leaf scale (`generatorScale`, `generatorCap`, `generatorUnit`)**: bounds every
  static scalar slot, dynamic array slot up to `generatorWidth`, scratch arithmetic macro, and
  access cost quadratically in `generatorScale k X limit = 1024 + limit + X + k.size + W`.
- **Rank-indexed polynomial step envelope (`GeneratorCmd.staticLimit`, `GeneratorCmd.rank`,
  `generatorStepBase`, `generatorStepCoeff`, `GeneratorCmd.clockK`, `GeneratorCmd.clockD`)**:
  every `seq`/`branch` raises the step-base exponent by `1`, and every `times` loop raises it by
  `3` (absorbing the `generatorWidth` iteration bound). Because `staticLimit` and `rank` depend
  only on the finite program AST (not on input length `X`), `compiledGenerator_output` yields a
  single polynomial clock independent of the input.
- **Lexical counter isolation (`generatorCmd_frame`)**: commands running at depth `d` never
  modify counter cells `4 * j + 1` for `j < d`, allowing nested `times` loops to maintain their
  own countdown cells without interference.

## Main declarations

- `stmtActivePtr_exec`, `stmtGuardWidth_exec`: execution contracts for dynamic array indexing
  and runtime width checking.
- `generatorScale`, `generatorCap`, `generatorUnit`, `GeneratorRead`, `GeneratorUnary.value`,
  `GeneratorBinary.value`, `GeneratorExpr.value`, `GeneratorExpr.literalBits`,
  `generatorExpr_exec`: expression-level semantics and bounded simulation.
- `GeneratorState`, `GeneratorState.put`, `GeneratorState.send`, `generatorIter`,
  `GeneratorCmd.eval`, `generatorCmd_frame`, `GeneratorCmd.staticLimit`, `GeneratorCmd.rank`,
  `GeneratorTrace`, `generatorStepBase`, `generatorCmd_exec`: command-level semantics and
  structural simulation theorem.
- `generatorStepCoeff`, `generatorInitial`, `GeneratorCmd.clockK`, `GeneratorCmd.clockD`,
  `compiledGenerator_exec`, `compiledGenerator_output`, `swapGeneratorPolyTime`,
  `swapGeneratorPolyTime_eval`: uniform `PolyTime` packaging and whole-machine simulation.
- `eval_readGamma_code`, `HeaderReady`, `eval_generatorHeader`, `wordScratch`,
  `eval_generatorWord`, `eval_times_invariant`, `eval_generatorPowerTwo`,
  `eval_forRange_invariant`: high-level evaluation combinators for input parsing and loops.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Complexity Reduction Complexity.BitRAM

-- Straight-line `Exec` helper rewriting the post-state of `primList ops`.
private theorem primBlock {x : List Bool} {addr : ℕ} {d e : RamData} (ops : List RamPrim)
    (ok : primAccess x addr d ops) (he : primResult x d ops = e) :
    Exec x addr (primList ops) d e false (4 * ops.length) := he ▸ primList_exec ops ok

-- Incrementing a natural number adds at most one binary digit.
private theorem size_succ_le (a : ℕ) : (a + 1).size ≤ a.size + 1 := by
  rw [Nat.size_le, Nat.pow_succ]
  have := Nat.lt_size_self a
  omega

-- Unrolled `n`-fold increment of register `1` adds `n` in `4 * n` physical steps.
private theorem runIncOne {x : List Bool} {addr : ℕ} (n : ℕ) (t : RamTape) (a b u v : ℕ) :
    Exec x addr (stmtGeneratorUnroll n (.inc 1)) (t.bank a b u v) (t.bank a (b + n) u v) false
      (4 * n) := by
  induction n generalizing b with
  | zero => exact Exec.skip _
  | succ n ih =>
    have step := Exec.emit (x := x) (addr := addr) (.inc 1) (t.bank a b u v) trivial
    simp only [RamPrim.apply, bank_get1, bank_put1] at step
    simpa only [stmtGeneratorUnroll, List.replicate_succ, primList, Nat.mul_succ,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using step.seq (ih (b + 1))

-- Unrolled `n`-fold left shift of register `1` multiplies by `2 ^ n` in `4 * n` physical steps.
private theorem runShlOne {x : List Bool} {addr : ℕ} (n : ℕ) (t : RamTape) (a b u v : ℕ) :
    Exec x addr (stmtGeneratorUnroll n (.shl 1)) (t.bank a b u v) (t.bank a (b * 2 ^ n) u v)
      false (4 * n) := by
  induction n generalizing b with
  | zero =>
    rw [pow_zero, mul_one]
    exact Exec.skip _
  | succ n ih =>
    have step := Exec.emit (x := x) (addr := addr) (.shl 1) (t.bank a b u v) trivial
    simp only [RamPrim.apply, bank_get1, bank_put1] at step
    rw [show b * 2 ^ (n + 1) = 2 * b * 2 ^ n by rw [pow_succ]; ring,
      show 4 * (n + 1) = 4 + 4 * n by omega]
    exact step.seq (ih (2 * b))

/-- Execution contract for `stmtActivePtr`: places the heap address of dynamic array cell
`4 * i + 2` into register `1` while preserving registers `2` and `3` and the tape. -/
theorem stmtActivePtr_exec {x : List Bool} {addr : ℕ} (k : ℕ) (t : RamTape) (a b i v : ℕ) :
    Exec x addr (stmtActivePtr k) (t.bank a b i v)
      (t.bank 0 (generatorAddress k x.length (4 * i + 2)) i v) false
      (334 + 18 * x.length + 4 * k.size + 14 * x.length.size) := by
  have m := stmtMeasureInputLen_exec (x := x) (addr := addr) t a b i v
  have p : Exec x addr (primList [.mov 1 2, .shl 1, .shl 1]) (t.bank x.length 1 i v)
      (t.bank x.length (4 * i) i v) false 12 := by
    apply primBlock
    · trivial
    · simp [primResult, RamPrim.apply, show 2 * (2 * i) = 4 * i by omega]
  have r := m.seq (p.seq ((runIncOne 66 t _ _ _ _).seq ((runShlOne (k.size + 9) t _ _ _ _).seq
    (stmtScaleBySize_exec t _ _ _ _))))
  have he : (4 * i + 66) * 2 ^ (k.size + 9) * 2 ^ x.length.size =
      generatorAddress k x.length (4 * i + 2) := by
    rw [show k.size + 9 = (k.size + 7) + 2 by omega, pow_add]
    unfold generatorAddress generatorWidth
    ring
  rw [he] at r
  exact r.weaken (by omega)

/-- `stmtGuardWidth` compares `u` in register `2` with `W = generatorWidth k x.length` and
halts early if `W < u`. The heap is untouched. Besides comparing the two numbers, the step
budget covers a scan of the input to compute its length. -/
theorem stmtGuardWidth_exec {x : List Bool} {addr : ℕ} (k : ℕ) (t : RamTape) (a b u v : ℕ) :
    let W := generatorWidth k x.length
    Exec x addr (stmtGuardWidth k) (t.bank a b u v)
      (t.bank (decide (W < u)).toNat (decide (W = u)).toNat 0 0) (decide (W < u))
      (200 + 18 * x.length + 8 * (k.size + 8) + 14 * x.length.size + rippleClock W u) := by
  let W := generatorWidth k x.length
  have m := stmtMeasureInputLen_exec (x := x) (addr := addr) t a b u v
  have ld := stmtLoadConst_exec (x := x) (addr := addr) (t.bank x.length 1 u v) 1 (2 ^ (k.size + 7))
  simp only [bank_put1, Nat.size_pow] at ld
  have mv : Exec x addr (primList [.mov 0 1, .mov 1 2]) (t.bank 0 W u v)
      (t.bank W u u v) false 8 := by
    apply primBlock <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  let out := t.bank (decide (W < u)).toNat (decide (W = u)).toNat 0 0
  have last : Exec x addr (.ifZero 0 .skip .halt) out out (decide (W < u)) 7 := by
    by_cases h : W < u
    · simp only [decide_eq_true h]
      apply Exec.branch (k := 1)
      simpa [RamTest.holds, out, h] using (Exec.halt (x := x) (addr := addr) out)
    · simp only [decide_eq_false h]
      apply (Exec.branch (k := 0) ?_).weaken (by decide)
      simpa [RamTest.holds, out, h] using (Exec.skip (x := x) (addr := addr) out)
  exact (m.seq (ld.seq ((stmtScaleBySize_exec t _ _ _ _).seq (mv.seq
    ((stmtCmp_exec t W u u v).seq last))))).weaken (by dsimp only [W]; omega)

/-- Common linear scale dominating the input length `X`, static limit `limit`, locality width
`k.size`, and runtime cell width `generatorWidth k X`. -/
@[expose] def generatorScale (k X limit : ℕ) : ℕ := 1024 + limit + X + k.size + generatorWidth k X

/-- Uniform exclusive heap-address cap `100 * generatorScale²` sufficient for every scalar cell,
lexical counter, and width-guarded dynamic array entry. -/
@[expose] def generatorCap (k X limit : ℕ) : ℕ := 100 * generatorScale k X limit ^ 2

/-- Uniform leaf physical-step unit `100000 * generatorScale²` dominating every primitive
arithmetic macro, cell access, and runtime guard. -/
@[expose] def generatorUnit (k X limit : ℕ) : ℕ := 100000 * generatorScale k X limit ^ 2

private theorem size_le_value (v : ℕ) : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self

-- Every cell `i ≤ 4 * R + 2` fits (with its `2 * W` slot width) strictly below `generatorCap`.
private theorem cell_cap {k X limit i : ℕ} (hi : i ≤ 4 * generatorScale k X limit + 2) :
    generatorAddress k X i + 2 * generatorWidth k X < generatorCap k X limit := by
  let R := generatorScale k X limit
  have hR : 1024 ≤ R := by unfold R generatorScale; omega
  have hw : generatorWidth k X ≤ R := by unfold R generatorScale; omega
  have hmul := Nat.mul_le_mul (show 64 + i ≤ 5 * R by change i ≤ 4 * R + 2 at hi; omega)
    (show 4 * generatorWidth k X ≤ 4 * R by omega)
  unfold generatorAddress generatorCap
  change _ < 100 * R ^ 2
  nlinarith only [hmul, hw, hR, Nat.le_mul_of_pos_right R (by omega : 0 < R)]

private theorem scalar_slot_bound (v : GeneratorVar) : v.slot ≤ 256 := by cases v <;> decide

private theorem static_index (k X limit : ℕ) (v : GeneratorVar) :
    v.slot ≤ 4 * generatorScale k X limit + 2 := by
  have := scalar_slot_bound v
  unfold generatorScale
  omega

private theorem scratch_cap (k X limit : ℕ) :
    generatorAddress k X 0 ≤ generatorCap k X limit := by
  have := cell_cap (i := 0) (k := k) (X := X) (limit := limit) (Nat.zero_le _)
  omega

-- Every cell load or store at index `i ≤ 4 * R + 2` fits inside one `generatorUnit`.
private theorem access_unit {k X limit i : ℕ} (hi : i ≤ 4 * generatorScale k X limit + 2) :
    generatorAccessCost k X i ≤ generatorUnit k X limit := by
  let R := generatorScale k X limit
  have hR : 1024 ≤ R := by unfold R generatorScale; omega
  have hW : generatorWidth k X ≤ R := by unfold R generatorScale; omega
  have hX : X ≤ R := by unfold R generatorScale; omega
  have hbinary : 2 ^ (k.size + 9) ≤ 4 * generatorWidth k X := by
    have := Nat.le_mul_of_pos_right (2 ^ (k.size + 7)) (Nat.two_pow_pos X.size)
    rw [show k.size + 9 = (k.size + 7) + 2 by omega, pow_add]
    unfold generatorWidth
    omega
  have hs := size_le_value ((64 + i) * 2 ^ (k.size + 9))
  have hx := size_le_value X
  have hm := Nat.mul_le_mul (show 64 + i ≤ 5 * R by change i ≤ 4 * R + 2 at hi; omega)
    (show 2 ^ (k.size + 9) ≤ 4 * R by omega)
  unfold generatorAccessCost generatorUnit
  change _ ≤ 100000 * R ^ 2
  nlinarith only [hs, hm, hR, hX, hx, hW, Nat.le_mul_of_pos_right R (by omega : 0 < R)]

/-- Functional semantics of `GeneratorUnary` on input tape `x` and operand `a`. -/
@[expose] def GeneratorUnary.value (op : GeneratorUnary) (x : List Bool) (a : ℕ) : ℕ :=
  match op with
  | .inc => a + 1 | .dec => a - 1 | .twice => 2 * a | .half => a / 2
  | .size => a.size | .log => a.log2 | .root => ceilRoot a | .trit => inputTrit x a

/-- Functional semantics of `GeneratorBinary` on operands `(a, b)`. -/
@[expose] def GeneratorBinary.value (op : GeneratorBinary) (a b : ℕ) : ℕ :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b | .div => a / b | .mod => a % b
  | .lt => (decide (a < b)).toNat | .eq => (decide (a = b)).toNat
  | .xor => a ^^^ b | .test => (a.testBit b).toNat

private theorem width_large (k X : ℕ) : 128 ≤ generatorWidth k X := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ k.size + 7 by omega)
  exact h.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos X.size))

private theorem input_le_width (k X : ℕ) : X ≤ generatorWidth k X :=
  (Nat.lt_size_self X).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

private theorem arithmetic_unit (k X limit : ℕ) :
    10000 * (generatorWidth k X + 8) ^ 2 ≤ generatorUnit k X limit := by
  have h : generatorWidth k X + 8 ≤ generatorScale k X limit := by unfold generatorScale; omega
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left h 2)

/-- Execution specification for pure right-hand side expressions: returns `some n` normally in
register `0` or halts early (`none`) with reject tag `1`, framing both `GeneratorEnv` and the
output tape in either outcome. -/
@[expose] def GeneratorRead (k : ℕ) (x : List Bool) (limit : ℕ) (values : ℕ → ℕ)
    (op : Stmt) (t : RamTape) (a b u v : ℕ) (result : Option ℕ) (ticks : ℕ) : Prop :=
  ∃ (t' : RamTape) (b' u' v' : ℕ), GeneratorEnv k x.length values t' ∧ t'.output = t.output ∧
    Exec x (generatorCap k x.length limit) op (t.bank a b u v)
      (t'.bank (result.getD 1) b' u' v') result.isNone ticks

-- Lift a scratch-confined arithmetic `Exec` (below `generatorAddress k X 0`) to `GeneratorRead`.
private theorem readLeaf {k limit n ticks : ℕ} {x : List Bool} {values : ℕ → ℕ}
    {t t' : RamTape} {a b u v b' u' v' : ℕ} {op : Stmt} (env : GeneratorEnv k x.length values t)
    (run : Exec x (generatorAddress k x.length 0) op (t.bank a b u v) (t'.bank n b' u' v')
      false ticks) (out : t'.output = t.output)
    (cost : ticks ≤ 10000 * (generatorWidth k x.length + 8) ^ 2) :
    GeneratorRead k x limit values op t a b u v (some n) (generatorUnit k x.length limit) :=
  ⟨_, _, _, _, env.scratch le_rfl run, out, (run.widenAddress (scratch_cap ..)).weaken
    (cost.trans (arithmetic_unit ..))⟩

-- Verify every lowered unary operator against `GeneratorUnary.value` within one `generatorUnit`.
private theorem readUnary {k limit : ℕ} {x : List Bool} {values : ℕ → ℕ} {t : RamTape}
    (op : GeneratorUnary) (a b u v : ℕ) (env : GeneratorEnv k x.length values t)
    (ha : a.size ≤ generatorWidth k x.length) : GeneratorRead k x limit values op.code t a b u v
      (some (op.value x a)) (generatorUnit k x.length limit) := by
  let W := generatorWidth k x.length
  let cap := generatorAddress k x.length 0
  have hw := width_large k x.length
  have easy : 4 ≤ 10000 * (W + 8) ^ 2 := by nlinarith only [Nat.zero_le W, Nat.zero_le (W ^ 2)]
  cases op with
  | inc | twice | half =>
    first
    | have r := Exec.emit (x := x) (addr := cap) (.inc 0) (t.bank a b u v) trivial
      simp only [RamPrim.apply, bank_get0, bank_put0] at r
      exact readLeaf env r rfl easy
    | have r := Exec.emit (x := x) (addr := cap) (.shl 0) (t.bank a b u v) trivial
      simp only [RamPrim.apply, bank_get0, bank_put0] at r
      exact readLeaf env r rfl easy
    | have r := Exec.emit (x := x) (addr := cap) (.shr 0) (t.bank a b u v) trivial
      simp only [RamPrim.apply, bank_get0, bank_put0] at r
      exact readLeaf env r rfl easy
  | trit =>
    have r := Exec.emit (x := x) (addr := cap) (.inRead 0 0) (t.bank a b u v) trivial
    simp only [RamPrim.apply, bank_get0, bank_put0] at r
    exact readLeaf env r rfl easy
  | dec =>
    apply readLeaf env (stmtDec_exec ..) rfl
    nlinarith only [ha]
  | size =>
    have r := stmtBitSize_exec (x := x) (addr := cap) t a b u v
    have mv := Exec.emit (x := x) (addr := cap) (.mov 0 1) (t.bank 0 a.size u v) trivial
    simp only [RamPrim.apply, bank_get1, bank_put0] at mv
    exact readLeaf env (r.seq mv) rfl (by nlinarith only [ha])
  | log =>
    have r := stmtLog2_exec (x := x) (addr := cap) t a b u v
    have mv := Exec.emit (x := x) (addr := cap) (.mov 0 1) (t.bank 0 a.log2 u v) trivial
    simp only [RamPrim.apply, bank_get1, bank_put0] at mv
    exact readLeaf env (r.seq mv) rfl (by nlinarith only [ha])
  | root =>
    have hc : 16 * (2 * (W + 1) + 5) ≤ cap := by unfold cap W generatorAddress; omega
    exact readLeaf env (stmtCeilRoot_exec t a b u v W env.nodup ha hc) (rootTape_output ..)
      (by dsimp only [W]; nlinarith only)

-- Verify every lowered binary operator against `GeneratorBinary.value` within one `generatorUnit`.
private theorem readBinary {k limit : ℕ} {x : List Bool} {values : ℕ → ℕ} {t : RamTape}
    (op : GeneratorBinary) (a b u v : ℕ) (env : GeneratorEnv k x.length values t)
    (ha : a.size ≤ generatorWidth k x.length) (hb : b.size ≤ generatorWidth k x.length) :
    GeneratorRead k x limit values op.code t a b u v (some (op.value a b))
      (generatorUnit k x.length limit) := by
  let W := generatorWidth k x.length
  let cap := generatorAddress k x.length 0
  have hw := width_large k x.length
  have hr : rippleClock a b + 4 ≤ 10000 * (W + 8) ^ 2 := by
    unfold rippleClock W; nlinarith only [ha, hb]
  have he : rippleClock a b ≤ 10000 * (W + 8) ^ 2 := by omega
  have hs : 12 * (2 * W + 1) ≤ cap := by unfold W cap generatorAddress; omega
  have hsum : a.size + b.size ≤ 2 * W := by change a.size ≤ W at ha; change b.size ≤ W at hb; omega
  have hd : 16 * (2 * W + 4) ≤ cap := by unfold W cap generatorAddress; omega
  have hdiv : 40 + 32 * W + W * (2028 * (2 * W + 4)) + 4 ≤ 10000 * (W + 8) ^ 2 :=
    by nlinarith only
  cases op with
  | add => exact readLeaf env (stmtAdd_exec ..) rfl he
  | sub => exact readLeaf env (stmtSub_exec ..) rfl he
  | xor => exact readLeaf env (stmtXor_exec ..) rfl he
  | lt => exact readLeaf env (stmtCmp_exec ..) rfl he
  | eq =>
    have r := stmtCmp_exec (x := x) (addr := cap) t a b u v
    have mv := Exec.emit (x := x) (addr := cap) (.mov 0 1)
      (t.bank (decide (a < b)).toNat (decide (a = b)).toNat 0 0) trivial
    simp only [RamPrim.apply, bank_get1, bank_put0] at mv
    exact readLeaf env (r.seq mv) rfl hr
  | mul =>
    exact readLeaf env (stmtMul_exec t a b u v (2 * W) env.nodup hsum hs)
      (mulTape_output ..) (by change _ ≤ 10000 * (W + 8) ^ 2; nlinarith only [Nat.zero_le W])
  | div | mod =>
    let t' := if b = 0 then t else divTape t b 0 a.bits.reverse
    have hout : t'.output = t.output := by unfold t'; split <;> simp
    have r := stmtDivMod_exec (x := x) t a b u v W env.nodup ha hb hd
    first
    | exact readLeaf env r hout (by change _ ≤ 10000 * (W + 8) ^ 2; omega)
    | have mv := Exec.emit (x := x) (addr := cap) (.mov 0 1) (t'.bank (a / b) (a % b) 0 0) trivial
      simp only [RamPrim.apply, bank_get1, bank_put0] at mv
      exact readLeaf env (r.seq mv) hout hdiv
  | test =>
    exact readLeaf env (stmtTestBit_exec t a b u v (2 * W) env.nodup hsum hs)
      (callTape_output ..) (by change _ ≤ 10000 * (W + 8) ^ 2; nlinarith only [Nat.zero_le W])

private theorem linear_unit (k X limit : ℕ) :
    1024 * generatorScale k X limit ≤ generatorUnit k X limit := by
  let R := generatorScale k X limit
  have hr : 1 ≤ R := by unfold R generatorScale; omega
  exact Nat.mul_le_mul (by decide) (by rw [sq]; exact Nat.le_mul_of_pos_right _ hr)

private theorem guard_unit {k X limit u : ℕ} (h : u.size ≤ 3 * generatorScale k X limit) :
    200 + 18 * X + 8 * (k.size + 8) + 14 * X.size + rippleClock (generatorWidth k X) u ≤
      generatorUnit k X limit := by
  apply le_trans _ (linear_unit ..)
  have := size_le_value X
  have := size_le_value (generatorWidth k X)
  unfold rippleClock generatorScale at *
  omega

private theorem active_ptr_unit (k X limit : ℕ) :
    334 + 18 * X + 4 * k.size + 14 * X.size ≤ generatorUnit k X limit := by
  apply le_trans _ (linear_unit ..)
  have := size_le_value X
  unfold generatorScale
  omega

private theorem store_unit {k X limit v : ℕ} (h : v.size ≤ generatorWidth k X) :
    38 + 64 * v.size ≤ generatorUnit k X limit := by
  apply le_trans _ (linear_unit ..)
  unfold generatorScale
  omega

private theorem base_unit (k X limit : ℕ) : generatorScale k X limit ≤ generatorUnit k X limit :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans (linear_unit ..)

private theorem get_exec {k limit : ℕ} {x : List Bool} {values : ℕ → ℕ} {t : RamTape}
    (i a b u v : ℕ) (env : GeneratorEnv k x.length values t)
    (hi : i ≤ 4 * generatorScale k x.length limit + 2) :
    Exec x (generatorCap k x.length limit) (stmtGeneratorGet k i) (t.bank a b u v)
      (t.bank (values i) 1 0 0) false (generatorUnit k x.length limit) :=
  (stmtGeneratorGet_exec k i t a b u v _ (env.cell i) (env.fits i) (cell_cap hi)).weaken
    (access_unit hi)

private theorem guard_index_exec {k limit : ℕ} {x : List Bool} {values : ℕ → ℕ} {t : RamTape}
    (i : GeneratorVar) (a b u v : ℕ) (env : GeneratorEnv k x.length values t) :
    let W := generatorWidth k x.length
    let n := values i.slot
    Exec x (generatorCap k x.length limit) (stmtGuardIndex k i) (t.bank a b u v)
      (t.bank (decide (W < n)).toNat (decide (W = n)).toNat 0 0) (decide (W < n))
      (3 * generatorUnit k x.length limit) := by
  let n := values i.slot
  have rd := get_exec i.slot a b u v env (static_index k x.length limit i)
  have mv := Exec.emit (x := x) (addr := generatorCap k x.length limit) (.mov 2 0)
    (t.bank n 1 0 0) trivial
  simp only [RamPrim.apply, bank_get0, bank_put2] at mv
  have hw := env.fits i.slot
  have g := stmtGuardWidth_exec (x := x) (addr := generatorCap k x.length limit) k t n 1 n 0
  have small := guard_unit (limit := limit) (u := n) (k := k) (X := x.length) (by
    unfold n generatorScale; omega)
  have base := base_unit k x.length limit
  have four : 4 ≤ generatorScale k x.length limit := by unfold generatorScale; omega
  exact (rd.seq (mv.seq g)).weaken (by omega)

private theorem pair_exec {k limit : ℕ} {x : List Bool} {values : ℕ → ℕ} {t : RamTape}
    (l r : GeneratorVar) (a b u v : ℕ) (env : GeneratorEnv k x.length values t) :
    ∃ t', GeneratorEnv k x.length values t' ∧ t'.output = t.output ∧
      Exec x (generatorCap k x.length limit) (stmtGeneratorPair k l.slot r.slot) (t.bank a b u v)
        (t'.bank (values l.slot) (values r.slot) 1 (values r.slot)) false
        (3 * generatorUnit k x.length limit) := by
  obtain ⟨t', henv, hout, run⟩ := stmtGeneratorPair_exec k l.slot r.slot a b u v env
    (addr := generatorCap k x.length limit) (fun i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> exact cell_cap (static_index ..))
  have h₁ := access_unit (static_index k x.length limit l)
  have h₂ := access_unit (static_index k x.length limit r)
  have h₃ := linear_unit k x.length limit
  have hs : 64 + 90 * generatorWidth k x.length ≤ 1024 * generatorScale k x.length limit := by
    unfold generatorScale; omega
  exact ⟨t', henv, hout, run.weaken (by omega)⟩

/-- Guarded abstract semantics of `GeneratorExpr` over logical cell map `values`, returning
`none` if an array lookup index exceeds `generatorWidth k x.length`. -/
@[expose] def GeneratorExpr.value (k : ℕ) (x : List Bool) (values : ℕ → ℕ) :
    GeneratorExpr → Option ℕ
  | .constant n => some n
  | .variable v => some (values v.slot)
  | .length => some x.length
  | .unary op v => some (op.value x (values v.slot))
  | .binary op v w => some (op.value (values v.slot) (values w.slot))
  | .array i => if values i.slot ≤ generatorWidth k x.length then
      some (values (4 * values i.slot + 2)) else none

/-- Bit width of an embedded numeric literal inside a `GeneratorExpr` (`0` for non-literals). -/
@[expose] def GeneratorExpr.literalBits : GeneratorExpr → ℕ
  | .constant n => n.size
  | _ => 0

/-- Expression simulation theorem: `e.code k` evaluates to `e.value k x values` in at most
`8 * generatorUnit k x.length limit` steps while framing `GeneratorEnv` and the output tape. -/
theorem generatorExpr_exec {k limit : ℕ} {x : List Bool} {values : ℕ → ℕ} {t : RamTape}
    (e : GeneratorExpr) (a b u v : ℕ) (env : GeneratorEnv k x.length values t)
    (hc : e.literalBits ≤ limit) : GeneratorRead k x limit values (e.code k) t a b u v
      (e.value k x values) (8 * generatorUnit k x.length limit) := by
  let U := generatorUnit k x.length limit
  let cap := generatorCap k x.length limit
  have hL := linear_unit k x.length limit
  have hR : 1024 ≤ generatorScale k x.length limit := by unfold generatorScale; omega
  cases e with
  | constant n =>
    have r := stmtLoadConst_exec (x := x) (addr := cap) (t.bank a b u v) 0 n
    simp only [bank_put0] at r
    have hl : limit ≤ generatorScale k x.length limit := by unfold generatorScale; omega
    change n.size ≤ limit at hc
    exact ⟨_, _, _, _, env, rfl, r.weaken (by omega)⟩
  | «variable» i =>
    exact ⟨_, _, _, _, env, rfl,
      (get_exec i.slot a b u v env (static_index k x.length limit i)).weaken (by omega)⟩
  | length =>
    have hv : x.length ≤ generatorScale k x.length limit := by unfold generatorScale; omega
    exact ⟨_, _, _, _, env, rfl, (stmtMeasureInputLen_exec ..).weaken (by omega)⟩
  | unary op i =>
    have get := get_exec i.slot a b u v env (static_index k x.length limit i)
    obtain ⟨t', l, j, m, he, ho, run⟩ := readUnary (limit := limit) op (values i.slot) 1 0 0
      env (env.fits i.slot)
    exact ⟨t', l, j, m, he, ho, (get.seq run).weaken (by omega)⟩
  | binary op i j =>
    obtain ⟨t', env', ho, get⟩ := pair_exec (limit := limit) i j a b u v env
    obtain ⟨t'', l, q, m, he, hout, run⟩ := readBinary (limit := limit) op (values i.slot)
      (values j.slot) 1 (values j.slot) env' (env.fits _) (env.fits _)
    exact ⟨t'', l, q, m, he, hout.trans ho, (get.seq run).weaken (by omega)⟩
  | array i =>
    let n := values i.slot
    let W := generatorWidth k x.length
    have g := guard_index_exec (limit := limit) i a b u v env
    dsimp only at g
    by_cases h : n ≤ W
    · have hnot : ¬ W < n := by omega
      dsimp only [W, n] at hnot
      simp only [decide_eq_false hnot, Bool.toNat_false] at g
      have rd := get_exec i.slot 0 (decide (W = n)).toNat 0 0 env (static_index k x.length limit i)
      have mv := Exec.emit (x := x) (addr := cap) (.mov 2 0) (t.bank n 1 0 0) trivial
      simp only [RamPrim.apply, bank_get0, bank_put2] at mv
      have ptr := stmtActivePtr_exec (x := x) (addr := cap) k t n 1 n 0
      have hi : 4 * n + 2 ≤ 4 * generatorScale k x.length limit + 2 := by
        unfold W at h; unfold generatorScale; omega
      have hw := env.fits (4 * n + 2)
      have hh := cell_cap hi
      have load := stmtLoadSlot_exec (x := x) (addr := cap) t (values (4 * n + 2))
        (generatorAddress k x.length (4 * n + 2)) 0 n 0 (env.cell _) (by unfold cap; omega)
      have h₁ := active_ptr_unit k x.length limit
      have h₂ := store_unit (limit := limit) hw
      dsimp only [n, W] at h
      simp only [GeneratorExpr.value, ite_eq_left h]
      exact ⟨_, _, _, _, env, rfl, (g.seq (rd.seq (mv.seq (ptr.seq load)))).weaken (by omega)⟩
    · have hlt : W < n := by omega
      dsimp only [n, W] at hlt h
      simp only [decide_eq_true hlt, Bool.toNat_true] at g
      simp only [GeneratorExpr.value, ite_eq_right h]
      exact ⟨_, _, _, _, env, rfl, g.seq_halt.weaken (by omega)⟩

/-- Abstract machine state visible at `GeneratorCmd` boundaries: logical cell table `cells`
(partitioned modulo `4` into scalars, lexical counters, and array entries) and reversed bit-RAM
output buffer `output`. -/
structure GeneratorState where
  /-- Logical cell table mapping cell index to its natural-number value. -/
  cells : ℕ → ℕ
  /-- Reversed output bit buffer matching `BitRamState.revOut`. -/
  output : List Bool

/-- Functional update of logical cell `i` to `n` in a `GeneratorState`. -/
@[expose] def GeneratorState.put (s : GeneratorState) (i n : ℕ) : GeneratorState :=
  {s with cells := Function.update s.cells i n}

/-- Append forward-order output bits `bits` onto the reversed output buffer of `s`. -/
@[expose] def GeneratorState.send (s : GeneratorState) (bits : List Bool) : GeneratorState :=
  {s with output := bits.reverse ++ s.output}

/-- Bounded loop evaluator for `GeneratorCmd.times`: runs `f` up to `n` times, decrementing
private counter cell `key` after each normal iteration and stopping immediately on early halt. -/
@[expose] def generatorIter (f : GeneratorState → Bool × GeneratorState) (key : ℕ) :
    ℕ → GeneratorState → Bool × GeneratorState
  | 0, s => (false, s)
  | n + 1, s =>
    match f s with
    | (true, z) => (true, z)
    | (false, z) => generatorIter f key n (z.put key n)

/-- Total functional semantics of `GeneratorCmd` on arbitrary input bit string `x`, modeling
early halts from malformed Elias-gamma codes and runtime width guards faithfully. -/
@[expose] def GeneratorCmd.eval (k depth : ℕ) (x : List Bool) :
    GeneratorCmd → GeneratorState → Bool × GeneratorState
  | .skip, s => (false, s)
  | .halt, s => (true, s)
  | .assign i rhs, s => match rhs.value k x s.cells with
    | none => (true, s)
    | some n => if n.size ≤ generatorWidth k x.length then (false, s.put i.slot n) else (true, s)
  | .store i v, s => if s.cells i.slot ≤ generatorWidth k x.length then
      (false, s.put (4 * s.cells i.slot + 2) (s.cells v.slot)) else (true, s)
  | .readGamma cursor target, s => match readGammaBits (x.drop (s.cells cursor.slot)) with
    | none => (true, s)
    | some (n, tl) => (false, (s.put cursor.slot (x.length - tl.length)).put target.slot n)
  | .write v, s => (false, s.send (gammaEncode (s.cells v.slot)))
  | .constants ns, s => (false, s.send (ns.flatMap gammaEncode))
  | .seq a b, s => match a.eval k depth x s with
    | (true, z) => (true, z)
    | (false, z) => b.eval k depth x z
  | .branch test a b, s => if s.cells test.slot = 0 then b.eval k depth x s else a.eval k depth x s
  | .times v body, s =>
    let n := s.cells v.slot
    let key := 4 * depth + 1
    if n ≤ generatorWidth k x.length then
      generatorIter (body.eval k (depth + 1) x) key n (s.put key n) else (true, s)

-- Scalar slots (`0 mod 4`) never collide with lexical loop counter slots (`1 mod 4`).
private theorem scalar_ne_counter (v : GeneratorVar) (j : ℕ) : 4 * j + 1 ≠ v.slot := by
  unfold GeneratorVar.slot; omega

private theorem iter_frame (f : GeneratorState → Bool × GeneratorState) (key other : ℕ)
    (h : other ≠ key) (hf : ∀ s, (f s).2.cells other = s.cells other) (n : ℕ)
    (s : GeneratorState) : (generatorIter f key n s).2.cells other = s.cells other := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨stop, z, eq⟩ : ∃ stop z, f s = (stop, z) := ⟨_, _, rfl⟩
    have he := hf s
    rw [eq] at he
    cases stop <;> simpa [generatorIter, eq, ih, GeneratorState.put, Function.update_of_ne h]
      using he

/-- Lexical counter frame theorem: any command evaluated at depth `depth` leaves every enclosing
loop counter cell `4 * j + 1` (`j < depth`) unchanged. -/
theorem generatorCmd_frame (c : GeneratorCmd) (k depth j : ℕ) (x : List Bool)
    (s : GeneratorState) (h : j < depth) : (c.eval k depth x s).2.cells (4 * j + 1) =
      s.cells (4 * j + 1) := by
  induction c generalizing depth s with
  | skip | halt | constants | write => rfl
  | assign i rhs =>
    simp only [GeneratorCmd.eval]
    split
    · rfl
    · split <;> simp [GeneratorState.put, scalar_ne_counter]
  | store i v =>
    simp only [GeneratorCmd.eval]
    split <;> simp [GeneratorState.put, Function.update_of_ne
      (show 4 * j + 1 ≠ 4 * s.cells i.slot + 2 by omega)]
  | readGamma cursor target =>
    simp only [GeneratorCmd.eval]
    split <;> simp [GeneratorState.put, scalar_ne_counter]
  | seq a b ia ib =>
    simp only [GeneratorCmd.eval]
    split
    · next z he => simpa only [he] using ia depth s h
    · next z he => exact (ib depth z h).trans (by simpa only [he] using ia depth s h)
  | branch test a b ia ib =>
    simp only [GeneratorCmd.eval]
    split <;> first | exact ia depth s h | exact ib depth s h
  | times v body ih =>
    simp only [GeneratorCmd.eval]
    split
    · have hne : 4 * j + 1 ≠ 4 * depth + 1 := by omega
      rw [iter_frame _ _ _ hne (fun z ↦ ih _ z (by omega))]
      simp [GeneratorState.put, Function.update_of_ne hne]
    · rfl

/-- Static upper bound on embedded literal bit widths, constant-emission step costs, and loop
nesting depth across a `GeneratorCmd` AST. -/
@[expose] def GeneratorCmd.staticLimit : GeneratorCmd → ℕ
  | .assign _ e => e.literalBits
  | .constants words => emitConstantsCost words
  | .seq a b | .branch _ a b => max a.staticLimit b.staticLimit
  | .times _ a => a.staticLimit + 1
  | _ => 0

/-- Polynomial step-count exponent assigned structurally to a `GeneratorCmd` AST (depends only
on the finite program, never on the input). -/
@[expose] def GeneratorCmd.rank : GeneratorCmd → ℕ
  | .seq a b | .branch _ a b => max a.rank b.rank + 1
  | .times _ a => a.rank + 3
  | _ => 1

private theorem rank_pos (c : GeneratorCmd) : 1 ≤ c.rank := by cases c <;> simp [GeneratorCmd.rank]

/-- Command-level simulation judgment: `op` executes from `(t, a, b, u, v)` to a bit-RAM state
representing `result.2` with early-halt flag `result.1` within `ticks` physical steps and heap
cap `generatorCap k x.length limit`. -/
@[expose] def GeneratorTrace (k : ℕ) (x : List Bool) (limit : ℕ) (op : Stmt)
    (t : RamTape) (a b u v : ℕ) (result : Bool × GeneratorState) (ticks : ℕ) : Prop :=
  ∃ (t' : RamTape) (a' b' u' v' : ℕ), GeneratorEnv k x.length result.2.cells t' ∧
    t'.output = result.2.output ∧ Exec x (generatorCap k x.length limit) op (t.bank a b u v)
      (t'.bank a' b' u' v') result.1 ticks

private theorem trace_weaken {k limit t₀ t₁ a b u v : ℕ} {x : List Bool} {op : Stmt}
    {t : RamTape} {result : Bool × GeneratorState}
    (h : GeneratorTrace k x limit op t a b u v result t₀) (hl : t₀ ≤ t₁) :
    GeneratorTrace k x limit op t a b u v result t₁ := by
  obtain ⟨z, l, j, m, n, he, ho, r⟩ := h
  exact ⟨z, l, j, m, n, he, ho, r.weaken hl⟩

private theorem trace_prepend {k limit t₀ t₁ a b u v l j m n : ℕ} {x : List Bool} {op pp : Stmt}
    {t t' : RamTape} {result : Bool × GeneratorState}
    (h : Exec x (generatorCap k x.length limit) pp (t.bank a b u v) (t'.bank l j m n) false t₀)
    (g : GeneratorTrace k x limit op t' l j m n result t₁) :
    GeneratorTrace k x limit (pp.seq op) t a b u v result (t₀ + t₁) := by
  obtain ⟨z, la, jb, mc, nd, he, ho, r⟩ := g
  exact ⟨z, la, jb, mc, nd, he, ho, h.seq r⟩

private theorem written {k limit i n a b u v : ℕ} {x : List Bool} {t : RamTape}
    (s : GeneratorState) (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output)
    (hi : i ≤ 4 * generatorScale k x.length limit + 2) (hw : n.size ≤ generatorWidth k x.length)
    (eq : a = n) : GeneratorTrace k x limit (stmtGeneratorSet k i) t a b u v
      (false, s.put i n) (generatorUnit k x.length limit) := by
  subst a
  exact ⟨_, _, _, _, _, env.write i n hw, (writeSlotBits_output ..).trans ho,
    (stmtGeneratorSet_exec k i t n b u v hw (cell_cap hi)).weaken (access_unit hi)⟩

-- Any unary operation on a `≤ W`-bit operand produces a value of bit width at most `2 * W + 2`.
private theorem unary_size (op : GeneratorUnary) (x : List Bool) (a W : ℕ) (hw : 2 ≤ W)
    (ha : a.size ≤ W) : (op.value x a).size ≤ 2 * W + 2 := by
  have le (n : ℕ) (h : n ≤ a + 1) : n.size ≤ 2 * W + 2 := by
    have := Nat.size_le_size h
    have := size_succ_le a
    omega
  cases op with
  | inc => exact le _ le_rfl
  | dec => exact le (a - 1) (by omega)
  | half => exact le _ ((Nat.div_le_self ..).trans (Nat.le_succ a))
  | log => exact le _ ((Nat.log2_le_self _).trans (Nat.le_succ a))
  | size => exact le _ ((size_le_value _).trans (Nat.le_succ a))
  | root =>
    apply le (ceilRoot a)
    have := Nat.sqrt_le_self a
    unfold ceilRoot
    split <;> omega
  | trit =>
    have h : inputTrit x a ≤ 2 := by
      unfold inputTrit
      cases x[a]? with
      | none => decide
      | some b => cases b <;> decide
    exact (size_le_value _).trans (h.trans (by omega))
  | twice =>
    apply ((Nat.size_le (n := W + 1)).mpr ?_).trans (by omega)
    change 2 * a < 2 ^ (W + 1)
    rw [pow_succ]
    have := Nat.size_le.mp ha
    omega

-- Any binary operation on `≤ W`-bit operands produces a value of bit width at most `2 * W + 2`.
private theorem binary_size (op : GeneratorBinary) (a b W : ℕ) (ha : a.size ≤ W) (hb : b.size ≤ W) :
    (op.value a b).size ≤ 2 * W + 2 := by
  have al := Nat.size_le.mp ha
  have bl := Nat.size_le.mp hb
  have small (z : Bool) : z.toNat.size ≤ 2 * W + 2 := by cases z <;> simp
  cases op with
  | add =>
    apply ((Nat.size_le (n := W + 1)).mpr ?_).trans (by omega)
    change a + b < 2 ^ (W + 1)
    rw [pow_succ]; omega
  | sub => exact (Nat.size_le_size (Nat.sub_le ..)).trans (by omega)
  | div => exact (Nat.size_le_size (Nat.div_le_self ..)).trans (by omega)
  | mod => exact (Nat.size_le_size (Nat.mod_le ..)).trans (by omega)
  | xor => exact (Nat.size_le.mpr (Nat.xor_lt_two_pow al bl)).trans (by omega)
  | lt | eq | test => exact small _
  | mul =>
    apply ((Nat.size_le (n := W + W)).mpr ?_).trans (by omega)
    change a * b < 2 ^ (W + W)
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ al.le).trans_lt
      (Nat.mul_lt_mul_of_pos_left bl (Nat.two_pow_pos _))

private theorem expr_result_size {k limit n : ℕ} {x : List Bool} {s : GeneratorState} {t : RamTape}
    (e : GeneratorExpr) (env : GeneratorEnv k x.length s.cells t) (h : e.literalBits ≤ limit)
    (he : e.value k x s.cells = some n) : n.size ≤ 3 * generatorScale k x.length limit := by
  let W := generatorWidth k x.length
  have hw : 2 ≤ W := (by decide : 2 ≤ 128).trans (width_large ..)
  have big : 2 * W + 2 ≤ 3 * generatorScale k x.length limit := by unfold W generatorScale; omega
  cases e with
  | constant val =>
    obtain rfl : val = n := Option.some.inj he
    change val.size ≤ limit at h
    unfold generatorScale; omega
  | «variable» i =>
    obtain rfl : s.cells i.slot = n := Option.some.inj he
    exact (env.fits _).trans (by change W ≤ _; omega)
  | length =>
    obtain rfl : x.length = n := Option.some.inj he
    have := size_le_value x.length
    unfold generatorScale; omega
  | unary op i =>
    obtain rfl : op.value x (s.cells i.slot) = n := Option.some.inj he
    exact (unary_size op x _ W hw (env.fits i.slot)).trans big
  | binary op i j =>
    obtain rfl : op.value (s.cells i.slot) (s.cells j.slot) = n := Option.some.inj he
    exact (binary_size op _ _ W (env.fits i.slot) (env.fits j.slot)).trans big
  | array i =>
    simp only [GeneratorExpr.value] at he
    split at he <;> simp_all only [Option.some.injEq, reduceCtorEq]
    exact he ▸ (env.fits _).trans (by change W ≤ _; omega)

-- Simulation lemma for guarded scalar assignment (`GeneratorCmd.assign`).
private theorem traceAssign {k limit depth : ℕ} {x : List Bool} {t : RamTape}
    (i : GeneratorVar) (e : GeneratorExpr) (s : GeneratorState) (a b u v : ℕ)
    (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output)
    (hlim : e.literalBits ≤ limit) :
    GeneratorTrace k x limit ((GeneratorCmd.assign i e).code k depth) t a b u v
      ((GeneratorCmd.assign i e).eval k depth x s) (40 * generatorUnit k x.length limit) := by
  let W := generatorWidth k x.length
  let U := generatorUnit k x.length limit
  let cap := generatorCap k x.length limit
  obtain ⟨t₁, b₁, u₁, v₁, en₁, ho₁, rhs⟩ := generatorExpr_exec e a b u v env hlim
  cases eq : e.value k x s.cells with
  | none =>
    simp only [eq, Option.isNone_none, Option.getD_none] at rhs
    simp only [GeneratorCmd.eval, eq]
    exact ⟨_, _, _, _, _, en₁, ho₁.trans ho, rhs.seq_halt.weaken (by omega)⟩
  | some n =>
    have hs := expr_result_size e env hlim eq
    have sz := stmtBitSize_exec (x := x) (addr := cap) t₁ n b₁ u₁ v₁
    have mv := Exec.emit (x := x) (addr := cap) (.mov 2 1) (t₁.bank 0 n.size u₁ v₁) trivial
    simp only [RamPrim.apply, bank_get1, bank_put2] at mv
    have guard := stmtGuardWidth_exec (x := x) (addr := cap) k t₁ 0 n.size n.size v₁
    simp only [eq, Option.isNone_some, Option.getD_some] at rhs
    have h₁ := linear_unit k x.length limit
    have h₂ := guard_unit (limit := limit) ((size_le_value n.size).trans hs)
    have h₃ : 1024 ≤ generatorScale k x.length limit := by unfold generatorScale; omega
    dsimp only at guard
    by_cases hw : n.size ≤ generatorWidth k x.length
    · simp only [decide_eq_false (not_lt.mpr hw), Bool.toNat_false] at guard
      simp only [GeneratorCmd.eval, eq, ite_eq_left hw]
      obtain ⟨t₂, b₂, u₂, v₂, en₂, ho₂, rhs₂⟩ := generatorExpr_exec e 0
        (decide (W = n.size)).toNat 0 0 en₁ hlim
      simp only [eq, Option.isNone_some, Option.getD_some] at rhs₂
      have wr := written (i := i.slot) (a := n) (b := b₂) (u := u₂) (v := v₂) s en₂
        (ho₂.trans (ho₁.trans ho)) (static_index k x.length limit i) hw rfl
      exact trace_weaken (trace_prepend rhs (trace_prepend sz (trace_prepend mv
        (trace_prepend guard (trace_prepend rhs₂ wr))))) (by omega)
    · simp only [decide_eq_true (Nat.lt_of_not_ge hw), Bool.toNat_true] at guard
      simp only [GeneratorCmd.eval, eq, ite_eq_right hw]
      exact ⟨_, _, _, _, _, en₁, ho₁.trans ho,
        (rhs.seq (sz.seq (mv.seq guard.seq_halt))).weaken (by omega)⟩

-- Simulation lemma for guarded dynamic array stores (`GeneratorCmd.store`).
private theorem traceStore {k limit depth : ℕ} {x : List Bool} {t : RamTape}
    (i w : GeneratorVar) (s : GeneratorState) (a b u v : ℕ)
    (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output) :
    GeneratorTrace k x limit ((GeneratorCmd.store i w).code k depth) t a b u v
      ((GeneratorCmd.store i w).eval k depth x s) (40 * generatorUnit k x.length limit) := by
  let n := s.cells i.slot
  let z := s.cells w.slot
  let W := generatorWidth k x.length
  let cap := generatorCap k x.length limit
  have g := guard_index_exec (limit := limit) i a b u v env
  dsimp only at g
  by_cases hn : s.cells i.slot ≤ generatorWidth k x.length
  · simp only [decide_eq_false (not_lt.mpr hn), Bool.toNat_false] at g
    obtain ⟨t', env', ho', get⟩ := pair_exec (limit := limit) i w 0 (decide (W = n)).toNat 0 0 env
    have mv := Exec.emit (x := x) (addr := cap) (.mov 2 0) (t'.bank n z 1 z) trivial
    simp only [RamPrim.apply, bank_get0, bank_put2] at mv
    have ptr := stmtActivePtr_exec (x := x) (addr := cap) k t' n z n z
    let key := 4 * n + 2
    have mp := Exec.emit (x := x) (addr := cap) (.mov 0 3)
      (t'.bank 0 (generatorAddress k x.length key) n z) trivial
    simp only [RamPrim.apply, bank_get3, bank_put0] at mp
    have hi : key ≤ 4 * generatorScale k x.length limit + 2 := by unfold key n generatorScale; omega
    have hw := env.fits w.slot
    have wr := stmtStoreSlot_exec (x := x) (addr := cap) t' z (generatorAddress k x.length key)
      n z (by have := cell_cap hi; unfold cap z; omega)
    have h₁ := active_ptr_unit k x.length limit
    have h₂ := store_unit (limit := limit) hw
    simp only [GeneratorCmd.eval, ite_eq_left hn]
    exact ⟨_, _, _, _, _, env'.write key z hw, (writeSlotBits_output ..).trans (ho'.trans ho),
      (g.seq (get.seq (mv.seq (ptr.seq (mp.seq wr))))).weaken (by dsimp only [z]; omega)⟩
  · simp only [decide_eq_true (Nat.lt_of_not_ge hn), Bool.toNat_true] at g
    simp only [GeneratorCmd.eval, ite_eq_right hn]
    exact ⟨_, _, _, _, _, env, ho, g.seq_halt.weaken (by omega)⟩

private theorem set_exec {k limit : ℕ} {x : List Bool} (i n b u v : ℕ) (t : RamTape)
    (hi : i ≤ 4 * generatorScale k x.length limit + 2) (hw : n.size ≤ generatorWidth k x.length) :
    let p := generatorAddress k x.length i
    Exec x (generatorCap k x.length limit) (stmtGeneratorSet k i) (t.bank n b u v)
      ((writeSlotBits t p n.bits).bank 0 (p + 2 * n.size) u 1) false
      (generatorUnit k x.length limit) :=
  (stmtGeneratorSet_exec k i t n b u v hw (cell_cap hi)).weaken (access_unit hi)

-- Simulation lemma for Elias-gamma reads (`GeneratorCmd.readGamma`), including malformed input.
private theorem traceGamma {k limit depth : ℕ} {x : List Bool} {t : RamTape}
    (cursor target : GeneratorVar) (s : GeneratorState) (a b u v : ℕ)
    (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output) :
    GeneratorTrace k x limit ((GeneratorCmd.readGamma cursor target).code k depth) t a b u v
      ((GeneratorCmd.readGamma cursor target).eval k depth x s)
      (40 * generatorUnit k x.length limit) := by
  let cap := generatorCap k x.length limit
  let start := s.cells cursor.slot
  have rd := get_exec cursor.slot a b u v env (static_index k x.length limit cursor)
  have gam := stmtReadGamma_exec (x := x) (addr := cap) t start 1 0 0
  have base := linear_unit k x.length limit
  have hs : 1024 + x.length ≤ generatorScale k x.length limit := by unfold generatorScale; omega
  cases h : readGammaBits (x.drop start) with
  | none =>
    simp only [gammaReadResult, h] at gam
    have test : Exec x cap (.ifZero 3 .halt ((.emit (.mov 2 1) : Stmt).seq
          ((stmtGeneratorSet k cursor.slot).seq ((.emit (.mov 0 2) : Stmt).seq
            (stmtGeneratorSet k target.slot))))) (t.bank 0 0 0 0) (t.bank 0 0 0 0) true 7 := by
      apply Exec.branch (k := 1)
      simpa only [RamTest.holds, bank_get3, beq_self_eq_true, ↓reduceIte] using
        (Exec.halt (x := x) (addr := cap) (t.bank 0 0 0 0))
    change readGammaBits (x.drop (s.cells cursor.slot)) = none at h
    simp only [GeneratorCmd.eval, h]
    exact ⟨_, _, _, _, _, env, ho, (rd.seq (gam.seq test)).weaken (by omega)⟩
  | some pair =>
    rcases pair with ⟨n, tl⟩
    let pos := x.length - tl.length
    have hw := (gammaReadResult_bounds t x start).2
    simp only [gammaReadResult, h, bank_get1] at gam hw
    have hW := input_le_width k x.length
    have hp : pos.size ≤ generatorWidth k x.length :=
      (size_le_value pos).trans ((Nat.sub_le ..).trans hW)
    have mv := Exec.emit (x := x) (addr := cap) (.mov 2 1) (t.bank pos n 0 1) trivial
    simp only [RamPrim.apply, bank_get1, bank_put2] at mv
    have wr := set_exec (x := x) _ pos n n 1 t (static_index k x.length limit cursor) hp
    let t' := writeSlotBits t (generatorAddress k x.length cursor.slot) pos.bits
    have en' := env.write cursor.slot pos hp
    let z := generatorAddress k x.length cursor.slot + 2 * pos.size
    have mv' := Exec.emit (x := x) (addr := cap) (.mov 0 2) (t'.bank 0 z n 1) trivial
    simp only [RamPrim.apply, bank_get2, bank_put0] at mv'
    have wr' := set_exec (x := x) _ n z n 1 t' (static_index k x.length limit target) (hw.trans hW)
    have chain := mv.seq (wr.seq (mv'.seq wr'))
    have test := @Exec.branch x cap (.zero 3) .halt _ (t.bank pos n 0 1) _ false _ (by
      simpa [RamTest.holds] using chain)
    change readGammaBits (x.drop (s.cells cursor.slot)) = some (n, tl) at h
    simp only [GeneratorCmd.eval, h]
    exact ⟨_, _, _, _, _, en'.write target.slot n (hw.trans hW),
      (writeSlotBits_output ..).trans ((writeSlotBits_output ..).trans ho),
      (rd.seq (gam.seq test)).weaken (by omega)⟩

-- Inductive simulation of the counted while-loop against `generatorIter`.
private theorem loop_trace {k limit depth steps : ℕ} {x : List Bool} (body : GeneratorCmd)
    (hb : ∀ (s : GeneratorState) (t : RamTape) (a b u v : ℕ), GeneratorEnv k x.length s.cells t →
      t.output = s.output → GeneratorTrace k x limit (body.code k (depth + 1)) t a b u v
        (body.eval k (depth + 1) x s) steps) (hd : depth ≤ limit) (n : ℕ) (s : GeneratorState)
    (t : RamTape) (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output)
    (hn : s.cells (4 * depth + 1) = n) :
    let key := 4 * depth + 1
    let U := generatorUnit k x.length limit
    let get := stmtGeneratorGet k key
    let set := stmtGeneratorSet k key
    let loop := Stmt.whileNonZero 0 ((body.code k (depth + 1)).seq
      (get.seq (stmtDec.seq (set.seq get))))
    GeneratorTrace k x limit loop t n 1 0 0
      (generatorIter (body.eval k (depth + 1) x) key n s) (5 + n * (steps + 6 * U)) := by
  let key := 4 * depth + 1
  let U := generatorUnit k x.length limit
  let cap := generatorCap k x.length limit
  have hi : key ≤ 4 * generatorScale k x.length limit + 2 := by unfold key generatorScale; omega
  have hbase := linear_unit k x.length limit
  have hr : 1024 + generatorWidth k x.length ≤ generatorScale k x.length limit := by
    unfold generatorScale; omega
  induction n generalizing s t with
  | zero =>
    exact ⟨t, 0, 1, 0, 0, env, ho, (Exec.exitLoop (t := .zero 0) (on := false)
      (by simp [RamTest.holds])).weaken (by simp)⟩
  | succ n ih =>
    obtain ⟨t', a', b', u', v', en', ho', main⟩ := hb s t (n + 1) 1 0 0 env ho
    obtain ⟨stop, z, eq⟩ : ∃ stop z, body.eval k (depth + 1) x s = (stop, z) := ⟨_, _, rfl⟩
    rw [eq] at en' ho' main
    have hz : z.cells key = n + 1 := (eq ▸ generatorCmd_frame body k (depth + 1) depth x s
      (Nat.lt_succ_self _)).trans hn
    have test : (RamTest.zero 0).holds (t.bank (n + 1) 1 0 0) = false := by simp [RamTest.holds]
    cases stop with
    | true =>
      simp only [generatorIter, eq]
      exact ⟨t', _, _, _, _, en', ho', (Exec.stopLoop test main.seq_halt).weaken (by
        rw [Nat.succ_mul]; omega)⟩
    | false =>
      have rd := get_exec key a' b' u' v' en' hi
      change z.cells key = n + 1 at hz
      dsimp only at rd en' ho' main
      rw [hz] at rd
      have dec := stmtDec_exec (x := x) (addr := cap) t' (n + 1) 1 0 0
      simp only [Nat.add_sub_cancel] at dec
      have hfit := en'.fits key
      rw [hz] at hfit
      have hn' := (Nat.size_le_size (Nat.le_succ n)).trans hfit
      have set := set_exec (x := x) key n 1 0 0 t' hi hn'
      let t'' := writeSlotBits t' (generatorAddress k x.length key) n.bits
      let z' := z.put key n
      have en'' : GeneratorEnv k x.length z'.cells t'' := en'.write key n hn'
      have ho'' : t''.output = z'.output := (writeSlotBits_output ..).trans ho'
      have eq' : z'.cells key = n := by simp [z', GeneratorState.put]
      have rd' := get_exec key 0 (generatorAddress k x.length key + 2 * n.size) 0 1 en'' hi
      rw [eq'] at rd'
      have one := main.seq (rd.seq (dec.seq (set.seq rd')))
      obtain ⟨t₁, aa, bb, uu, vv, en₁, ho₁, rest⟩ := ih z' t'' en'' ho'' eq'
      simp only [generatorIter, eq]
      exact ⟨t₁, aa, bb, uu, vv, en₁, ho₁, (Exec.nextLoop test one rest).weaken (by
        rw [Nat.succ_mul n]; omega)⟩

-- Simulation lemma for guarded counted loops (`GeneratorCmd.times`).
private theorem traceCounted {k limit depth steps : ℕ} {x : List Bool} (i : GeneratorVar)
    (body : GeneratorCmd) (hb : ∀ (s : GeneratorState) (t : RamTape) (a b u v : ℕ),
      GeneratorEnv k x.length s.cells t → t.output = s.output →
        GeneratorTrace k x limit (body.code k (depth + 1)) t a b u v
          (body.eval k (depth + 1) x s) steps) (hd : depth ≤ limit) (s : GeneratorState)
    (t : RamTape) (a b u v : ℕ) (env : GeneratorEnv k x.length s.cells t)
    (ho : t.output = s.output) :
    let U := generatorUnit k x.length limit
    GeneratorTrace k x limit ((GeneratorCmd.times i body).code k depth) t a b u v
      ((GeneratorCmd.times i body).eval k depth x s)
      (40 * U + generatorWidth k x.length * (steps + 6 * U)) := by
  let n := s.cells i.slot
  let key := 4 * depth + 1
  let W := generatorWidth k x.length
  have hi : key ≤ 4 * generatorScale k x.length limit + 2 := by unfold key generatorScale; omega
  have g := guard_index_exec (limit := limit) i a b u v env
  dsimp only at g
  by_cases hn : s.cells i.slot ≤ generatorWidth k x.length
  · simp only [decide_eq_false (not_lt.mpr hn), Bool.toNat_false] at g
    have rd := get_exec i.slot 0 (decide (W = n)).toNat 0 0 env (static_index k x.length limit i)
    have set := set_exec (x := x) key n 1 0 0 t hi (env.fits _)
    let t' := writeSlotBits t (generatorAddress k x.length key) n.bits
    let z := s.put key n
    have en' : GeneratorEnv k x.length z.cells t' := env.write key n (env.fits _)
    have ho' : t'.output = z.output := (writeSlotBits_output ..).trans ho
    have keyval : z.cells key = n := by simp [z, GeneratorState.put]
    have rd' := get_exec key 0 (generatorAddress k x.length key + 2 * n.size) 0 1 en' hi
    rw [keyval] at rd'
    have loop := loop_trace body hb hd n z t' en' ho' keyval
    have hm := Nat.mul_le_mul_right (steps + 6 * generatorUnit k x.length limit) hn
    have hbase := linear_unit k x.length limit
    have hr : 1 ≤ generatorScale k x.length limit := by unfold generatorScale; omega
    simp only [GeneratorCmd.eval, ite_eq_left hn]
    exact trace_weaken (trace_prepend g (trace_prepend rd (trace_prepend set
      (trace_prepend rd' loop)))) (by dsimp only [n]; omega)
  · simp only [decide_eq_true (Nat.lt_of_not_ge hn), Bool.toNat_true] at g
    simp only [GeneratorCmd.eval, ite_eq_right hn]
    exact ⟨_, _, _, _, _, env, ho, g.seq_halt.weaken (by omega)⟩

/-- Base `64 * generatorUnit k X limit` raised to `c.rank` in the structural step bound for
`GeneratorCmd`. -/
@[expose] def generatorStepBase (k X limit : ℕ) : ℕ := 64 * generatorUnit k X limit

private theorem base_pow {n : ℕ} (k X limit : ℕ) (hn : 1 ≤ n) :
    generatorStepBase k X limit ≤ generatorStepBase k X limit ^ n := by
  have hb := linear_unit k X limit
  have hp : 1 ≤ generatorScale k X limit := by unfold generatorScale; omega
  simpa only [pow_one] using Nat.pow_le_pow_right (n := generatorStepBase k X limit)
    (by unfold generatorStepBase; omega) hn

-- Combine step bounds of two child commands (for `seq` and `branch`) into `B ^ (max i j + 1)`.
private theorem combine_ranks (k X limit i j : ℕ) (hi : 1 ≤ i) :
    let U := generatorUnit k X limit
    let B := generatorStepBase k X limit
    U + 6 + B ^ i + B ^ j ≤ B ^ (max i j + 1) := by
  let U := generatorUnit k X limit
  let B := generatorStepBase k X limit
  have hu := linear_unit k X limit
  have hr : 1024 ≤ generatorScale k X limit := by unfold generatorScale; omega
  have hb : 4 ≤ B := by unfold B generatorStepBase; omega
  have p := base_pow k X limit (hi.trans (le_max_left i j))
  have pi := Nat.pow_le_pow_right (n := B) (by omega) (le_max_left i j)
  have pj := Nat.pow_le_pow_right (n := B) (by omega) (le_max_right i j)
  have hm := Nat.mul_le_mul_left (B ^ max i j) hb
  change U + 6 + B ^ i + B ^ j ≤ B ^ (max i j + 1)
  rw [pow_succ]
  change 64 * U ≤ B ^ max i j at p
  unfold U at *
  omega

-- Absorb up to `generatorWidth k X` iterations of a rank-`r` loop body into `B ^ (r + 3)`.
private theorem loop_rank (k X limit r : ℕ) (hr : 1 ≤ r) :
    let U := generatorUnit k X limit
    let B := generatorStepBase k X limit
    40 * U + generatorWidth k X * (B ^ r + 6 * U) ≤ B ^ (r + 3) := by
  let U := generatorUnit k X limit
  let B := generatorStepBase k X limit
  let P := B ^ r
  have hl := linear_unit k X limit
  have hR : 1024 + generatorWidth k X ≤ generatorScale k X limit := by unfold generatorScale; omega
  have hu : 1 ≤ U := by unfold U; omega
  have hb : 8 ≤ B := by change 8 ≤ 64 * U; omega
  have hp : B ≤ P := base_pow k X limit hr
  have hw : generatorWidth k X ≤ B := by unfold B generatorStepBase; omega
  have h : B ^ r + 6 * U ≤ 2 * P := by change 64 * U ≤ P at hp; dsimp only [P] at *; omega
  have m := Nat.mul_le_mul hw h
  have h₂ : 40 * U ≤ P := by change 64 * U ≤ P at hp; omega
  change 40 * U + generatorWidth k X * (B ^ r + 6 * U) ≤ B ^ (r + 3)
  rw [pow_add]
  change _ ≤ P * B ^ 3
  have hb' : 1 + 2 * B ≤ B ^ 3 := by
    have m₁ := Nat.mul_le_mul_right B hb
    have m₂ := Nat.mul_le_mul_right (B * B) hb
    nlinarith only [hb, m₁, m₂]
  exact (Nat.add_le_add h₂ m).trans ((by ring : P + B * (2 * P) = P * (1 + 2 * B)) ▸
    Nat.mul_le_mul_left P hb')

/-- With a matching `GeneratorEnv` and output buffer, and `depth + c.staticLimit ≤ limit`,
`c.code k depth` simulates `c.eval k depth x s` in at most
`generatorStepBase k x.length limit ^ c.rank` physical steps under `generatorCap`. -/
theorem generatorCmd_exec {k limit : ℕ} {x : List Bool} (c : GeneratorCmd) (depth : ℕ)
    (s : GeneratorState) (t : RamTape) (a b u v : ℕ) (env : GeneratorEnv k x.length s.cells t)
    (ho : t.output = s.output) (hl : depth + c.staticLimit ≤ limit) :
    GeneratorTrace k x limit (c.code k depth) t a b u v (c.eval k depth x s)
      (generatorStepBase k x.length limit ^ c.rank) := by
  let B := generatorStepBase k x.length limit
  let U := generatorUnit k x.length limit
  have hbase := linear_unit k x.length limit
  have hR : 1024 + limit + generatorWidth k x.length ≤ generatorScale k x.length limit := by
    unfold generatorScale; omega
  have leaf : 40 * U ≤ B ^ 1 := by rw [pow_one]; change 40 * U ≤ 64 * U; omega
  induction c generalizing depth s t a b u v with
  | skip => exact ⟨_, _, _, _, _, env, ho, (Exec.skip _).weaken (Nat.zero_le _)⟩
  | halt =>
    refine ⟨_, _, _, _, _, env, ho, (Exec.halt _).weaken ?_⟩
    change 1 ≤ B ^ 1
    change 40 * generatorUnit k x.length limit ≤ B ^ 1 at leaf
    omega
  | assign i e =>
    change depth + e.literalBits ≤ limit at hl
    exact trace_weaken (traceAssign (limit := limit) i e s a b u v env ho (by omega)) leaf
  | store i w => exact trace_weaken (traceStore i w s a b u v env ho) leaf
  | readGamma cursor target => exact trace_weaken (traceGamma cursor target s a b u v env ho) leaf
  | constants ns =>
    obtain ⟨l, j, m, run⟩ := stmtEmitConstants_exec (x := x)
      (addr := generatorCap k x.length limit) ns t a b u v
    change depth + emitConstantsCost ns ≤ limit at hl
    refine ⟨t.send (ns.flatMap gammaEncode), l, j, m, v, ⟨env.nodup, env.fits, env.cell⟩,
      ?_, run.weaken ?_⟩
    · simp [GeneratorCmd.eval, GeneratorState.send, RamTape.send, ho]
    · change _ ≤ B ^ 1
      dsimp only [U] at leaf
      omega
  | write i =>
    have rd := get_exec i.slot a b u v env (static_index k x.length limit i)
    have emit := stmtWriteGamma_exec (x := x) (addr := generatorCap k x.length limit)
      t (s.cells i.slot) 1 0 0
    refine ⟨t.send (gammaEncode (s.cells i.slot)), 0, 1, 0, 0, ⟨env.nodup, env.fits, env.cell⟩,
      ?_, (rd.seq emit).weaken ?_⟩
    · simp [GeneratorCmd.eval, GeneratorState.send, RamTape.send, ho]
    · change _ ≤ B ^ 1
      have := env.fits i.slot
      have := size_succ_le (s.cells i.slot)
      dsimp only [U] at leaf
      omega
  | seq c₁ c₂ ih₁ ih₂ =>
    have bound := combine_ranks k x.length limit c₁.rank c₂.rank (rank_pos _)
    change depth + max c₁.staticLimit c₂.staticLimit ≤ limit at hl
    obtain ⟨t', a', b', u', v', en', ho', run⟩ := ih₁ depth s t a b u v env ho (by omega)
    obtain ⟨stop, z, eq⟩ : ∃ stop z, c₁.eval k depth x s = (stop, z) := ⟨_, _, rfl⟩
    rw [eq] at en' ho' run
    cases stop with
    | true =>
      simp only [GeneratorCmd.eval, eq]
      exact ⟨_, _, _, _, _, en', ho', run.seq_halt.weaken (le_trans (by omega) bound)⟩
    | false =>
      simp only [GeneratorCmd.eval, eq]
      exact trace_weaken (trace_prepend run (ih₂ depth z t' a' b' u' v' en' ho' (by omega)))
        (le_trans (by omega) bound)
  | branch test c₁ c₂ ih₁ ih₂ =>
    have bound := combine_ranks k x.length limit c₁.rank c₂.rank (rank_pos _)
    change depth + max c₁.staticLimit c₂.staticLimit ≤ limit at hl
    have rd := get_exec test.slot a b u v env (static_index k x.length limit test)
    by_cases h : s.cells test.slot = 0
    · obtain ⟨z, l, j, m, n, he, hout, run⟩ := ih₂ depth s t (s.cells test.slot) 1 0 0 env ho
        (by omega)
      have br := @Exec.branch x (generatorCap k x.length limit) (.zero 0) (c₂.code k depth)
        (c₁.code k depth) (t.bank (s.cells test.slot) 1 0 0) _ _ _ (by simpa [RamTest.holds, h]
          using run)
      simp only [GeneratorCmd.eval, ite_eq_left h]
      exact ⟨z, l, j, m, n, he, hout, (rd.seq br).weaken (le_trans (by omega) bound)⟩
    · obtain ⟨z, l, j, m, n, he, hout, run⟩ := ih₁ depth s t (s.cells test.slot) 1 0 0 env ho
        (by omega)
      have br := @Exec.branch x (generatorCap k x.length limit) (.zero 0) (c₂.code k depth)
        (c₁.code k depth) (t.bank (s.cells test.slot) 1 0 0) _ _ _ (by simpa [RamTest.holds, h]
          using run)
      simp only [GeneratorCmd.eval, ite_eq_right h]
      exact ⟨z, l, j, m, n, he, hout, (rd.seq br).weaken (le_trans (by omega) bound)⟩
  | times i body ih =>
    change depth + (body.staticLimit + 1) ≤ limit at hl
    have sub := fun s t a b u v en ho ↦ ih (depth + 1) s t a b u v en ho (by omega)
    exact trace_weaken (traceCounted i body sub (by omega) s t a b u v env ho)
      (loop_rank k x.length limit body.rank (rank_pos _))

/-- Input-length-independent leading coefficient bounding `generatorStepBase k X limit` by
`generatorStepCoeff k limit * (X + 1) ^ 2`. -/
@[expose] def generatorStepCoeff (k limit : ℕ) : ℕ :=
  6400000 * (1025 + limit + k.size + 2 ^ (k.size + 8)) ^ 2

private theorem step_base_bound (k X limit : ℕ) :
    generatorStepBase k X limit ≤ generatorStepCoeff k limit * (X + 1) ^ 2 := by
  have hw := generatorWidth_bound k X
  let c := 1025 + limit + k.size + 2 ^ (k.size + 8)
  have hs : generatorScale k X limit ≤ c * (X + 1) := by
    unfold generatorScale c
    nlinarith only [hw, Nat.zero_le (limit * X), Nat.zero_le (k.size * X)]
  have h := Nat.mul_le_mul_left 6400000 (Nat.pow_le_pow_left hs 2)
  unfold generatorStepBase generatorUnit generatorStepCoeff
  rw [← Nat.mul_assoc, show 64 * 100000 = 6400000 by decide, Nat.mul_assoc 6400000]
  simpa only [c, mul_pow] using h

/-- All-zero initial `GeneratorState` with empty output buffer. -/
@[expose] def generatorInitial : GeneratorState := ⟨fun _ ↦ 0, []⟩

/-- Uniform pre-bit-work polynomial coefficient bounding both steps and heap addresses of `c`. -/
@[expose] def GeneratorCmd.clockK (c : GeneratorCmd) (k : ℕ) : ℕ :=
  2 * generatorStepCoeff k c.staticLimit ^ c.rank

/-- Uniform pre-bit-work polynomial degree `2 * c.rank` for `c`. -/
@[expose] def GeneratorCmd.clockD (c : GeneratorCmd) : ℕ := 2 * c.rank

-- Both the total step budget and heap cap are dominated by `c.clockK k * (X + 1) ^ c.clockD`.
private theorem clock_envelope (c : GeneratorCmd) (k X : ℕ) :
    let L := c.staticLimit
    let B := generatorStepBase k X L
    B ^ c.rank + 1 ≤ c.clockK k * (X + 1) ^ c.clockD ∧
      generatorCap k X L ≤ c.clockK k * (X + 1) ^ c.clockD := by
  let L := c.staticLimit
  let B := generatorStepBase k X L
  let A := generatorStepCoeff k L
  have h := Nat.pow_le_pow_left (step_base_bound k X L) c.rank
  rw [mul_pow, ← pow_mul] at h
  have hp := base_pow k X L (rank_pos c)
  have hB : 0 < B := by
    have := linear_unit k X L
    have hR : 0 < generatorScale k X L := by unfold generatorScale; omega
    unfold B generatorStepBase; omega
  have hcap : generatorCap k X L ≤ B := by
    unfold generatorCap B generatorStepBase generatorUnit; omega
  change B ^ c.rank ≤ A ^ c.rank * (X + 1) ^ c.clockD at h
  change B ≤ B ^ c.rank at hp
  change B ^ c.rank + 1 ≤ (2 * A ^ c.rank) * _ ∧ generatorCap k X L ≤ (2 * A ^ c.rank) * _
  rw [Nat.mul_assoc]
  omega

/-- Whole-command `Exec` trace from the all-zero bit-RAM state to a paid halt on an arbitrary
input bit string `x`, matching the exact output of `c.eval k 0 x generatorInitial`. -/
theorem compiledGenerator_exec (c : GeneratorCmd) (k : ℕ) (x : List Bool) :
    let L := c.staticLimit
    let result := c.eval k 0 x generatorInitial
    ∃ e : RamData, Exec x (generatorCap k x.length L) ((c.code k 0).seq .halt)
      ⟨fun _ ↦ 0, [], []⟩ e true (generatorStepBase k x.length L ^ c.rank + 1) ∧
      e.revOut = result.2.output := by
  let t : RamTape := ⟨[], []⟩
  obtain ⟨z, a, b, u, v, _, hout, r⟩ := generatorCmd_exec (k := k) (limit := c.staticLimit)
    (x := x) c 0 generatorInitial t 0 0 0 0 (GeneratorEnv.initial ..) rfl (by omega)
  have init : t.bank 0 0 0 0 = ⟨fun _ ↦ 0, [], []⟩ := bank_eta ⟨fun _ ↦ 0, [], []⟩
  rw [init] at r
  refine ⟨z.bank a b u v, ?_, hout⟩
  cases hs : (c.eval k 0 x generatorInitial).1 <;> rw [hs] at r
  · exact r.seq (.halt _)
  · exact r.seq_halt.weaken (Nat.le_succ _)

/-- Whole-machine bit-RAM simulation theorem: compiling `(c.code k 0).seq .halt` and running
`runBitRam` under the explicit polynomial bit-work clock returns the exact reversed output of
`c.eval k 0 x generatorInitial` on every input `x`. -/
theorem compiledGenerator_output (c : GeneratorCmd) (k : ℕ) (x : List Bool) :
    let p := compileStmt 0 ((c.code k 0).seq .halt)
    runBitRam p x (generatorClockCoeff p (c.clockK k) * (x.length + 1) ^ (5 * (c.clockD + 1))) =
      some (c.eval k 0 x generatorInitial).2.output.reverse := by
  obtain ⟨e, run, hout⟩ := compiledGenerator_exec c k x
  obtain ⟨hs, ha⟩ := clock_envelope c k x.length
  rw [← hout]
  exact generatorCompiled_exact (c.clockK k) c.clockD run hs ha

/-- Uniform polynomial-time bit-RAM generator for the swap-sampler reduction at locality bound `k`.
Totality holds across all bit strings, including malformed inputs. -/
@[expose] def swapGeneratorPolyTime (k : ℕ) : PolyTime where
  prog := compileStmt 0 (swapGeneratorStmt k)
  C := generatorClockCoeff (compileStmt 0 (swapGeneratorStmt k))
    ((GeneratorCmd.generator k).clockK k)
  d := 5 * ((GeneratorCmd.generator k).clockD + 1)
  C_pos := generatorClockCoeff_pos ..
  total x := ⟨_, compiledGenerator_output (GeneratorCmd.generator k) k x⟩

/-- Exact abstract-to-concrete simulation theorem for `swapGeneratorPolyTime k`: on every bit
string `x`, running the clocked bit-RAM program yields the reversed output of
`(GeneratorCmd.generator k).eval k 0 x generatorInitial`. -/
theorem swapGeneratorPolyTime_eval (k : ℕ) (x : List Bool) :
    runBitRam (swapGeneratorPolyTime k).prog x
      ((swapGeneratorPolyTime k).C * (x.length + 1) ^ (swapGeneratorPolyTime k).d) =
      some ((GeneratorCmd.generator k).eval k 0 x generatorInitial).2.output.reverse :=
  compiledGenerator_output (GeneratorCmd.generator k) k x

private theorem field_read_put (s : GeneratorState) (p n i : ℕ) :
    (s.put p n).cells i = if i = p then n else s.cells i := by
  by_cases h : i = p <;> simp [GeneratorState.put, Function.update, h]

private theorem fits_input_length (k X : ℕ) : X.size ≤ generatorWidth k X :=
  (size_le_value X).trans (input_le_width ..)

private theorem fits_locality (k X : ℕ) : k.size ≤ generatorWidth k X := by
  have h := (Nat.lt_size_self k).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k.size ≤ k.size + 7 by omega))
  exact (size_le_value k).trans (h.trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

/-- Exact cursor-advance rule for `GeneratorCmd.readGamma` when the unread input suffix starts
with `gammaEncode n ++ tail`. -/
theorem eval_readGamma_code (k depth : ℕ) (x tail : List Bool) (s : GeneratorState)
    (cursor target : GeneratorVar) (n : ℕ)
    (h : x.drop (s.cells cursor.slot) = gammaEncode n ++ tail) :
    (GeneratorCmd.readGamma cursor target).eval k depth x s = (false,
      (s.put cursor.slot (s.cells cursor.slot + (gammaEncode n).length)).put target.slot n) := by
  have hl := congrArg List.length h
  simp only [List.length_drop, List.length_append] at hl
  have := (gammaEncode_length n).1
  simp [GeneratorCmd.eval, h, readGammaBits_append, show x.length - tail.length =
    s.cells cursor.slot + (gammaEncode n).length by omega]

/-- Post-header state invariant established by `GeneratorCmd.readHeader k` before the first row
is scanned: records input length, locality, parsed `(n, M)`, row-0 cursor `start`, zeroed
pass-1 accumulators, small constants, and empty output. -/
structure HeaderReady (k n m start X : ℕ) (s : GeneratorState) : Prop where
  /-- Input tape length stored in `X`. -/
  inputLength : s.cells GeneratorVar.X.slot = X
  /-- Family locality bound stored in `locality`. -/
  locality : s.cells GeneratorVar.locality.slot = k
  /-- Ambient qubit count `n` parsed from the first header codeword. -/
  wireBound : s.cells GeneratorVar.n.slot = n
  /-- Occurrence count `m` parsed from the second header codeword. -/
  occurrences : s.cells GeneratorVar.M.slot = m
  /-- Tape cursor positioned immediately after the header at `start`. -/
  cursor : s.cells GeneratorVar.pos.slot = start
  /-- Saved starting offset `rowStart` for Pass 2. -/
  rowStart : s.cells GeneratorVar.rowStart.slot = start
  /-- Scalar-identity flag initialized to `0`. -/
  certain : s.cells GeneratorVar.certain.slot = 0
  /-- Retained nonempty-row counter `J` initialized to `0`. -/
  nonempty : s.cells GeneratorVar.J.slot = 0
  /-- Distinct active-wire counter `a` initialized to `0`. -/
  active : s.cells GeneratorVar.a.slot = 0
  /-- Constant slot `one = 1`. -/
  one : s.cells GeneratorVar.one.slot = 1
  /-- Constant slot `two = 2`. -/
  two : s.cells GeneratorVar.two.slot = 2
  /-- Constant slot `eight = 8`. -/
  eight : s.cells GeneratorVar.eight.slot = 8
  /-- Constant slot `sixteen = 16`. -/
  sixteen : s.cells GeneratorVar.sixteen.slot = 16
  /-- Output buffer is still empty after reading the header. -/
  output : s.output = []

private def initValues (k X : ℕ) (s : GeneratorState) : GeneratorState :=
  let s := (s.put GeneratorVar.X.slot X).put GeneratorVar.locality.slot k
  let s := (s.put GeneratorVar.one.slot 1).put GeneratorVar.two.slot 2
  let s := (s.put GeneratorVar.eight.slot 8).put GeneratorVar.sixteen.slot 16
  s.put GeneratorVar.pos.slot 0

private theorem fits_tiny {n : ℕ} (h : n ≤ 128) (k X : ℕ) : n.size ≤ generatorWidth k X :=
  (size_le_value n).trans (h.trans (width_large ..))

private theorem eval_setup (k depth : ℕ) (x : List Bool) (s : GeneratorState) :
    (GeneratorCmd.setup k).eval k depth x s = (false, initValues k x.length s) := by
  have hw (n : ℕ) (h : n ≤ 128) := fits_tiny h k x.length
  simp only [GeneratorCmd.setup, GeneratorCmd.block, List.foldr_cons, List.foldr_nil,
    GeneratorCmd.put, GeneratorCmd.eval, GeneratorExpr.value, ite_eq_left (fits_input_length ..),
    ite_eq_left (fits_locality ..), ite_eq_left (hw 1 (by decide)), ite_eq_left (hw 2 (by decide)),
    ite_eq_left (hw 8 (by decide)), ite_eq_left (hw 16 (by decide)), ite_eq_left (hw 0 (by decide)),
    initValues]

private theorem eval_seq_next {k depth : ℕ} {x : List Bool} {c : GeneratorCmd}
    {s z : GeneratorState} (h : c.eval k depth x s = (false, z)) (next : GeneratorCmd) :
    (c.seq next).eval k depth x s = next.eval k depth x z := by rw [GeneratorCmd.eval, h]

private theorem eval_requireLE {k depth : ℕ} {x : List Bool} (lo hi : GeneratorVar)
    (s : GeneratorState) (h : s.cells lo.slot ≤ s.cells hi.slot) :
    (GeneratorCmd.requireLE lo hi).eval k depth x s = (false, s.put GeneratorVar.flag.slot 0) := by
  have h₀ := fits_tiny (n := 0) (by decide) k x.length
  simp only [GeneratorCmd.requireLE, GeneratorCmd.binary, GeneratorCmd.eval, GeneratorExpr.value,
    GeneratorBinary.value, decide_eq_false (not_lt.mpr h), Bool.toNat_false, ite_eq_left h₀,
    field_read_put, ↓reduceIte]

private theorem setupLength (k X : ℕ) (s : GeneratorState) :
    (initValues k X s).cells GeneratorVar.X.slot = X := rfl

private theorem retainedLength (s : GeneratorState) (p n q m : ℕ) :
    ((((s.put GeneratorVar.pos.slot p).put GeneratorVar.n.slot n).put GeneratorVar.pos.slot q).put
      GeneratorVar.M.slot m).cells GeneratorVar.X.slot = s.cells GeneratorVar.X.slot := rfl

private def afterStart (s : GeneratorState) (start : ℕ) : GeneratorState :=
  let s := (s.put GeneratorVar.flag.slot 0).put GeneratorVar.rowStart.slot start
  ((s.put GeneratorVar.certain.slot 0).put GeneratorVar.J.slot 0).put GeneratorVar.a.slot 0

private theorem eval_startRows (k depth : ℕ) (x : List Bool) (s : GeneratorState) (start : ℕ)
    (h : s.cells GeneratorVar.M.slot ≤ s.cells GeneratorVar.X.slot)
    (hp : s.cells GeneratorVar.pos.slot = start) (hw : start.size ≤ generatorWidth k x.length) :
    GeneratorCmd.startRows.eval k depth x s = (false, afterStart s start) := by
  let rest := GeneratorCmd.block [GeneratorCmd.copy .rowStart .pos, .put .certain 0, .put .J 0,
    .put .a 0]
  change ((GeneratorCmd.requireLE .M .X).seq rest).eval k depth x s = _
  rw [eval_seq_next (eval_requireLE .M .X s h)]
  have get : (s.put GeneratorVar.flag.slot 0).cells GeneratorVar.pos.slot = start := hp
  simp only [rest, GeneratorCmd.block, List.foldr_cons, List.foldr_nil, GeneratorCmd.copy,
    GeneratorCmd.put, GeneratorCmd.eval, GeneratorExpr.value, get, ite_eq_left hw,
    ite_eq_left (fits_tiny (n := 0) (by decide) k _), afterStart]

private def headerValues (k n m start X : ℕ) : GeneratorState :=
  let s := initValues k X generatorInitial
  let s := (s.put GeneratorVar.pos.slot (gammaEncode n).length).put GeneratorVar.n.slot n
  let s := (s.put GeneratorVar.pos.slot start).put GeneratorVar.M.slot m
  afterStart s start

private theorem headerValues_ready (k n m start X : ℕ) :
    HeaderReady k n m start X (headerValues k n m start X) := by
  constructor <;> rfl

/-- Evaluation lemma for `GeneratorCmd.readHeader k`: on any `gammaEncode n ++ gammaEncode m ++
rows` tape with `m ≤ x.length`, the header succeeds and establishes `HeaderReady`. -/
theorem eval_generatorHeader (k depth n m : ℕ) (rows : List Bool) :
    let x := gammaEncode n ++ gammaEncode m ++ rows
    let start := (gammaEncode n).length + (gammaEncode m).length
    m ≤ x.length → ∃ s, (GeneratorCmd.readHeader k).eval k depth x generatorInitial = (false, s) ∧
      HeaderReady k n m start x.length s := by
  intro x start hm
  let s₀ := initValues k x.length generatorInitial
  let s₁ := (s₀.put GeneratorVar.pos.slot (gammaEncode n).length).put GeneratorVar.n.slot n
  let s₂ := (s₁.put GeneratorVar.pos.slot start).put GeneratorVar.M.slot m
  have rn : (GeneratorCmd.readGamma .pos .n).eval k depth x s₀ = (false, s₁) := by
    have h := eval_readGamma_code k depth x (gammaEncode m ++ rows) s₀ .pos .n n
      (by change x.drop 0 = _; simp [x, List.append_assoc])
    simpa only [show s₀.cells GeneratorVar.pos.slot = 0 by rfl, Nat.zero_add] using h
  have rm := eval_readGamma_code k depth x rows s₁ .pos .M m (by
    change x.drop (gammaEncode n).length = _
    simp [x, List.append_assoc])
  change (GeneratorCmd.readGamma .pos .M).eval k depth x s₁ = (false, s₂) at rm
  have hstart : start.size ≤ generatorWidth k x.length := (size_le_value _).trans
    ((show start ≤ x.length by simp [start, x]).trans (input_le_width ..))
  have getM : s₂.cells GeneratorVar.M.slot = m := rfl
  have getX : s₂.cells GeneratorVar.X.slot = x.length :=
    (retainedLength s₀ _ _ _ _).trans (setupLength k x.length generatorInitial)
  have finish := eval_startRows k depth x s₂ start (by simpa only [getM, getX] using hm) rfl hstart
  refine ⟨headerValues k n m start x.length, ?_, headerValues_ready k n m start x.length⟩
  calc
    _ = _ := eval_seq_next (eval_setup k depth x generatorInitial)
      ((GeneratorCmd.readGamma .pos .n).seq ((GeneratorCmd.readGamma .pos .M).seq .startRows))
    _ = _ := eval_seq_next rn ((GeneratorCmd.readGamma .pos .M).seq .startRows)
    _ = _ := eval_seq_next rm .startRows
    _ = _ := finish

private def afterBit (s : GeneratorState) (p acc : ℕ) (b : Bool) : GeneratorState :=
  let s := (s.put GeneratorVar.bit.slot b.toNat).put GeneratorVar.flag.slot 1
  let s := (s.put GeneratorVar.packed.slot (2 * acc)).put GeneratorVar.packed.slot
    (2 * acc + b.toNat)
  s.put GeneratorVar.pos.slot (p + 1)

private theorem eval_wordBit (k depth : ℕ) (x : List Bool) (s : GeneratorState)
    (p acc : ℕ) (b : Bool) (hp : s.cells GeneratorVar.pos.slot = p)
    (ha : s.cells GeneratorVar.packed.slot = acc) (ht : s.cells GeneratorVar.two.slot = 2)
    (bit : inputTrit x p = b.toNat) (fit : (2 * acc + b.toNat).size ≤ generatorWidth k x.length)
    (endPos : p < x.length) : GeneratorCmd.readWordBit.eval k depth x s =
      (false, afterBit s p acc b) := by
  have hz : (2 * acc).size ≤ generatorWidth k x.length :=
    (Nat.size_le_size (Nat.le_add_right ..)).trans fit
  have hi := (size_le_value (p + 1)).trans ((show p + 1 ≤ x.length by omega).trans
    (input_le_width k x.length))
  have hb : b.toNat < 2 := by cases b <;> decide
  have hs := fits_tiny (n := b.toNat) (by omega) k x.length
  have h₁ := fits_tiny (n := 1) (by decide) k x.length
  simp +decide only [GeneratorCmd.readWordBit, GeneratorCmd.block,
    List.foldr_cons, List.foldr_nil, GeneratorCmd.unary, GeneratorCmd.binary, GeneratorCmd.inc,
    GeneratorCmd.eval, GeneratorExpr.value, GeneratorUnary.value, GeneratorBinary.value,
    field_read_put, hp, ha, ht, bit, hs, h₁, hb, hi, hz, fit, ↓reduceIte, decide_true,
    Bool.toNat_true, afterBit]

/-- Complete write set of the literal-bit reading loop inside `GeneratorCmd.readWord` at lexical
depth `depth`, including its private countdown cell `4 * depth + 1`. -/
@[expose] def wordScratch (depth : ℕ) : List ℕ := [GeneratorVar.pos.slot, GeneratorVar.bit.slot,
  GeneratorVar.flag.slot, GeneratorVar.packed.slot, 4 * depth + 1]

private theorem bit_next {x tl : List Bool} {p : ℕ} {b : Bool} (h : x.drop p = b :: tl) :
    p < x.length ∧ inputTrit x p = b.toNat ∧ x.drop (p + 1) = tl := by
  have he : x[p]? = some b := by rw [← List.head?_drop, h]; rfl
  refine ⟨(List.getElem?_eq_some_iff.mp he).choose, ?_, ?_⟩
  · cases b <;> simp [inputTrit, he]
  · rw [List.drop_add_one_eq_tail_drop, h]; rfl

private theorem append_bit_nat (b : Bool) (a : ℕ) : Nat.bit b a = 2 * a + b.toNat := by
  cases b <;> simp [Nat.bit]

private theorem bit_size_le_succ (b : Bool) (a : ℕ) : (Nat.bit b a).size ≤ a.size + 1 := by
  by_cases h : Nat.bit b a = 0
  · simp [h]
  · rw [Nat.size_bit h]

-- Iterate `readWordBit` across `bs`, accumulating `appendBits acc bs` and framing `wordScratch`.
private theorem word_iteration (k depth : ℕ) (x tail bs : List Bool) (p acc : ℕ)
    (s : GeneratorState) (hp : s.cells GeneratorVar.pos.slot = p)
    (ha : s.cells GeneratorVar.packed.slot = acc) (ht : s.cells GeneratorVar.two.slot = 2)
    (hx : x.drop p = bs ++ tail) (hc : acc.size + bs.length ≤ generatorWidth k x.length) :
    ∃ z, generatorIter (GeneratorCmd.readWordBit.eval k (depth + 1) x) (4 * depth + 1) bs.length s =
      (false, z) ∧ z.cells GeneratorVar.pos.slot = p + bs.length ∧
      z.cells GeneratorVar.packed.slot = appendBits acc bs ∧ z.output = s.output ∧
      ∀ i, i ∉ wordScratch depth → z.cells i = s.cells i := by
  induction bs generalizing p acc s with
  | nil => exact ⟨s, rfl, hp, ha, rfl, fun _ _ ↦ rfl⟩
  | cons b bs ih =>
    let next := Nat.bit b acc
    let key := 4 * depth + 1
    let s' := (afterBit s p acc b).put key bs.length
    obtain ⟨hl, bit, tailEq⟩ := bit_next hx
    have bound := bit_size_le_succ b acc
    simp only [List.length_cons] at hc
    have he := eval_wordBit k (depth + 1) x s p acc b hp ha ht bit
      (by rw [← append_bit_nat]; omega) hl
    have notKey (v : GeneratorVar) : v.slot ≠ key := (scalar_ne_counter v depth).symm
    have getP : s'.cells GeneratorVar.pos.slot = p + 1 := by
      simp +decide [s', field_read_put, notKey, afterBit]
    have getA : s'.cells GeneratorVar.packed.slot = next := by
      simp +decide [s', field_read_put, notKey, afterBit, next, append_bit_nat]
    have getT : s'.cells GeneratorVar.two.slot = 2 := by
      simp +decide [s', field_read_put, notKey, afterBit, ht]
    obtain ⟨z, run, endP, endA, out, keep⟩ := ih (p + 1) next s' getP getA getT tailEq (by
      unfold next; omega)
    refine ⟨z, ?_, by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using endP,
      endA, out, fun i h ↦ (keep i h).trans ?_⟩
    · simpa only [generatorIter, List.length_cons, he] using run
    · simp only [wordScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp [s', afterBit, field_read_put, key, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

private theorem appendBits_one (bs : List Bool) : appendBits 1 bs = packedWord bs := by
  have hf : (fun a b ↦ Nat.bit b a) = (fun (a : ℕ) (b : Bool) ↦ 2 * a + if b then 1 else 0) := by
    funext a b; cases b <;> rfl
  simp only [appendBits, packedWord, hf]

/-- Evaluation lemma for `GeneratorCmd.readWord`: consumes `gammaEncode word.length ++ word`,
sets `packed = packedWord word`, preserves the output buffer, and leaves every cell outside
`wordLen.slot :: wordScratch depth` unchanged. -/
theorem eval_generatorWord (k depth : ℕ) (x tail word : List Bool) (s : GeneratorState)
    (p : ℕ) (hp : s.cells GeneratorVar.pos.slot = p) (hX : s.cells GeneratorVar.X.slot = x.length)
    (h₂ : s.cells GeneratorVar.two.slot = 2)
    (hx : x.drop p = gammaEncode word.length ++ word ++ tail) : ∃ z,
    GeneratorCmd.readWord.eval k depth x s = (false, z) ∧
      z.cells GeneratorVar.pos.slot = p + (gammaEncode word.length).length + word.length ∧
      z.cells GeneratorVar.packed.slot = packedWord word ∧ z.output = s.output ∧
      ∀ i, i ∉ GeneratorVar.wordLen.slot :: wordScratch depth → z.cells i = s.cells i := by
  let q := p + (gammaEncode word.length).length
  let s₁ := (s.put GeneratorVar.pos.slot q).put GeneratorVar.wordLen.slot word.length
  have read : (GeneratorCmd.readGamma .pos .wordLen).eval k depth x s = (false, s₁) := by
    have r := eval_readGamma_code k depth x (word ++ tail) s .pos .wordLen word.length
      (by rw [hp, hx, List.append_assoc])
    simpa only [hp] using r
  have suffix : x.drop q = word ++ tail := by
    rw [show q = p + (gammaEncode word.length).length from rfl, ← List.drop_drop, hx,
      List.append_assoc, List.drop_left]
  have wl := congrArg List.length suffix
  simp only [List.length_drop, List.length_append] at wl
  have hw : word.length ≤ x.length := by omega
  have ok := eval_requireLE (k := k) (depth := depth) (x := x) .wordLen .X s₁ (by
    change word.length ≤ s.cells GeneratorVar.X.slot; omega)
  let s₂ := s₁.put GeneratorVar.flag.slot 0
  let s₃ := s₂.put GeneratorVar.packed.slot 1
  have pack : (GeneratorCmd.put .packed 1).eval k depth x s₂ = (false, s₃) := by
    simp only [GeneratorCmd.put, GeneratorCmd.eval, GeneratorExpr.value,
      ite_eq_left (fits_tiny (n := 1) (by decide) k _), s₃]
  let key := 4 * depth + 1
  let s₄ := s₃.put key word.length
  have notKey (v : GeneratorVar) : v.slot ≠ key := (scalar_ne_counter v depth).symm
  have readP : s₄.cells GeneratorVar.pos.slot = q := by
    simp +decide [s₄, s₃, s₂, s₁, field_read_put, notKey]
  have readA : s₄.cells GeneratorVar.packed.slot = 1 := by
    simp +decide [s₄, s₃, field_read_put, notKey]
  have readT : s₄.cells GeneratorVar.two.slot = 2 := by
    simp +decide [s₄, s₃, s₂, s₁, field_read_put, notKey, h₂]
  have hW : x.length + 1 ≤ generatorWidth k x.length := (Nat.lt_size_self _).trans_le
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  obtain ⟨z, loop, endP, endA, out, keep⟩ := word_iteration k depth x tail word q 1 s₄ readP readA
    readT suffix (by simp only [Nat.size_one]; omega)
  have times : (GeneratorCmd.times .wordLen .readWordBit).eval k depth x s₃ = (false, z) := by
    simp only [GeneratorCmd.eval, show s₃.cells GeneratorVar.wordLen.slot = word.length by rfl,
      ite_eq_left (hw.trans (Nat.le_of_succ_le hW))]
    exact loop
  refine ⟨z, ?_, endP, endA.trans (appendBits_one word), out, fun i h ↦ ?_⟩
  · change ((GeneratorCmd.readGamma .pos .wordLen).seq _).eval k depth x s = _
    rw [eval_seq_next read]
    exact (eval_seq_next ok _).trans ((eval_seq_next pack _).trans
      ((eval_seq_next times _).trans rfl))
  · have hh : i ≠ GeneratorVar.wordLen.slot ∧ i ∉ wordScratch depth := by
      simpa only [List.mem_cons, not_or] using h
    apply (keep i hh.2).trans
    simp only [wordScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hh
    simp [s₄, s₃, s₂, s₁, key, field_read_put, hh.1, hh.2.1, hh.2.2.2.1,
      hh.2.2.2.2.1, hh.2.2.2.2.2]

/-- Loop induction rule for `GeneratorCmd.times`: given an iteration-indexed invariant `inv`
preserved by updates to the private counter `4 * depth + 1` and advanced by `body`, establishes
`inv n z` after all `n` iterations complete normally. -/
theorem eval_times_invariant (k depth : ℕ) (x : List Bool) (bound : GeneratorVar)
    (body : GeneratorCmd) (n : ℕ) (s : GeneratorState) (inv : ℕ → GeneratorState → Prop)
    (hn : s.cells bound.slot = n) (hw : n ≤ generatorWidth k x.length) (start : inv 0 s)
    (frame : ∀ i st m, inv i st → inv i (st.put (4 * depth + 1) m))
    (step : ∀ i, i < n → ∀ st, inv i st → ∃ z, body.eval k (depth + 1) x st = (false, z) ∧
      inv (i + 1) z) : ∃ z, (GeneratorCmd.times bound body).eval k depth x s = (false, z) ∧
        inv n z := by
  let key := 4 * depth + 1
  have loop (left i : ℕ) (eq : i + left = n) (st : GeneratorState) (h : inv i st) : ∃ z,
      generatorIter (body.eval k (depth + 1) x) key left st = (false, z) ∧ inv n z := by
    induction left generalizing i st with
    | zero => exact ⟨st, rfl, eq ▸ h⟩
    | succ left ih =>
      obtain ⟨mid, ok, hmid⟩ := step i (by omega) st h
      obtain ⟨z, next, hz⟩ := ih (i + 1) (by omega) _ (frame _ mid left hmid)
      exact ⟨z, by simpa only [generatorIter, ok] using next, hz⟩
  simpa only [GeneratorCmd.eval, hn, ite_eq_left hw] using loop n 0 (Nat.zero_add _) _
    (frame 0 s n start)

/-- Evaluation lemma for `GeneratorCmd.powerTwo`: computes `2 ^ e` exactly in `dst` whenever
`e < generatorWidth k x.length`, framing the output buffer and all cells other than `dst.slot`
and the private counter `4 * depth + 1`. -/
theorem eval_generatorPowerTwo (k depth : ℕ) (x : List Bool) (dst exponent : GeneratorVar)
    (s : GeneratorState) (e : ℕ) (hne : exponent.slot ≠ dst.slot) (he : s.cells exponent.slot = e)
    (hw : e < generatorWidth k x.length) : ∃ z,
    (GeneratorCmd.powerTwo dst exponent).eval k depth x s = (false, z) ∧
      z.cells dst.slot = 2 ^ e ∧ z.output = s.output ∧
      ∀ p, p ≠ dst.slot → p ≠ 4 * depth + 1 → z.cells p = s.cells p := by
  let key := 4 * depth + 1
  let inv := fun i (z : GeneratorState) ↦ z.cells dst.slot = 2 ^ i ∧ z.output = s.output ∧
    ∀ p, p ≠ dst.slot → p ≠ key → z.cells p = s.cells p
  let init := s.put dst.slot 1
  have reset : (GeneratorCmd.put dst 1).eval k depth x s = (false, init) := by
    simp only [GeneratorCmd.put, GeneratorCmd.eval, GeneratorExpr.value,
      ite_eq_left (fits_tiny (n := 1) (by decide) k _), init]
  have get : init.cells exponent.slot = e := by simp [init, field_read_put, hne, he]
  have hi : inv 0 init := ⟨by simp [init, field_read_put], rfl,
    fun p h _ ↦ by simp [init, field_read_put, h]⟩
  have hnkey : dst.slot ≠ key := (scalar_ne_counter dst depth).symm
  have hidden (i : ℕ) (st : GeneratorState) (m : ℕ) (h : inv i st) : inv i (st.put key m) :=
    ⟨by simpa only [field_read_put, ite_eq_right hnkey] using h.1,
      h.2.1, fun p h₁ h₂ ↦ by simpa only [field_read_put, ite_eq_right h₂] using h.2.2 p h₁ h₂⟩
  have tick (i : ℕ) (lt : i < e) (st : GeneratorState) (h : inv i st) :
      ∃ z, (GeneratorCmd.unary dst .twice dst).eval k (depth + 1) x st = (false, z) ∧
        inv (i + 1) z := by
    have mul : 2 * st.cells dst.slot = 2 ^ (i + 1) := by rw [h.1, pow_succ, Nat.mul_comm]
    have size : (2 ^ (i + 1)).size ≤ generatorWidth k x.length := by rw [Nat.size_pow]; omega
    refine ⟨st.put dst.slot (2 ^ (i + 1)), ?_, by simp [field_read_put], h.2.1, ?_⟩
    · simp [GeneratorCmd.unary, GeneratorCmd.eval, GeneratorExpr.value, GeneratorUnary.value,
        mul, size]
    · intro p h₁ h₂
      simpa only [field_read_put, ite_eq_right h₁] using h.2.2 p h₁ h₂
  obtain ⟨z, r, hz⟩ := eval_times_invariant k depth x exponent (.unary dst .twice dst) e init
    inv get hw.le hi hidden tick
  exact ⟨z, (eval_seq_next reset _).trans r, hz⟩

/-- Loop induction rule for ascending ranges `GeneratorCmd.forRange`: latches the initial bound
`n`, exposes `index = i` to each body execution `0 ≤ i < n`, and finishes with `index = n` and
`inv n z`. -/
theorem eval_forRange_invariant (k depth : ℕ) (x : List Bool) (index bound : GeneratorVar)
    (body : GeneratorCmd) (n : ℕ) (s : GeneratorState) (inv : ℕ → GeneratorState → Prop)
    (hne : bound.slot ≠ index.slot) (hn : s.cells bound.slot = n)
    (hw : n ≤ generatorWidth k x.length) (start : inv 0 (s.put index.slot 0))
    (frame : ∀ i st m, inv i st → inv i (st.put (4 * depth + 1) m))
    (step : ∀ i, i < n → ∀ st, st.cells index.slot = i → inv i st → ∃ z,
      body.eval k (depth + 1) x st = (false, z) ∧ z.cells index.slot = i ∧
        inv (i + 1) (z.put index.slot (i + 1))) :
    ∃ z, (GeneratorCmd.forRange index bound body).eval k depth x s = (false, z) ∧
      z.cells index.slot = n ∧ inv n z := by
  let pred := fun i (st : GeneratorState) ↦ st.cells index.slot = i ∧ inv i st
  let init := s.put index.slot 0
  let key := 4 * depth + 1
  have reset : (GeneratorCmd.put index 0).eval k depth x s = (false, init) := by
    simp only [GeneratorCmd.put, GeneratorCmd.eval, GeneratorExpr.value,
      ite_eq_left (fits_tiny (n := 0) (by decide) k _), init]
  have get : init.cells bound.slot = n := by simp only [init, field_read_put, ite_eq_right hne, hn]
  have base : pred 0 init := ⟨by simp [init, field_read_put], start⟩
  have other : index.slot ≠ key := (scalar_ne_counter index depth).symm
  have hidden (i : ℕ) (st : GeneratorState) (m : ℕ) (h : pred i st) : pred i (st.put key m) :=
    ⟨by simpa only [field_read_put, ite_eq_right other] using h.1, frame i st m h.2⟩
  have tick (i : ℕ) (hi : i < n) (st : GeneratorState) (h : pred i st) :
      ∃ z, (body.seq (.inc index)).eval k (depth + 1) x st = (false, z) ∧ pred (i + 1) z := by
    obtain ⟨mid, ok, atIndex, done⟩ := step i hi st h.1 h.2
    have fit : (i + 1).size ≤ generatorWidth k x.length := (size_le_value _).trans (hi.trans_le hw)
    refine ⟨_, (eval_seq_next ok _).trans ?_, by simp [field_read_put], done⟩
    simp only [GeneratorCmd.inc, GeneratorCmd.unary, GeneratorCmd.eval, GeneratorExpr.value,
      GeneratorUnary.value, atIndex, ite_eq_left fit]
  obtain ⟨z, r, hz⟩ := eval_times_invariant k depth x bound (body.seq (.inc index)) n init pred
    get hw base hidden tick
  exact ⟨z, (eval_seq_next reset _).trans r, hz⟩

end CombinatorialSoundness.SwapSampler

end
