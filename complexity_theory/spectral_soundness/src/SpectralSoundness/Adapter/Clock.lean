/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Adapter.Stream

/-!
# A physical clock for tagged streams

The ordinary counted-loop compiler takes a structured statement as its body. Here the
statement runs the row command at depth one, then emits its raw suffix unless the command
halted. We specialize the countdown proof of `Generator.Runtime` to cell one: the command
frames this cell, and sending bits changes only the output. The numerical width guard
bounds the iteration count even when the header succeeds on malformed input.

* `taggedStream_clock_of_emit` turns a physical suffix trace into a single bit-RAM for all
  tapes. A polynomial in tape length bounds both the steps through the final halt and
  the addresses used, before the compiler converts those bounds to bit work.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Complexity.BitRAM

-- Only two fixed cells, M and the depth-zero counter, are accessed by the wrapper.
private theorem unit_linear (k X limit : ℕ) :
    1024 * generatorScale k X limit ≤ generatorUnit k X limit := by
  have hp : 0 < generatorScale k X limit := by unfold generatorScale; omega
  exact Nat.mul_le_mul (by decide) (by rw [sq]; exact Nat.le_mul_of_pos_right _ hp)

private theorem access_budget (k X limit i : ℕ) (hi : i ≤ 256) :
    generatorAddress k X i + 2 * generatorWidth k X < generatorCap k X limit ∧
      generatorAccessCost k X i ≤ generatorUnit k X limit := by
  constructor
  · have hr : 1024 ≤ generatorScale k X limit := by unfold generatorScale; omega
    have hs := Nat.mul_le_mul_right (generatorScale k X limit) hr
    rw [← sq] at hs
    have ha := Nat.mul_le_mul_right (4 * generatorWidth k X) (show 64 + i ≤ 320 by omega)
    unfold generatorAddress generatorCap
    unfold generatorScale at *
    omega
  · apply le_trans _ (unit_linear ..)
    have hs := size_mul_bound (64 + i) (2 ^ (k.size + 9))
    rw [Nat.size_pow] at hs
    have := size_le_self (64 + i)
    have := size_le_self X
    unfold generatorAccessCost generatorScale
    omega

private theorem read_cell {k limit : ℕ} {x : List Bool} {s : GeneratorState} {t : RamTape}
    (i a b u v : ℕ) (env : GeneratorEnv k x.length s.cells t) (hi : i ≤ 256) :
    Exec x (generatorCap k x.length limit) (stmtGeneratorGet k i) (t.bank a b u v)
      (t.bank (s.cells i) 1 0 0) false (generatorUnit k x.length limit) := by
  obtain ⟨cap, cost⟩ := access_budget k x.length limit i hi
  exact (stmtGeneratorGet_exec k i t a b u v _ (env.cell i) (env.fits i) cap).weaken cost

-- Both initialization and decrement store the new count and reload it for the loop test.
private theorem latch_count {k limit : ℕ} {x : List Bool} {s : GeneratorState} {t : RamTape}
    (n : ℕ) (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output)
    (hn : n.size ≤ generatorWidth k x.length) :
    let U := generatorUnit k x.length limit
    let cap := generatorCap k x.length limit
    ∃ (t' : RamTape) (b : ℕ), GeneratorEnv k x.length (s.put 1 n).cells t' ∧
      t'.output = (s.put 1 n).output ∧
      Exec x cap (stmtGeneratorSet k 1) (t.bank n 1 0 0) (t'.bank 0 b 0 1) false U ∧
      Exec x cap (stmtGeneratorGet k 1) (t'.bank 0 b 0 1) (t'.bank n 1 0 0) false U := by
  obtain ⟨cap, cost⟩ := access_budget k x.length limit 1 (by decide)
  let t' := writeSlotBits t (generatorAddress k x.length 1) n.bits
  have env' : GeneratorEnv k x.length (s.put 1 n).cells t' := env.write 1 n hn
  refine ⟨t', _, env', (writeSlotBits_output ..).trans ho,
    (stmtGeneratorSet_exec k 1 t n 1 0 0 hn cap).weaken cost, ?_⟩
  simpa only [cell_put, ite_true] using
    read_cell (limit := limit) 1 0 (generatorAddress k x.length 1 + 2 * n.size) 0 1 env'
      (by decide)

-- The field's bit width fits by the environment, but its value must be checked at runtime.
private theorem guard_count {k limit : ℕ} {x : List Bool} {s : GeneratorState} {t : RamTape}
    (a b u v : ℕ) (env : GeneratorEnv k x.length s.cells t) :
    let W := generatorWidth k x.length
    let n := s.get .M
    Exec x (generatorCap k x.length limit) (stmtGuardIndex k .M) (t.bank a b u v)
      (t.bank (decide (W < n)).toNat (decide (W = n)).toNat 0 0) (decide (W < n))
      (3 * generatorUnit k x.length limit) := by
  have rd := read_cell (limit := limit) GeneratorVar.M.slot a b u v env (by decide)
  have mv := Exec.emit (x := x) (addr := generatorCap k x.length limit) (.mov 2 0)
    (t.bank (s.get .M) 1 0 0) trivial
  simp only [RamPrim.apply, bank_get0, bank_put2] at mv
  refine (rd.seq (mv.seq (stmtGuardWidth_exec k t _ _ _ _))).weaken ?_
  have hw : (s.get .M).size ≤ generatorWidth k x.length := env.fits _
  have := size_le_self x.length
  have := size_le_self (generatorWidth k x.length)
  have := unit_linear k x.length limit
  unfold generatorScale at this
  unfold rippleClock
  omega

private theorem step_frame (k : ℕ) (body : GeneratorCmd) (x : List Bool) (s : GeneratorState) :
    (taggedStep k body x s).2.cells 1 = s.cells 1 := by
  have h : (body.eval k 1 x s).2.cells 1 = s.cells 1 :=
    generatorCmd_frame body k 1 0 x s (by decide)
  unfold taggedStep
  split <;> rename_i z eq <;> rw [eq] at h <;> exact h

-- The width estimate bounds the common step base quadratically in input length.
private theorem base_bound (k X limit : ℕ) :
    generatorStepBase k X limit ≤ generatorStepCoeff k limit * (X + 1) ^ 2 := by
  let c := 1025 + limit + k.size + 2 ^ (k.size + 8)
  have hs : generatorScale k X limit ≤ c * (X + 1) := by
    have := generatorWidth_bound k X
    have := Nat.le_mul_of_pos_right (1024 + limit + k.size) (show 0 < X + 1 by omega)
    unfold c generatorScale
    rw [Nat.add_mul, show 1025 + limit + k.size = 1024 + limit + k.size + 1 by omega,
      Nat.succ_mul]
    omega
  have h := Nat.mul_le_mul_left 6400000 (Nat.pow_le_pow_left hs 2)
  unfold generatorStepBase generatorUnit generatorStepCoeff
  rw [← Nat.mul_assoc, show 64 * 100000 = 6400000 by decide, Nat.mul_assoc 6400000]
  simpa only [c, Nat.mul_pow] using h

-- One extra power covers the suffix and bookkeeping; a second pays for the count.
private theorem stream_power (B W i j : ℕ) (hb : 0 < B) (hw : W ≤ B) :
    B ^ i + B + W * (B ^ j + 2 * B) + 1 ≤ 6 * B ^ (max i j + 2) := by
  have hi := Nat.pow_le_pow_right hb (show i ≤ max i j + 2 by omega)
  have hj := Nat.pow_le_pow_right hb (show j ≤ max i j + 1 by omega)
  have hp : B ≤ B ^ (max i j + 1) := Nat.le_pow (by omega)
  have hq : B ≤ B ^ (max i j + 2) := Nat.le_pow (by omega)
  have hm := Nat.mul_le_mul hw (show B ^ j + 2 * B ≤ 3 * B ^ (max i j + 1) by omega)
  rw [Nat.mul_left_comm B, ← pow_succ', show max i j + 1 + 1 = max i j + 2 by rfl] at hm
  omega

private theorem stream_envelope (k X limit i j : ℕ) :
    let B := generatorStepBase k X limit
    let r := max i j + 2
    let budget := 6 * generatorStepCoeff k limit ^ r * (X + 1) ^ (2 * r)
    B ^ i + B + generatorWidth k X * (B ^ j + 2 * B) + 1 ≤ budget ∧
      generatorCap k X limit ≤ budget := by
  let B := generatorStepBase k X limit
  have large : 1024 + generatorWidth k X ≤ B := by
    have := unit_linear k X limit
    unfold generatorScale at this
    unfold B generatorStepBase
    omega
  have steps := stream_power B (generatorWidth k X) i j (by omega) (by omega)
  have cap : generatorCap k X limit ≤ B := by
    unfold generatorCap B generatorStepBase generatorUnit
    omega
  have h := Nat.pow_le_pow_left (base_bound k X limit) (max i j + 2)
  rw [Nat.mul_pow, ← Nat.pow_mul] at h
  dsimp only
  rw [Nat.mul_assoc 6]
  have upper := steps.trans (Nat.mul_le_mul_left 6 h)
  exact ⟨upper, le_trans (by omega) upper⟩

variable (emit : ℕ → Stmt)
  (emit_trace : ∀ {k limit : ℕ} {x : List Bool} (s : GeneratorState)
    (t : RamTape) (a b u v : ℕ), GeneratorEnv k x.length s.cells t → t.output = s.output →
      GeneratorTrace k x limit (emit k) t a b u v (false, s.send (taggedSuffix s))
        (64 * generatorUnit k x.length limit))

include emit_trace

-- A premature halt in the command skips the suffix, retaining just the output prefix.
private theorem step_trace {k limit : ℕ} {x : List Bool} (body : GeneratorCmd)
    (hl : 1 + body.staticLimit ≤ limit) (s : GeneratorState) (t : RamTape) (n : ℕ)
    (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output) :
    let B := generatorStepBase k x.length limit
    GeneratorTrace k x limit ((body.code k 1).seq (emit k)) t n 1 0 0
      (taggedStep k body x s) (B ^ body.rank + B) := by
  obtain ⟨t', a, b, u, v, en, out, run⟩ := generatorCmd_exec body 1 s t n 1 0 0 env ho hl
  cases eq : body.eval k 1 x s with
  | mk stop z =>
    rw [eq] at en out run
    cases stop with
    | true =>
      simp only [taggedStep, eq]
      exact ⟨_, _, _, _, _, en, out, run.seq_halt.weaken (Nat.le_add_right ..)⟩
    | false =>
      obtain ⟨_, _, _, _, _, en', out', send⟩ := emit_trace (limit := limit) z t' a b u v en out
      simp only [taggedStep, eq]
      exact ⟨_, _, _, _, _, en', out', run.seq send⟩

-- At the head of the loop, register zero and the private cell agree on the count.
private theorem countdown_trace {k limit : ℕ} {x : List Bool} (body : GeneratorCmd)
    (hl : 1 + body.staticLimit ≤ limit) (n : ℕ) (s : GeneratorState) (t : RamTape)
    (env : GeneratorEnv k x.length s.cells t) (ho : t.output = s.output) (hn : s.cells 1 = n) :
    let B := generatorStepBase k x.length limit
    let get := stmtGeneratorGet k 1
    let update := get.seq (stmtDec.seq ((stmtGeneratorSet k 1).seq get))
    let loop := Stmt.whileNonZero 0 (((body.code k 1).seq (emit k)).seq update)
    GeneratorTrace k x limit loop t n 1 0 0 (generatorIter (taggedStep k body x) 1 n s)
      (5 + n * (B ^ body.rank + 2 * B)) := by
  induction n generalizing s t with
  | zero =>
    exact ⟨t, 0, 1, 0, 0, env, ho, (Exec.exitLoop (t := .zero 0) (on := false)
      (by simp [RamTest.holds])).weaken (by simp)⟩
  | succ n ih =>
    obtain ⟨t', a, b, u, v, en, out, run⟩ := step_trace emit emit_trace body hl s t (n + 1) env ho
    have test : (RamTest.zero 0).holds (t.bank (n + 1) 1 0 0) = false := by simp [RamTest.holds]
    have hz := (step_frame k body x s).trans hn
    obtain ⟨stop, z, eq⟩ : ∃ stop z, taggedStep k body x s = (stop, z) := ⟨_, _, rfl⟩
    rw [eq] at en out run hz
    cases stop with
    | true =>
      simp only [generatorIter, eq]
      exact ⟨_, _, _, _, _, en, out, (Exec.stopLoop test run.seq_halt).weaken (by
        rw [Nat.succ_mul]; omega)⟩
    | false =>
      dsimp only at en out run hz
      have rd := read_cell (limit := limit) 1 a b u v en (by decide)
      have fit := en.fits 1
      rw [hz] at rd fit
      have dec := stmtDec_exec (x := x) (addr := generatorCap k x.length limit) t' (n + 1) 1 0 0
      rw [Nat.add_sub_cancel] at dec
      obtain ⟨t'', _, en', out', set, get⟩ := latch_count (limit := limit) n en out
        ((Nat.size_le_size (Nat.le_succ n)).trans fit)
      have one := run.seq (rd.seq (dec.seq (set.seq get)))
      obtain ⟨_, _, _, _, _, en₁, out₁, rest⟩ := ih (z.put 1 n) t'' en' out' (by simp [cell_put])
      simp only [generatorIter, eq]
      refine ⟨_, _, _, _, _, en₁, out₁, (Exec.nextLoop test one rest).weaken ?_⟩
      have := unit_linear k x.length limit
      unfold generatorScale at this
      rw [Nat.succ_mul n]
      unfold generatorStepBase
      omega

-- The accumulated prefix is final on a header failure or a rejected count. Only the
-- accepted branch initializes the latch; one extra step covers normal termination.
private theorem stream_exec (k limit : ℕ) (header body : GeneratorCmd)
    (hh : 0 + header.staticLimit ≤ limit) (hb : 1 + body.staticLimit ≤ limit)
    (x : List Bool) :
    let B := generatorStepBase k x.length limit
    let rows := stmtCountedGenerator k 0 .M ((body.code k 1).seq (emit k))
    ∃ e : RamData, Exec x (generatorCap k x.length limit) (((header.code k 0).seq rows).seq .halt)
      ⟨fun _ ↦ 0, [], []⟩ e true
      (B ^ header.rank + B + generatorWidth k x.length * (B ^ body.rank + 2 * B) + 1) ∧
      e.revOut.reverse = taggedStream k header body x := by
  let t : RamTape := ⟨[], []⟩
  obtain ⟨z, a, b, u, v, en, out, run⟩ := generatorCmd_exec (k := k) (x := x) header 0
    generatorInitial t 0 0 0 0 (GeneratorEnv.initial ..) rfl hh
  have init : t.bank 0 0 0 0 = ⟨fun _ ↦ 0, [], []⟩ := bank_eta ⟨fun _ ↦ 0, [], []⟩
  rw [init] at run
  obtain ⟨stop, s, eq⟩ : ∃ stop s, header.eval k 0 x generatorInitial = (stop, s) := ⟨_, _, rfl⟩
  rw [eq] at en out run
  dsimp only at en out run
  cases stop with
  | true =>
    simp only [taggedStream, eq]
    exact ⟨z.bank a b u v, run.seq_halt.seq_halt.weaken (by omega), congrArg List.reverse out⟩
  | false =>
    have g := guard_count (limit := limit) a b u v en
    dsimp only at g
    have overhead : 6 * generatorUnit k x.length limit + 5 ≤
        generatorStepBase k x.length limit := by
      have := unit_linear k x.length limit
      unfold generatorScale at this
      unfold generatorStepBase
      omega
    by_cases hw : s.get .M ≤ generatorWidth k x.length
    · simp only [decide_eq_false (not_lt.mpr hw), Bool.toNat_false] at g
      have rd := read_cell (limit := limit) GeneratorVar.M.slot 0
        (decide (generatorWidth k x.length = s.get .M)).toNat 0 0 en (by decide)
      obtain ⟨z', _, en', out', set, get⟩ := latch_count (limit := limit) (s.get .M) en out
        (en.fits _)
      obtain ⟨z'', i, j, l, m, _, hout, loop⟩ := countdown_trace emit emit_trace body hb
        (s.get .M) (s.put 1 (s.get .M)) z' en' out' (by simp [cell_put])
      have full := run.seq (g.seq (rd.seq (set.seq (get.seq loop))))
      let B := generatorStepBase k x.length limit
      have hm := Nat.mul_le_mul_right (B ^ body.rank + 2 * B) hw
      dsimp only [B] at hm
      simp only [taggedStream, eq, ite_eq_left hw]
      refine ⟨z''.bank i j l m, ?_, congrArg List.reverse hout⟩
      cases hstop : (generatorIter (taggedStep k body x) 1 (s.get .M)
        (s.put 1 (s.get .M))).1 <;> rw [hstop] at full
      · exact (full.seq (.halt _)).weaken (by omega)
      · exact full.seq_halt.weaken (by omega)
    · simp only [decide_eq_true (Nat.lt_of_not_ge hw), Bool.toNat_true] at g
      simp only [taggedStream, eq, ite_eq_right hw]
      exact ⟨z.bank 1 (decide (generatorWidth k x.length = s.get .M)).toNat 0 0,
        (run.seq g.seq_halt).seq_halt.weaken (by omega), congrArg List.reverse out⟩

/-- Compile a header and a bounded row loop using a verified raw suffix emitter.
The same program and clock return the exact forward stream on every tape, including
the prefix retained on a failed read or a rejected count. -/
theorem taggedStream_clock_of_emit (k : ℕ) (header body : GeneratorCmd) :
    ∃ S : PolyTime, ∀ x : List Bool,
      runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) =
        some (taggedStream k header body x) := by
  let limit := max header.staticLimit (1 + body.staticLimit)
  let r := max header.rank body.rank + 2
  let K := 6 * generatorStepCoeff k limit ^ r
  let D := 2 * r
  let rows := stmtCountedGenerator k 0 .M ((body.code k 1).seq (emit k))
  let p := compileStmt 0 (((header.code k 0).seq rows).seq .halt)
  have exact_run (x : List Bool) :
      runBitRam p x (generatorClockCoeff p K * (x.length + 1) ^ (5 * (D + 1))) =
        some (taggedStream k header body x) := by
    obtain ⟨e, run, out⟩ := stream_exec emit emit_trace k limit header body
      (by unfold limit; omega) (le_max_right ..) x
    obtain ⟨steps, addr⟩ := stream_envelope k x.length limit header.rank body.rank
    rw [← out]
    exact generatorCompiled_exact K D run steps addr
  exact ⟨⟨p, generatorClockCoeff p K, 5 * (D + 1), generatorClockCoeff_pos ..,
    fun x ↦ ⟨_, exact_run x⟩⟩, exact_run⟩

end SpectralSoundness.Generator

end
