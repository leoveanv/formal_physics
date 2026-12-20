/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Complexity.BitRAM.Macros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded commands over bit-RAM cells

A program fixes a width parameter `k` before seeing its input. On a tape of length `X`,
`generatorWidth k X` is linear in `X + 1`. A cell may hold that many **bits**; an array
index or iteration count may be at most that **number**. In particular, storing a large
binary number does not grant enough time to loop over all smaller numbers.

* `GeneratorEnv` relates the logical cells to disjoint slots above a scratch region.
  Cell indices modulo four separate scalar variables, loop counters and array entries.
  `GeneratorEnv.write` and `GeneratorEnv.scratch` keep those slots valid across updates.
* `GeneratorCmd.code` lowers expressions, guarded assignments, array operations, streams
  and counted loops to bit-RAM statements. A loop saves its count in a private cell,
  so changing the source variable in the body cannot extend the loop.
* `generatorCompiled_exact` transfers bounds on physical steps and heap addresses into a
  polynomial bit-work budget. The runtime proof supplies both bounds from command syntax.

Adapted from `combinatorial_soundness` version 0.1.0, `SwapSampler/Generator/Program.lean`.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Complexity.BitRAM

/-- Runtime bit-width capacity `2^(k.size + 7) * 2^X.size` reserved for each logical generator
cell on an input of length `X`. Scaling the address uses shifts; the base offset
is added separately. The dependence on `k` is a family constant. -/
@[expose] def generatorWidth (k X : ℕ) : ℕ := 2 ^ (k.size + 7) * 2 ^ X.size

/-- Heap base address of logical generator cell `i`, placed strictly above the arithmetic scratch
prefix (`0 .. generatorAddress k X 0 - 1`) and spaced by `4 * generatorWidth k X` bits. -/
@[expose] def generatorAddress (k X i : ℕ) : ℕ := (64 + i) * (4 * generatorWidth k X)

/-- Every runtime cell width `generatorWidth k X` is strictly positive. -/
theorem generatorWidth_pos (k X : ℕ) : 0 < generatorWidth k X := by
  unfold generatorWidth
  positivity

-- Rounding `n` up to `2 ^ n.size` increases `n + 1` by at most a factor of `2`.
private theorem pow_size_le_double (n : ℕ) : 2 ^ n.size ≤ 2 * (n + 1) := by
  by_cases h : n.size = 0
  · simp only [h, pow_zero]; omega
  · have hl := Nat.lt_size.mp (show n.size - 1 < n.size by omega)
    have he : n.size = (n.size - 1) + 1 := by omega
    calc
      2 ^ n.size = 2 ^ (n.size - 1) * 2 := by
        rw [← pow_succ]
        exact congrArg (2 ^ ·) he
      _ ≤ 2 * (n + 1) := by omega

/-- Linear upper bound on the runtime cell width in terms of the input length `X` (for fixed
width parameter `k`). -/
theorem generatorWidth_bound (k X : ℕ) : generatorWidth k X ≤ 2 ^ (k.size + 8) * (X + 1) := by
  calc
    _ ≤ 2 ^ (k.size + 7) * (2 * (X + 1)) := Nat.mul_le_mul_left _ (pow_size_le_double X)
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.pow_succ]

-- Straight-line `Exec` helper rewriting the output state of `primList ops`.
private theorem primBlock {x : List Bool} {addr : ℕ} {d e : RamData} (ops : List RamPrim)
    (ok : primAccess x addr d ops) (he : primResult x d ops = e) :
    Exec x addr (primList ops) d e false (4 * ops.length) := he ▸ primList_exec ops ok

/-- Multiply register `1` by `2 ^ (r0.size)` while zeroing register `0`, leaving registers `2`
and `3` and the entire tape untouched. -/
@[expose] def stmtScaleBySize : Stmt := .whileNonZero 0 (primList [.shr 0, .shl 1])

/-- Execution contract for `stmtScaleBySize`: multiplies `b` by `2 ^ a.size` in
`5 + 14 * a.size` physical steps. -/
theorem stmtScaleBySize_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtScaleBySize (t.bank a b u v) (t.bank 0 (b * 2 ^ a.size) u v) false
      (5 + 14 * a.size) := by
  induction a using Nat.binaryRec' generalizing b with
  | zero =>
    simpa [stmtScaleBySize, Stmt.whileNonZero] using (Exec.exitLoop (x := x) (addr := addr)
      (t := .zero 0) (on := false) (a := primList [.shr 0, .shl 1]) (d := t.bank 0 b u v)
      (by simp [RamTest.holds]))
  | bit bit a ha ih =>
    have hp := Nat.bit_ne_zero_iff.mpr ha
    have step : Exec x addr (primList [.shr 0, .shl 1]) (t.bank (Nat.bit bit a) b u v)
        (t.bank a (2 * b) u v) false 8 := by
      apply primBlock <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply,
        Nat.bit_div_two]
    have run := Exec.nextLoop (t := .zero 0) (on := false) (by simp [RamTest.holds, hp]) step
      (ih (2 * b))
    simpa [stmtScaleBySize, Stmt.whileNonZero, Nat.size_bit hp, Nat.pow_succ, Nat.mul_add,
      Nat.add_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.add_comm, Nat.add_assoc,
      Nat.add_left_comm] using run

/-- Compute the heap base address `generatorAddress k x.length i` of static logical cell `i`
into register `1`, independently of entry registers `0` and `1` and preserving `2` and `3`. -/
@[expose] def stmtGeneratorPtr (k i : ℕ) : Stmt := stmtMeasureInputLen.seq
  ((stmtLoadConst 1 ((64 + i) * 2 ^ (k.size + 9))).seq stmtScaleBySize)

/-- Execution contract for `stmtGeneratorPtr`: places `generatorAddress k x.length i` in
register `1` without touching the heap or registers `2` and `3`. -/
theorem stmtGeneratorPtr_exec {x : List Bool} {addr : ℕ} (k i : ℕ) (t : RamTape) (a b u v : ℕ) :
    let c := (64 + i) * 2 ^ (k.size + 9)
    Exec x addr (stmtGeneratorPtr k i) (t.bank a b u v) (t.bank 0 (generatorAddress k x.length i)
      u v) false (26 + 18 * x.length + 8 * c.size + 14 * x.length.size) := by
  let c := (64 + i) * 2 ^ (k.size + 9)
  have m := stmtMeasureInputLen_exec (x := x) (addr := addr) t a b u v
  have ld := stmtLoadConst_exec (x := x) (addr := addr) (t.bank x.length 1 u v) 1 c
  simp only [bank_put1] at ld
  have run := m.seq (ld.seq (stmtScaleBySize_exec t _ _ _ _))
  have he : c * 2 ^ x.length.size = generatorAddress k x.length i := by
    change (64 + i) * 2 ^ ((k.size + 7) + 2) * _ = _
    rw [Nat.pow_add]
    unfold generatorAddress generatorWidth
    ring
  rw [he] at run
  exact run.weaken (by dsimp only [c]; omega)

/-- Load the natural number stored in static logical cell `i` into register `0`. -/
@[expose] def stmtGeneratorGet (k i : ℕ) : Stmt := (stmtGeneratorPtr k i).seq stmtLoadSlot

/-- Store the natural number in register `0` into static logical cell `i`, carrying the value
across pointer calculation in register `3`. -/
@[expose] def stmtGeneratorSet (k i : ℕ) : Stmt := (.emit (.mov 3 0) : Stmt).seq
  ((stmtGeneratorPtr k i).seq ((.emit (.mov 0 3) : Stmt).seq stmtStoreSlot))

/-- Uniform physical step budget shared by `stmtGeneratorGet k i` and `stmtGeneratorSet k i` on
an input of length `X`. -/
@[expose] def generatorAccessCost (k X i : ℕ) : ℕ :=
  96 + 18 * X + 8 * ((64 + i) * 2 ^ (k.size + 9)).size + 14 * X.size +
    64 * generatorWidth k X

/-- Execution contract for `stmtGeneratorGet`: loads `value` from logical cell `i` into
register `0` within `generatorAccessCost k x.length i` steps without mutating the tape. -/
theorem stmtGeneratorGet_exec {x : List Bool} {addr : ℕ} (k i : ℕ) (t : RamTape)
    (a b u v value : ℕ) (hs : SlotAt t.heap (generatorAddress k x.length i) value.bits)
    (hw : value.size ≤ generatorWidth k x.length)
    (hc : generatorAddress k x.length i + 2 * generatorWidth k x.length < addr) :
    Exec x addr (stmtGeneratorGet k i) (t.bank a b u v) (t.bank value 1 0 0) false
      (generatorAccessCost k x.length i) := by
  have p := stmtGeneratorPtr_exec (x := x) (addr := addr) k i t a b u v
  have load := stmtLoadSlot_exec (x := x) (addr := addr) t value _ 0 u v hs (by omega)
  exact (p.seq load).weaken (by unfold generatorAccessCost; omega)

/-- `stmtGeneratorSet` writes `value.bits` into logical cell `i` in at most
`generatorAccessCost k x.length i` steps while preserving register `2`. -/
theorem stmtGeneratorSet_exec {x : List Bool} {addr : ℕ} (k i : ℕ) (t : RamTape)
    (value b u v : ℕ) (hw : value.size ≤ generatorWidth k x.length)
    (hc : generatorAddress k x.length i + 2 * generatorWidth k x.length < addr) :
    let p := generatorAddress k x.length i
    Exec x addr (stmtGeneratorSet k i) (t.bank value b u v)
      ((writeSlotBits t p value.bits).bank 0 (p + 2 * value.size) u 1) false
      (generatorAccessCost k x.length i) := by
  have save := Exec.emit (x := x) (addr := addr) (.mov 3 0) (t.bank value b u v) trivial
  have mov := Exec.emit (x := x) (addr := addr) (.mov 0 3)
    (t.bank 0 (generatorAddress k x.length i) u value) trivial
  simp only [RamPrim.apply, bank_get0, bank_put3] at save
  simp only [RamPrim.apply, bank_get3, bank_put0] at mov
  have ptr := stmtGeneratorPtr_exec (x := x) (addr := addr) k i t value b u value
  have wr := stmtStoreSlot_exec (x := x) (addr := addr) t value (generatorAddress k x.length i)
    u value (by omega)
  exact (save.seq (ptr.seq (mov.seq wr))).weaken (by unfold generatorAccessCost; omega)

/-- Heap representation invariant tying the logical cell map `values : ℕ → ℕ` to the sparse
bit-RAM heap `t`. Every cell `i` fits in `generatorWidth k X` bits and is encoded as a
self-delimited slot at `generatorAddress k X i`, so an all-zero heap represents the constant
zero table without requiring any finite bound on active indices. -/
structure GeneratorEnv (k X : ℕ) (values : ℕ → ℕ) (t : RamTape) : Prop where
  /-- The sparse heap list of set bit addresses contains no duplicates. -/
  nodup : t.heap.Nodup
  /-- Every logical cell value fits within the reserved `generatorWidth k X` bit width. -/
  fits (i : ℕ) : (values i).size ≤ generatorWidth k X
  /-- Each logical cell `i` is encoded at `generatorAddress k X i`. -/
  cell (i : ℕ) : SlotAt t.heap (generatorAddress k X i) (values i).bits

/-- The empty initial tape satisfies `GeneratorEnv` for the identically zero cell map. -/
theorem GeneratorEnv.initial (k X : ℕ) : GeneratorEnv k X (fun _ ↦ 0) ⟨[], []⟩ :=
  ⟨.nil, fun _ ↦ Nat.zero_le _, fun _ ↦ rfl⟩

-- Distinct logical cells occupy disjoint heap intervals because slots are spaced by `4 * W`.
private theorem generatorAddress_disjoint {i j : ℕ} (h : i < j) (k X : ℕ) :
    generatorAddress k X i + 2 * generatorWidth k X < generatorAddress k X j := by
  have hw := generatorWidth_pos k X
  have hl := Nat.mul_le_mul_right (4 * generatorWidth k X)
    (show (64 + i) + 1 ≤ 64 + j by omega)
  unfold generatorAddress
  rw [Nat.succ_mul] at hl
  omega

-- `SlotAt` depends only on heap cells within its own `[p, p + 2 * bs.length]` footprint.
private theorem slotAt_congr_range {xs ys : List ℕ} {p : ℕ} {bs : List Bool}
    (h : SlotAt xs p bs) (he : ∀ a, p ≤ a → a ≤ p + 2 * bs.length →
      memOfOnes ys a = memOfOnes xs a) : SlotAt ys p bs := by
  induction bs generalizing p with
  | nil => exact (he _ le_rfl le_rfl).trans h
  | cons b bs ih =>
    simp only [List.length_cons] at he
    exact ⟨(he _ le_rfl (by omega)).trans h.1, (he _ (by omega) (by omega)).trans h.2.1,
      ih h.2.2 (fun a l u ↦ he a (by omega) (by omega))⟩

/-- Frame law for writing logical cell `i`: updating slot `i` to a value fitting within
`generatorWidth k X` preserves `GeneratorEnv` for `Function.update values i value`. -/
theorem GeneratorEnv.write {k X : ℕ} {values : ℕ → ℕ} {t : RamTape}
    (env : GeneratorEnv k X values t) (i value : ℕ) (hw : value.size ≤ generatorWidth k X) :
    GeneratorEnv k X (Function.update values i value)
      (writeSlotBits t (generatorAddress k X i) value.bits) := by
  refine ⟨writeSlotBits_nodup t env.nodup .., fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases h : j = i <;> simp [Function.update, h, hw, env.fits]
  · by_cases h : j = i
    · subst j
      simpa using slotAt_writeSlotBits t env.nodup (generatorAddress k X i) value.bits
    rw [Function.update_of_ne h]
    apply slotAt_congr_range (env.cell j)
    intro a lo hi
    apply writeSlotBits_frame _ env.nodup
    rw [Nat.size_eq_bits_len]
    rw [Nat.size_eq_bits_len] at hi
    rcases lt_or_gt_of_ne h with lt | gt
    · have := generatorAddress_disjoint lt k X
      have := env.fits j
      omega
    · have := generatorAddress_disjoint gt k X
      omega

/-- Frame law for arithmetic scratch work: any `Exec` confined strictly below
`generatorAddress k X 0` preserves every logical cell in `GeneratorEnv` simultaneously. -/
theorem GeneratorEnv.scratch {k X cap : ℕ} {values : ℕ → ℕ} {t t' : RamTape}
    {x : List Bool} {s : Stmt} {a b u v a' b' u' v' steps : ℕ} {stop : Bool}
    (env : GeneratorEnv k X values t) (hcap : cap ≤ generatorAddress k X 0)
    (run : Exec x cap s (t.bank a b u v) (t'.bank a' b' u' v') stop steps) :
    GeneratorEnv k X values t' := by
  obtain ⟨hd, hf⟩ := run.heap_frame env.nodup
  refine ⟨hd, env.fits, fun i ↦ (env.cell i).congr_heap (fun p hp ↦ hf p ?_)⟩
  exact hcap.trans ((Nat.mul_le_mul_right _ (show 64 + 0 ≤ 64 + i by omega)).trans hp)

/-- Load two static logical cells (`left`, `right`) into registers `(0, 1)` for a binary
arithmetic macro, spilling the right operand temporarily at scratch address `1` below cell `0`. -/
@[expose] def stmtGeneratorPair (k left right : ℕ) : Stmt := (stmtGeneratorGet k right).seq
  ((.emit (.mov 3 0) : Stmt).seq (stmtSpill.seq ((stmtGeneratorGet k left).seq
    (stmtReload.seq (.emit (.mov 1 3))))))

/-- Execution contract for `stmtGeneratorPair`: loads `(values left, values right)` into
registers `(0, 1)` while preserving `GeneratorEnv` and the output tape. -/
theorem stmtGeneratorPair_exec {x : List Bool} {addr : ℕ} {values : ℕ → ℕ} {t : RamTape}
    (k left right : ℕ) (a b u v : ℕ) (env : GeneratorEnv k x.length values t)
    (hc : ∀ i ∈ [left, right], generatorAddress k x.length i + 2 * generatorWidth k x.length <
      addr) : ∃ t', GeneratorEnv k x.length values t' ∧ t'.output = t.output ∧
      Exec x addr (stmtGeneratorPair k left right) (t.bank a b u v)
        (t'.bank (values left) (values right) 1 (values right)) false
        (64 + 90 * generatorWidth k x.length + generatorAccessCost k x.length left +
          generatorAccessCost k x.length right) := by
  have leftCap := hc left (by simp)
  have rightCap := hc right (by simp)
  have p := stmtGeneratorGet_exec (x := x) k right t a b u v _ (env.cell right)
    (env.fits right) rightCap
  have save := Exec.emit (x := x) (addr := addr) (.mov 3 0) (t.bank (values right) 1 0 0) trivial
  simp only [RamPrim.apply, bank_get0, bank_put3] at save
  have hw := generatorWidth_pos k x.length
  have hv := env.fits right
  let base := generatorAddress k x.length 0
  have hb : 1 + 2 * (values right).size < base := by unfold base generatorAddress; omega
  have hbase : base ≤ addr := (Nat.mul_le_mul_right _ (show 64 + 0 ≤ 64 + left by omega)).trans
    (by change generatorAddress k x.length left ≤ addr; omega)
  have spill := stmtSpill_exec (x := x) t (values right) 1 0 (values right) hb
  let t' := writeSlotBits t 1 (values right).bits
  have env' : GeneratorEnv k x.length values t' := env.scratch le_rfl spill
  have q := stmtGeneratorGet_exec (x := x) k left t' (values right) 1
    (1 + 2 * (values right).size) 0 _ (env'.cell left) (env'.fits left) leftCap
  have reload := stmtReload_exec (x := x) t' (values left) 1 0 0 (values right)
    (slotAt_writeSlotBits t env.nodup ..) (hb.trans_le hbase)
  have mov := Exec.emit (x := x) (addr := addr) (.mov 1 3)
    (t'.bank (values left) 0 1 (values right)) trivial
  simp only [RamPrim.apply, bank_get3, bank_put1] at mov
  exact ⟨t', env', writeSlotBits_output .., (p.seq (save.seq ((spill.widenAddress hbase).seq
    (q.seq (reload.seq mov))))).weaken (by omega)⟩

/-- Stream a compile-time list of natural constants directly to the output tape in Elias-gamma
format without buffering an intermediate frame in the heap. -/
@[expose] def stmtEmitConstants : List ℕ → Stmt
  | [] => .skip
  | a :: as => (stmtLoadConst 0 a).seq (stmtWriteGamma.seq (stmtEmitConstants as))

/-- Static step upper bound for `stmtEmitConstants as`, adding load and gamma-write costs. -/
@[expose] def emitConstantsCost (as : List ℕ) : ℕ :=
  (as.map fun a ↦ 47 + 8 * a.size + 56 * (a + 1).size).sum

/-- `stmtEmitConstants` emits `as.flatMap gammaEncode` in at most
`emitConstantsCost as` physical steps while preserving register `3` and the heap. -/
theorem stmtEmitConstants_exec {x : List Bool} {addr : ℕ} (as : List ℕ) (t : RamTape)
    (a b u v : ℕ) : ∃ a' b' u', Exec x addr (stmtEmitConstants as) (t.bank a b u v)
      ((t.send (as.flatMap gammaEncode)).bank a' b' u' v) false (emitConstantsCost as) := by
  induction as generalizing t a b u with
  | nil => exact ⟨_, _, _, Exec.skip _⟩
  | cons h hs ih =>
    have ld := stmtLoadConst_exec (x := x) (addr := addr) (t.bank a b u v) 0 h
    simp only [bank_put0] at ld
    have send := stmtWriteGamma_exec (x := x) (addr := addr) t h b u v
    obtain ⟨a', b', u', tail⟩ := ih (t.send (gammaEncode h)) 0 1 0
    refine ⟨a', b', u', ?_⟩
    have he := ld.seq (send.seq tail)
    rw [RamTape.send_send] at he
    apply he.weaken
    simp only [emitConstantsCost, List.map_cons, List.sum_cons]
    omega

/-- Multiplicative clock constant for simulating a compiled `Stmt` on `runBitRam`, accounting for
the full program-encoding size `ramCodeSize p`, instruction fetches, heap, and output work. -/
@[expose] def generatorClockCoeff (p : List BitRamInstruction) (K : ℕ) : ℕ :=
  5 * (64 + p.length.size + ramCodeSize p) ^ 2 * (K + 1) ^ 5

/-- `generatorClockCoeff p K` is strictly positive for every program `p` and coefficient `K`. -/
theorem generatorClockCoeff_pos (p : List BitRamInstruction) (K : ℕ) :
    0 < generatorClockCoeff p K := by unfold generatorClockCoeff; positivity

/-- If the step count and exclusive address cap are bounded by `K * (X + 1) ^ D`,
multiplying the step allowance by the squared per-step work bound gives a sufficient
clock within `generatorClockCoeff p K * (X + 1) ^ (5 * (D + 1))`. -/
theorem generatorClock_bound (p : List BitRamInstruction) (X K D steps addr : ℕ)
    (hs : steps ≤ K * (X + 1) ^ D) (ha : addr ≤ K * (X + 1) ^ D) :
    let c : RamCaps := ⟨0, addr, 0⟩
    (steps + 4) * (stepWorkBound p X (c.grow steps).markSpace + 1) ^ 2 ≤
      generatorClockCoeff p K * (X + 1) ^ (5 * (D + 1)) := by
  let r := (K + 1) * (X + 1) ^ (D + 1)
  let b := 64 + p.length.size + ramCodeSize p
  have hp : 1 ≤ (X + 1) ^ D := Nat.pow_pos (Nat.succ_pos _)
  have hdom : K * (X + 1) ^ D ≤ r :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _))
  have hr : 1 ≤ r := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
  have hX : X ≤ r := by
    change X ≤ (K + 1) * (X + 1) ^ (D + 1)
    rw [pow_succ]
    nlinarith only [Nat.le_mul_of_pos_left (X + 1) hp,
      Nat.le_mul_of_pos_left ((X + 1) ^ D * (X + 1)) (Nat.succ_pos K)]
  have hs' := hs.trans hdom
  have ha' := ha.trans hdom
  have hbit : addr.size ≤ addr := Nat.size_le.mpr Nat.lt_two_pow_self
  have hheap := Nat.mul_le_mul ha' (show 2 + addr.size ≤ 2 + r by omega)
  have hr2 : r ≤ r ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hr
  have hb : b ≤ b * r ^ 2 := Nat.le_mul_of_pos_right _ (hr.trans hr2)
  let c : RamCaps := ⟨0, addr, 0⟩
  have hwork : stepWorkBound p X (c.grow steps).markSpace + 1 ≤ b * r ^ 2 := by
    simp only [c, stepWorkBound, RamCaps.markSpace, RamCaps.grow, Nat.zero_add]
    have hb' := Nat.le_mul_of_pos_right (p.length.size + ramCodeSize p) (hr.trans hr2)
    dsimp only [b] at hb ⊢
    nlinarith only [hheap, hr, hX, hs', hr2, hb']
  calc
    _ ≤ (5 * r) * (b * r ^ 2) ^ 2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hwork 2)
    _ = _ := by
      dsimp only [b, r, generatorClockCoeff]
      rw [Nat.mul_comm 5 (D + 1), pow_mul]
      ring

/-- Transfer a polynomially bounded halting `Exec` trace from the all-zero state to an exact
`runBitRam` evaluation under the explicit polynomial clock `generatorClockCoeff`. -/
theorem generatorCompiled_exact {stmt : Stmt} {x : List Bool} {e : RamData} {steps addr : ℕ}
    (K D : ℕ) (run : Exec x addr stmt ⟨fun _ ↦ 0, [], []⟩ e true steps)
    (hs : steps ≤ K * (x.length + 1) ^ D) (ha : addr ≤ K * (x.length + 1) ^ D) :
    runBitRam (compileStmt 0 stmt) x (generatorClockCoeff (compileStmt 0 stmt) K *
      (x.length + 1) ^ (5 * (D + 1))) = some e.revOut.reverse :=
  Exec.compiled_halts (c := ⟨0, addr, 0⟩) run (generatorClock_bound _ _ K D steps addr hs ha)

/-- Scalar address in a fixed bank. The 63 indices retain the original cell layout without
assigning a program-specific meaning to every scalar. The names below are conventions for
the word reader and sorted table; all other indices are available to callers. -/
structure GeneratorVar where
  /-- Zero-based index before separating scalar, counter and array cells. -/
  index : Fin 63
  deriving DecidableEq

/-- Scalar slots are divisible by four, so neither counters nor array writes can alias them. -/
@[expose] def GeneratorVar.slot (v : GeneratorVar) : ℕ := 4 * v.index.val

/-- Distinct scalar variables cannot alias, so a frame check may compare their slots. -/
theorem GeneratorVar.slot_injective : Function.Injective GeneratorVar.slot := by
  rintro ⟨i⟩ ⟨j⟩ h
  change 4 * i.val = 4 * j.val at h
  exact congrArg GeneratorVar.mk (Fin.ext (by omega))

namespace GeneratorVar

/-- Input length used to check the word length and table capacity. -/
abbrev X : GeneratorVar := ⟨0⟩

/-- Cursor pointing at the next unread input bit. -/
abbrev pos : GeneratorVar := ⟨4⟩

/-- Number of payload bits following a word's length prefix. -/
abbrev wordLen : GeneratorVar := ⟨7⟩

/-- Current input bit or end-of-input marker. -/
abbrev bit : GeneratorVar := ⟨8⟩

/-- Payload accumulator, initialized with a leading sentinel bit. -/
abbrev packed : GeneratorVar := ⟨9⟩

/-- Identifier to look up or insert in the sorted table. -/
abbrev wire : GeneratorVar := ⟨10⟩

/-- Number of occupied entries in the sorted table. -/
abbrev a : GeneratorVar := ⟨13⟩

/-- Current index in the membership scan. -/
abbrev scan : GeneratorVar := ⟨14⟩

/-- First insertion point, initially the end of the table. -/
abbrev atIndex : GeneratorVar := ⟨15⟩

/-- Flag recording whether the scan found an equal identifier. -/
abbrev found : GeneratorVar := ⟨16⟩

/-- Temporary table element used during search and shifting. -/
abbrev entry : GeneratorVar := ⟨17⟩

/-- Number of entries to move before insertion. -/
abbrev shifts : GeneratorVar := ⟨18⟩

/-- Source index of a shift by one table slot. -/
abbrev fromIndex : GeneratorVar := ⟨19⟩

/-- Destination index of the next shifted entry. -/
abbrev toIndex : GeneratorVar := ⟨20⟩

/-- Constant two, used to distinguish payload bits from end of input. -/
abbrev two : GeneratorVar := ⟨22⟩

/-- Temporary comparison result shared by guards and table search. -/
abbrev flag : GeneratorVar := ⟨25⟩

end GeneratorVar

/-- Compile-time unrolling of a fixed constant `count` copies of primitive `op`. -/
@[expose] def stmtGeneratorUnroll (count : ℕ) (op : RamPrim) : Stmt :=
  primList (List.replicate count op)

/-- Compute the heap base address of dynamic array entry `i` (logical cell
`4 * i + 2`), reading `i` from register `2` and preserving registers `2` and `3`. -/
@[expose] def stmtActivePtr (k : ℕ) : Stmt := stmtMeasureInputLen.seq
  ((primList [.mov 1 2, .shl 1, .shl 1]).seq ((stmtGeneratorUnroll 66 (.inc 1)).seq
    ((stmtGeneratorUnroll (k.size + 9) (.shl 1)).seq stmtScaleBySize)))

/-- Runtime capacity guard: compares register `2` against `generatorWidth k x.length` without
touching the heap, halting immediately if register `2` exceeds the word-width limit. -/
@[expose] def stmtGuardWidth (k : ℕ) : Stmt := stmtMeasureInputLen.seq
  ((stmtLoadConst 1 (2 ^ (k.size + 7))).seq (stmtScaleBySize.seq
    ((primList [.mov 0 1, .mov 1 2]).seq (stmtCmp.seq (.ifZero 0 .skip .halt)))))

/-- Guarded load of scalar variable `v` before using its value as an array index or loop count,
halting if `v > generatorWidth k x.length`. -/
@[expose] def stmtGuardIndex (k : ℕ) (v : GeneratorVar) : Stmt := (stmtGeneratorGet k v.slot).seq
  ((.emit (.mov 2 0) : Stmt).seq (stmtGuardWidth k))

/-- Unary arithmetic and input-probe operations supported by `GeneratorExpr`. -/
inductive GeneratorUnary where
  | inc | dec | twice | half | size | log | root | trit

/-- Binary arithmetic, bitwise, and comparison operations supported by `GeneratorExpr`. -/
inductive GeneratorBinary where
  | add | sub | mul | div | mod | lt | eq | xor | test

/-- Lower a `GeneratorUnary` operator to its verified `Stmt` macro operating on register `0`. -/
@[expose] def GeneratorUnary.code : GeneratorUnary → Stmt
  | .inc => .emit (.inc 0)
  | .dec => stmtDec
  | .twice => .emit (.shl 0)
  | .half => .emit (.shr 0)
  | .size => stmtBitSize.seq (.emit (.mov 0 1))
  | .log => stmtLog2.seq (.emit (.mov 0 1))
  | .root => stmtCeilRoot
  | .trit => .emit (.inRead 0 0)

/-- Lower a `GeneratorBinary` operator to its verified `Stmt` macro on registers `(0, 1)`. -/
@[expose] def GeneratorBinary.code : GeneratorBinary → Stmt
  | .add => stmtAdd
  | .sub => stmtSub
  | .mul => stmtMul
  | .div => stmtDivMod
  | .mod => stmtDivMod.seq (.emit (.mov 0 1))
  | .lt => stmtCmp
  | .eq => stmtCmp.seq (.emit (.mov 0 1))
  | .xor => stmtXor
  | .test => stmtTestBit

/-- Pure right-hand side expressions in the generator command language: constants, scalar reads,
input length, unary/binary operations, and width-guarded reads from the dynamic array. -/
inductive GeneratorExpr where
  | constant (n : ℕ)
  | variable (v : GeneratorVar)
  | length
  | unary (op : GeneratorUnary) (v : GeneratorVar)
  | binary (op : GeneratorBinary) (v w : GeneratorVar)
  | array (index : GeneratorVar)

/-- Lower a `GeneratorExpr` to a `Stmt` returning its value in register `0` (or halting early if
an array index exceeds `generatorWidth k x.length`). -/
@[expose] def GeneratorExpr.code (k : ℕ) : GeneratorExpr → Stmt
  | .constant n => stmtLoadConst 0 n
  | .variable v => stmtGeneratorGet k v.slot
  | .length => stmtMeasureInputLen
  | .unary op v => (stmtGeneratorGet k v.slot).seq op.code
  | .binary op v w => (stmtGeneratorPair k v.slot w.slot).seq op.code
  | .array i => (stmtGuardIndex k i).seq ((stmtGeneratorGet k i.slot).seq
    ((.emit (.mov 2 0) : Stmt).seq ((stmtActivePtr k).seq stmtLoadSlot)))

/-- Guarded three-address commands with explicit output and early halting. Each counted loop
`times` latches its iteration bound in a private lexical counter cell `4 * depth + 1` that
cannot be overwritten by the loop body. -/
inductive GeneratorCmd where
  | skip | halt
  | assign (dst : GeneratorVar) (rhs : GeneratorExpr)
  | store (index src : GeneratorVar)
  | readGamma (cursor dst : GeneratorVar)
  | write (src : GeneratorVar)
  | constants (ns : List ℕ)
  | seq (first second : GeneratorCmd)
  | branch (test : GeneratorVar) (yes no : GeneratorCmd)
  | times (count : GeneratorVar) (body : GeneratorCmd)

/-- Lower a counted loop at lexical depth `depth`: guards `v ≤ generatorWidth k x.length`,
latches the initial count in private cell `4 * depth + 1`, and executes `body` while positive. -/
@[expose] def stmtCountedGenerator (k depth : ℕ) (v : GeneratorVar) (body : Stmt) : Stmt :=
  let slot := 4 * depth + 1
  let get := stmtGeneratorGet k slot
  let set := stmtGeneratorSet k slot
  (stmtGuardIndex k v).seq ((stmtGeneratorGet k v.slot).seq (set.seq (get.seq
    (.whileNonZero 0 (body.seq (get.seq (stmtDec.seq (set.seq get))))))))

/-- Lower an Elias-gamma input read from logical cursor cell `cursor` into logical cell `dst`,
halting on malformed or truncated input and keeping the decoded value in register `2` across the
cursor update. -/
@[expose] def stmtReadToCells (k cursor dst : ℕ) : Stmt := (stmtGeneratorGet k cursor).seq
  (stmtReadGamma.seq (.ifZero 3 .halt ((.emit (.mov 2 1) : Stmt).seq
    ((stmtGeneratorSet k cursor).seq ((.emit (.mov 0 2) : Stmt).seq (stmtGeneratorSet k dst))))))

/-- Lower a `GeneratorCmd` at lexical loop depth `depth` into `Stmt`. Assignments check the bit
width of the pure right-hand side before re-evaluating and storing into `dst`, preventing any
unchecked value from overflowing its logical slot. -/
@[expose] def GeneratorCmd.code (k depth : ℕ) : GeneratorCmd → Stmt
  | .skip => .skip
  | .halt => .halt
  | .assign dst rhs => (rhs.code k).seq (stmtBitSize.seq ((.emit (.mov 2 1) : Stmt).seq
    ((stmtGuardWidth k).seq ((rhs.code k).seq (stmtGeneratorSet k dst.slot)))))
  | .store i v => (stmtGuardIndex k i).seq ((stmtGeneratorPair k i.slot v.slot).seq
    ((.emit (.mov 2 0) : Stmt).seq ((stmtActivePtr k).seq
      ((.emit (.mov 0 3) : Stmt).seq stmtStoreSlot))))
  | .readGamma cursor dst => stmtReadToCells k cursor.slot dst.slot
  | .write v => (stmtGeneratorGet k v.slot).seq stmtWriteGamma
  | .constants ns => stmtEmitConstants ns
  | .seq a b => (a.code k depth).seq (b.code k depth)
  | .branch test yes no => (stmtGeneratorGet k test.slot).seq
    (.ifZero 0 (no.code k depth) (yes.code k depth))
  | .times v body => stmtCountedGenerator k depth v (body.code k (depth + 1))

namespace GeneratorCmd

/-- Sequential composition of a list of generator commands, ending in `skip`. -/
@[expose] def block (xs : List GeneratorCmd) : GeneratorCmd := xs.foldr seq skip

/-- Assign compile-time natural constant `n` to scalar variable `v`. -/
@[expose] def put (v : GeneratorVar) (n : ℕ) := assign v (.constant n)

/-- Copy scalar variable `src` into scalar variable `dst`. -/
@[expose] def copy (dst src : GeneratorVar) := assign dst (.variable src)

/-- Apply unary operator `op` to scalar variable `v` and store the result in `dst`. -/
@[expose] def unary (dst : GeneratorVar) (op : GeneratorUnary) (v : GeneratorVar) :=
  assign dst (.unary op v)

/-- Apply binary operator `op` to scalar variables `v, w` and store the result in `dst`. -/
@[expose] def binary (dst : GeneratorVar) (op : GeneratorBinary) (v w : GeneratorVar) :=
  assign dst (.binary op v w)

/-- Increment scalar variable `v` in place. -/
@[expose] def inc (v : GeneratorVar) := unary v .inc v

/-- Decrement scalar variable `v` in place (clamped at `0`). -/
@[expose] def dec (v : GeneratorVar) := unary v .dec v

/-- Stream a list of scalar variables to the output tape in Elias-gamma format. -/
@[expose] def writes (vs : List GeneratorVar) := block (vs.map write)

/-- Assert `v ≤ w`, overwriting `flag` and halting if `w < v`. -/
@[expose] def requireLE (v w : GeneratorVar) :=
  (binary .flag .lt w v).seq (.branch .flag .halt .skip)

/-- Ascending loop for distinct `index` and `count` when `body` preserves `index`. -/
@[expose] def forRange (index count : GeneratorVar) (body : GeneratorCmd) :=
  (put index 0).seq (.times count (body.seq (inc index)))

/-- Compute a power of two by repeated doubling. Use a distinct exponent slot and an
exponent strictly below the width limit, so the final high bit still fits. -/
@[expose] def powerTwo (dst exponent : GeneratorVar) :=
  (put dst 1).seq (.times exponent (unary dst .twice dst))

/-- Insert `wire` into a sorted table of `a` distinct identifiers. If the identifier is new,
check `a < X` and shift greater entries from high to low to avoid overwriting them. -/
@[expose] def insertWire : GeneratorCmd := block [
  copy .atIndex .a, put .found 0,
  forRange .scan .a (block [assign .entry (.array .scan), binary .flag .eq .entry .wire,
    branch .flag (put .found 1) (block [binary .flag .lt .wire .entry, branch .flag
      (block [binary .flag .eq .atIndex .a, branch .flag (copy .atIndex .scan) skip]) skip])]),
  branch .found skip (block [binary .flag .lt .a .X, branch .flag skip halt,
    binary .shifts .sub .a .atIndex, copy .toIndex .a,
    times .shifts (block [unary .fromIndex .dec .toIndex, assign .entry (.array .fromIndex),
      store .toIndex .entry, copy .toIndex .fromIndex]), store .atIndex .wire, inc .a])]

/-- Read the bit at `pos` into the low end of `packed`. With `two` initialized to 2,
the out-of-input marker halts the command before the accumulator changes. -/
@[expose] def readWordBit : GeneratorCmd := block [unary .bit .trit .pos,
  binary .flag .lt .bit .two, branch .flag skip halt, unary .packed .twice .packed,
  binary .packed .add .packed .bit, inc .pos]

/-- Parse a gamma length and that many raw bits at `pos`. Initialize `X` to the input length
and `two` to 2. The sentinel in `packed` preserves leading zeros and the empty word. -/
@[expose] def readWord : GeneratorCmd := block [readGamma .pos .wordLen, requireLE .wordLen .X,
  put .packed 1, times .wordLen readWordBit]

end GeneratorCmd

end SpectralSoundness.Generator

end
