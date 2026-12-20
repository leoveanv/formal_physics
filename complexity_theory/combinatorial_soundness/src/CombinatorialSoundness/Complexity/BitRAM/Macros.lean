/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Complexity.BitRAM.IR
public import CombinatorialSoundness.Complexity.IntegerArithmetic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Verified polynomial-time bit-RAM macro library

This module builds a complete library of verified bit-RAM macros on top of the `Exec` judgment
from `Complexity.BitRAM.IR`, covering bit-width measurement, Elias-gamma input/output streaming,
self-delimited heap slots, linear-in-bit-width arithmetic and comparison, register-stack packing,
save/restore call frames, multiplication, bit testing, binary long division, and radix-four
ceiling square roots.

## Role in the argument

The generator compiler uses these `Stmt` macros for arithmetic, input scanning and table
emission. An `Exec` contract specifies the register, heap and output effects exactly. Its step
count is an upper bound, not an exact running time or the total bit-work charge. The bound
for a shift by `e`, for example, includes a term linear in `e` itself, not just its bit length.
That is why `stmtTestBit` checks `i < a.size` before building a shift mask.

## Mathematical objects and key invariants

- **Bit-length and sentinel stacks (`stmtBitSize`, `stmtLog2`, `stmtPushBit`, `stmtDrain`,
  `stmtCollect`)**: reverse and drain binary expansions using `bitStack` so stack exhaustion is
  detected in `O(width)` steps.
- **Output streaming (`RamTape.send`, `stmtWriteGamma`)**: emits `gammaEncode a` in at most
  `43 + 56 * (a + 1).size` steps while preserving register `3`.
- **Self-delimited heap slots (`SlotAt`, `writeSlotBits`, `stmtStoreSlot`, `stmtLoadSlot`)**:
  encodes each natural word as alternating `(presence, bit)` heap cells terminated by a `0`
  presence bit, so overwriting a slot never requires clearing stale higher bits and never
  touches cells outside `p .. p + 2 * bits.length` (`writeSlotBits_frame`).
- **Ripple-carry arithmetic (`stmtRipple`, `stmtAdd`, `stmtSub`, `stmtXor`, `stmtCmp`,
  `stmtDec`)**: compiles any three-bit truth table into an eight-leaf branch tree (`columnCode`)
  with step budget `rippleClock a b = 100 + 110 * (a.size + b.size)`, linear in bit width
  rather than operand value.
- **Verified Elias-gamma parsing (`stmtReadGamma`, `gammaReadResult`)**: mirrors `readGammaBits`
  on any input cursor `pos`, resetting `(0, 0, 0, 0)` on malformed or truncated prefixes and
  returning `(nextPos, val, 0, 1)` on valid codewords in at most `110 + 60 * x.length` steps.
- **Dynamic register packing and call frames (`stmtPackWord`, `stmtUnpackWord`, `stmtSpill`,
  `stmtReload`, `stmtCall`)**: packs registers `1, 2, 3` into `savedThree b u v` via `packedNat`
  and spills to a single frame at address `1`. A tape-preserving leaf can return its result in
  register `0` while the wrapper restores the other registers (`stmtCall_exec`).
- **Higher arithmetic (`stmtMul`, `stmtTestBit`, `stmtDivMod`, `stmtCeilRoot`)**: implements
  shift-and-add multiplication, width-checked bit testing, binary restoring division (including
  Lean's `a / 0 = 0`, `a % 0 = a` convention), and radix-four restoring `ceilRoot` using
  `stmtCall` with `O(W²)` step budgets and output-tape preservation (`mulTape_output`,
  `divTape_output`, `rootTape_output`).

## Main declarations

- `stmtBitSize`, `stmtLog2`, `stmtPushBit`, `stmtDrain`, `stmtCollect` and `*_exec`.
- `RamTape.send`, `stmtWriteGamma`, `stmtWriteGamma_exec`.
- `SlotAt`, `SlotAt.congr_heap`, `RamTape.write`, `writeSlotBits`, `stmtStoreSlot`,
  `stmtLoadSlot` and frame/execution theorems.
- `RamColumn`, `ColumnTrace`, `stmtRipple`, `addGate`, `subGate`, `xorGate`, `lowValue`,
  `finishColumns`, `rippleClock`, `stmtAdd`, `stmtSub`, `stmtXor`, `stmtCmp`, `stmtDec` and
  `*_exec`.
- `inputTrit`, `stmtReadGamma`, `gammaReadResult`, `stmtReadGamma_exec`,
  `gammaReadResult_bounds`.
- `RamData.pair`, `stmtPackWord`, `stmtUnpackWord`, `stmtMaskShift`, `shiftValue`,
  `stmtExponentMask`, `stmtShift`, `stmtSpill`, `stmtReload`, `stmtCall`, `callTape` and
  `*_exec`.
- `mulTape`, `stmtMulAcc`, `stmtMul`, `stmtTrialLeaf`, `stmtTestBit`, `trialTape`, `stmtTrial`,
  `divTape`, `stmtDivMod`, `rootRest`, `rootTape`, `evenDigits`, `stmtCeilRoot` and `*_exec`.
-/

public section

namespace CombinatorialSoundness.Complexity.BitRAM

-- Straight-line `Exec` wrapper when the post-state equals an explicit target `e`.
private theorem straight {x : List Bool} {addr : ℕ} {d e : RamData} {as : List RamPrim}
    (ok : primAccess x addr d as) (he : primResult x d as = e) :
    Exec x addr (primList as) d e false (4 * as.length) := he ▸ primList_exec as ok

-- Halving a nonzero natural decreases its binary bit width by exactly `1`.
private theorem size_half {n : ℕ} (hn : n ≠ 0) : n.size = (n / 2).size + 1 := by
  have h := Nat.size_bit (b := n.bodd) (n := n.div2) (by rwa [Nat.bit_bodd_div2])
  rwa [Nat.bit_bodd_div2] at h

-- Binary bit width of `v / 2` equals `v.log2` for all `v : ℕ` (including `v = 0`).
private theorem half_size_log (v : ℕ) : (v / 2).size = v.log2 := by
  by_cases h : v = 0
  · subst v; rfl
  have hz : v.size = (v / 2).size + 1 := size_half h
  have h₁ := Nat.size_le.mpr (Nat.lt_log2_self (n := v))
  have h₂ := (Nat.log2_lt h).mpr (Nat.lt_size_self v)
  omega

-- Doubling adds at most one bit to `x.size` (including at `x = 0`).
private theorem size_twice_le (x : ℕ) : (2 * x).size ≤ x.size + 1 :=
  (Nat.size_le_size (Nat.le_succ (2 * x))).trans (Nat.size_bit (b := true) (n := x) (by simp)).le

private theorem countBits_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr (.whileNonZero 0 (primList [.shr 0, .inc 1]))
      (t.bank a b u v) (t.bank 0 (b + a.size) u v) false (5 + 14 * a.size) := by
  by_cases hz : a = 0
  · subst a
    simpa [Stmt.whileNonZero] using (Exec.exitLoop (x := x) (addr := addr) (t := .zero 0)
      (on := false) (a := primList [.shr 0, .inc 1]) (d := t.bank 0 b u v)
      (by simp [RamTest.holds]))
  · have op : Exec x addr (primList [.shr 0, .inc 1]) (t.bank a b u v)
        (t.bank (a / 2) (b + 1) u v) false 8 := by
      apply straight <;> simp [primResult, primAccess, RamPrim.addressOk, RamPrim.apply]
    have tail := countBits_exec (x := x) (addr := addr) t (a / 2) (b + 1) u v
    have g := Exec.nextLoop (on := false) (t := .zero 0) (by simp [RamTest.holds, hz]) op tail
    simpa [Stmt.whileNonZero, size_half hz, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using g
termination_by a

/-- Consume register `0` and return its binary bit length `a.size` in register `1`, preserving
registers `2` and `3`. -/
@[expose] def stmtBitSize : Stmt := (.emit (.zero 1) : Stmt).seq
  (.whileNonZero 0 (primList [.shr 0, .inc 1]))

/-- `stmtBitSize` returns `a.size` in register `1` within `9 + 14 * a.size` physical steps. -/
theorem stmtBitSize_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtBitSize (t.bank a b u v) (t.bank 0 a.size u v) false (9 + 14 * a.size) := by
  have z := Exec.emit (x := x) (addr := addr) (.zero 1) (t.bank a b u v) trivial
  simp only [RamPrim.apply, bank_put1] at z
  simpa [stmtBitSize, ← Nat.add_assoc] using z.seq (countBits_exec t a 0 u v)

/-- Consume register `0` and return `a.log2` in register `1` (including `log2 0 = 0`), preserving
registers `2` and `3`. -/
@[expose] def stmtLog2 : Stmt := (.emit (.shr 0) : Stmt).seq stmtBitSize

/-- `stmtLog2` returns `a.log2` in register `1` within `13 + 14 * a.size` physical steps. -/
theorem stmtLog2_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtLog2 (t.bank a b u v) (t.bank 0 a.log2 u v) false (13 + 14 * a.size) := by
  have op := Exec.emit (x := x) (addr := addr) (.shr 0) (t.bank a b u v) trivial
  simp only [RamPrim.apply, bank_get0, bank_put0] at op
  have g := op.seq (stmtBitSize_exec t (a / 2) b u v)
  rw [half_size_log] at g
  exact g.weaken (by have := Nat.size_le_size (Nat.div_le_self a 2); rw [half_size_log] at this
                     omega)

/-- Push the low bit of `src` onto the binary accumulator `dst` (safe even when `dst = src`
because the branch reads `src` before modifying `dst`). -/
@[expose] def stmtPushBit (dst src : Fin 4) : Stmt :=
  .ifOdd src (stmtDigit dst true) (stmtDigit dst false)

/-- `stmtPushBit` appends the low bit of `src` to `dst` in at most `14` steps, even for aliases. -/
theorem stmtPushBit_exec {x : List Bool} {addr : ℕ} (d : RamData) (dst src : Fin 4) :
    Exec x addr (stmtPushBit dst src) d (d.put dst (Nat.bit (d.reg src).bodd (d.reg dst)))
      false 14 := by
  apply Exec.branch (t := .odd src) (k := 8)
  have hm := Nat.mod_two_of_bodd (d.reg src)
  cases hb : (d.reg src).bodd with
  | false => simpa [RamTest.holds, hb, hm, Nat.bit] using stmtDigit_exec d dst false
  | true => simpa [RamTest.holds, hb, hm, Nat.bit] using stmtDigit_exec d dst true

private theorem drain_loop {x : List Bool} {addr : ℕ} (t : RamTape) (bs : List Bool) (u v : ℕ) :
    let body := (stmtPushBit 0 1).seq (primList [.mov 1 2, .shr 2])
    Exec x addr (.whileNonZero 2 body) (t.bank u (bitStack bs) (bitStack bs / 2) v)
      (t.bank (appendBits u bs) 1 0 v) false (5 + 28 * bs.length) := by
  induction bs generalizing u with
  | nil => exact Exec.exitLoop (t := .zero 2) (on := false) (by simp [RamTest.holds, bitStack])
  | cons b bs ih =>
    have hp := bitStack_pos bs
    have pre := stmtPushBit_exec (x := x) (addr := addr)
      (t.bank u (bitStack (b :: bs)) (bitStack bs) v) 0 1
    have op : Exec x addr (primList [.mov 1 2, .shr 2])
        (t.bank (Nat.bit b u) (bitStack (b :: bs)) (bitStack bs) v)
        (t.bank (Nat.bit b u) (bitStack bs) (bitStack bs / 2) v) false 8 := by
      apply straight <;> simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply]
    simp [bitStack, Nat.bodd_bit] at pre
    have g := Exec.nextLoop (t := .zero 2) (on := false) (by simp [RamTest.holds, hp.ne'])
      (pre.seq op) (ih (Nat.bit b u))
    simpa [Stmt.whileNonZero, bitStack, Nat.bit_div_two, Nat.mul_add, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using g

/-- Drain a sentinel-terminated `bitStack` in register `1` into register `0` via `appendBits`,
using register `2` as scratch and preserving register `3`. -/
@[expose] def stmtDrain : Stmt := (primList [.mov 2 1, .shr 2]).seq
  (.whileNonZero 2 ((stmtPushBit 0 1).seq (primList [.mov 1 2, .shr 2])))

/-- `stmtDrain` appends `bs` to register `0` from `bitStack bs` in at most
`13 + 28 * bs.length` physical steps. -/
theorem stmtDrain_exec {x : List Bool} {addr : ℕ} (t : RamTape) (bs : List Bool) (a u v : ℕ) :
    Exec x addr stmtDrain (t.bank a (bitStack bs) u v) (t.bank (appendBits a bs) 1 0 v)
      false (13 + 28 * bs.length) := by
  have pre : Exec x addr (primList [.mov 2 1, .shr 2]) (t.bank a (bitStack bs) u v)
      (t.bank a (bitStack bs) (bitStack bs / 2) v) false 8 := by
    apply straight <;> simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply]
  simpa [stmtDrain, ← Nat.add_assoc] using pre.seq (drain_loop t bs a v)

/-- Push all binary digits of register `0` (LSB first, hence reversing onto the stack) onto the
sentinel stack in register `1`, preserving registers `2` and `3`. -/
@[expose] def stmtCollect : Stmt :=
  .whileNonZero 0 ((stmtPushBit 1 0).seq (.emit (.shr 0)))

/-- `stmtCollect` pushes `a.bits.reverse` onto `bitStack bs` in at most
`5 + 24 * a.size` physical steps. -/
theorem stmtCollect_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a : ℕ) (bs : List Bool)
    (u v : ℕ) : Exec x addr stmtCollect (t.bank a (bitStack bs) u v)
      (t.bank 0 (bitStack (a.bits.reverse ++ bs)) u v) false (5 + 24 * a.size) := by
  induction a using Nat.binaryRec' generalizing bs with
  | zero =>
    simpa [stmtCollect, Stmt.whileNonZero] using (Exec.exitLoop (x := x) (addr := addr)
      (t := .zero 0) (on := false)
      (a := (stmtPushBit 1 0).seq (.emit (.shr 0))) (d := t.bank 0 (bitStack bs) u v)
      (by simp [RamTest.holds]))
  | bit b n hn ih =>
    have hp := Nat.bit_ne_zero_iff.mpr hn
    have g := stmtPushBit_exec (x := x) (addr := addr) (t.bank (Nat.bit b n) (bitStack bs) u v) 1 0
    simp only [bank_get0, bank_get1, Nat.bodd_bit, bank_put1] at g
    have sh := Exec.emit (x := x) (addr := addr) (.shr 0) (t.bank (Nat.bit b n) (bitStack (b :: bs))
      u v) trivial
    simp only [RamPrim.apply, bank_get0, bank_put0, Nat.bit_div_two] at sh
    have h := Exec.nextLoop (t := .zero 0) (on := false) (by simp [RamTest.holds, hp])
      (g.seq sh) (ih (b :: bs))
    simpa [stmtCollect, Stmt.whileNonZero, Nat.bits_append_bit n b hn, Nat.size_bit hp,
      Nat.mul_add, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc] using h

/-- Append a forward-order bit string `bs` onto the reversed output buffer of `RamTape`. -/
@[expose] def RamTape.send (t : RamTape) (bs : List Bool) : RamTape :=
  {t with output := bs.reverse ++ t.output}

/-- Sending an empty bit list leaves `RamTape` unchanged. -/
@[simp] theorem RamTape.send_nil (t : RamTape) : t.send [] = t := rfl

/-- Sending `bs` followed by `cs` equals sending their concatenation `bs ++ cs`. -/
@[simp] theorem RamTape.send_send (t : RamTape) (bs cs : List Bool) :
    (t.send bs).send cs = t.send (bs ++ cs) := by simp [RamTape.send, List.append_assoc]

-- Emit `n.size` leading `false` bits using register `0` (holding `0`) and counter register `2`.
private theorem emit_zeros {x : List Bool} {addr : ℕ} (t : RamTape) (s n v : ℕ) :
    Exec x addr (.whileNonZero 2 (primList [.outWrite 0, .shr 2])) (t.bank 0 s n v)
      ((t.send (List.replicate n.size false)).bank 0 s 0 v) false (5 + 14 * n.size) := by
  by_cases hn : n = 0
  · subst n
    simpa [Stmt.whileNonZero] using (Exec.exitLoop (x := x) (addr := addr) (d := t.bank 0 s 0 v)
      (t := .zero 2) (on := false) (a := primList [.outWrite 0, .shr 2]) (by simp [RamTest.holds]))
  · have op : Exec x addr (primList [.outWrite 0, .shr 2]) (t.bank 0 s n v)
        ((t.send [false]).bank 0 s (n / 2) v) false 8 := by
      apply straight
      · trivial
      · change ((t.send [false]).bank 0 s n v).put 2 (n / 2) = _
        exact bank_put2 ..
    have tail := emit_zeros (x := x) (addr := addr) (t.send [false]) s (n / 2) v
    have h := Exec.nextLoop (t := .zero 2) (on := false) (by simp [RamTest.holds, hn]) op tail
    rw [size_half hn, List.replicate_succ]
    simpa [Stmt.whileNonZero, Nat.mul_add, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using h
termination_by n

-- Stream every bit of a sentinel stack `bitStack bs` from register `1` to the output tape.
private theorem send_stack {x : List Bool} {addr : ℕ} (t : RamTape) (bs : List Bool) (a v : ℕ) :
    Exec x addr (.whileNonZero 2 (primList [.outWrite 1, .mov 1 2, .shr 2]))
      (t.bank a (bitStack bs) (bitStack bs / 2) v) ((t.send bs).bank a 1 0 v) false
      (5 + 18 * bs.length) := by
  induction bs generalizing t with
  | nil => exact Exec.exitLoop (t := .zero 2) (on := false) (by simp [RamTest.holds, bitStack])
  | cons b bs ih =>
    have op : Exec x addr (primList [.outWrite 1, .mov 1 2, .shr 2])
        (t.bank a (bitStack (b :: bs)) (bitStack bs) v)
        ((t.send [b]).bank a (bitStack bs) (bitStack bs / 2) v) false 12 := by
      apply straight
      · trivial
      · have hb : (bitStack (b :: bs) % 2 == 1) = b := by cases b <;> simp [bitStack]
        simp only [primResult, RamPrim.apply, bank_get1, hb]
        change (((t.send [b]).bank a (bitStack (b :: bs)) (bitStack bs) v).put 1 (bitStack bs)).put
          2 (bitStack bs / 2) = _
        simp
    have g := Exec.nextLoop (t := .zero 2) (on := false) (by simp [RamTest.holds,
      (bitStack_pos bs).ne']) op (ih (t.send [b]))
    simpa [Stmt.whileNonZero, bitStack, Nat.bit_div_two, Nat.mul_add, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] using g

/-- Emit `gammaEncode a` from register `0` to the output tape; registers `1` and `2` are scratch
and register `3` is preserved. -/
@[expose] def stmtWriteGamma : Stmt :=
  (primList [.inc 0, .mov 2 0, .shr 2, .zero 1, .inc 1]).seq (stmtCollect.seq
    ((Stmt.whileNonZero 2 (primList [.outWrite 0, .shr 2])).seq ((primList [.mov 2 1, .shr 2]).seq
      (.whileNonZero 2 (primList [.outWrite 1, .mov 1 2, .shr 2])))))

/-- Stream `gammaEncode a` with `stmtWriteGamma` in at most `43 + 56 * (a + 1).size` steps.
Output grows by `2 * (a + 1).size - 1` bits. Register `3` is intact. -/
theorem stmtWriteGamma_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtWriteGamma (t.bank a b u v) ((t.send (gammaEncode a)).bank 0 1 0 v) false
      (43 + 56 * (a + 1).size) := by
  let w := (a + 1).bits.reverse
  let zeros := List.replicate ((a + 1) / 2).size false
  have init : Exec x addr (primList [.inc 0, .mov 2 0, .shr 2, .zero 1, .inc 1])
      (t.bank a b u v) (t.bank (a + 1) (bitStack []) ((a + 1) / 2) v) false 20 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply, bitStack]
  have get := stmtCollect_exec (x := x) (addr := addr) t (a + 1) [] ((a + 1) / 2) v
  simp only [List.append_nil] at get
  have pad := emit_zeros (x := x) (addr := addr) t (bitStack w) ((a + 1) / 2) v
  have setup : Exec x addr (primList [.mov 2 1, .shr 2]) ((t.send zeros).bank 0 (bitStack w) 0 v)
      ((t.send zeros).bank 0 (bitStack w) (bitStack w / 2) v) false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  have finish := send_stack (x := x) (addr := addr) (t.send zeros) w 0 v
  have g := init.seq (get.seq (pad.seq (setup.seq finish)))
  have hl : w.length = (a + 1).size := by simp [w, Nat.size_eq_bits_len]
  have hs : (a + 1).size = ((a + 1) / 2).size + 1 := size_half (Nat.succ_ne_zero a)
  have hw : zeros ++ w = gammaEncode a := by
    change List.replicate _ false ++ w = List.replicate (w.length - 1) false ++ w
    rw [hl]; congr 2; omega
  rw [RamTape.send_send, hw, hl] at g
  exact g.weaken (by omega)

/-- Self-delimited heap slot encoding at base address `p`: each digit occupies two consecutive
cells (a `true` presence bit followed by its value bit), terminated by a `false` presence bit so
stale higher bits need never be cleared. -/
@[expose] def SlotAt (xs : List ℕ) (p : ℕ) : List Bool → Prop
  | [] => memOfOnes xs p = false
  | b :: bs => memOfOnes xs p = true ∧ memOfOnes xs (p + 1) = b ∧ SlotAt xs (p + 2) bs

/-- `SlotAt` depends only on heap cells at or above the slot base address `p`. -/
protected theorem SlotAt.congr_heap {xs ys : List ℕ} {p : ℕ} {bs : List Bool} (h : SlotAt xs p bs)
    (he : ∀ a, p ≤ a → memOfOnes ys a = memOfOnes xs a) : SlotAt ys p bs := by
  induction bs generalizing p with
  | nil => exact (he _ le_rfl).trans h
  | cons b bs ih => exact ⟨(he _ le_rfl).trans h.1, (he _ (by omega)).trans h.2.1,
      ih h.2.2 (fun a ha ↦ he a (by omega))⟩

/-- Update the sparse heap of `RamTape` at address `p` with the low bit of `n`. -/
@[expose] def RamTape.write (t : RamTape) (p n : ℕ) : RamTape :=
  {t with heap := writeOnes t.heap p n}

/-- Write the self-delimited slot representation of `bs` starting at heap address `p`. -/
@[expose] def writeSlotBits (t : RamTape) (p : ℕ) : List Bool → RamTape
  | [] => t.write p 0
  | b :: bs => writeSlotBits ((t.write p 1).write (p + 1) b.toNat) (p + 2) bs

/-- Writing a heap slot does not modify the output tape. -/
@[simp] theorem writeSlotBits_output (t : RamTape) (p : ℕ) (bs : List Bool) :
    (writeSlotBits t p bs).output = t.output := by
  induction bs generalizing t p with
  | nil => rfl
  | cons _ _ ih => rw [writeSlotBits, ih]; rfl

/-- Writing a heap slot preserves duplicate-freeness of the sparse heap list. -/
theorem writeSlotBits_nodup (t : RamTape) (h : t.heap.Nodup) (p : ℕ) (bs : List Bool) :
    (writeSlotBits t p bs).heap.Nodup := by
  induction bs generalizing t p with
  | nil => exact writeOnes_nodup h p 0
  | cons b _ ih => exact ih _ (writeOnes_nodup (writeOnes_nodup h p 1) (p + 1) b.toNat) _

/-- Heap frame law for `writeSlotBits`: every address strictly below `p` or strictly above
`p + 2 * bs.length` retains its prior bit value. -/
theorem writeSlotBits_frame (t : RamTape) (h : t.heap.Nodup) (p : ℕ) (bs : List Bool) (a : ℕ)
    (outside : a < p ∨ p + 2 * bs.length < a) :
    memOfOnes (writeSlotBits t p bs).heap a = memOfOnes t.heap a := by
  induction bs generalizing t p with
  | nil =>
    change memOfOnes (writeOnes _ _ 0) _ = _
    rw [memOfOnes_write h, ite_eq_right (by simp_all)]
  | cons b bs ih =>
    simp only [List.length_cons] at outside
    rw [writeSlotBits, ih _ (writeOnes_nodup (writeOnes_nodup h p 1) (p + 1) b.toNat) _ (by omega)]
    simp only [RamTape.write, memOfOnes_write (writeOnes_nodup h ..), memOfOnes_write h,
      ite_eq_right (show a ≠ p + 1 by omega), ite_eq_right (show a ≠ p by omega)]

/-- After `writeSlotBits t p bs` on a duplicate-free heap, `SlotAt` holds at address `p` for
`bs`. -/
theorem slotAt_writeSlotBits (t : RamTape) (h : t.heap.Nodup) (p : ℕ) (bs : List Bool) :
    SlotAt (writeSlotBits t p bs).heap p bs := by
  induction bs generalizing t p with
  | nil => exact (memOfOnes_write h p 0 p).trans (by simp)
  | cons b bs ih =>
    let t' := (t.write p 1).write (p + 1) b.toNat
    have hd : t'.heap.Nodup := writeOnes_nodup (writeOnes_nodup h p 1) (p + 1) b.toNat
    refine ⟨?_, ?_, ih t' hd (p + 2)⟩
    · rw [writeSlotBits, writeSlotBits_frame t' hd _ _ _ (Or.inl (by omega))]
      simp [t', RamTape.write, memOfOnes_write (writeOnes_nodup h ..), memOfOnes_write h]
    · rw [writeSlotBits, writeSlotBits_frame t' hd _ _ _ (Or.inl (by omega))]
      cases b <;> simp [t', RamTape.write, memOfOnes_write (writeOnes_nodup h ..)]

private theorem write_bank (x : List Bool) (t : RamTape) (a b u v : ℕ) (r s : Fin 4) :
    (RamPrim.memWrite r s).apply x (t.bank a b u v) =
      (t.write ((t.bank a b u v).reg s) ((t.bank a b u v).reg r)).bank a b u v := rfl

private theorem read_bank (x : List Bool) (t : RamTape) (a b u v : ℕ) (r s : Fin 4) :
    (RamPrim.memRead r s).apply x (t.bank a b u v) =
      (t.bank a b u v).put r (memOfOnes t.heap ((t.bank a b u v).reg s)).toNat := by
  change _ = (t.bank a b u v).put r (decide (_ ∈ t.heap)).toNat
  by_cases h : (t.bank a b u v).reg s ∈ t.heap <;> simp_all [RamPrim.apply, RamTape.bank]

private theorem apply_inc (x : List Bool) (d : RamData) (r : Fin 4) :
    (RamPrim.inc r).apply x d = d.put r (d.reg r + 1) := rfl

private theorem apply_shr (x : List Bool) (d : RamData) (r : Fin 4) :
    (RamPrim.shr r).apply x d = d.put r (d.reg r / 2) := rfl

private theorem apply_zero (x : List Bool) (d : RamData) (r : Fin 4) :
    (RamPrim.zero r).apply x d = d.put r 0 := rfl

/-- Store the natural number in register `0` into the self-delimited heap slot starting at
address register `1`, preserving register `2`. -/
@[expose] def stmtStoreSlot : Stmt := (primList [.zero 3, .inc 3]).seq
  ((Stmt.whileNonZero 0 (primList [.memWrite 3 1, .inc 1, .memWrite 0 1, .inc 1, .shr 0])).seq
    (.emit (.memWrite 0 1)))

private theorem store_loop {x : List Bool} {addr : ℕ} (t : RamTape) (a p u : ℕ)
    (h : p + 2 * a.size < addr) :
    let body := primList [.memWrite 3 1, .inc 1, .memWrite 0 1, .inc 1, .shr 0]
    ∃ t' : RamTape, Exec x addr (.whileNonZero 0 body) (t.bank a p u 1)
      (t'.bank 0 (p + 2 * a.size) u 1) false (5 + 26 * a.size) ∧
      t'.write (p + 2 * a.size) 0 = writeSlotBits t p a.bits := by
  induction a using Nat.binaryRec' generalizing t p with
  | zero =>
    refine ⟨t, ?_, rfl⟩
    exact Exec.exitLoop (t := .zero 0) (on := false) (by simp [RamTest.holds])
  | bit b n hn ih =>
    have hp := Nat.bit_ne_zero_iff.mpr hn
    have hs := Nat.size_bit hp
    let t' := (t.write p 1).write (p + 1) b.toNat
    have hw : (t.write p 1).write (p + 1) (Nat.bit b n) = t' := by
      simp [t', RamTape.write, writeOnes, Nat.bit_mod_two]; cases b <;> rfl
    have op : Exec x addr (primList [.memWrite 3 1, .inc 1, .memWrite 0 1, .inc 1, .shr 0])
        (t.bank (Nat.bit b n) p u 1) (t'.bank n (p + 2) u 1) false 20 := by
      apply straight
      · simp only [primAccess, RamPrim.addressOk, write_bank, bank_get1, bank_get3,
          apply_inc, bank_put1, true_and, and_true]
        omega
      · simp only [primResult, write_bank, bank_get1, bank_get3, bank_get0, apply_inc, apply_shr,
          bank_put1, bank_put0, Nat.bit_div_two, hw]
    obtain ⟨fin, loop, finEq⟩ := ih t' (p + 2) (by omega)
    have g := Exec.nextLoop (t := .zero 0) (on := false) (by simp [RamTest.holds, hp]) op loop
    refine ⟨fin, ?_, ?_⟩
    · simpa [Stmt.whileNonZero, hs, Nat.mul_add, Nat.add_left_comm, Nat.add_comm, Nat.add_assoc]
        using g
    · rw [Nat.bits_append_bit n b hn, writeSlotBits, show p + 2 * (Nat.bit b n).size =
          p + 2 + 2 * n.size by omega]
      exact finEq

/-- `stmtStoreSlot` writes `a.bits` at slot `p` in at most `17 + 26 * a.size`
steps whenever `p + 2 * a.size < addr`. -/
theorem stmtStoreSlot_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a p u v : ℕ)
    (h : p + 2 * a.size < addr) : Exec x addr stmtStoreSlot (t.bank a p u v)
      ((writeSlotBits t p a.bits).bank 0 (p + 2 * a.size) u 1) false (17 + 26 * a.size) := by
  have init : Exec x addr (primList [.zero 3, .inc 3]) (t.bank a p u v)
      (t.bank a p u 1) false 8 := by
    apply straight <;> simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply]
  obtain ⟨tail, loop, eqn⟩ := store_loop (x := x) (addr := addr) t a p u h
  have op := Exec.emit (x := x) (addr := addr) (.memWrite 0 1) (tail.bank 0 (p + 2 * a.size) u 1) h
  simp only [write_bank, bank_get0, bank_get1, eqn] at op
  exact (init.seq (loop.seq op)).weaken (by omega)

/-- Loop body for scanning a self-delimited heap slot: reads the value bit at `r1 + 1`, pushes
it onto the sentinel stack in `r2`, and prefetches the next presence bit at `r1 + 2`. -/
@[expose] def slotReadBody : Stmt := (primList [.inc 1, .memRead 3 1]).seq
  ((stmtPushBit 2 3).seq (primList [.inc 1, .memRead 3 1]))

private theorem load_loop {x : List Bool} {addr : ℕ} (t : RamTape) (p : ℕ) (bs acc : List Bool)
    (u : ℕ) (h : SlotAt t.heap p bs) (ha : p + 2 * bs.length < addr) :
    Exec x addr (.whileNonZero 3 slotReadBody)
      (t.bank u p (bitStack acc) (memOfOnes t.heap p).toNat)
      (t.bank u (p + 2 * bs.length) (bitStack (bs.reverse ++ acc)) 0) false
      (5 + 36 * bs.length) := by
  induction bs generalizing p acc with
  | nil =>
    change memOfOnes t.heap p = false at h
    simpa [h, Stmt.whileNonZero] using (Exec.exitLoop (x := x) (addr := addr) (t := .zero 3)
      (on := false) (d := t.bank u p (bitStack acc) 0) (a := slotReadBody)
      (by simp [RamTest.holds]))
  | cons b bs ih =>
    obtain ⟨hp, hb, hs⟩ := h
    simp only [List.length_cons] at ha
    rw [hp]
    have read (k q v : ℕ) (hk : k + 1 < addr) :
        Exec x addr (primList [.inc 1, .memRead 3 1]) (t.bank u k q v)
          (t.bank u (k + 1) q (memOfOnes t.heap (k + 1)).toNat) false 8 := by
      apply straight
      · simpa [primAccess, RamPrim.addressOk, RamPrim.apply] using hk
      · simp only [primResult, read_bank, apply_inc, bank_get1, bank_put1, bank_put3]
    have r := read p (bitStack acc) 1 (by omega)
    rw [hb] at r
    have push := stmtPushBit_exec (x := x) (addr := addr)
      (t.bank u (p + 1) (bitStack acc) b.toNat) 2 3
    have hb' : b.toNat.bodd = b := by cases b <;> rfl
    simp only [bank_get2, bank_get3, hb', bank_put2] at push
    have op := r.seq (push.seq (read (p + 1) (bitStack (b :: acc)) b.toNat (by omega)))
    have tail := ih (p + 2) (b :: acc) hs (by omega)
    have g := Exec.nextLoop (t := .zero 3) (on := false) (by simp [RamTest.holds]) op tail
    simpa [slotReadBody, Stmt.whileNonZero, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm,
      Nat.add_comm] using g

/-- Load the natural number stored at self-delimited heap slot `r1` into register `0`, returning
`(a, 1, 0, 0)`. -/
@[expose] def stmtLoadSlot : Stmt := (primList [.zero 2, .inc 2, .memRead 3 1]).seq
  ((Stmt.whileNonZero 3 slotReadBody).seq ((primList [.mov 1 2, .zero 0]).seq stmtDrain))

/-- `stmtLoadSlot` recovers `a` from a valid slot at `p` in at most
`38 + 64 * a.size` physical steps without mutating the tape. -/
theorem stmtLoadSlot_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a p v u w : ℕ)
    (hs : SlotAt t.heap p a.bits) (ha : p + 2 * a.size < addr) :
    Exec x addr stmtLoadSlot (t.bank v p u w) (t.bank a 1 0 0) false (38 + 64 * a.size) := by
  have init : Exec x addr (primList [.zero 2, .inc 2, .memRead 3 1]) (t.bank v p u w)
      (t.bank v p (bitStack []) (memOfOnes t.heap p).toNat) false 12 := by
    apply straight
    · simp [primAccess, RamPrim.addressOk, RamPrim.apply]; omega
    · simp only [primResult, read_bank, apply_zero, apply_inc, bank_get1, bank_get2, bank_put2,
        bank_put3]
      rfl
  have loop := load_loop (x := x) (addr := addr) t p a.bits [] v hs (by rwa [Nat.size_eq_bits_len])
  simp only [List.append_nil, Nat.size_eq_bits_len] at loop
  have setup : Exec x addr (primList [.mov 1 2, .zero 0])
      (t.bank v (p + 2 * a.size) (bitStack a.bits.reverse) 0)
      (t.bank 0 (bitStack a.bits.reverse) (bitStack a.bits.reverse) 0) false 8 := by
    apply straight <;> simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply]
  have drain := stmtDrain_exec (x := x) (addr := addr) t a.bits.reverse 0
    (bitStack a.bits.reverse) 0
  rw [appendBits_reverse_bits, List.length_reverse, Nat.size_eq_bits_len] at drain
  exact (init.seq (loop.seq (setup.seq drain))).weaken (by omega)

/-- Output of one single-bit ripple-carry gate column: emitted output digit and next carry/borrow
bit. -/
structure RamColumn where
  digit : Bool
  carry : Bool

/-- Compile a boolean choice on the low bit of register `r` into a two-way branch. -/
@[expose] def parityCase (r : Fin 4) (f : Bool → Stmt) : Stmt := .ifOdd r (f true) (f false)

private theorem parity_exec {x : List Bool} {addr k : ℕ} {d e : RamData} (r : Fin 4)
    (f : Bool → Stmt) (h : Exec x addr (f (d.reg r).bodd) d e false k) :
    Exec x addr (parityCase r f) d e false (6 + k) := by
  apply Exec.branch
  have hm := Nat.mod_two_of_bodd (d.reg r)
  cases hb : (d.reg r).bodd <;> simpa [RamTest.holds, hm, hb] using h

private theorem branch_yes {x : List Bool} {addr k : ℕ} {d e : RamData} {t : RamTest}
    {a b : Stmt} (ht : t.holds d = true) (h : Exec x addr a d e false k) :
    Exec x addr (.branch t a b) d e false (6 + k) := .branch (by simpa [ht] using h)

private theorem branch_no {x : List Bool} {addr k : ℕ} {d e : RamData} {t : RamTest}
    {a b : Stmt} (ht : t.holds d = false) (h : Exec x addr b d e false k) :
    Exec x addr (.branch t a b) d e false (6 + k) := .branch (by simpa [ht] using h)

/-- Emit one straight-line leaf for column result `z`: pushes `z.digit` onto stack register `2`,
encodes `2 + z.carry` into control register `3`, and shifts operands `0` and `1` right. -/
@[expose] def columnLeaf (z : RamColumn) : Stmt := primList
  ([.shl 2] ++ (if z.digit then [.inc 2] else []) ++ [.zero 3, .inc 3, .inc 3] ++
    (if z.carry then [.inc 3] else []) ++ [.shr 0, .shr 1])

/-- Compile a three-input single-bit gate `g` into an eight-leaf branch tree inspecting the low
bits of registers `0`, `1`, and `3` without any heap lookup. -/
@[expose] def columnCode (g : Bool → Bool → Bool → RamColumn) : Stmt :=
  parityCase 0 fun a ↦ parityCase 1 fun b ↦ parityCase 3 fun c ↦ columnLeaf (g a b c)

private theorem leaf_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) (z : RamColumn) :
    Exec x addr (columnLeaf z) (t.bank a b u v)
      (t.bank (a / 2) (b / 2) (Nat.bit z.digit u) (2 + z.carry.toNat)) false 32 := by
  obtain ⟨bit, carry⟩ := z
  cases bit <;> cases carry <;> unfold columnLeaf <;> simp only [↓reduceIte, Bool.false_eq_true]
  all_goals
    apply Exec.weaken (straight _ _) (by decide)
    · trivial
    · simp [primResult, RamPrim.apply, Nat.bit]

private theorem column_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u : ℕ) (c : Bool)
    (g : Bool → Bool → Bool → RamColumn) :
    let z := g a.bodd b.bodd c
    Exec x addr (columnCode g) (t.bank a b u (2 + c.toNat))
      (t.bank (a / 2) (b / 2) (Nat.bit z.digit u) (2 + z.carry.toNat)) false 50 := by
  have hc : (2 + c.toNat).bodd = c := by cases c <;> rfl
  unfold columnCode
  apply parity_exec (k := 44)
  apply parity_exec (k := 38)
  apply parity_exec (k := 32)
  simpa only [bank_get0, bank_get1, bank_get3, hc] using
    leaf_exec t a b u (2 + c.toNat) (g a.bodd b.bodd c)

/-- Termination probe for `columnLoop`: when both operand registers `0` and `1` are zero, moves
the carry bit from register `3` into register `0` and clears `3` to exit the loop. -/
@[expose] def columnTest : Stmt := .ifZero 0 (.ifZero 1
  (.ifOdd 3 (primList [.inc 0, .zero 3]) (.emit (.zero 3))) .skip) .skip

/-- Logical state produced by `columnTest`: exits with `(c.toNat, 0, u, 0)` when `a = b = 0`,
and keeps `(a, b, u, 2 + c.toNat)` active otherwise. -/
@[expose] def columnState (t : RamTape) (a b u : ℕ) (c : Bool) : RamData :=
  if a = 0 ∧ b = 0 then t.bank c.toNat 0 u 0 else t.bank a b u (2 + c.toNat)

private theorem columnTest_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u : ℕ) (c : Bool) :
    Exec x addr columnTest (t.bank a b u (2 + c.toNat)) (columnState t a b u c) false 26 := by
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      cases c with
      | false =>
        have e := Exec.emit (x := x) (addr := addr) (.zero 3) (t.bank 0 0 u 2) trivial
        simp only [RamPrim.apply, bank_put3] at e
        exact (branch_yes (t := .zero 0) rfl (branch_yes (t := .zero 1) rfl
          (branch_no (t := .odd 3) (by simp [RamTest.holds]) e))).weaken (by decide)
      | true =>
        have e : Exec x addr (primList [.inc 0, .zero 3]) (t.bank 0 0 u 3) (t.bank 1 0 u 0)
            false 8 := by apply straight <;> simp [primAccess, RamPrim.addressOk, primResult,
              RamPrim.apply]
        exact branch_yes (t := .zero 0) rfl (branch_yes (t := .zero 1) rfl
          (branch_yes (t := .odd 3) (by simp [RamTest.holds]) e))
    · simp only [columnState, hb, and_false, ↓reduceIte]
      exact (branch_yes (t := .zero 0) rfl (branch_no (t := .zero 1)
        (by simp [RamTest.holds, hb]) (.skip _))).weaken (by decide)
  · simp only [columnState, ha, false_and, ↓reduceIte]
    exact (branch_no (t := .zero 0) (by simp [RamTest.holds, ha]) (.skip _)).weaken (by decide)

/-- Little-endian evaluation trace of a single-bit gate `g` across all significant columns of
operands `a, b` with incoming carry `c`, producing output bit vector and final carry `f`. -/
inductive ColumnTrace (g : Bool → Bool → Bool → RamColumn) :
    ℕ → ℕ → Bool → List Bool → Bool → Prop where
  | done (c) : ColumnTrace g 0 0 c [] c
  | bit {a b c bs f} : ColumnTrace g (a / 2) (b / 2) (g a.bodd b.bodd c).carry bs f →
      ColumnTrace g a b c ((g a.bodd b.bodd c).digit :: bs) f

/-- Main ripple loop iterating `columnCode g; columnTest` while control register `3` is nonzero. -/
@[expose] def columnLoop (g : Bool → Bool → Bool → RamColumn) : Stmt :=
  .whileNonZero 3 ((columnCode g).seq columnTest)

private theorem columnLoop_exec {x : List Bool} {addr : ℕ} (t : RamTape)
    (g : Bool → Bool → Bool → RamColumn) (a b : ℕ) (c : Bool) (acc : List Bool) :
    ∃ bits f, ColumnTrace g a b c bits f ∧ bits.length ≤ a.size + b.size ∧
      Exec x addr (columnLoop g) (columnState t a b (bitStack acc) c)
        (t.bank f.toNat 0 (bitStack (bits.reverse ++ acc)) 0)
        false (5 + 82 * (a.size + b.size)) := by
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    refine ⟨[], c, .done _, by simp, ?_⟩
    exact Exec.exitLoop (t := .zero 3) (on := false) (by simp [columnState, RamTest.holds])
  · let z := g a.bodd b.bodd c
    have sd : (a / 2).size + (b / 2).size < a.size + b.size := by
      by_cases ha : a = 0
      · subst a
        have hb : b ≠ 0 := fun hb ↦ h ⟨rfl, hb⟩
        have := size_half hb
        simp_all
      · have := size_half ha
        have hs := Nat.size_le_size (Nat.div_le_self b 2)
        omega
    obtain ⟨bs, f, ht, hl, tail⟩ := columnLoop_exec (x := x) (addr := addr) t g (a / 2) (b / 2)
      z.carry (z.digit :: acc)
    have step := (column_exec (x := x) (addr := addr) t a b (bitStack acc) c g).seq
      (columnTest_exec t (a / 2) (b / 2) (bitStack (z.digit :: acc)) z.carry)
    have run := Exec.nextLoop (t := .zero 3) (on := false)
      (by simp [RamTest.holds]) step tail
    refine ⟨z.digit :: bs, f, .bit ht, by simp only [List.length_cons]; omega, ?_⟩
    simpa [columnLoop, Stmt.whileNonZero, columnState, h] using
      run.weaken (show 6 + (50 + 26) + _ ≤ 5 + 82 * (a.size + b.size) by omega)
termination_by a.size + b.size

/-- Initialize the column stack (`r2 := 1`) and zero carry (`r3 := 2`) and run `columnLoop g` on
operands `(r0, r1)`. -/
@[expose] def stmtRipple (g : Bool → Bool → Bool → RamColumn) : Stmt :=
  (primList [.zero 2, .inc 2, .zero 3, .inc 3, .inc 3]).seq (columnTest.seq (columnLoop g))

private theorem ripple_exec {x : List Bool} {addr : ℕ} (t : RamTape)
    (g : Bool → Bool → Bool → RamColumn) (a b u v : ℕ) :
    ∃ bits f, ColumnTrace g a b false bits f ∧ bits.length ≤ a.size + b.size ∧
      Exec x addr (stmtRipple g) (t.bank a b u v) (t.bank f.toNat 0 (bitStack bits.reverse) 0)
        false (51 + 82 * (a.size + b.size)) := by
  have init : Exec x addr (primList [.zero 2, .inc 2, .zero 3, .inc 3, .inc 3]) (t.bank a b u v)
      (t.bank a b (bitStack []) 2) false 20 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply, bitStack]
  obtain ⟨bs, f, ht, hl, loop⟩ := columnLoop_exec (x := x) (addr := addr) t g a b false []
  have tr := init.seq ((columnTest_exec t a b (bitStack []) false).seq loop)
  exact ⟨bs, f, ht, hl, by simpa [stmtRipple, ← Nat.add_assoc] using tr⟩

/-- Full-adder column gate: sum digit and carry-out for input bits `(a, b, c)`. -/
@[expose] def addGate (a b c : Bool) : RamColumn :=
  ⟨(a != b) != c, (a && b) || ((a != b) && c)⟩

/-- Full-subtractor column gate: difference digit and borrow-out for `(a, b, borrow)`. -/
@[expose] def subGate (a b c : Bool) : RamColumn :=
  ⟨(a != b) != c, (!a && b) || ((a == b) && c)⟩

/-- Bitwise XOR column gate (always emitting carry `false`). -/
@[expose] def xorGate (a b _ : Bool) : RamColumn := ⟨a != b, false⟩

/-- Natural-number value of a little-endian bit vector (trailing `false` bits permitted). -/
@[expose] def lowValue : List Bool → ℕ
  | [] => 0
  | b :: bs => Nat.bit b (lowValue bs)

private theorem lowValue_lt (bs : List Bool) : lowValue bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [lowValue, Nat.bit_val, List.length_cons, Nat.pow_succ]
    cases b <;> simp_all <;> omega

private theorem merge_high (bs : List Bool) (a : ℕ) :
    appendBits a bs.reverse = lowValue bs + 2 ^ bs.length * a := by
  induction bs with
  | nil => simp [appendBits, lowValue]
  | cons b bs ih =>
    rw [List.reverse_cons, appendBits_append, ih]
    change Nat.bit b _ = Nat.bit b _ + _
    rw [Nat.bit_val, Nat.bit_val, List.length_cons, Nat.pow_succ]
    ring

private theorem add_gate_val (a b c : Bool) :
    (addGate a b c).digit.toNat + 2 * (addGate a b c).carry.toNat = a.toNat + b.toNat + c.toNat :=
  by cases a <;> cases b <;> cases c <;> rfl

private theorem sub_gate_val (a b c : Bool) :
    (subGate a b c).digit.toNat + b.toNat + c.toNat = a.toNat + 2 * (subGate a b c).carry.toNat :=
  by cases a <;> cases b <;> cases c <;> rfl

private theorem split_nat (n : ℕ) : 2 * (n / 2) + n.bodd.toNat = n :=
  (Nat.bit_val _ _).symm.trans (Nat.bit_bodd_div2 n)

private theorem add_trace {a b : ℕ} {c f : Bool} {bs : List Bool}
    (h : ColumnTrace addGate a b c bs f) : lowValue bs + 2 ^ bs.length * f.toNat =
      a + b + c.toNat := by
  induction h with
  | done c => simp [lowValue]
  | @bit a b c bs f _ ih =>
    rw [lowValue, Nat.bit_val, List.length_cons, Nat.pow_succ, Nat.mul_right_comm]
    have hp := add_gate_val a.bodd b.bodd c
    have ha := split_nat a
    have hb := split_nat b
    omega

private theorem sub_trace {a b : ℕ} {c f : Bool} {bs : List Bool}
    (h : ColumnTrace subGate a b c bs f) : lowValue bs + b + c.toNat =
      a + 2 ^ bs.length * f.toNat := by
  induction h with
  | done c => simp [lowValue]
  | @bit a b c bs f _ ih =>
    rw [lowValue, Nat.bit_val, List.length_cons, Nat.pow_succ, Nat.mul_right_comm]
    have hp := sub_gate_val a.bodd b.bodd c
    have ha := split_nat a
    have hb := split_nat b
    omega

private theorem xor_trace {a b : ℕ} {c f : Bool} {bs : List Bool}
    (h : ColumnTrace xorGate a b c bs f) : lowValue bs = a ^^^ b := by
  induction h with
  | done => rfl
  | @bit a b c bs f _ ih =>
    rw [lowValue, ih]
    exact (Nat.xor_bit a.bodd a.div2 b.bodd b.div2).symm.trans (by rw [Nat.bit_bodd_div2,
      Nat.bit_bodd_div2])

/-- Drain the reversed column stack from register `2` below the high carry in register `0`. -/
@[expose] def finishColumns : Stmt := (.emit (.mov 1 2) : Stmt).seq stmtDrain

private theorem finish_exec {x : List Bool} {addr : ℕ} (t : RamTape) (bs : List Bool) (h : ℕ) :
    Exec x addr finishColumns (t.bank h 0 (bitStack bs.reverse) 0)
      (t.bank (lowValue bs + 2 ^ bs.length * h) 1 0 0) false (17 + 28 * bs.length) := by
  have mov := Exec.emit (x := x) (addr := addr) (.mov 1 2) (t.bank h 0 (bitStack bs.reverse) 0)
    trivial
  simp only [RamPrim.apply, bank_get2, bank_put1] at mov
  simpa [finishColumns, merge_high, ← Nat.add_assoc] using
    mov.seq (stmtDrain_exec t bs.reverse h (bitStack bs.reverse) 0)

/-- Uniform step budget `100 + 110 * (a.size + b.size)` shared by ripple-carry addition,
subtraction, XOR, comparison, and trial subtraction (linear in operand bit widths). -/
@[expose] def rippleClock (a b : ℕ) : ℕ := 100 + 110 * (a.size + b.size)

/-- Add unsigned registers `0` and `1`, returning `(a + b, 1, 0, 0)`. -/
@[expose] def stmtAdd : Stmt := (stmtRipple addGate).seq finishColumns

/-- `stmtAdd` computes `a + b` within the `rippleClock a b` step budget. -/
theorem stmtAdd_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtAdd (t.bank a b u v) (t.bank (a + b) 1 0 0) false (rippleClock a b) := by
  obtain ⟨bs, f, ht, hl, run⟩ := ripple_exec (x := x) (addr := addr) t addGate a b u v
  have finish := finish_exec (x := x) (addr := addr) t bs f.toNat
  rw [add_trace ht] at finish
  exact (run.seq finish).weaken (by unfold rippleClock; omega)

/-- Truncated unsigned subtraction `a - b` on registers `(0, 1)`, returning `(a - b, 1, 0, 0)`
(clamped to `0` on borrow). -/
@[expose] def stmtSub : Stmt := (stmtRipple subGate).seq
  (.ifZero 0 finishColumns (primList [.zero 0, .zero 1, .inc 1, .zero 2]))

/-- `stmtSub` computes truncated subtraction `a - b` within the `rippleClock a b` step budget. -/
theorem stmtSub_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtSub (t.bank a b u v) (t.bank (a - b) 1 0 0) false (rippleClock a b) := by
  obtain ⟨bs, f, ht, hl, run⟩ := ripple_exec (x := x) (addr := addr) t subGate a b u v
  have he := sub_trace ht
  have lo := lowValue_lt bs
  cases f with
  | false =>
    simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_zero] at he run
    have fin := finish_exec (x := x) (addr := addr) t bs 0
    simp only [Nat.mul_zero, Nat.add_zero, show lowValue bs = a - b by omega] at fin
    exact (run.seq (branch_yes (t := .zero 0) (by simp [RamTest.holds]) fin)).weaken (by
      unfold rippleClock; omega)
  | true =>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.mul_one] at he run
    have fin : Exec x addr (primList [.zero 0, .zero 1, .inc 1, .zero 2])
        (t.bank 1 0 (bitStack bs.reverse) 0) (t.bank (a - b) 1 0 0) false 16 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply,
        show a - b = 0 by omega]
    exact (run.seq (branch_no (t := .zero 0) (by simp [RamTest.holds]) fin)).weaken (by
      unfold rippleClock; omega)

/-- Bitwise XOR of registers `0` and `1`, returning `(a ^^^ b, 1, 0, 0)`. -/
@[expose] def stmtXor : Stmt :=
  (stmtRipple xorGate).seq ((.emit (.zero 0) : Stmt).seq finishColumns)

/-- `stmtXor` computes `a ^^^ b` within the `rippleClock a b` step budget. -/
theorem stmtXor_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtXor (t.bank a b u v) (t.bank (a ^^^ b) 1 0 0) false (rippleClock a b) := by
  obtain ⟨bs, f, ht, hl, run⟩ := ripple_exec (x := x) (addr := addr) t xorGate a b u v
  have z := Exec.emit (x := x) (addr := addr) (.zero 0) (t.bank f.toNat 0 (bitStack bs.reverse) 0)
    trivial
  simp only [RamPrim.apply, bank_put0] at z
  have fin := finish_exec (x := x) (addr := addr) t bs 0
  simp only [Nat.mul_zero, Nat.add_zero, xor_trace ht] at fin
  exact (run.seq (z.seq fin)).weaken (by unfold rippleClock; omega)

/-- Unsigned comparison of registers `(0, 1)`: returns `((a < b).toNat, (a = b).toNat, 0, 0)`. -/
@[expose] def stmtCmp : Stmt := (stmtRipple subGate).seq (.ifZero 0
  (finishColumns.seq (.ifZero 0 .skip (primList [.zero 0, .zero 1]))) (.emit (.zero 2)))

/-- `stmtCmp` decides `a < b` and `a = b` simultaneously in at most
`rippleClock a b` physical steps. -/
theorem stmtCmp_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtCmp (t.bank a b u v) (t.bank (decide (a < b)).toNat (decide (a = b)).toNat 0 0)
      false (rippleClock a b) := by
  obtain ⟨bs, f, ht, hl, run⟩ := ripple_exec (x := x) (addr := addr) t subGate a b u v
  have he := sub_trace ht
  have lo := lowValue_lt bs
  cases f with
  | true =>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.mul_one] at he run
    have fin := Exec.emit (x := x) (addr := addr) (.zero 2) (t.bank 1 0 (bitStack bs.reverse) 0)
      trivial
    simp only [RamPrim.apply, bank_put2] at fin
    simp only [decide_eq_true (show a < b by omega), decide_eq_false (show a ≠ b by omega),
      Bool.toNat_true, Bool.toNat_false]
    exact (run.seq (branch_no (t := .zero 0) (by simp [RamTest.holds]) fin)).weaken (by
      unfold rippleClock; omega)
  | false =>
    simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_zero] at he run
    have fin := finish_exec (x := x) (addr := addr) t bs 0
    simp only [Nat.mul_zero, Nat.add_zero] at fin
    simp only [decide_eq_false (show ¬ a < b by omega), Bool.toNat_false]
    by_cases hab : a = b
    · simp only [decide_eq_true hab, Bool.toNat_true]
      rw [show lowValue bs = 0 by omega] at fin
      exact (run.seq (branch_yes (t := .zero 0) (by simp [RamTest.holds]) (fin.seq
        (branch_yes (t := .zero 0) (by simp [RamTest.holds]) (.skip _))))).weaken (by
          unfold rippleClock; omega)
    · simp only [decide_eq_false hab, Bool.toNat_false]
      have clear : Exec x addr (primList [.zero 0, .zero 1]) (t.bank (lowValue bs) 1 0 0)
          (t.bank 0 0 0 0) false 8 := by
        apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
      exact (run.seq (branch_yes (t := .zero 0) (by simp [RamTest.holds]) (fin.seq
        (branch_no (t := .zero 0) (by simp [RamTest.holds, show lowValue bs ≠ 0 by omega]) clear)
        ))).weaken (by unfold rippleClock; omega)

/-- Decrement register `0` (clamped at `0`) by subtracting `1`, returning `(a - 1, 1, 0, 0)`. -/
@[expose] def stmtDec : Stmt := (primList [.zero 1, .inc 1]).seq stmtSub

/-- `stmtDec` computes `a - 1` in at most `218 + 110 * a.size` steps. -/
theorem stmtDec_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtDec (t.bank a b u v) (t.bank (a - 1) 1 0 0) false (218 + 110 * a.size) := by
  have ini : Exec x addr (primList [.zero 1, .inc 1]) (t.bank a b u v)
      (t.bank a 1 u v) false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  exact (ini.seq (stmtSub_exec t a 1 u v)).weaken (by simp [rippleClock, Nat.mul_add]; omega)

/-- Input-tape trit returned by bit-RAM opcode `8` at position `pos`: `0` for `false`, `1` for
`true`, and `2` past end of input. -/
@[expose] def inputTrit (x : List Bool) (pos : ℕ) : ℕ :=
  match x[pos]? with | none => 2 | some true => 1 | some false => 0

private theorem trit_cons {x : List Bool} {pos : ℕ} {b : Bool} {tl : List Bool}
    (h : x.drop pos = b :: tl) : inputTrit x pos = b.toNat := by
  have he : x[pos]? = some b := by rw [← List.head?_drop, h]; rfl
  cases b <;> simp [inputTrit, he]

private theorem trit_nil {x : List Bool} {pos : ℕ} (h : x.drop pos = []) : inputTrit x pos = 2 := by
  have he : x[pos]? = none := by rw [← List.head?_drop, h]; rfl
  simp [inputTrit, he]

private theorem input_advance {x : List Bool} {pos : ℕ} {b : Bool} {tl : List Bool}
    (h : x.drop pos = b :: tl) : x.drop (pos + 1) = tl := by
  rw [List.drop_add_one_eq_tail_drop, h]; rfl

private theorem apply_input (x : List Bool) (d : RamData) (r s : Fin 4) :
    (RamPrim.inRead r s).apply x d = d.put r (inputTrit x (d.reg s)) := rfl

/-- Scan leading `false` padding bits of an Elias-gamma codeword, doubling the unary counter in
register `2` per zero seen. -/
@[expose] def gammaScan : Stmt := .loop (.zero 3) true (primList [.inc 0, .shl 2, .inRead 3 0])

private theorem prefix_exec {x rest : List Bool} {addr : ℕ} (t : RamTape) (pos z u : ℕ)
    (h : x.drop pos = List.replicate z false ++ rest)
    (hr : inputTrit x (pos + z) ≠ 0) :
    Exec x addr gammaScan (t.bank pos 0 u (inputTrit x pos))
      (t.bank (pos + z) 0 (u * 2 ^ z) (inputTrit x (pos + z))) false (5 + 18 * z) := by
  induction z generalizing pos u with
  | zero =>
    simp only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] at hr ⊢
    exact Exec.exitLoop (t := .zero 3) (on := true) (by simp [RamTest.holds, hr])
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append] at h
    have hb := trit_cons h
    have op : Exec x addr (primList [.inc 0, .shl 2, .inRead 3 0])
        (t.bank pos 0 u (inputTrit x pos)) (t.bank (pos + 1) 0 (2 * u) (inputTrit x (pos + 1)))
        false 12 := by
      apply straight
      · trivial
      · simp only [primResult, apply_input, RamPrim.apply.eq_5, apply_inc, bank_get0, bank_put0,
          bank_get2, bank_put2, bank_put3]
    have tail := ih (pos + 1) (2 * u) (input_advance h) (by simpa [Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using hr)
    have run := Exec.nextLoop (t := .zero 3) (on := true) (by simp [RamTest.holds, hb]) op tail
    simpa [gammaScan, Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_add,
      Nat.add_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using run

/-- Consume one payload bit `b` of an Elias-gamma codeword into the shifted accumulator `v`
(which tracks decoded value minus one to avoid a final subtraction), advancing cursor `0` and
halving countdown register `2`. -/
@[expose] def payloadStep (b : Bool) : Stmt := primList
  ([.shl 1, .inc 1] ++ (if b then [.inc 1] else []) ++ [.inc 0, .shr 2])

/-- Abort path for truncated Elias-gamma payloads: clears registers `0, 1, 2` while leaving `2`
(EOF) in register `3` for `gammaStatus`. -/
@[expose] def gammaFail : Stmt := primList [.zero 0, .zero 1, .zero 2]

/-- Single payload-bit read step of `stmtReadGamma`: reads input trit at cursor `0` and branches
on `1` (bit `true`), `0` (bit `false`), or `2` (unexpected EOF). -/
@[expose] def payloadBody : Stmt := (.emit (.inRead 3 0) : Stmt).seq
  (.ifOdd 3 (payloadStep true) (.ifZero 3 (payloadStep false) gammaFail))

private theorem payload_read {x : List Bool} {addr : ℕ} (t : RamTape) (pos v ctrl prev : ℕ)
    (b : Bool) (h : inputTrit x pos = b.toNat) :
    Exec x addr payloadBody (t.bank pos v ctrl prev)
      (t.bank (pos + 1) (2 * v + 1 + b.toNat) (ctrl / 2) b.toNat) false 36 := by
  have rd := Exec.emit (x := x) (addr := addr) (.inRead 3 0) (t.bank pos v ctrl prev) trivial
  simp only [apply_input, bank_get0, bank_put3, h] at rd
  cases b with
  | true =>
    have op : Exec x addr (payloadStep true) (t.bank pos v ctrl 1)
        (t.bank (pos + 1) (2 * v + 1 + 1) (ctrl / 2) 1) false 20 := by
      apply straight <;> simp [primResult, primAccess, RamPrim.apply, RamPrim.addressOk]
    exact (rd.seq (branch_yes (t := .odd 3) (by simp [RamTest.holds]) op)).weaken (by decide)
  | false =>
    have op : Exec x addr (payloadStep false) (t.bank pos v ctrl 0)
        (t.bank (pos + 1) (2 * v + 1 + 0) (ctrl / 2) 0) false 16 := by
      apply straight <;> simp [primResult, primAccess, RamPrim.apply, RamPrim.addressOk]
    exact (rd.seq (branch_no (t := .odd 3) (by simp [RamTest.holds])
      (branch_yes (t := .zero 3) (by simp [RamTest.holds]) op))).weaken (by decide)

private theorem payload_eof {x : List Bool} {addr : ℕ} (t : RamTape) (pos v ctrl prev : ℕ)
    (h : inputTrit x pos = 2) :
    Exec x addr payloadBody (t.bank pos v ctrl prev) (t.bank 0 0 0 2) false 36 := by
  have rd := Exec.emit (x := x) (addr := addr) (.inRead 3 0) (t.bank pos v ctrl prev) trivial
  simp only [apply_input, bank_get0, bank_put3, h] at rd
  have err : Exec x addr gammaFail (t.bank pos v ctrl 2) (t.bank 0 0 0 2) false 12 := by
    apply straight <;> simp [primResult, primAccess, RamPrim.apply, RamPrim.addressOk]
  exact (rd.seq (branch_no (t := .odd 3) (by simp [RamTest.holds])
    (branch_no (t := .zero 3) (by simp [RamTest.holds]) err))).weaken (by decide)

-- Unary countdown representation: `0` when `n = 0`, and `2^(n - 1)` when `n ≥ 1`.
private def bitsRemaining (n : ℕ) := 2 ^ n / 2

private theorem remaining_succ (n : ℕ) : bitsRemaining (n + 1) = 2 ^ n := by
  simp [bitsRemaining, Nat.pow_succ]

private theorem payload_good {x rest : List Bool} {addr : ℕ} (t : RamTape) (bits : List Bool)
    (pos v : ℕ) (prev : Bool) (h : x.drop pos = bits ++ rest) : ∃ last : Bool,
    Exec x addr (.whileNonZero 2 payloadBody) (t.bank pos v (bitsRemaining bits.length) prev.toNat)
      (t.bank (pos + bits.length) (appendBits (v + 1) bits - 1) 0 last.toNat) false
      (5 + 42 * bits.length) := by
  induction bits generalizing pos v prev with
  | nil =>
    refine ⟨prev, ?_⟩
    simpa [Stmt.whileNonZero, appendBits, bitsRemaining] using (Exec.exitLoop (x := x)
      (addr := addr)
      (t := .zero 2) (on := false) (a := payloadBody) (d := t.bank pos v 0 prev.toNat)
      (by simp [RamTest.holds]))
  | cons b bs ih =>
    have op := payload_read (x := x) (addr := addr) t pos v (2 ^ bs.length) prev.toNat b
      (trit_cons h)
    obtain ⟨last, tail⟩ := ih (pos + 1) (2 * v + 1 + b.toNat) b (input_advance h)
    have run := Exec.nextLoop (t := .zero 2) (on := false)
      (by simp [RamTest.holds]) op tail
    have hv : Nat.bit b (v + 1) = 2 * v + 1 + b.toNat + 1 := by rw [Nat.bit_val]; omega
    refine ⟨last, ?_⟩
    simpa [Stmt.whileNonZero, remaining_succ, hv, Nat.mul_add, Nat.add_left_comm, Nat.add_comm,
      Nat.add_assoc] using run

private theorem payload_short {x : List Bool} {addr : ℕ} (t : RamTape) (bits : List Bool)
    (pos v width : ℕ) (prev : Bool) (h : x.drop pos = bits) (hs : bits.length < width) :
    Exec x addr (.whileNonZero 2 payloadBody) (t.bank pos v (bitsRemaining width) prev.toNat)
      (t.bank 0 0 0 2) false (47 + 42 * bits.length) := by
  induction bits generalizing pos v width prev with
  | nil =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show width ≠ 0 by omega)
    rw [remaining_succ]
    have op := payload_eof (x := x) (addr := addr) t pos v (2 ^ k) prev.toNat (trit_nil h)
    exact Exec.nextLoop (t := .zero 2) (on := false) (by simp [RamTest.holds])
      op (Exec.exitLoop (by simp [RamTest.holds]))
  | cons b bs ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show width ≠ 0 by omega)
    rw [remaining_succ]
    have op := payload_read (x := x) (addr := addr) t pos v (2 ^ k) prev.toNat b (trit_cons h)
    have tail := ih (pos + 1) (2 * v + 1 + b.toNat) k b (input_advance h) (by simpa using hs)
    have run := Exec.nextLoop (t := .zero 2) (on := false)
      (by simp [RamTest.holds]) op tail
    exact run.weaken (by simp; omega)

/-- Convert the final trit in register `3` (`0` or `1` on success, `2` on EOF abort) into a
canonical success flag (`1` on success, `0` on failure). -/
@[expose] def gammaStatus : Stmt := (.emit (.shr 3) : Stmt).seq
  (.ifZero 3 (.emit (.inc 3)) (.emit (.zero 3)))

private theorem status_good {x : List Bool} {addr : ℕ} (t : RamTape) (p v : ℕ) (prev : Bool) :
    Exec x addr gammaStatus (t.bank p v 0 prev.toNat) (t.bank p v 0 1) false 14 := by
  have sh := Exec.emit (x := x) (addr := addr) (.shr 3) (t.bank p v 0 prev.toNat) trivial
  have inc := Exec.emit (x := x) (addr := addr) (.inc 3) (t.bank p v 0 0) trivial
  have hp : prev.toNat / 2 = 0 := by cases prev <;> rfl
  simp only [RamPrim.apply, bank_get3, bank_put3, hp] at sh inc
  exact sh.seq (branch_yes (t := .zero 3) (by simp [RamTest.holds]) inc)

private theorem status_bad {x : List Bool} {addr : ℕ} (t : RamTape) :
    Exec x addr gammaStatus (t.bank 0 0 0 2) (t.bank 0 0 0 0) false 14 := by
  have sh := Exec.emit (x := x) (addr := addr) (.shr 3) (t.bank 0 0 0 2) trivial
  have z := Exec.emit (x := x) (addr := addr) (.zero 3) (t.bank 0 0 0 1) trivial
  simp only [RamPrim.apply, bank_get3, bank_put3] at sh z
  exact sh.seq (branch_no (t := .zero 3) (by simp [RamTest.holds]) z)

/-- Payload phase of `stmtReadGamma` entered immediately after finding the `true` delimiter. -/
@[expose] def gammaPayload : Stmt := (primList [.inc 0, .shr 2]).seq
  ((Stmt.whileNonZero 2 payloadBody).seq gammaStatus)

/-- Rejection path entered when `gammaScan` hits EOF before seeing a `true` delimiter: clears all
four registers to `(0, 0, 0, 0)`. -/
@[expose] def gammaReject : Stmt := primList [.zero 0, .zero 1, .zero 2, .zero 3]

/-- Parse one Elias-gamma natural number from the input tape starting at cursor register `0`:
returns `(nextPos, val, 0, 1)` on success and `(0, 0, 0, 0)` on malformed or truncated input. -/
@[expose] def stmtReadGamma : Stmt := (primList [.zero 1, .zero 2, .inc 2, .inRead 3 0]).seq
  (gammaScan.seq (.ifOdd 3 gammaPayload gammaReject))

-- Split any bit list into leading `false` padding followed by either `[]` or `true :: tl`.
private theorem split_padding (bs : List Bool) : ∃ z rest, bs = List.replicate z false ++ rest ∧
    (rest = [] ∨ ∃ tl, rest = true :: tl) := by
  induction bs with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons b bs ih =>
    cases b with
    | true => exact ⟨0, true :: bs, rfl, Or.inr ⟨bs, rfl⟩⟩
    | false =>
      obtain ⟨z, r, h, hr⟩ := ih
      exact ⟨z + 1, r, by simp [List.replicate_succ, h], hr⟩

/-- Exact post-state of `stmtReadGamma` at cursor `pos`: `(0, 0, 0, 0)` whenever `readGammaBits`
fails (including past EOF), and `(x.length - tail.length, v, 0, 1)` on `some (v, tail)`. -/
@[expose] def gammaReadResult (t : RamTape) (x : List Bool) (pos : ℕ) : RamData :=
  match readGammaBits (x.drop pos) with
  | none => t.bank 0 0 0 0
  | some (v, tail) => t.bank (x.length - tail.length) v 0 1

/-- `stmtReadGamma` reaches the state `gammaReadResult t x pos` in at most
`110 + 60 * x.length` physical steps. -/
theorem stmtReadGamma_exec {x : List Bool} {addr : ℕ} (t : RamTape) (pos a u v : ℕ) :
    Exec x addr stmtReadGamma (t.bank pos a u v) (gammaReadResult t x pos) false
      (110 + 60 * x.length) := by
  have init : Exec x addr (primList [.zero 1, .zero 2, .inc 2, .inRead 3 0])
      (t.bank pos a u v) (t.bank pos 0 1 (inputTrit x pos)) false 16 := by
    apply straight
    · trivial
    · simp [primResult, apply_zero, apply_inc, apply_input]
  obtain ⟨z, r, h, hr⟩ := split_padding (x.drop pos)
  have he : x.drop (pos + z) = r := by
    rw [← List.drop_drop, h, List.drop_left' (List.length_replicate ..)]
  have hl := congrArg List.length h
  simp only [List.length_drop, List.length_append, List.length_replicate] at hl
  rcases hr with rfl | ⟨tl, rfl⟩
  · have hb := trit_nil he
    have scan := prefix_exec (x := x) (addr := addr) t pos z 1 h (by omega)
    simp only [hb, Nat.one_mul] at scan
    have err : Exec x addr (primList [.zero 0, .zero 1, .zero 2, .zero 3])
        (t.bank (pos + z) 0 (2 ^ z) 2) (t.bank 0 0 0 0) false 16 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    have out := init.seq (scan.seq (branch_no (a := gammaPayload) (t := .odd 3)
      (by simp [RamTest.holds]) err))
    have hn : readGammaBits (x.drop pos) = none := by simp [h, readGammaBits]
    simpa [gammaReadResult, hn, stmtReadGamma, Stmt.ifOdd, gammaReject] using
      out.weaken (show 16 + (5 + 18 * z + (6 + 16)) ≤ 110 + 60 * x.length by omega)
  · have hb : inputTrit x (pos + z) = 1 := trit_cons he
    have scan := prefix_exec (x := x) (addr := addr) t pos z 1 h (by omega)
    simp only [hb, Nat.one_mul] at scan
    have pre : Exec x addr (primList [.inc 0, .shr 2]) (t.bank (pos + z) 0 (2 ^ z) 1)
        (t.bank (pos + z + 1) 0 (bitsRemaining z) 1) false 8 := by
      apply straight <;>
        simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply, bitsRemaining]
    have tlEq := input_advance he
    have ht := congrArg List.length tlEq
    simp only [List.length_drop, List.length_cons] at ht hl
    by_cases hz : z ≤ tl.length
    · have hlen : (tl.take z).length = z := by simp [hz]
      obtain ⟨last, body⟩ := payload_good (x := x) (addr := addr) t (tl.take z) (pos + z + 1) 0 true
        (rest := tl.drop z) (by simpa using tlEq)
      rw [hlen] at body
      have out := init.seq (scan.seq (branch_yes (t := .odd 3) (by simp [RamTest.holds])
        (pre.seq (body.seq (status_good t _ _ last))) (b := gammaReject)))
      unfold gammaReadResult
      rw [h, readGammaBits_replicate_false, ite_eq_left hz]
      have hc : x.length - (tl.drop z).length = pos + z + 1 + z := by rw [List.length_drop]; omega
      dsimp only
      rw [hc]
      exact out.weaken (by omega)
    · have body := payload_short (x := x) (addr := addr) t tl (pos + z + 1) 0 z true tlEq (by omega)
      have out := init.seq (scan.seq (branch_yes (t := .odd 3) (by simp [RamTest.holds])
        (pre.seq (body.seq (status_bad t))) (b := gammaReject)))
      unfold gammaReadResult
      rw [h, readGammaBits_replicate_false, ite_eq_right hz]
      exact out.weaken (by omega)

/-- Quantitative bounds on `gammaReadResult`: the advanced cursor and the decoded value's bit
length are both bounded above by `x.length`. -/
theorem gammaReadResult_bounds (t : RamTape) (x : List Bool) (pos : ℕ) :
    (gammaReadResult t x pos).reg 0 ≤ x.length ∧
      ((gammaReadResult t x pos).reg 1).size ≤ x.length := by
  obtain ⟨z, r, h, hr⟩ := split_padding (x.drop pos)
  rcases hr with rfl | ⟨tl, rfl⟩
  · simp [gammaReadResult, h, readGammaBits]
  · have hl := congrArg List.length h
    simp only [List.length_drop, List.length_append, List.length_replicate, List.length_cons] at hl
    unfold gammaReadResult
    rw [h, readGammaBits_replicate_false]
    by_cases hz : z ≤ tl.length
    · rw [ite_eq_left hz]
      have hsize := Nat.size_le_size (Nat.sub_le (appendBits 1 (tl.take z)) 1)
      rw [appendBits_size _ _ (by decide), Nat.size_one, List.length_take] at hsize
      exact ⟨Nat.sub_le .., by change (appendBits 1 (tl.take z) - 1).size ≤ _; omega⟩
    · rw [ite_eq_right hz]
      exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Update two dynamically chosen registers `r` and `s` simultaneously while leaving the rest of
`d` untouched. -/
@[expose] def RamData.pair (d : RamData) (r s : Fin 4) (a b : ℕ) : RamData := (d.put r a).put s b

/-- Reading the first register of `d.pair r s a b` yields `a` when `r ≠ s`. -/
@[simp] theorem pair_read_first {r s : Fin 4} (h : r ≠ s) (d : RamData) (a b : ℕ) :
    (d.pair r s a b).reg r = a := by simp [RamData.pair, h]

/-- Reading the second register of `d.pair r s a b` always yields `b`. -/
@[simp] theorem pair_read_second (r s : Fin 4) (d : RamData) (a b : ℕ) :
    (d.pair r s a b).reg s = b := by simp [RamData.pair]

/-- Updating the first register of `d.pair r s a b` replaces `a` when `r ≠ s`. -/
@[simp] theorem pair_write_first {r s : Fin 4} (h : r ≠ s) (d : RamData) (a b v : ℕ) :
    (d.pair r s a b).put r v = d.pair r s v b := by
  refine RamData.ext_regs ?_ rfl rfl
  intro j
  by_cases hr : j = r <;> by_cases hs : j = s <;> simp_all [RamData.pair, RamData.put]

/-- Updating the second register of `d.pair r s a b` replaces `b`. -/
@[simp] theorem pair_write_second (r s : Fin 4) (d : RamData) (a b v : ℕ) :
    (d.pair r s a b).put s v = d.pair r s a v := by simp [RamData.pair]

/-- Pack the natural word in register `r` onto the delimiter-tagged register stack in register
`s`, consuming `r` to `0`. -/
@[expose] def stmtPackWord (r s : Fin 4) : Stmt := (.emit (.shl s) : Stmt).seq
  (.whileNonZero r ((stmtPushBit s r).seq (primList [.shl s, .inc s, .shr r])))

private theorem pack_loop {x : List Bool} {addr : ℕ} (d : RamData) {r s : Fin 4} (h : r ≠ s)
    (a tail : ℕ) (acc : List Bool) :
    Exec x addr (.whileNonZero r ((stmtPushBit s r).seq (primList [.shl s, .inc s, .shr r])))
      (d.pair r s a (taggedBits tail acc)) (d.pair r s 0 (taggedBits tail (a.bits.reverse ++ acc)))
      false (5 + 32 * a.size) := by
  induction a using Nat.binaryRec' generalizing acc with
  | zero =>
    simpa [Stmt.whileNonZero] using (Exec.exitLoop (x := x) (addr := addr) (t := .zero r)
      (on := false) (a := (stmtPushBit s r).seq (primList [.shl s, .inc s, .shr r]))
      (d := d.pair r s 0 (taggedBits tail acc)) (by simp [RamTest.holds, h]))
  | bit b n hn ih =>
    have hp := Nat.bit_ne_zero_iff.mpr hn
    have p := stmtPushBit_exec (x := x) (addr := addr)
      (d.pair r s (Nat.bit b n) (taggedBits tail acc)) s r
    simp only [pair_read_first h, pair_read_second, Nat.bodd_bit, pair_write_second] at p
    have op : Exec x addr (primList [.shl s, .inc s, .shr r])
        (d.pair r s (Nat.bit b n) (Nat.bit b (taggedBits tail acc)))
        (d.pair r s n (taggedBits tail (b :: acc))) false 12 := by
      apply straight <;> simp [primAccess, primResult, RamPrim.apply, RamPrim.addressOk, taggedBits,
        h, Nat.bit_div_two]
    have g := Exec.nextLoop (t := .zero r) (on := false) (by simp [RamTest.holds, hp, h]) (p.seq op)
      (ih (b :: acc))
    simpa [Stmt.whileNonZero, Nat.bits_append_bit n b hn, Nat.size_bit hp, Nat.mul_add,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using g

/-- Execution contract for `stmtPackWord`: replaces `(a, tail)` in distinct registers `(r, s)`
with `(0, packedNat a tail)` in at most `9 + 32 * a.size` steps. -/
theorem stmtPackWord_exec {x : List Bool} {addr : ℕ} (d : RamData) {r s : Fin 4} (h : r ≠ s)
    (a tail : ℕ) : Exec x addr (stmtPackWord r s) (d.pair r s a tail)
      (d.pair r s 0 (packedNat a tail)) false (9 + 32 * a.size) := by
  have ini := Exec.emit (x := x) (addr := addr) (.shl s) (d.pair r s a tail) trivial
  simp only [RamPrim.apply, pair_read_second, pair_write_second] at ini
  simpa [stmtPackWord, packedNat, ← Nat.add_assoc] using ini.seq (pack_loop d h a tail [])

/-- Pop tagged bits from register `s` into register `r` until the even stop delimiter above
`tail` is reached. -/
@[expose] def stmtPopLoop (r s : Fin 4) : Stmt :=
  .whileOdd s ((.emit (.shr s) : Stmt).seq ((stmtPushBit r s).seq (.emit (.shr s))))

private theorem pop_loop {x : List Bool} {addr : ℕ} (d : RamData) {r s : Fin 4} (h : r ≠ s)
    (u tail : ℕ) (bs : List Bool) : Exec x addr (stmtPopLoop r s)
      (d.pair r s u (taggedBits tail bs))
      (d.pair r s (appendBits u bs) (2 * tail)) false (5 + 28 * bs.length) := by
  induction bs generalizing u with
  | nil => exact Exec.exitLoop (t := .odd s) (on := true) (by simp [RamTest.holds, taggedBits])
  | cons b bs ih =>
    have sh := Exec.emit (x := x) (addr := addr) (.shr s) (d.pair r s u (taggedBits tail (b :: bs)))
      trivial
    have div : taggedBits tail (b :: bs) / 2 = Nat.bit b (taggedBits tail bs) := by
      change (2 * Nat.bit b (taggedBits tail bs) + 1) / 2 = _
      omega
    simp only [RamPrim.apply, pair_read_second, pair_write_second, div] at sh
    have push := stmtPushBit_exec (x := x) (addr := addr)
      (d.pair r s u (Nat.bit b (taggedBits tail bs))) r s
    simp only [pair_read_first h, pair_read_second, pair_write_first h, Nat.bodd_bit] at push
    have op := Exec.emit (x := x) (addr := addr) (.shr s)
      (d.pair r s (Nat.bit b u) (Nat.bit b (taggedBits tail bs))) trivial
    simp only [RamPrim.apply, pair_read_second, pair_write_second, Nat.bit_div_two] at op
    have g := Exec.nextLoop (t := .odd s) (on := true) (by simp [RamTest.holds, taggedBits])
      (sh.seq (push.seq op)) (ih (Nat.bit b u))
    simpa [stmtPopLoop, Stmt.whileOdd, Nat.mul_add, Nat.add_comm, Nat.add_assoc,
      Nat.add_left_comm] using g

/-- Unpack the top natural word from register `s` into register `r`, restoring the underlying
word `tail` in `s`. -/
@[expose] def stmtUnpackWord (r s : Fin 4) : Stmt :=
  (.emit (.zero r) : Stmt).seq ((stmtPopLoop r s).seq (.emit (.shr s)))

/-- Execution contract for `stmtUnpackWord`: restores `(a, tail)` from `(u, packedNat a tail)`
in at most `13 + 28 * a.size` steps for distinct registers `r ≠ s`. -/
theorem stmtUnpackWord_exec {x : List Bool} {addr : ℕ} (d : RamData) {r s : Fin 4} (h : r ≠ s)
    (u a tail : ℕ) : Exec x addr (stmtUnpackWord r s) (d.pair r s u (packedNat a tail))
      (d.pair r s a tail) false (13 + 28 * a.size) := by
  have z := Exec.emit (x := x) (addr := addr) (.zero r) (d.pair r s u (packedNat a tail)) trivial
  simp only [RamPrim.apply, pair_write_first h] at z
  have loop := pop_loop (x := x) (addr := addr) d h 0 tail a.bits.reverse
  rw [appendBits_reverse_bits, List.length_reverse, Nat.size_eq_bits_len] at loop
  have sh := Exec.emit (x := x) (addr := addr) (.shr s) (d.pair r s a (2 * tail)) trivial
  simp only [RamPrim.apply, pair_read_second, pair_write_second,
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at sh
  exact (z.seq (loop.seq sh)).weaken (by omega)

/-- Shift `dst` left or right by one bit for each nonzero halving stage of the unary mask in
`ctrl`. -/
@[expose] def stmtMaskShift (ctrl dst : Fin 4) (left : Bool) : Stmt :=
  .whileNonZero ctrl (primList [if left then .shl dst else .shr dst, .shr ctrl])

/-- Logical value shifted left (`left = true`) or right (`left = false`) by `k` bits. -/
@[expose] def shiftValue (left : Bool) (v k : ℕ) := if left then v <<< k else v >>> k

private theorem maskShift_exec {x : List Bool} {addr : ℕ} (d : RamData) {r s : Fin 4} (h : r ≠ s)
    (left : Bool) (v k : ℕ) : Exec x addr (stmtMaskShift r s left) (d.pair r s (bitsRemaining k) v)
      (d.pair r s 0 (shiftValue left v k)) false (5 + 14 * k) := by
  induction k generalizing v with
  | zero =>
    cases left <;> exact Exec.exitLoop (t := .zero r) (on := false) (by
      simp [RamTest.holds, h, bitsRemaining])
  | succ k ih =>
    have step : Exec x addr (primList [if left then .shl s else .shr s, .shr r])
        (d.pair r s (2 ^ k) v) (d.pair r s (bitsRemaining k) (if left then 2 * v else v / 2))
        false 8 := by
      cases left <;> apply straight <;>
        simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply, bitsRemaining, h]
    have tail := ih (if left then 2 * v else v / 2)
    have g := Exec.nextLoop (t := .zero r) (on := false) (by simp [RamTest.holds, h]) step tail
    rw [remaining_succ]
    cases left <;> simpa [stmtMaskShift, Stmt.whileNonZero, shiftValue, Nat.shiftLeft_succ_inside,
      Nat.shiftRight_succ_inside, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      using g

/-- Square `2^k` in register `2` to `2^(2 * k)` using `k` left shifts driven by a copy of `2^k`
in register `3`, keeping total exponent-doubling cost linear in the final exponent `e`. -/
@[expose] def doubleExponent : Stmt := (primList [.mov 3 2, .shr 3]).seq (stmtMaskShift 3 2 true)

private theorem double_exponent_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b k v : ℕ) :
    Exec x addr doubleExponent (t.bank a b (2 ^ k) v) (t.bank a b (2 ^ (2 * k)) 0) false
      (13 + 14 * k) := by
  have setup : Exec x addr (primList [.mov 3 2, .shr 3]) (t.bank a b (2 ^ k) v)
      (t.bank a b (2 ^ k) (bitsRemaining k)) false 8 := by
    apply straight <;>
      simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply, bitsRemaining]
  have mask := maskShift_exec (x := x) (addr := addr) (t.bank a b 0 0) (r := 3) (s := 2)
    (by decide) true (2 ^ k) k
  simp only [RamData.pair, bank_put2, bank_put3] at mask
  simpa [doubleExponent, shiftValue, Nat.shiftLeft_eq_mul_pow, two_mul, Nat.pow_add,
    ← Nat.add_assoc]
    using setup.seq mask

/-- Loop body consuming one MSB-first tagged exponent bit from register `1` and updating `2^k` in
register `2` to `2^(2 * k + b)`. -/
@[expose] def powPrefixBody : Stmt := (.emit (.shr 1) : Stmt).seq (doubleExponent.seq
  ((Stmt.ifOdd 1 (.emit (.shl 2)) .skip).seq (.emit (.shr 1))))

private theorem powPrefix_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a k : ℕ) (bs : List Bool) :
    Exec x addr (.whileOdd 1 powPrefixBody) (t.bank a (taggedBits 0 bs) (2 ^ k) 0)
      (t.bank a 0 (2 ^ appendBits k bs) 0) false
      (5 + 40 * bs.length + 14 * (appendBits k bs - k)) := by
  induction bs generalizing k with
  | nil =>
    simpa [Stmt.whileOdd, appendBits, taggedBits] using (Exec.exitLoop (x := x) (addr := addr)
      (t := .odd 1) (on := true) (a := powPrefixBody) (d := t.bank a 0 (2 ^ k) 0)
      (by simp [RamTest.holds]))
  | cons b bs ih =>
    let next := Nat.bit b (taggedBits 0 bs)
    have pop := Exec.emit (x := x) (addr := addr) (.shr 1) (t.bank a (taggedBits 0 (b :: bs))
      (2 ^ k) 0) trivial
    have div : taggedBits 0 (b :: bs) / 2 = next := by change (2 * next + 1) / 2 = next; omega
    simp only [RamPrim.apply, bank_get1, bank_put1, div] at pop
    have twice := double_exponent_exec (x := x) (addr := addr) t a next k 0
    have extra : Exec x addr (.ifOdd 1 (.emit (.shl 2)) .skip) (t.bank a next (2 ^ (2 * k)) 0)
        (t.bank a next (2 ^ Nat.bit b k) 0) false 10 := by
      cases b with
      | true =>
        have sh := Exec.emit (x := x) (addr := addr) (.shl 2)
          (t.bank a next (2 ^ (2 * k)) 0) trivial
        simp only [RamPrim.apply, bank_get2, bank_put2] at sh
        apply branch_yes (k := 4) (t := .odd 1) (d := t.bank a next (2 ^ (2 * k)) 0)
          (by simp [RamTest.holds, next])
        simpa [Nat.bit, Nat.pow_succ, Nat.mul_comm] using sh
      | false =>
        exact (branch_no (t := .odd 1) (by simp [RamTest.holds, next])
          (Exec.skip _)).weaken (by decide)
    have sh := Exec.emit (x := x) (addr := addr) (.shr 1)
      (t.bank a next (2 ^ Nat.bit b k) 0) trivial
    simp only [RamPrim.apply, bank_get1, bank_put1, next, Nat.bit_div_two] at sh
    have op := pop.seq (twice.seq (extra.seq sh))
    have g := Exec.nextLoop (t := .odd 1) (on := true) (by simp [RamTest.holds, taggedBits])
      op (ih (Nat.bit b k))
    have mono (xs : List Bool) (z : ℕ) : z ≤ appendBits z xs := by
      induction xs generalizing z with
      | nil => rfl
      | cons j xs ih => exact (show z ≤ Nat.bit j z by rw [Nat.bit_val]; omega).trans (ih _)
    have hv := mono bs (Nat.bit b k)
    apply g.weaken
    simp only [List.length_cons, appendBits_cons, Nat.bit_val] at hv ⊢
    omega

/-- Construct the unary mask `2^e` in register `2` from binary exponent `e` in register `1`,
preserving register `0`. -/
@[expose] def stmtExponentMask : Stmt := (.emit (.zero 3) : Stmt).seq ((stmtPackWord 1 3).seq
  ((primList [.mov 1 3, .zero 3, .zero 2, .inc 2]).seq (.whileOdd 1 powPrefixBody)))

private theorem exponentMask_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a e u v : ℕ) :
    Exec x addr stmtExponentMask (t.bank a e u v) (t.bank a 0 (2 ^ e) 0) false
      (34 + 72 * e.size + 14 * e) := by
  have z := Exec.emit (x := x) (addr := addr) (.zero 3) (t.bank a e u v) trivial
  simp only [RamPrim.apply, bank_put3] at z
  have pack := stmtPackWord_exec (x := x) (addr := addr) (t.bank a 0 u 0) (r := 1) (s := 3)
    (by decide) e 0
  simp only [RamData.pair, bank_put1, bank_put3] at pack
  have init : Exec x addr (primList [.mov 1 3, .zero 3, .zero 2, .inc 2])
      (t.bank a 0 u (packedNat e 0)) (t.bank a (packedNat e 0) 1 0) false 16 := by
    apply straight <;> simp [primAccess, primResult, RamPrim.addressOk, RamPrim.apply]
  have tail := powPrefix_exec (x := x) (addr := addr) t a 0 e.bits.reverse
  rw [appendBits_reverse_bits, List.length_reverse, Nat.size_eq_bits_len] at tail
  exact (z.seq (pack.seq (init.seq tail))).weaken (by omega)

/-- Shift register `0` left or right by the exponent `e` in register `1`. Forming the shift
mask costs steps linear in `e`, not just in the bit length of `e`. -/
@[expose] def stmtShift (left : Bool) : Stmt := stmtExponentMask.seq
  ((.emit (.shr 2) : Stmt).seq (stmtMaskShift 2 0 left))

private theorem shift_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a e u v : ℕ) (left : Bool) :
    Exec x addr (stmtShift left) (t.bank a e u v) (t.bank (shiftValue left a e) 0 0 0) false
      (43 + 72 * e.size + 28 * e) := by
  have mask := exponentMask_exec (x := x) (addr := addr) t a e u v
  have sh := Exec.emit (x := x) (addr := addr) (.shr 2) (t.bank a 0 (2 ^ e) 0) trivial
  simp only [RamPrim.apply, bank_get2, bank_put2] at sh
  have run := maskShift_exec (x := x) (addr := addr) (t.bank 0 0 0 0) (r := 2) (s := 0)
    (by decide) left a e
  simp only [RamData.pair, bank_put2, bank_put0] at run
  exact (mask.seq (sh.seq run)).weaken (by omega)

/-- Spill-loop body writing register `3` to the odd-anchored slot starting at address `1`:
because every presence address is odd, writing `r2` to address `r2` sets the presence bit `1`
without needing a dedicated constant register, leaving registers `0` and `1` intact. -/
@[expose] def spillBody : Stmt := primList [.memWrite 2 2, .inc 2, .memWrite 3 2, .inc 2, .shr 3]

/-- Spill register `3` to the self-delimited call-frame slot at heap address `1`, leaving
registers `0` and `1` completely untouched. -/
@[expose] def stmtSpill : Stmt := (primList [.zero 2, .inc 2]).seq
  ((Stmt.whileNonZero 3 spillBody).seq (.emit (.memWrite 3 2)))

private theorem tape_write_congr (t : RamTape) (p : ℕ) {a b : ℕ} (h : a % 2 = b % 2) :
    t.write p a = t.write p b := by simp [RamTape.write, writeOnes, h]

private theorem spill_loop {x : List Bool} {addr : ℕ} (t : RamTape) (a b p w : ℕ)
    (hp : p % 2 = 1) (ha : p + 2 * w.size < addr) :
    ∃ t' : RamTape, Exec x addr (.whileNonZero 3 spillBody) (t.bank a b p w)
      (t'.bank a b (p + 2 * w.size) 0) false (5 + 26 * w.size) ∧
      t'.write (p + 2 * w.size) 0 = writeSlotBits t p w.bits := by
  induction w using Nat.binaryRec' generalizing t p with
  | zero =>
    exact ⟨t, Exec.exitLoop (t := .zero 3) (on := false) (by simp [RamTest.holds]), rfl⟩
  | bit bit w hn ih =>
    have hpos := Nat.bit_ne_zero_iff.mpr hn
    have hs := Nat.size_bit hpos
    let t' := (t.write p 1).write (p + 1) bit.toNat
    have hw : (t.write p p).write (p + 1) (Nat.bit bit w) = t' := by
      rw [tape_write_congr t p (b := 1) hp]
      apply tape_write_congr
      cases bit <;> simp
    have op : Exec x addr spillBody (t.bank a b p (Nat.bit bit w)) (t'.bank a b (p + 2) w)
        false 20 := by
      apply straight
      · simp only [primAccess, RamPrim.addressOk, write_bank, apply_inc, bank_get2, bank_put2,
          true_and, and_true]
        omega
      · simp only [primResult, write_bank, bank_get2, bank_get3, apply_inc, apply_shr,
          bank_put2, bank_put3, Nat.bit_div_two, hw]
    obtain ⟨fin, loop, hout⟩ := ih t' (p + 2) (by omega) (by omega)
    have run := Exec.nextLoop (t := .zero 3) (on := false) (by simp [RamTest.holds, hpos]) op loop
    have off : p + 2 * (Nat.bit bit w).size = p + 2 + 2 * w.size := by omega
    rw [off, Nat.bits_append_bit w bit hn, writeSlotBits]
    exact ⟨fin, run.weaken (by omega), hout⟩

/-- `stmtSpill` writes `w.bits` at slot `1` in at most `17 + 26 * w.size` steps
while preserving registers `0` and `1`. -/
theorem stmtSpill_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u w : ℕ)
    (h : 1 + 2 * w.size < addr) : Exec x addr stmtSpill (t.bank a b u w)
      ((writeSlotBits t 1 w.bits).bank a b (1 + 2 * w.size) 0) false (17 + 26 * w.size) := by
  have init : Exec x addr (primList [.zero 2, .inc 2]) (t.bank a b u w) (t.bank a b 1 w)
      false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  obtain ⟨tail, run, he⟩ := spill_loop (x := x) (addr := addr) t a b 1 w rfl h
  have op := Exec.emit (x := x) (addr := addr) (.memWrite 3 2) (tail.bank a b (1 + 2 * w.size) 0) h
  simp only [write_bank, bank_get2, bank_get3, he] at op
  exact (init.seq (run.seq op)).weaken (by omega)

/-- Drain the reversed spill stack in register `2` into register `3` while keeping register `0`
(the callee's return value) untouched. -/
@[expose] def reloadTail : Stmt := (.whileNonZero 1 ((stmtPushBit 3 2).seq
  (primList [.mov 2 1, .shr 1])))

private theorem reload_tail {x : List Bool} {addr : ℕ} (t : RamTape) (a v : ℕ) (bs : List Bool) :
    Exec x addr reloadTail (t.bank a (bitStack bs / 2) (bitStack bs) v)
      (t.bank a 0 1 (appendBits v bs)) false (5 + 28 * bs.length) := by
  induction bs generalizing v with
  | nil => exact Exec.exitLoop (t := .zero 1) (on := false) (by simp [RamTest.holds, bitStack])
  | cons b bs ih =>
    have p := stmtPushBit_exec (x := x) (addr := addr) (t.bank a (bitStack bs)
      (bitStack (b :: bs)) v) 3 2
    simp only [bank_get2, bank_get3, bitStack, Nat.bodd_bit, bank_put3] at p
    have sh : Exec x addr (primList [.mov 2 1, .shr 1])
        (t.bank a (bitStack bs) (bitStack (b :: bs)) (Nat.bit b v))
        (t.bank a (bitStack bs / 2) (bitStack bs) (Nat.bit b v)) false 8 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    have g := Exec.nextLoop (t := .zero 1) (on := false)
      (by simp [RamTest.holds, (bitStack_pos bs).ne'])
      (p.seq sh) (ih (Nat.bit b v))
    rw [List.length_cons, appendBits_cons, bitStack, Nat.bit_div_two]
    exact g.weaken (by omega)

/-- Reload the spilled call frame from heap address `1` back into register `3`, preserving
return register `0`. -/
@[expose] def stmtReload : Stmt := (primList [.zero 1, .inc 1, .zero 2, .inc 2, .memRead 3 1]).seq
  ((Stmt.whileNonZero 3 slotReadBody).seq ((primList [.mov 1 2, .shr 1]).seq reloadTail))

/-- `stmtReload` recovers `w` into register `3` in at most `38 + 64 * w.size`
steps while keeping register `0` intact. -/
theorem stmtReload_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v w : ℕ)
    (hs : SlotAt t.heap 1 w.bits) (ha : 1 + 2 * w.size < addr) : Exec x addr stmtReload
      (t.bank a b u v) (t.bank a 0 1 w) false (38 + 64 * w.size) := by
  have ini : Exec x addr (primList [.zero 1, .inc 1, .zero 2, .inc 2, .memRead 3 1])
      (t.bank a b u v) (t.bank a 1 (bitStack []) (memOfOnes t.heap 1).toNat) false 20 := by
    apply straight
    · simp [primAccess, RamPrim.addressOk, RamPrim.apply]; omega
    · simp [primResult, apply_zero, apply_inc, read_bank, bitStack]
  have loop := load_loop (x := x) (addr := addr) t 1 w.bits [] a hs (by rwa [Nat.size_eq_bits_len])
  simp only [List.append_nil, Nat.size_eq_bits_len] at loop
  have op : Exec x addr (primList [.mov 1 2, .shr 1])
      (t.bank a (1 + 2 * w.size) (bitStack w.bits.reverse) 0)
      (t.bank a (bitStack w.bits.reverse / 2) (bitStack w.bits.reverse) 0) false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  have tail := reload_tail (x := x) (addr := addr) t a 0 w.bits.reverse
  rw [appendBits_reverse_bits, List.length_reverse, Nat.size_eq_bits_len] at tail
  exact (ini.seq (loop.seq (op.seq tail))).weaken (by omega)

/-- Pack registers `1`, `2`, and `3` into register `3` while keeping `0` and `1` available for a
binary callee. -/
@[expose] def stmtSaveThree : Stmt := (stmtPackWord 2 3).seq
  ((.emit (.mov 2 1) : Stmt).seq (stmtPackWord 2 3))

/-- Single packed natural encoding the three saved registers `(b, u, v)`. -/
@[expose] def savedThree (b u v : ℕ) := packedNat b (packedNat u v)

private theorem saveThree_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtSaveThree (t.bank a b u v) (t.bank a b 0 (savedThree b u v)) false
      (22 + 32 * (u.size + b.size)) := by
  have pack (y w : ℕ) := stmtPackWord_exec (x := x) (addr := addr) (t.bank a b 0 0) (r := 2)
    (s := 3) (by decide) y w
  simp only [RamData.pair, bank_put2, bank_put3] at pack
  have mv := Exec.emit (x := x) (addr := addr) (.mov 2 1) (t.bank a b 0 (packedNat u v)) trivial
  simp only [RamPrim.apply, bank_get1, bank_put2] at mv
  exact ((pack u v).seq (mv.seq (pack b (packedNat u v)))).weaken (by omega)

/-- Unpack `savedThree b u v` from register `3` back into registers `(1, 2, 3)`. -/
@[expose] def stmtRestoreThree : Stmt := (stmtUnpackWord 1 3).seq (stmtUnpackWord 2 3)

private theorem restoreThree_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtRestoreThree (t.bank a 0 1 (savedThree b u v)) (t.bank a b u v) false
      (26 + 28 * (u.size + b.size)) := by
  have b₁ := stmtUnpackWord_exec (x := x) (addr := addr) (t.bank a 0 1 0) (r := 1) (s := 3)
    (by decide) 0 b (packedNat u v)
  have b₂ := stmtUnpackWord_exec (x := x) (addr := addr) (t.bank a b 0 0) (r := 2) (s := 3)
    (by decide) 1 u v
  simp only [RamData.pair, bank_put1, bank_put3] at b₁
  simp only [RamData.pair, bank_put2, bank_put3] at b₂
  exact (b₁.seq b₂).weaken (by omega)

/-- Call wrapper around a pure leaf `op`: packs and spills registers `(1, 2, 3)` to slot `1`,
invokes `op`, and reloads and restores `(1, 2, 3)` around the callee's return value in `r0`. -/
@[expose] def stmtCall (op : Stmt) : Stmt := stmtSaveThree.seq (stmtSpill.seq (op.seq
  (stmtReload.seq stmtRestoreThree)))

/-- Exact tape produced by spilling registers `(b, u, v)` at heap slot `1` during `stmtCall`. -/
@[expose] def callTape (t : RamTape) (b u v : ℕ) : RamTape :=
  writeSlotBits t 1 (savedThree b u v).bits

/-- Spilling a call frame to heap slot `1` leaves the output tape unchanged. -/
@[simp] theorem callTape_output (t : RamTape) (b u v : ℕ) : (callTape t b u v).output = t.output :=
  writeSlotBits_output ..

private theorem savedThree_size (b u v : ℕ) :
    (savedThree b u v).size ≤ 2 * b.size + 2 * u.size + v.size + 2 := by
  have h := packedNat_size_le b (packedNat u v)
  have h' := packedNat_size_le u v
  unfold savedThree
  omega

/-- `stmtCall` restores registers `1`, `2`, `3` after a tape-preserving leaf. The result is
in register `0`. The heap still contains the saved frame, recorded by `callTape`. -/
theorem stmtCall_exec {x : List Bool} {addr : ℕ} {op : Stmt} (t : RamTape) (a b u v out k : ℕ)
    (hd : t.heap.Nodup) (ha : 1 + 2 * (savedThree b u v).size < addr)
    (leaf : ∀ (t' : RamTape) w, ∃ i j l, Exec x addr op (t'.bank a b w 0) (t'.bank out i j l)
      false k) : Exec x addr (stmtCall op) (t.bank a b u v) ((callTape t b u v).bank out b u v)
      false (103 + 60 * (u.size + b.size) + 90 * (savedThree b u v).size + k) := by
  let w := savedThree b u v
  let t' := callTape t b u v
  have save := saveThree_exec (x := x) (addr := addr) t a b u v
  have spill := stmtSpill_exec (x := x) (addr := addr) t a b 0 w ha
  obtain ⟨i, j, l, exec⟩ := leaf t' (1 + 2 * w.size)
  have load := stmtReload_exec (x := x) (addr := addr) t' out i j l w
    (slotAt_writeSlotBits t hd ..) ha
  have pop := restoreThree_exec (x := x) (addr := addr) t' out b u v
  exact (save.seq (spill.seq (exec.seq (load.seq pop)))).weaken (by dsimp only [w]; omega)

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  have ha := Nat.size_le.mp (Nat.le_max_left a.size b.size)
  have hb := Nat.size_le.mp (Nat.le_max_right a.size b.size)
  rw [Nat.size_le, Nat.pow_succ]
  omega

/-- Heap trace of `stmtMulAcc`: each set bit of `n` calls the adder and spills a frame.
Zero bits require no spill. Each iteration doubles `b` and halves `n`. -/
@[expose] def mulTape (t : RamTape) (b u n : ℕ) : RamTape :=
  if h : n = 0 then t else
    mulTape (if n.bodd then callTape t b u n else t) (2 * b) u (n / 2)
termination_by n

/-- Shift-and-add multiplication leaves the output tape unchanged. -/
theorem mulTape_output (t : RamTape) (b u n : ℕ) : (mulTape t b u n).output = t.output := by
  rw [mulTape]
  split
  · rfl
  · rw [mulTape_output]
    cases n.bodd <;> simp [callTape, writeSlotBits_output]
termination_by n

/-- Multiply-accumulate loop: adds register `1` into accumulator `0` whenever multiplier `3` is
odd (via `stmtCall stmtAdd`), then doubles `1` and halves `3`, preserving register `2`. -/
@[expose] def stmtMulAcc : Stmt := .whileNonZero 3
  ((Stmt.ifOdd 3 (stmtCall stmtAdd) .skip).seq (primList [.shl 1, .shr 3]))

/-- Execution contract for `stmtMulAcc`: maps `(a, b, u, n)` to `(a + b * n, b <<< n.size, u, 0)`
in at most `5 + n.size * (1200 * (B + 1))` steps under the uniform width bound `B`. -/
theorem stmtMulAcc_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u n B : ℕ)
    (hd : t.heap.Nodup) (hb : max a.size b.size + n.size + u.size ≤ B)
    (ha : 12 * (B + 1) ≤ addr) : Exec x addr stmtMulAcc (t.bank a b u n)
      ((mulTape t b u n).bank (a + b * n) (b <<< n.size) u 0) false
      (5 + n.size * (1200 * (B + 1))) := by
  by_cases hn : n = 0
  · subst n
    simpa [stmtMulAcc, Stmt.whileNonZero, mulTape] using (Exec.exitLoop (x := x) (addr := addr)
      (t := .zero 3) (on := false) (d := t.bank a b u 0)
      (a := (Stmt.ifOdd 3 (stmtCall stmtAdd) .skip).seq (primList [.shl 1, .shr 3]))
      (by simp [RamTest.holds]))
  · let t' := if n.bodd then callTape t b u n else t
    let v := if n.bodd then a + b else a
    have hs := savedThree_size b u n
    have hd' : t'.heap.Nodup := by
      cases h : n.bodd <;> simp only [t', h, Bool.false_eq_true, ↓reduceIte]
      · exact hd
      · exact writeSlotBits_nodup t hd ..
    have f : Exec x addr (.ifOdd 3 (stmtCall stmtAdd) .skip) (t.bank a b u n) (t'.bank v b u n)
        false (1180 * (B + 1)) := by
      have hm := Nat.mod_two_of_bodd n
      cases h : n.bodd with
      | false =>
        simp only [t', v, h, Bool.false_eq_true, ↓reduceIte]
        exact (branch_no (t := .odd 3) (by simp [RamTest.holds, hm, h])
          (Exec.skip (t.bank a b u n))).weaken (by omega)
      | true =>
        have call := stmtCall_exec (x := x) (addr := addr) t a b u n (a + b) (rippleClock a b)
          hd (by omega) (fun tape w ↦ ⟨_, _, _, stmtAdd_exec tape a b w 0⟩)
        simpa [t', v, h, Stmt.ifOdd] using (branch_yes (t := .odd 3) (b := .skip)
          (by simp [RamTest.holds, hm, h]) call).weaken (l := 1180 * (B + 1)) (by
            unfold rippleClock; omega)
    have shift : Exec x addr (primList [.shl 1, .shr 3]) (t'.bank v b u n)
        (t'.bank v (2 * b) u (n / 2)) false 8 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    have hn' := size_half hn
    have vsize : v.size ≤ max a.size b.size + 1 := by
      cases h : n.bodd
      · simpa [v, h] using (Nat.le_max_left a.size b.size).trans (Nat.le_succ _)
      · simpa [v, h] using size_add_le a b
    have ht := size_twice_le b
    have tail := stmtMulAcc_exec (x := x) (addr := addr) t' v (2 * b) u (n / 2) B hd' (by omega) ha
    have run := Exec.nextLoop (t := .zero 3) (on := false) (by simp [RamTest.holds, hn])
      (f.seq shift) tail
    have eqv : v + 2 * b * (n / 2) = a + b * n := by
      have hh := congrArg (b * ·) (split_nat n)
      rw [Nat.mul_add] at hh
      cases h : n.bodd <;> simp only [v, h, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false,
        Bool.toNat_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hh ⊢ <;>
        nlinarith only [hh]
    rw [mulTape, dite_eq_right hn, hn', Nat.shiftLeft_succ_inside, ← eqv]
    apply run.weaken
    rw [Nat.succ_mul (n / 2).size]
    omega
termination_by n

/-- Unsigned multiplication of registers `(0, 1)`, returning `(a * b, 0, 0, 0)`. -/
@[expose] def stmtMul : Stmt := (primList [.mov 3 0, .zero 0, .zero 2]).seq
  (stmtMulAcc.seq (.emit (.zero 1)))

/-- With a duplicate-free heap, `stmtMul` computes `a * b` in at most `21 + B * (1200 * (B + 1))`
steps when `a.size + b.size ≤ B` and `12 * (B + 1) ≤ addr`. -/
theorem stmtMul_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v B : ℕ) (hd : t.heap.Nodup)
    (hb : a.size + b.size ≤ B) (ha : 12 * (B + 1) ≤ addr) :
    Exec x addr stmtMul (t.bank a b u v) ((mulTape t b 0 a).bank (a * b) 0 0 0) false
      (21 + B * (1200 * (B + 1))) := by
  have ini : Exec x addr (primList [.mov 3 0, .zero 0, .zero 2]) (t.bank a b u v)
      (t.bank 0 b 0 a) false 12 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  have run := stmtMulAcc_exec (x := x) (addr := addr) t 0 b 0 a B hd
    (by simpa [Nat.add_comm] using hb) ha
  have z := Exec.emit (x := x) (addr := addr) (.zero 1)
    ((mulTape t b 0 a).bank (b * a) (b <<< a.size) 0 0) trivial
  simp only [Nat.zero_add] at run
  simp only [RamPrim.apply, bank_put1] at z
  rw [Nat.mul_comm a b]
  have hm := Nat.mul_le_mul_right (1200 * (B + 1)) (show a.size ≤ B by omega)
  exact (ini.seq (run.seq z)).weaken (by omega)

/-- Pure trial-subtraction leaf returning `0` on borrow (`a < b`) and `2 * (a - b) + 1` on
nonnegative difference (`b ≤ a`), packing the success bit into bit `0`. -/
@[expose] def stmtTrialLeaf : Stmt := (stmtRipple subGate).seq (.ifZero 0
  (finishColumns.seq (primList [.shl 0, .inc 0])) (.emit (.zero 0)))

private theorem trial_leaf {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    ∃ i j l, Exec x addr stmtTrialLeaf (t.bank a b u v)
      (t.bank (if b ≤ a then 2 * (a - b) + 1 else 0) i j l) false (rippleClock a b) := by
  obtain ⟨bs, f, ht, hl, run⟩ := ripple_exec (x := x) (addr := addr) t subGate a b u v
  have he := sub_trace ht
  have lo := lowValue_lt bs
  cases f with
  | true =>
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.mul_one] at he run
    rw [ite_eq_right (show ¬ b ≤ a by omega)]
    have z := Exec.emit (x := x) (addr := addr) (.zero 0)
      (t.bank 1 0 (bitStack bs.reverse) 0) trivial
    simp only [RamPrim.apply, bank_put0] at z
    exact ⟨_, _, _, (run.seq (branch_no (t := .zero 0) (by simp [RamTest.holds]) z)).weaken (by
      unfold rippleClock; omega)⟩
  | false =>
    simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_zero] at he run
    rw [ite_eq_left (show b ≤ a by omega)]
    have fin := finish_exec (x := x) (addr := addr) t bs 0
    simp only [Nat.mul_zero, Nat.add_zero, show lowValue bs = a - b by omega] at fin
    have tag : Exec x addr (primList [.shl 0, .inc 0]) (t.bank (a - b) 1 0 0)
        (t.bank (2 * (a - b) + 1) 1 0 0) false 8 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    exact ⟨_, _, _, (run.seq (branch_yes (t := .zero 0) (by simp [RamTest.holds])
      (fin.seq tag))).weaken (by unfold rippleClock; omega)⟩

/-- Test bit `i` (register `1`) of `a` (register `0`): compares `i < a.size` in binary before
building the unary shift mask so out-of-range indices never cause exponential shift cost. -/
@[expose] def stmtTestBit : Stmt := (primList [.mov 2 0, .mov 3 1]).seq (stmtBitSize.seq
  ((.emit (.mov 0 3) : Stmt).seq ((stmtCall stmtCmp).seq (.ifZero 0 .skip
    ((primList [.mov 0 2, .mov 1 3]).seq ((stmtShift false).seq
      (parityCase 0 fun b ↦ if b then primList [.zero 0, .inc 0] else .emit (.zero 0))))))))

/-- With a duplicate-free heap, `stmtTestBit` puts `(a.testBit i).toNat` in register `0` in at
most `1500 * (B + 1)` steps when `a.size + i.size ≤ B` and `12 * (B + 1) ≤ addr`. -/
theorem stmtTestBit_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a i u v B : ℕ)
    (hd : t.heap.Nodup) (hb : a.size + i.size ≤ B) (ha : 12 * (B + 1) ≤ addr) :
    let t' := callTape t a.size a i
    let ret := t'.bank (a.testBit i).toNat (if i < a.size then 0 else a.size)
      (if i < a.size then 0 else a) (if i < a.size then 0 else i)
    Exec x addr stmtTestBit (t.bank a i u v) ret false (1500 * (B + 1)) := by
  let t' := callTape t a.size a i
  have sz : a.size.size ≤ a.size := Nat.size_le.mpr Nat.lt_two_pow_self
  have prep : Exec x addr (primList [.mov 2 0, .mov 3 1]) (t.bank a i u v)
      (t.bank a i a i) false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  have size := stmtBitSize_exec (x := x) (addr := addr) t a i a i
  have mov := Exec.emit (x := x) (addr := addr) (.mov 0 3) (t.bank 0 a.size a i) trivial
  simp only [RamPrim.apply, bank_get3, bank_put0] at mov
  have w := savedThree_size a.size a i
  have cmp := stmtCall_exec (x := x) (addr := addr) t i a.size a i (decide (i < a.size)).toNat
    (rippleClock i a.size) hd (by omega) fun t n ↦ ⟨_, _, _, stmtCmp_exec t i a.size n 0⟩
  by_cases hi : i < a.size
  · simp only [decide_eq_true hi, Bool.toNat_true] at cmp
    have g : Exec x addr (primList [.mov 0 2, .mov 1 3]) (t'.bank 1 a.size a i) (t'.bank a i a i)
        false 8 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    have shift := shift_exec (x := x) (addr := addr) t' a i a i false
    have bv : (a >>> i).bodd = a.testBit i := by simp [Nat.bodd]
    have bit : Exec x addr (parityCase 0 fun b ↦ if b then primList [.zero 0, .inc 0]
        else .emit (.zero 0)) (t'.bank (a >>> i) 0 0 0) (t'.bank (a.testBit i).toNat 0 0 0)
        false 14 := by
      apply parity_exec (k := 8)
      rw [bank_get0, bv]
      cases a.testBit i with
      | true => apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
      | false =>
        have e := Exec.emit (x := x) (addr := addr) (.zero 0) (t'.bank (a >>> i) 0 0 0) trivial
        simpa [RamPrim.apply] using e.weaken (l := 8) (by decide)
    dsimp only
    simp only [ite_eq_left hi]
    exact (prep.seq (size.seq (mov.seq (cmp.seq (branch_no (t := .zero 0)
      (by simp [RamTest.holds]) (g.seq (shift.seq bit))))))).weaken (by unfold rippleClock; omega)
  · simp only [decide_eq_false hi, Bool.toNat_false] at cmp
    dsimp only
    simp only [ite_eq_right hi, Nat.testBit_eq_false_of_lt (Nat.size_le.mp (Nat.le_of_not_gt hi)),
      Bool.toNat_false]
    exact (prep.seq (size.seq (mov.seq (cmp.seq (branch_yes (t := .zero 0)
      (by simp [RamTest.holds]) (.skip _)))))).weaken (by unfold rippleClock; omega)

/-- Restoring-step remainder: subtracts `b` from `a` if `b ≤ a`, otherwise restores `a`. -/
@[expose] def trialRem (a b : ℕ) := if b ≤ a then a - b else a

/-- Restoring-step quotient update: shifts `u` left and appends the bit `decide (b ≤ a)`. -/
@[expose] def trialDigit (a b u : ℕ) := Nat.bit (decide (b ≤ a)) u

/-- Exact tape produced by one call to `stmtTrial` spilling `(b, a, packedNat u v)`. -/
@[expose] def trialTape (t : RamTape) (a b u v : ℕ) := callTape t b a (packedNat u v)

/-- A restoring trial-subtraction step leaves the output tape unchanged. -/
@[simp] theorem trialTape_output (t : RamTape) (a b u v : ℕ) :
    (trialTape t a b u v).output = t.output := callTape_output ..

/-- Restoring trial-subtraction step used by both division and square root: conditionally
subtracts register `1` from `0`, pushes the success bit onto register `2`, and preserves
registers `1` and `3`. -/
@[expose] def stmtTrial : Stmt := (stmtPackWord 2 3).seq ((.emit (.mov 2 0) : Stmt).seq
  ((stmtCall stmtTrialLeaf).seq (.ifZero 0
    ((.emit (.mov 0 2) : Stmt).seq ((stmtUnpackWord 2 3).seq (stmtDigit 2 false)))
    ((.emit (.shr 0) : Stmt).seq ((stmtUnpackWord 2 3).seq (stmtDigit 2 true))))))

/-- Execution contract for `stmtTrial`: updates `(a, b, u, v)` to
`(trialRem a b, b, trialDigit a b u, v)` in at most `2000 * (B + 1)` physical steps. -/
theorem stmtTrial_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v B : ℕ) (hd : t.heap.Nodup)
    (ha : a.size ≤ B) (hb : b.size ≤ B) (hu : u.size ≤ B) (hv : v.size ≤ B)
    (cap : 16 * (B + 1) ≤ addr) : Exec x addr stmtTrial (t.bank a b u v)
      ((trialTape t a b u v).bank (trialRem a b) b (trialDigit a b u) v)
      false (2000 * (B + 1)) := by
  let w := packedNat u v
  let t' := trialTape t a b u v
  have p := stmtPackWord_exec (x := x) (addr := addr) (t.bank a b 0 0) (r := 2) (s := 3)
    (by decide) u v
  simp only [RamData.pair, bank_put2, bank_put3] at p
  have mv := Exec.emit (x := x) (addr := addr) (.mov 2 0) (t.bank a b 0 w) trivial
  simp only [RamPrim.apply, bank_get0, bank_put2] at mv
  have hw : w.size ≤ v.size + 1 + 2 * u.size := packedNat_size_le ..
  have hs := savedThree_size b a w
  have call := stmtCall_exec (x := x) (addr := addr) t a b a w _ (rippleClock a b) hd
    (by omega) (fun tape n ↦ trial_leaf tape a b n 0)
  have pop (r : ℕ) := stmtUnpackWord_exec (x := x) (addr := addr) (t'.bank r b 0 0)
    (r := 2) (s := 3) (by decide) a u v
  simp only [RamData.pair, bank_put2, bank_put3] at pop
  by_cases hit : b ≤ a
  · rw [ite_eq_left hit] at call
    have div : (2 * (a - b) + 1) / 2 = a - b := by omega
    have sh := Exec.emit (x := x) (addr := addr) (.shr 0) (t'.bank (2 * (a - b) + 1) b a w) trivial
    simp only [RamPrim.apply, bank_get0, bank_put0, div] at sh
    have dig := stmtDigit_exec (x := x) (addr := addr) (t'.bank (a - b) b u v) 2 true
    simp only [bank_get2, bank_put2] at dig
    simp only [trialRem, trialDigit, ite_eq_left hit, decide_eq_true hit]
    exact (p.seq (mv.seq (call.seq (branch_no (t := .zero 0) (by simp [RamTest.holds])
      (sh.seq ((pop _).seq dig)))))).weaken (by unfold rippleClock; omega)
  · rw [ite_eq_right hit] at call
    have cp := Exec.emit (x := x) (addr := addr) (.mov 0 2) (t'.bank 0 b a w) trivial
    simp only [RamPrim.apply, bank_get2, bank_put0] at cp
    have dig := stmtDigit_exec (x := x) (addr := addr) (t'.bank a b u v) 2 false
    simp only [bank_get2, bank_put2] at dig
    simp only [trialRem, trialDigit, ite_eq_right hit, decide_eq_false hit]
    exact (p.seq (mv.seq (call.seq (branch_yes (t := .zero 0) (by simp [RamTest.holds])
      (cp.seq ((pop _).seq dig)))))).weaken (by unfold rippleClock; omega)

private theorem size_bit_le (z : Bool) (n : ℕ) : (Nat.bit z n).size ≤ n.size + 1 := by
  cases z with
  | false => exact size_twice_le _
  | true => exact (Nat.size_bit (b := true) (by simp)).le

-- One restoring binary division step updates quotient and remainder for `Nat.bit z p`.
private theorem division_digit (p b : ℕ) (z : Bool) (hb : 0 < b) :
    (Nat.bit z p) / b = trialDigit (Nat.bit z (p % b)) b (p / b) ∧
    (Nat.bit z p) % b = trialRem (Nat.bit z (p % b)) b := by
  apply (Nat.div_mod_unique hb).mpr
  have he := Nat.mod_add_div p b
  have hr := Nat.mod_lt p hb
  have hv : z.toNat ≤ 1 := by cases z <;> decide
  simp only [trialDigit, trialRem, Nat.bit_val]
  by_cases hit : b ≤ 2 * (p % b) + z.toNat
  · have hh := Nat.sub_add_cancel hit
    simp only [ite_eq_left hit, decide_eq_true hit, Bool.toNat_true, Nat.mul_add, Nat.mul_one]
    constructor
    · nlinarith only [he, hh]
    · omega
  · simp only [ite_eq_right hit, decide_eq_false hit, Bool.toNat_false, Nat.add_zero]
    exact ⟨by nlinarith only [he], by omega⟩

/-- Exact heap trace of binary long division across the remaining MSB-first dividend digits. -/
@[expose] def divTape (t : RamTape) (b p : ℕ) : List Bool → RamTape
  | [] => t
  | z :: bs => divTape (trialTape t (Nat.bit z (p % b)) b (p / b) (taggedBits 0 bs)) b
      (Nat.bit z p) bs

/-- Binary long division leaves the output tape unchanged. -/
@[simp] theorem divTape_output (t : RamTape) (b p : ℕ) (bs : List Bool) :
    (divTape t b p bs).output = t.output := by
  induction bs generalizing t p with
  | nil => rfl
  | cons _ _ ih => rw [divTape, ih, trialTape_output]

/-- Pop one tagged bit from register `3` and append it to the running remainder in register `0`. -/
@[expose] def takeDividendBit : Stmt := (.emit (.shr 3) : Stmt).seq
  ((stmtPushBit 0 3).seq (.emit (.shr 3)))

private theorem take_bit_exec {x : List Bool} {addr : ℕ} (t : RamTape) (r b q : ℕ) (z : Bool)
    (bs : List Bool) : Exec x addr takeDividendBit (t.bank r b q (taggedBits 0 (z :: bs)))
      (t.bank (Nat.bit z r) b q (taggedBits 0 bs)) false 22 := by
  have div : taggedBits 0 (z :: bs) / 2 = Nat.bit z (taggedBits 0 bs) := by
    change (2 * _ + 1) / 2 = _; omega
  have sh := Exec.emit (x := x) (addr := addr) (.shr 3) (t.bank r b q (taggedBits 0 (z :: bs)))
    trivial
  simp only [RamPrim.apply, bank_get3, bank_put3, div] at sh
  have push := stmtPushBit_exec (x := x) (addr := addr) (t.bank r b q (Nat.bit z (taggedBits 0 bs)))
    0 3
  simp only [bank_get0, bank_get3, Nat.bodd_bit, bank_put0] at push
  have endOp := Exec.emit (x := x) (addr := addr) (.shr 3)
    (t.bank (Nat.bit z r) b q (Nat.bit z (taggedBits 0 bs))) trivial
  simp only [RamPrim.apply, bank_get3, bank_put3, Nat.bit_div_two] at endOp
  exact sh.seq (push.seq endOp)

/-- Restoring binary long-division loop over the tagged dividend bits in register `3`. -/
@[expose] def divLoop : Stmt := .whileOdd 3 (takeDividendBit.seq stmtTrial)

private theorem div_loop {x : List Bool} {addr : ℕ} (t : RamTape) (b p W : ℕ) (bs : List Bool)
    (hd : t.heap.Nodup) (pos : 0 < b) (hb : b.size ≤ W) (hp : p.size + bs.length ≤ W)
    (cap : 16 * (2 * W + 4) ≤ addr) : Exec x addr divLoop
      (t.bank (p % b) b (p / b) (taggedBits 0 bs))
      ((divTape t b p bs).bank (appendBits p bs % b) b (appendBits p bs / b) 0) false
      (5 + bs.length * (2028 * (2 * W + 4))) := by
  induction bs generalizing t p with
  | nil =>
    simpa [divLoop, Stmt.whileOdd, divTape, taggedBits, appendBits] using
      (Exec.exitLoop (x := x) (addr := addr) (t := .odd 3) (on := true)
        (a := takeDividendBit.seq stmtTrial) (d := t.bank (p % b) b (p / b) 0)
        (by simp [RamTest.holds]))
  | cons z bs ih =>
    let r := Nat.bit z (p % b)
    let n := taggedBits 0 bs
    let t' := trialTape t r b (p / b) n
    have hv := size_bit_le z (p % b)
    have hr := Nat.size_le_size (Nat.mod_le p b)
    have hq := Nat.size_le_size (Nat.div_le_self p b)
    have hn := taggedBits_size_le 0 bs
    simp only [List.length_cons] at hp
    have tr := stmtTrial_exec (x := x) (addr := addr) t r b (p / b) n (2 * W + 3) hd
      (by dsimp only [r]; omega) (by omega) (by omega) (by dsimp only [n]; simp_all; omega) cap
    have digit := division_digit p b z pos
    change _ / b = trialDigit r b (p / b) ∧ _ % b = trialRem r b at digit
    rw [← digit.1, ← digit.2] at tr
    have hd' : t'.heap.Nodup :=
      writeSlotBits_nodup t hd 1 (savedThree b r (packedNat (p / b) n)).bits
    have tail := ih t' (Nat.bit z p) hd' (by have := size_bit_le z p; omega)
    have readBit := take_bit_exec (x := x) (addr := addr) t (p % b) b (p / b) z bs
    have run := Exec.nextLoop (t := .odd 3) (on := true) (by simp [RamTest.holds, taggedBits])
      (readBit.seq tr) tail
    apply run.weaken
    rw [List.length_cons, Nat.succ_mul bs.length]
    omega

/-- Binary long division returning `(a / b, a % b, 0, 0)`, matching Lean's `a / 0 = 0` and
`a % 0 = a` conventions when register `1` is zero. -/
@[expose] def stmtDivMod : Stmt := .ifZero 1 (primList [.mov 1 0, .zero 0, .zero 2, .zero 3])
  ((.emit (.zero 3) : Stmt).seq ((stmtPackWord 0 3).seq ((.emit (.zero 2) : Stmt).seq
    (divLoop.seq (primList [.mov 1 0, .mov 0 2, .zero 2])))))

/-- `stmtDivMod` computes `(a / b, a % b)` in at most
`40 + 32 * W + W * (2028 * (2 * W + 4))` steps under width bound `W`. -/
theorem stmtDivMod_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v W : ℕ) (hd : t.heap.Nodup)
    (ha : a.size ≤ W) (hb : b.size ≤ W) (cap : 16 * (2 * W + 4) ≤ addr) :
    let t' := if b = 0 then t else divTape t b 0 a.bits.reverse
    Exec x addr stmtDivMod (t.bank a b u v) (t'.bank (a / b) (a % b) 0 0) false
      (40 + 32 * W + W * (2028 * (2 * W + 4))) := by
  by_cases h : b = 0
  · subst b
    have op : Exec x addr (primList [.mov 1 0, .zero 0, .zero 2, .zero 3]) (t.bank a 0 u v)
        (t.bank 0 a 0 0) false 16 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    simp only [↓reduceIte, Nat.div_zero, Nat.mod_zero]
    exact (branch_yes (t := .zero 1) (by simp [RamTest.holds]) op).weaken (by omega)
  · simp only [ite_eq_right h]
    have z := Exec.emit (x := x) (addr := addr) (.zero 3) (t.bank a b u v) trivial
    simp only [RamPrim.apply, bank_put3] at z
    have p := stmtPackWord_exec (x := x) (addr := addr) (t.bank 0 b u 0) (r := 0) (s := 3)
      (by decide) a 0
    simp only [RamData.pair, bank_put0, bank_put3] at p
    have zero := Exec.emit (x := x) (addr := addr) (.zero 2) (t.bank 0 b u (packedNat a 0)) trivial
    simp only [RamPrim.apply, bank_put2] at zero
    have loop := div_loop (x := x) (addr := addr) t b 0 W a.bits.reverse hd (by omega) hb
      (by simpa [Nat.size_eq_bits_len] using ha) cap
    simp only [Nat.zero_div, Nat.zero_mod, appendBits_reverse_bits, List.length_reverse,
      Nat.size_eq_bits_len] at loop
    let t' := divTape t b 0 a.bits.reverse
    have fin : Exec x addr (primList [.mov 1 0, .mov 0 2, .zero 2]) (t'.bank (a % b) b (a / b) 0)
        (t'.bank (a / b) (a % b) 0 0) false 12 := by
      apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
    have hm := Nat.mul_le_mul_right (2028 * (2 * W + 4)) ha
    exact (branch_no (t := .zero 1) (by simp [RamTest.holds, h]) (z.seq
      (p.seq (zero.seq (loop.seq fin))))).weaken (by omega)

/-- Remainder `p - p.sqrt²` maintained by the radix-four restoring square-root algorithm. -/
@[expose] def rootRest (p : ℕ) := p - p.sqrt * p.sqrt

-- One radix-four restoring square-root step appends two bits `(hi, lo)` and tests `4 * √p + 1`.
private theorem root_digit (p : ℕ) (hi lo : Bool) :
    let next := Nat.bit lo (Nat.bit hi p)
    let r := Nat.bit lo (Nat.bit hi (rootRest p))
    let d := 4 * p.sqrt + 1
    next.sqrt = trialDigit r d p.sqrt ∧ rootRest next = trialRem r d := by
  let q := p.sqrt
  let next := Nat.bit lo (Nat.bit hi p)
  let r := Nat.bit lo (Nat.bit hi (rootRest p))
  have hl : q * q ≤ p := Nat.sqrt_le p
  have hu : p < (q + 1) * (q + 1) := Nat.lt_succ_sqrt p
  have hr : rootRest p + q * q = p := Nat.sub_add_cancel hl
  have hh : hi.toNat ≤ 1 := by cases hi <;> decide
  have hL : lo.toNat ≤ 1 := by cases lo <;> decide
  have hn : next = 4 * p + 2 * hi.toNat + lo.toNat := by simp only [next, Nat.bit_val]; ring
  have hx : r = 4 * rootRest p + 2 * hi.toNat + lo.toNat := by simp only [r, Nat.bit_val]; ring
  change next.sqrt = trialDigit r (4 * q + 1) q ∧ rootRest next = trialRem r (4 * q + 1)
  by_cases hit : 4 * q + 1 ≤ r
  · have eqn : 2 * q + 1 = next.sqrt := Nat.eq_sqrt.mpr
      ⟨by nlinarith only [hn, hx, hr, hit], by nlinarith only [hn, hu, hh, hL]⟩
    simp only [rootRest, ← eqn, trialDigit, trialRem, ite_eq_left hit, decide_eq_true hit,
      Nat.bit_true_apply, true_and]
    have hp : (2 * q + 1) * (2 * q + 1) ≤ next := by nlinarith only [hn, hx, hr, hit]
    have h₁ := Nat.sub_add_cancel hp
    have h₂ := Nat.sub_add_cancel hit
    nlinarith only [h₁, h₂, hn, hx, hr]
  · have eqn : 2 * q = next.sqrt := Nat.eq_sqrt.mpr
      ⟨by nlinarith only [hn, hl, Nat.zero_le hi.toNat, Nat.zero_le lo.toNat],
        by nlinarith only [hn, hx, hr, Nat.lt_of_not_ge hit]⟩
    simp only [rootRest, ← eqn, trialDigit, trialRem, ite_eq_right hit, decide_eq_false hit,
      Nat.bit_false_apply, true_and]
    have h₁ := Nat.sub_add_cancel (show (2 * q) * (2 * q) ≤ next by
      nlinarith only [hn, hl, Nat.zero_le hi.toNat, Nat.zero_le lo.toNat])
    nlinarith only [h₁, hn, hx, hr]

/-- Exact heap trace of the radix-four square-root loop across pairs of MSB-first input bits. -/
@[expose] def rootTape (t : RamTape) (p : ℕ) : List Bool → RamTape
  | hi :: lo :: bs => rootTape
      (trialTape t (Nat.bit lo (Nat.bit hi (rootRest p))) (4 * p.sqrt + 1) p.sqrt (taggedBits 0 bs))
      (Nat.bit lo (Nat.bit hi p)) bs
  | _ => t

/-- Radix-four square-root computation leaves the output tape unchanged. -/
@[simp] theorem rootTape_output (t : RamTape) (p : ℕ) (bs : List Bool) :
    (rootTape t p bs).output = t.output := by
  match bs with
  | [] | [_] => rfl
  | _ :: _ :: _ => rw [rootTape, rootTape_output, trialTape_output]
termination_by bs.length

/-- One radix-four restoring square-root step: pulls two bits from register `3`, forms the trial
divisor `4 * q + 1` in register `1`, and calls `stmtTrial`. -/
@[expose] def rootStep : Stmt := takeDividendBit.seq (takeDividendBit.seq
  ((primList [.mov 1 2, .shl 1, .shl 1, .inc 1]).seq (stmtTrial.seq (.emit (.zero 1)))))

/-- Main radix-four restoring square-root loop iterating `rootStep` over paired bits in `r3`. -/
@[expose] def rootLoop : Stmt := .whileOdd 3 rootStep

private theorem root_loop {x : List Bool} {addr : ℕ} (t : RamTape) (p W : ℕ) (bs : List Bool)
    (hd : t.heap.Nodup) (even : bs.length % 2 = 0) (hp : p.size + bs.length ≤ W)
    (cap : 16 * (2 * W + 5) ≤ addr) :
    Exec x addr rootLoop (t.bank (rootRest p) 0 p.sqrt (taggedBits 0 bs))
      ((rootTape t p bs).bank (rootRest (appendBits p bs)) 0 (appendBits p bs).sqrt 0) false
      (5 + bs.length * (2080 * (2 * W + 5))) := by
  match bs with
  | [] =>
    simpa [rootLoop, Stmt.whileOdd, rootTape, taggedBits, appendBits] using
      (Exec.exitLoop (x := x) (addr := addr) (t := .odd 3) (a := rootStep) (on := true)
        (d := t.bank (rootRest p) 0 p.sqrt 0) (by simp [RamTest.holds]))
  | [_] => simp at even
  | hi :: lo :: bs =>
    let q := p.sqrt
    let n := taggedBits 0 bs
    let r := Nat.bit lo (Nat.bit hi (rootRest p))
    let d := 4 * q + 1
    let t' := trialTape t r d q n
    let next := Nat.bit lo (Nat.bit hi p)
    have hq : q.size ≤ p.size := Nat.size_le_size (Nat.sqrt_le_self p)
    have hr : (rootRest p).size ≤ p.size := Nat.size_le_size (Nat.sub_le ..)
    have hrs : r.size ≤ (rootRest p).size + 2 := by
      have := size_bit_le hi (rootRest p)
      have := size_bit_le lo (Nat.bit hi (rootRest p))
      dsimp only [r]; omega
    have hds : d.size ≤ q.size + 2 := by
      have := size_bit_le true (2 * q)
      have := size_twice_le q
      rw [show d = Nat.bit true (2 * q) by dsimp [d, Nat.bit]; omega]
      omega
    have hn : n.size ≤ 1 + 2 * bs.length := by simpa [n] using taggedBits_size_le 0 bs
    simp only [List.length_cons] at hp even
    have trial := stmtTrial_exec (x := x) (addr := addr) t r d q n (2 * W + 4) hd
      (by omega) (by omega) (by omega) (by omega) cap
    have eqn := root_digit p hi lo
    change next.sqrt = trialDigit r d q ∧ rootRest next = trialRem r d at eqn
    rw [← eqn.1, ← eqn.2] at trial
    have b₁ := take_bit_exec (x := x) (addr := addr) t (rootRest p) 0 q hi (lo :: bs)
    have b₂ := take_bit_exec (x := x) (addr := addr) t (Nat.bit hi (rootRest p)) 0 q lo bs
    have divisor : Exec x addr (primList [.mov 1 2, .shl 1, .shl 1, .inc 1]) (t.bank r 0 q n)
        (t.bank r d q n) false 16 := by
      apply straight
      · trivial
      · simp [primResult, RamPrim.apply, d, show 2 * (2 * q) = 4 * q by omega]
    have z := Exec.emit (x := x) (addr := addr) (.zero 1) (t'.bank (rootRest next) d next.sqrt n)
      trivial
    simp only [RamPrim.apply, bank_put1] at z
    have hs : next.size + bs.length ≤ W := by
      have := size_bit_le hi p
      have := size_bit_le lo (Nat.bit hi p)
      dsimp only [next]; omega
    have hd' : t'.heap.Nodup := writeSlotBits_nodup t hd 1 (savedThree d r (packedNat q n)).bits
    have tail := root_loop (x := x) (addr := addr) t' next W bs hd' (by omega) hs cap
    have run := Exec.nextLoop (t := .odd 3) (on := true) (by simp [RamTest.holds, taggedBits])
      (b₁.seq (b₂.seq (divisor.seq (trial.seq z)))) tail
    apply run.weaken
    rw [List.length_cons, List.length_cons, Nat.succ_mul (bs.length + 1), Nat.succ_mul bs.length]
    omega
termination_by bs.length

/-- MSB-first binary digits of `a`, prefixed with a single `false` when `a.size` is odd so the
digit list has even length for radix-four consumption. -/
@[expose] def evenDigits (a : ℕ) :=
  if a.size % 2 = 1 then false :: a.bits.reverse else a.bits.reverse

private theorem evenDigits_spec (a : ℕ) : (evenDigits a).length % 2 = 0 ∧
    (evenDigits a).length ≤ a.size + 1 ∧ appendBits 0 (evenDigits a) = a := by
  unfold evenDigits
  split <;> simp [Nat.size_eq_bits_len, appendBits_reverse_bits] <;> omega

/-- Pack register `0` into `taggedBits 0 (evenDigits a)` in register `3` and clear registers
`0, 1, 2` before entering `rootLoop`. -/
@[expose] def rootPrep : Stmt := (.emit (.mov 2 0) : Stmt).seq (stmtBitSize.seq
  ((primList [.mov 0 2, .zero 3]).seq ((stmtPackWord 0 3).seq ((Stmt.ifOdd 1
    (primList [.shl 3, .shl 3, .inc 3]) .skip).seq (primList [.zero 1, .zero 2])))))

private theorem root_prep_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr rootPrep (t.bank a b u v) (t.bank 0 0 0 (taggedBits 0 (evenDigits a))) false
      (56 + 46 * a.size) := by
  have cp := Exec.emit (x := x) (addr := addr) (.mov 2 0) (t.bank a b u v) trivial
  simp only [RamPrim.apply, bank_put2, bank_get0] at cp
  have sz := stmtBitSize_exec (x := x) (addr := addr) t a b a v
  have g : Exec x addr (primList [.mov 0 2, .zero 3]) (t.bank 0 a.size a v)
      (t.bank a a.size a 0) false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  have pack := stmtPackWord_exec (x := x) (addr := addr) (t.bank 0 a.size a 0) (r := 0) (s := 3)
    (by decide) a 0
  simp only [RamData.pair, bank_put0, bank_put3] at pack
  have pad : Exec x addr (.ifOdd 1 (primList [.shl 3, .shl 3, .inc 3]) .skip)
      (t.bank 0 a.size a (packedNat a 0)) (t.bank 0 a.size a (taggedBits 0 (evenDigits a)))
      false 18 := by
    by_cases h : a.size % 2 = 1
    · have act : Exec x addr (primList [.shl 3, .shl 3, .inc 3]) (t.bank 0 a.size a (packedNat a 0))
          (t.bank 0 a.size a (taggedBits 0 (false :: a.bits.reverse))) false 12 := by
        apply straight <;>
          simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply, taggedBits, packedNat]
      rw [evenDigits, ite_eq_left h]
      exact branch_yes (t := .odd 1) (by simp [RamTest.holds, h]) act
    · rw [evenDigits, ite_eq_right h]
      exact (branch_no (t := .odd 1) (by simp [RamTest.holds, h]) (Exec.skip _)).weaken (by decide)
  have endOp : Exec x addr (primList [.zero 1, .zero 2])
      (t.bank 0 a.size a (taggedBits 0 (evenDigits a)))
      (t.bank 0 0 0 (taggedBits 0 (evenDigits a))) false 8 := by
    apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
  exact (cp.seq (sz.seq (g.seq (pack.seq (pad.seq endOp))))).weaken (by omega)

/-- Integer ceiling square root `ceilRoot a` via radix-four restoring extraction: computes
`a.sqrt` and `rootRest a`, then increments once if the remainder is nonzero. -/
@[expose] def stmtCeilRoot : Stmt := rootPrep.seq (rootLoop.seq ((Stmt.ifZero 0 (.emit (.mov 0 2))
  (primList [.mov 0 2, .inc 0])).seq (.emit (.zero 2))))

/-- `stmtCeilRoot` computes `ceilRoot a` in at most
`79 + 46 * W + (W + 1) * (2080 * (2 * (W + 1) + 5))` steps under width bound `W`. -/
theorem stmtCeilRoot_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v W : ℕ)
    (hd : t.heap.Nodup) (ha : a.size ≤ W) (cap : 16 * (2 * (W + 1) + 5) ≤ addr) :
    Exec x addr stmtCeilRoot (t.bank a b u v)
      ((rootTape t 0 (evenDigits a)).bank (ceilRoot a) 0 0 0) false
      (79 + 46 * W + (W + 1) * (2080 * (2 * (W + 1) + 5))) := by
  obtain ⟨he, hlen, hw⟩ := evenDigits_spec a
  let t' := rootTape t 0 (evenDigits a)
  have prep := root_prep_exec (x := x) (addr := addr) t a b u v
  have loop := root_loop (x := x) (addr := addr) t 0 (W + 1) (evenDigits a) hd he
    (by simp; omega) cap
  rw [hw] at loop
  have round : Exec x addr (.ifZero 0 (.emit (.mov 0 2)) (primList [.mov 0 2, .inc 0]))
      (t'.bank (rootRest a) 0 a.sqrt 0) (t'.bank (ceilRoot a) 0 a.sqrt 0) false 14 := by
    have hs := Nat.sqrt_le a
    by_cases h : a.sqrt * a.sqrt = a
    · have mv := Exec.emit (x := x) (addr := addr) (.mov 0 2)
        (t'.bank (rootRest a) 0 a.sqrt 0) trivial
      simp only [RamPrim.apply, bank_get2, bank_put0] at mv
      rw [ceilRoot, ite_eq_left h]
      exact (branch_yes (t := .zero 0) (by simp [RamTest.holds, rootRest, h]) mv).weaken (by decide)
    · have inc : Exec x addr (primList [.mov 0 2, .inc 0]) (t'.bank (rootRest a) 0 a.sqrt 0)
          (t'.bank (a.sqrt + 1) 0 a.sqrt 0) false 8 := by
        apply straight <;> simp [primAccess, RamPrim.addressOk, primResult, RamPrim.apply]
      rw [ceilRoot, ite_eq_right h]
      exact branch_no (t := .zero 0) (by simp [RamTest.holds, rootRest, show a - a.sqrt * a.sqrt ≠ 0
        by omega]) inc
  have z := Exec.emit (x := x) (addr := addr) (.zero 2) (t'.bank (ceilRoot a) 0 a.sqrt 0) trivial
  simp only [RamPrim.apply, bank_put2] at z
  have hm := Nat.mul_le_mul_right (2080 * (2 * (W + 1) + 5)) (show (evenDigits a).length ≤ W + 1
    by omega)
  exact (prep.seq (loop.seq (round.seq z))).weaken (by omega)

end CombinatorialSoundness.Complexity.BitRAM

end
