/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Lowering

/-!
# Preparing the unary instruction allowance

The lowered stack machine needs a countdown of ones before it starts. A fixed
program loads the seed in register three and repeats a multiplication by the
input length plus one for each power. The multiplier copies the old countdown
to register two. Each shift of that copy drives one scan with a cursor in zero
and an EOF flag in one. Each read, including EOF, appends a one to register three.

* `make_allowance` supplies this prefix and a polynomial execution bound independent
  of tape contents. No part of the tape must parse, and no heap address is used.
-/

public section

namespace SpectralSoundness.Compute

open Complexity.BitRAM

-- Register two counts rows still to scan, and three counts ones already written.
private def counters (i flag n m : ℕ) : RamData :=
  (RamTape.mk [] []).bank i flag (fuel n) (fuel m)

-- Counting the read that detects EOF gives a factor of length plus one.
private def scanStep : Stmt :=
  primList [.inRead 1 0, .shr 1, .inc 0, .shl 3, .inc 3]

private theorem scan_step (x : Bits) (i n m : ℕ) :
    Exec x 0 scanStep (counters i 0 n m)
      (counters (i + 1) (inputTrit x i / 2) n (m + 1)) false 20 := by
  have h := primList_exec (x := x) (addr := 0) (d := counters i 0 n m)
    [.inRead 1 0, .shr 1, .inc 0, .shl 3, .inc 3] (by simp [primAccess, RamPrim.addressOk])
  simp only [counters, primResult, RamPrim.apply, bank_get0, bank_put1, bank_get1,
    bank_put0, bank_get3, bank_put3] at h
  exact h

-- A zero flag admits another iteration, even if the cursor is already at EOF.
private theorem scan_exec (x : Bits) (i n m r : ℕ) (h : i + r = x.length) :
    Exec x 0 (.loop (.zero 1) true scanStep) (counters i 0 n m)
      (counters (x.length + 1) 1 n (m + (r + 1))) false (5 + 26 * (r + 1)) := by
  induction r generalizing i m with
  | zero =>
    have hi : i = x.length := h
    subst i
    have step := scan_step x x.length n m
    have eof : inputTrit x x.length / 2 = 1 := by
      rw [inputTrit, List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    rw [eof] at step
    exact .nextLoop (t := .zero 1) (on := true) rfl step (.exitLoop Bool.false_ne_true)
  | succ r ih =>
    have step := scan_step x i n m
    have bit : inputTrit x i / 2 = 0 := by
      rw [inputTrit, List.getElem?_eq_getElem (show i < x.length by omega)]
      cases x[i] <;> rfl
    rw [bit] at step
    have rest := ih (i + 1) (m + 1) (by omega)
    rw [show m + 1 + (r + 1) = m + (r + 1 + 1) by omega] at rest
    exact (Exec.nextLoop rfl step rest).weaken (by omega)

-- Consume one old bit, count the whole tape, then reset cursor and flag.
private def row : Stmt :=
  .seq (.emit (.shr 2)) (.seq (.loop (.zero 1) true scanStep) (primList [.zero 0, .zero 1]))

private theorem row_exec (x : Bits) (n m : ℕ) :
    Exec x 0 row (counters 0 0 (n + 1) m) (counters 0 0 n (m + (x.length + 1)))
      false (17 + 26 * (x.length + 1)) := by
  have shift : Exec x 0 (.emit (.shr 2)) (counters 0 0 (n + 1) m)
      (counters 0 0 n m) false 4 := by
    have h := Exec.emit (x := x) (addr := 0) (.shr 2) (counters 0 0 (n + 1) m) trivial
    simpa [counters, RamPrim.apply, fuel, show (2 * fuel n + 1) / 2 = fuel n by omega] using h
  have scan := scan_exec x 0 n m x.length (Nat.zero_add _)
  have reset := primList_exec (x := x) (addr := 0)
    (d := counters (x.length + 1) 1 n (m + (x.length + 1))) [.zero 0, .zero 1]
    ⟨trivial, trivial, trivial⟩
  simp only [counters, primResult, RamPrim.apply, bank_put0, bank_put1,
    List.length_cons, List.length_nil] at reset
  exact (shift.seq (scan.seq reset)).weaken (by omega)

-- Each old one buys one row. The loop entry, shift and cleanup cost at most
-- 23 steps in addition to the 26 steps per read, and each row reads at least once.
private theorem rows_exec (x : Bits) (n m : ℕ) :
    Exec x 0 (.whileNonZero 2 row) (counters 0 0 n m)
      (counters 0 0 0 (m + n * (x.length + 1))) false (5 + n * (49 * (x.length + 1))) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero]
    exact .exitLoop (Ne.symm Bool.false_ne_true)
  | succ n ih =>
    have enter : (RamTest.zero 2).holds (counters 0 0 (n + 1) m) = false := by
      simp [RamTest.holds, counters, fuel]
    rw [Nat.succ_mul, Nat.succ_mul,
      show m + (n * (x.length + 1) + (x.length + 1)) =
        m + (x.length + 1) + n * (x.length + 1) by omega]
    exact (Exec.nextLoop enter (row_exec x n m) (ih _)).weaken (by omega)

-- Transfer the whole old allowance to register two before filling register three.
private def scale : Stmt :=
  .seq (primList [.mov 2 3, .zero 3]) (.whileNonZero 2 row)

private theorem scale_exec (x : Bits) (n : ℕ) :
    Exec x 0 scale (state ⟨[], [], []⟩ n) (state ⟨[], [], []⟩ (n * (x.length + 1)))
      false (13 + 49 * (n * (x.length + 1))) := by
  have prep := primList_exec (x := x) (addr := 0) (d := counters 0 0 0 n)
    [.mov 2 3, .zero 3] ⟨trivial, trivial, trivial⟩
  simp only [counters, primResult, RamPrim.apply, bank_get3, bank_put2, bank_put3,
    List.length_cons, List.length_nil] at prep
  have rows := rows_exec x n 0
  rw [Nat.zero_add, Nat.mul_left_comm n 49] at rows
  exact (prep.seq rows).weaken (by omega)

-- Only the seed is an immediate. The exponent fixes the number of copies of scale.
private def allowance (K : ℕ) : ℕ → Stmt
  | 0 => stmtLoadConst 3 (fuel K)
  | d + 1 => .seq (allowance K d) scale

private def coefficient (K d : ℕ) : ℕ :=
  4 + 8 * (fuel K).size + (13 + 49 * K) * d

-- The next power dominates both the preceding run and the fixed setup charge.
private theorem scale_cost (K d p : ℕ) (hp : 0 < p) :
    coefficient K d * p ^ d + (13 + 49 * (K * p ^ (d + 1))) ≤
      coefficient K (d + 1) * p ^ (d + 1) := by
  have hc : coefficient K (d + 1) = coefficient K d + (13 + 49 * K) := by
    rw [coefficient, Nat.mul_succ, ← Nat.add_assoc]
    rfl
  rw [hc, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 49 K]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (Nat.le_succ d)))
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)) _)

private theorem allowance_exec (x : Bits) (K d : ℕ) :
    Exec x 0 (allowance K d) ⟨fun _ ↦ 0, [], []⟩
      (state ⟨[], [], []⟩ (K * (x.length + 1) ^ d))
      false (coefficient K d * (x.length + 1) ^ d) := by
  induction d with
  | zero =>
    have seed := stmtLoadConst_exec (x := x) (addr := 0)
      ((RamTape.mk [] []).bank 0 0 0 0) 3 (fuel K)
    rw [bank_put3, bank_eta ⟨fun _ ↦ 0, [], []⟩] at seed
    rw [Nat.pow_zero, Nat.mul_one, Nat.mul_one, coefficient, Nat.mul_zero, Nat.add_zero]
    exact seed
  | succ d ih =>
    have step := scale_exec x (K * (x.length + 1) ^ d)
    rw [Nat.mul_assoc K, ← Nat.pow_succ] at step
    exact (ih.seq step).weaken (scale_cost K d _ (Nat.succ_pos _))

/-- A fixed program prepares a polynomial unary allowance on every input tape.
It uses no heap, leaves the data stacks and output empty, and falls through to the next code. -/
theorem make_allowance (K d : ℕ) :
    ∃ (p : Stmt) (C e : ℕ), ∀ x : Bits,
      Exec x 0 p ⟨fun _ ↦ 0, [], []⟩ (state ⟨[], [], []⟩ (K * (x.length + 1) ^ d))
        false (C * (x.length + 1) ^ e) :=
  ⟨allowance K d, coefficient K d, d, fun x ↦ allowance_exec x K d⟩

end SpectralSoundness.Compute

end
