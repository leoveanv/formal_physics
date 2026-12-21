/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Lowering

/-!
# Tape ports for the stack compiler

These two fixed RAM programs connect a three-stack computation to its input and output tapes.
Neither accesses the heap or changes the allowance in register three.

* `load_input` scans forward, saving each marker and payload on a sentinel stack. Draining
  this stack reverses the order again. The initial zero of the drain supplies the final
  frame delimiter, even for an empty word.
* `drain_output` emits one payload per odd marker and halts on the first zero marker. Every
  iteration consumes two digits, with implicit zero extension for an unmatched marker.

The bounds count physical steps in `Exec`, not the bit work of the whole compiled program.
-/

public section

namespace SpectralSoundness.Compute

open Complexity Complexity.BitRAM

-- Register two holds the halved input trit at the loop guard. Rereading it in the body
-- recovers the payload without borrowing the allowance register for a second copy.
private def capture : Stmt :=
  (primList [.inRead 2 0, .shl 1, .inc 1]).seq
    ((stmtPushBit 1 2).seq (primList [.inc 0, .inRead 2 0, .shr 2]))

private theorem capture_exec {x : Bits} {i : ℕ} {b : Bool} (h : inputTrit x i = b.toNat)
    (t : RamTape) (bs : Bits) (v : ℕ) :
    Exec x 0 capture (t.bank i (bitStack bs) 0 v)
      (t.bank (i + 1) (bitStack (b :: true :: bs)) (inputTrit x (i + 1) / 2) v) false 38 := by
  have mark : Exec x 0 (primList [.inRead 2 0, .shl 1, .inc 1])
      (t.bank i (bitStack bs) 0 v) (t.bank i (bitStack (true :: bs)) b.toNat v) false 12 := by
    rw [← h]
    simpa only [primResult, RamPrim.apply, bank_get0, bank_put2, bank_get1, bank_put1,
      inputTrit] using! primList_exec (x := x) (addr := 0) (d := t.bank i (bitStack bs) 0 v)
        [.inRead 2 0, .shl 1, .inc 1] (by trivial)
  have push := stmtPushBit_exec (x := x) (addr := 0)
    (t.bank i (bitStack (true :: bs)) b.toNat v) 1 2
  rw [bank_get2, show b.toNat.bodd = b by cases b <;> rfl, bank_get1, bank_put1] at push
  have advance : Exec x 0 (primList [.inc 0, .inRead 2 0, .shr 2])
      (t.bank i (bitStack (b :: true :: bs)) b.toNat v)
      (t.bank (i + 1) (bitStack (b :: true :: bs)) (inputTrit x (i + 1) / 2) v) false 12 := by
    simpa only [primResult, RamPrim.apply, bank_get0, bank_put0, bank_put2, bank_get2,
      inputTrit] using! primList_exec (x := x) (addr := 0)
        (d := t.bank i (bitStack (b :: true :: bs)) b.toNat v)
        [.inc 0, .inRead 2 0, .shr 2] (by trivial)
  exact mark.seq (push.seq advance)

-- Specify the saved bits by their length and their action on the drain. The suffix already
-- in register one will be drained last, on top of the frame of the unread input.
private theorem scan_exec {x : Bits} {i : ℕ} {ys : Bits} (h : x.drop i = ys)
    (t : RamTape) (bs : Bits) (v : ℕ) :
    ∃ zs : Bits, zs.length = 2 * ys.length + bs.length ∧
      appendBits 0 zs = appendBits (digits (frame ys)) bs ∧
      Exec x 0 (.loop (.zero 2) true capture) (t.bank i (bitStack bs) (inputTrit x i / 2) v)
        (t.bank (i + ys.length) (bitStack zs) 1 v) false (5 + 44 * ys.length) := by
  induction ys generalizing i bs with
  | nil =>
    have eof : inputTrit x i = 2 := by rw [inputTrit, ← List.head?_drop, h]; rfl
    rw [eof]
    exact ⟨bs, by simp, rfl, .exitLoop (by simp [RamTest.holds])⟩
  | cons b ys ih =>
    have bit : inputTrit x i = b.toNat := by
      rw [inputTrit, ← List.head?_drop, h]
      cases b <;> rfl
    have rest : x.drop (i + 1) = ys := by rw [List.drop_add_one_eq_tail_drop, h]; rfl
    obtain ⟨zs, len, drain, tail⟩ := ih rest (b :: true :: bs)
    refine ⟨zs, ?_, drain, ?_⟩
    · simp only [List.length_cons] at len ⊢
      omega
    · rw [bit, show b.toNat / 2 = 0 by cases b <;> rfl, List.length_cons]
      rw [Nat.add_right_comm i 1 ys.length] at tail
      exact (Exec.nextLoop (t := .zero 2) (on := true) rfl (capture_exec bit t bs v)
        tail).weaken (by omega)

private def loader : Stmt :=
  (primList [.inc 1, .inRead 2 0, .shr 2]).seq
    ((Stmt.loop (.zero 2) true capture).seq
      ((Stmt.emit (.zero 0)).seq (stmtDrain.seq (.emit (.zero 1)))))

/-- Load one complete frame from any input tape. The two work registers return to zero
and the unary allowance is unchanged, so the stack compiler can run immediately. -/
theorem load_input :
    ∃ p : Stmt, ∀ (x : Bits) (n : ℕ),
      Exec x 0 p (state ⟨[], [], []⟩ n) (state (initial x) n) false (200 * (x.length + 1)) := by
  refine ⟨loader, ?_⟩
  intro x n
  let t := RamTape.mk [] []
  -- First install the sentinel and inspect position zero, which may already be EOF.
  have start : Exec x 0 (primList [.inc 1, .inRead 2 0, .shr 2])
      (t.bank 0 0 0 (fuel n)) (t.bank 0 (bitStack []) (inputTrit x 0 / 2) (fuel n)) false 12 := by
    simpa only [primResult, RamPrim.apply, bank_get1, bank_put1, bank_get0, bank_put2, bank_get2,
      inputTrit] using! primList_exec (x := x) (addr := 0) (d := t.bank 0 0 0 (fuel n))
        [.inc 1, .inRead 2 0, .shr 2] (by trivial)
  obtain ⟨zs, len, saved, scan⟩ := scan_exec (List.drop_zero (l := x)) t [] (fuel n)
  rw [List.length_nil, Nat.add_zero] at len
  rw [Nat.zero_add] at scan
  have clear := Exec.emit (x := x) (addr := 0) (.zero 0)
    (t.bank x.length (bitStack zs) 1 (fuel n)) trivial
  rw [RamPrim.apply, bank_put0] at clear
  have drain := stmtDrain_exec (x := x) (addr := 0) t zs 0 1 (fuel n)
  rw [saved] at drain
  have reset := Exec.emit (x := x) (addr := 0) (.zero 1)
    (t.bank (digits (frame x)) 1 0 (fuel n)) trivial
  rw [RamPrim.apply, bank_put1] at reset
  have run := start.seq (scan.seq (clear.seq (drain.seq reset)))
  simp only [state, initial, onTop, List.append_nil, digits]
  exact run.weaken (by omega)

-- An absent payload reads as zero. After printing it the next marker is zero as well.
private def payload : Bits → Bits
  | [] => []
  | false :: _ => []
  | true :: bs => bs.headD false :: payload bs.tail
termination_by bs => bs.length
decreasing_by simp only [List.length_tail, List.length_cons]; omega

private theorem payload_frame (ys : Bits) : payload (frame ys) = ys := by
  induction ys with
  | nil => rw [frame, payload]
  | cons b ys ih => rw [frame, payload, List.tail_cons, List.headD_cons, ih]

-- Halving after the write discards the payload even when it is the high digit.
private def transmit : Stmt := primList [.shr 0, .outWrite 0, .shr 0]

private theorem transmit_exec {x : Bits} (t : RamTape) (b : Bool) (n a u v : ℕ) :
    Exec x 0 transmit (t.bank (Nat.bit true (Nat.bit b n)) a u v)
      ((t.send [b]).bank n a u v) false 12 := by
  have write : (RamPrim.outWrite 0).apply x (t.bank (Nat.bit b n) a u v) =
      (t.send [b]).bank (Nat.bit b n) a u v := by
    rw [RamPrim.apply, bank_get0, Nat.bit_mod_two]
    cases b <;> rfl
  have run := primList_exec (x := x) (addr := 0)
    (d := t.bank (Nat.bit true (Nat.bit b n)) a u v) [.shr 0, .outWrite 0, .shr 0] (by trivial)
  rw [primResult, RamPrim.apply, bank_get0, bank_put0, Nat.bit_div_two,
    primResult, write, primResult, RamPrim.apply, bank_get0, bank_put0, Nat.bit_div_two,
    primResult] at run
  exact run

-- No well-formedness assumption: every pass consumes at least the one visible marker.
private theorem stream_exec {x : Bits} (t : RamTape) (bs : Bits) (a u v : ℕ) :
    ∃ r : ℕ, Exec x 0 (.whileOdd 0 transmit) (t.bank (digits bs) a u v)
      ((t.send (payload bs)).bank r a u v) false (5 + 18 * bs.length) := by
  match bs with
  | [] =>
    rw [payload]
    exact ⟨0, .exitLoop (by simp [RamTest.holds, digits])⟩
  | false :: bs =>
    rw [payload]
    refine ⟨digits (false :: bs), .weaken (.exitLoop ?_) (by omega)⟩
    simp only [RamTest.holds, bank_get0, digits, Nat.bit_mod_two]
    decide
  | true :: bs =>
    have expand : digits bs = Nat.bit (bs.headD false) (digits bs.tail) := by cases bs <;> rfl
    have step := transmit_exec (x := x) t (bs.headD false) (digits bs.tail) a u v
    rw [← expand] at step
    obtain ⟨r, tail⟩ := stream_exec (x := x) (t.send [bs.headD false]) bs.tail a u v
    have run := Exec.nextLoop (t := .odd 0) (on := true)
      (by rw [RamTest.holds, bank_get0, Nat.bit_mod_two]; rfl) step tail
    rw [RamTape.send_send, List.singleton_append] at run
    rw [payload, digits]
    exact ⟨r, run.weaken (by rw [List.length_cons, List.length_tail]; omega)⟩
termination_by bs.length
decreasing_by simp only [List.length_tail, List.length_cons]; omega

private def writer : Stmt := .seq (.whileOdd 0 transmit) .halt

-- The final halt is part of the trace, and neither scratch stack nor the allowance is used.
private theorem writer_exec (x : Bits) (s : Deck) (n : ℕ) :
    ∃ r : ℕ, Exec x 0 writer (state s n)
      (((RamTape.mk [] []).send (payload s.main)).bank r (digits s.left) (digits s.right) (fuel n))
      true (100 * (s.main.length + 1)) := by
  obtain ⟨r, trace⟩ :=
    stream_exec (x := x) ⟨[], []⟩ s.main (digits s.left) (digits s.right) (fuel n)
  exact ⟨r, (trace.seq (.halt _)).weaken (by omega)⟩

/-- A single output program halts on all stacks, including truncated frames, and reproduces
each complete input frame in tape order without its markers. -/
theorem drain_output :
    ∃ p : Stmt, (∀ (x : Bits) (s : Deck) (n : ℕ), ∃ e : RamData,
      Exec x 0 p (state s n) e true (100 * (s.main.length + 1))) ∧
    ∀ (x y : Bits) (n : ℕ), ∃ e : RamData,
      Exec x 0 p (state (initial y) n) e true (100 * ((initial y).main.length + 1)) ∧
      e.revOut.reverse = y := by
  refine ⟨writer, ?_, ?_⟩
  · intro x s n
    obtain ⟨r, run⟩ := writer_exec x s n
    exact ⟨_, run⟩
  · intro x y n
    obtain ⟨r, run⟩ := writer_exec x (initial y) n
    refine ⟨_, run, ?_⟩
    simp only [RamTape.bank, RamTape.send, initial, onTop, List.append_nil, payload_frame,
      List.reverse_reverse]

end SpectralSoundness.Compute

end
