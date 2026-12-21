/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Lowering

/-!
# Stack execution with a protected countdown

The low bits of the three data registers implement zero-extended stacks. A successful
test or update removes one bit of the allowance, paying at most 32 physical steps.
A loop checks parity before charging its test: a true guard pays at body entry and
a false guard pays after the loop. Prepending a successful iteration to a loop trace
preserves the final charge on normal exit and propagates an early halt unchanged.

* `lower_ok` follows a successful source derivation. Weakening may overstate its cost,
  so we bound the number of bits consumed rather than demanding equality.
* `lower_total` follows the program on any deck. Each successful iteration decreases
  the allowance even if the body costs zero. We either recover a source derivation
  at the cost actually charged or reach a physical halt within 20 extra steps.
-/

public section

namespace SpectralSoundness.Compute

open Complexity.BitRAM

-- Register selection and replacement preserve both the adjacent stacks and the allowance.
private theorem reg_get (s : Deck) (n : ℕ) (i : Slot) :
    (state s n).reg i.reg = digits (s.get i) := by
  cases i <;> rfl

private theorem reg_put (s : Deck) (n : ℕ) (i : Slot) (bs : Bits) :
    (state s n).put i.reg (digits bs) = state (s.put i bs) n := by
  cases i <;> simp only [state, Slot.reg, Deck.put, bank_put0, bank_put1, bank_put2]

-- The empty word has zero parity and shifts back to itself.
private theorem guard_eq (s : Deck) (n : ℕ) (i : Slot) :
    (RamTest.odd i.reg).holds (state s n) = s.test i := by
  rw [RamTest.holds, reg_get, Deck.test]
  cases s.get i with
  | nil => rfl
  | cons b bs =>
    rw [digits, Nat.mod_two_of_bodd, Nat.bodd_bit]
    cases b <;> rfl

private theorem digits_tail (bs : Bits) : digits bs.tail = digits bs / 2 := by
  cases bs with
  | nil => rfl
  | cons b bs => exact (Nat.bit_div_two b (digits bs)).symm

-- A paid tick takes six guard steps and four shift steps. The other arm halts instead.
private theorem tick_paid (x : Bits) (s : Deck) (n : ℕ) :
    Exec x 0 tick (state s (n + 1)) (state s n) false 10 := by
  apply Exec.branch (t := .zero 3) (k := 4)
  have step := Exec.emit (x := x) (addr := 0) (.shr 3) (state s (n + 1)) trivial
  have shift : (2 * fuel n + 1) / 2 = fuel n := by omega
  simpa [RamTest.holds, state, fuel, RamPrim.apply, shift] using step

private theorem tick_empty (x : Bits) (s : Deck) :
    Exec x 0 tick (state s 0) (state s 0) true 7 := by
  apply Exec.branch (t := .zero 3) (k := 1)
  exact .halt _

private theorem push_exec (x : Bits) (s : Deck) (n : ℕ) (i : Slot) (b : Bool) :
    Exec x 0 (Cmd.push i b).lower (state s (n + 1)) (state (s.push i b) n) false 32 := by
  rw [Cmd.lower]
  refine Exec.weaken ((tick_paid x s n).seq (l := 8) ?_) (by decide)
  rw [Deck.push, ← reg_put, digits, ← reg_get s n i]
  exact stmtDigit_exec _ _ _

private theorem pop_exec (x : Bits) (s : Deck) (n : ℕ) (i : Slot) :
    Exec x 0 (Cmd.pop i).lower (state s (n + 1)) (state (s.pop i) n) false 32 := by
  rw [Cmd.lower]
  refine Exec.weaken ((tick_paid x s n).seq (l := 4) ?_) (by decide)
  rw [Deck.pop, ← reg_put, digits_tail, ← reg_get s n i]
  exact .emit _ _ trivial

-- Only the chosen subtree needs a trace; it may itself run out of fuel.
private theorem branch_exec {x : Bits} {s : Deck} {n k : ℕ} {i : Slot} {p q : Cmd}
    {z : RamData} {stop : Bool}
    (arm : Exec x 0 (if s.test i then p else q).lower (state s n) z stop k) :
    Exec x 0 (Cmd.branch i p q).lower (state s (n + 1)) z stop (10 + (6 + k)) := by
  rw [Cmd.lower]
  refine (tick_paid x s n).seq (Exec.branch (t := .odd i.reg) ?_)
  rw [guard_eq]
  rw [apply_ite Cmd.lower] at arm
  exact arm

-- Insert a successful iteration before any trace of the loop and its continuation.
-- The continuation, in particular the exit tick, runs at most once.
private theorem prepend_iteration {x : Bits} {r : Fin 4} {body last : Stmt} {d e z : RamData}
    {stop : Bool} {k l : ℕ} (test : (RamTest.odd r).holds d = true)
    (step : Exec x 0 body d e false k)
    (tail : Exec x 0 (.seq (.whileOdd r body) last) e z stop l) :
    Exec x 0 (.seq (.whileOdd r body) last) d z stop (6 + k + l) := by
  generalize eq : Stmt.seq (.whileOdd r body) last = a at tail
  induction tail with
  | seq first second _ _ =>
    cases eq
    exact ((Exec.nextLoop test step first).seq second).weaken (by omega)
  | seq_halt first _ =>
    cases eq
    exact (Exec.nextLoop test step first).seq_halt
  | weaken _ _ ih => exact (ih step eq).weaken (by omega)
  | _ => cases eq

-- A false guard leaves the final tick to run, even on an empty allowance.
private theorem loop_exit {x : Bits} {s : Deck} {n k : ℕ} {i : Slot} (p : Cmd)
    {z : RamData} {stop : Bool} (test : s.test i = false)
    (last : Exec x 0 tick (state s n) z stop k) :
    Exec x 0 (Cmd.loop i p).lower (state s n) z stop (5 + k) := by
  rw [Cmd.lower]
  refine Exec.seq (Exec.exitLoop (t := .odd i.reg) (on := true) ?_) last
  rw [guard_eq, test]
  decide

-- A true guard pays for the test before executing the body.
private theorem loop_next {x : Bits} {s t : Deck} {n m k l : ℕ} {i : Slot} {p : Cmd}
    {z : RamData} {stop : Bool} (test : s.test i = true)
    (step : Exec x 0 p.lower (state s n) (state t m) false k)
    (tail : Exec x 0 (Cmd.loop i p).lower (state t m) z stop l) :
    Exec x 0 (Cmd.loop i p).lower (state s (n + 1)) z stop (6 + (10 + k) + l) := by
  rw [Cmd.lower] at tail ⊢
  exact prepend_iteration ((guard_eq s (n + 1) i).trans test) ((tick_paid x s n).seq step) tail

-- When the body halts, control never reaches the final tick.
private theorem loop_stop {x : Bits} {s : Deck} {n k : ℕ} {i : Slot} (p : Cmd)
    {z : RamData} (test : s.test i = true)
    (step : Exec x 0 (.seq tick p.lower) (state s n) z true k) :
    Exec x 0 (Cmd.loop i p).lower (state s n) z true (5 + k) := by
  rw [Cmd.lower]
  exact (Exec.stopLoop ((guard_eq s n i).trans test) step).seq_halt

/-- An allowance covering the certified upper bound suffices for a normal return.
Any slack in the certificate survives as fuel for subsequent code. -/
theorem lower_ok (x : Bits) {p : Cmd} {s t : Deck} {k n : ℕ}
    (h : Run p s t k) (budget : k ≤ n) :
    ∃ m : ℕ, m ≤ n ∧ n ≤ m + k ∧
      Exec x 0 p.lower (state s n) (state t m) false (32 * k) := by
  induction h generalizing n with
  | skip s => exact ⟨n, le_rfl, le_rfl, .skip _⟩
  | push s i b =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨n, by omega, le_rfl, push_exec x s n i b⟩
  | pop s i =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨n, by omega, le_rfl, pop_exec x s n i⟩
  | seq _ _ first second =>
    obtain ⟨m, hm, paid, step⟩ := first (n := n) (by omega)
    obtain ⟨l, hl, rest, tail⟩ := second (n := m) (by omega)
    exact ⟨l, by omega, by omega, (step.seq tail).weaken (by omega)⟩
  | branch _ arm =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨m, hm, paid, step⟩ := arm (n := n) (by omega)
    exact ⟨m, by omega, by omega, (branch_exec step).weaken (by omega)⟩
  | @done i p s test =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact ⟨n, by omega, le_rfl, (loop_exit p test (tick_paid x s n)).weaken (by decide)⟩
  | next test _ _ body loop =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨m, hm, paid, step⟩ := body (n := n) (by omega)
    obtain ⟨l, hl, rest, tail⟩ := loop (n := m) (by omega)
    exact ⟨l, by omega, by omega, (loop_next test step tail).weaken (by omega)⟩
  | weaken _ _ ih =>
    obtain ⟨m, hm, paid, step⟩ := ih (n := n) (by omega)
    exact ⟨m, hm, by omega, step.weaken (by omega)⟩

/-- On every deck the lowered command either returns with a matching source run
or halts on fuel exhaustion. No termination hypothesis on the source is needed. -/
theorem lower_total (x : Bits) (p : Cmd) (s : Deck) (n : ℕ) :
    (∃ (t : Deck) (k m : ℕ), k + m = n ∧ Run p s t k ∧
      Exec x 0 p.lower (state s n) (state t m) false (32 * k)) ∨
    (∃ e : RamData, Exec x 0 p.lower (state s n) e true (32 * n + 20)) := by
  induction p generalizing s n with
  | skip => exact .inl ⟨s, 0, n, Nat.zero_add n, .skip s, .skip _⟩
  | push i b =>
    cases n with
    | zero => exact .inr ⟨_, (tick_empty x s).seq_halt.weaken (by decide)⟩
    | succ n => exact .inl ⟨_, 1, n, by omega, .push s i b, push_exec x s n i b⟩
  | pop i =>
    cases n with
    | zero => exact .inr ⟨_, (tick_empty x s).seq_halt.weaken (by decide)⟩
    | succ n => exact .inl ⟨_, 1, n, by omega, .pop s i, pop_exec x s n i⟩
  | seq p q first second =>
    rcases first s n with ⟨t, k, m, paid, run, step⟩ | ⟨e, stop⟩
    · rcases second t m with ⟨u, l, r, rest, next, tail⟩ | ⟨e, stop⟩
      · exact .inl ⟨u, k + l, r, by omega, .seq run next, (step.seq tail).weaken (by omega)⟩
      · exact .inr ⟨e, (step.seq stop).weaken (by omega)⟩
    · exact .inr ⟨e, stop.seq_halt⟩
  | branch i p q yes no =>
    cases n with
    | zero => exact .inr ⟨_, (tick_empty x s).seq_halt.weaken (by decide)⟩
    | succ n =>
      let arm := if s.test i then p else q
      have chosen :
          (∃ (t : Deck) (k m : ℕ), k + m = n ∧ Run arm s t k ∧
            Exec x 0 arm.lower (state s n) (state t m) false (32 * k)) ∨
          (∃ e : RamData, Exec x 0 arm.lower (state s n) e true (32 * n + 20)) := by
        unfold arm
        split
        · exact yes s n
        · exact no s n
      rcases chosen with ⟨t, k, m, paid, run, step⟩ | ⟨e, stop⟩
      · exact .inl ⟨t, 1 + k, m, by omega, .branch run, (branch_exec step).weaken (by omega)⟩
      · exact .inr ⟨e, (branch_exec stop).weaken (by omega)⟩
  | loop i p body =>
    -- The entry tick ensures a smaller recursive allowance even for a zero-cost body.
    induction n using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      cases n with
      | zero =>
        refine .inr ⟨state s 0, ?_⟩
        cases test : s.test i with
        | false => exact (loop_exit p test (tick_empty x s)).weaken (by decide)
        | true => exact (loop_stop p test (tick_empty x s).seq_halt).weaken (by decide)
      | succ n =>
        cases test : s.test i with
        | false =>
          exact .inl ⟨s, 1, n, by omega, .done test,
            (loop_exit p test (tick_paid x s n)).weaken (by decide)⟩
        | true =>
          rcases body s n with ⟨t, k, m, paid, run, step⟩ | ⟨e, stop⟩
          · rcases ih m (by omega) t with ⟨u, l, r, rest, next, tail⟩ | ⟨e, stop⟩
            · exact .inl ⟨u, 1 + k + l, r, by omega, .next test run next,
                (loop_next test step tail).weaken (by omega)⟩
            · exact .inr ⟨e, (loop_next test step stop).weaken (by omega)⟩
          · exact .inr ⟨e, (loop_stop p test ((tick_paid x s n).seq stop)).weaken (by omega)⟩

end SpectralSoundness.Compute

end
