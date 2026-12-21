/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Program
public import SpectralSoundness.Generator.Specification

/-!
# Physical dispatch on the first compact field

Two scalar outcomes have fixed answers. Read the actual gamma field, not a
decoded tag given for free. A failed parse and all codes above one produce
no bits. In particular an active table is left to the numerical evaluator.

* `dispatch_clock` compiles any two fixed strings, with no validity premise.
* `dispatch_encode` identifies the result on the three kinds of table.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Complexity.BitRAM

/-- Dispatch on the first number only. No promised table is needed for termination. -/
@[expose] def dispatch (z o tape : List Bool) : List Bool :=
  match readGammaBits tape with
  | some (0, _) => z
  | some (1, _) => o
  | _ => []

-- A successful gamma read leaves constant zero and one in the two high registers.
private def literal : List Bool → Stmt
  | [] => .halt
  | b :: bs => .seq (.emit (.outWrite (if b then 3 else 2))) (literal bs)

private theorem literal_run {x : List Bool} (t : RamTape) (a b : ℕ) (bs : List Bool) :
    Exec x 0 (literal bs) (t.bank a b 0 1) ((t.send bs).bank a b 0 1) true
      (4 * bs.length + 1) := by
  induction bs generalizing t with
  | nil => rw [RamTape.send_nil]; exact Exec.halt _
  | cons bit bs ih =>
    have step : Exec x 0 (.emit (.outWrite (if bit then 3 else 2))) (t.bank a b 0 1)
        ((t.send [bit]).bank a b 0 1) false 4 := by
      cases bit <;> exact Exec.emit _ _ trivial
    have run := step.seq (ih (t.send [bit]))
    rw [RamTape.send_send, List.singleton_append] at run
    exact run.weaken (by rw [List.length_cons]; omega)

-- Keep the low bit available while rejecting every value with higher bits set.
private def selectAnswer (z o : List Bool) : Stmt :=
  .ifZero 3 .halt (.seq (.emit (.mov 0 1)) (.seq (.emit (.shr 0))
    (.ifZero 0 (.ifZero 1 (literal z) (literal o)) .halt)))

private theorem select_run {x : List Bool} (z o : List Bool) (t : RamTape) (cursor n : ℕ) :
    ∃ e, Exec x 0 (selectAnswer z o) (t.bank cursor n 0 1) e true
      (27 + 4 * (z.length + o.length)) ∧
      e.revOut = (t.send (if n = 0 then z else if n = 1 then o else [])).output := by
  have move := Exec.emit (x := x) (addr := 0) (.mov 0 1) (t.bank cursor n 0 1) trivial
  have shr := Exec.emit (x := x) (addr := 0) (.shr 0) (t.bank n n 0 1) trivial
  simp only [RamPrim.apply, bank_get1, bank_get0, bank_put0] at move shr
  have decideTag : Exec x 0 (.ifZero 0 (.ifZero 1 (literal z) (literal o)) .halt)
      (t.bank (n / 2) n 0 1)
      ((t.send (if n = 0 then z else if n = 1 then o else [])).bank (n / 2) n 0 1) true
      (6 + (6 + (4 * (z.length + o.length) + 1))) := by
    apply Exec.branch
    by_cases h : n / 2 = 0
    · simp only [RamTest.holds, bank_get0, h, beq_self_eq_true, ite_true]
      apply Exec.branch
      rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
      · exact (literal_run t 0 0 z).weaken (by omega)
      · exact (literal_run t 0 1 o).weaken (by omega)
    · simp only [RamTest.holds, bank_get0, beq_iff_eq, ite_eq_right h,
        ite_eq_right (show n ≠ 0 by omega), ite_eq_right (show n ≠ 1 by omega),
        RamTape.send_nil]
      exact (Exec.halt _).weaken (by omega)
  refine ⟨(t.send (if n = 0 then z else if n = 1 then o else [])).bank (n / 2) n 0 1, ?_, rfl⟩
  have after := move.seq (shr.seq decideTag)
  exact (Exec.branch (t := .zero 3) (a := .halt)
    (b := .seq (.emit (.mov 0 1)) (.seq (.emit (.shr 0))
      (.ifZero 0 (.ifZero 1 (literal z) (literal o)) .halt))) after).weaken (by omega)

-- Even a malformed prefix takes at most a linear number of physical instructions.
private theorem dispatch_run (z o x : List Bool) :
    ∃ e, Exec x 0 (.seq stmtReadGamma (selectAnswer z o)) ⟨fun _ ↦ 0, [], []⟩ e true
      (110 + 60 * x.length + (27 + 4 * (z.length + o.length))) ∧
      e.revOut.reverse = dispatch z o x := by
  let t : RamTape := ⟨[], []⟩
  have read := stmtReadGamma_exec (x := x) (addr := 0) t 0 0 0 0
  have init : t.bank 0 0 0 0 = ⟨fun _ ↦ 0, [], []⟩ := bank_eta ⟨fun _ ↦ 0, [], []⟩
  rw [init, gammaReadResult, List.drop_zero] at read
  cases h : readGammaBits x with
  | none =>
    rw [h] at read
    have fail : Exec x 0 (selectAnswer z o) (t.bank 0 0 0 0) (t.bank 0 0 0 0) true (6 + 1) :=
      Exec.branch (Exec.halt _)
    refine ⟨_, (read.seq fail).weaken (by omega), ?_⟩
    rw [dispatch, h]
    rfl
  | some p =>
    obtain ⟨n, tail⟩ := p
    rw [h] at read
    obtain ⟨e, run, out⟩ := select_run (x := x) z o t (x.length - tail.length) n
    refine ⟨e, read.seq run, ?_⟩
    rw [out, dispatch, h]
    match n with
    | 0 | 1 | _ + 2 => simp [t, RamTape.send]

/-- One fixed bit-RAM dispatches both replies. The clock applies to arbitrary
prefixes and tails, including a binary tag whose numerical value is huge. -/
theorem dispatch_clock (z o : List Bool) :
    ∃ S : PolyTime, ∀ x : List Bool, runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) =
      some (dispatch z o x) := by
  let K := 137 + 4 * (z.length + o.length)
  let p := compileStmt 0 (.seq stmtReadGamma (selectAnswer z o))
  have run (x : List Bool) :
      runBitRam p x (generatorClockCoeff p K * (x.length + 1) ^ 10) =
        some (dispatch z o x) := by
    obtain ⟨e, trace, out⟩ := dispatch_run z o x
    rw [← out]
    refine generatorCompiled_exact K 1 trace ?_ (Nat.zero_le _)
    have h := Nat.mul_le_mul_right x.length (show 60 ≤ K by unfold K; omega)
    rw [pow_one, Nat.mul_succ K]
    unfold K at *
    omega
  exact ⟨⟨p, generatorClockCoeff p K, 10, generatorClockCoeff_pos ..,
    fun x ↦ ⟨_, run x⟩⟩, run⟩

/-- The suffix after the first field is immaterial, even on tables with many rows. -/
theorem dispatch_encode (z o : List Bool) (t : InputTables) :
    dispatch z o t.encode = match t.header.tag with
      | .zero => z
      | .identity => o
      | .active => [] := by
  simp only [dispatch, InputTables.encode, TableHeader.encode, List.append_assoc,
    readGammaBits_append]
  cases t.header.tag <;> rfl

end SpectralSoundness.Generator

end
