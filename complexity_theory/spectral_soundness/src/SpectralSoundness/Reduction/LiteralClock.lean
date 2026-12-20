/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Complexity.BitRAM.PolyTime
public import SpectralSoundness.Physical.Runtime
public import SpectralSoundness.Reduction.LiteralQuery
import SpectralSoundness.Complexity.BitRAM.IR

/-!
# Paying for a literal entry by the clock of its reader

The numerical input promise concerns one fixed machine and the positive-arity literals
it is asked to interpret. It says nothing about rational widths, prices or output checks.

* `runBitRam_length_le` follows the actual two-clock execution. The last instruction
  pays for the entire accumulated output, even though it emits no further bit.
* `Reduction.LiteralQuery.read` decodes that output and charges the full polynomial
  clock on the serialized query. Its length plus one is at most three times the locality
  plus four plus twice the sum of word length and requested precision.
* `LocalLiteralLanguage.Reader.toEvaluator` uses this same clock polynomial for both
  work and magnitude bits in `Physical.Runtime`. The charge is for the reader, not a
  separate compilation of the surrounding template traversal or serialization code.
-/

@[expose] public section

namespace SpectralSoundness

open Complexity.BitRAM Polynomial Reduction

-- The cost of the halt instruction includes every bit already on the output tape.
private theorem output_le_step_cost (prog : List BitRamInstruction) (n : ℕ) (s : BitRamState) :
    s.revOut.length ≤ (ramWork prog n s + 1) ^ 2 := by
  refine le_trans (b := ramWork prog n s + 1) ?_ ?_
  · unfold ramWork
    omega
  · rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

-- The tick counter drives the induction; the remaining bit-work budget bounds the answer.
-- No estimate on the starting state or on the choice of opcode is needed.
private theorem runFrom_length_le {prog : List BitRamInstruction} {input out : List Bool}
    {ticks fuel : ℕ} {s : BitRamState} (h : runFrom prog input ticks fuel s = some out) :
    out.length ≤ fuel := by
  induction ticks generalizing fuel s with
  | zero =>
    change none = some out at h
    contradiction
  | succ t ih =>
    let cost := (ramWork prog input.length s + 1) ^ 2
    change (do
      let i ← prog[s.pc]?
      if fuel < cost then none else
        if i.op.val = 0 then some s.revOut.reverse else
          runFrom prog input t (fuel - cost) (ramNext input i s)) = some out at h
    cases fetch : prog[s.pc]? with
    | none => simp only [fetch, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some i =>
      simp only [fetch, Option.bind_eq_bind, Option.bind_some] at h
      split at h
      · contradiction
      rename_i paid
      split at h
      · cases h
        rw [List.length_reverse]
        exact (output_le_step_cost prog input.length s).trans (Nat.le_of_not_gt paid)
      · exact (ih h).trans (Nat.sub_le _ _)

/-- Every successful execution, including a run on malformed input, emits at most its
initial bit-work budget in bits. -/
theorem runBitRam_length_le {prog : List BitRamInstruction} {input out : List Bool}
    {fuel : ℕ} (h : runBitRam prog input fuel = some out) : out.length ≤ fuel :=
  runFrom_length_le (ticks := fuel) (s := ⟨0, fun _ ↦ 0, [], []⟩) h

namespace Reduction.LiteralQuery

/-- The full budget of the fixed program on this request, not the number of bits returned. -/
def clock (q : LiteralQuery) (M : PolyTime) : ℕ := M.C * (q.encode.length + 1) ^ M.d

/-- The unparsed tape returned by the reader under its own polynomial clock. -/
def output (q : LiteralQuery) (M : PolyTime) : Option (List Bool) :=
  runBitRam M.prog q.encode (q.clock M)

/-- Read the machine's answer, not a supplied approximation. The zero convention makes
this function total off the promise; the exact output law rules it out on valid reads. -/
def read (q : LiteralQuery) (M : PolyTime) : Priced RatPair :=
  ⟨((q.output M).bind RatPair.parseWord).getD ⟨0, 0⟩, q.clock M⟩

/-- Exact output equality suffices for both recovery and the width bound, independently
of how accurately the answer approximates the literal. -/
theorem read_of_output {q : LiteralQuery} {M : PolyTime} {z : RatPair}
    (h : q.output M = some z.word) :
    q.read M = ⟨z, q.clock M⟩ ∧ z.fits (q.clock M) := by
  refine ⟨?_, z.fits_word_length.mono (runBitRam_length_le h)⟩
  rw [read, h, Option.bind_some, RatPair.parseWord_word]
  rfl

/-- A common polynomial in word length plus precision, depending only on the two clock
constants and the locality bound. -/
noncomputable def clockPolynomial (M : PolyTime) (k : ℕ) : ℕ[X] :=
  C M.C * (C (3 * k + 4) + 2 * X) ^ M.d

/-- Both basis strings and the arity field fit the fixed overhead at locality k. -/
theorem clock_le (q : LiteralQuery) (M : PolyTime) {k : ℕ} (hk : q.arity ≤ k) :
    q.clock M ≤ (clockPolynomial M k).eval (q.word.length + q.precision) := by
  simp only [clock, encode_length, clockPolynomial, eval_mul, eval_C, eval_pow, eval_add,
    eval_ofNat, eval_X]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

end Reduction.LiteralQuery

namespace LocalLiteralLanguage

/-- One polynomial-time program for every promised entry up to locality k. The semantic
promise specifies only the actual output word and the error of its rational value. -/
structure Reader (Γ : LocalLiteralLanguage) (k : ℕ) where
  /-- One instruction list and clock for all words, basis indices and precisions. -/
  machine : PolyTime
  /-- No recognition requirement on unpromised strings and no advice about output terms. -/
  correct (q : LiteralQuery) (ha : 0 < q.arity) (hk : q.arity ≤ k)
      (hw : Γ.accepts q.arity q.word) :
    ∃ z : RatPair, q.output machine = some z.word ∧
      ‖z.toComplex - (Γ.denote q.arity q.word ha hw).val q.out q.src‖ ≤ dyadicError q.precision

/-- Supply the arithmetic evaluator directly from the clocked input reader. Neither cost
polynomial nor any values of the priced read are chosen by the correctness proof. -/
def Reader.toEvaluator {Γ : LocalLiteralLanguage} {k : ℕ} (r : Γ.Reader k) :
    Γ.Evaluator k (LiteralQuery.clockPolynomial r.machine k)
      (LiteralQuery.clockPolynomial r.machine k) where
  read a w x y p := (LiteralQuery.mk a w x y p).read r.machine
  read_spec a w x y p ha hk hw := by
    let q := LiteralQuery.mk a w x y p
    obtain ⟨z, hout, hacc⟩ := r.correct q ha hk hw
    obtain ⟨hread, hwidth⟩ := LiteralQuery.read_of_output hout
    have bound := q.clock_le r.machine hk
    dsimp only
    rw [hread]
    exact ⟨hacc, hwidth.mono bound, bound⟩

end LocalLiteralLanguage

end SpectralSoundness

end
