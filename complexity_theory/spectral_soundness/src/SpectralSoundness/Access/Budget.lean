/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Protocol
public import SpectralSoundness.Generator.LinearInput
public import SpectralSoundness.Generator.InterpreterCost
import SpectralSoundness.Evaluation.Total

/-!
# From compact-call clocks to the explicit input scale

Geometry and scalar access receive the compact bytes alone. A numerical
request adds the index and precision. Bound the actual number of output
checks by the incidence count on the active square, or by one on a
scalar exit. In particular even a unary check index fits in a linear
function of the original length at fixed parameters.

A polynomial for the full protocol can now be substituted at a common
request-length bound. There is no inequality asserting that the table
is shorter than the input.

* `static_bound` charges reconstruction and `request_bound` pays for the actual index.
* `total_bound` composes the numerical clock with this request bound.
-/

public section

namespace SpectralSoundness.Access

open Generator Polynomial Schedule

/-- A natural-coefficient polynomial for a physical machine clock. -/
@[expose] noncomputable def clock (K d : ℕ) : ℕ[X] := C K * (X + 1) ^ d

/-- Substitution at a larger allowance still pays the original clock. -/
theorem clock_le {a b : ℕ} (h : a ≤ b) (K d : ℕ) :
    K * (a + 1) ^ d ≤ (clock K d).eval b := by
  rw [clock, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

/-- Pay a second run using the length bound furnished by the first. -/
@[expose] noncomputable def afterTable (k : ℕ) (M : PolyTime) : ℕ[X] :=
  (clock M.C M.d).comp (dictionaryPolynomial k)

/-- Upper bound on the length of an unpadded request, including both unary fields. -/
@[expose] noncomputable def requestSize (k Δ j : ℕ) : ℕ[X] :=
  1 + 4 * X * C (Δ + 2 + fieldSize k Δ j ^ 2) + X + 2 + dictionaryPolynomial k

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

private theorem dictionary_le {m : ℕ} (h : (encodeInput H).length ≤ m) :
    dictionaryClock k (encodeInput H).length ≤ (dictionaryPolynomial k).eval m := by
  rw [dictionaryPolynomial_eval]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)

private theorem table_le {m : ℕ} (h : (encodeInput H).length ≤ m) :
    (inputTables H).encode.length ≤ (dictionaryPolynomial k).eval m :=
  (runBitRam_length_le (tableCompiler_output H)).trans (dictionary_le H h)

private theorem charge_le {m : ℕ} (h : (encodeInput H).length ≤ m) (M : PolyTime) :
    charge M (inputTables H).encode ≤ (afterTable k M).eval m := by
  rw [afterTable, eval_comp]
  exact clock_le (table_le H h) M.C M.d

/-- The two passes on the table have a bound independent of any entry reader. -/
theorem static_bound (g s : PolyTime) :
    dictionaryClock k (encodeInput H).length + charge g (inputTables H).encode +
      charge s (inputTables H).encode ≤
        (dictionaryPolynomial k + afterTable k g + afterTable k s).eval (encodeInput H).length := by
  rw [eval_add, eval_add]
  exact Nat.add_le_add (Nat.add_le_add (dictionary_le H le_rfl) (charge_le H le_rfl g))
    (charge_le H le_rfl s)

private theorem count_le (hj : 0 < j) : (generated H hj).count ≤
    1 + 4 * (encodeInput H).length * (Δ + 2 + fieldSize k Δ j ^ 2) := by
  have one : 1 ≤ 1 + 4 * (encodeInput H).length * (Δ + 2 + fieldSize k Δ j ^ 2) :=
    Nat.le_add_right ..
  unfold generated
  split
  · exact one
  split
  · exact one
  exact (packet_count_le_length H hj).trans (Nat.le_add_left ..)

/-- The check index is an occurrence position, not an arbitrary number printed in binary. -/
theorem request_bound (hj : 0 < j) (p : ℕ) (i : Fin (generated H hj).count) :
    (request p i.val (inputTables H)).length ≤
      (requestSize k Δ j).eval ((encodeInput H).length + p) := by
  have h := Nat.le_add_right (encodeInput H).length p
  have idx := i.isLt.trans_le (count_le H hj)
  have size := table_le H h
  have grow := Nat.mul_le_mul_right (Δ + 2 + fieldSize k Δ j ^ 2) (Nat.mul_le_mul_left 4 h)
  simp only [requestSize, eval_add, eval_mul, eval_C, eval_ofNat, eval_X, eval_one,
    request, Reduction.LiteralQuery.unary, List.length_replicate, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-- The protocol bound covers the separate calls and the combined computation.
The only added costs here are the actual compiler and the geometry machine. -/
theorem total_bound (hj : 0 < j) (p : ℕ) (i : Fin (generated H hj).count)
    (g : PolyTime) (K d cost : ℕ)
    (h : cost ≤ K * ((request p i.val (inputTables H)).length + 1) ^ d) :
    dictionaryClock k (encodeInput H).length + charge g (inputTables H).encode + cost ≤
      (dictionaryPolynomial k + afterTable k g + (clock K d).comp (requestSize k Δ j)).eval
        ((encodeInput H).length + p) := by
  rw [eval_add, eval_add, eval_comp]
  have le := Nat.le_add_right (encodeInput H).length p
  exact Nat.add_le_add (Nat.add_le_add (dictionary_le H le) (charge_le H le g))
    (h.trans (clock_le (request_bound H hj p i) K d))

end SpectralSoundness.Access

end
