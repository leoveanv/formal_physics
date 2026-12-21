/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.InterpreterCost
public import SpectralSoundness.Reduction.LiteralClock

/-!
# Paying both clocks from the original tape

The intermediate string is the actual output of the first program. Even when
it is longer than its input, its length cannot exceed that program's bit clock.
The second term of the polynomial reserves the dictionary clock at this upper
bound, not at a separately postulated length.
-/

public section

namespace SpectralSoundness.Generator

open Polynomial

/-- The clock of the first program as a polynomial in the raw tape length. -/
@[expose] noncomputable def tapeBudget (S : PolyTime) : ℕ[X] :=
  C S.C * (X + 1) ^ S.d

/-- Sum of the first clock and a bound for the table compiler on its output. -/
@[expose] noncomputable def pipelineBudget (S : PolyTime) (k : ℕ) : ℕ[X] :=
  tapeBudget S + (dictionaryPolynomial k).comp (tapeBudget S)

/-- The clock of a successful run bounds the serialized intermediate result
and pays for the second program at its actual input length. -/
theorem pipelineBudget_le (S : PolyTime) (k : ℕ) (x y : List Bool)
    (run : runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) = some y) :
    let cost := S.C * (x.length + 1) ^ S.d
    y.length ≤ cost ∧ cost + dictionaryClock k y.length ≤ (pipelineBudget S k).eval x.length := by
  intro cost
  have length : y.length ≤ cost := runBitRam_length_le run
  refine ⟨length, ?_⟩
  have first : (tapeBudget S).eval x.length = cost := by
    rw [tapeBudget, eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  rw [pipelineBudget, eval_add, eval_comp, first, dictionaryPolynomial_eval]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ length) _)) _

end SpectralSoundness.Generator

end
