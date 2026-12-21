/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Evaluation.Stack
public import SpectralSoundness.Generator.Interpret
public import SpectralSoundness.Generator.InterpreterCost
import SpectralSoundness.Evaluation.Dispatch

/-!
# Exact scalar replies on the emitted compact tape

The two scalar branches require no calls to a literal reader. Their only
local matrix is zero or identity on one qubit. Use the same binary dense
format as the numerical stack and append the reflection immediately after
the projector. On the active branch this particular pass emits nothing.

* `scalar_matrices` verifies the two rational answers against the check.
* `scalar_dispatch` pays for table emission and a second physical program
  reading those exact bits, both in the original input length.
-/

public section

namespace SpectralSoundness.Generator

open Input Reduction Postfix Polynomial

/-- Rational entries of a scalar matrix on the single output qubit. -/
@[expose] def scalarMatrix (v : ℚ) :
    Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) RatPair :=
  Matrix.of fun i j ↦ ⟨if i = j then v else 0, 0⟩

/-- The two matrices have a fixed number of self-delimiting entries.
The rejecting scalar has reflection minus the identity. -/
@[expose] def scalarReply (b : Bool) : List Bool :=
  matrixBits (scalarMatrix (if b then 1 else 0)) ++
    matrixBits (scalarMatrix (if b then -1 else 1))

/-- The answers are exact, in the ordered basis of the single check rather
than the empty basis of an original scalar occurrence. -/
theorem scalar_matrices (b : Bool) :
    let Q : QuditOperator 2 (Fin 1) := ((Output.scalar b).checks.term ⟨0, Nat.zero_lt_one⟩).val
    (scalarMatrix (if b then 1 else 0)).map RatPair.toComplex = Q ∧
      (scalarMatrix (if b then -1 else 1)).map RatPair.toComplex =
        1 - (2 : ℂ) • Q := by
  intro Q
  have value : Q = (if b then 1 else 0) := by cases b <;> rfl
  rw [value]
  cases b <;> constructor <;> ext i j <;> by_cases h : i = j <;>
    norm_num [scalarMatrix, RatPair.toComplex, Matrix.one_apply, Matrix.smul_apply, h,
      Complex.ext_iff]

/-- The compact tag determines whether the fixed reply is applicable. -/
@[expose] def scalarResponse : TableTag → List Bool
  | .zero => scalarReply false
  | .identity => scalarReply true
  | .active => []

/-- A non-active reply names the very scalar output selected by the interpreter. -/
theorem scalar_interpret (Γ : LocalLiteralLanguage) (k Δ : ℕ) {j : ℕ} (hj : 0 < j)
    (t : InputTables) (h : t.header.tag ≠ .active) :
    ∃ b : Bool, interpret Γ k Δ hj t = Part.some (Output.scalar b) ∧
      scalarResponse t.header.tag = scalarReply b := by
  unfold interpret
  cases e : t.header.tag with
  | zero => exact ⟨false, rfl, rfl⟩
  | identity => exact ⟨true, rfl, rfl⟩
  | active => exact (h e).elim

-- The second clock uses the actual intermediate length, bounded by the first clock.
private theorem combined_price (S : PolyTime) (k L m : ℕ) (h : m ≤ dictionaryClock k L) :
    dictionaryClock k L + S.C * (m + 1) ^ S.d ≤
      (dictionaryPolynomial k + C S.C * (dictionaryPolynomial k + 1) ^ S.d).eval L := by
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_one, dictionaryPolynomial_eval]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)) _

/-- The same second program works for every locality and input, independently of
precision. An empty answer on the active tag means more computation is required. -/
theorem scalar_dispatch :
    ∃ S : PolyTime, ∀ k : ℕ, ∃ P : ℕ[X], ∀ (Γ : LocalLiteralLanguage) (Δ n : ℕ)
      (H : InputHamiltonianSpec Γ k Δ n),
      let x := encodeInput H
      let y := (inputTables H).encode
      let cost := S.C * (y.length + 1) ^ S.d
      runBitRam (tableCompiler k).prog x (dictionaryClock k x.length) = some y ∧
      runBitRam S.prog y cost = some (scalarResponse (inputTables H).header.tag) ∧
      dictionaryClock k x.length + cost ≤ P.eval x.length := by
  obtain ⟨S, run⟩ := dispatch_clock (scalarReply false) (scalarReply true)
  refine ⟨S, fun k ↦ ⟨dictionaryPolynomial k + C S.C * (dictionaryPolynomial k + 1) ^ S.d, ?_⟩⟩
  intro Γ Δ n H x y cost
  have first : runBitRam (tableCompiler k).prog x (dictionaryClock k x.length) = some y :=
    tableCompiler_output H
  refine ⟨first, (run y).trans ?_, combined_price S k x.length _ (runBitRam_length_le first)⟩
  unfold y
  rw [dispatch_encode]
  cases (inputTables H).header.tag <;> rfl

end SpectralSoundness.Generator

end
