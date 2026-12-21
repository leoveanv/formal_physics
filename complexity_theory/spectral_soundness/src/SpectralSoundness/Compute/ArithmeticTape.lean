/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Rows

/-!
# Arithmetic on gamma-coded tapes

The generator compiler supplies polynomial bit-work clocks for fixed commands. To use
these machines as arithmetic subroutines, we show that canonical inputs reach the write
instruction. The two shifted operand widths fit in the input length, so even multiplication
passes the assignment guard without a bound on either operand's value.

* `binary_tape` reads consecutive gamma fields and emits the chosen binary operation.
* `root_tape` reads one field and emits its ceiling square root.
-/

public section

namespace SpectralSoundness.Compute

open Generator Complexity

-- The gamma payload already contains every digit of the shifted operand.
private theorem shifted_size (a : ℕ) : (a + 1).size ≤ (gammaEncode a).length := by
  have := gammaEncode_length a
  omega

-- Both sum and product are bounded by the product of the shifted operands.
private theorem binary_fits (op : GeneratorBinary) (a b : ℕ) :
    (op.value a b).size ≤ generatorWidth 0 (gammaEncode a ++ gammaEncode b).length := by
  let W := generatorWidth 0 (gammaEncode a ++ gammaEncode b).length
  have pair : (a + 1).size + (b + 1).size ≤ W := by
    refine le_trans ?_ (width_input ..)
    rw [List.length_append]
    have := shifted_size a
    have := shifted_size b
    omega
  have product := (size_mul_bound (a + 1) (b + 1)).trans pair
  have ha : a.size ≤ W := (Nat.size_le_size (Nat.le_succ a)).trans
    ((Nat.le_add_right ..).trans pair)
  have hb : b.size ≤ W := (Nat.size_le_size (Nat.le_succ b)).trans
    ((Nat.le_add_left ..).trans pair)
  cases op with
  | add =>
    have h : a + b ≤ (a + 1) * (b + 1) := by
      rw [Nat.mul_succ, Nat.succ_mul]
      omega
    exact (Nat.size_le_size h).trans product
  | mul =>
    exact (Nat.size_le_size (Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ b))).trans product
  | sub => exact (Nat.size_le_size (Nat.sub_le a b)).trans ha
  | div => exact (Nat.size_le_size (Nat.div_le_self a b)).trans ha
  | mod => exact (Nat.size_le_size (Nat.mod_le a b)).trans ha
  | xor => exact Nat.size_le.mpr (Nat.xor_lt_two_pow (Nat.size_le.mp ha) (Nat.size_le.mp hb))
  | lt | eq | test => exact fits_bool ..

-- The shifted input also covers the possible rounding step after the integer square root.
private theorem root_fits (a : ℕ) :
    (ceilRoot a).size ≤ generatorWidth 0 (gammaEncode a).length := by
  have h : ceilRoot a ≤ a + 1 := by
    have := Nat.sqrt_le_self a
    unfold ceilRoot
    split <;> omega
  refine (Nat.size_le_size h).trans ((shifted_size a).trans ?_)
  exact le_trans (by omega) (width_input ..)

-- The shared suffix writes just one gamma field; the preceding reads emit no bits.
private theorem emit_result {x : List Bool} {s : GeneratorState} {e : GeneratorExpr} {n : ℕ}
    (val : e.value 0 x s.cells = some n) (fit : n.size ≤ generatorWidth 0 x.length)
    (empty : s.sent = []) :
    Runs 0 0 x (.block [.assign .tmp e, .write .tmp]) s (fun z ↦ z.sent = gammaEncode n) := by
  refine next_run (assign_eval n val fit) ?_
  refine write_next (n := n) rfl (skip_run ?_)
  rw [sent_send, sent_put, empty, List.nil_append]

-- Transfer the exact stream to the compiled machine at its own polynomial clock.
private theorem tape_output {x y : List Bool} {c : GeneratorCmd}
    (run : Runs 0 0 x c generatorInitial (fun s ↦ s.sent = y)) :
    let S := c.toPolyTime 0
    runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) = some y := by
  obtain ⟨z, hz, out⟩ := run
  refine (c.toPolyTime_output 0 x).trans ?_
  rw [hz]
  exact congrArg some out

/-- Each binary operation has one clocked machine for all operand pairs, including a zero
divisor or an out-of-range bit index. -/
theorem binary_tape (op : GeneratorBinary) :
    ∃ S : PolyTime, ∀ a b : ℕ,
      let x := gammaEncode a ++ gammaEncode b
      runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) =
        some (gammaEncode (op.value a b)) := by
  let c := GeneratorCmd.block [.readGamma .pos .a, .readGamma .pos .n,
    .binary .tmp op .a .n, .write .tmp]
  refine ⟨c.toPolyTime 0, fun a b ↦ ?_⟩
  let x := gammaEncode a ++ gammaEncode b
  refine tape_output (c := c) (x := x) ?_
  refine next_run (eval_readGamma_code 0 0 x (gammaEncode b) generatorInitial .pos .a a rfl) ?_
  refine next_run (eval_readGamma_code 0 0 x [] _ .pos .n b ?_) ?_
  · change (gammaEncode a ++ gammaEncode b).drop (0 + (gammaEncode a).length) = _
    rw [Nat.zero_add, List.drop_left, List.append_nil]
  exact emit_result rfl (binary_fits op a b) rfl

/-- A fixed clocked machine sends the gamma code of any natural to that of its ceiling
square root, with no promise on the magnitude of the input. -/
theorem root_tape :
    ∃ S : PolyTime, ∀ a : ℕ, let x := gammaEncode a
      runBitRam S.prog x (S.C * (x.length + 1) ^ S.d) = some (gammaEncode (ceilRoot a)) := by
  let c := GeneratorCmd.block [.readGamma .pos .a, .unary .tmp .root .a, .write .tmp]
  refine ⟨c.toPolyTime 0, fun a ↦ ?_⟩
  refine tape_output (c := c) (x := gammaEncode a) ?_
  refine next_run (eval_readGamma_code 0 0 _ [] generatorInitial .pos .a a ?_) ?_
  · exact (List.append_nil _).symm
  exact emit_result rfl (root_fits a) rfl

end SpectralSoundness.Compute
