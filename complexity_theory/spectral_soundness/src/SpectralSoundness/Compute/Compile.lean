/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Compute.Basic
public import SpectralSoundness.Complexity.BitRAM.PolyTime
import SpectralSoundness.Compute.Allowance
import SpectralSoundness.Compute.Ports
import SpectralSoundness.Compute.Simulation

/-!
# From a framed computation to a total bit-RAM

Use the fourth register for a unary instruction allowance computed from
the length of the raw input. Load a frame and execute the compiled program.
Even if the source calls are specified only on a promise, a computation
on any other tape either times out at an actual halt or reaches the output
routine with a polynomially bounded stack. This argument uses no heap.

For a promised input, successful simulation with enough fuel leaves the
required word and the output routine emits exactly its bits. Both traces
use the same program and clock. The final conversion pays for the full
bit-work of each instruction, not only the number of instructions.

* `Feasible.compile` produces one total clocked machine from a framed computation.
-/

public section

namespace SpectralSoundness.Compute

open Generator Complexity.BitRAM

private theorem initial_length (x : Bits) : (initial x).main.length = 2 * x.length + 1 := by
  simp only [initial, onTop, List.append_nil, frame_length]

-- This envelope pays for initialization, execution and a drain even of an ill-shaped word.
private theorem envelope (K d C e : ℕ) :
    Small List.length fun x : Bits ↦
      C * (x.length + 1) ^ e + 500 * (x.length + 1) + 200 * (K * (x.length + 1) ^ d) := by
  have n := Small.self (List.length (α := Bool))
  exact ((n.clock C e).add ((Small.const _ 500).mul (n.add (.const _ 1)))).add
    ((Small.const _ 200).mul (n.clock K d))

/-- The caller needs a source execution only for the promised instances.
The resulting machine has a single bit-work clock on every binary input. -/
theorem Feasible.compile {I : Type} {x y : I → Bits} (h : Feasible x y) :
    ∃ S : PolyTime, ∀ i, runBitRam S.prog (x i) (S.C * ((x i).length + 1) ^ S.d) =
      some (y i) := by
  obtain ⟨p, K, d, run⟩ := h
  obtain ⟨make, C, e, supply⟩ := make_allowance K d
  obtain ⟨load, read⟩ := load_input
  obtain ⟨dump, emit, exact_out⟩ := drain_output
  obtain ⟨A, r, pay⟩ := envelope K d C e
  let code := (make.seq load).seq (p.lower.seq dump)
  let prog := compileStmt 0 code
  let coeff := generatorClockCoeff prog A
  let bound := fun w : Bits ↦ coeff * (w.length + 1) ^ (5 * (r + 1))
  have complete (w : Bits) : ∃ v, runBitRam prog w (bound w) = some v := by
    have start := (supply w).seq (read w _)
    have cap := pay w
    dsimp only at cap
    rcases lower_total w p (initial w) (K * (w.length + 1) ^ d) with
      ⟨t, k, m, hk, steps, ok⟩ | ⟨z, stop⟩
    · obtain ⟨z, last⟩ := emit w t m
      have growth := steps.growth
      rw [initial_length] at growth
      exact ⟨_, generatorCompiled_exact A r (start.seq (ok.seq last)) (by omega) (Nat.zero_le _)⟩
    · have stopped := start.seq (stop.seq_halt (b := dump))
      exact ⟨_, generatorCompiled_exact A r stopped (by omega) (Nat.zero_le _)⟩
  refine ⟨⟨prog, coeff, 5 * (r + 1), generatorClockCoeff_pos .., complete⟩, ?_⟩
  intro i
  have start := (supply (x i)).seq (read (x i) _)
  have he : Run p (initial (x i)) (initial (y i)) (K * ((x i).length + 1) ^ d) :=
    run i ⟨[], [], []⟩
  obtain ⟨m, _, _, ok⟩ := lower_ok (x i) he le_rfl
  obtain ⟨z, last, output⟩ := exact_out (x i) (y i) m
  have growth := he.growth
  rw [initial_length (x i)] at growth
  have cap := pay (x i)
  dsimp only at cap
  exact (generatorCompiled_exact A r (start.seq (ok.seq last))
    (by omega) (Nat.zero_le _)).trans (congrArg some output)

end SpectralSoundness.Compute

end
