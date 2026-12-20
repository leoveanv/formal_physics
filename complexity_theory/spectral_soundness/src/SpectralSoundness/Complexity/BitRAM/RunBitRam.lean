/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Complexity.BitRAM.BitRamState
public import SpectralSoundness.Complexity.BitRAM.BitRamInstruction
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.List.OfFn

/-!
# A bit-work clock for a deterministic program

* `runBitRam` starts with zero registers and an empty heap and output. It returns the bits
  in emission order on halt, or `none` if a fetch fails or the budget runs out.

The clock pays `(W + 1)²` for each step, including halt. The width `W` includes the whole
program, input and output so far, the counter, all four registers and the addresses of set
heap bits. A long table of packet checks therefore costs more than just the instructions
that emit it. The compiler bounds this charge with `stepWorkBound`; `PolyTime` requires a
single polynomial budget in the input length.

Opcodes 0 through 5 halt, clear, copy, increment, halve and double. Opcodes 6 and 7 jump on
zero and odd inputs respectively. Opcode 8 reads an input bit, returning 2 past the end.
Opcodes 9 and 10 read and write a heap bit. Opcode 11 emits the source register's low bit.

Source: `combinatorial_soundness` version 0.1.0, `Complexity/BitRAM/RunBitRam.lean`.
-/

public section

namespace SpectralSoundness

/-- Execute a bit-RAM program `prog` on bit-string `input` under a total bit-work budget
`fuel`. Every step, including halt, pays `(W + 1)^2` against the remaining budget, where `W`
bounds the bit size of the entire machine configuration and program; exhaustion or out-of-range
`pc` returns `none`. -/
@[expose] def runBitRam (prog : List BitRamInstruction) (input : List Bool)
    (fuel : Nat) : Option (List Bool) :=
  let b := fun a : Nat ↦ 1 + a.size
  let codeSize := (prog.map (fun i ↦ 8 + b i.target)).sum
  let rec go : Nat → Nat → BitRamState → Option (List Bool)
    | 0, _, _ => none
    | t + 1, left, st => do
      let i ← prog[st.pc]?
      -- Upper bound on total configuration bit-width: input, output, registers, heap, and code.
      let W := 32 + input.length + st.revOut.length + b st.pc +
        (List.ofFn (fun j : Fin 4 ↦ b (st.reg j))).sum +
        (st.ones.map (fun a ↦ 1 + b a)).sum + codeSize
      let cost := (W + 1)^2
      if left < cost then none else
        if i.op.val = 0 then some st.revOut.reverse else
          let src := st.reg i.src
          let dst := st.reg i.dst
          let next := {st with pc := st.pc + 1}
          let put := fun v : Nat ↦
            {next with reg := fun j ↦ if j = i.dst then v else st.reg j}
          -- Dispatch the 11 non-halt opcodes: register ops, branches, input, heap, and output.
          let st' := match i.op.val with
            | 1 => put 0
            | 2 => put src
            | 3 => put (dst + 1)
            | 4 => put (dst / 2)
            | 5 => put (2 * dst)
            | 6 => if src = 0 then {next with pc := i.target} else next
            | 7 => if src % 2 = 1 then {next with pc := i.target} else next
            | 8 => match input[src]? with
              | none => put 2
              | some true => put 1
              | some false => put 0
            | 9 => put (if src ∈ st.ones then 1 else 0)
            | 10 => {next with ones := if dst % 2 = 0 then st.ones.erase src
                    else if src ∈ st.ones then st.ones else src :: st.ones}
            | _ => {next with revOut := (src % 2 == 1) :: st.revOut}
          go t (left - cost) st'
  go fuel fuel ⟨0, fun _ ↦ 0, [], []⟩

end SpectralSoundness

end
