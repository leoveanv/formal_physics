/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Complexity.BitRAM.BitRamState
public import CombinatorialSoundness.Complexity.BitRAM.BitRamInstruction
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.List.OfFn

/-!
# Clocked bit-RAM semantics

This module defines the deterministic operational semantics and explicit bit-cost accounting of the
clocked bit-RAM machine.

## Role in the argument

`runBitRam` anchors the complexity model `PolyTime`, which governs literal recognition in
`LocalLiteralLanguage`, compact output generation in the swap-sampler reduction, and decoder
complexity in `NiceQLTC`.

## Mathematical model

The machine starts in the all-zero state. Each instruction, including halt, costs `(W + 1)^2`
units of `fuel`. The width parameter `W` counts the input and output bits, program counter,
four registers, addresses of set heap bits, and encoded program. In particular a long output
or a large register makes subsequent steps more expensive. The runtime proof bounds this charge
directly for the generator; no equivalence theorem with a Turing-machine model is needed
or proved here.

Opcodes `0..11` implement: `0` halt, `1` zero register, `2` copy register, `3` increment,
`4` shift right (halve), `5` shift left (double), `6` jump if zero, `7` jump if odd, `8`
read input bit (returning `2` out of bounds), `9` read heap bit, `10` write heap bit, and
`11` emit the low bit of `src` to the output stream.

## Main declarations

- `CombinatorialSoundness.runBitRam`: fuel-bounded bit-RAM evaluator returning `Option (List Bool)`.
-/

public section

namespace CombinatorialSoundness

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

end CombinatorialSoundness

end
