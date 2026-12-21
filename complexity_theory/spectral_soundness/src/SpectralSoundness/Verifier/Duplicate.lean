/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print
public import SpectralSoundness.Verifier.Vote

/-!
# Printing disjoint copies of a verifier

The majority compiler needs the gates and initialization tests in copy order.
Each pass computes the start of register j as the wire count times j. Within a
register, the port q moves to q plus that offset, exactly as in the embedding
used by the quantum circuit.

* `copies_bits` scans gate codes and ordered port lists without needing a fixed
  register width, preserving the original gate order in each block.
* `zeros_bits` skips the witness prefix in each block, then appends the full
  square of threshold cells and the separate output bit in address order.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open Compute History

variable {I : Type} {x : I → Bits}

-- Physical addresses add the same computed offset to every port of a copy.
private theorem shift_bits {base : I → ℕ} {xs : I → List ℕ}
    (B : Feasible x (fun i ↦ tally (base i)))
    (X : Feasible x (fun i ↦ series tally (xs i))) :
    Feasible x (fun i ↦ series tally ((xs i).map (· + base i))) := by
  let Call := (i : I) × {q // q ∈ xs i}
  have arg := Feasible.id (fun v : Call ↦ pack (x v.1) (tally v.2.val))
  have offset := arg.fst.trans (B.reindex fun v : Call ↦ v.1)
  exact X.map_list (f := fun i q ↦ q + base i) (out := tally) (arg.snd.tally_add offset)

-- The scan works at a single type even when the circuit width varies with the input.
private structure Instruction where
  code : ℕ
  ports : List ℕ

private def erase {d : ℕ} (g : Step d) : Instruction :=
  ⟨g.gate.code, Timeline.workPorts g⟩

private def Instruction.bits (g : Instruction) : Bits := gateBits g.code g.ports

private def Instruction.shift (base : ℕ) (g : Instruction) : Instruction :=
  ⟨g.code, g.ports.map (· + base)⟩

-- Keep the code field unchanged and translate only the framed operand list.
private theorem shift_gates {base : I → ℕ} {gs : I → List Instruction}
    (B : Feasible x (fun i ↦ tally (base i)))
    (G : Feasible x (fun i ↦ series Instruction.bits (gs i))) :
    Feasible x (fun i ↦ series Instruction.bits ((gs i).map (Instruction.shift (base i)))) := by
  let Call := (i : I) × {g // g ∈ gs i}
  have arg := Feasible.id (fun v : Call ↦ pack (x v.1) v.2.val.bits)
  have offset := arg.fst.trans (B.reindex fun v : Call ↦ v.1)
  exact G.map_list (f := fun i ↦ Instruction.shift (base i)) (out := Instruction.bits)
    (arg.snd.fst.pair (shift_bits offset arg.snd.snd))

private theorem erase_steps {d : ℕ} (gs : List (Step d)) :
    stepBits gs = series Instruction.bits (gs.map erase) := by
  rw [stepBits, series, series, List.flatMap_map]
  rfl

-- The numeric order is the one induced by the product equivalence in the copy embedding.
private theorem erase_place {m d : ℕ} (j : Fin m) (g : Step d) :
    erase (Step.place (copy d j) g) = Instruction.shift (d * j.val) (erase g) := by
  simp only [erase, Instruction.shift, Timeline.workPorts, List.map_ofFn]
  rfl

-- Both scans see only the original circuit and the computed start of its register.
private structure Block where
  source : Circuit
  offset : ℕ

private def Block.bits (b : Block) : Bits := pack b.source.bits (tally b.offset)

-- The loop joins complete blocks without an extra frame between adjacent copies.
private theorem copy_loop {m : I → ℕ} {V : I → Circuit} {f : Block → Bits}
    (M : Feasible x (fun i ↦ tally (m i))) (input : Feasible x (fun i ↦ (V i).bits))
    (step : Feasible Block.bits f) :
    Feasible x (fun i ↦ (List.finRange (m i)).flatMap fun j ↦
      f ⟨V i, (V i).wires * j.val⟩) := by
  let Call := (i : I) × Fin (m i)
  have arg := Feasible.id (fun v : Call ↦ pack (x v.1) (tally v.2.val))
  have data := arg.fst.trans (input.reindex fun v : Call ↦ v.1)
  have offset := data.fst.tally_mul arg.snd
  have one := (data.pair offset).trans
    (step.reindex fun v : Call ↦ ⟨V v.1, (V v.1).wires * v.2.val⟩)
  refine (M.concatenate (f := fun i j ↦ f ⟨V i, (V i).wires * j.val⟩) one).congr fun i ↦ ?_
  rw [List.ofFn_eq_map, List.flatMap_def]

/-- Print each copy's chronological gate list on its own block of work wires. -/
theorem copies_bits {I : Type} {x : I → Bits} {m : I → ℕ} {V : I → Circuit}
    (M : Feasible x (fun i ↦ tally (m i))) (input : Feasible x (fun i ↦ (V i).bits)) :
    Feasible x (fun i ↦ stepBits (copies (m i) (V i))) := by
  have arg := Feasible.id Block.bits
  have one := shift_gates arg.snd
    (arg.fst.snd.snd.snd.congr fun b ↦ erase_steps b.source.gates)
  refine (copy_loop M input one).congr fun i ↦ ?_
  rw [erase_steps, copies, List.map_flatMap, series, List.flatMap_assoc]
  simp only [series, List.map_map, Function.comp_def, erase_place]

-- A comparison on original wire numbers keeps just the non-witness suffix.
private theorem ancillary_bits {d w : I → ℕ}
    (D : Feasible x (fun i ↦ tally (d i))) (W : Feasible x (fun i ↦ tally (w i))) :
    Feasible x (fun i ↦ series tally ((List.range (d i)).filter fun j ↦ decide (w i ≤ j))) := by
  let Call := (i : I) × {j // j ∈ List.range (d i)}
  have arg := Feasible.id (fun v : Call ↦ pack (x v.1) (tally v.2.val))
  have witness := arg.fst.trans (W.reindex fun v : Call ↦ v.1)
  apply D.range.filter_list (f := fun i j ↦ decide (w i ≤ j))
  refine (arg.snd.tally_lt witness).not_bit.congr fun v ↦ ?_
  simp only [← decide_not, Nat.not_lt]

private theorem range_eq (d : ℕ) : List.range d = (List.finRange d).map Fin.val := by
  apply List.ext_getElem
  · rw [List.length_range, List.length_map, List.length_finRange]
  · intro j hj hk
    rw [List.getElem_range, List.getElem_map, List.getElem_finRange, Fin.val_cast]

-- Scratch starts after the last register and includes a bit beyond the square.
private theorem scratch_bits {m d : I → ℕ}
    (M : Feasible x (fun i ↦ tally (m i))) (D : Feasible x (fun i ↦ tally (d i))) :
    Feasible x (fun i ↦ zeroBits
      ((List.finRange (scratch (m i))).map (Fin.natAdd (m i * d i)))) := by
  have one := Feasible.const x (tally 1)
  have side := M.tally_add one
  have count := (side.tally_mul side).tally_add one
  refine (shift_bits (M.tally_mul D) count.range).congr fun i ↦ ?_
  simp only [zeroBits, scratch, range_eq, List.map_map, Function.comp_def, Fin.val_natAdd,
    Nat.add_comm _ (m i * d i)]

/-- Print the initialization tests in plan order: copied ancillas first, then all scratch. -/
theorem zeros_bits {I : Type} {x : I → Bits} {m : I → ℕ} {V : I → Circuit}
    (M : Feasible x (fun i ↦ tally (m i))) (input : Feasible x (fun i ↦ (V i).bits)) :
    Feasible x (fun i ↦ zeroBits (zeros (m i) (V i))) := by
  have arg := Feasible.id Block.bits
  have one := shift_bits arg.snd (ancillary_bits arg.fst.fst arg.fst.snd.fst)
  have blocks := copy_loop M input one
  refine (blocks.append (scratch_bits M input.fst)).congr fun i ↦ ?_
  rw [zeros, zeroBits, zeroBits, List.map_append, series_append, List.map_flatMap]
  -- Both lists already end in the same scratch block.
  apply congrArg (· ++ _)
  rw [series, List.flatMap_assoc]
  simp only [range_eq, List.filter_map, List.map_map, Function.comp_def, series]
  rfl

end SpectralSoundness.Verifier.Vote

end
