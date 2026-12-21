/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Bits
import Mathlib.Tactic.FinCases

/-!
# Disjoint work registers and reversible threshold cells

Reserve a full verifier register for each copy. In a separate square of
scratch bits the cell in row i and column t records whether the first i
output bits contain at least t ones. The first column is set by NOT gates.
Every interior cell has one controlled NOT and two Toffolis, leaving all
controls intact. A final fresh bit receives the majority value.

These are ordered lists of the elementary verifier gates, not an instruction
for evaluating a Boolean function in one step.

* `Wire` and `address` separate copies, threshold cells and the output bit.
* `update`, `threshold` and `gates` give the ordered reversible computation.
-/

@[expose] public section

namespace SpectralSoundness.Verifier.Vote

/-- All scratch cells, including the first column and the fresh output. -/
def scratch (m : ℕ) : ℕ := (m + 1) * (m + 1) + 1

/-- Register size before the routing pass. -/
abbrev size (m d : ℕ) : ℕ := m * d + scratch m

/-- Roles of the wires, independent of the chosen row-major numbering. -/
abbrev Wire (m d : ℕ) :=
  (Fin m × Fin d) ⊕ (Fin (m + 1) × Fin (m + 1)) ⊕ Unit

variable {m d : ℕ}

/-- Copies, then row-major scratch, then one output. -/
def address (m d : ℕ) : Wire m d ≃ Fin (size m d) :=
  (Equiv.sumCongr finProdFinEquiv
    ((Equiv.sumCongr finProdFinEquiv finOneEquiv.symm).trans finSumFinEquiv)).trans
      finSumFinEquiv

/-- The ordered positions of one copy of the verifier. -/
def copy (d : ℕ) (i : Fin m) : Fin d ↪ Fin (size m d) :=
  ⟨fun j ↦ address m d (.inl (i, j)), by intro j k h; simpa using h⟩

/-- Location of a threshold bit. -/
def cell (d : ℕ) (i j : Fin (m + 1)) : Fin (size m d) :=
  address m d (.inr (.inl (i, j)))

/-- Designated bit to receive the final answer. -/
def output (m d : ℕ) : Fin (size m d) := address m d (.inr (.inr ()))

/-- A NOT gate with its target as sole port. -/
def flip (z : Fin d) : Step d :=
  ⟨.flip, ⟨![z], fun i j _ ↦ Subsingleton.elim (α := Fin 1) i j⟩⟩

/-- Controlled NOT reads the control first, then the target. -/
def addBit (x z : Fin d) (ne : x ≠ z) : Step d :=
  ⟨.controlled, ⟨![x, z], by
    change Function.Injective (![x, z] : Fin 2 → Fin d)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩⟩

/-- Toffoli with the target last. -/
def addProduct (x y z : Fin d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : Step d :=
  ⟨.toffoli, ⟨![x, y, z], by
    change Function.Injective (![x, y, z] : Fin 3 → Fin d)
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩⟩

/-- The predecessor cells are in row i and the target in row i plus one. -/
def update (q : Fin d) (i j : Fin m) : List (Step (size m d)) :=
  let a := cell d i.castSucc j.succ
  let b := cell d i.castSucc j.castSucc
  let z := cell d i.succ j.succ
  let w := copy d i q
  have diff : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  have az : a ≠ z := by simp [a, z, cell, diff]
  have bz : b ≠ z := by simp [b, z, cell, diff]
  have wz : w ≠ z := by simp [w, z, cell, copy]
  have bw : b ≠ w := by simp [w, b, cell, copy]
  have aw : a ≠ w := by simp [w, a, cell, copy]
  [addBit a z az, addProduct b w z bw bz wz, addProduct a w z aw az wz]

/-- Row by row, use the same output position of each separate verifier copy. -/
def interior (m : ℕ) (q : Fin d) : List (Step (size m d)) :=
  (List.finRange m).flatMap fun i ↦ (List.finRange m).flatMap (update q i)

/-- The final column is the smallest strict majority threshold. -/
def threshold (m : ℕ) (hm : 0 < m) : Fin (m + 1) := ⟨m / 2 + 1, by omega⟩

/-- Set the base cases, fill the square, then copy one result to a separate bit. -/
def gates (m : ℕ) (hm : 0 < m) (q : Fin d) : List (Step (size m d)) :=
  ((List.finRange (m + 1)).map fun i ↦ flip (cell d i 0)) ++ interior m q ++
    [addBit (cell d (Fin.last m) (threshold m hm)) (output m d) (by simp [cell, output])]

/-- No gate in one copy acts on any other copy or on a scratch wire. -/
def copies (m : ℕ) (V : Circuit) : List (Step (size m V.wires)) :=
  (List.finRange m).flatMap fun i ↦ V.gates.map (Step.place (copy V.wires i))

/-- Include all original ancillary locations and every reserved scratch bit. -/
def zeros (m : ℕ) (V : Circuit) : List (Fin (size m V.wires)) :=
  ((List.finRange m).flatMap fun i ↦
    ((List.finRange V.wires).filter fun j ↦ V.witness ≤ j.val).map (copy V.wires i)) ++
    (List.finRange (scratch m)).map (Fin.natAdd (m * V.wires))

end SpectralSoundness.Verifier.Vote

end
