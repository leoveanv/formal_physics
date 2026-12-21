/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print
public import SpectralSoundness.Verifier.Vote

/-!
# Printing the reversible majority grid

The amplifier appends this program after the disjoint verifier copies.
A tally for the copy count pays for both nested scans. The outer index
selects a copy and the inner index selects the next threshold cell.
Each cell emits three framed gates, with no extra frame around a row.

* `grid_bits` prints the first-column flips, the row-major updates and the
  final controlled copy from the strict-majority column. All wire addresses
  are computed from the input tallies and the loop indices.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open Compute History

variable {I : Type} {x : I → Bits} {m d : I → ℕ}

-- Each loop receives the previous input paired with the current unary index.
private theorem under_index (n : I → ℕ) {y : I → Bits} (h : Feasible x y) :
    Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ y v.1) :=
  (Feasible.id _).fst.trans (h.reindex Sigma.fst)

private theorem index_tally (x : I → Bits) (n : I → ℕ) :
    Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ tally v.2.val) :=
  (Feasible.id _).snd

-- The blocks are already framed gate by gate. Row and column boundaries add no bits.
private theorem scan_blocks {n w : I → ℕ}
    (f : (i : I) → Fin (n i) → List (Step (w i)))
    (N : Feasible x (fun i ↦ tally (n i)))
    (step : Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ stepBits (f v.1 v.2))) :
    Feasible x (fun i ↦ stepBits ((List.finRange (n i)).flatMap (f i))) := by
  refine (N.concatenate (f := fun i j ↦ stepBits (f i j)) step).congr fun i ↦ ?_
  simp only [List.ofFn_eq_map, ← List.flatMap_def, stepBits, series, List.flatMap_assoc]

-- The first scratch bit follows the copies. Within a row the column varies fastest.
private theorem cell_tally {r c : I → ℕ}
    (M : Feasible x (fun i ↦ tally (m i))) (D : Feasible x (fun i ↦ tally (d i)))
    (R : Feasible x (fun i ↦ tally (r i))) (C : Feasible x (fun i ↦ tally (c i))) :
    Feasible x (fun i ↦ tally (m i * d i + (c i + (m i + 1) * r i))) :=
  (M.tally_mul D).tally_add (C.tally_add ((M.tally_add (.const x (tally 1))).tally_mul R))

private theorem controlled_bits {a z : I → ℕ}
    (A : Feasible x (fun i ↦ tally (a i))) (Z : Feasible x (fun i ↦ tally (z i))) :
    Feasible x (fun i ↦ gateBits Gate.controlled.code [a i, z i]) :=
  (Feasible.const x (tally Gate.controlled.code)).pair (A.pair (Z.pair (.nil x)))

private theorem toffoli_bits {a b z : I → ℕ}
    (A : Feasible x (fun i ↦ tally (a i))) (B : Feasible x (fun i ↦ tally (b i)))
    (Z : Feasible x (fun i ↦ tally (z i))) :
    Feasible x (fun i ↦ gateBits Gate.toffoli.code [a i, b i, z i]) :=
  (Feasible.const x (tally Gate.toffoli.code)).pair (A.pair (B.pair (Z.pair (.nil x))))

-- Every base case contributes one gate, including row zero.
private theorem base_bits (M : Feasible x (fun i ↦ tally (m i)))
    (D : Feasible x (fun i ↦ tally (d i))) :
    Feasible x (fun i ↦ stepBits ((List.finRange (m i + 1)).map fun r ↦
      flip (cell (d i) r 0))) := by
  let n := fun i ↦ m i + 1
  have N := M.tally_add (.const x (tally 1))
  refine (N.tabulate (f := fun i r ↦ (flip (cell (d i) r 0)).bits) ?_).congr ?_
  · have target := cell_tally (under_index n M) (under_index n D) (index_tally x n)
      (.const _ (tally 0))
    exact (Feasible.const _ (tally Gate.flip.code)).pair (target.pair (.nil _))
  · intro i
    simp only [List.ofFn_eq_map, words, stepBits, series, List.flatMap_map, id_eq]

-- Print the CNOT first, then the Toffolis controlled by the left and right predecessors.
private theorem update_bits (q : (i : I) → Fin (d i)) (r c : (i : I) → Fin (m i))
    (M : Feasible x (fun i ↦ tally (m i))) (D : Feasible x (fun i ↦ tally (d i)))
    (Q : Feasible x (fun i ↦ tally (q i).val)) (R : Feasible x (fun i ↦ tally (r i).val))
    (C : Feasible x (fun i ↦ tally (c i).val)) :
    Feasible x (fun i ↦ stepBits (update (q i) (r i) (c i))) := by
  have one := Feasible.const x (tally 1)
  have a := cell_tally M D R (C.tally_add one)
  have b := cell_tally M D R C
  have z := cell_tally M D (R.tally_add one) (C.tally_add one)
  have w := Q.tally_add (D.tally_mul R)
  exact (controlled_bits a z).pair
    ((toffoli_bits b w z).pair ((toffoli_bits a w z).pair (.nil x)))

-- Each column step projects the row coordinate from the saved input.
private theorem row_bits (q : (i : I) → Fin (d i)) (r : (i : I) → Fin (m i))
    (M : Feasible x (fun i ↦ tally (m i))) (D : Feasible x (fun i ↦ tally (d i)))
    (Q : Feasible x (fun i ↦ tally (q i).val)) (R : Feasible x (fun i ↦ tally (r i).val)) :
    Feasible x (fun i ↦ stepBits ((List.finRange (m i)).flatMap (update (q i) (r i)))) := by
  refine scan_blocks (fun i ↦ update (q i) (r i)) M ?_
  exact update_bits (I := (i : I) × Fin (m i)) (m := fun v ↦ m v.1) (d := fun v ↦ d v.1)
    (fun v ↦ q v.1) (fun v ↦ r v.1) (fun v ↦ v.2)
    (under_index m M) (under_index m D) (under_index m Q) (under_index m R) (index_tally x m)

private theorem interior_bits (q : (i : I) → Fin (d i))
    (M : Feasible x (fun i ↦ tally (m i))) (D : Feasible x (fun i ↦ tally (d i)))
    (Q : Feasible x (fun i ↦ tally (q i).val)) :
    Feasible x (fun i ↦ stepBits (interior (m i) (q i))) := by
  refine scan_blocks (fun i r ↦ (List.finRange (m i)).flatMap (update (q i) r)) M ?_
  exact row_bits (I := (i : I) × Fin (m i)) (m := fun v ↦ m v.1) (d := fun v ↦ d v.1)
    (fun v ↦ q v.1) (fun v ↦ v.2)
    (under_index m M) (under_index m D) (under_index m Q) (index_tally x m)

/-- Uniformly print the majority grid and its final readout in the order of the circuit. -/
theorem grid_bits (hm : ∀ i, 0 < m i) (q : (i : I) → Fin (d i))
    (M : Feasible x (fun i ↦ tally (m i))) (D : Feasible x (fun i ↦ tally (d i)))
    (Q : Feasible x (fun i ↦ tally (q i).val)) :
    Feasible x (fun i ↦ stepBits (gates (m i) (hm i) (q i))) := by
  -- Binary division returns a value bounded by the original tally.
  have half := (M.binary.div (.const x (2 : ℕ).bits)).to_tally
    (M.tally_bound.of_le fun i ↦ Nat.div_le_self (m i) 2)
  have one := Feasible.const x (tally 1)
  have side := M.tally_add one
  have source := cell_tally M D M (half.tally_add one)
  have target := (M.tally_mul D).tally_add (side.tally_mul side)
  have readout := (controlled_bits source target).pair (.nil x)
  refine (((base_bits M D).append (interior_bits q M D Q)).append readout).congr fun i ↦ ?_
  simp only [gates, stepBits, series_append]
  rfl

end SpectralSoundness.Verifier.Vote

end
