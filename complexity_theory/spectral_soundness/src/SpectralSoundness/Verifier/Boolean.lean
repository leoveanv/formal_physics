/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Tuple

/-!
# Classical action of the vote circuit

Use Boolean values in the field of two elements. An addition into a
target leaves all other bits unchanged. The two inputs to the product
come from distinct control ports. The workspace is not erased.

The functions describe each physical classical update on an arbitrary
word, not only on initialized basis states. Each cell transition updates
one destination three times in the prescribed order.

* `flipWord`, `addWord` and `productWord` give reversible Boolean actions.
* `updateWord` and `resultWord` combine these into the voting computation.
-/

@[expose] public section

namespace SpectralSoundness.Verifier.Vote

open History

variable {m d : ℕ}

/-- Add a bit into a specified wire. -/
def toggle (t : Fin d) (b : Fin 2) (z : Work d) : Work d :=
  Function.update z t (z t + b)

/-- Logical effect of one NOT on the work basis. -/
def flipWord (t : Fin d) (z : Work d) : Work d := toggle t 1 z

/-- Logical effect of a controlled NOT on the work basis. -/
def addWord (a t : Fin d) (z : Work d) : Work d := toggle t (z a) z

/-- Logical effect of a Toffoli on the work basis. -/
def productWord (a b t : Fin d) (z : Work d) : Work d := toggle t (z a * z b) z

/-- Three successive updates of a single threshold cell. -/
def updateWord (q : Fin d) (i j : Fin m) (z : Work (size m d)) : Work (size m d) :=
  let a := cell d i.castSucc j.succ
  let b := cell d i.castSucc j.castSucc
  let t := cell d i.succ j.succ
  let w := copy d i q
  productWord a w t (productWord b w t (addWord a t z))

/-- Initial column, row-major updates, and final copy. -/
def resultWord (m : ℕ) (hm : 0 < m) (q : Fin d) (z : Work (size m d)) : Work (size m d) :=
  let base := (List.finRange (m + 1)).foldl (fun w i ↦ flipWord (cell d i 0) w) z
  let table := (List.finRange m).foldl (fun w i ↦
    (List.finRange m).foldl (fun u j ↦ updateWord q i j u) w) base
  addWord (cell d (Fin.last m) (threshold m hm)) (output m d) table

end SpectralSoundness.Verifier.Vote

end
