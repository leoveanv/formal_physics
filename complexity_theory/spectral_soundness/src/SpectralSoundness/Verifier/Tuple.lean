/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Vote
public import SpectralSoundness.State.Tensor

/-!
# Basis coordinates for the repeated verifier

A work assignment separates into a tuple of full copy assignments and
the scratch assignment. A tuple of witness words embeds with all local
ancillas and all majority workspace zero. After the disjoint computation
the rows of that same tuple index the independent outcome projections.
The test for one is strict majority; the zero test is strict majority of
zeros when the number of copies is odd.

* `tuple` and `inclusion` place the independent copies on the enlarged register.
* `wins` and `majority` describe the decision on the output flags.
-/

@[expose] public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix State
open scoped Matrix

variable {m d : ℕ}

/-- An array of work words and a scratch word, in physical wire order. -/
def tuple (z : Fin m → Work d) (s : Work (scratch m)) : Work (size m d) :=
  Fin.append (fun j ↦ z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) s

/-- Embed arbitrary joint witness assignments into the initialized copy register. -/
def initial (V : Circuit) (z : Fin m → Work V.witness) : Work (size m V.wires) :=
  tuple (fun i ↦ V.cleanWord (z i)) 0

/-- The basis inclusion as a matrix. -/
noncomputable def inclusion (m : ℕ) (V : Circuit) :
    Matrix (Work (size m V.wires)) (Fin m → Work V.witness) ℂ :=
  Matrix.of fun z w ↦ if z = initial V w then 1 else 0

/-- The output bits in increasing copy order. -/
def flags (q : Fin d) (z : Fin m → Work d) : Fin m → Bool :=
  fun i ↦ decide (z i q = 1)

/-- The Boolean majority criterion. No parity assumption enters the definition. -/
def wins (b : Fin m → Bool) : Bool := decide (m < 2 * ∑ i, (b i).toNat)

/-- Select all outcomes with more than half of the requested bit. -/
noncomputable def majority {A : Type} [DecidableEq A] (m : ℕ) (P : Matrix A A ℂ) :
    Matrix (Fin m → A) (Fin m → A) ℂ :=
  ∑ z : Fin m → Bool, if wins z then
    wireTensor (A := fun _ : Fin m ↦ A) (B := fun _ ↦ A)
      (fun i ↦ if z i then P else 1 - P) else 0

/-- The complete pre-routing work computation. -/
def program (m : ℕ) (hm : 0 < m) (V : Circuit) : List (Step (size m V.wires)) :=
  copies m V ++ gates m hm V.output

/-- Columns of the initialized majority computation. -/
noncomputable def evolved (m : ℕ) (hm : 0 < m) (V : Circuit) :=
  product (program m hm V) * inclusion m V

end SpectralSoundness.Verifier.Vote

end
