/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Context

/-!
# Entry evaluation in fixed coordinates

The contraction order is a list of row-copy indices that can depend on
the input. The matrix axis, in contrast, has a fixed enumeration. These
interfaces name the dense rational result and the exact binary operand
used for an individual fetch.

* `atCell` reads one rational matrix entry after substitution.
* `portTemplate` moves the physical template to ordered ports.
* `blockAt` uses that order for an arbitrary check on a fixed number of sites.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Compute Input Schedule Reduction Physical Walk

/-- Rational value at two specified coordinates. -/
def atCell {A X : Type} (T : MatrixTemplate A X) (v : A → RatPair) (u w : X) : Bits :=
  ((T.entry u w).evalRat v).word

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {Q : Matrix (Fin N) (Fin N) ℝ}

/-- The field enumeration used inside a payload matrix multiplication. -/
abbrev innerSize (G B : ℕ) := Physical.Plan.colorPayloadDimension G B

/-- Restrict one block to the increasing order of the actual physical ports. -/
noncomputable def portTemplate (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G)
    (r : PacketRow Q (g + 1)) :
    MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (Fin (rowSites r).card → Fin (dim G B)) :=
  ((p.checkRun hG r).value.pullback
    (((rowSites r).orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl (Fin p.dimension))))

variable {k Δ j : ℕ}

open Classical in
/-- Addressing one block on a branch whose actual arity is known. The cast
aligns the port count without moving a port. -/
noncomputable def blockAt (s : Served k Δ j) (hj : 0 < j) (a : ℕ)
    (h : (rowSites (selected s.selection)).card = a) :
    MatrixTemplate (Location s.selection.active) (Fin a → Fin (alphabetSize k Δ j)) :=
  (portTemplate (layout s.selection.active j) (gain_ge_two hj) (selected s.selection)).pullback
    ((finCongr h.symm).arrowCongr (Equiv.refl _))

end SpectralSoundness.Access

end
