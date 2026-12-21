/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Events

/-!
# Relocation traces with a live permutation

A position in the enlarged register represents either an original wire
or a reserved target. A move transposes those two virtual indices before
the current permutation. It emits a SWAP between their current locations.
The unused target index is determined by the number of moves already made.

A trace carries intermediate permutations for proofs, not as advice to
the circuit printer. The printed bits only describe physical operations
and the final output location.

* `advance` and `exchange` move one location to its fresh target.
* `Trace` and `Routed` certify the chronological sequence and final placement.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History

variable {d n : ℕ}

/-- The two work and spare addresses are distinct even before applying
the current permutation. -/
def swapPorts (w : Fin d) (i : Fin n) : Fin 2 ↪ Fin (d + n) where
  toFun j := if j = 0 then Fin.castAdd n w else Fin.natAdd d i
  inj' := by
    intro a b h
    dsimp only at h
    have ne : Fin.castAdd n w ≠ Fin.natAdd d i := by
      simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      omega
    split_ifs at h <;> first | exact (ne h).elim | exact (ne h.symm).elim | omega

namespace Routing

/-- Apply the transposition in the original coordinates and advance the queue. -/
def advance (r : Routing d n) (w : Fin d) (i : Fin n) : Routing d n :=
  ⟨r.used + 1, (Equiv.swap (Fin.castAdd n w) (Fin.natAdd d i)).trans r.perm⟩

/-- Place one routing swap at the two physical locations. -/
def exchange (r : Routing d n) (w : Fin d) (i : Fin n) : Step (d + n) :=
  ⟨.swap, (swapPorts w i).trans r.perm.toEmbedding⟩

/-- The selected physical instruction and the next permutation at a single step.
A move must take the next unused target. -/
inductive Emit : Routing d n → Event d → Step (d + n) → Routing d n → Prop where
  | apply (r : Routing d n) (g : Step d) : Emit r (.apply g) (g.place r.live) r
  | move (r : Routing d n) (w : Fin d) (i : Fin n) (h : i.val = r.used) :
      Emit r (.move w) (r.exchange w i) (r.advance w i)

/-- Process an event list from left to right. -/
inductive Trace : Routing d n → List (Event d) → List (Step (d + n)) → Routing d n → Prop where
  | nil (r : Routing d n) : Trace r [] [] r
  | cons {r q t e g es gs} : Emit r e g q → Trace q es gs t →
      Trace r (e :: es) (g :: gs) t

/-- The capacity is exactly the number of elementary operand occurrences. -/
def Routed (P : Plan d) (Q : Plan (d + operands P.steps)) : Prop :=
  let n := operands P.steps
  ∃ r : Routing d n, Trace (start d n) (P.steps.flatMap events) Q.steps r ∧
    Q.zeros = P.zeros.map (Fin.castAdd n) ++ (List.finRange n).map (Fin.natAdd d) ∧
    Q.output = r.live P.output

end Routing

end SpectralSoundness.Verifier

end
