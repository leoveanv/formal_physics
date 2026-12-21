/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Shape

/-!
# Finite data for one selected row entry

A factor may be inactive, reject unconditionally on an invalid symbol,
or read one matrix entry. The decision retains a typed address until the
last step. Its bounded code stores only a branch and the two basis words:
the occurrence index is already held by the calling scan.

* `inspect` compares the entire spectator, including omitted evaluations.
* `choice` applies this rule to the actual color routing action.
* `Decision.bits` does not use a wire name, a literal or its approximation.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Physical Compute Reduction

/-- A constant entry or an entry of one input projector. -/
inductive Decision (A : Type) where
  | constant (bit : Bool)
  | read (a : A)

/-- Evaluate a single decision using the supplied address environment. -/
def Decision.value {A : Type} (f : A → RatPair) : Decision A → RatPair
  | .constant b => ⟨if b then 1 else 0, 0⟩
  | .read a => f a

/-- The basis strings have the declared arity. The invocation separately
retains the occurrence position in the positive-row table. -/
def Decision.bits {I : Type} {a : I → ℕ} : Decision (RowAddress a) → Bits
  | .constant b => [false, b]
  | .read q => true :: pack (LiteralQuery.basis q.out) (LiteralQuery.basis q.src)

/-- A decision may read this occurrence or return a constant. -/
def Decision.atRow {I : Type} {a : I → ℕ} (i : I) : Decision (RowAddress a) → Prop
  | .constant _ => True
  | .read q => q.row = i

/-- Two recovered words address a literal only when both are in the qubit image.
An invalid symbol rejects on the diagonal. -/
def decideCell {I U : Type} [DecidableEq U] {a : I → ℕ} (i : I)
    (e : (Fin (a i) → Fin 2) ↪ U) (x y : U) : Decision (RowAddress a) :=
  if hx : x ∈ Set.range e then
    if hy : y ∈ Set.range e then
      .read ⟨i, e.invOfMemRange ⟨x, hx⟩, e.invOfMemRange ⟨y, hy⟩⟩
    else .constant (decide (x = y))
  else .constant (decide (x = y))

/-- The pass ignores all spectators, so distinct spectators force an off-block zero. -/
def inspect {I X : Type} {a : I → ℕ} (r : RowAction a X) (x y : X) :
    Decision (RowAddress a) := by
  cases r with
  | inactive => exact .constant false
  | active i e recov =>
    exact if (recov x).2 = (recov y).2 then decideCell i e (recov x).1 (recov y).1
      else .constant false

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Apply the selected row-copy rule in fixed coordinates. -/
noncomputable def choice (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G) (w : Fin N)
    (c : Fin g) (i : p.ColorRow w c) (seed : F × F) (l : Labels G B F)
    (x y : Payload G B F) : Decision (RowAddress fun j ↦ (p.row j).arity) :=
  inspect (p.colorRowAction hG w c (labelsAt p w l) (i, seed))
    (payloadAt p w x) (payloadAt p w y)

end SpectralSoundness.Access

end
