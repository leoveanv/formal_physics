/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Cells

/-!
# The local recovery rule without global source names

* `maskRoles` selects the same first matching roles using just the
  Boolean mask for one row's ports.
* `correctPositions` specifies the unique packet chosen in each such role,
  including the register position from the second seed coordinate.
* `cellCode` performs the two finite interpolations in fixed coordinates
  and compares the entire remaining data. The occurrence name is omitted
  because it is already carried by the row scan.

A rule can be checked on the actual mask without promising that an
arbitrary mask is realizable by a physical plan.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Packets Reduction Compute

variable {a G B : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Offers of one operand at one role. -/
def offers (m : Mask a B) (l : Labels G B F) (i : Fin a) (j : Fin (2 * G - 1)) : Finset F :=
  (Finset.univ.filter fun b ↦ m i b).image fun b ↦ l (j, b)

/-- Threshold selection with the fixed slopes, in increasing role order. -/
def maskRoles (z : Fin (2 * G - 1) ↪ F) (m : Mask a B) (l : Labels G B F) (seed : F × F) :
    Fin a → Finset (Fin (2 * G - 1)) := fun i ↦ firstRoles z (offers m l i) seed

/-- Each address points to the unique matching label of the operand's source.
Quantifying over all offsets makes uniqueness explicit in the condition. -/
def correctPositions (z : Fin (2 * G - 1) ↪ F) (m : Mask a B) (l : Labels G B F)
    (seed : F × F) (R : Fin a → Finset (Fin (2 * G - 1)))
    (f : (Σ i, ↥(R i)) ↪ Position G B F) : Prop :=
  ∀ (i : Fin a) (j : R i), ∃ b : Fin B,
    f ⟨i, j⟩ = (j.val, b, seed.2) ∧
    ∀ c : Fin B, c = b ↔ (m i c = true ∧ l (j.val, c) = requestedLabel z seed j.val)

/-- Record a single entry in fixed coordinates. Only the two basis words,
not the name of the input row, are part of the resulting code. -/
noncomputable def cellCode (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G) (qubit : Fin 2 ↪ F)
    (R : Fin a → Finset (Fin (2 * G - 1))) (h : ∀ i, (R i).card = G)
    (f : (Σ i, ↥(R i)) ↪ Position G B F) (x y : Payload G B F) : Bits := by
  classical
  let recov := payloadRecovery z hG R h f
  let action : RowAction (fun _ : Unit ↦ a) (Payload G B F) :=
    .active () qubit.arrowCongrRight recov
  exact (inspect action x y).bits

/-- A decision at a legal label array is determined by the row's masks and
the two payloads, with no global array or occurrence identifier. -/
def rule (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G) (qubit : Fin 2 ↪ F)
    (m : Mask a B) (l : Labels G B F) (seed : F × F) (x y : Payload G B F) (code : Bits) : Prop :=
  let R := maskRoles z m l seed
  (¬(∀ i, (R i).card = G) ∧ code = [false, false]) ∨
    ∃ (h : ∀ i, (R i).card = G) (f : (Σ i, ↥(R i)) ↪ Position G B F),
      correctPositions z m l seed R f ∧ code = cellCode z hG qubit R h f x y

end SpectralSoundness.Access

end
