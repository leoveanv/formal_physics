/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Validity

/-!
# Locality and decoder comparison for a packet row

Fix the available roles and payload locations in one label sector. Regrouping the garbage
identifies the physical test with a lift of a matrix on exactly those locations. Thus rows
with disjoint payloads can be tested jointly. For decoding, use the very same recovery and
reset only invalid symbols. This comparison does not relate two different choices of roles.

* `payloadReject_entry` separates the active coefficient from the idle identity.
* `commute_payloadReject_of_disjoint` needs only disjointness of the two payload ranges.
* `mass_resetRow_payloadRecovery_le` charges logical rejection after reset to the actual
  physical test, retaining the whole reference and without normalizing any branch.
-/

public section

namespace SpectralSoundness.Packets

open State

variable {F X : Type} [Field F] [DecidableEq F] [Fintype X] [DecidableEq X]
    {G a : ℕ} (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G)
    (chosen : Fin a → Finset (Fin (2 * G - 1))) (hchosen : ∀ i, (chosen i).card = G)
    (payload : (Σ i, ↥(chosen i)) ↪ X) (e : Fin 2 ↪ F)

/-- The identity on the joint garbage splits into the identity on the computed evaluations
and the identity on the untouched registers. Only the former belongs to the local matrix. -/
theorem payloadReject_eq_payloadLift (h : QuditOperator 2 (Fin a)) :
    payloadReject z hG chosen hchosen payload e h =
      payloadLift payload (recoveryTest (chosenRecovery z hG chosen hchosen)
        (invalidReject e.arrowCongrRight h)) := by
  unfold payloadReject payloadRecovery payloadLift recoveryTest
  rw [← Matrix.one_kronecker_one, ← Matrix.kronecker_assoc']
  rfl

/-- For equal idle assignments the entry depends only on the chosen payloads. Distinct idle
assignments have zero transition amplitude, not merely equal rejection probabilities. -/
theorem payloadReject_entry (h : QuditOperator 2 (Fin a)) (x y : X → F) :
    payloadReject z hG chosen hchosen payload e h x y =
      if ∀ j, j ∉ Set.range payload → x j = y j then
        recoveryTest (chosenRecovery z hG chosen hchosen) (invalidReject e.arrowCongrRight h)
          (x ∘ payload) (y ∘ payload)
      else 0 := by
  rw [payloadReject_eq_payloadLift, payloadLift_entry]

variable [Fintype F]

/-- Even rows of different arities with different selected roles commute if the physical
payload ranges are disjoint. They may share the same enclosing site. -/
theorem commute_payloadReject_of_disjoint {b : ℕ}
    (chosen' : Fin b → Finset (Fin (2 * G - 1))) (hchosen' : ∀ i, (chosen' i).card = G)
    (payload' : (Σ i, ↥(chosen' i)) ↪ X) (h : QuditOperator 2 (Fin a))
    (h' : QuditOperator 2 (Fin b)) (hd : Disjoint (Set.range payload) (Set.range payload')) :
    Commute (payloadReject z hG chosen hchosen payload e h)
      (payloadReject z hG chosen' hchosen' payload' e h') := by
  rw [payloadReject_eq_payloadLift, payloadReject_eq_payloadLift]
  exact commute_payloadLift_of_disjoint _ _ _ _ hd

/-- For any entangled amplitude matrix, charge wirewise reset followed by the logical check
to the pre-recovery rejection mass. No global code validity or independence is required. -/
theorem mass_resetRow_payloadRecovery_le {C : Type*} [Fintype C] (d : Fin 2)
    {h : QuditOperator 2 (Fin a)} (hh : IsOrthogonalProjector h) (ψ : Matrix (X → F) C ℂ) :
    mass (h * resetState (resetRow e d a)
      (recoverWithReference (payloadRecovery z hG chosen hchosen payload) ψ)) ≤
        mass (payloadReject z hG chosen hchosen payload e h * ψ) :=
  mass_resetRow_recovery_le e d _ ((isOrthogonalProjector_iff_isStarProjection _).mp hh) ψ

end SpectralSoundness.Packets

end
