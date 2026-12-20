/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Payload
public import SpectralSoundness.ShareCode.Recovery
public import SpectralSoundness.State.Reset
public import SpectralSoundness.Hamiltonian.QuditOperator
public import Mathlib.Data.Fintype.Sigma

/-!
# The physical rejection test for a fixed choice of shares

Each operand supplies exactly the threshold number of field symbols, not a purported full
codeword. Interpolate those symbols independently and retain the computed missing evaluations.
The resulting change of basis is reversible on the entire space, even if different selections
would give incompatible answers. Rejection acts only on the recovered row in this basis.

* `chosenRecovery` groups the selected ports by operand and applies the share permutations.
* `payloadRecovery` also carries along all unused physical registers.
* `payloadReject` rejects every invalid row and otherwise performs the given qubit check.
  The two entry formulas and `isOrthogonalProjector_payloadReject` certify this action.
-/

public section

namespace SpectralSoundness.Packets

open State

variable {F X : Type} [Field F] {G a : ℕ} (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G)
    (chosen : Fin a → Finset (Fin (2 * G - 1))) (hchosen : ∀ i, (chosen i).card = G)
    (payload : (Σ i, ↥(chosen i)) ↪ X)

/-- On the selected registers, separate the vector of recovered symbols from the missing
values computed by interpolation for each operand. -/
@[expose] noncomputable def chosenRecovery :
    ((Σ i, ↥(chosen i)) → F) ≃ (Fin a → F) × (∀ i, ↥(chosen i)ᶜ → F) := by
  let group := Equiv.piCurry fun i (_ : chosen i) ↦ F
  let recover := Equiv.piCongrRight fun i ↦ ShareCode.recovery z hG (chosen i) (hchosen i)
  exact (group.trans recover).trans (Equiv.arrowProdEquivProdArrow _ _ _)

/-- Extend row recovery to all payloads. The second garbage factor is the untouched part
of the assignment, not a second input to the interpolation. -/
@[expose] noncomputable def payloadRecovery :
    (X → F) ≃ (Fin a → F) × (∀ i, ↥(chosen i)ᶜ → F) × ({x // x ∉ Set.range payload} → F) :=
  ((payloadBasis F payload).trans
    ((chosenRecovery z hG chosen hchosen).prodCongr (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)

/-- For each operand the recovered symbol and computed missing values are exactly the
outputs of the threshold permutation on its own selected payloads. -/
theorem payloadRecovery_apply (x : X → F) (i : Fin a) :
    let r := payloadRecovery z hG chosen hchosen payload x
    (r.1 i, r.2.1 i) = ShareCode.recovery z hG (chosen i) (hchosen i)
      (fun j ↦ x (payload ⟨i, j⟩)) := rfl

/-- Unselected basis symbols survive recovery verbatim. -/
theorem payloadRecovery_unused (x : X → F) (j : {j // j ∉ Set.range payload}) :
    (payloadRecovery z hG chosen hchosen payload x).2.2 j = x j := rfl

variable [Fintype X] [DecidableEq X] [DecidableEq F] (e : Fin 2 ↪ F)

/-- Pull the invalid-rejecting row operator back through the concrete basis permutation.
No register outside the chosen payloads is checked for code consistency. -/
@[expose] noncomputable def payloadReject (h : QuditOperator 2 (Fin a)) :
    Matrix (X → F) (X → F) ℂ :=
  recoveryTest (payloadRecovery z hG chosen hchosen payload) (invalidReject e.arrowCongrRight h)

/-- One recovered symbol outside the qubit image forces rejection of the whole column,
even if all other operands are valid. -/
theorem payloadReject_apply_of_notMem (h : QuditOperator 2 (Fin a)) {y : X → F} {i : Fin a}
    (hy : (payloadRecovery z hG chosen hchosen payload y).1 i ∉ Set.range e) (x : X → F) :
    payloadReject z hG chosen hchosen payload e h x y = (1 : Matrix _ _ ℂ) x y :=
  recoveryTest_invalidReject_apply_of_notMem _ _ h (notMem_range_row_of_notMem e hy) x

-- On the image, the inclusion intertwiner identifies each coefficient of the logical matrix.
private theorem invalidReject_apply_image {A B : Type} [Fintype A] [DecidableEq A]
    [Finite B] [DecidableEq B] (f : A ↪ B) (H : Matrix A A ℂ) (u v : A) :
    invalidReject f H (f u) (f v) = H u v := by
  let _ := Fintype.ofFinite B
  have he := invalidReject_mul_basisInclusion f H
  rw [mul_basisInclusion] at he
  have entry := congrArg (fun M ↦ M (f u) v) he
  simpa only [Matrix.submatrix_apply, id_eq, Matrix.mul_apply, basisInclusion_apply,
    f.injective.eq_iff, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq] using entry

/-- Between valid recovered words the test has precisely the logical matrix elements and
cannot mix different garbage strings. In particular it need not be diagonal in qubit values. -/
theorem payloadReject_apply_image [Finite F] (h : QuditOperator 2 (Fin a)) {x y : X → F}
    {u v : Fin a → Fin 2}
    (hx : (payloadRecovery z hG chosen hchosen payload x).1 = e.arrowCongrRight u)
    (hy : (payloadRecovery z hG chosen hchosen payload y).1 = e.arrowCongrRight v) :
    payloadReject z hG chosen hchosen payload e h x y =
      if (payloadRecovery z hG chosen hchosen payload x).2 =
        (payloadRecovery z hG chosen hchosen payload y).2 then h u v else 0 := by
  simp only [payloadReject, recoveryTest, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    hx, hy, invalidReject_apply_image, Matrix.one_apply, mul_ite, mul_one, mul_zero]

variable [Fintype F]

/-- Lifting a logical projector gives a star projection in each label sector. -/
theorem isStarProjection_payloadReject {h : QuditOperator 2 (Fin a)}
    (hh : IsOrthogonalProjector h) :
    IsStarProjection (payloadReject z hG chosen hchosen payload e h) :=
  isStarProjection_recoveryTest _ (isStarProjection_invalidReject _
    ((isOrthogonalProjector_iff_isStarProjection _).mp hh))

/-- A logical projector remains an orthogonal projector under the fixed-choice lift. -/
theorem isOrthogonalProjector_payloadReject {h : QuditOperator 2 (Fin a)}
    (hh : IsOrthogonalProjector h) :
    IsOrthogonalProjector (payloadReject z hG chosen hchosen payload e h) :=
  (isOrthogonalProjector_iff_isStarProjection _).mpr
    (isStarProjection_payloadReject z hG chosen hchosen payload e hh)

end SpectralSoundness.Packets

end
