/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Products
public import SpectralSoundness.Packets.Honest
public import SpectralSoundness.Packets.Validity
import Mathlib.Data.Rat.Lemmas

/-!
# Exact packet checks from local data

Symmetry and payload tests use different leaves. Symmetry coefficients are either zero
or the reciprocal of the factorial of the number of selected slots. A payload readout
instead names an input occurrence, an inclusion of the logical basis and a permutation
of the local payload basis; a skipped readout names no occurrence at all.

* `MatrixTemplate.packetAccept` implements the rational whole-packet orbit rule.
  `symmetryReject` complements their product, a joint pass for commuting blocks.
* `RowAction.template` implements the invalid-rejecting lifted test.
  `RowAction.eval_payload` specializes the permutation to polynomial recovery.
* `MatrixTemplate.colorReject` combines readouts in each legal label sector. Its bound,
  like the symmetry bound, depends on local table sizes but not on the input index type.
  `MatrixTemplate.Within.projector_accuracy` then supplies both rational width and
  operator accuracy for these templates and their repeated or reflected forms.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

open scoped Matrix.Norms.L2Operator

variable {α I J K L X F A : Type} {d m : ℕ}

namespace EntryBound

/-- Distinct labels force at most one matching permutation, so the numerator is at most one. -/
def packet (m : ℕ) : EntryBound := ⟨Nat.clog 2 m.factorial, 1⟩

/-- A lifted row is a double complement around the inclusion, tensored with identity. -/
def readout : EntryBound := literal.complement.complement.mul .unit

end EntryBound

namespace MatrixTemplate

section Slots

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq F]

/-- Restrict to selected registers while imposing equality on every spectator. -/
def onSlots (T : MatrixTemplate α (J → F)) (e : J ↪ I) : MatrixTemplate α (I → F) :=
  ⟨fun x y ↦ if ∀ i, i ∉ Set.range e → x i = y i then T.entry (x ∘ e) (y ∘ e) else .rat 0⟩

/-- A spectator mismatch is a zero entry; otherwise the selected coefficient is unchanged. -/
theorem Within.onSlots {T : MatrixTemplate α (J → F)} {a : EntryBound} (h : T.Within a)
    (e : J ↪ I) : (T.onSlots e).Within a := by
  intro i j
  simp only [MatrixTemplate.onSlots]
  split
  · exact h _ _
  · exact LiteralExpr.within_zero _

/-- The selected-register lookup agrees with the physical payload lift. -/
theorem eval_onSlots (T : MatrixTemplate α (J → F)) (e : J ↪ I) (v : α → ℂ) :
    (T.onSlots e).eval v = Packets.payloadLift e (T.eval v) := by
  ext x y
  rw [Packets.payloadLift_entry, eval_apply]
  simp only [onSlots, apply_ite (LiteralExpr.eval v), eval_apply, LiteralExpr.eval, Rat.cast_zero]

end Slots

section Symmetry

/-- A single rational leaf checks distinct labels and matching multisets of entire packets. -/
def packetAccept (I F A : Type) [Fintype I] [DecidableEq F] [DecidableEq A] :
    MatrixTemplate α (I → F × A) := rational Packets.packetEntry

variable [Fintype I] [DecidableEq F] [DecidableEq A]

/-- A slot upper bound suffices for every rational leaf, including the empty block. -/
theorem within_packetAccept (h : Fintype.card I ≤ m) :
    (packetAccept (α := α) I F A).Within (.packet m) := by
  intro x y
  change LiteralExpr.Within (.rat (α := α) (Packets.packetEntry x y)) _
  unfold Packets.packetEntry
  split
  · have hp := Nat.factorial_pos (Fintype.card I)
    simp only [LiteralExpr.Within, LiteralExpr.widthFactor, LiteralExpr.budget, EntryBound.packet,
      Rat.inv_natCast_num_of_pos hp, Rat.inv_natCast_den_of_pos hp, Int.natAbs_one,
      max_eq_right (Nat.one_le_iff_ne_zero.mpr hp.ne'), le_refl, and_true]
    exact Nat.clog_mono_right _ (Nat.factorial_le h)
  · exact LiteralExpr.within_zero _

variable [DecidableEq I] [Fintype F] [Fintype A]

/-- The factorial coefficient is exact. No approximation to a permutation average is used. -/
theorem eval_packetAccept (v : α → ℂ) :
    (packetAccept I F A).eval v = Packets.packetAccept I F A :=
  Matrix.ext fun x y ↦ Packets.packetEntry_cast x y

/-- The block rule also agrees with the selected-slot projector in a larger local table. -/
theorem eval_packetAcceptOn [Fintype J] [DecidableEq J] (e : J ↪ I) (v : α → ℂ) :
    ((packetAccept J F A).onSlots e).eval v = Packets.packetAcceptOn e F A := by
  rw [eval_onSlots, eval_packetAccept]
  ext x y
  rw [Packets.payloadLift_entry]
  simp only [Packets.packetAcceptOn, State.recoveryTest, Matrix.submatrix_apply,
    Packets.splitSlots_apply, Matrix.kronecker_apply, Matrix.one_apply, funext_iff,
    Subtype.forall, Function.comp_apply, mul_ite, mul_one, mul_zero]

end Symmetry

section Blocks

variable [Fintype I] [DecidableEq I] [DecidableEq F] [DecidableEq A]
    {S : K → Type} [∀ k, Fintype (S k)]

/-- Reject the complement of the product of block passes. Each block specifies positions
in the same local table; row and column assignments always include the untouched slots. -/
def symmetryReject (basis : Fin d ≃ (I → F × A)) (sel : ∀ k, S k ↪ I) (order : List K) :
    MatrixTemplate α (I → F × A) :=
  (ordered basis (fun k ↦ (packetAccept (S k) F A).onSlots (sel k)) order).complement

/-- The largest block controls all denominators, even for blocks of different sizes. -/
theorem within_symmetryReject (basis : Fin d ≃ (I → F × A)) (sel : ∀ k, S k ↪ I)
    (order : List K) (h : ∀ k, Fintype.card (S k) ≤ m) :
    (symmetryReject (α := α) basis sel order).Within
      (((EntryBound.packet m).ordered d order.length).complement) :=
  (within_ordered basis (fun k ↦ (within_packetAccept (h k)).onSlots (sel k)) order).complement

/-- The product order here is literal, without a commutation assumption. -/
theorem eval_symmetryReject [Fintype F] [Fintype A] [∀ k, DecidableEq (S k)]
    (basis : Fin d ≃ (I → F × A)) (sel : ∀ k, S k ↪ I) (order : List K) (v : α → ℂ) :
    (symmetryReject basis sel order).eval v =
      1 - (order.map fun k ↦ Packets.packetAcceptOn (sel k) F A).prod := by
  simp only [symmetryReject, eval_complement, eval_ordered, eval_packetAcceptOn]

end Blocks

end MatrixTemplate

/-- Original input addresses indexed by occurrence and by a pair of local qubit words. -/
abbrev RowAddress (arity : J → ℕ) := ProjectorAddress fun j ↦ Fin (arity j) → Fin 2

/-- The local routing data in one label sector. The inclusion and permutation are basis
maps, not matrices of unknown entries. Different active rows may use different alphabets. -/
inductive RowAction (arity : J → ℕ) (X : Type) where
  /-- A skipped test imposes no condition on the payload. -/
  | inactive
  /-- Recover symbols and retain the other coordinates, reading only the named occurrence. -/
  | active (j : J) {B G : Type} [DecidableEq B] [DecidableEq G]
      (e : (Fin (arity j) → Fin 2) ↪ B) (ρ : X ≃ B × G)

variable {arity : J → ℕ}
  (P : ∀ j, {M : QuditOperator 2 (Fin (arity j)) // IsOrthogonalProjector M})

namespace RowAction

/-- Compile a local routing choice, without looking at any literal values. -/
def template (r : RowAction arity X) : MatrixTemplate (RowAddress arity) X := by
  cases r with
  | inactive => exact .zero
  | active j e ρ =>
    let T := MatrixTemplate.projector (fun i ↦ Fin (arity i) → Fin 2) j
    exact (T.invalidReject e).recoveryTest ρ

/-- Mathematical action of a readout on the original projectors, with zero for a skip. -/
noncomputable def denote (r : RowAction arity X) : Matrix X X ℂ := by
  cases r with
  | inactive => exact 0
  | active j e ρ => exact State.recoveryTest ρ (State.invalidReject e (P j).val)

/-- Substitution in the compiled entry trees implements the full invalid-rejecting action. -/
theorem eval_template (r : RowAction arity X) :
    r.template.eval (ProjectorAddress.value P) = r.denote P := by
  cases r with
  | inactive => exact MatrixTemplate.eval_zero _
  | active j e ρ =>
    simp only [template, MatrixTemplate.eval_recoveryTest, MatrixTemplate.eval_invalidReject,
      MatrixTemplate.eval_projector, denote]

/-- Every readout has the same arithmetic bound, regardless of the choice of occurrence,
arity, role pattern, or recovery table. -/
theorem within_template (r : RowAction arity X) : r.template.Within .readout := by
  cases r with
  | inactive => exact MatrixTemplate.within_zero _
  | active j e ρ =>
    have h := MatrixTemplate.within_projector (fun i ↦ Fin (arity i) → Fin 2) j
    exact (h.invalidReject e).recoveryTest ρ

/-- Specializing the basis map to polynomial recovery yields the packet payload test,
with the inclusion applied separately to each recovered qubit. -/
theorem eval_payload [Field F] [DecidableEq F] [Fintype X] [DecidableEq X] {G : ℕ}
    (j : J) (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G)
    (chosen : Fin (arity j) → Finset (Fin (2 * G - 1))) (hc : ∀ i, (chosen i).card = G)
    (payload : (Σ i, ↥(chosen i)) ↪ X) (e : Fin 2 ↪ F) :
    (active (arity := arity) j e.arrowCongrRight
      (Packets.payloadRecovery z hG chosen hc payload)).template.eval (ProjectorAddress.value P) =
      Packets.payloadReject z hG chosen hc payload e (P j).val := by
  rw [eval_template]
  rfl

end RowAction

namespace MatrixTemplate

section Color

variable [DecidableEq L] [DecidableEq X]

/-- One vertex-color table, supplied with the finite row-copy order and the routing choice
for each row-copy in each label sector. -/
def colorReject (basis : Fin d ≃ X) (rows : L → K → RowAction arity X) (bad : L → Bool)
    (order : List K) : MatrixTemplate (RowAddress arity) (L × X) :=
  controlledReject basis (fun l k ↦ (rows l k).template) bad order

/-- A dimension and a local list length bound all sectors simultaneously. The number of
input occurrences is unrestricted and does not enter the bound. -/
theorem within_colorReject (basis : Fin d ≃ X) (rows : L → K → RowAction arity X)
    (bad : L → Bool) (order : List K) :
    (colorReject basis rows bad order).Within (EntryBound.readout.reject d order.length) :=
  within_controlledReject basis (fun l k ↦ (rows l k).within_template) bad order

/-- Exact agreement with the physical controlled reject in the state library's order. -/
theorem eval_colorReject [Fintype X] [Fintype K] (basis : Fin d ≃ X)
    (rows : L → K → RowAction arity X) (bad : L → Bool) :
    (colorReject basis rows bad Finset.univ.toList).eval (ProjectorAddress.value P) =
      State.controlledReject (fun l k ↦ (rows l k).denote P) bad := by
  simp only [colorReject, eval_controlledReject, RowAction.eval_template]

end Color

/-- One fixed pair of bounds handles every assignment of original projector literals,
even with repeated addresses. Only the local output dimension enters the final guard. -/
theorem Within.projector_accuracy [Fintype X] [DecidableEq X] {a : EntryBound}
    {T : MatrixTemplate (RowAddress arity) X} (h : T.Within a)
    (hd : Fintype.card X ≤ d) (p bits : ℕ) (w : RowAddress arity → RatPair)
    (hw : ∀ i, (w i).fits bits)
    (he : ∀ i, ‖(w i).toComplex - ProjectorAddress.value P i‖ ≤ dyadicError (p + a.guard d)) :
    (∀ i j, (T.evalRat w i j).fits (a.width * (bits + 1))) ∧
      ‖(T.evalRat w).map RatPair.toComplex - T.eval (ProjectorAddress.value P)‖ ≤ dyadicError p :=
  ⟨h.fits_evalRat hw, h.norm_evalRat_sub_eval_le hd p (ProjectorAddress.norm_value_le P) he⟩

/-- For the repeated color test the guard and width use only the payload dimension,
the local row-copy count, the site alphabet, the support size and the copy count.
The comparison is with the exact physical matrix, not its rounded substitute. -/
theorem repeatedColor_accuracy [Fintype X] [DecidableEq X] [DecidableEq L] [Fintype K]
    {q s : ℕ} (basis : Fin d ≃ X) (rows : L → K → RowAction arity X) (bad : L → Bool)
    (layout : (Fin s → Fin q) ≃ L × X) (t p bits : ℕ) (w : RowAddress arity → RatPair)
    (hw : ∀ i, (w i).fits bits)
    (he : ∀ i, ‖(w i).toComplex - ProjectorAddress.value P i‖ ≤ dyadicError
      (p + ((EntryBound.readout.reject d (Fintype.card K)).repeated t).guard ((q ^ t) ^ s))) :
    let T := ((colorReject basis rows bad Finset.univ.toList).pullback layout).repeated t
    let H := State.controlledReject (fun l k ↦ (rows l k).denote P) bad
    let a := (EntryBound.readout.reject d (Fintype.card K)).repeated t
    (∀ i j, (T.evalRat w i j).fits (a.width * (bits + 1))) ∧
      ‖(T.evalRat w).map RatPair.toComplex -
        Repetition.repeated t (H.submatrix layout layout)‖ ≤ dyadicError p := by
  have hb := ((within_colorReject basis rows bad Finset.univ.toList).pullback layout).repeated t
  rw [Finset.length_toList, Finset.card_univ] at hb
  have hd : Fintype.card (Fin s → Fin (q ^ t)) ≤ (q ^ t) ^ s := by
    simp only [Fintype.card_fun, Fintype.card_fin, le_refl]
  simpa only [eval_repeated, eval_pullback, eval_colorReject] using
    hb.projector_accuracy P hd p bits w hw he

end MatrixTemplate

end SpectralSoundness.Reduction

end
