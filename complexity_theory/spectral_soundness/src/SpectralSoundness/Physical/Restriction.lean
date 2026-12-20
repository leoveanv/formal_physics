/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Blocks
public import SpectralSoundness.Hamiltonian.EmbedOperator
import SpectralSoundness.Hamiltonian.EnergyBounds
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Restricting the cloud permutation test to physical sites

A site set specifies one slot subset in each source, the same subset for all its roles.
In the local basis we test just these slots. To compare the embedded check with the
cloud operator, expand the two matrix entries on arbitrary words, including malformed
ones. All identity factors on unused slots combine into precisely the condition that
the unused site symbols agree.

* `symmetryAccept` and `symmetryReject` are complementary projectors on the selected sites.
* `cloudAccept` acts on the entire collection of clouds, with the other packets untouched.
* `embedOperator_symmetryAccept` and `embedOperator_symmetryReject` identify both embeddings
  in the original site basis; reindexing exposes the corresponding cloud matrices.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State Packets
open scoped Kronecker

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I) (S : Finset (Fin N))

/-- The selected sites contribute all their offsets to this source, even when some
sites have no packets of that source. An endpoint in a loop contributes only once. -/
abbrev SlotsOn (x : Fin N) := {s : CloudSlots p.count x // s.1 ∈ S}

/-- Inclusion of the selected packets, retaining both site and offset. -/
@[expose] def slotPorts (x : Fin N) : p.SlotsOn S x ↪ CloudSlots p.count x :=
  Function.Embedding.subtype _

/-- Site symbols on the selected support, decoded into the corresponding cloud blocks. -/
@[expose] def regroupOn : (↥S → Fin p.dimension) ≃
    ((x : Fin N) → Fin (2 * G - 1) → p.SlotsOn S x → F × (F → F)) :=
  regroupOnEquiv p.count p.colSum p.index (2 * G - 1) S

variable [Fintype F] [DecidableEq F]

/-- Test the selected whole packets in each wire-role block, before encoding as sites. -/
@[expose] noncomputable def selectedAccept :=
  wireTensor fun x : Fin N ↦ wireTensor fun _ : Fin (2 * G - 1) ↦
    packetAccept (p.SlotsOn S x) F (F → F)

/-- Local acceptance in the actual alphabet. No extension of the input word is chosen. -/
@[expose] noncomputable def symmetryAccept : QuditOperator p.dimension ↥S :=
  (p.selectedAccept S).submatrix (p.regroupOn S) (p.regroupOn S)

open scoped Classical in
/-- The single local rejection event: the complement of joint acceptance, pulled back
to the site basis rather than a sum of the individual tests. -/
@[expose] noncomputable def symmetryReject : QuditOperator p.dimension ↥S :=
  (1 - p.selectedAccept S).submatrix (p.regroupOn S) (p.regroupOn S)

/-- The basis permutation preserves the identity, so the two local outcomes sum to one. -/
theorem symmetryReject_eq_one_sub : p.symmetryReject S = 1 - p.symmetryAccept S := by
  classical
  rw [symmetryReject, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
    Matrix.submatrix_one_equiv]
  rfl

/-- Independent symmetric distinct-label tests give a projective local acceptance event. -/
theorem isOrthogonalProjector_symmetryAccept : IsOrthogonalProjector (p.symmetryAccept S) := by
  have h : IsStarProjection (p.selectedAccept S) :=
    isStarProjection_wireTensor fun _ ↦ isStarProjection_wireTensor fun _ ↦
      isStarProjection_packetAccept _ _ _
  refine ⟨Matrix.IsHermitian.submatrix h.isSelfAdjoint _, ?_⟩
  rw [symmetryAccept, Matrix.submatrix_mul_equiv, h.isIdempotentElem.eq]

/-- Orthogonal projectivity of the actual local reject, including singleton supports. -/
theorem isOrthogonalProjector_symmetryReject : IsOrthogonalProjector (p.symmetryReject S) := by
  rw [symmetryReject_eq_one_sub, isOrthogonalProjector_iff_isStarProjection]
  exact ((isOrthogonalProjector_iff_isStarProjection _).mp
    (p.isOrthogonalProjector_symmetryAccept S)).one_sub

/-- In full cloud coordinates, test just the slots at selected sites in each role.
The complementary packets stay in the same word. -/
@[expose] noncomputable def cloudAccept : Matrix (∀ x, p.Cloud x) (∀ x, p.Cloud x) ℂ :=
  wireTensor fun x ↦ wireTensor fun _ : Fin (2 * G - 1) ↦
    packetAcceptOn (p.slotPorts S x) F (F → F)

/-- The full cloud operator is a projection even when some blocks are empty. -/
theorem isStarProjection_cloudAccept : IsStarProjection (p.cloudAccept S) :=
  isStarProjection_wireTensor fun _ ↦ isStarProjection_wireTensor fun _ ↦
    isStarProjection_packetAcceptOn _

-- The spectators in the split word are indexed by the complement of the port range.
-- For an inclusion that is precisely the set of slots whose sites are outside S.
private theorem packetAcceptOn_entry (x : Fin N) (u v : CloudSlots p.count x → F × (F → F)) :
    packetAcceptOn (p.slotPorts S x) F (F → F) u v =
      if ∀ s, s.1 ∉ S → u s = v s then
        packetAccept (p.SlotsOn S x) F (F → F) (u ∘ p.slotPorts S x) (v ∘ p.slotPorts S x)
      else 0 := by
  classical
  have hr : Set.range (p.slotPorts S x) = {s | s.1 ∈ S} := Subtype.range_val_subtype
  have he : (u ∘ (Subtype.val : {s // s ∉ Set.range (p.slotPorts S x)} → _)) =
      v ∘ Subtype.val ↔ ∀ s, s.1 ∉ S → u s = v s := by
    simp only [funext_iff, Function.comp_apply, Subtype.forall, hr, Set.mem_ofPred_eq]
  rw [packetAcceptOn, recoveryTest, Matrix.submatrix_apply, Matrix.kronecker_apply,
    splitSlots_apply, splitSlots_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  exact ite_cond_congr (propext he)

/-- Entrywise embedding law. The local restriction is definitional; the unused-site
guard is equivalent to all the unused-slot guards, not just implied by them. -/
theorem embedOperator_symmetryAccept :
    embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryAccept S) =
      (p.cloudAccept S).submatrix p.regroup p.regroup := by
  classical
  ext u v
  have hr : Set.range (Function.Embedding.subtype (· ∈ S)) = (S : Set (Fin N)) :=
    Subtype.range_val
  have he : (∀ w, w ∉ Set.range (Function.Embedding.subtype (· ∈ S)) → u w = v w) ↔
      ∀ x j (s : CloudSlots p.count x), s.1 ∉ S → p.regroup u x j s = p.regroup v x j s := by
    rw [hr]
    exact eqOn_iff_regroupEquiv p.count p.colSum p.index (2 * G - 1) (↑S)ᶜ u v
  simp only [Hamiltonian.embedOperator_entry, symmetryAccept, selectedAccept, cloudAccept,
    Matrix.submatrix_apply, wireTensor_apply, packetAcceptOn_entry, Fintype.prod_ite_zero]
  split
  next h =>
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    rw [ite_eq_left (he.mp h x)]
    rfl
  next h =>
    obtain ⟨x, hx⟩ := not_forall.mp (mt he.mpr h)
    exact (Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)).symm

/-- In cloud coordinates no site identities remain to be supplied: each block already
contains its own spectator identity. -/
theorem reindex_embedOperator_symmetryAccept :
    Matrix.reindex p.regroup p.regroup
      (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryAccept S)) =
      p.cloudAccept S := by
  rw [embedOperator_symmetryAccept]
  exact (Matrix.reindex p.regroup p.regroup).apply_symm_apply (p.cloudAccept S)

/-- Complementing the selected operator commutes with adjoining spectator identities
and pulling back along any basis permutation. -/
theorem recoveryTest_one_sub {X Y Z : Type*} [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (e : X ≃ Y × Z) (A : Matrix Y Y ℂ) :
    recoveryTest e (1 - A) = 1 - recoveryTest e A := by
  have hid : recoveryTest e (1 : Matrix Y Y ℂ) = 1 := by
    rw [recoveryTest, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  rw [← hid]
  ext u v
  simp only [recoveryTest, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.sub_apply, sub_mul]

-- Match the physical embedding's classical equality test on the untouched words.
private theorem embed_one_sub {q : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : ι ↪ κ) (A : QuditOperator q ι) :
    embedOperator e (1 - A) = 1 - embedOperator e A := by
  let _ : DecidableEq ({i // i ∉ Set.range e} → Fin q) := fun x y ↦
    Classical.propDecidable (x = y)
  exact recoveryTest_one_sub (Hamiltonian.wireBasis e) A

/-- The global reject in the site basis is exactly the complement of the cloud product. -/
theorem embedOperator_symmetryReject :
    embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) =
      (1 - p.cloudAccept S).submatrix p.regroup p.regroup := by
  classical
  rw [symmetryReject_eq_one_sub, Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply,
    Matrix.submatrix_one_equiv, ← embedOperator_symmetryAccept]
  exact embed_one_sub _ _

/-- Conjugating the embedded physical reject gives the exact cloud reject on all words. -/
theorem reindex_embedOperator_symmetryReject :
    Matrix.reindex p.regroup p.regroup
      (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S)) =
      1 - p.cloudAccept S := by
  rw [embedOperator_symmetryReject]
  exact (Matrix.reindex p.regroup p.regroup).apply_symm_apply (1 - p.cloudAccept S)

end SpectralSoundness.Physical.Plan

end
