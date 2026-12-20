/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.SampledHamiltonian
public import SpectralSoundness.State.Mass
public import SpectralSoundness.Walk.Damage
public import SpectralSoundness.Walk.Enumeration
import SpectralSoundness.Hamiltonian.EnergyBounds

/-!
# The projector ensemble of a packet block

A row projector reads assignments on its actual set of sites. The ensemble instead
numbers the ports from zero, in increasing site order. Pulling both matrix indices
back along this change of coordinates leaves the embedded operator unchanged:
active assignments agree and the idle sites are the same in both descriptions.

* `portProjector` and `embedProjector_portProjector` implement this conversion even
  for a unary row or a loop. No assumption on the input state is needed.
* `packetEnsemble` supplies the normalized prices and the bounded layout. Only the
  local projectors are supplied as check data, not a spectral estimate.
* `sampledHamiltonian_packetEnsemble` and `weighted_rejection_packetEnsemble` recover
  the full operator and rejection cost on the original rows.
* `sum_weight_eq_deletedWeight` and `surviving_rejection_packetEnsemble` use the same
  deletion set. Surviving checks retain their original weights and reference columns.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {N J F q : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}

/-- The input check is a certified projector on the distinct sites it actually uses. -/
abbrev RowProjector (q : ℕ) (r : PacketRow Q J) :=
  {A : QuditOperator q ↥(rowSites r) // IsOrthogonalProjector A}

/-- The original embedding needs no port numbers: each site carries its own name. -/
@[expose] def rowInclusion (r : PacketRow Q J) : ↥(rowSites r) ↪ Fin N :=
  Function.Embedding.subtype (· ∈ rowSites r)

/-- Read a numbered assignment as an assignment to the actual sites in ascending order.
Using the same bijection on both axes preserves self-adjointness and idempotence. -/
@[expose] noncomputable def portProjector (r : PacketRow Q J) (P : RowProjector q r) :
    {A : QuditOperator q (Fin #(rowSites r)) // IsOrthogonalProjector A} := by
  let basis := ((rowSites r).orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl (Fin q))
  refine ⟨P.1.submatrix basis basis, P.2.1.submatrix _, ?_⟩
  rw [Matrix.submatrix_mul_equiv, P.2.2]

-- A permutation of the active coordinates does not affect agreement on idle wires.
private theorem embedOperator_reindex {ι κ δ : Type} (e : ι ≃ κ) (p : κ ↪ δ)
    (A : QuditOperator q κ) :
    let b := e.arrowCongr (Equiv.refl (Fin q))
    embedOperator (e.toEmbedding.trans p) (A.submatrix b b) = embedOperator p A := by
  intro b
  have hrange : Set.range (e.toEmbedding.trans p) = Set.range p := e.surjective.range_comp p
  have active (x : δ → Fin q) : b (x ∘ e.toEmbedding.trans p) = x ∘ p := by
    funext j
    change x (p (e (e.symm j))) = x (p j)
    rw [e.apply_symm_apply]
  ext x y
  rw [Hamiltonian.embedOperator_entry, Hamiltonian.embedOperator_entry, hrange,
    Matrix.submatrix_apply, active, active]

/-- Sorting sites and reindexing the local projector cancel after embedding. This
preserves ordered matrix entries, without requiring symmetry under exchanging ports. -/
theorem embedProjector_portProjector (r : PacketRow Q J) (P : RowProjector q r) :
    embedProjector (rowPorts r) (portProjector r P) = embedProjector (rowInclusion r) P :=
  Subtype.ext (embedOperator_reindex ((rowSites r).orderIsoOfFin rfl).toEquiv (rowInclusion r) P.1)

variable [NeZero N] (hq : 2 ≤ q) (hJ : 0 < J) (hF : 0 < F)
    (hn : ∀ x y, 0 ≤ Q x y) (hs : ∀ x y, Q x y = Q y x) (hr : ∀ x, ∑ y, Q x y = 1)
    (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) (P : ∀ r : PacketRow Q J, RowProjector q r)

/-- Assemble the vertex and supported pair checks with their original prices. The
number of ports is the support size, not a padded common arity. -/
@[expose] noncomputable def packetEnsemble :
    ProjectorEnsemble N q 2 (2 * (J + F ^ 2)) (Fintype.card (PacketRow Q J)) where
  dim_ge_two := hq
  arity i := ⟨_, Nat.lt_succ_of_le (card_rowSites_le (rowIndex Q J i))⟩
  layout := rowLayout J hF hn hs hr hi
  term i := portProjector _ (P (rowIndex Q J i))
  weight i := rowPrice Q J (rowIndex Q J i)
  weight_nonneg i := (rowPrice_pos hJ (rowIndex Q J i)).le
  weight_sum := ((rowIndex Q J).sum_comp (rowPrice Q J)).trans (sum_rowPrice hJ hn hs hr)

/-- The order on the actual ensemble ports is the ascending site order. -/
theorem packetEnsemble_wires_strictMono (i : Fin (Fintype.card (PacketRow Q J))) :
    StrictMono ((packetEnsemble hq hJ hF hn hs hr hi P).layout.wires i) :=
  rowPorts_strictMono (rowIndex Q J i)

/-- The ensemble uses precisely the sites charged to this occurrence in the walk. -/
theorem map_packetEnsemble_wires (i : Fin (Fintype.card (PacketRow Q J))) :
    univ.map ((packetEnsemble hq hJ hF hn hs hr hi P).layout.wires i) =
      rowSites (rowIndex Q J i) :=
  map_rowPorts (rowIndex Q J i)

/-- Reindexing does not move the factor for an off-diagonal pair into the projector. -/
theorem packetEnsemble_weight (i : Fin (Fintype.card (PacketRow Q J))) :
    (packetEnsemble hq hJ hF hn hs hr hi P).weight i = rowPrice Q J (rowIndex Q J i) :=
  rfl

/-- Each ensemble occurrence acts exactly as its original site-indexed check. -/
theorem embedProjector_packetEnsemble (i : Fin (Fintype.card (PacketRow Q J))) :
    let H := packetEnsemble hq hJ hF hn hs hr hi P
    let r := rowIndex Q J i
    embedProjector (H.layout.wires i) (H.term i) = embedProjector (rowInclusion r) (P r) :=
  embedProjector_portProjector _ (P (rowIndex Q J i))

/-- The full Hamiltonian is the price-weighted sum over the actual checks, with no
further division by the list length. -/
theorem sampledHamiltonian_packetEnsemble :
    (sampledHamiltonian (packetEnsemble hq hJ hF hn hs hr hi P)).1 =
      ∑ r, rowPrice Q J r • (embedProjector (rowInclusion r) (P r)).1 := by
  simp only [sampledHamiltonian, embedProjector_packetEnsemble]
  exact (rowIndex Q J).sum_comp fun r ↦ rowPrice Q J r • (embedProjector (rowInclusion r) (P r)).1

/-- A deletion of ensemble indices has exactly the price used by the damage estimate. -/
theorem sum_weight_eq_deletedWeight (D : Finset (Fin (Fintype.card (PacketRow Q J)))) :
    ∑ i ∈ D, (packetEnsemble hq hJ hF hn hs hr hi P).weight i =
      deletedWeight (D.map (rowIndex Q J).toEmbedding) := by
  rw [deletedWeight, sum_map]
  rfl

variable {β : Type*} [Fintype β] (ψ : Matrix (Fin N → Fin q) β ℂ)

/-- Any sublist has the same weighted rejection on the joint state in either indexing. -/
theorem sum_rejection_packetEnsemble (S : Finset (Fin (Fintype.card (PacketRow Q J)))) :
    let H := packetEnsemble hq hJ hF hn hs hr hi P
    ∑ i ∈ S, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ) =
      ∑ r ∈ S.map (rowIndex Q J).toEmbedding,
        rowPrice Q J r * mass ((embedProjector (rowInclusion r) (P r)).1 * ψ) := by
  simp only [sum_map, Equiv.coe_toEmbedding, packetEnsemble_weight, embedProjector_packetEnsemble]

/-- Reindexing the full weighted rejection preserves the joint state, including an
arbitrary finite reference register. -/
theorem weighted_rejection_packetEnsemble :
    let H := packetEnsemble hq hJ hF hn hs hr hi P
    ∑ i, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ) =
      ∑ r, rowPrice Q J r * mass ((embedProjector (rowInclusion r) (P r)).1 * ψ) := by
  simpa only [map_univ_equiv] using sum_rejection_packetEnsemble hq hJ hF hn hs hr hi P ψ univ

/-- The survivor sum is indexed by the complement of the same deleted rows used in
`sum_weight_eq_deletedWeight`, without conditioning the prices on survival. -/
theorem surviving_rejection_packetEnsemble (D : Finset (Fin (Fintype.card (PacketRow Q J)))) :
    let H := packetEnsemble hq hJ hF hn hs hr hi P
    ∑ i ∈ Dᶜ, H.weight i * mass ((embedProjector (H.layout.wires i) (H.term i)).1 * ψ) =
      ∑ r ∈ (D.map (rowIndex Q J).toEmbedding)ᶜ,
        rowPrice Q J r * mass ((embedProjector (rowInclusion r) (P r)).1 * ψ) := by
  simpa only [rowIndex_map_compl] using sum_rejection_packetEnsemble hq hJ hF hn hs hr hi P ψ Dᶜ

end SpectralSoundness.Walk

end
