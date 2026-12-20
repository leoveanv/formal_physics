/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Restriction
public import SpectralSoundness.Packets.Soft

/-!
# Physical symmetry checks on one or two sites

The site set gives one independent whole-packet permutation test per source and role.
Thus a vertex and a loop use the very same operator. At distinct endpoints each block
tests the union of both contributions, allowing exchanges across the two sites.

* `embedOperator_symmetryReject_pair` identifies the pair action in full cloud coordinates.
* `embedOperator_symmetryReject_mul_uniformClouds` proves exact completeness for coherent
  placement of arbitrary joint payloads. In fact any independently invariant state with
  distinct labels passes.
* `mass_packetAcceptOn_le_symmetryReject` charges a single wire-role failure to the
  actual physical rejection. The state may be unnormalized and entangled with spectators.
* `mass_component_le_of_pair_checks` applies this comparison on a connected slot graph,
  with the same error budget for all checked edges of the component.
-/

public section

namespace SpectralSoundness.Physical.Plan

open State Packets

variable {N G B g : ℕ} {F I E : Type} (p : Plan N G B g F I) [Fintype F] [DecidableEq F]

/-- At one vertex only slots stored at that site participate in the test. -/
theorem embedOperator_symmetryReject_singleton (w : Fin N) :
    embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset _))) (p.symmetryReject {w}) =
      (1 - p.cloudAccept {w}).submatrix p.regroup p.regroup :=
  p.embedOperator_symmetryReject {w}

/-- The two sites supply one joint subset per block, not two separate permutation tests. -/
theorem embedOperator_symmetryReject_pair (w v : Fin N) :
    embedOperator (Function.Embedding.subtype (· ∈ ({w, v} : Finset _)))
        (p.symmetryReject {w, v}) =
      (1 - p.cloudAccept {w, v}).submatrix p.regroup p.regroup :=
  p.embedOperator_symmetryReject {w, v}

/-- Coincident endpoints count once, with exactly the vertex action on every state. -/
theorem embedOperator_symmetryReject_loop (w : Fin N) :
    embedOperator (Function.Embedding.subtype (· ∈ ({w, w} : Finset _)))
        (p.symmetryReject {w, w}) =
      embedOperator (Function.Embedding.subtype (· ∈ ({w} : Finset _))) (p.symmetryReject {w}) := by
  rw [Finset.pair_eq_singleton]

variable (S : Finset (Fin N))

/-- Joint acceptance can be checked one wire-role at a time without discarding the
other factors. In particular this equivalence imposes no product condition on ψ. -/
theorem cloudAccept_mul_eq_iff (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    p.cloudAccept S * ψ = ψ ↔ ∀ x j,
      packetAcceptOn (p.slotPorts S x) F (F → F) * p.blockFiber x j ψ = p.blockFiber x j ψ := by
  rw [cloudAccept, wireTensor_mul_eq_iff_fiber (fun _ ↦
    isStarProjection_wireTensor fun _ ↦ isStarProjection_packetAcceptOn _)]
  refine forall_congr' fun x ↦ ?_
  exact wireTensor_mul_eq_iff_fiber (fun _ ↦ isStarProjection_packetAcceptOn _) _

/-- An embedded check on a state written in cloud coordinates, including its
entire external reference, is the complement of the cloud product. -/
theorem embedOperator_symmetryReject_mul (ψ : Matrix (∀ x, p.Cloud x) E ℂ) :
    embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) *
      ψ.submatrix p.regroup id = ((1 - p.cloudAccept S) * ψ).submatrix p.regroup id := by
  rw [embedOperator_symmetryReject, Matrix.submatrix_mul_equiv]

/-- Whole-block invariance and vanishing collision amplitudes suffice even for a
coherent superposition across different payload and spectator configurations. -/
theorem embedOperator_symmetryReject_mul_of_invariant (ψ : Matrix (∀ x, p.Cloud x) E ℂ)
    (hs : ∀ x j u r (σ : Equiv.Perm (CloudSlots p.count x)),
      p.blockFiber x j ψ (u ∘ σ) r = p.blockFiber x j ψ u r)
    (hd : ∀ x j u r, ¬ Function.Injective (Prod.fst ∘ u) → p.blockFiber x j ψ u r = 0) :
    embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) *
      ψ.submatrix p.regroup id = 0 := by
  have h : p.cloudAccept S * ψ = ψ := by
    apply (p.cloudAccept_mul_eq_iff S ψ).mpr
    intro x j
    exact packetAcceptOn_mul_of_packetAccept_mul _ ((packetAccept_mul_eq_iff _).mpr
      ⟨hs x j, hd x j⟩)
  rw [embedOperator_symmetryReject_mul, Matrix.sub_mul, Matrix.one_mul, h, sub_self]
  rfl

/-- Every column of the joint placement isometry lies in the local accepting space.
The permutation action moves labels and their full payload tables together. -/
theorem cloudAccept_mul_uniformClouds :
    p.cloudAccept S * p.uniformClouds = p.uniformClouds := by
  rw [cloudAccept, uniformClouds, wireTensor_mul]
  congr 1
  funext x
  rw [uniformBlocks, wireTensor_mul]
  simp only [packetAcceptOn_mul_uniformPlacement]

/-- Exact zero for every placed payload state after the physical site encoding,
without conditioning the reference or any of the placement choices. -/
theorem embedOperator_symmetryReject_mul_uniformClouds
    (ψ : Matrix (Fin N → Fin (2 * G - 1) → F → F → F) E ℂ) :
    embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) *
      (p.uniformClouds * ψ).submatrix p.regroup id = 0 := by
  rw [embedOperator_symmetryReject_mul, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    cloudAccept_mul_uniformClouds, sub_self]
  rfl

variable [Fintype E]

/-- Reindexing the physical state and the physical check together preserves the
rejected mass, retaining every column in the original reference. -/
theorem mass_embedOperator_symmetryReject_mul (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    mass (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) * ψ) =
      mass ((1 - p.cloudAccept S) * ψ.submatrix p.regroup.symm id) := by
  rw [← reindex_embedOperator_symmetryReject, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
  exact (p.regroup.symm.sum_comp (fun u ↦ ∑ r,
    ‖(embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) * ψ) u r‖ ^ 2)).symm

/-- On one role of one cloud, the rejection with identity on every unchecked packet
is dominated by the single embedded site-set rejection, with no counting factor. -/
theorem mass_packetAcceptOn_le_symmetryReject (x : Fin N) (j : Fin (2 * G - 1))
    (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    mass ((1 - packetAcceptOn (p.slotPorts S x) F (F → F)) *
        p.blockFiber x j (ψ.submatrix p.regroup.symm id)) ≤
      mass (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) * ψ) := by
  rw [mass_embedOperator_symmetryReject_mul, cloudAccept]
  -- First charge the role to its source, then charge that source to the site-set event.
  refine le_trans ?_ (mass_one_sub_mul_fiber_le (fun _ ↦
    isStarProjection_wireTensor fun _ ↦ isStarProjection_packetAcceptOn _) x _)
  exact mass_one_sub_mul_fiber_le (fun _ ↦ isStarProjection_packetAcceptOn _) j _

open scoped Classical in
/-- The same bound in the tested slot coordinates: even the other slots of this block
are retained as spectators, so no independence or normalization is needed. -/
theorem mass_packetAccept_le_symmetryReject (x : Fin N) (j : Fin (2 * G - 1))
    (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) :
    mass ((1 - packetAccept (p.SlotsOn S x) F (F → F)) *
      fiber (splitSlots (p.slotPorts S x) (F × (F → F)))
        (p.blockFiber x j (ψ.submatrix p.regroup.symm id))) ≤
      mass (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) * ψ) := by
  have h := p.mass_packetAcceptOn_le_symmetryReject S x j ψ
  rw [packetAcceptOn, ← recoveryTest_one_sub, mass_recoveryTest_mul] at h
  exact h

section Edges

open Equiv

-- Extending an exchange to the untouched slots gives exactly the ambient exchange.
private theorem viaEmbedding_swap {X Y : Type} [DecidableEq X] [DecidableEq Y] (e : Y ↪ X)
    (a b : Y) : (swap a b).viaEmbedding e = swap (e a) (e b) := by
  ext u
  by_cases hu : u ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hu
    simp only [Perm.viaEmbedding_apply, swap_apply_def, e.injective.eq_iff, apply_ite e]
  · rw [Perm.viaEmbedding_apply_of_notMem _ _ _ hu, swap_apply_of_ne_of_ne]
    · exact fun h ↦ hu ⟨a, h.symm⟩
    · exact fun h ↦ hu ⟨b, h.symm⟩

-- The checked slots and the component slots need not coincide. Only the two endpoints
-- must be visible in both coordinates, and they must be different slots.
omit [Fintype E] in
private theorem edgeAccept_mul_fiber_of_packetAcceptOn {X Y Z A : Type}
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    [Fintype A] [DecidableEq A] (e : Y ↪ X) (d : Z ↪ X) {i k : Z}
    (hne : i ≠ k) (hi : d i ∈ Set.range e) (hk : d k ∈ Set.range e)
    {ψ : Matrix (X → F × A) E ℂ} (hψ : packetAcceptOn e F A * ψ = ψ) :
    edgeAccept F A i k * fiber (splitSlots d (F × A)) ψ = fiber (splitSlots d (F × A)) ψ := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hk
  obtain ⟨hs, hd⟩ := (packetAccept_mul_eq_iff _).mp ((packetAcceptOn_mul_eq_iff e ψ).mp hψ)
  apply (edgeAccept_mul_eq_iff _ _ _).mpr
  constructor
  · ext u ⟨t, r⟩
    rw [slotPermutation_mul_apply, fiber_apply, fiber_apply, splitSlots_symm_comp,
      viaEmbedding_swap, ← ha, ← hb, ← viaEmbedding_swap]
    -- In the checked coordinates this same swap fixes every spectator column.
    obtain ⟨⟨v, w⟩, hv⟩ := (splitSlots e (F × A)).symm.surjective
      ((splitSlots d (F × A)).symm (u, t))
    rw [← hv, ← splitSlots_symm_comp]
    exact hs v (w, r) (swap a b)
  · ext u ⟨t, r⟩
    rw [equalLabels_mul_apply, Matrix.zero_apply]
    split
    next h =>
      let v := (splitSlots d (F × A)).symm (u, t)
      have hv : v ∘ d = u := congrArg Prod.fst ((splitSlots d (F × A)).apply_symm_apply (u, t))
      have hn : ¬ Function.Injective (Prod.fst ∘ (v ∘ e)) := by
        intro hinj
        have hab : a = b := hinj (by
          rw [← hv] at h
          simpa only [Function.comp_apply, ha, hb] using h)
        exact hne (d.injective (ha.symm.trans ((congrArg e hab).trans hb)))
      have hz := hd (v ∘ e) (v ∘ Subtype.val, r) hn
      rw [fiber_apply, ← splitSlots_apply, Equiv.symm_apply_apply] at hz
      exact hz
    · rfl

open scoped Classical in
/-- Test just two different slots of a larger component T. If both sites participate
in the physical check, its rejection dominates the component edge loss with constant one.
The two slots can be at the same site. -/
theorem mass_edgeAccept_le_symmetryReject (x : Fin N) (j : Fin (2 * G - 1))
    (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) {T : Finset (Fin N)}
    {i k : p.SlotsOn T x} (hne : i ≠ k) (hi : i.val.1 ∈ S) (hk : k.val.1 ∈ S) :
    mass ((1 - edgeAccept F (F → F) i k) *
      fiber (splitSlots (p.slotPorts T x) (F × (F → F)))
        (p.blockFiber x j (ψ.submatrix p.regroup.symm id))) ≤
      mass (embedOperator (Function.Embedding.subtype (· ∈ S)) (p.symmetryReject S) * ψ) := by
  refine le_trans ?_ (p.mass_packetAcceptOn_le_symmetryReject S x j ψ)
  apply mass_reject_fiber_le _ _ (isStarProjection_edgeAccept _ _ _ _)
  apply edgeAccept_mul_fiber_of_packetAcceptOn (p.slotPorts S x) _ hne
    ⟨⟨i.val, hi⟩, rfl⟩ ⟨⟨k.val, hk⟩, rfl⟩
  rw [← Matrix.mul_assoc, (isStarProjection_packetAcceptOn _).isIdempotentElem.eq]

/-- Soft comparison on a connected component of slots. Each graph edge is charged to
the embedded check at its endpoint sites, which is the vertex check when these coincide.
The component size is bounded by the row sum B, independently of the spectator space. -/
theorem mass_component_le_of_pair_checks (x : Fin N) (j : Fin (2 * G - 1))
    (ψ : Matrix (Fin N → Fin p.dimension) E ℂ) {L : SimpleGraph (p.SlotsOn S x)}
    (hL : L.Connected) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ i k, L.Adj i k →
      mass (embedOperator (Function.Embedding.subtype (· ∈ ({i.val.1, k.val.1} : Finset _)))
        (p.symmetryReject {i.val.1, k.val.1}) * ψ) ≤ e) :
    mass ((1 - packetAcceptOn (p.slotPorts S x) F (F → F)) *
        p.blockFiber x j (ψ.submatrix p.regroup.symm id)) ≤ 100 * (B : ℝ) ^ 6 * e := by
  classical
  rw [packetAcceptOn, ← recoveryTest_one_sub, mass_recoveryTest_mul]
  have hcard : Fintype.card (p.SlotsOn S x) ≤ B :=
    (Fintype.card_le_of_injective _ (p.slotPorts S x).injective).trans_eq
      (card_cloudSlots p.count p.rowSum x)
  refine le_trans (mass_one_sub_packetAccept_le_of_subprojectors hL _ he ?_) ?_
  · intro i k hik
    refine ⟨edgeAccept F (F → F) i k, isStarProjection_edgeAccept _ _ _ _, le_rfl, ?_⟩
    refine le_trans ?_ (h i k hik)
    exact p.mass_edgeAccept_le_symmetryReject _ x j ψ hik.ne
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · gcongr

end Edges

end SpectralSoundness.Physical.Plan

end
