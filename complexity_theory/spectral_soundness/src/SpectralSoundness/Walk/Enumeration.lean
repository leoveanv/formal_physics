/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Hamiltonian.LocalLayout
public import SpectralSoundness.Walk.Multiplicity
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ordered rows and ports of a packet block

The check list first visits each vertex in order, varying the local index fastest.
It then visits precisely the supported sorted pairs in lexicographic order. Within a
check the port numbers follow the distinct sites in increasing order. In particular,
a loop has one port, even when it occurs alongside a vertex check at that site.

* `rowIndex` sorts by an injective key. `rowIndex_symm_lt_iff` recovers the ordering
  directly from the two rows, independently of any enumeration of their finite type.
* `rowIndex_map_compl` transports the surviving list together with the deletion set.
* `rowLayout` puts the sorted ports in a layout for the projector ensemble. Every
  overlapping occurrence charges one of at most two sites, each incident to at most
  `J + F ^ 2` rows. The count does not identify checks with identical supports.
-/

public section

namespace SpectralSoundness.Walk

open Finset

variable {N J F : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}

/-- The outer order puts all vertex checks before pairs. Inside each family compare
first coordinates, breaking ties by the local index or the second endpoint. -/
@[expose] def rowKey (Q : Matrix (Fin N) (Fin N) ℝ) (J : ℕ) :
    PacketRow Q J ↪ (Fin N ×ₗ Fin J) ⊕ₗ (Fin N ×ₗ Fin N) where
  toFun := toLex ∘ Sum.map toLex (toLex ∘ Subtype.val)
  inj' := toLex.injective.comp (toLex.injective.sumMap (toLex.injective.comp Subtype.val_injective))

/-- Enumerate by sorting the actual rows, not by choosing a bijection of finite sets.
The order is local to the sort so it does not change the usual order on sums. -/
@[expose] noncomputable def rowIndex (Q : Matrix (Fin N) (Fin N) ℝ) (J : ℕ) :
    Fin (Fintype.card (PacketRow Q J)) ≃ PacketRow Q J :=
  letI := LinearOrder.lift' (rowKey Q J) (rowKey Q J).injective
  (Fintype.orderIsoFinOfCardEq (PacketRow Q J) rfl).toEquiv

/-- Position in the list reflects exactly the tagged lexicographic comparison. -/
theorem rowIndex_symm_lt_iff (r s : PacketRow Q J) :
    (rowIndex Q J).symm r < (rowIndex Q J).symm s ↔ rowKey Q J r < rowKey Q J s := by
  -- Use the lifted comparisons rather than the componentwise order on the underlying sum.
  let order : LinearOrder (PacketRow Q J) :=
    LinearOrder.lift' (rowKey Q J) (rowKey Q J).injective
  let _ : LE (PacketRow Q J) := order.toLE
  let _ : Preorder (PacketRow Q J) := order.toPreorder
  exact (Fintype.orderIsoFinOfCardEq (PacketRow Q J) rfl).symm.lt_iff_lt

/-- The entire vertex block precedes even the first supported pair. -/
theorem rowIndex_symm_inl_lt_inr (v : Fin N × Fin J) (p : SupportedPair Q) :
    (rowIndex Q J).symm (.inl v) < (rowIndex Q J).symm (.inr p) :=
  (rowIndex_symm_lt_iff _ _).mpr (Sum.Lex.inl_lt_inr (toLex v) (toLex p.val))

/-- At each vertex the checks occur consecutively in local index order. -/
theorem rowIndex_symm_inl_lt_inl_iff (Q : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N × Fin J) :
    (rowIndex Q J).symm (.inl x) < (rowIndex Q J).symm (.inl y) ↔
      x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 :=
  (rowIndex_symm_lt_iff _ _).trans (Sum.Lex.inl_lt_inl_iff.trans Prod.Lex.toLex_lt_toLex)

/-- Omitting unsupported pairs preserves the lexicographic order of the remaining endpoints. -/
theorem rowIndex_symm_inr_lt_inr_iff (J : ℕ) (x y : SupportedPair Q) :
    (rowIndex Q J).symm (.inr x) < (rowIndex Q J).symm (.inr y) ↔
      x.1.1 < y.1.1 ∨ x.1.1 = y.1.1 ∧ x.1.2 < y.1.2 :=
  (rowIndex_symm_lt_iff _ _).trans (Sum.Lex.inr_lt_inr_iff.trans Prod.Lex.toLex_lt_toLex)

/-- Complementing the deletion set before enumeration gives exactly the surviving rows. -/
theorem rowIndex_map_compl (Q : Matrix (Fin N) (Fin N) ℝ) (J : ℕ)
    (D : Finset (Fin (Fintype.card (PacketRow Q J)))) :
    Dᶜ.map (rowIndex Q J).toEmbedding = (D.map (rowIndex Q J).toEmbedding)ᶜ := by
  ext r
  simp only [mem_map_equiv, mem_compl]

/-- A vertex check needs exactly one port regardless of its local index. -/
theorem card_rowSites_inl (Q : Matrix (Fin N) (Fin N) ℝ) (v : Fin N × Fin J) :
    #(rowSites (Q := Q) (.inl v)) = 1 :=
  card_singleton _

/-- A pair uses its second port only off the diagonal. -/
theorem card_rowSites_inr (J : ℕ) (p : SupportedPair Q) :
    #(rowSites (J := J) (.inr p)) = if p.1.1 = p.1.2 then 1 else 2 := by
  by_cases h : p.1.1 = p.1.2
  · rw [ite_eq_left h, rowSites, h, pair_eq_singleton, card_singleton]
  · rw [ite_eq_right h]
    exact card_pair h

/-- All checks fit the two-site arity bound, without padding unary checks. -/
theorem card_rowSites_le (r : PacketRow Q J) : #(rowSites r) ≤ 2 := by
  cases r with
  | inl v => rw [card_rowSites_inl]; exact Nat.le_succ 1
  | inr p => exact card_le_two

/-- Port number increases with site number in the set of distinct endpoints. -/
@[expose] def rowPorts (r : PacketRow Q J) : Fin #(rowSites r) ↪ Fin N :=
  ((rowSites r).orderEmbOfFin rfl).toEmbedding

/-- Reading ports from left to right encounters sites in strictly increasing order. -/
theorem rowPorts_strictMono (r : PacketRow Q J) : StrictMono (rowPorts r) :=
  ((rowSites r).orderEmbOfFin rfl).strictMono

/-- Forgetting the port order recovers exactly the support used for incidence counts. -/
theorem map_rowPorts (r : PacketRow Q J) : univ.map (rowPorts r) = rowSites r :=
  (rowSites r).map_orderEmbOfFin_univ rfl

/-- The physical layout counts overlap by occurrence. The union bound may count the
row itself or a neighbor twice, which only enlarges the degree estimate. -/
@[expose] noncomputable def rowLayout (J : ℕ) (hF : 0 < F) (hn : ∀ x y, 0 ≤ Q x y)
    (hs : ∀ x y, Q x y = Q y x) (hr : ∀ x, ∑ y, Q x y = 1)
    (hi : ∀ x y, ∃ n : ℤ, (F : ℝ) * Q x y = n) :
    LocalLayout N (Fintype.card (PacketRow Q J)) (2 * (J + F ^ 2))
      (fun i ↦ #(rowSites (rowIndex Q J i))) where
  wires i := rowPorts (rowIndex Q J i)
  degree_le i := by
    simp only [map_rowPorts]
    let incident (v : Fin N) := univ.filter fun r : PacketRow Q J ↦ v ∈ rowSites r
    let sites := rowSites (rowIndex Q J i)
    -- Send each neighboring index to its own row in the union of incidence sets.
    calc
      _ ≤ #(sites.biUnion incident) := by
        refine card_le_card_of_injOn (rowIndex Q J) ?_ (rowIndex Q J).injective.injOn
        intro j hj
        obtain ⟨v, hv, hjv⟩ := not_disjoint_iff.mp (mem_filter.mp hj).2
        exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_univ _, hjv⟩⟩
      _ ≤ #sites * (J + F ^ 2) := card_biUnion_le_card_mul sites incident _
        fun v _ ↦ card_incident_le J hF hn hs hr hi v
      _ ≤ 2 * (J + F ^ 2) := Nat.mul_le_mul_right _ (card_rowSites_le _)

end SpectralSoundness.Walk

end
