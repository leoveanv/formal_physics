/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Requests
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Activation on the ordered ports of a row

A row-copy uses one seed, but its selected roles depend on the wire. The vertex skips
the entire copy if even one port is short. A union bound over the ports accounts for
this event without any independence assumption on the wires.

* `row_active_iff` and `row_unavailable_fraction` give the threshold and its failure cost.
* `rowRoles_eq_of_subset` compares the ordered families of local and global choices.
* `rowPayload` tags each selected share with the actual wire, preserving port order.
* `activeRowPayload` numbers the G selected shares of each port in increasing order.
* `disjoint_range_activeRowPayload` separates tests of different copies or disjoint rows.
-/

public section

namespace SpectralSoundness.Packets

variable {W I F : Type*} [Field F] [DecidableEq F] {G k : ℕ}
    (z : Fin (2 * G - 1) ↪ F) (ports : Fin k ↪ W)
    (labels : W → Fin (2 * G - 1) → Finset F)
    (s : W → Fin (2 * G - 1) → LabeledSlots I F) (p : F × F)

/-- A single seed activates a row exactly when each port can supply the threshold. -/
@[expose] def row_active : Prop :=
  ∀ i, G ≤ (availableRoles z (labels (ports i)) p).card

/-- Activation is a finite test of the label sector, with no payload inspection. -/
instance decidableRowActive : Decidable (row_active z ports labels p) := by
  unfold row_active
  infer_instance

/-- The selected role sets in the row's port order. They need not be equal across wires. -/
@[expose] def rowRoles (i : Fin k) : Finset (Fin (2 * G - 1)) :=
  firstRoles z (labels (ports i)) p

/-- Activation is precisely the condition needed to recover at every port. -/
theorem row_active_iff :
    row_active z ports labels p ↔ ∀ i, (rowRoles z ports labels p i).card = G := by
  simp only [row_active, rowRoles, card_firstRoles_eq_iff]

/-- On the designated placement event, every port makes the same local choice as the
global decoder. The hypotheses constrain only wires belonging to this row. -/
theorem rowRoles_eq_of_subset {small large : W → Fin (2 * G - 1) → Finset F}
    (hsub : ∀ i j, small (ports i) j ⊆ large (ports i) j)
    (hkeep : ∀ i, rowRoles z ports large p i ⊆ availableRoles z (small (ports i)) p) :
    rowRoles z ports small p = rowRoles z ports large p :=
  funext fun i ↦ firstRoles_eq_of_subset z p (hsub i) (hkeep i)

/-- The same seed then activates the vertex test if and only if the decoder has enough
shares on every wire. This also covers simultaneous failure. -/
theorem row_active_iff_of_subset {small large : W → Fin (2 * G - 1) → Finset F}
    (hsub : ∀ i j, small (ports i) j ⊆ large (ports i) j)
    (hkeep : ∀ i, rowRoles z ports large p i ⊆ availableRoles z (small (ports i)) p) :
    row_active z ports small p ↔ row_active z ports large p := by
  rw [row_active_iff, row_active_iff, rowRoles_eq_of_subset z ports p hsub hkeep]

/-- Sum the wire erasure budgets over the ordered ports. The common seed can correlate
failures, but an inactive copy has at least one failing port. -/
theorem row_unavailable_fraction [Fintype F] (hG : 2 ≤ G) (f : W → ℝ)
    (hf : ∀ i, 0 ≤ f (ports i)) (hsmall : ∀ i, f (ports i) ≤ 1 / 4)
    (hloss : ∀ i j, (1 - f (ports i)) * Fintype.card F ≤ ((labels (ports i) j).card : ℝ)) :
    ((Finset.univ.filter fun p ↦ ¬row_active z ports labels p).card : ℝ) /
      Fintype.card (F × F) ≤ ∑ i, 8 * f (ports i) / G := by
  let bad := fun i ↦ Finset.univ.filter fun p ↦ (rowRoles z ports labels p i).card ≠ G
  have hs : (Finset.univ.filter fun p ↦ ¬row_active z ports labels p) ⊆
      Finset.univ.biUnion bad := by
    intro p hp
    have hn := (Finset.mem_filter.mp hp).2
    rw [row_active_iff, not_forall] at hn
    obtain ⟨i, hi⟩ := hn
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi⟩⟩
  have hc := (Finset.card_le_card hs).trans Finset.card_biUnion_le
  calc
    _ ≤ (↑(∑ i, (bad i).card) : ℝ) / Fintype.card (F × F) :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)
    _ = ∑ i, ((bad i).card : ℝ) / Fintype.card (F × F) := by
      rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦
      unavailable_fraction z (labels (ports i)) hG _ (hf i) (hsmall i) (hloss i)

/-- Give each selected port-role pair a physical payload address. Injective ports
separate wires, while the single-wire embedding separates roles within a port. -/
@[expose] def rowPayload :
    (Σ i, ↥(rowRoles z ports (slotLabels ∘ s) p i)) ↪ W × Fin (2 * G - 1) × I × F :=
  (Function.Embedding.sigmaMap (β' := fun _ ↦ Fin (2 * G - 1) × I × F)
    ports (fun i ↦ chosenPayload z (s (ports i)) p)).trans (Equiv.sigmaEquivProd W _).toEmbedding

/-- The wire tag is the port's image, not its position in the input matrix. -/
theorem rowPayload_apply (i : Fin k) (j : rowRoles z ports (slotLabels ∘ s) p i) :
    rowPayload z ports s p ⟨i, j⟩ = (ports i, chosenPayload z (s (ports i)) p j) :=
  rfl

/-- A row address consists of a wire in the row and a selected address on that wire. -/
theorem mem_range_rowPayload_iff (x : W) (u : Fin (2 * G - 1) × I × F) :
    (x, u) ∈ Set.range (rowPayload z ports s p) ↔
      x ∈ Set.range ports ∧ u ∈ Set.range (chosenPayload z (s x) p) := by
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    rw [rowPayload_apply, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨⟨i, j⟩, rfl⟩

/-- On activation, the ordered G positions at each port enumerate exactly its own
selected roles. No common choice of roles is imposed on the row. -/
@[expose] def activeRowOrder (ha : row_active z ports (slotLabels ∘ s) p) :
    Fin k × Fin G ≃ (Σ i, ↥(rowRoles z ports (slotLabels ∘ s) p i)) :=
  (Equiv.sigmaEquivProdOfEquiv fun i ↦
    ((rowRoles z ports (slotLabels ∘ s) p i).orderIsoOfFin
      ((row_active_iff z ports _ p).mp ha i)).symm.toEquiv).symm

/-- The full ordered input of an activated row test, as an injection into the payloads. -/
@[expose] def activeRowPayload (ha : row_active z ports (slotLabels ∘ s) p) :
    Fin k × Fin G ↪ W × Fin (2 * G - 1) × I × F :=
  (activeRowOrder z ports s p ha).toEmbedding.trans (rowPayload z ports s p)

variable (ha : row_active z ports (slotLabels ∘ s) p)

/-- The position within a port enumerates its own selected roles in increasing order. -/
theorem activeRowPayload_apply (i : Fin k) (r : Fin G) :
    activeRowPayload z ports s p ha (i, r) =
      (ports i, chosenPayload z (s (ports i)) p
        ((rowRoles z ports (slotLabels ∘ s) p i).orderIsoOfFin
          ((row_active_iff z ports _ p).mp ha i) r)) :=
  rfl

/-- Ordering the selected shares changes only their enumeration, not physical support. -/
theorem range_activeRowPayload :
    Set.range (activeRowPayload z ports s p ha) = Set.range (rowPayload z ports s p) :=
  (activeRowOrder z ports s p ha).surjective.range_comp (rowPayload z ports s p)

/-- Within a fixed label sector distinct seeds use disjoint payloads, even for
overlapping rows. With a common seed, disjoint supports of same-color rows suffice. -/
theorem disjoint_range_activeRowPayload {l : ℕ} (other : Fin l ↪ W) (q : F × F)
    (hb : row_active z other (slotLabels ∘ s) q)
    (h : p ≠ q ∨ Disjoint (Set.range ports) (Set.range other)) :
    Disjoint (Set.range (activeRowPayload z ports s p ha))
      (Set.range (activeRowPayload z other s q hb)) := by
  rw [range_activeRowPayload, range_activeRowPayload, Set.disjoint_left]
  rintro ⟨x, u⟩ hx hy
  rw [mem_range_rowPayload_iff] at hx hy
  rcases h with hpq | hd
  · exact Set.disjoint_left.mp (disjoint_range_chosenPayload z (s x) hpq) hx.2 hy.2
  · exact Set.disjoint_left.mp hd hx.1 hy.1

end SpectralSoundness.Packets

end
