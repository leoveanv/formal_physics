/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Address
public import SpectralSoundness.Packets.Readout

/-!
# The payload tests in one label sector

The color check indexes every occurrence and seed. It performs a test only for a
matching color with all ports active. Each test recovers on the selected roles and
rejects an invalid qubit or a failure of the original projector. Outside that selection
it acts as the identity on the unused registers.

* `activatedReject` uses the actual ordered ports and their first available roles.
* `rowCopyReject` assigns zero rejection to a skipped index. In illegal sectors
  the enclosing check will reject outright, independently of this family.
* `commute_rowCopyReject` uses proper coloring only for distinct occurrences at
  the same seed. Different seeds are already separated by their packet addresses.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I) (hG : 2 ≤ G) (w : Fin N)

section Activated

variable (l : p.Labels w) (hl : p.Legal w l) (i : I) (seed : F × F)
    (ha : p.vertex_active w l hl i seed)

/-- Pull the original qubit reject, extended by rejection on invalid symbols, back
through threshold recovery on exactly the selected physical payloads. -/
noncomputable def activatedReject : Matrix (p.Payload w) (p.Payload w) ℂ :=
  payloadReject p.slope hG (p.vertexRoles w l hl i seed) (p.card_vertexRoles w l hl i seed ha)
    (p.vertexAddress w l hl i seed) p.qubit (p.row i).reject.val

/-- Each activated test is projective, with no promise on the supplied shares. -/
theorem isStarProjection_activatedReject :
    IsStarProjection (p.activatedReject hG w l hl i seed ha) :=
  isStarProjection_payloadReject p.slope hG _ _ _ p.qubit (p.row i).reject.property

end Activated

variable (c : Fin g) (l : p.Labels w)

/-- One factor per occurrence and seed. Zero rejection contributes an identity pass
to the simultaneous test; a short port skips the entire row-copy. -/
noncomputable def rowCopyReject (q : I × F × F) : Matrix (p.Payload w) (p.Payload w) ℂ :=
  if hl : p.Legal w l then
    if p.color q.1 = c then
      if ha : p.vertex_active w l hl q.1 q.2 then p.activatedReject hG w l hl q.1 q.2 ha else 0
    else 0
  else 0

/-- A matching, active index contributes the full projector, not a weighted test. -/
theorem rowCopyReject_eq_activatedReject (hl : p.Legal w l) (i : I) (seed : F × F)
    (hc : p.color i = c) (ha : p.vertex_active w l hl i seed) :
    p.rowCopyReject hG w c l (i, seed) = p.activatedReject hG w l hl i seed ha := by
  simp only [rowCopyReject, dite_eq_left hl, ite_eq_left hc, dite_eq_left ha]

/-- Occurrences of other colors never test a payload in this family. -/
theorem rowCopyReject_eq_zero_of_color_ne (q : I × F × F) (hc : p.color q.1 ≠ c) :
    p.rowCopyReject hG w c l q = 0 := by
  unfold rowCopyReject
  split <;> rfl

/-- Too few roles at even one port leaves this row-copy out of the color check. -/
theorem rowCopyReject_eq_zero_of_inactive (hl : p.Legal w l) (q : I × F × F)
    (ha : ¬p.vertex_active w l hl q.1 q.2) : p.rowCopyReject hG w c l q = 0 := by
  simp only [rowCopyReject, dite_eq_left hl, dite_eq_right ha, ite_self]

/-- Skipping a row preserves projectivity independently of the other indices. -/
theorem isStarProjection_rowCopyReject (q : I × F × F) :
    IsStarProjection (p.rowCopyReject hG w c l q) := by
  unfold rowCopyReject
  split_ifs with hl hc ha
  · exact p.isStarProjection_activatedReject hG w l hl q.1 q.2 ha
  all_goals exact .zero _

/-- All factors in one sector commute. A common address would force equal seeds
and, by the coloring, equal occurrences. -/
theorem commute_rowCopyReject (hp : p.Proper) (q r : I × F × F) :
    Commute (p.rowCopyReject hG w c l q) (p.rowCopyReject hG w c l r) := by
  by_cases hqr : q = r
  · subst r
    exact Commute.refl _
  unfold rowCopyReject
  split_ifs with hl hc ha hc' ha'
  · apply commute_payloadReject_of_disjoint
    apply p.disjoint_range_vertexAddress w l hl q.1 q.2 ha r.1 r.2 ha'
    by_cases hs : q.2 = r.2
    · exact Or.inr (hp _ _ (fun hi ↦ hqr (Prod.ext hi hs)) (hc.trans hc'.symm))
    · exact Or.inl hs
  all_goals first | exact Commute.zero_left _ | exact Commute.zero_right _

/-- The common kernel on a legal sector imposes conditions only at active indices
of this color. In particular it is unrestricted for a color with no occurrences. -/
theorem rowCopyReject_mul_eq_zero_iff {R : Type*} (hl : p.Legal w l)
    (ψ : Matrix (p.Payload w) R ℂ) :
    (∀ q, p.rowCopyReject hG w c l q * ψ = 0) ↔
      ∀ (i : I) (seed : F × F), p.color i = c → ∀ ha : p.vertex_active w l hl i seed,
        p.activatedReject hG w l hl i seed ha * ψ = 0 := by
  constructor
  · intro h i seed hc ha
    rw [← p.rowCopyReject_eq_activatedReject hG w c l hl i seed hc ha]
    exact h _
  · intro h q
    by_cases hc : p.color q.1 = c
    · by_cases ha : p.vertex_active w l hl q.1 q.2
      · rw [p.rowCopyReject_eq_activatedReject hG w c l hl q.1 q.2 hc ha]
        exact h _ _ hc ha
      · rw [p.rowCopyReject_eq_zero_of_inactive hG w c l hl q ha, Matrix.zero_mul]
    · rw [p.rowCopyReject_eq_zero_of_color_ne hG w c l q hc, Matrix.zero_mul]

end SpectralSoundness.Physical.Plan

end
