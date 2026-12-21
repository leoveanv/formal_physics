/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Cells

/-!
# Fixed coordinates for the color check

The physical site names each slot by source and ordinal. The color check can instead
use its column offset without changing either matrix enumeration. Only the test for
repeated labels needs to know which offsets came from a common source.

* `vertex_coordinates` separates a site word into its fixed label and payload arrays.
* `payload_coordinates` preserves the intermediate word order in a product of passes.
* `labels_injective` and `payload_injective` justify equality tests on the fixed arrays.
* `legality_congr` transfers legality between sites with the same source partition.
-/

public section

namespace SpectralSoundness.Access

open Physical

variable {N G B g m : ℕ} {F : Type}

/-- The actual site decoder reads the same role and slot digits, even for illegal labels. -/
theorem vertex_coordinates (p : Plan N G B g F (Fin m)) (w : Fin N)
    (v : Fin (dim G B)) :
    p.vertexBasis w v = (labelsAt p w (labels p.index v), payloadAt p w (payload p.index v)) :=
  rfl

/-- Each intermediate index uses the column offset followed by the field register. -/
theorem payload_coordinates (p : Plan N G B g F (Fin m)) (w : Fin N)
    (i : Fin (innerSize G B)) :
    p.colorPayloadBasis w i = payloadAt p w (payloadBasis p.index i) :=
  rfl

/-- A label discrepancy at any offset survives reindexing by the physical slot. -/
theorem labels_injective (p : Plan N G B g F (Fin m)) (w : Fin N) :
    Function.Injective (labelsAt p w) :=
  ((Equiv.refl (Fin (2 * G - 1))).prodCongr (offset p w)).surjective.injective_comp_right

/-- Physical addresses cover all payload registers, including the spectators. -/
theorem payload_injective (p : Plan N G B g F (Fin m)) (w : Fin N) :
    Function.Injective (payloadAt p w) :=
  (address p w).surjective.injective_comp_right

-- Compare pairs of offsets within a role; different sources may reuse the same label.
private theorem legal_iff_partition (p : Plan N G B g F (Fin m)) (w : Fin N)
    (l : Labels G B F) :
    p.Legal w (labelsAt p w l) ↔
      ∀ b c, partition p w b c = true → ∀ j, l (j, b) = l (j, c) → b = c := by
  rw [(offset p w).surjective.forall₂]
  simp only [partition, owner, Equiv.symm_apply_apply, decide_eq_true_eq, Equiv.apply_eq_iff_eq]
  constructor
  · intro h s t hst j he
    exact congrArg Subtype.val (@h t.1 j ⟨s, (p.mem_sourceSlots w t.1 s).mpr hst⟩
      ⟨t, (p.mem_sourceSlots w t.1 t).mpr rfl⟩ he)
  · intro h x j s t he
    have hs := (p.mem_sourceSlots w x s.val).mp s.property
    have ht := (p.mem_sourceSlots w x t.val).mp t.property
    exact Subtype.ext (h s.val t.val (hs.trans ht.symm) j he)

/-- Legality depends on the equality pattern of sources, not their names or ambient count. -/
theorem legality_congr {N' m' : ℕ}
    (p : Plan N G B g F (Fin m)) (t : Plan N' G B g F (Fin m')) (w : Fin N) (u : Fin N')
    (h : partition p w = partition t u) (l : Labels G B F) :
    p.Legal w (labelsAt p w l) ↔ t.Legal u (labelsAt t u l) := by
  rw [legal_iff_partition, legal_iff_partition, h]

end SpectralSoundness.Access

end
