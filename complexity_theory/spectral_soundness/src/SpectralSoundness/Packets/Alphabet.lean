/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Packets.Layout

/-!
# Mixed-radix encoding of a packet site

One packet carries a label and a table with one field symbol for each possible register.
The supplied indexing of the field determines both the register order and every symbol's
value. The payload occupies the low digits and the label the high digit. A site then uses
one whole packet as a digit, starting at the least significant end with the first slot of
the first role. These coordinates include every word, even one with repeated labels.

* `packetEquiv` packs the table and label, with separate readout formulas for each.
* `siteBasisEquiv` packs role blocks using the column order from `roleSlotEquiv`.
* `site_dimension_eq_pow_two` counts the qubits exactly, without unused basis symbols.
-/

public section

namespace SpectralSoundness.Packets

variable {N B : ℕ} {F : Type}
variable (count : Fin N → Fin N → ℕ) (hcol : ∀ w, ∑ x, count x w = B) (e : F ≃ Fin B)

/-- Use `e` on both arguments and values of the payload table, then prepend the label. -/
@[expose] def packetEquiv : F × (F → F) ≃ Fin (B * B ^ B) :=
  (e.prodCongr ((e.arrowCongr e).trans finFunctionFinEquiv)).trans finProdFinEquiv

/-- Register `b` has exponent `e b`, and the label has exponent `B`. -/
theorem packetEquiv_val (p : F × (F → F)) :
    (packetEquiv e p).val = (∑ i : Fin B, (e (p.2 (e.symm i))).val * B ^ i.val) +
      B ^ B * (e p.1).val := rfl

/-- The quotient by the table dimension recovers the label. -/
theorem packetEquiv_symm_label (n : Fin (B * B ^ B)) :
    ((packetEquiv e).symm n).1 = e.symm n.divNat := rfl

/-- The remainder contains the entire payload, indexed in the order supplied by `e`. -/
theorem packetEquiv_symm_payload (n : Fin (B * B ^ B)) (b : F) :
    ((packetEquiv e).symm n).2 b = e.symm (finFunctionFinEquiv.symm n.modNat (e b)) := rfl

variable (R : ℕ) (w : Fin N)

/-- Encode the physical basis of site `w` as one symbol, with roles outermost. -/
@[expose] def siteBasisEquiv :
    (Fin R → SiteSlots count w → F × (F → F)) ≃ Fin ((B * B ^ B) ^ (R * B)) :=
  (Equiv.curry _ _ _).symm.trans
    (((roleSlotEquiv count hcol R w).arrowCongr (packetEquiv e)).trans finFunctionFinEquiv)

/-- To read a packet, extract the digit addressed by its role and site slot. -/
theorem siteBasisEquiv_symm_apply (n : Fin ((B * B ^ B) ^ (R * B))) (j : Fin R)
    (s : SiteSlots count w) :
    (siteBasisEquiv count hcol e R w).symm n j s =
      (packetEquiv e).symm (finFunctionFinEquiv.symm n (roleSlotEquiv count hcol R w (j, s))) :=
  rfl

/-- Encoding a site places each complete packet at its prescribed digit. -/
theorem siteBasisEquiv_digit (z : Fin R → SiteSlots count w → F × (F → F)) (j : Fin R)
    (s : SiteSlots count w) :
    finFunctionFinEquiv.symm (siteBasisEquiv count hcol e R w z)
      (roleSlotEquiv count hcol R w (j, s)) = packetEquiv e (z j s) := by
  apply (packetEquiv e).symm.injective
  rw [← siteBasisEquiv_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The numeric expansion has one summand per packet, with the role as the outer index. -/
theorem siteBasisEquiv_val (z : Fin R → SiteSlots count w → F × (F → F)) :
    (siteBasisEquiv count hcol e R w z).val =
      ∑ j : Fin R, ∑ s : SiteSlots count w,
        (packetEquiv e (z j s)).val * (B * B ^ B) ^ ((siteSlotsEquiv count hcol w s).val +
          B * j.val) := by
  -- Expand in base equal to the packet dimension, then reindex by the physical addresses.
  calc
    _ = ∑ i : Fin (R * B), (finFunctionFinEquiv.symm (siteBasisEquiv count hcol e R w z) i).val *
        (B * B ^ B) ^ i.val := by rw [← finFunctionFinEquiv_apply, Equiv.apply_symm_apply]
    _ = _ := by
      rw [← (roleSlotEquiv count hcol R w).sum_comp, Fintype.sum_prod_type]
      simp only [siteBasisEquiv_digit, roleSlotEquiv_val]

/-- Each slot costs `B + 1` symbols of `d` qubits each, with no padding. -/
theorem site_dimension_eq_pow_two {d : ℕ} (hB : B = 2 ^ d) :
    (B * B ^ B) ^ (R * B) = 2 ^ (R * B * (B + 1) * d) := by
  rw [← pow_succ', ← pow_mul, Nat.mul_comm (R * B * (B + 1)) d, pow_mul 2 d, ← hB,
    Nat.mul_comm (R * B) (B + 1)]

/-- Grouping `t` copies at each physical site multiplies its qubit width by `t`. -/
theorem repeated_site_dimension_eq_pow_two (t : ℕ) {d : ℕ} (hB : B = 2 ^ d) :
    ((B * B ^ B) ^ (R * B)) ^ t = 2 ^ (t * R * B * (B + 1) * d) := by
  rw [site_dimension_eq_pow_two R hB, ← pow_mul]
  congr 1
  ac_rfl

end SpectralSoundness.Packets

end
