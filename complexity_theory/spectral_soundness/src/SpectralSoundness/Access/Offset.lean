/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Context

/-!
# Reading the source of a packet slot

The source names compared by the symmetry and color tests are positions in the
physical square. At a fixed site, the packets of one role occupy consecutive blocks
in source order. The start of a block counts all packets of earlier sources, not
just the number of sources present. The upper endpoint is excluded, so an empty
block never claims a packet, even when several blocks have the same start.

* `slotStart` and `owner_eq_iff` identify the interval of the actual slot equivalence.
* `slot_count_bits` and `slot_start_bits` compute the multiplicity and prefix in binary.
* `owner_test` checks a proposed source using the two endpoints.
* `owner_bits` scans the computed square and sums the unique matching source index.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Packets

variable {N G B g : ℕ} {F J : Type} (p : Plan N G B g F J)

/-- The first offset reserved for source `u` at site `w`, before its local ordinal. -/
@[expose] def slotStart (w u : Fin N) : ℕ :=
  ∑ y : Fin u.val, p.count (Fin.castLE u.isLt.le y) w

/-- A slot comes from the proposed source exactly within its half-open column block. -/
theorem owner_eq_iff (w : Fin N) (b : Fin B) (u : Fin N) :
    owner p w b = u ↔ slotStart p w u ≤ b.val ∧ b.val < slotStart p w u + p.count u w := by
  constructor
  · rintro rfl
    let t := (offset p w).symm b
    have pos : b.val = slotStart p w t.1 + t.2.val :=
      (congrArg Fin.val ((offset p w).apply_symm_apply b)).symm.trans
        (siteSlotsEquiv_val p.count p.colSum w t.1 t.2)
    rw [pos]
    exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left t.2.isLt _⟩
  · rintro ⟨lo, hi⟩
    -- Subtraction gives an actual ordinal only after both endpoint tests succeed.
    let i : Fin (p.count u w) := ⟨_, (Nat.sub_lt_iff_lt_add' lo).mpr hi⟩
    have pos : (offset p w).symm b = ⟨u, i⟩ := by
      apply (offset p w).symm_apply_eq.mpr
      exact Fin.ext ((siteSlotsEquiv_val p.count p.colSum w u i).trans
        (Nat.add_sub_of_le lo)).symm
    exact congrArg Sigma.fst pos

variable {k Δ : ℕ} {I : Type} {x : I → Bits} {a : I → Active k Δ}
    {w u : (i : I) → Fin (a i).sites}

/-- Read the actual plan multiplicity with the source as row and the site as column. -/
theorem slot_count_bits (j : ℕ) (tape : Feasible x (fun i ↦ (a i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val))
    (source : Feasible x (fun i ↦ tally (u i).val)) :
    Feasible x (fun i ↦ ((layout (a i) j).count (u i) (w i)).bits) := by
  have cells := (slot_cells k Δ j).reindex fun i ↦ ⟨a i, u i, w i⟩
  refine ((tape.pair (source.pair site)).trans cells).congr fun i ↦ ?_
  exact congrArg Nat.bits (walkCounts_eq_slotCount (a i).canonical j (u i) (w i))

/-- Sum the column up to, but not including, the supplied source counter. -/
theorem slot_start_bits (j : ℕ) (tape : Feasible x (fun i ↦ (a i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val))
    (source : Feasible x (fun i ↦ tally (u i).val)) :
    Feasible x (fun i ↦ (slotStart (layout (a i) j) (w i) (u i)).bits) := by
  unfold slotStart
  refine source.sum_bits ?_
  have step := Feasible.id (fun v : (i : I) × Fin (u i).val ↦ pack (x v.1) (tally v.2.val))
  refine slot_count_bits (I := (i : I) × Fin (u i).val) j
    (a := fun v ↦ a v.1) (w := fun v ↦ w v.1) (u := fun v ↦ Fin.castLE (u v.1).isLt.le v.2)
    (step.fst.trans (tape.reindex Sigma.fst)) (step.fst.trans (site.reindex Sigma.fst)) ?_
  -- The prefix index is already the correct source tally in the larger square.
  simp only [Fin.val_castLE]
  exact step.snd

/-- Test the source of a fixed slot without receiving a table of owners as input. -/
theorem owner_test (j : ℕ) (tape : Feasible x (fun i ↦ (a i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val))
    (source : Feasible x (fun i ↦ tally (u i).val)) (b : Fin (fieldSize k Δ j)) :
    Feasible x (fun i ↦ [decide (owner (layout (a i) j) (w i) b = u i)]) := by
  have start := slot_start_bits j tape site source
  have count := slot_count_bits j tape site source
  have addr := Feasible.const x b.val.bits
  refine ((addr.lt start).select (.const x [false]) (addr.lt (start.add count))).congr fun i ↦ ?_
  simp only [owner_eq_iff]
  split
  · rename_i h
    simp only [Nat.not_le.mpr h, false_and, decide_false]
  · rename_i h
    simp only [Nat.le_of_not_lt h, true_and]

/-- Recover the binary source name by scanning the physical sites in unary. Only the
unique owning block contributes its source index, including when that index is zero. -/
theorem owner_bits (j : ℕ) {w : (i : I) → Fin (a i).sites}
    (tape : Feasible x (fun i ↦ (a i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val)) (b : Fin (fieldSize k Δ j)) :
    Feasible x (fun i ↦ (owner (layout (a i) j) (w i) b).val.bits) := by
  have size := tape.trans ((site_tally k Δ).reindex a)
  refine (size.sum_bits (f := fun i s ↦ if owner (layout (a i) j) (w i) b = s then s.val else 0)
    ?_).congr fun i ↦ congrArg Nat.bits (Fintype.sum_ite_eq _ Fin.val)
  have step := Feasible.id (fun v : (i : I) × Fin (a i).sites ↦ pack (x v.1) (tally v.2.val))
  have hit := owner_test (I := (i : I) × Fin (a i).sites) j
    (a := fun v ↦ a v.1) (w := fun v ↦ w v.1) (u := Sigma.snd)
    (step.fst.trans (tape.reindex Sigma.fst)) (step.fst.trans (site.reindex Sigma.fst)) step.snd b
  refine (hit.select step.snd.binary (.const _ (0 : ℕ).bits)).congr fun v ↦ ?_
  rw [apply_ite Nat.bits]

end SpectralSoundness.Access

end
