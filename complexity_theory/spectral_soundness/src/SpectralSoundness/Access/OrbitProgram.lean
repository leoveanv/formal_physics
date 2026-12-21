/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Families

/-!
# Computing a simultaneous symmetry reject

The selected ports share a source numbering. Scanning the physical square in
source order gives one joint mask per source. Only masks with a marked slot survive,
so the final table needs at most one record per selected slot, regardless of the
square size. This preserves matches between whole packets at different endpoints.

* `joint_mask_bits` frames the slot comparisons in port order.
* `visible_series` retains the nonempty masks without permuting them.
* `joint_profile_bits` compares the actual owner of each offset with the scan counter.
* `orbit_process` uses the finite profile to print the exact rational pair for the
  one-block symmetry entry at fixed basis words.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Packets Walk

variable {k Δ j : ℕ}
variable {I : Type} {x : I → Bits} {d B : ℕ}

-- Fixed rows and offsets allow independent programs, but not independent orbit tests.
private theorem joint_mask_bits (u : I → Mask d B)
    (cell : ∀ a b, Feasible x (fun i ↦ [u i a b])) :
    Feasible x (fun i ↦ maskBits (u i)) := by
  have row (a : Fin d) : Feasible x (fun i ↦ (List.finRange B).map (u i a)) := by
    simp only [List.map_eq_flatMap]
    exact Feasible.unroll _ _ fun b _ ↦ cell a b
  simp only [maskBits, words, series, List.ofFn_eq_map, List.flatMap_map, id_eq]
  exact Feasible.unroll _ _ fun a _ ↦ (row a).framed

-- A variable number of sources uses one program with a counter on its input.
private theorem visible_series {n : I → ℕ} (u : (i : I) → Fin (n i) → Mask d B)
    (count : Feasible x (fun i ↦ tally (n i)))
    (step : Feasible (fun v : (i : I) × Fin (n i) ↦ pack (x v.1) (tally v.2.val))
      (fun v ↦ maskBits (u v.1 v.2))) :
    Feasible x (fun i ↦ series maskBits ((List.ofFn (u i)).filter visible)) := by
  have all : Feasible x (fun i ↦ series maskBits (List.ofFn (u i))) := by
    simp only [series, List.flatMap_def, List.map_ofFn, Function.comp_def]
    exact count.concatenate step.framed
  refine all.filter_list (f := fun _ ↦ visible) ?_
  -- The mask has fixed shape, so its computed word determines visibility by finite lookup.
  let input := fun v : (i : I) × {a // a ∈ List.ofFn (u i)} ↦ pack (x v.1) (maskBits v.2.val)
  exact (Feasible.id input).snd.finite_value (mask_injective d B) (Set.toFinite _)
    (fun m ↦ [visible m])

-- The enumeration bound is the number of padded sites recovered from the compact tape.
private theorem joint_profile_bits (j : ℕ) {a : I → Active k Δ}
    (w : (i : I) → Fin d → Fin (a i).sites)
    (tape : Feasible x (fun i ↦ (a i).tape))
    (ports : ∀ b, Feasible x (fun i ↦ tally (w i b).val)) :
    Feasible x (fun i ↦ series maskBits (profile (layout (a i) j) (w i))) := by
  have count := tape.trans ((site_tally k Δ).reindex a)
  refine visible_series (fun i ↦ sourceMask (layout (a i) j) (w i)) count ?_
  let input := fun v : (i : I) × Fin (a i).sites ↦ pack (x v.1) (tally v.2.val)
  have read := Feasible.id input
  refine joint_mask_bits (x := input) (fun v ↦ sourceMask (layout (a v.1) j) (w v.1) v.2) ?_
  intro b c
  have src := owner_bits j (w := fun i ↦ w i b) tape (ports b) c
  have seen := read.fst.trans (src.reindex Sigma.fst)
  refine (seen.bits_eq read.snd.binary).congr fun v ↦ ?_
  simp only [sourceMask, Fin.val_inj]

/-- Compute the exact symmetry reject on the ordered sites. A source contributes one
mask even when its slots occur at both endpoints. -/
theorem orbit_process (k Δ j : ℕ) : OrbitProcess k Δ j := by
  classical
  intro I x s d h tape ports u v
  have data := (request_fields tape).1
  have keys := joint_profile_bits j (fun i b ↦ (names (s i) (h i) b).val) data ports
  refine keys.of_finite_image (series_injective (mask_injective d _)) ?_ ?_
  · refine (profile_finite d _).subset ?_
    rintro _ ⟨i, rfl⟩
    exact profile_count _ _
  · intro i l eq
    exact congrArg (fun r ↦ (RatPair.mk r 0).word)
      (symmetry_congr (sitePlan (s i)) (sitePlan (s l)) rfl (sitesOn (s i)) (sitesOn (s l))
        (names (s i) (h i)) (names (s l) (h l)) eq u v)

end SpectralSoundness.Access

end
