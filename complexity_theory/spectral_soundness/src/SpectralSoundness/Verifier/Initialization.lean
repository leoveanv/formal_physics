/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Tuple
import SpectralSoundness.State.Validity

/-!
# Clean inputs of the repeated verifier

The initialization checks test the ancillas of each copy and the entire majority scratch
register. They impose no condition on the joint witness amplitudes. This identifies the
space tested by the history construction with the domain of the repeated acceptance effect.

* `zeros_nodup` separates physical wires by copy and by the scratch boundary.
* `initial_injective` and `range_initial` recover the free witness prefixes on basis words.
* `inclusion_clean` and `inclusion_iso` lift this description to the isometric image of
  arbitrary joint vectors, including entangled inputs.
-/

public section

namespace SpectralSoundness.Verifier.Vote

open History Matrix Compute
open scoped Matrix

variable {m : ℕ}

-- Split the actual initialization list into local ancillas and the whole scratch suffix.
private theorem mem_zeros (V : Circuit) (k : Fin (size m V.wires)) :
    k ∈ zeros m V ↔
      (∃ i : Fin m, ∃ j : Fin V.wires, V.witness ≤ j.val ∧ copy V.wires i j = k) ∨
      ∃ s : Fin (scratch m), Fin.natAdd (m * V.wires) s = k := by
  simp only [zeros, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter,
    List.mem_finRange, true_and, decide_eq_true_eq]

/-- Each physical wire pays for at most one initialization check before routing. -/
theorem zeros_nodup (m : ℕ) (V : Circuit) : (zeros m V).Nodup := by
  refine List.nodup_append'.mpr ⟨List.nodup_flatMap.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i _
    exact ((List.nodup_finRange V.wires).filter _).map (copy V.wires i).injective
  -- Equality of two copy addresses forces equality of the copy indices.
  · refine (List.nodup_finRange m).imp ?_
    intro i j hij k hi hj
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨v, _, h⟩ := List.mem_map.mp hj
    simp [copy, Ne.symm hij] at h
  · exact (List.nodup_finRange _).map (Fin.natAdd_injective _ _)
  -- Copy and scratch indices lie on opposite sides of the outer sum.
  · intro k hk hs
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hk
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨s, _, h⟩ := List.mem_map.mp hs
    have he := finSumFinEquiv.injective (a₁ := Sum.inr s)
      (a₂ := Sum.inl (finProdFinEquiv (i, j))) h
    cases he

-- The physical address and tuple reader use the same row-major product equivalence.
private theorem initial_copy (V : Circuit) (w : Fin m → Work V.witness)
    (i : Fin m) (j : Fin V.wires) :
    initial V w (copy V.wires i j) = V.cleanWord (w i) j := by
  change initial V w (Fin.castAdd (scratch m) (finProdFinEquiv (i, j))) = _
  rw [initial, tuple, Fin.append_left, Equiv.symm_apply_apply]

private theorem initial_scratch (V : Circuit) (w : Fin m → Work V.witness)
    (s : Fin (scratch m)) : initial V w (Fin.natAdd (m * V.wires) s) = 0 := by
  rw [initial, tuple, Fin.append_right]
  rfl

/-- Reading the witness prefix in every copy recovers the full joint basis label. -/
theorem initial_injective (m : ℕ) (V : Circuit) :
    Function.Injective (initial (m := m) V) := by
  intro u v h
  funext i j
  have he := congrFun h (copy V.wires i (Fin.castLE V.fits j))
  simpa only [initial_copy, Circuit.cleanWord, Fin.val_castLE, dite_eq_left j.isLt] using he

/-- The listed zero checks impose exactly the conditions for an initialized basis word. -/
theorem range_initial (m : ℕ) (V : Circuit) (z : Work (size m V.wires)) :
    z ∈ Set.range (initial (m := m) V) ↔ ∀ i ∈ zeros m V, z i = 0 := by
  constructor
  · rintro ⟨w, rfl⟩ k hk
    rcases (mem_zeros V k).mp hk with ⟨i, j, hj, rfl⟩ | ⟨s, rfl⟩
    · rw [initial_copy, Circuit.cleanWord, dite_eq_right (not_lt.mpr hj)]
    · exact initial_scratch V w s
  -- Only the prefixes are free. Read them off and reconstruct the word at every wire.
  · intro hz
    refine ⟨fun i j ↦ z (copy V.wires i (Fin.castLE V.fits j)), ?_⟩
    funext k
    cases k using Fin.addCases with
    | left k =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      change initial V _ (copy V.wires i j) = z (copy V.wires i j)
      rw [initial_copy, Circuit.cleanWord]
      split
      · rfl
      · rename_i h
        exact (hz _ ((mem_zeros V _).mpr (.inl ⟨i, j, le_of_not_gt h, rfl⟩))).symm
    | right s =>
      rw [initial_scratch]
      exact (hz _ ((mem_zeros V _).mpr (.inr ⟨s, rfl⟩))).symm

-- An off-image row is identically zero, independently of the input amplitudes.
private theorem inclusion_zero (V : Circuit) (z : Work (size m V.wires))
    (hz : z ∉ Set.range (initial (m := m) V)) (v : (Fin m → Work V.witness) → ℂ) :
    (inclusion m V *ᵥ v) z = 0 := by
  have h : ∀ w : Fin m → Work V.witness, z ≠ initial V w := fun w e ↦ hz ⟨w, e.symm⟩
  simp only [inclusion, mulVec, dotProduct, of_apply, h, ite_false, zero_mul,
    Finset.sum_const_zero]

/-- Clean amplitudes are precisely the images of arbitrary joint witness amplitudes.
No tensor product decomposition or normalization of the input is required. -/
theorem inclusion_clean (m : ℕ) (V : Circuit) (y : Work (size m V.wires) → ℂ) :
    (∀ z, (∃ i ∈ zeros m V, z i = 1) → y z = 0) ↔
      ∃ v, inclusion m V *ᵥ v = y := by
  constructor
  · intro hy
    -- Restrict to initialized words. Each of these rows selects a unique input label.
    refine ⟨y ∘ initial V, ?_⟩
    funext z
    by_cases hz : z ∈ Set.range (initial (m := m) V)
    · obtain ⟨w, rfl⟩ := hz
      simp only [inclusion, mulVec, dotProduct, of_apply, (initial_injective m V).eq_iff,
        ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq, Function.comp_apply]
    · rw [inclusion_zero V z hz]
      rw [range_initial] at hz
      push Not at hz
      obtain ⟨i, hi, h⟩ := hz
      exact (hy z ⟨i, hi, Fin.eq_one_of_ne_zero _ h⟩).symm
  · rintro ⟨v, rfl⟩ z ⟨i, hi, h⟩
    apply inclusion_zero
    intro hz
    exact zero_ne_one (((range_initial m V z).mp hz i hi).symm.trans h)

/-- The initialized basis columns are orthonormal, so the joint inclusion preserves norm. -/
theorem inclusion_iso (m : ℕ) (V : Circuit) :
    (inclusion m V)ᴴ * inclusion m V = 1 :=
  State.basisInclusion_conjTranspose_mul_self ⟨initial V, initial_injective m V⟩

end SpectralSoundness.Verifier.Vote

end
