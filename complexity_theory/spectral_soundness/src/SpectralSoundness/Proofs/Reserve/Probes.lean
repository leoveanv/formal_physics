/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Lift
public import SpectralSoundness.Proofs.Reserve.Joint
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.EquivFin

/-!
# Disjoint blocks and their actual measurements

An injection assigns s coordinates to each color and one further coordinate to the
reserve. An elementary bit is indexed by a row and a probe number. A coarse bit is the
OR of the same row's s tests. In either family, overlapping slots force equal colors;
this is the only point where the compatibility hypothesis on the input rows is used.

* `exists_placement`, `card_probes` and `disjoint_probes` implement the placement budget.
* `probeTest` and `fineOutcome` give the individual-probe measurement.
* `rowTest` and `outcome_eq_joint` identify the specified ordered coarse measurement.
* `sum_mass_outcome` conserves the original mass, including for no rows.
-/

public section

namespace SpectralSoundness.Reserve

variable {m χ s t : ℕ}

/-- The reserve and all probe labels fit, even when some physical slots go unused. -/
theorem exists_placement (ht : 1 + χ * s ≤ t) :
    Nonempty (Option (Fin χ × Fin s) ↪ Fin t) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.add_comm] using ht

/-- All positions sampled for a single color. -/
@[expose] def probes (place : Option (Fin χ × Fin s) ↪ Fin t) (c : Fin χ) :
    Finset (Fin t) :=
  Finset.univ.image fun j ↦ place (some (c, j))

variable (place : Option (Fin χ × Fin s) ↪ Fin t)

/-- Every designated probe belongs to its color block. -/
theorem mem_probes (c : Fin χ) (j : Fin s) :
    place (some (c, j)) ∈ probes place c :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

/-- Within one block no two tests of a row use the same physical position. -/
theorem card_probes (c : Fin χ) : (probes place c).card = s := by
  have hi : Function.Injective (fun j : Fin s ↦ place (some (c, j))) := by
    intro j k h
    exact (Prod.mk.inj (Option.some.inj (place.injective h))).2
  rw [probes, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]

/-- The extra slot is not used by any measured color. -/
theorem reserve_notMem_probes (c : Fin χ) : place none ∉ probes place c := by
  intro h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
  cases place.injective hj

/-- Distinct colors occupy disjoint physical positions. -/
theorem disjoint_probes {c d : Fin χ} (h : c ≠ d) :
    Disjoint (probes place c) (probes place d) := by
  rw [Finset.disjoint_left]
  rintro k hk hl
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hl
  exact h (Prod.mk.inj (Option.some.inj (place.injective hj.symm))).1

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]

/-- Elementary test of a row on one of its assigned probes. -/
@[expose] noncomputable def probeTest (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (place : Option (Fin χ × Fin s) ↪ Fin t) (a : Fin m × Fin s) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  rejection (P a.1) {place (some (color a.1, a.2))}

/-- Rejection on any one of the assigned probes of this row. -/
@[expose] noncomputable def rowTest (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (place : Option (Fin χ × Fin s) ↪ Fin t) (i : Fin m) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  rejection (P i) (probes place (color i))

/-- The record before forgetting which probes failed. No reserve bit is recorded. -/
@[expose] noncomputable def fineOutcome (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (place : Option (Fin χ × Fin s) ↪ Fin t) (D : Finset (Fin m × Fin s)) :
    Matrix (Fin t → α) (Fin t → α) ℂ :=
  joint (probeTest P color place) Finset.univ.toList D

variable {P : Fin m → Matrix α α ℂ} {color : Fin m → Fin χ}

/-- The elementary effects are compatible even for different colors. -/
theorem commute_probeTest (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (a b : Fin m × Fin s) :
    Commute (probeTest P color place a) (probeTest P color place b) := by
  apply commute_rejection
  intro k hk hl
  have he := (Finset.mem_singleton.mp hk).symm.trans (Finset.mem_singleton.mp hl)
  exact hc _ _ (Prod.mk.inj (Option.some.inj (place.injective he))).1

/-- For whole probe blocks the same intersection argument applies. -/
theorem commute_rowTest (hc : ∀ i j, color i = color j → Commute (P i) (P j))
    (i j : Fin m) : Commute (rowTest P color place i) (rowTest P color place j) := by
  apply commute_rejection
  intro k hk hl
  apply hc
  by_contra h
  exact Finset.disjoint_left.mp (disjoint_probes place h) hk hl

/-- Any observable on the untouched copy commutes with every elementary test. -/
theorem commute_onCopy_probeTest (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (A : Matrix α α ℂ) (a : Fin m × Fin s) :
    Commute (onCopy (place none) A) (probeTest P color place a) := by
  apply commute_onCopy_rejection
  intro h
  cases place.injective (Finset.mem_singleton.mp h)

/-- The untouched copy is also compatible with each coarse block test. -/
theorem commute_onCopy_rowTest (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (A : Matrix α α ℂ) (i : Fin m) :
    Commute (onCopy (place none) A) (rowTest P color place i) :=
  commute_onCopy_rejection A (reserve_notMem_probes place _)

/-- Each individual probe is a projective test. -/
theorem isStarProjection_probeTest (color : Fin m → Fin χ) (hp : ∀ i, IsStarProjection (P i))
    (a : Fin m × Fin s) : IsStarProjection (probeTest P color place a) :=
  isStarProjection_rejection (hp a.1) {place (some (color a.1, a.2))}

/-- Each elementary pattern gives a projection on the full word space. -/
theorem isStarProjection_fineOutcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (D : Finset (Fin m × Fin s)) :
    IsStarProjection (fineOutcome P color place D) :=
  isStarProjection_joint (isStarProjection_probeTest place color hp)
    (commute_probeTest place hc) Finset.univ.toList D

/-- Distinct elementary patterns cannot occur in the same event. -/
theorem fineOutcome_mul_of_ne (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) {D S : Finset (Fin m × Fin s)}
    (h : D ≠ S) : fineOutcome P color place D * fineOutcome P color place S = 0 :=
  joint_mul_of_ne (l := Finset.univ.toList) (isStarProjection_probeTest place color hp)
    (commute_probeTest place hc) (fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _)) h

/-- The possible elementary patterns exhaust the identity. -/
theorem sum_fineOutcome (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ) :
    ∑ S, fineOutcome P color place S = 1 :=
  sum_joint _ (Finset.nodup_toList _) fun _ ↦ Finset.mem_toList.mpr (Finset.mem_univ _)

/-- The given outcome uses exactly the increasing row enumeration. -/
theorem outcome_eq_joint (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ)
    (D : Finset (Fin m)) :
    outcome P color place D = joint (rowTest P color place) (List.finRange m) D := by
  rw [outcome, List.ofFn_eq_map]
  rfl

/-- An outcome selects one orthogonal projector, shared by every surviving row. -/
theorem isStarProjection_outcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (D : Finset (Fin m)) :
    IsStarProjection (outcome P color place D) := by
  rw [outcome_eq_joint]
  exact isStarProjection_joint (fun i ↦ isStarProjection_rejection (hp i) _)
    (commute_rowTest place hc) _ D

/-- Outcomes with different deleted sets are mutually orthogonal. -/
theorem outcome_mul_of_ne (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) {D S : Finset (Fin m)}
    (h : D ≠ S) : outcome P color place D * outcome P color place S = 0 := by
  rw [outcome_eq_joint, outcome_eq_joint]
  exact joint_mul_of_ne (fun i ↦ isStarProjection_rejection (hp i) _)
    (commute_rowTest place hc) List.mem_finRange h

/-- No branch is discarded, including when the row list is empty. -/
theorem sum_outcome (P : Fin m → Matrix α α ℂ) (color : Fin m → Fin χ) :
    ∑ D, outcome P color place D = 1 := by
  simp_rw [outcome_eq_joint]
  exact sum_joint _ (List.nodup_finRange _) List.mem_finRange

/-- Total branch probability equals the input mass. -/
theorem sum_mass_outcome (hp : ∀ i, IsStarProjection (P i))
    (hc : ∀ i j, color i = color j → Commute (P i) (P j)) (ψ : Matrix (Fin t → α) β ℂ) :
    ∑ D, mass (outcome P color place D * ψ) = mass ψ := by
  rw [sum_mass_project ψ (fun D _ ↦ isStarProjection_outcome place hp hc D)
    (.one _) (sum_outcome place P color), Matrix.one_mul]

end SpectralSoundness.Reserve

end
