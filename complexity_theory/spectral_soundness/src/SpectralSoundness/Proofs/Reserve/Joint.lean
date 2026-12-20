/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Proofs.Reserve.Born
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Joint measurement of compatible binary tests

A record is the subset of indices that reported rejection. The order of the product is
explicit so that this construction applies both to the prescribed row order and to the
individual probes. For the sum over records the order alone suffices: pair the two
possible first bits, then apply induction to the tail. Compatibility makes every product
a projection, and a disagreement in just one bit makes two records orthogonal.

* `sum_joint` proves completeness for any enumeration without repetitions.
* `mul_joint` reads a bit from a joint event.
* `joint_mul_pattern` reads an entire record from any simultaneous eigenspace. This
  also describes the action of a coarse outcome on a finer measurement.
-/

public section

namespace SpectralSoundness.Reserve

variable {ι α : Type*} [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Joint event with precisely the rejections in D, ordered by the list of tests. -/
@[expose] noncomputable def joint (E : ι → Matrix α α ℂ) (l : List ι) (D : Finset ι) :
    Matrix α α ℂ :=
  (l.map fun i ↦ if i ∈ D then E i else 1 - E i).prod

variable {E : ι → Matrix α α ℂ} {l : List ι} {D : Finset ι} {A : Matrix α α ℂ}

/-- Splitting off one test preserves the order of the remaining factors. -/
theorem joint_cons (E : ι → Matrix α α ℂ) (i : ι) (l : List ι) (D : Finset ι) :
    joint E (i :: l) D = (if i ∈ D then E i else 1 - E i) * joint E l D := by
  simp only [joint, List.map_cons, List.prod_cons]

-- The first bit of a record cannot influence the product on the remaining indices.
private theorem joint_insert {i : ι} (hi : i ∉ l) :
    joint E l (insert i D) = joint E l D := by
  unfold joint
  congr 1
  apply List.map_congr_left
  intro j hj
  have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
  simp only [Finset.mem_insert, hji, false_or]

-- Sum on the powerset of just the measured labels; this invariant includes the empty list.
private theorem sum_joint_powerset (E : ι → Matrix α α ℂ) (hl : l.Nodup) :
    ∑ D ∈ l.toFinset.powerset, joint E l D = 1 := by
  induction l with
  | nil => simp [joint]
  | cons i l ih =>
    obtain ⟨hi, ht⟩ := List.nodup_cons.mp hl
    have hn : i ∉ l.toFinset := by simpa using hi
    rw [List.toFinset_cons, Finset.sum_powerset_insert hn, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl ?_) (ih ht)
    intro D hD
    have hni : i ∉ D := Finset.notMem_mono (Finset.mem_powerset.mp hD) hn
    rw [joint_cons, joint_cons, joint_insert hi, ite_eq_right hni,
      ite_eq_left (Finset.mem_insert_self _ _), ← add_mul, sub_add_cancel, one_mul]

/-- The full family sums to the identity, even when some events are impossible. -/
theorem sum_joint [Fintype ι] (E : ι → Matrix α α ℂ) (hl : l.Nodup)
    (hall : ∀ i, i ∈ l) : ∑ D, joint E l D = 1 := by
  have he : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun i ↦
    List.mem_toFinset.mpr (hall i)
  simpa only [he, Finset.powerset_univ] using sum_joint_powerset E hl

/-- An observable compatible with each binary test commutes with the whole record. -/
theorem commute_joint (h : ∀ i, Commute A (E i)) (l : List ι) (D : Finset ι) :
    Commute A (joint E l D) := by
  induction l with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    rw [joint_cons]
    refine Commute.mul_right ?_ ih
    split
    · exact h i
    · exact (Commute.one_right _).sub_right (h i)

/-- A joint event is itself a projector, not just a product of effects. -/
theorem isStarProjection_joint (hE : ∀ i, IsStarProjection (E i))
    (hc : ∀ i j, Commute (E i) (E j)) (l : List ι) (D : Finset ι) :
    IsStarProjection (joint E l D) := by
  induction l with
  | nil => exact .one _
  | cons i l ih =>
    rw [joint_cons]
    have h := commute_joint (hc i) l D
    split
    · exact (hE i).mul ih h
    · exact (hE i).one_sub.mul ih ((Commute.one_left _).sub_left h)

/-- Each recorded rejection acts as one on its branch; each other measured rejection
acts as zero. Only the bit being read needs to commute with the other tests. -/
theorem mul_joint {i : ι} (hi : i ∈ l) (hp : IsStarProjection (E i))
    (hc : ∀ j, Commute (E i) (E j)) (D : Finset ι) :
    E i * joint E l D = if i ∈ D then joint E l D else 0 := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    rw [joint_cons, ← mul_assoc]
    rcases List.mem_cons.mp hi with rfl | hi
    · split
      · rw [hp.isIdempotentElem.eq]
      · rw [hp.mul_one_sub_self, zero_mul]
    · have h : Commute (E i) (if j ∈ D then E j else 1 - E j) := by
        split
        · exact hc j
        · exact (Commute.one_right _).sub_right (hc j)
      rw [h.eq, mul_assoc, ih hi]
      by_cases hd : i ∈ D <;> simp [hd]

-- Acting on a simultaneous eigenspace compares the bits in the list one at a time.
private theorem joint_mul_bits (D : Finset ι)
    (h : ∀ i, E i * A = if i ∈ D then A else 0) (l : List ι) (S : Finset ι) :
    joint E l S * A = if ∀ i ∈ l, i ∈ S ↔ i ∈ D then A else 0 := by
  classical
  induction l with
  | nil => simp [joint]
  | cons i l ih =>
    rw [joint_cons, mul_assoc, ih]
    simp only [List.forall_mem_cons]
    by_cases ht : ∀ j ∈ l, j ∈ S ↔ j ∈ D
    · by_cases hs : i ∈ S <;> by_cases hd : i ∈ D <;>
        simp [hs, hd, sub_mul, h]
    · simp [ht]

/-- The event matching the entire pattern fixes its simultaneous eigenspace. All other
records annihilate that space. -/
theorem joint_mul_pattern (hall : ∀ i, i ∈ l) (D : Finset ι)
    (h : ∀ i, E i * A = if i ∈ D then A else 0) (S : Finset ι) :
    joint E l S * A = if S = D then A else 0 := by
  rw [joint_mul_bits D h]
  have he : (∀ i ∈ l, i ∈ S ↔ i ∈ D) ↔ S = D :=
    ⟨fun he ↦ Finset.ext fun i ↦ he i (hall i), by rintro rfl; simp⟩
  simp only [he]

/-- Distinct records are orthogonal because some measured bit disagrees. -/
theorem joint_mul_of_ne (hE : ∀ i, IsStarProjection (E i))
    (hc : ∀ i j, Commute (E i) (E j)) (hall : ∀ i, i ∈ l)
    {S D : Finset ι} (h : S ≠ D) : joint E l S * joint E l D = 0 := by
  rw [joint_mul_pattern hall D (fun i ↦ mul_joint (hall i) (hE i) (hc i) D),
    ite_eq_right h]

end SpectralSoundness.Reserve

end
