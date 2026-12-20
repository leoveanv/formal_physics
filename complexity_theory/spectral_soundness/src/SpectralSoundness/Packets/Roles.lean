/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
import SpectralSoundness.Packets.Erasure

/-!
# The first surviving packet roles

The vertex test and the decoder request the same affine label in each role, but the
vertex sees only a subset of the surviving labels. Sorting the available roles makes
their choices agree whenever every role chosen by the decoder is present at the vertex.
A short list stays short: no missing share is replaced with a dummy coordinate.

* `availableRoles` and `firstRoles` implement the request and its increasing prefix.
* `card_firstRoles_eq_iff` characterizes when recovery is possible.
* `firstRoles_eq_of_subset` compares the two choices, even below threshold.
* `unavailable_fraction` transfers the affine erasure bound to the actual selector.
-/

public section

namespace SpectralSoundness.Packets

variable {F : Type*} [Field F] {G : ℕ} (z : Fin (2 * G - 1) ↪ F)

/-- The seed's first coordinate translates the role's multiple of the payload index. -/
@[expose] def requestedLabel (p : F × F) (j : Fin (2 * G - 1)) : F :=
  p.1 + z j * p.2

/-- At one role the label and the register inside the packet determine the copy. -/
theorem seed_eq_of_requestedLabel_eq {p q : F × F} (j : Fin (2 * G - 1))
    (hb : p.2 = q.2) (hl : requestedLabel z p j = requestedLabel z q j) : p = q := by
  unfold requestedLabel at hl
  rw [hb] at hl
  exact Prod.ext (add_right_cancel hl) hb

variable [DecidableEq F] (labels : Fin (2 * G - 1) → Finset F) (p : F × F)

/-- Roles whose requested packet occurs in the observed label sets of this wire. -/
@[expose] def availableRoles : Finset (Fin (2 * G - 1)) :=
  Finset.univ.filter fun j ↦ requestedLabel z p j ∈ labels j

/-- Availability depends only on the label at this role, not on its slot. -/
@[simp] theorem mem_availableRoles {j : Fin (2 * G - 1)} :
    j ∈ availableRoles z labels p ↔ requestedLabel z p j ∈ labels j := by
  simp only [availableRoles, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Take the first G roles in increasing order, keeping all of them if fewer survive. -/
@[expose] def firstRoles : Finset (Fin (2 * G - 1)) :=
  ((availableRoles z labels p).sort.take G).toFinset

/-- Every selected role witnesses a present packet, even for an incomplete selection. -/
theorem firstRoles_subset : firstRoles z labels p ⊆ availableRoles z labels p := by
  intro j hj
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take (List.mem_toFinset.mp hj))

/-- The selected prefix has exactly the truncated count because sorting has no repeats. -/
theorem card_firstRoles :
    (firstRoles z labels p).card = min G (availableRoles z labels p).card := by
  have hn := (availableRoles z labels p).sort_nodup (· ≤ ·)
  rw [firstRoles, List.toFinset_card_of_nodup (hn.sublist (List.take_sublist G _)),
    List.length_take, Finset.length_sort]

/-- A threshold-sized selection is equivalent to having enough roles for recovery. -/
theorem card_firstRoles_eq_iff :
    (firstRoles z labels p).card = G ↔ G ≤ (availableRoles z labels p).card := by
  rw [card_firstRoles, min_eq_left_iff]

-- Filtering away only entries beyond the prefix does not change it. The empty-list
-- case applies also when the requested length exceeds the original length.
private theorem take_filter_eq {α : Type*} (keep : α → Bool) (l : List α) (n : ℕ)
    (h : ∀ a ∈ l.take n, keep a) : (l.filter keep).take n = l.take n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => rfl
    | cons a l =>
      rw [List.take_succ_cons] at h
      rw [List.filter_cons_of_pos (h a List.mem_cons_self), List.take_succ_cons,
        List.take_succ_cons, ih l (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]

-- Filtering a sorted enumeration retains its order, so it enumerates the smaller set.
private theorem sort_eq_filter {α : Type*} [LinearOrder α] {s t : Finset α} (hs : s ⊆ t) :
    s.sort = t.sort.filter (fun a ↦ decide (a ∈ s)) := by
  let keep := fun a ↦ decide (a ∈ s)
  have he : (t.sort.filter keep).toFinset = s := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, Finset.mem_sort, keep, decide_eq_true_eq]
    exact ⟨And.right, fun ha ↦ ⟨hs ha, ha⟩⟩
  have ho := (List.toFinset_sort (· ≤ ·) ((t.sort_nodup _).filter keep)).mpr
    ((t.pairwise_sort _).filter keep)
  rw [he] at ho
  exact ho

/-- When the vertex has all globally chosen roles and no extra labels, it chooses
exactly the same roles as the decoder. No lower bound on availability is required. -/
theorem firstRoles_eq_of_subset {small large : Fin (2 * G - 1) → Finset F}
    (hsub : ∀ j, small j ⊆ large j)
    (hkeep : firstRoles z large p ⊆ availableRoles z small p) :
    firstRoles z small p = firstRoles z large p := by
  have hs : availableRoles z small p ⊆ availableRoles z large p := by
    intro j hj
    exact (mem_availableRoles ..).mpr (hsub j ((mem_availableRoles ..).mp hj))
  rw [firstRoles, firstRoles, sort_eq_filter hs]
  exact congrArg List.toFinset (take_filter_eq _ _ _ fun _ hj ↦
    decide_eq_true (hkeep (List.mem_toFinset.mpr hj)))

/-- Under the per-role loss bound, at most an 8f / G fraction of seeds fail to supply
a full selection. No relation between label sets on different wires is assumed. -/
theorem unavailable_fraction [Fintype F] (hG : 2 ≤ G) (f : ℝ) (hf : 0 ≤ f)
    (hsmall : f ≤ 1 / 4) (hloss : ∀ j, (1 - f) * Fintype.card F ≤ ((labels j).card : ℝ)) :
    ((Finset.univ.filter fun p ↦ (firstRoles z labels p).card ≠ G).card : ℝ) /
      Fintype.card (F × F) ≤ 8 * f / G := by
  -- Out of twice G minus one roles, failure means at least G misses.
  have he : (Finset.univ.filter fun p ↦ (firstRoles z labels p).card ≠ G) =
      (Finset.univ.filter fun p : F × F ↦
        G ≤ (Finset.univ.filter fun j ↦ requestedLabel z p j ∉ labels j).card) := by
    refine Finset.filter_congr fun p _ ↦ ?_
    have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun j ↦ requestedLabel z p j ∈ labels j)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    rw [ne_eq, card_firstRoles_eq_iff, availableRoles]
    omega
  rw [he]
  exact affine_erasure hG z labels f hf hsmall hloss

end SpectralSoundness.Packets

end
