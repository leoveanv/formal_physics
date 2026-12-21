/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Timeline

/-!
# Locality and incidence of unary-history checks

The ordered list of each occurrence supplies the embedding of its local matrix.
The work addresses lie strictly below the clock, so a gate's injection and the
distinct real clock bits can be combined without identifying ports.

* `Label.bounds` gives locality one through six, even for an idle gate.
* `Timeline.ports_length`, `Timeline.ports_nodup` and `Timeline.ports_bound`
  justify the placement before padding.
* `Timeline.incidence` counts indices, not distinct matrices. Each clock bit
  sees windows of at most two format, three propagation and two initialization
  indices, plus the output. Work wires use sparsity and injective initialization.

These bounds give the local counts needed for the overlap estimate. No neighboring
clock bit is required when the timeline has one step, and the initialization family
may be empty.
-/

public section

namespace SpectralSoundness.History

open Verifier Finset

/-- The center clock bit is present even for idle propagation. At most three
work bits and three clock bits are ever needed. -/
theorem Label.bounds (a : Label) : 0 < a.arity ∧ a.arity ≤ 6 := by
  cases a with
  | initializeAt l => cases l <;> decide
  | propagate g l r =>
    have hg : g.arity ≤ 3 := by cases g <;> decide
    have hl := l.toNat_le
    have hr := r.toNat_le
    simp only [Label.arity, span]
    omega
  | _ => decide

namespace Timeline

variable {D T L : ℕ} (C : Timeline D T L)

/-- The printed list includes exactly the guards recorded by the label. -/
theorem ports_length (i : Occurrence T L) : (C.ports i).length = (C.label i).arity := by
  rcases i with j | j | i | u
  · rfl
  · by_cases hl : 0 < j.val <;> by_cases hr : j.val + 1 < T <;>
      simp [ports, label, workPorts, edgePorts, Label.arity, span, hl, hr]
  · by_cases hl : 0 < i.val <;> simp [ports, label, inputPorts, Label.arity, hl]
  · rfl

-- Work and clock addresses occupy disjoint intervals.
private theorem work_lt {g : Step D} {w : ℕ} (h : w ∈ workPorts g) : w < D := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  exact (g.ports i).isLt

private theorem mem_guard {p : Prop} [Decidable p] {v w : ℕ} :
    w ∈ (if p then [v] else []) ↔ p ∧ w = v := by
  by_cases hp : p <;> simp [hp]

private theorem edge_range {j w : ℕ} (hj : j < T) (h : w ∈ edgePorts D T j) :
    D ≤ w ∧ w < D + T ∧ w - D - 1 ≤ j ∧ j < w - D - 1 + 3 := by
  simp only [edgePorts, List.mem_append, List.mem_singleton, mem_guard] at h
  omega

/-- No two positions of a check use the same physical address. -/
theorem ports_nodup (i : Occurrence T L) : (C.ports i).Nodup := by
  rcases i with j | j | i | u
  · simp [ports]
  · rw [ports, List.nodup_append']
    refine ⟨List.nodup_ofFn.mpr (Fin.val_injective.comp (C.gates j).ports.injective), ?_, ?_⟩
    · unfold edgePorts
      split_ifs <;> simp <;> omega
    · exact List.disjoint_left.mpr fun _ hw hc ↦
        (work_lt hw).not_ge (edge_range j.isLt hc).1
  · rw [ports, inputPorts]
    split <;> simp <;> omega
  · simp [ports]
    omega

/-- Every printed address lies in the unpadded register of work and clock bits. -/
theorem ports_bound (i : Occurrence T L) (w : ℕ) (h : w ∈ C.ports i) : w < D + T := by
  rcases i with j | j | i | u
  · simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · rw [ports, List.mem_append] at h
    exact h.elim (fun hw ↦ (work_lt hw).trans_le (Nat.le_add_right D T))
      fun hc ↦ (edge_range j.isLt hc).2.1
  · have := C.fits
    simp only [ports, inputPorts, List.mem_append, List.mem_singleton, mem_guard] at h
    omega
  · have := C.positive
    simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at h
    omega

-- Counting the original indices in a window also covers windows cut short at
-- either endpoint. Natural subtraction clamps the lower endpoint at zero.
private theorem card_window {n k : ℕ} {s : Finset (Fin n)} (a : ℕ)
    (h : ∀ i ∈ s, a ≤ i.val ∧ i.val < a + k) : s.card ≤ k := by
  calc
    _ ≤ (Ico a (a + k)).card :=
      card_le_card_of_injOn Fin.val (fun i hi ↦ mem_Ico.mpr (h i hi)) Fin.val_injective.injOn
    _ = k := by rw [Nat.card_Ico, Nat.add_sub_cancel_left]

-- A format occurrence is indexed by the left endpoint of an adjacent pair.
private theorem format_incidence (w : ℕ) :
    (univ.filter fun j : Fin (T - 1) ↦ w ∈ C.ports (.inl j)).card ≤ 2 := by
  apply card_window (w - D - 1)
  intro j hj
  have h := (mem_filter.mp hj).2
  simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

-- Sparsity bounds the work part. Clock addresses instead determine the center
-- of a propagation check to within one step.
private theorem propagation_incidence (sp : C.Sparse) (w : ℕ) :
    (univ.filter fun j : Fin T ↦ w ∈ C.ports (.inr (.inl j))).card ≤ 3 := by
  by_cases hw : w < D
  · refine le_trans (card_le_card ?_) (sp ⟨w, hw⟩)
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h := (mem_filter.mp hj).2
    rw [ports, List.mem_append] at h
    exact h.resolve_right fun hc ↦ hw.not_ge (edge_range j.isLt hc).1
  · apply card_window (w - D - 1)
    intro j hj
    have h := (mem_filter.mp hj).2
    rw [ports, List.mem_append] at h
    exact (edge_range j.isLt (h.resolve_left fun hg ↦ hw (work_lt hg))).2.2

-- Distinct initialized wires have distinct test times, so at most two cuts
-- can use a clock address and at most one test can use a work address.
private theorem initialization_incidence (w : ℕ) :
    (univ.filter fun i : Fin L ↦ w ∈ C.ports (.inr (.inr (.inl i)))).card ≤ 2 := by
  by_cases hw : w < D
  · refine le_trans (card_le_one.mpr ?_) (by decide)
    intro i hi j hj
    apply C.init.injective
    apply Fin.ext
    have h := (mem_filter.mp hi).2
    have h' := (mem_filter.mp hj).2
    simp only [ports, inputPorts, List.mem_append, List.mem_singleton, mem_guard] at h h'
    omega
  · apply card_window (w - D)
    intro i hi
    have h := (mem_filter.mp hi).2
    simp only [ports, inputPorts, List.mem_append, List.mem_singleton, mem_guard] at h
    omega

/-- At most eight occurrences read an address, retaining repeated checks as
separate summands. The terminal family contributes at most one. -/
theorem incidence (sp : C.Sparse) (w : ℕ) :
    (Finset.univ.filter fun i : Occurrence T L ↦ w ∈ C.ports i).card ≤ 8 := by
  rw [card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [← card_filter]
  exact Nat.add_le_add (C.format_incidence w) (Nat.add_le_add (C.propagation_incidence sp w)
    (Nat.add_le_add (C.initialization_incidence w) (card_le_one_of_subsingleton _)))

end Timeline

end SpectralSoundness.History

end
