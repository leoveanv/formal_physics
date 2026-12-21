/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.PropagationBlocks
public import SpectralSoundness.History.Timeline

/-!
# The clock window of a propagation check

Physical addresses are center first, then the left and right guards when present.
An omitted guard is a virtual sentinel. The window has one port even on a clock
with one bit, and no ambient clock word needs to be unary.

* `sites_list` relates the embedding of this window to the printed address list.
* `pattern_iff` identifies the guard and endpoint on arbitrary clock words.
* `edge_blocks` counts exactly one zero endpoint per spectator word.
-/

@[expose] public section

namespace SpectralSoundness.History.Propagation

open Timeline Clock Hamiltonian Matrix Finset

variable {T D : ℕ} (i : Fin T)

/-- A real predecessor is printed only after the first step. -/
def hasLeft : Bool := decide (0 < i.val)

/-- At the last step the right guard is the virtual zero. -/
def hasRight : Bool := decide (i.val + 1 < T)

/-- Unshifted natural addresses in the window, omitting both virtual ports. -/
def addresses : Fin (span (hasLeft i) (hasRight i)) → ℕ :=
  Fin.cons i.val (Fin.append (fun _ : Fin (hasLeft i).toNat ↦ i.val - 1)
    (fun _ : Fin (hasRight i).toNat ↦ i.val + 1))

-- This spelling of the left inclusion matches the equations for Fin.append.
private theorem split_list {m n : ℕ} (f : Fin (m + n) → ℕ) :
    List.ofFn f = (List.ofFn fun j ↦ f (Fin.castAdd n j)) ++
      (List.ofFn fun j ↦ f (Fin.natAdd m j)) := List.ofFn_add

private theorem address_list (d : ℕ) :
    (List.ofFn fun j ↦ d + addresses i j) = edgePorts d T i.val := by
  unfold addresses span
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [split_list]
  simp only [Fin.append_left, Fin.append_right]
  by_cases hl : 0 < i.val <;> by_cases hr : i.val + 1 < T <;>
    simp [hasLeft, hasRight, edgePorts, hl, hr]

private theorem raw_list : List.ofFn (addresses i) = edgePorts 0 T i.val := by
  simpa only [zero_add] using address_list i 0

/-- A sentinel never contributes an address outside the clock. -/
theorem address_lt (j : Fin (span (hasLeft i) (hasRight i))) :
    addresses i j < T := by
  have h : addresses i j ∈ List.ofFn (addresses i) := List.mem_ofFn.mpr ⟨j, rfl⟩
  rw [raw_list, edgePorts] at h
  split_ifs at h <;> simp at h <;> omega

/-- The center and the guards that are present all have different addresses. -/
theorem addresses_injective : Function.Injective (addresses i) := by
  rw [← List.nodup_ofFn, raw_list, edgePorts]
  split_ifs <;> simp <;> omega

/-- The window embedding reads the center and only those neighbors with a physical bit. -/
def sites : Fin (span (hasLeft i) (hasRight i)) ↪ Fin T where
  toFun j := ⟨addresses i j, address_lt i j⟩
  inj' _ _ h := addresses_injective i (congrArg Fin.val h)

/-- Offset the window by the size of the work register to recover the actual printed suffix. -/
theorem sites_list (d : ℕ) :
    (List.ofFn fun j ↦ d + (sites i j).val) = edgePorts d T i.val :=
  address_list i d

-- The zero-extended read agrees with a physical restriction everywhere on the window.
private theorem restrict_read (z : Work T) : z ∘ sites i = read z ∘ addresses i := by
  funext j
  rw [Function.comp_apply, Function.comp_apply, Clock.read, dite_eq_left (address_lt i j)]
  rfl

/-- Matching the local pattern is equivalent to the two guarded reads and the center bit. -/
theorem pattern_iff (z : Work T) (b : Fin 2) :
    z ∘ sites i = pattern (hasLeft i) (hasRight i) b ↔ enabled z i ∧ z i = b := by
  rw [restrict_read]
  unfold addresses pattern span
  rw [funext_iff, Fin.forall_fin_succ]
  simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  have center : read z i.val = z i := dite_eq_left i.isLt
  by_cases hl : 0 < i.val
  · have ne := hl.ne'
    by_cases hr : i.val + 1 < T
    · simp [hasLeft, hasRight, hl, hr, center, enabled, ne, and_comm]
    · have last : read z (i.val + 1) = 0 := dite_eq_right hr
      simp [hasLeft, hasRight, hl, hr, center, enabled, ne, last, and_comm]
  · have first : i.val = 0 ∨ Clock.read z (i.val - 1) = 1 := Or.inl (by omega)
    by_cases hr : i.val + 1 < T
    · simp [hasLeft, hasRight, hl, hr, center, enabled, first, and_comm]
    · have last : read z (i.val + 1) = 0 := dite_eq_right hr
      simp [hasLeft, hasRight, hl, hr, center, enabled, first, last]

-- The forward update changes only the first entry of the local clock pattern.
private theorem update_fill (d : Rest (sites i)) :
    Function.update (fill (sites i) (pattern (hasLeft i) (hasRight i) 0) d) i 1 =
      fill (sites i) (pattern (hasLeft i) (hasRight i) 1) d := by
  let s := sites i
  have center : s (0 : Fin ((hasLeft i).toNat + (hasRight i).toNat + 1)) = i := rfl
  have active (b : Fin 2) (j : Fin ((hasLeft i).toNat + (hasRight i).toNat + 1)) :
      fill (sites i) (pattern (hasLeft i) (hasRight i) b) d (s j) =
        pattern (hasLeft i) (hasRight i) b j := congrFun (fill_active ..) j
  funext j
  by_cases h : j ∈ Set.range s
  · obtain ⟨k, rfl⟩ := h
    induction k using Fin.cases with
    | zero =>
      rw [active, center, Function.update_self]
      rfl
    | succ k =>
      have ne : s k.succ ≠ i := (s.injective.ne (Fin.succ_ne_zero k)).trans_eq center
      rw [Function.update_of_ne ne, active, active]
      rfl
  · have ne : j ≠ i := by rintro rfl; exact h ⟨_, center⟩
    rw [Function.update_of_ne ne, fill_rest _ _ _ j h, fill_rest _ _ _ j h]

/-- Every assignment away from the window supplies one enabled pair; illegal words remain. -/
theorem edge_blocks (U : Fin T → unitaryGroup (Work D) ℂ) (ψ : Slices T D) :
    (∑ z, edge U ψ i z) =
      ∑ d : Rest (sites i),
        weight (ψ (fill (sites i) (pattern (hasLeft i) (hasRight i) 1) d) -
          (U i).val *ᵥ ψ (fill (sites i) (pattern (hasLeft i) (hasRight i) 0) d)) := by
  rw [← (wireBasis (q := 2) (sites i)).symm.sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun d _ ↦ ?_
  change (∑ x, edge U ψ i (fill (sites i) x d)) = _
  rw [sum_eq_single_of_mem (pattern (hasLeft i) (hasRight i) 0) (mem_univ _)]
  · unfold edge
    rw [ite_eq_left ((pattern_iff i _ _).mp (fill_active ..)), update_fill]
  · intro x _ hx
    unfold edge
    exact ite_eq_right fun h ↦ hx ((fill_active (sites i) x d).symm.trans
      ((pattern_iff i _ _).mpr h))

end SpectralSoundness.History.Propagation

end
