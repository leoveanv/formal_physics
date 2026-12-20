/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.TemplateScan
import Mathlib.Tactic.GCongr

/-!
# Selecting a symbolic check and charging its local searches

The compiler uses integer and finite-field operations and table visits. We bill full
searches even when a test stops early. For a syntax visit we allow replay of the entire
selector, including all sectors and all row-copies, not just the branch used at that
visit. The dense emitter in `SymbolicWork` will charge this rate on the actual emitted
tree nodes. No numerical evaluation is part of the selector.

* `actionRun` selects a skip or a recovery by finite label tests, charging the recovery
  and inclusion searches only on the active branch.
* `colorRun` uses the scanned order. `eval_colorRun` uses commutation only after
  substituting the original projectors; the expression trees need not be equal.
* `checkRun` also handles symmetry, including empty blocks and loops. Its charge is
  linear in the number of sources and occurrences at fixed local parameters.
* `within_checkRun` and `unaryCount_checkRun_le` transfer the bounds needed for dense
  construction and for subsequent numerical evaluation.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets Reduction Walk

variable {N G B g m k : ℕ} {F : Type} (p : Plan N G B g F (Fin m)) (w : Fin N) (c : Fin g)

/-- Test labels for collisions with all ordered slot pairs inside each source and role.
The B visits before each test select slots by source in the common site array. -/
def labelVisits : ℕ :=
  ∑ x : Fin N, (2 * G - 1) * (1 + B + (p.sourceSlots w x).card ^ 2)

/-- A site has only B slots even if the padded square includes many empty sources. -/
theorem labelVisits_le :
    p.labelVisits w ≤ N * ((2 * G - 1) * (1 + B + B ^ 2)) := by
  unfold labelVisits
  have h := fun x ↦ (p.sourceSlots w x).card_le_univ.trans_eq
    (card_siteSlots p.count p.colSum w)
  refine (Finset.sum_le_card_nsmul _ _ ((2 * G - 1) * (1 + B + B ^ 2)) ?_).trans_eq ?_
  · intro x _
    gcongr
    exact h x
  · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- At each port scan all roles, forming one affine request and inspecting the B slots
for source and label. Allow quadratic work for sorting and taking the first G roles. -/
def roleVisits (G B : ℕ) : ℕ :=
  let r := 2 * G - 1
  1 + r * (6 + 4 * B) + r * (r + 1)

/-- Full search on one payload word. For each operand and output coordinate, try every
coefficient vector, evaluating each requested share by a sum of powers. The last terms
cover unused-register matching and a search of the entire qubit image. -/
def recoveryVisits (G B a : ℕ) : ℕ :=
  let r := 2 * G - 1
  let evaluate := (G + 1) * (G + 3)
  let candidates := B * B ^ (G - 1)
  let chosen := r * (roleVisits G B + B + evaluate + 1)
  a * (r + 1) * ((candidates + 1) * (chosen + evaluate)) +
    (r * B * B + 1) * (1 + a * (chosen + 1)) + 2 * 2 ^ a * (a + 1)

private theorem recoveryVisits_mono {a : ℕ} (h : a ≤ k) :
    recoveryVisits G B a ≤ recoveryVisits G B k := by
  dsimp only [recoveryVisits]
  gcongr

/-- A routing command may carry dependent garbage registers, so its universe is
larger than the universe of the resulting scalar trees. -/
structure Routed {I : Type} (arity : I → ℕ) (X : Type) where
  /-- Readout selected on the current label sector. -/
  value : RowAction arity X
  /-- Complete searches for the decision and its possible payload reads. -/
  work : ℕ

/-- Payload reconstruction is only invoked at an active factor, once on each axis. -/
def recoveryCharge {I X : Type} {arity : I → ℕ} (G B a : ℕ) (r : RowAction arity X) : ℕ :=
  match r with
  | .inactive => 0
  | @RowAction.active .. => 2 * recoveryVisits G B a

variable [Field F] [Fintype F] [DecidableEq F] (hG : 2 ≤ G)

/-- A visit selects a readout from a legal sector and may have to recover both axes.
The skip branch has no inclusion, interpolation or unused-register comparison. -/
def actionRun (l : p.Labels w) (q : p.ColorRow w c × F × F) :
    Routed (fun i ↦ (p.row i).arity) (p.Payload w) :=
  let r := p.scanAction hG w c l q
  let a := (p.row q.1.val).arity
  ⟨r, p.labelVisits w + (1 + a * roleVisits G B + recoveryCharge G B a r)⟩

/-- Fixed reserve for the port decisions and two payload words, excluding label legality. -/
def actionBudget (k G B : ℕ) : ℕ :=
  1 + k * roleVisits G B + 2 * recoveryVisits G B k

/-- Every factor has the locality of its own retained input occurrence. -/
theorem actionRun_work_le (hk : ∀ i, (p.row i).arity ≤ k) (l : p.Labels w)
    (q : p.ColorRow w c × F × F) :
    (p.actionRun w c hG l q).work ≤ p.labelVisits w + actionBudget k G B := by
  have h := hk q.1.val
  simp only [actionRun, actionBudget]
  refine Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ h) _) ?_) _
  unfold recoveryCharge
  split
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul_left _ (recoveryVisits_mono h)

/-- Complete scan and routing schedule for the singleton color check. The initial term
bills all retained positions, both mask loops and each surviving product record.
A per-sector replay also pays for the separate unconditional rejection test. -/
def colorRun :
    Priced (MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (↥({w} : Finset (Fin N)) → Fin p.dimension)) :=
  let order := p.factorScan w c
  let run := p.actionRun w c hG
  let route := fun l q ↦ (run l q).value
  let table := MatrixTemplate.colorReject (p.colorPayloadBasis w) route (p.badLabels w) order
  let masks := 2 * p.fieldScan.length + (p.fieldScan ×ˢ p.fieldScan).length
  let scan := 6 * (List.finRange m).length + masks + 3 * order.length
  let select := ∑ l : p.Labels w,
    (p.labelVisits w + (order.map fun q ↦ (run l q).work).sum)
  ⟨(table.pullback (p.vertexBasis w)).pullback (singletonBasis w p.dimension), scan + select⟩

-- The two passes in each comparison use the same label sector but arbitrary distinct
-- or coincident retained addresses. No condition on the numerical input reader is used.
private theorem action_eval (l : p.Labels w) (q : p.ColorRow w c × F × F) :
    (p.actionRun w c hG l q).value.template.eval
      (ProjectorAddress.value fun i ↦ (p.row i).reject) =
        p.rowCopyReject hG w c l (q.1.val, q.2) := by
  rw [actionRun, RowAction.eval_template, scanAction_eq, denote_colorRowAction]

/-- In a legal sector the row tests commute. This permits exactly the permutation
between mask order and the physical product, not a change to any readout. -/
theorem eval_colorRun (hp : p.Proper) :
    (p.colorRun w c hG).value.eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      p.colorCheck hG w c := by
  simp only [colorRun, MatrixTemplate.colorReject, MatrixTemplate.eval_pullback]
  rw [MatrixTemplate.eval_controlledReject_perm _ _ _ _ (p.factorScan_perm w c)]
  · simp_rw [action_eval]
    rw [p.controlledReject_colorRows hG w c hp]
    rfl
  · intro l _ i j
    rw [action_eval, action_eval]
    exact p.commute_rowCopyReject hG w c l hp _ _

-- The product order affects the tree but not either scalar bound at a fixed length.
private theorem within_colorRun (hp : p.Proper) :
    (p.colorRun w c hG).value.Within (colorEntryBound G B) := by
  have h := (MatrixTemplate.within_colorReject (p.colorPayloadBasis w)
    (fun l q ↦ (p.actionRun w c hG l q).value) (p.badLabels w) (p.factorScan w c)).pullback
      (p.vertexBasis w)
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le (p.length_factorScan_le w c hp))
  let cost := EntryBound.readout.reject (colorPayloadDimension G B)
  intro x y
  have ht := h (singletonBasis w p.dimension x) (singletonBasis w p.dimension y)
  exact ⟨ht.1.trans (Finset.le_sup (f := fun n ↦ (cost n).width) hm),
    ht.2.trans (Finset.le_sup (f := fun n ↦ (cost n).budget) hm)⟩

private theorem unary_colorRun (hp : p.Proper) :
    ∀ x y, ((p.colorRun w c hG).value.entry x y).unaryCount ≤ checkUnaryBound G B := by
  have h := MatrixTemplate.unaryCount_controlledReject_le (p.colorPayloadBasis w)
    (fun l q ↦ (p.actionRun w c hG l q).value.unaryCount_template_le)
    (p.badLabels w) (p.factorScan w c)
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le (p.length_factorScan_le w c hp))
  have ht := MatrixTemplate.unaryCount_pullback_le h (p.vertexBasis w)
  have hs := MatrixTemplate.unaryCount_pullback_le ht (singletonBasis w p.dimension)
  exact fun x y ↦ (hs x y).trans (Finset.le_sup
    (f := fun n ↦ MatrixTemplate.orderedUnary 3 (colorPayloadDimension G B) n + 1) hm)

-- A complete replay is deliberately allowed even at a node using a single label block.
private theorem sector_le (hp : p.Proper) (hk : ∀ i, (p.row i).arity ≤ k) (l : p.Labels w) :
    ((p.factorScan w c).map fun q ↦ (p.actionRun w c hG l q).work).sum ≤
      B ^ 3 * (p.labelVisits w + actionBudget k G B) := by
  refine (List.sum_le_length_nsmul _ (p.labelVisits w + actionBudget k G B) ?_).trans ?_
  · intro x hx
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact p.actionRun_work_le w c hG hk l q
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (p.length_factorScan_le w c hp)

/-- A bound for the full loop over labels. Slots are counted with their source tags,
but the size of the address alphabet at a site is independent of the source count. -/
def sectorBudget (k G B : ℕ) : ℕ :=
  let labels := (2 * G - 1) * (1 + B + B ^ 2)
  B ^ ((2 * G - 1) * B) * (labels + B ^ 3 * (labels + actionBudget k G B))

private theorem select_le (hp : p.Proper) (hk : ∀ i, (p.row i).arity ≤ k) :
    (∑ l : p.Labels w, (p.labelVisits w +
      ((p.factorScan w c).map fun q ↦ (p.actionRun w c hG l q).work).sum)) ≤
      (N + 1) * sectorBudget k G B := by
  let d := (2 * G - 1) * (1 + B + B ^ 2)
  have hc : Fintype.card (p.Labels w) = B ^ ((2 * G - 1) * B) := by
    rw [Fintype.card_fun, Fintype.card_prod, card_siteSlots _ p.colSum,
      Fintype.card_congr p.index, Fintype.card_fin, Fintype.card_fin]
  refine (Finset.sum_le_card_nsmul _ _ ((N + 1) * (d + B ^ 3 *
    (d + actionBudget k G B))) ?_).trans_eq ?_
  · intro l _
    have hl := (p.labelVisits_le w).trans (Nat.mul_le_mul_right d (Nat.le_succ N))
    rw [Nat.mul_add, Nat.mul_left_comm (N + 1) (B ^ 3), Nat.mul_add (N + 1)]
    exact Nat.add_le_add hl ((p.sector_le w c hG hp hk l).trans (Nat.mul_le_mul_left _
      (Nat.add_le_add hl (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))))
  · rw [Finset.card_univ, smul_eq_mul, hc, Nat.mul_left_comm]
    rfl

/-- Local searches on each symmetry block: extract its offsets, compare labels and
match whole packets including B payload symbols, and form the factorial and product. -/
def orbitVisits (B s : ℕ) : ℕ :=
  6 + 3 * B + s * (4 + s * (B + 4))

omit [Field F] in
/-- One symmetry entry loops over the source-role blocks, never over global assignments.
Even a source with no packet on these sites is charged for its scan. -/
def symmetryRun (S : Finset (Fin N)) :
    Priced (MatrixTemplate (RowAddress fun i ↦ (p.row i).arity) (↥S → Fin p.dimension)) :=
  ⟨p.symmetryTemplate S, 1 + ∑ x : Fin N,
    (2 * G - 1) * orbitVisits B (Fintype.card (p.SlotsOn S x))⟩

omit [Field F] in
private theorem symmetryRun_le (S : Finset (Fin N)) :
    (p.symmetryRun S).work ≤ 1 + N * ((2 * G - 1) * orbitVisits B B) := by
  apply Nat.add_le_add_left
  refine (Finset.sum_le_card_nsmul _ _ ((2 * G - 1) * orbitVisits B B) ?_).trans_eq ?_
  · intro x _
    have h := (Fintype.card_subtype_le (fun s : CloudSlots p.count x ↦ s.1 ∈ S)).trans_eq
      (card_cloudSlots p.count p.rowSum x)
    unfold orbitVisits
    gcongr
  · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable {Q : Matrix (Fin N) (Fin N) ℝ} (r : PacketRow Q (g + 1))

/-- The vertex successor tags use the scan. The zero tag and both pair shapes
compile the rational orbit formula, with one endpoint for a loop. -/
def checkRun :
    Priced (MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (↥(rowSites r) → Fin p.dimension)) :=
  match r with
  | .inl (v, b) =>
    Fin.cases (motive := fun _ ↦ Priced (MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (↥({v} : Finset (Fin N)) → Fin p.dimension)))
      (p.symmetryRun {v}) (fun a ↦ p.colorRun v a hG) b
  | .inr a => p.symmetryRun {a.1.1, a.1.2}

/-- The scanned check denotes the same projector as the sampled physical row. -/
theorem eval_checkRun (hp : p.Proper) :
    (p.checkRun hG r).value.eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      (p.localCheck hG hp r).val := by
  rcases r with ⟨v, b⟩ | a
  · cases b using Fin.cases with
    | zero => exact p.eval_symmetryTemplate {v} _
    | succ c => exact p.eval_colorRun v c hG hp
  · exact p.eval_symmetryTemplate {a.1.1, a.1.2} _

/-- Correctness concerns the original projectors, but the syntax bound is independent
of what values will later be substituted at the named addresses. -/
theorem within_checkRun (hp : p.Proper) :
    (p.checkRun hG r).value.Within (checkEntryBound G B) := by
  rcases r with ⟨v, b⟩ | a
  · cases b using Fin.cases with
    | zero => exact p.within_checkTemplate hG hp (Q := Q) (.inl (v, 0))
    | succ c =>
      intro x y
      have h := p.within_colorRun v c hG hp x y
      exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _)⟩
  · exact p.within_checkTemplate hG hp (.inr a)

/-- Reordering cannot increase the maximum sign count over the allowed lengths. -/
theorem unaryCount_checkRun_le (hp : p.Proper) :
    ∀ x y, ((p.checkRun hG r).value.entry x y).unaryCount ≤ checkUnaryBound G B := by
  rcases r with ⟨v, b⟩ | a
  · cases b using Fin.cases with
    | zero => exact fun _ _ ↦ Nat.zero_le _
    | succ c => exact p.unary_colorRun v c hG hp
  · exact fun _ _ ↦ Nat.zero_le _

/-- Fixed overhead for both tag families, including the mask loops and list writes. -/
def selectorBudget (k G B : ℕ) : ℕ :=
  2 * B + B * B + 3 * B ^ 3 + sectorBudget k G B + (1 + (2 * G - 1) * orbitVisits B B)

/-- Dynamic selector price. The global list is scanned before any local product, not
included in the exponent governing contraction of the retained pass matrices. -/
theorem checkRun_work_le (hp : p.Proper) (hk : ∀ i, (p.row i).arity ≤ k) :
    (p.checkRun hG r).work ≤ 6 * m + (N + 1) * selectorBudget k G B := by
  have hs : ∀ S, (p.symmetryRun S).work ≤ 6 * m + (N + 1) * selectorBudget k G B := by
    intro S
    refine (p.symmetryRun_le S).trans ?_
    unfold selectorBudget
    rw [Nat.mul_add, Nat.succ_mul N (1 + _), Nat.mul_add N 1]
    omega
  rcases r with ⟨v, b⟩ | a
  · cases b using Fin.cases with
    | zero => exact hs _
    | succ c =>
      change (p.colorRun v c hG).work ≤ _
      simp only [colorRun, fieldScan, List.length_product, List.length_map, List.length_finRange]
      have h := p.select_le v c hG hp hk
      have ho := p.length_factorScan_le v c hp
      unfold selectorBudget
      rw [Nat.mul_add, Nat.mul_add (N + 1) (2 * B + B * B + _)]
      have := Nat.le_mul_of_pos_left (2 * B + B * B + 3 * B ^ 3)
        (show 0 < N + 1 from Nat.succ_pos N)
      omega
  · exact hs _

end SpectralSoundness.Physical.Plan

end
