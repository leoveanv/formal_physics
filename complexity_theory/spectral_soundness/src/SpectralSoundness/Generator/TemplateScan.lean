/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.GraphCosts
public import SpectralSoundness.Physical.Unary
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup

/-!
# Deterministic local factors from the graph tables

The retained occurrence number is an address, not a row value. Scan these numbers in
order. A color and a positive first-port cell suffice for the prefilter; every surviving
number is paired with all ordered pairs of field indices. This order has no dependence on
the enumeration chosen for a finset by the mathematical specification.

* `cachedPlan` uses the ordered port lists and the graph run's colors and integer slots.
  `listedCheck` decodes one of the emitted tags without sorting the real walk support.
* `Plan.factorScan_perm` identifies the result up to permutation, and
  `Plan.length_factorScan_le` bounds all subsequent products by B³ factors.
* `scanRecovery` searches coefficient words by finite evaluation. Only a fixed field and
  the received symbols are needed; interpolation is used in the proof, not as an oracle.
* `Plan.scanAction_eq` identifies the finite selector with the physical readout.
-/

@[expose] public section

namespace SpectralSoundness

open Input Schedule Physical Walk Reduction Packets

namespace Generator

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- Read a retained port at its derived position in the materialized support table. -/
def cachedPort (a : Fin (nonemptyIndices H).length) (b : Fin (logicalRow H a).arity) :
    Fin (activeSide H ^ 2) :=
  let i := (nonemptyIndices H).get a
  (supportTable H).rows[i.val][b.val]'(by
    rw [supportTable_row, List.length_ofFn]
    exact b.isLt)

/-- The cache keeps the order of the operands, not only their set of wires. -/
theorem cachedPort_eq (a : Fin (nonemptyIndices H).length) :
    cachedPort H a = (logicalRow H a).ports := by
  funext b
  simp only [cachedPort, supportTable_row, List.getElem_ofFn]
  rfl

/-- Slot multiplicities are natural table reads, including at the padded sources. -/
theorem cached_count_eq :
    (graphRun H j).prices.counts.slots.matrix = slotCount H j := by
  rw [graphRun_prices]
  exact funext fun x ↦ funext (walkTables_slots H j x)

/-- Present the caches through the plan interface. Reject matrices are ghost data:
the selector only refers to the occurrence, never to the values of its entries. -/
noncomputable def cachedPlan :
    Plan (activeSide H ^ 2) (2 ^ j) (fieldSize k Δ j) (Δ + 1) (alphabet k Δ j)
      (Fin (nonemptyIndices H).length) :=
  let r := graphRun H j
  { plan H j with
    count := r.prices.counts.slots.matrix
    rowSum := by rw [show r.prices.counts.slots.matrix = _ from cached_count_eq H j]
                 exact sum_slotCount H j
    colSum := by rw [show r.prices.counts.slots.matrix = _ from cached_count_eq H j]
                 exact sum_slotCount_column H j
    row := fun a ↦ { logicalRow H a with
      ports := ⟨cachedPort H a, by rw [cachedPort_eq]; exact (logicalRow H a).ports.injective⟩ }
    color := fun a ↦ r.coloring.read ((nonemptyIndices H).get a) }

/-- All data read by the finite selector agree with the physical input plan. -/
theorem cachedPlan_eq : cachedPlan H j = plan H j := by
  simp only [cachedPlan, cached_count_eq, cachedPort_eq, graphRun_colors]
  rfl

/-- The order on the price tape supplies a check for each index of the packet list. -/
theorem length_priceRows :
    (graphRun H j).prices.rows.length = Fintype.card (Check H j) := by
  rw [graphRun_prices, priceTable_rows_eq, List.length_ofFn]

variable (i : Fin (graphRun H j).prices.rows.length)

/-- Look up a single tagged key, retaining the positive-pair certificate in the proof only. -/
def listedKey : PriceKey (activeSide H ^ 2) (Δ + 2) :=
  ((graphRun H j).prices.rows.get i).key

-- Transport the counter while the size of the support and the key map are opaque.
private theorem key_of_list {N J M : ℕ} (f : Fin M → PriceKey N J) (b : PriceKey N J → ℕ)
    {l : List (PriceRow N J)} (h : l = List.ofFn fun a ↦ ⟨f a, b (f a)⟩)
    (e : l.length = M) (a : Fin l.length) : (l.get a).key = f (a.cast e) := by
  rw [List.get_of_eq h, List.get_ofFn]
  rfl

/-- The key at this position identifies exactly the specified physical occurrence. -/
theorem listedKey_eq :
    listedKey H j i = rowKey (walkLaw H j) (Δ + 2)
      (rowIndex (walkLaw H j) (Δ + 2) (i.cast (length_priceRows H j))) := by
  have h := (congrArg PriceTable.rows (graphRun_prices H j)).trans (priceTable_rows_eq H j)
  exact key_of_list (fun a ↦ rowKey (walkLaw H j) (Δ + 2) (rowIndex (walkLaw H j) (Δ + 2) a))
    (priceNumerator (squareCounts H j) (fieldSize k Δ j)) h (length_priceRows H j) i

/-- Decode the stored key. There is no comparison of non-integral matrix entries. -/
def listedCheck : Check H j :=
  match h : ofLex (listedKey H j i) with
  | .inl a => .inl (ofLex a)
  | .inr a => .inr ⟨ofLex a, by
      rw [listedKey_eq] at h
      generalize rowIndex (walkLaw H j) (Δ + 2) _ = r at h
      rcases r with v | p
      · cases h
      · change Sum.inr (toLex p.val) = _ at h
        cases h
        exact p.property⟩

/-- Agreement is positional, not just equality of two sets of supported rows. -/
theorem listedCheck_eq : listedCheck H j i =
    rowIndex (walkLaw H j) (Δ + 2) (i.cast (length_priceRows H j)) := by
  have key := listedKey_eq H j i
  generalize rowIndex (walkLaw H j) (Δ + 2) _ = r at key ⊢
  unfold listedCheck
  split <;> rename_i a ha <;> rw [key] at ha <;> cases r <;> cases ha <;> rfl

end Generator

namespace Physical.Plan

variable {N G B g m : ℕ} {F : Type} (p : Plan N G B g F (Fin m)) (w : Fin N) (c : Fin g)

/-- Inspect every retained occurrence, including those of a different color. -/
def rowScan : List (Fin m) :=
  (List.finRange m).filter fun a ↦ decide (p.color a = c ∧ 0 < p.count (p.firstWire a) w)

/-- This scan keeps all and only the candidates of the physical prefilter. -/
theorem mem_rowScan (a : Fin m) :
    a ∈ p.rowScan w c ↔ p.color a = c ∧ 0 < p.count (p.firstWire a) w := by
  rw [rowScan, List.mem_filter, and_iff_right (List.mem_finRange a), decide_eq_true_eq]

/-- Enumerate masks in numerical order, including zero. -/
def fieldScan : List F := (List.finRange B).map p.index.symm

/-- Use occurrence order, then first mask, then second mask. No sort or deduplication
of equal input rows occurs, nor is there a search over subsets of the row list. -/
def factorScan : List (p.ColorRow w c × F × F) :=
  let rows := (p.rowScan w c).attachWith _ (fun a h ↦ (p.mem_rowScan w c a).mp h)
  let masks := p.fieldScan
  rows ×ˢ (masks ×ˢ masks)

/-- Even when no occurrence remains, the length is exactly the number retained
times the size of the full seed square. -/
theorem length_factorScan :
    (p.factorScan w c).length = (p.rowScan w c).length * B ^ 2 := by
  dsimp only [factorScan, fieldScan]
  rw [List.length_product, List.length_product, List.length_attachWith, List.length_map,
    List.length_finRange, sq]

private theorem mem_fieldScan (a : F) : a ∈ p.fieldScan :=
  List.mem_map.mpr ⟨p.index a, List.mem_finRange _, p.index.symm_apply_apply _⟩

/-- The double loop visits each ordered seed once for each retained candidate. -/
theorem factorScan_perm [Fintype F] :
    (p.factorScan w c).Perm Finset.univ.toList := by
  have hn := (List.nodup_finRange B).map p.index.symm.injective
  have hr : (p.rowScan w c).Nodup := (List.nodup_finRange _).filter _
  refine (List.perm_ext_iff_of_nodup
    ((List.nodup_attachWith.mpr hr).product (hn.product hn)) (Finset.nodup_toList _)).mpr ?_
  rintro ⟨a, x, y⟩
  rw [Finset.mem_toList, iff_true_intro (Finset.mem_univ _)]
  exact iff_true_intro (List.mem_product.mpr ⟨(List.mem_attachWith _ a).mpr
    ((p.mem_rowScan w c a).mpr a.property), List.mem_product.mpr
      ⟨p.mem_fieldScan x, p.mem_fieldScan y⟩⟩)

/-- One color uses at most B first slots and each row has B² seeds. -/
theorem length_factorScan_le (hp : p.Proper) :
    (p.factorScan w c).length ≤ B ^ 3 := by
  let := Fintype.ofEquiv _ p.index.symm
  rw [(p.factorScan_perm w c).length_eq, Finset.length_toList, Finset.card_univ]
  exact p.card_colorRowCopies_le w c hp

end Physical.Plan

namespace Generator

/-- On the graph buffers the only row decisions are the cached color comparison and
a positive natural slot cell at the first derived port. The lookup stays positional. -/
theorem mem_cachedRowScan_iff {Γ : LocalLiteralLanguage} {k Δ n : ℕ}
    (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ) (w : Fin (activeSide H ^ 2))
    (c : Fin (Δ + 1)) (a : Fin (nonemptyIndices H).length) :
    a ∈ (cachedPlan H j).rowScan w c ↔
      (graphRun H j).coloring.read ((nonemptyIndices H).get a) = c ∧
      0 < (graphRun H j).prices.counts.slots.matrix
        (cachedPort H a ⟨0, (logicalRow H a).positive⟩) w :=
  (cachedPlan H j).mem_rowScan w c a

open ShareCode

variable {G : ℕ} {F X : Type} [Field F] [Fintype F] [DecidableEq F]
  (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G) (A : Finset (Fin (2 * G - 1))) (hA : A.card = G)

/-- Full evaluation from a top coefficient and an ordered word of lower coefficients. -/
def evaluateShares (u : F × (Fin (G - 1) → F)) (a : Fin (2 * G - 1)) : F :=
  (∑ i, u.2 i * z a ^ i.val) + u.1 * z a ^ (G - 1)

omit [Fintype F] [DecidableEq F] in
private theorem evaluateShares_eq (u : F × (Fin (G - 1) → F)) :
    evaluateShares z u = shareWord z u.1 u.2 := by
  funext a
  rw [evaluateShares, shareWord, eval_polynomialEquiv,
    Polynomial.eval_eq_sum_degreeLTEquiv ((Polynomial.degreeLTEquiv F _).symm u.2).2]
  simp only [Subtype.coe_eta, LinearEquiv.apply_symm_apply]

include hG hA in
omit [Fintype F] [DecidableEq F] in
/-- Restricting the evaluation word to any threshold set is bijective. -/
theorem restrict_bijective :
    Function.Bijective (fun u ↦ fun a : A ↦ evaluateShares z u a) := by
  have he : (fun u ↦ fun a : A ↦ evaluateShares z u a) = receivedEquiv z hG A hA := by
    funext u
    rw [evaluateShares_eq, receivedEquiv_apply]
  rw [he]
  exact (receivedEquiv z hG A hA).bijective

/-- Enumerate all coefficient words and take the unique match on the selected roles.
This is a finite inverse search, including on payloads that did not come from an encoder. -/
def scanRecovery (y : A → F) : F × (↥Aᶜ → F) :=
  let u := Fintype.bijInv (restrict_bijective z hG A hA) y
  (u.1, fun a ↦ evaluateShares z u a)

/-- Correctness holds on every received word, with the same omitted evaluations. -/
theorem scanRecovery_eq (y : A → F) : scanRecovery z hG A hA y = recovery z hG A hA y := by
  let u := Fintype.bijInv (restrict_bijective z hG A hA) y
  have hy : (fun a : A ↦ shareWord z u.1 u.2 a) = y := by
    rw [← evaluateShares_eq]
    exact Fintype.rightInverse_bijInv (restrict_bijective z hG A hA) y
  exact (congrArg (fun f ↦ (u.1, fun a : ↥Aᶜ ↦ f a.val)) (evaluateShares_eq z u)).trans
    ((recovery_shareWord z hG A hA u.1 u.2).symm.trans (congrArg (recovery z hG A hA) hy))

variable {a : ℕ} (roles : Fin a → Finset (Fin (2 * G - 1))) (hr : ∀ i, (roles i).card = G)
  (ports : (Σ i, ↥(roles i)) ↪ X)

/-- Search independently per port. All unused registers are passed through verbatim. -/
def scanPayload (x : X → F) :
    (Fin a → F) × (∀ i, ↥(roles i)ᶜ → F) × ({i // i ∉ Set.range ports} → F) :=
  let r := fun i ↦ scanRecovery z hG (roles i) (hr i) (fun j ↦ x (ports ⟨i, j⟩))
  (fun i ↦ (r i).1, (fun i ↦ (r i).2), fun j ↦ x j.val)

/-- Pointwise agreement lets the inverse search use the known bijection proof. -/
theorem scanPayload_eq :
    scanPayload z hG roles hr ports = payloadRecovery z hG roles hr ports := by
  funext x
  simp only [scanPayload, scanRecovery_eq]
  rfl

/-- The forward map is enough for compiling an entry. The inverse field of the
equivalence is also a finite search and is not invoked by a template pullback. -/
def scanPermutation [Fintype X] [DecidableEq X] :
    (X → F) ≃ (Fin a → F) × (∀ i, ↥(roles i)ᶜ → F) × ({i // i ∉ Set.range ports} → F) :=
  letI : DecidableEq ({i // i ∉ Set.range ports} → F) := inferInstance
  letI : DecidableEq (∀ i, ↥(roles i)ᶜ → F) := inferInstance
  let h : Function.Bijective (scanPayload z hG roles hr ports) := by
    rw [scanPayload_eq]
    exact (payloadRecovery z hG roles hr ports).bijective
  ⟨_, Fintype.bijInv h, Fintype.leftInverse_bijInv h, Fintype.rightInverse_bijInv h⟩

/-- The permutation field used to generate syntax agrees on the entire payload basis. -/
theorem scanPermutation_eq [Fintype X] [DecidableEq X] :
    scanPermutation z hG roles hr ports = payloadRecovery z hG roles hr ports :=
  Equiv.ext (congrFun (scanPayload_eq z hG roles hr ports))

end Generator

namespace Physical.Plan

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G) (w : Fin N) (c : Fin g)

/-- Legality compares labels inside source-role blocks. Activation filters roles by
affine requests at each port. The matching slots are unique finite searches. -/
def scanAction (l : p.Labels w) (q : p.ColorRow w c × F × F) :
    RowAction (fun i ↦ (p.row i).arity) (p.Payload w) :=
  letI : Fintype (p.Address w) := inferInstance
  letI : DecidableEq (p.Address w) := inferInstance
  if hl : p.Legal w l then
    if ha : p.vertex_active w l hl q.1 q.2 then
      .active q.1.val p.qubit.arrowCongrRight
        (Generator.scanPermutation p.slope hG (p.vertexRoles w l hl q.1 q.2)
          (p.card_vertexRoles w l hl q.1 q.2 ha) (p.vertexAddress w l hl q.1 q.2))
    else .inactive
  else .inactive

/-- The executable selector uses the physical tie rule even when some ports are short. -/
theorem scanAction_eq (l : p.Labels w) (q : p.ColorRow w c × F × F) :
    p.scanAction hG w c l q = p.colorRowAction hG w c l q := by
  simp only [scanAction, colorRowAction, Generator.scanPermutation_eq]

end Physical.Plan

end SpectralSoundness

end
