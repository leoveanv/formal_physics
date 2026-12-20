/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.TemplateCost
public import SpectralSoundness.Generator.Canonical
public import SpectralSoundness.Physical.Evaluation
import SpectralSoundness.Generator.RestoreCost
import Mathlib.Tactic.GCongr

/-!
# Deterministic dense template selection on the retained input

The two counters of `emitDense` materialize expression trees, not their complex values.
The charge counts the actual tree nodes with multiplicities, even when two subtrees
would read the same literal. Every node may replay the whole routing scan. An additional
linear factor allows sequential position and slot lookups, and a quadratic word charge
follows the graph work convention. This is a typed finite schedule, not a bit-RAM clock.

* `Plan.emitCheck` numbers the ports and constructs all copies of the selected check.
* `symbolicRun` reads the graph tables and price key. `eval_symbolicRun` identifies the
  actual listed projector, while the width and sign bounds allow the existing guarded
  evaluator to be used on this particular order of factors.
* `symbolicWork_le` includes the graph passes. `canonical_symbolicWork_le` uses the
  original input tape length even for the reordered instance in the active branch.

Literal evaluation, arithmetic on substituted entries and execution of a physical
measurement are not charged here. Field operations are on the fixed scheduled alphabet.
-/

@[expose] public section

namespace SpectralSoundness

open Reduction Walk Physical Input Schedule

namespace Generator

variable {α : Type} {q a : ℕ} (T : MatrixTemplate α (Fin a → Fin q)) (rate : ℕ)

/-- Two nested counters emit one tree per matrix cell. A unit covers a cell write,
and each constructor visit carries a reserve for redoing its addressing decisions. -/
def emitDense : Priced (MatrixTemplate α (Fin a → Fin q)) :=
  let e : (Fin a → Fin q) ≃ Fin (q ^ a) := finFunctionFinEquiv
  let rows := Vector.ofFn fun x ↦ Vector.ofFn fun y ↦ T.entry (e.symm x) (e.symm y)
  let entry := fun x y ↦ rows[(e x).val][(e y).val]
  ⟨⟨entry⟩, rate + ∑ x : Fin (q ^ a), ∑ y : Fin (q ^ a),
    (1 + rows[x.val][y.val].nodes) * (rate + 1)⟩

/-- Vector lookup at the mixed-radix position returns the same syntax, not just
a semantically equivalent matrix coefficient. -/
theorem emitDense_value : (emitDense T rate).value = T := by
  cases T
  simp only [emitDense, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

/-- Every negation and conjugation must be budgeted separately from the width factor.
The estimate includes both occurrences of a repeated subtree. -/
theorem emitDense_work_le {u d : ℕ} {bound : EntryBound} (hb : T.Within bound)
    (hu : ∀ x y, (T.entry x y).unaryCount ≤ u) (hd : q ^ a ≤ d) :
    (emitDense T rate).work ≤
      rate + d * (d * ((1 + (u + 2 * bound.width + 1)) * (rate + 1))) := by
  have hn : ∀ x y, (T.entry x y).nodes ≤ u + 2 * bound.width + 1 := by
    intro x y
    exact (T.entry x y).nodes_le.2.trans (Nat.add_le_add_right
      (Nat.add_le_add (hu x y) (Nat.mul_le_mul_left _ (hb x y).1)) 1)
  simp only [emitDense, Vector.getElem_ofFn, Fin.eta]
  refine Nat.add_le_add_left ?_ _
  calc
    _ ≤ ∑ _x : Fin (q ^ a), ∑ _y : Fin (q ^ a),
        (1 + (u + 2 * bound.width + 1)) * (rate + 1) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (hn _ _) _)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, smul_eq_mul]
      gcongr

end Generator

namespace Physical.Plan

variable {N G B g m : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
  (p : Plan N G B g F (Fin m)) (hG : 2 ≤ G) {Q : Matrix (Fin N) (Fin N) ℝ}
  (r : PacketRow Q (g + 1)) (t : ℕ)

/-- Fixed local coordinate reserve per syntax node. It covers both axes, at most
two sites, all copy and role coordinates, and the label and payload digits per slot. -/
def coordinateVisits (G B t : ℕ) : ℕ :=
  4 * (t + 1) * (2 * G + 1) * (B + 1) * (B + 2)

/-- Materialize the template on the actual ordered ports after aligned repetition.
The selector is per block; the emitted tree contains every required copy. -/
def emitCheck :
    Priced (MatrixTemplate (RowAddress fun i ↦ (p.row i).arity)
      (Fin (rowSites r).card → Fin (p.dimension ^ t))) :=
  let run := p.checkRun hG r
  let basis := ((rowSites r).orderIsoOfFin rfl).toEquiv.arrowCongr (Equiv.refl (Fin p.dimension))
  Generator.emitDense ((run.value.pullback basis).repeated t)
    (run.work + coordinateVisits G B t)

/-- Neither the emitted trees nor their charges can inspect the matrix data carried
by the plan interface. Changing every projector, with its arity fixed, changes nothing. -/
theorem emitCheck_reject_irrel
    (P : ∀ i, {M : QuditOperator 2 (Fin (p.row i).arity) // IsOrthogonalProjector M}) :
    let other := { p with row := fun i ↦ { p.row i with reject := P i } }
    other.emitCheck hG r t = p.emitCheck hG r t := by
  rcases r with ⟨v, b⟩ | a
  · cases b using Fin.cases <;> rfl
  · rfl

/-- The reordering of the one-block product is valid before aligning copies, so
the emitted template denotes the identical port-ordered repeated reject. -/
theorem eval_emitCheck (hp : p.Proper) :
    (p.emitCheck hG r t).value.eval (ProjectorAddress.value fun i ↦ (p.row i).reject) =
      Repetition.repeated t (portProjector r (p.localCheck hG hp r)).val := by
  rw [emitCheck, Generator.emitDense_value, MatrixTemplate.eval_repeated,
    MatrixTemplate.eval_pullback, p.eval_checkRun hG r hp]
  rfl

/-- The uniform entry error and width estimates survive deterministic emission. -/
theorem within_emitCheck (hp : p.Proper) :
    (p.emitCheck hG r t).value.Within ((checkEntryBound G B).repeated t) := by
  rw [emitCheck, Generator.emitDense_value]
  exact ((p.within_checkRun hG r hp).pullback _).repeated t

/-- The selected order uses the same sign-count bound as the original local check. -/
theorem unaryCount_emitCheck_le (hp : p.Proper) :
    ∀ x y, ((p.emitCheck hG r t).value.entry x y).unaryCount ≤
      t * (checkUnaryBound G B + 1) + 1 := by
  rw [emitCheck, Generator.emitDense_value]
  exact MatrixTemplate.unaryCount_repeated_le
    (MatrixTemplate.unaryCount_pullback_le (p.unaryCount_checkRun_le hG r hp) _) t

/-- Use the true dependent port count in the algorithm, and a common dimension cap
only in the bound. The factor involving the number of copies counts syntax, not reads. -/
theorem emitCheck_work_le {d : ℕ} (hp : p.Proper) (hd : (p.dimension ^ t) ^ (rowSites r).card ≤ d) :
    let rate := (p.checkRun hG r).work + coordinateVisits G B t
    let signs := t * (checkUnaryBound G B + 1) + 1
    let width := ((checkEntryBound G B).repeated t).width
    (p.emitCheck hG r t).work ≤
      rate + d * (d * ((1 + (signs + 2 * width + 1)) * (rate + 1))) := by
  have hb := p.within_emitCheck hG r t hp
  have hu := p.unaryCount_emitCheck_le hG r t hp
  rw [emitCheck, Generator.emitDense_value] at hb hu
  exact Generator.emitDense_work_le _ _ hb hu hd

/-- The cached data and the indexed plan can have propositionally equal port types.
Transport changes no bytes, only the dependent type of a stored entry. -/
def emitAs {p' : Plan N G B g F (Fin m)} {r' : PacketRow Q (g + 1)}
    (he : p = p') (hr : r = r') :
    Priced (MatrixTemplate (RowAddress fun i ↦ (p'.row i).arity)
      (Fin (rowSites r').card → Fin (p'.dimension ^ t))) :=
  letI := p.index.decidableEq
  he ▸ hr ▸ p.emitCheck hG r t

/-- Expose the equalities for correctness proofs without computing cardinalities. -/
theorem emitAs_eq {p' : Plan N G B g F (Fin m)} {r' : PacketRow Q (g + 1)}
    (he : p = p') (hr : r = r') : p.emitAs hG r t he hr = p'.emitCheck hG r' t := by
  subst p' r'
  have h : p.index.decidableEq = (inferInstance : DecidableEq F) := Subsingleton.elim _ _
  exact congrArg (fun d : DecidableEq F ↦ @emitCheck N G B g m F _ _ d p hG Q r t) h

end Physical.Plan

namespace Generator

open Polynomial

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)
  (hj : 0 < j) (i : Fin (packetOutput H hj).count)

/-- Convert the specification index once. The result is a counter on the stored rows. -/
theorem listedAt_eq (a : Fin (Fintype.card (Check H j))) :
    listedCheck H j (a.cast (length_priceRows H j).symm) =
      rowIndex (walkLaw H j) (Δ + 2) a := by
  rw [listedCheck_eq, Fin.cast_cast, Fin.cast_refl, id_eq]

/-- Select the check at the table counter, before substituting the packaged
ensemble's dependent output dimension and port count. -/
noncomputable def indexedRun (a : Fin (Fintype.card (Check H j))) :=
  open Classical in (plan H j).emitCheck (gain_ge_two hj)
    (rowIndex (walkLaw H j) (Δ + 2) a) (copies k Δ j)

/-- Reading the cached ports, counts, colors and the ordered price key gives exactly
the displayed syntax and work. No comparison of complex or real entries is needed. -/
theorem indexedRun_cached (a : Fin (Fintype.card (Check H j))) :
    indexedRun H hj a = (cachedPlan H j).emitAs (gain_ge_two hj)
      (listedCheck H j (Fin.cast (length_priceRows H j).symm a)) (copies k Δ j)
      (cachedPlan_eq H j) (listedAt_eq H a) := by
  classical
  exact ((cachedPlan H j).emitAs_eq (gain_ge_two hj)
    (listedCheck H j (Fin.cast (length_priceRows H j).symm a)) (copies k Δ j)
    (cachedPlan_eq H j) (listedAt_eq H a)).symm

/-- Deterministic expression trees at a specified output index. This presentation
uses the semantic input plan for its dependent types. The cache identity above
substitutes the scanned plan, mask comparisons and integer row lookup. -/
noncomputable def symbolicRun :
    Priced (MatrixTemplate (RowAddress fun a ↦ ((plan H j).row a).arity)
      (Fin ((packetOutput H hj).checks.arity i).val → Fin (packetOutput H hj).dim)) := by
  dsimp only [packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i ⊢
  exact indexedRun H hj i

/-- The scan denotes the exact projector at position i. Reordering the factors
can change the expression tree, so the accuracy proof uses the scanned tree. -/
theorem eval_symbolicRun :
    (symbolicRun H hj i).value.eval (ProjectorAddress.value fun a ↦ ((plan H j).row a).reject) =
      ((packetOutput H hj).checks.term i).val := by
  classical
  dsimp only [id, symbolicRun, indexedRun, packetOutput, amplify, repeatedOutput,
    Repetition.repeatedEnsemble, package, packetEnsemble, packetCheck] at i ⊢
  with_reducible
    exact (plan H j).eval_emitCheck (gain_ge_two hj)
      (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j) (plan_proper H j)

/-- Input guard and width for the actual emitted trees, not for a permuted substitute. -/
theorem within_symbolicRun :
    (symbolicRun H hj i).value.Within (packetEntryBound k Δ j) := by
  classical
  dsimp only [symbolicRun, packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i ⊢
  exact (plan H j).within_emitCheck (gain_ge_two hj)
    (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j) (plan_proper H j)

/-- Together with the width bound this suffices for the separate arithmetic evaluator. -/
theorem unaryCount_symbolicRun_le :
    ∀ x y, ((symbolicRun H hj i).value.entry x y).unaryCount ≤ packetUnaryBound k Δ j := by
  classical
  dsimp only [symbolicRun, packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i ⊢
  exact (plan H j).unaryCount_emitCheck_le (gain_ge_two hj)
    (rowIndex (walkLaw H j) (Δ + 2) i) (copies k Δ j) (plan_proper H j)

/-- Local construction alone: a full scan rate is charged on every emitted node.
The actual repeated tree size uses the sign bound as well as the width bound. -/
noncomputable def syntaxPolynomial (k Δ j : ℕ) : ℕ[X] :=
  let G := 2 ^ j
  let B := fieldSize k Δ j
  let rate := 6 * X + (4 * X + 1) * C (Plan.selectorBudget k G B) +
    C (Plan.coordinateVisits G B (copies k Δ j))
  let d := C ((2 ^ dataWidth k Δ j) ^ 2)
  let nodes := 1 + (packetUnaryBound k Δ j + 2 * (packetEntryBound k Δ j).width + 1)
  rate + d * (d * (C nodes * (rate + 1)))

-- Use the locality promised by the typed input at the retained position, not a bound
-- on the total number of wires mentioned by the full tape.
private theorem plan_arity_le (a : Fin (nonemptyIndices H).length) :
    ((plan H j).row a).arity ≤ k :=
  Nat.le_of_lt_succ (H.arity ((nonemptyIndices H).get a)).isLt

/-- All choices and constructor writes, prior to the graph and word charges. -/
theorem symbolicRun_work_le :
    (symbolicRun H hj i).work ≤ (syntaxPolynomial k Δ j).eval (encodeInput H).length := by
  classical
  have hd := card_localTemplate_basis_le H hj i
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hd
  dsimp only [symbolicRun, packetOutput, amplify, repeatedOutput, Repetition.repeatedEnsemble,
    package, packetEnsemble] at i hd ⊢
  let r := rowIndex (walkLaw H j) (Δ + 2) i
  have hw := (plan H j).checkRun_work_le (gain_ge_two hj) r (plan_proper H j)
    (plan_arity_le H)
  have hm := (nonemptyIndices_le_M H).trans (occurrences_le_length H)
  have hs := siteCount_le_four_length H
  have hr : ((plan H j).checkRun (gain_ge_two hj) r).work ≤
      6 * (encodeInput H).length + (4 * (encodeInput H).length + 1) *
        Plan.selectorBudget k (2 ^ j) (fieldSize k Δ j) := by
    refine hw.trans ?_
    gcongr
  refine ((plan H j).emitCheck_work_le (gain_ge_two hj) r (copies k Δ j)
    (plan_proper H j) hd).trans ?_
  simp only [syntaxPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_one, eval_ofNat,
    packetUnaryBound, packetEntryBound]
  gcongr

/-- Fixed width reserve for site counters, signed orbit leaves, role and copy masks.
The variable part for graph and original occurrence addresses is charged separately. -/
def symbolicFixedBits (k Δ j : ℕ) : ℕ :=
  let B := fieldSize k Δ j
  4 * dataWidth k Δ j + (2 * B * (2 * 2 ^ j - 1)).factorial.size +
    (copies k Δ j).size + (Plan.selectorBudget k (2 ^ j) B).size + 1

/-- Work for one requested matrix, starting from the typed input. The second graph
allowance permits rebuilding the ordered port cache. The key lookup scans the price
list; each local visit may traverse a retained prefix, a port list and a slot column.
As in the graph phase, the square of a word width weights these operations. -/
noncomputable def symbolicWork : ℕ :=
  let run := symbolicRun H hj i
  let width := graphWordBits H j + symbolicFixedBits k Δ j
  let lookup := H.M + k + activeSide H ^ 2 + 1
  2 * graphWork H j + ((graphRun H j).prices.rows.length + (run.work + 1) * lookup) * width ^ 2

/-- Natural polynomial in tape length alone, with no numerical precision parameter.
It concerns the selection and construction of trees, not a run of the evaluator. -/
noncomputable def symbolicPolynomial (k Δ j : ℕ) : ℕ[X] :=
  let sites : ℕ[X] := 4 * X
  let width := C (graphFixedBits k Δ j) + X + 2 * sites + C (symbolicFixedBits k Δ j)
  let rows := sites * C (Δ + 2) + sites ^ 2
  let lookup := X + C k + sites + 1
  2 * graphPolynomial k Δ j + (rows + (syntaxPolynomial k Δ j + 1) * lookup) * width ^ 2

/-- The scan, activation, permutation searches and actual dense tree constructor all
fit one bound, including on an input with many idle wires or repeated occurrences. -/
theorem symbolicWork_le :
    symbolicWork H hj i ≤ (symbolicPolynomial k Δ j).eval (encodeInput H).length := by
  have hg := graphWork_le H j
  have hw := graphWordBits_le H j
  have h := symbolicRun_work_le H hj i
  have hm := occurrences_le_length H
  have hs := siteCount_le_four_length H
  have hr : (graphRun H j).prices.rows.length ≤
      4 * (encodeInput H).length * (Δ + 2) + (4 * (encodeInput H).length) ^ 2 := by
    rw [graphRun_prices, priceTable]
    refine (length_buildPrices_rows_le _ _ _).trans ?_
    gcongr
  simp only [symbolicWork, symbolicPolynomial, eval_add, eval_mul, eval_pow, eval_C, eval_X,
    eval_one, eval_ofNat]
  gcongr

/-- Apply the schedule to the canonical active-branch input of the compact interpreter.
The polynomial uses the length of the source tape before scalar positions were moved. -/
theorem canonical_symbolicWork_le (a : Fin (packetOutput (canonicalInput H) hj).count) :
    symbolicWork (canonicalInput H) hj a ≤
      (symbolicPolynomial k Δ j).eval (encodeInput H).length := by
  simpa only [encodeInput_canonicalInput_length] using symbolicWork_le (canonicalInput H) hj a

end Generator

end SpectralSoundness

end
