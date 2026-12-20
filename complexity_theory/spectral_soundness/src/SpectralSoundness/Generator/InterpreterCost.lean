/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.RestoreCost
public import SpectralSoundness.Generator.GraphCosts
public import SpectralSoundness.Generator.Interpret

/-!
# Active geometry from the clocked compiler's output

The reader is given bits, not an instance. Restore the scalar suffix, check the records
by a clocked replay and feed the same canonical data to the port, color and price passes.
A single permutation equality brings all costs back to the original input length.

* `geometryRun` retains the port vector, colors and full price table from a single run.
* `priceTable_supports` identifies every output support in order, loops included.
* `compiled_geometry` links the emitted bits, partial interpretation and scheduled work.

The graph and reader measures count finite scans with bit-weighted operations. Only
the two table compiler invocations have bit-RAM clocks. The positive-word promise
is not a recognizer; no cost for evaluating a local matrix is claimed.
-/

public section

namespace SpectralSoundness.Generator

open Input Schedule

variable {Γ : LocalLiteralLanguage} {k Δ n : ℕ} (H : InputHamiltonianSpec Γ k Δ n) (j : ℕ)

/-- The graph records carry their own dimensions, since a bit reader starts without either. -/
structure Geometry (Δ : ℕ) where
  /-- All occurrences, including scalar zeros. -/
  occurrences : ℕ
  /-- Area of the padded active square. -/
  sites : ℕ
  /-- Cached ordered ports, retaining empty lists and repeated rows. -/
  supports : Vector (List (Fin sites)) occurrences
  /-- Colors read from the completed greedy cache. -/
  colors : Fin occurrences → Fin (Δ + 1)
  /-- The slot and pair counts, integer rows and their shared price grid. -/
  prices : PriceTable sites (Δ + 2)

/-- Retain the port cache used by the graph passes. The accounting projection reads
the same arrays, not the result of a second graph computation. -/
@[expose] def geometryRun : Geometry Δ × ℕ :=
  let T := supportTable H
  let colors := greedyLoop T Δ (palette_nonempty H) H.M
  let A := T.scannedAdjacency (squareIndex H) (degree k Δ)
  let counts := countTables A.matrix (degree k Δ) (2 ^ j)
  let r : GraphRun H.M (activeSide H ^ 2) Δ :=
    ⟨colors, buildPrices counts (Δ + 2) (fieldSize k Δ j), T.operations + A.operations⟩
  let l := (encodeInput H).length
  let work := dictionaryClock k l + (l + r.operations) * graphWordBits H j ^ 2 +
    (r.coloring.payloadBits + r.prices.payloadBits)
  (⟨H.M, activeSide H ^ 2, T.rows, r.coloring.read, r.prices⟩, work)

/-- All geometric data returned by one run, separate from the work annotation. -/
@[expose] def geometry : Geometry Δ := (geometryRun H j).1

/-- The accounting projection is the bit-weighted schedule of the graph generator. -/
theorem geometryRun_work : (geometryRun H j).2 = graphWork H j := rfl

/-- Keeping the ordered ports exposes a cache but changes neither graph pass. -/
theorem geometry_graphRun :
    geometry H j = ⟨H.M, activeSide H ^ 2, (supportTable H).rows,
      (graphRun H j).coloring.read, (graphRun H j).prices⟩ := rfl

/-- All records agree with typed compilation, not merely the counts of supported pairs. -/
theorem geometry_eq :
    geometry H j = ⟨H.M, activeSide H ^ 2, Vector.ofFn (fun i ↦ List.ofFn (walkPlace H i)),
      rowColor H, priceTable H j⟩ := by
  have ports : (supportTable H).rows = Vector.ofFn (fun i ↦ List.ofFn (walkPlace H i)) := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact supportTable_row H ⟨i, hi⟩
  rw [geometry_graphRun, ports, graphRun_colors, graphRun_prices]

/-- The key alone determines support. A repeated endpoint is a single physical site. -/
@[expose] def PriceRow.sites {N J : ℕ} (r : PriceRow N J) : Finset (Fin N) :=
  match ofLex r.key with
  | .inl v => {(ofLex v).1}
  | .inr p => {(ofLex p).1, (ofLex p).2}

/-- The support records in price order are exactly the packet supports in physical order. -/
theorem priceTable_supports :
    (priceTable H j).rows.map PriceRow.sites =
      List.ofFn fun i ↦ Walk.rowSites (Walk.rowIndex (walkLaw H j) (Δ + 2) i) := by
  rw [priceTable_rows_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  cases Walk.rowIndex (walkLaw H j) (Δ + 2) i <;> rfl

/-- Semantic view of the records. Division is only for comparing to the real-valued
ensemble; the reader retains the integer numerators and the common denominator. -/
@[expose] noncomputable def Geometry.records (g : Geometry Δ) :
    List (Finset (Fin g.sites) × ℝ) :=
  g.prices.rows.map fun r ↦ (r.sites, (r.numerator : ℝ) / g.prices.denominator)

-- Keeping the ensemble abstract avoids reducing its large scheduled dimension.
private theorem repeated_records {N q g M t : ℕ} (A : ProjectorEnsemble N q 2 g M)
    (ht : 0 < t) :
    let o := repeatedOutput A ht
    (List.ofFn fun i ↦ (Finset.univ.map (o.checks.layout.wires i), o.checks.weight i)) =
      List.ofFn fun i ↦ (Finset.univ.map (A.layout.wires i), A.weight i) := rfl

-- The two projections are read at the same occurrence. Repetition changes neither.
private theorem package_records
    (P : ∀ r : Check H j, Walk.RowProjector (plan H j).dimension r) :
    let A := package H j P
    (List.ofFn fun i ↦ (Finset.univ.map (A.layout.wires i), A.weight i)) =
      List.ofFn fun i ↦
        let r := Walk.rowIndex (walkLaw H j) (Δ + 2) i
        (Walk.rowSites r, Walk.rowPrice (walkLaw H j) (Δ + 2) r) := by
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  apply congrArg List.ofFn
  funext i
  unfold package
  rw [Walk.map_packetEnsemble_wires, Walk.packetEnsemble_weight]

/-- At each index the stored key and fraction describe the support and price of the
actual repeated check. No real division or physical matrix is part of the scan. -/
theorem geometry_records (hj : 0 < j) :
    (geometry H j).records =
      List.ofFn fun i ↦
        (Finset.univ.map ((packetOutput H hj).checks.layout.wires i),
          (packetOutput H hj).checks.weight i) := by
  have hd : (↑(priceTable H j).denominator : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (priceTable_denominator_pos H j)).ne'
  change ((graphRun H j).prices.rows.map fun r ↦
    (r.sites, (r.numerator : ℝ) / (graphRun H j).prices.denominator)) = _
  refine Eq.trans ?_ (repeated_records (package H j (packetCheck H hj)) (copies_pos k Δ j)).symm
  rw [graphRun_prices, package_records, priceTable_rows_eq, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, cast_priceNumerator, mul_div_cancel_left₀ _ hd]
  cases Walk.rowIndex (walkLaw H j) (Δ + 2) i <;> rfl

/-- Parse and validate an active stream and return the geometry together with the reader
and graph work. The replay clock is the dictionary term already included in `graphWork`.
As in reconstruction, the positive literal promise lives in the partial domain. -/
@[expose] def readGeometry (Γ : LocalLiteralLanguage) (k Δ j : ℕ) (bits : List Bool) :
    Part (Geometry Δ × ℕ) :=
  (Part.ofOption (parseTables bits)).bind fun t ↦
    (t.replay Γ k Δ t.header.n bits).map fun K ↦
      let r := geometryRun K j
      (r.1, t.restoreScanWork k Δ (inputRows K) + r.2)

/-- The reader uses the partial reconstruction of the active branch of `interpret`.
It rejects the scalar tags and needs no oracle for a preimage. -/
theorem readGeometry_encode (Γ : LocalLiteralLanguage) (k Δ j : ℕ) (t : InputTables) :
    readGeometry Γ k Δ j t.encode =
      (t.reconstruct Γ k Δ t.header.n).map fun K ↦
        (geometry K j, t.restoreScanWork k Δ (inputRows K) + graphWork K j) := by
  rw [readGeometry, parseTables_encode, Part.ofOption, Part.bind_some, replay_eq_reconstruct]
  rfl

/-- Reading the emitted table alone produces the same graph as compiling the canonical
instance, with all checks in their prescribed order and all restored ports present. -/
theorem readGeometry_active (active : (inputTables H).header.tag = .active) :
    let t := inputTables H
    let K := canonicalInput H
    readGeometry Γ k Δ j t.encode =
      Part.some (geometry K j, t.restoreScanWork k Δ (inputRows K) + graphWork K j) := by
  have read : (inputTables H).reconstruct Γ k Δ (inputTables H).header.n =
      Part.some (canonicalInput H) := reconstruct_inputTables H active
  dsimp only
  rw [readGeometry_encode, read]
  rfl

/-- Start with the original bits. Both passes of the first clocked compiler are paid
before processing the emitted description. No occurrence count is supplied separately. -/
@[expose] def compileGeometry (Γ : LocalLiteralLanguage) (k Δ j : ℕ) (bits : List Bool) :
    Part (Geometry Δ × ℕ) :=
  let fuel := dictionaryClock k bits.length
  (Part.ofOption (runBitRam (tableCompiler k).prog bits fuel)).bind fun out ↦
    (readGeometry Γ k Δ j out).map fun result ↦ (result.1, fuel + result.2)

/-- Sorting and reindexing after restoration reproduce the entire emitted tape.
A second invocation suffices with the same fuel bound and the same sorter. -/
theorem tableCompiler_output_canonicalInput :
    runBitRam (tableCompiler k).prog (encodeInput (canonicalInput H))
      (dictionaryClock k (encodeInput H).length) = some (inputTables H).encode := by
  have run := tableCompiler_output (canonicalInput H)
  dsimp only at run
  rw [inputTables_canonicalInput, encodeInput_canonicalInput_length] at run
  exact run

/-- Even the cost annotation is unchanged if the compiler starts on the canonical tape. -/
theorem compileGeometry_canonicalInput :
    compileGeometry Γ k Δ j (encodeInput (canonicalInput H)) =
      compileGeometry Γ k Δ j (encodeInput H) := by
  have run : runBitRam (tableCompiler k).prog (encodeInput H)
      (dictionaryClock k (encodeInput H).length) = some (inputTables H).encode :=
    tableCompiler_output H
  simp only [compileGeometry, encodeInput_canonicalInput_length,
    tableCompiler_output_canonicalInput, run]

/-- Total schedule on a successful active read. The first clock is for the original
tape; the clock inside the graph term recompiles the restored occurrence list. -/
@[expose] def interpreterWork : ℕ :=
  let K := canonicalInput H
  dictionaryClock k (encodeInput H).length +
    ((inputTables H).restoreScanWork k Δ (inputRows K) + graphWork K j)

/-- The graph schedule on the restored instance is polynomial in the original tape.
In particular its dictionary clock pays for sorting and reindexing after restoration. -/
theorem graphWork_canonicalInput_le :
    graphWork (canonicalInput H) j ≤ (graphPolynomial k Δ j).eval (encodeInput H).length := by
  have h := graphWork_le (canonicalInput H) j
  rwa [encodeInput_canonicalInput_length] at h

/-- One polynomial for the producer, readback, validation and graph passes, independent
of the language, occurrence count and numerical ambient size. -/
@[expose] noncomputable def interpreterPolynomial (k Δ j : ℕ) : Polynomial ℕ :=
  dictionaryPolynomial k + (restoreScanPolynomial k Δ + graphPolynomial k Δ j)

/-- The tape paying for the complete schedule includes every omitted scalar occurrence. -/
theorem interpreterWork_le :
    interpreterWork H j ≤ (interpreterPolynomial k Δ j).eval (encodeInput H).length := by
  rw [interpreterPolynomial, Polynomial.eval_add, Polynomial.eval_add, dictionaryPolynomial_eval]
  exact Nat.add_le_add_left
    (Nat.add_le_add (restoreScanWork_le H) (graphWork_canonicalInput_le H j)) _

/-- Executing from the actual tape gives exactly the canonical geometry and its measured
schedule. The tag is the only branch assumption, even when the scalar suffix is long. -/
theorem compileGeometry_encodeInput (active : (inputTables H).header.tag = .active) :
    compileGeometry Γ k Δ j (encodeInput H) =
      Part.some (geometry (canonicalInput H) j, interpreterWork H j) := by
  have run : runBitRam (tableCompiler k).prog (encodeInput H)
      (dictionaryClock k (encodeInput H).length) = some (inputTables H).encode :=
    tableCompiler_output H
  simp only [compileGeometry, run, Part.ofOption, Part.bind_some, readGeometry_active H j active]
  rfl

/-- The active output and the charged graph interpreter use the same decoded instance.
Every support and price agrees in order. Work bounds the schedule on promised inputs,
not the time to evaluate matrix entries or a bit-RAM execution of the whole graph. -/
theorem compiled_geometry (hj : 0 < j) (active : (inputTables H).header.tag = .active) :
    let x := encodeInput H
    let t := inputTables H
    let K := canonicalInput H
    let o := packetOutput K hj
    runBitRam (tableCompiler k).prog x (dictionaryClock k x.length) = some t.encode ∧
      parseTables t.encode = some t ∧
      traceFields t.fields.length t.encode = some ⟨t.fields, [], fieldVisits t.fields⟩ ∧
      t.header.M ≤ x.length ∧
      t.restoreRows n = some (inputRows K) ∧ t.reconstruct Γ k Δ n = Part.some K ∧
      runBitRam (tableCompiler k).prog (encodeInput K) (dictionaryClock k x.length) =
        some t.encode ∧
      interpret Γ k Δ hj t = Part.some o ∧
      compileGeometry Γ k Δ j x = Part.some (geometry K j, interpreterWork H j) ∧
      (geometry K j).records =
        (List.ofFn fun i ↦ (Finset.univ.map (o.checks.layout.wires i), o.checks.weight i)) ∧
      interpreterWork H j ≤ (interpreterPolynomial k Δ j).eval x.length := by
  refine ⟨tableCompiler_output H, (traceFields_encode _).1, (traceFields_encode _).2,
    (restore_count_le H).1, restoreRows_eq_inputRows_canonicalInput H active,
    reconstruct_inputTables H active, tableCompiler_output_canonicalInput H, ?_,
    compileGeometry_encodeInput H j active, geometry_records _ _ hj, interpreterWork_le H j⟩
  obtain ⟨clear, pos⟩ := (inputTables_tag_active_iff H).mp active
  rw [interpret_inputTables, generated, clear, ite_eq_right (by decide : false ≠ true),
    ite_eq_right pos.ne']

end SpectralSoundness.Generator

end
