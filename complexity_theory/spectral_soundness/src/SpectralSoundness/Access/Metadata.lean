/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active

/-!
# Static metadata for the active packet ensemble

The active branch of numerical access needs the shape, ordered physical ports and
exact prices before invoking a literal reader. The compact tape supplies the square
side and integer prices through two uniform computations. The site dimension is
fixed by the schedule, and the number of checks is the length of the price series.

* `print_prices` scans each serialized record once for the payload, keeping loops
  as unary occurrences and ignoring the local index of a vertex as a port.
* `package_payload` recovers the actual port lists from strict order and support.
  The integer grid gives the weights of these same occurrences.
* `active_metadata` compiles the scan and identifies its output after repetition,
  which changes the site dimension but not the ports, prices or check order.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction Complexity Schedule

-- Erase the varying Fin bounds, not the distinction between local indices and endpoints.
private structure PriceFields where
  pair : Bool
  first : ℕ
  second : ℕ
  units : ℕ

private def fields {N J : ℕ} (r : PriceRow N J) : PriceFields :=
  match ofLex r.key with
  | .inl v => ⟨false, (ofLex v).1.val, (ofLex v).2.val, r.numerator⟩
  | .inr p => ⟨true, (ofLex p).1.val, (ofLex p).2.val, r.numerator⟩

private theorem fields_units {N J : ℕ} (r : PriceRow N J) :
    (fields r).units = r.numerator := by
  unfold fields
  split <;> rfl

private def PriceFields.bits (r : PriceFields) : Bits :=
  pack (r.pair :: pack (tally r.first) (tally r.second)) r.units.bits

private def PriceFields.ports (r : PriceFields) : List ℕ :=
  if r.pair then
    if r.first = r.second then [r.first] else [r.first, r.second]
  else [r.first]

private def PriceFields.display (r : PriceFields) : Bits :=
  encodeFrame gammaEncode r.ports ++ gammaEncode r.units

-- Erasure is only a change of indexing: no conversion of the input bits is needed.
private theorem series_fields {N J : ℕ} (rs : List (PriceRow N J)) :
    series (fun r ↦ pack (keyBits r.key) r.numerator.bits) rs =
      series PriceFields.bits (rs.map fields) := by
  rw [series, series, List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨key, u⟩ _
  obtain ⟨v | p, rfl⟩ := toLex.surjective key <;> rfl

-- A second site is present exactly for a pair with unequal endpoints.
private theorem display_fields : Feasible PriceFields.bits PriceFields.display := by
  have data : Feasible PriceFields.bits (fun r ↦
      pack (r.pair :: pack (tally r.first) (tally r.second)) r.units.bits) :=
    Feasible.id _
  have tag : Feasible PriceFields.bits (fun r ↦ [r.pair]) := data.fst.head
  have xy : Feasible PriceFields.bits (fun r ↦ pack (tally r.first) (tally r.second)) :=
    data.fst.tail
  have one := (Feasible.const PriceFields.bits (gammaEncode 1)).append xy.fst.binary.gamma
  have two := ((Feasible.const PriceFields.bits (gammaEncode 2)).append
    xy.fst.binary.gamma).append xy.snd.binary.gamma
  have check := (xy.fst.tally_eq xy.snd).select one two
  refine ((tag.ite check one).append data.snd.gamma).congr fun r ↦ ?_
  cases hp : r.pair <;> by_cases he : r.first = r.second <;>
    simp [PriceFields.display, PriceFields.ports, encodeFrame, hp, he, List.append_assoc]

private def printed {N J : ℕ} (dim : ℕ) (T : PriceTable N J) : Bits :=
  gammaEncode N ++ gammaEncode dim ++ gammaEncode T.rows.length ++
    gammaEncode T.denominator ++ (T.rows.map fields).flatMap PriceFields.display

-- Both counting and payload traversal use the actual series, never a compressed input count.
private theorem print_prices {I : Type} {x : I → Bits} {N : I → ℕ} {J : ℕ}
    (T : (i : I) → PriceTable (N i) J) (dim : ℕ)
    (hn : Feasible x (fun i ↦ (N i).bits))
    (hp : Feasible x (fun i ↦ priceBits (T i))) :
    Feasible x (fun i ↦ printed dim (T i)) := by
  have data : Feasible x (fun i ↦ pack (T i).denominator.bits
      (series PriceFields.bits ((T i).rows.map fields))) := by
    refine hp.congr fun i ↦ ?_
    rw [priceBits, series_fields]
  have count : Feasible x (fun i ↦ gammaEncode (T i).rows.length) :=
    data.snd.count_list.binary.gamma.congr fun i ↦ by rw [List.length_map]
  have header := ((hn.gamma.append (Feasible.const x (gammaEncode dim))).append count).append
    data.fst.gamma
  refine header.append (data.snd.flat_map_list (f := fun _ ↦ PriceFields.display) ?_)
  exact (Feasible.id _).snd.trans (display_fields.reindex
    fun v : (i : I) × {r // r ∈ (T i).rows.map fields} ↦ v.2.val)

-- The ensemble uses ordered assignments, so equality of supports alone does not suffice.
private theorem sorted_wires {N t : ℕ} (w : Fin t ↪ Fin N) (mono : StrictMono w) :
    List.ofFn (fun a ↦ (w a).val) =
      ((Finset.univ.map w).sort (· ≤ ·)).map Fin.val := by
  have hw : List.ofFn w = (Finset.univ.map w).sort (· ≤ ·) := by
    refine (List.pairwise_ofFn.mpr mono).eq_of_mem_iff
      (Finset.sortedLT_sort _).pairwise ?_
    intro x
    simp only [List.mem_ofFn, Finset.mem_sort, Finset.mem_map, Finset.mem_univ, true_and]
  rw [← hw, List.map_ofFn]
  rfl

-- Sorted pair keys already give the port order; equality removes only the duplicate port.
private theorem fields_ports {N J : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (r : Walk.PacketRow Q J) (u : ℕ) :
    (fields ⟨Walk.rowKey Q J r, u⟩).ports = ((Walk.rowSites r).sort (· ≤ ·)).map Fin.val := by
  cases r with
  | inl v =>
    rw [Walk.rowSites, Finset.sort_singleton]
    rfl
  | inr p =>
    change (if p.1.1.val = p.1.2.val then [p.1.1.val] else [p.1.1.val, p.1.2.val]) = _
    simp only [Walk.rowSites, Fin.val_inj]
    by_cases h : p.1.1 = p.1.2
    · rw [ite_eq_left h, h, Finset.pair_eq_singleton, Finset.sort_singleton]
      rfl
    · have hle : ∀ b ∈ ({p.1.2} : Finset (Fin N)), p.1.1 ≤ b := by
        simpa only [Finset.mem_singleton, forall_eq] using p.2.1
      rw [ite_eq_right h, Finset.sort_insert (· ≤ ·) hle (mt Finset.mem_singleton.mp h),
        Finset.sort_singleton]
      rfl

variable {Γ : LocalLiteralLanguage} {k Δ n j : ℕ} (H : InputHamiltonianSpec Γ k Δ n)

-- Index the integer prices by the semantic checks without converting a real weight.
private noncomputable def priceUnits (j : ℕ) (i : Fin (Fintype.card (Check H j))) : ℕ :=
  priceNumerator (squareCounts H j) (fieldSize k Δ j)
    (Walk.rowKey (walkLaw H j) (Δ + 2) (Walk.rowIndex (walkLaw H j) (Δ + 2) i))

private theorem package_weight (j : ℕ)
    (P : ∀ r : Check H j, Walk.RowProjector (plan H j).dimension r)
    (i : Fin (Fintype.card (Check H j))) :
    (package H j P).weight i = (priceUnits H j i : ℝ) / (priceTable H j).denominator := by
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  have hd : (↑(priceTable H j).denominator : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (priceTable_denominator_pos H j)).ne'
  unfold package priceUnits
  rw [Walk.packetEnsemble_weight, cast_priceNumerator, mul_div_cancel_left₀ _ hd]

-- The price enumeration and the layout meet at the same occurrence, before flattening.
private theorem package_payload (j : ℕ)
    (P : ∀ r : Check H j, Walk.RowProjector (plan H j).dimension r) :
    ((priceTable H j).rows.map fields).flatMap PriceFields.display =
      (List.ofFn fun i : Fin (Fintype.card (Check H j)) ↦
        encodeFrame gammaEncode (List.ofFn fun a ↦ ((package H j P).layout.wires i a).val) ++
          gammaEncode (priceUnits H j i)).flatten := by
  let _ : NeZero (activeSide H ^ 2) := ⟨(walkSites_pos H).ne'⟩
  rw [priceTable_rows_eq, List.flatMap_def, List.map_ofFn, List.map_ofFn]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  dsimp only [Function.comp_apply, PriceFields.display]
  unfold package
  rw [fields_ports, fields_units, sorted_wires _ (Walk.packetEnsemble_wires_strictMono ..),
    Walk.map_packetEnsemble_wires]
  dsimp only [priceUnits]

-- Keep the alphabet abstract when transporting the payload through repetition.
private theorem repeat_metadata {N q g M t : ℕ} (A : ProjectorEnsemble N q 2 g M) (ht : 0 < t)
    (den : ℕ) (num : Fin M → ℕ) (dim : ℕ) (hdim : (repeatedOutput A ht).dim = dim)
    (hw : ∀ i, A.weight i = (num i : ℝ) / den) :
    let o := repeatedOutput A ht
    ∃ u : Fin o.count → ℕ,
      (∀ i, o.checks.weight i = (u i : ℝ) / den) ∧
        gammaEncode N ++ gammaEncode dim ++ gammaEncode M ++
          gammaEncode den ++ (List.ofFn fun i : Fin M ↦
            encodeFrame gammaEncode (List.ofFn fun a ↦ (A.layout.wires i a).val) ++
              gammaEncode (num i)).flatten = metadata o den u := by
  refine ⟨num, hw, ?_⟩
  rw [← hdim]
  rfl

private theorem printed_metadata (hj : 0 < j) :
    let o := packetOutput H hj
    ∃ num : Fin o.count → ℕ,
      (∀ i, o.checks.weight i = (num i : ℝ) / (priceTable H j).denominator) ∧
        printed (2 ^ dataWidth k Δ j) (priceTable H j) =
          metadata o (priceTable H j).denominator num := by
  have count : (priceTable H j).rows.length = Fintype.card (Check H j) := by
    rw [priceTable_rows_eq, List.length_ofFn]
  have hd := amplify_dimension H j (packetCheck H hj)
  dsimp only [amplify] at hd
  have spec := repeat_metadata (package H j (packetCheck H hj)) (copies_pos k Δ j)
    (priceTable H j).denominator (priceUnits H j) (2 ^ dataWidth k Δ j) hd
    (package_weight H j (packetCheck H hj))
  dsimp only [packetOutput, amplify, repeatedOutput] at spec ⊢
  simp only [printed, count, package_payload H j (packetCheck H hj)]
  exact spec

/-- A single machine on unpadded active tapes emits the repeated ensemble's shape,
ports in physical order and integer prices on one positive grid, without a reader. -/
theorem active_metadata (hj : 0 < j)
    (hs : Feasible (Active.tape (k := k) (Δ := Δ)) (fun a ↦ tally (activeSide a.canonical)))
    (hp : Feasible (Active.tape (k := k) (Δ := Δ))
      (fun a ↦ priceBits (priceTable a.canonical j))) :
    ∃ geom : PolyTime, ∀ a : Active k Δ,
      let o := packetOutput a.canonical hj
      ∃ (den : ℕ) (num : Fin o.count → ℕ), 0 < den ∧
        (∀ i, o.checks.weight i = (num i : ℝ) / den) ∧
        call geom a.tape = some (metadata o den num) := by
  have sites : Feasible (Active.tape (k := k) (Δ := Δ))
      (fun a ↦ (activeSide a.canonical ^ 2).bits) :=
    (hs.tally_mul hs).binary.congr fun _ ↦ by rw [sq]
  obtain ⟨geom, run⟩ := (print_prices (fun a : Active k Δ ↦ priceTable a.canonical j)
    (2 ^ dataWidth k Δ j) sites hp).compile
  refine ⟨geom, fun a ↦ ?_⟩
  obtain ⟨num, weights, output⟩ := printed_metadata a.canonical hj
  exact ⟨_, num, priceTable_denominator_pos a.canonical j, weights,
    (run a).trans (congrArg some output)⟩

end SpectralSoundness.Access

end
