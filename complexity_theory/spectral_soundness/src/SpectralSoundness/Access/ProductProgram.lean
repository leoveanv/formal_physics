/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Families

/-!
# Computing a legal color block in scan order

The answer consumer expands each candidate position into a block of seeds. Only
the field enumeration is fixed: both the positions and the number of blocks
come from the request. The product uses the payload basis of that very site.

* `product_words` identifies the nested loops with the ordered list product.
* `factor_words` computes all factor addresses from the candidate tape.
* `product_process` branches on the bounded count and invokes `ordered_cells`
  without permuting the factors, even when the substituted matrices do not commute.
-/

public section

namespace SpectralSoundness.Access

open Compute Input Schedule Physical Generator Reduction Packets Walk

variable {k Δ j : ℕ}

-- Attaching the color and slot proofs leaves the sequence of row ordinals unchanged.
private theorem product_words {m : ℕ} {S : Type} (rows : List (Fin m)) {p : Fin m → Prop}
    (h : ∀ a ∈ rows, p a) (seeds : List S) (encode : S → Bits) :
    (rows.map Fin.val).flatMap (fun n ↦
      seeds.flatMap fun q ↦ frame (pack (tally n) (encode q))) =
      words (((rows.attachWith p h) ×ˢ seeds).map fun q ↦
        pack (tally q.1.val.val) (encode q.2)) := by
  rw [← List.attachWith_map_val h]
  simp only [words, series, SProd.sprod, List.product, List.flatMap_assoc,
    List.flatMap_map, id_eq]

-- Each seed program reads the current ordinal, not a row fixed at compilation time.
private theorem seed_records {I S : Type} {x : I → Bits} {rs : I → List ℕ}
    (rows : Feasible x (fun i ↦ series tally (rs i))) (seeds : List S) (encode : S → Bits) :
    Feasible x (fun i ↦ (rs i).flatMap fun n ↦
      seeds.flatMap fun q ↦ frame (pack (tally n) (encode q))) := by
  let input := fun v : (i : I) × {a // a ∈ rs i} ↦ pack (x v.1) (tally v.2.val)
  refine rows.flat_map_list (f := fun _ n ↦ seeds.flatMap fun q ↦
    frame (pack (tally n) (encode q))) ?_
  refine Feasible.unroll (x := input) seeds (fun v q ↦
    frame (pack (tally v.2.val) (encode q))) ?_
  intro q _
  exact ((Feasible.id input).snd.pair (.const input (encode q))).framed

-- The scheduled index is the plan's index, so the two mask scans agree position by position.
private theorem factor_words {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {w : (i : I) → Vertex (s i)} {c : I → Fin (Δ + 1)}
    (tape : Feasible x (fun i ↦ (s i).tape))
    (site : Feasible x (fun i ↦ tally (w i).val))
    (color : Feasible x (fun i ↦ tally (c i).val)) :
    Feasible x (fun i ↦ words (((sitePlan (s i)).factorScan (w i) (c i)).map factorBits)) := by
  let masks := (List.finRange (fieldSize k Δ j)).map (Schedule.index k Δ j).symm
  let seeds := masks ×ˢ masks
  have rows := candidate_bits j (a := fun i ↦ (s i).selection.active) (w := w) (c := c)
    (request_fields tape).1 site color
  refine (seed_records rows seeds (seedBits k Δ j)).congr fun i ↦ ?_
  let p := sitePlan (s i)
  exact product_words (p.rowScan (w i) (c i))
    (fun a h ↦ (p.mem_rowScan (w i) (c i) a).mp h) seeds (seedBits k Δ j)

/-- Compute the legal payload reject by addressing the actual scan in order.
The zero-length branch uses the empty pass product on the same basis. -/
theorem product_process {hj : 0 < j} (f : FactorProcess k Δ j hj) :
    ProductProcess k Δ j hj := by
  classical
  intro I x s w c refl l tape site color ok u v
  let scan (i : I) := (sitePlan (s i)).factorScan (w i) (c i)
  have codes : Feasible x (fun i ↦ series id ((scan i).map factorBits)) :=
    factor_words (w := w) (c := c) tape site color
  have count : Feasible x (fun i ↦ tally (scan i).length) :=
    codes.count_list.congr fun _ ↦ congrArg tally (List.length_map _)
  refine count.binary.bounded_nat (fieldSize k Δ j ^ 3) (fun i ↦
    (sitePlan (s i)).length_factorScan_le (w i) (c i)
      (plan_proper (s i).selection.active.canonical j)) ?_
  intro n _
  let Y := {i // (scan i).length = n}
  let idx := fun i : Y ↦ i.val
  -- The branch fixes only the length. Each factor is still read from the computed list.
  refine ordered_cells (fun i : Y ↦ datum (s i.val) refl)
    (fun i ↦ (sitePlan (s i.val)).colorPayloadBasis (w i.val))
    (fun i ↦ factorTemplate (s i.val) hj (w i.val) (c i.val) l)
    (fun i ↦ scan i.val) n (fun i ↦ i.property) ?_ u v
  intro r hr
  refine f (I := Y) (x := fun i ↦ x i.val) (s := fun i ↦ s i.val)
    (w := fun i ↦ w i.val) (c := fun i ↦ c i.val) refl l
    (fun i ↦ (scan i.val)[r]'(hr i)) (tape.reindex idx) (site.reindex idx)
    ?_ (fun i ↦ ok i.val)
  refine ((codes.reindex idx).get_list (.const _ (tally r))
    (fun i ↦ by rw [List.length_map]; exact hr i)).congr fun i ↦ ?_
  rw [List.getElem_map]
  rfl

end SpectralSoundness.Access

end
