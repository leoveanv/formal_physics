/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active

/-!
# Computing the ordered price tape

The active geometry pass needs the exact order of the generator's two scans. A tally
of the number of sites pays for the vertex rectangle and the endpoint square. Each
visit writes a framed price row or contributes no bits, so filtering preserves order
without an extra sorting pass. Only coordinates are expanded into unary counters;
matrix entries and prices stay in binary.

* `build_prices` pairs the common denominator with all vertex rows followed by the
  supported upper triangle, including positive loops with their single orientation.
-/

public section

namespace SpectralSoundness.Access

open Compute Generator Input Reduction

variable {I : Type} {N : I → ℕ} {x : I → Bits}

-- A single counter visits the exact rectangle used by the generator. Converting its
-- quotient and remainder back to unary is safe since neither exceeds the counter.
private theorem scan_grid {M : I → ℕ}
    (hm : Feasible x (fun i ↦ tally (M i))) (hn : Feasible x (fun i ↦ tally (N i)))
    {f : (i : I) → (Fin (M i) ×ₗ Fin (N i)) → Bits}
    (step : Feasible (fun v : (i : I) × (Fin (M i) × Fin (N i)) ↦
      pack (x v.1) (pack (tally v.2.1.val) (tally v.2.2.val)))
      (fun v ↦ f v.1 (toLex v.2))) :
    Feasible x (fun i ↦ (priceGrid (M i) (N i)).flatMap (f i)) := by
  let tape := fun v : (i : I) × Fin (M i * N i) ↦ pack (x v.1) (tally v.2.val)
  have input := (Feasible.id tape).fst
  have counter := (Feasible.id tape).snd
  have cols := input.trans (hn.binary.reindex (fun v : (i : I) × Fin (M i * N i) ↦ v.1))
  have row := (counter.binary.div cols).to_tally
    (counter.tally_bound.of_le fun _ ↦ Nat.div_le_self _ _)
  have col := (counter.binary.mod cols).to_tally
    (counter.tally_bound.of_le fun _ ↦ Nat.mod_le _ _)
  simp only [priceGrid, List.flatMap_def, List.map_ofFn, Function.comp_def]
  apply (hm.tally_mul hn).concatenate
  exact (input.pair (row.pair col)).trans
    (step.reindex fun v : (i : I) × Fin (M i * N i) ↦ ⟨v.1, finProdFinEquiv.symm v.2⟩)

-- Rejected cells contribute no bits at all, not even a frame for an empty row.
private theorem flat_map_filter {A : Type} (p : A → Bool) (f : A → Bits) (l : List A) :
    (l.filter p).flatMap f = l.flatMap (fun a ↦ if p a then f a else []) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons, List.flatMap_cons]
    split <;> simp only [List.flatMap_cons, ih, List.nil_append]

-- The square scan uses the actual cell program both for support and for the price.
private theorem pair_reply {C : (i : I) → CountMatrix (N i)} (J : ℕ)
    (hc : Feasible (cellInput x) (cellOutput (size := N) C)) :
    Feasible (cellInput (size := N) x) (fun v ↦
      if keepPair (C v.1) (toLex v.2) then
        frame (pack (true :: pack (tally v.2.1.val) (tally v.2.2.val))
          ((if v.2.1 = v.2.2 then 1 else 2) * J * C v.1 v.2.1 v.2.2).bits)
      else []) := by
  let tape := fun v : Cell N ↦ pack (x v.1) (pack (tally v.2.1.val) (tally v.2.2.val))
  have pos := (Feasible.id tape).snd
  have count : Feasible tape (fun v ↦ (C v.1 v.2.1 v.2.2).bits) := hc
  have positive := (Feasible.const tape (0 : ℕ).bits).lt count
  have keep : Feasible tape (fun v ↦ [keepPair (C v.1) (toLex v.2)]) := by
    refine ((pos.snd.tally_lt pos.fst).select (Feasible.const tape [false]) positive).congr ?_
    intro v
    simp only [keepPair, ofLex_toLex, Fin.le_def]
    split
    next h => simp only [Nat.not_le.mpr h, false_and, decide_false]
    next h => simp only [Nat.le_of_not_lt h, true_and]
  -- A loop is its own reverse and therefore has only one orientation.
  have mult : Feasible tape (fun v ↦ Nat.bits (if v.2.1 = v.2.2 then 1 else 2)) := by
    refine ((pos.fst.tally_eq pos.snd).select (Feasible.const tape (1 : ℕ).bits)
      (Feasible.const tape (2 : ℕ).bits)).congr ?_
    intro v
    simp only [Fin.val_inj, apply_ite Nat.bits]
  have num := (mult.mul (Feasible.const tape J.bits)).mul count
  exact keep.ite ((pos.cons true).pair num).framed (Feasible.nil tape)

/-- Compute the common denominator and ordered rows using only a site tally and access to
the integer pair counts. No positivity promise is needed for writing these unreduced data. -/
theorem build_prices {T : (i : I) → CountTables (N i)} (J B : ℕ)
    (hn : Feasible x (fun i ↦ tally (N i)))
    (hc : Feasible (cellInput x) (cellOutput (size := N) (fun i ↦ (T i).pairs.matrix))) :
    Feasible x (fun i ↦ priceBits (buildPrices (T i) J B)) := by
  have den := (((Feasible.const x (2 : ℕ).bits).mul hn.binary).mul
    (Feasible.const x J.bits)).mul (Feasible.const x (B ^ 2).bits)
  simp only [priceBits, buildPrices, priceKeys, series, List.flatMap_map, List.flatMap_append,
    flat_map_filter]
  refine den.pair (Feasible.append ?_ ?_)
  · apply scan_grid hn (Feasible.const x (tally J))
    let tape := fun v : (i : I) × (Fin (N i) × Fin J) ↦
      pack (x v.1) (pack (tally v.2.1.val) (tally v.2.2.val))
    exact (((Feasible.id tape).snd.cons false).pair (Feasible.const tape (B ^ 2).bits)).framed
  · apply scan_grid hn hn
    exact pair_reply J hc

end SpectralSoundness.Access

end
