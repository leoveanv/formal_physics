/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.Language
public import SpectralSoundness.Reduction.LiteralClock
import SpectralSoundness.History.Rounding
import SpectralSoundness.Compute.Fibers
import SpectralSoundness.Compute.Query

/-!
# One entry reader for the finite gate catalog

Decode the two ordered basis words, precision and literal before dispatch.
The check name and the two basis words select one of finitely many
component programs. Precision remains unbounded data. Each branch uses
the midpoint construction for the irrational components and prints the
actual canonical rational-pair word.

The same language and program therefore work for every printed circuit.
No gate decomposition, original input string or arity advice is supplied
to the reader.

* `finite_language` and `algebraic_language` bound the exact catalog.
* `history_reader` supplies a single physical program for every requested precision.
-/

public section

namespace SpectralSoundness.History

open Compute Reduction Verifier

/-- All valid words occur in the fixed finite catalog at arity one through six. -/
theorem finite_language :
    ∃ W : List (List Bool), ∀ a w, language.accepts a w → 1 ≤ a ∧ a ≤ 6 ∧ w ∈ W := by
  refine ⟨Label.catalog.map Label.literal, ?_⟩
  intro a w h
  obtain ⟨l, rfl, rfl⟩ := accepts_iff.mp h
  exact ⟨l.bounds.1, l.bounds.2, List.mem_map.mpr ⟨l, l.mem_catalog, rfl⟩⟩

/-- Each complex component is algebraic, not just approximable on the promise. -/
theorem algebraic_language (a : ℕ) (w : List Bool) (ha : 0 < a) (hw : language.accepts a w)
    (u v : Work a) : IsAlgebraic ℚ ((language.denote a w ha hw).val u v) := by
  obtain ⟨l, rfl, rfl⟩ := accepts_iff.mp hw
  rw [denote_literal]
  exact Label.entry_algebraic_of_gates Gate.isometry l u v

private abbrev Entry := (l : Label) × Work l.arity × Work l.arity

private def query (i : Entry) (p : ℕ) : LiteralQuery :=
  ⟨i.1.arity, i.1.literal, i.2.1, i.2.2, p⟩

private def key (i : Entry) : Bits :=
  pack i.1.literal (pack (LiteralQuery.basis i.2.1) (LiteralQuery.basis i.2.2))

private theorem basis_injective (a : ℕ) :
    Function.Injective (LiteralQuery.basis (a := a)) := by
  intro u v h
  have bit : ∀ i j : Fin 2, decide (i = 1) = decide (j = 1) → i = j := by decide
  exact funext fun i ↦ bit _ _ (congrFun (List.ofFn_injective h) i)

-- The arity is determined by the literal. Each coordinate comparison then
-- takes place in a common finite type.
private theorem unique_key : Function.Injective key := by
  rintro ⟨l, u, v⟩ ⟨m, x, y⟩ h
  have first := pack_injective (a₁ := (l.literal, pack (LiteralQuery.basis u)
    (LiteralQuery.basis v))) (a₂ := (m.literal, pack (LiteralQuery.basis x)
    (LiteralQuery.basis y))) h
  have he : l = m := Label.literal_injective (congrArg Prod.fst first)
  subst m
  have second := pack_injective (a₁ := (LiteralQuery.basis u, LiteralQuery.basis v))
    (a₂ := (LiteralQuery.basis x, LiteralQuery.basis y)) (congrArg Prod.snd first)
  have ux : u = x := basis_injective _ (congrArg Prod.fst second)
  have vy : v = y := basis_injective _ (congrArg Prod.snd second)
  rw [ux, vy]

private theorem read_entries (f : Entry → ℕ → RatPair)
    (compute : ∀ e, Feasible tally (fun p ↦ (f e p).word)) :
    Feasible (fun i : Entry × ℕ ↦ (query i.1 i.2).encode)
      (fun i ↦ (f i.1 i.2).word) := by
  let tape := fun i : Entry × ℕ ↦ (query i.1 i.2).encode
  obtain ⟨_, row, col, prec, word⟩ := Feasible.query_fields
    (q := fun i : Entry × ℕ ↦ query i.1 i.2) (Feasible.id tape)
  refine Feasible.finite Prod.fst unique_key (word.pair (row.pair col)) ?_
  intro e
  let sub := fun i : {i : Entry × ℕ // i.1 = e} ↦ i.val
  have step := (prec.reindex sub).trans ((compute e).reindex
    (fun i : {i : Entry × ℕ // i.1 = e} ↦ i.val.2))
  exact step.congr fun i ↦ by rw [i.property]

/-- Compile all the finite branches into one total program. The selected
integer precision is read from the actual query. -/
theorem history_reader : Nonempty (language.Reader 6) := by
  choose f compute error using fun i : Entry ↦
    entry_reader (Label.entry_allowed_of_gates Gate.isometry i.1 i.2.1 i.2.2)
  obtain ⟨S, run⟩ := (read_entries f compute).compile
  refine ⟨S, ?_⟩
  rintro ⟨a, w, u, v, p⟩ ha _ hw
  change language.accepts a w at hw
  obtain ⟨l, rfl, rfl⟩ := accepts_iff.mp hw
  let i : Entry := ⟨l, u, v⟩
  refine ⟨f i p, run (i, p), ?_⟩
  dsimp only
  rw [denote_literal]
  exact error i p

end SpectralSoundness.History

end
