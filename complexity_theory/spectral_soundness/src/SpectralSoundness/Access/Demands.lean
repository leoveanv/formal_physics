/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Active
public import SpectralSoundness.Generator.TemplateScan

/-!
# Precision-specific entry batches

An active request may prefetch all entries of every positive-arity
occurrence. Each row contributes a bounded number of words at fixed
locality. Concatenating the row-major cells separately for each of the
two guards keeps every position explicit. Identical literal strings at
different positions remain separate. The emitted precision is unrelated
to the numerical size of a site or wire index.

* `rowQueries` lists the basis pairs for one retained occurrence.
* `Selection.demands` requests the two batches in guard order.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Input Generator Reduction

/-- Each basis pair of one input projector gives one query at the selected precision. -/
def rowQueries (p a : ℕ) (w : List Bool) : List LiteralQuery :=
  (Postfix.cells a 2).map fun ij ↦ ⟨a, w, ij.1, ij.2, p⟩

namespace Active

variable {k Δ : ℕ} (a : Active k Δ)

/-- Keep the entire cell list of each occurrence contiguous. -/
def fetch (p : ℕ) : List LiteralQuery :=
  a.rows.flatMap fun i ↦ rowQueries p (a.canonical.arity i).val (a.canonical.word i)

/-- The two passes keep their separate precision guards, even if they coincide. -/
def requests (j p : ℕ) : List LiteralQuery :=
  a.fetch (p + packetGuard k Δ j) ++ a.fetch (p + packetReflectionGuard k Δ j)

end Active

/-- Project out the number of ordered checks before exposing it as an index type. -/
noncomputable def addressCount {k Δ : ℕ} (a : Active k Δ) (j : ℕ) : ℕ :=
  Fintype.card (Check a.canonical j)

/-- An index in an input-dependent table, with a requested precision. -/
structure Indexed (k Δ : ℕ) (count : Active k Δ → ℕ) where
  /-- Indexing instance. Only its compact tape will be visible to the program. -/
  active : Active k Δ
  /-- Precision requested for both returned matrices. -/
  precision : ℕ
  /-- Index in the actual ordered packet list, including loops. -/
  index : Fin (count active)

/-- A valid request for one active occurrence in price order. -/
abbrev Selection (k Δ j : ℕ) := Indexed k Δ (fun a ↦ addressCount a j)

namespace Selection

variable {k Δ j : ℕ} (s : Selection k Δ j)

/-- The unpadded request, including its index, precision and the compact tables. -/
def tape : List Bool :=
  request s.precision s.index.val (inputTables s.active.input)

/-- The query batch selected by the request. -/
def demands : List LiteralQuery := s.active.requests j s.precision

end Selection

end SpectralSoundness.Access

end
