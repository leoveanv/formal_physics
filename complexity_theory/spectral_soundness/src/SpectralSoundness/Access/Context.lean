/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Decision
public import SpectralSoundness.Access.Geometry
public import SpectralSoundness.Compute.Dense
public import SpectralSoundness.Compute.FinSum

/-!
# Indexing data in an active computation

Each family is indexed by a semantic instance. Its computational input
is always a binary tape. The auxiliary functions below name the slots,
row positions and the literal answers referred to by a fixed arithmetic
template. Field and copy parameters are fixed; the number of sources and
positive occurrences can vary over the family.

* `layout` gives the actual canonical resource plan at gain exponent j.
* `binding` and `datum` use the asked guard and the real entry reader.
* `selected` is the row index in the specified ensemble order.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Compute Input Schedule Reduction Physical

variable {k Δ j : ℕ}

/-- The fixed physical packet size at one unrepeated site. -/
abbrev alphabetSize (k Δ j : ℕ) := dim (2 ^ j) (fieldSize k Δ j)

/-- Actual column and positive occurrence data, with no materialized scalar suffix. -/
noncomputable def layout (a : Active k Δ) (j : ℕ) :
    Plan a.sites (2 ^ j) (fieldSize k Δ j) (Δ + 1) (alphabet k Δ j) (Fin a.rows.length) :=
  plan a.canonical j

/-- An original literal entry indexed by a retained occurrence. -/
abbrev Location (a : Active k Δ) := RowAddress fun i : Fin a.rows.length ↦
  (a.canonical.arity (a.rows.get i)).val

/-- One of the two guard shifts chosen before seeing any request. -/
def shift (k Δ j : ℕ) (refl : Bool) : ℕ :=
  if refl then packetReflectionGuard k Δ j else packetGuard k Δ j

/-- Original reader result, including the clock associated with the literal request. -/
noncomputable def binding (s : Served k Δ j) (refl : Bool) :
    Location s.selection.active → Priced RatPair :=
  readLiteral s.selection.active.canonical s.reader.toEvaluator
    (s.selection.precision + shift k Δ j refl)

/-- Only the printed rational value enters an arithmetic substitution. -/
noncomputable def datum (s : Served k Δ j) (refl : Bool)
    (q : Location s.selection.active) : RatPair :=
  (binding s refl q).value

/-- The order map for the index carried by the unpadded request. -/
noncomputable def selected (s : Selection k Δ j) : Check s.active.canonical j :=
  Walk.rowIndex (walkLaw s.active.canonical j) (Δ + 2) s.index

/-- The physical occurrence key, retaining the zero local index for symmetry. -/
noncomputable def key (s : Selection k Δ j) : PriceKey s.active.sites (Δ + 2) :=
  Walk.rowKey (walkLaw s.active.canonical j) (Δ + 2) (selected s)

/-- Serialize a literal location for a local working lookup. No word is
transmitted here; it will be found at the given original occurrence. -/
def locationBits {a : Active k Δ} (q : Location a) : Bits :=
  pack (tally q.row.val) (pack (LiteralQuery.basis q.out) (LiteralQuery.basis q.src))

/-- The candidate order is fixed by the retained row scan, not by the set
of distinct words. -/
noncomputable def candidates (a : Active k Δ) (j : ℕ) (w : Fin a.sites) (c : Fin (Δ + 1)) :
    List ℕ :=
  ((layout a j).rowScan w c).map Fin.val

end SpectralSoundness.Access

end
