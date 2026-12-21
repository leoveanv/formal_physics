/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Candidates
public import SpectralSoundness.Access.Lookup
public import SpectralSoundness.Access.Answer
public import SpectralSoundness.Access.Axes
public import SpectralSoundness.Access.Contraction
public import SpectralSoundness.Access.MatrixProgram

/-!
# Entry interfaces on the original served request

* `sitePlan` fixes the canonical plan for a request without exposing it
  as a program argument.
* `names` is the list of actual site labels in increasing port order.
* `colorCell` selects a one-block color entry. `factorCell` selects an
  individual factor before the ordered arithmetic product.

The request already fixes the two guarded reader batches. The Boolean
parameter selects one batch throughout a single evaluation. It does not
change any port, selected role or seed.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Compute Input Schedule Reduction Physical Walk

variable {k Δ j : ℕ}

/-- The fixed physical alphabet for one unamplified block. -/
abbrev Site (k Δ j : ℕ) := Fin (alphabetSize k Δ j)

/-- An ordinal of a site in the actual active square. -/
abbrev Vertex (s : Served k Δ j) := Fin s.selection.active.sites

/-- An ordinal of a retained input occurrence, not an address in the original register. -/
abbrev Index (s : Served k Δ j) := Fin s.selection.active.rows.length

/-- The mask field used at every physical site for these fixed parameters. -/
abbrev Symbol (k Δ j : ℕ) := alphabet k Δ j

/-- All label digits of one site, in fixed coordinates. -/
abbrev Sector (k Δ j : ℕ) := Labels (2 ^ j) (fieldSize k Δ j) (Symbol k Δ j)

/-- A mixed-radix basis position for an intermediate payload contraction. -/
abbrev Inner (k Δ j : ℕ) := Fin (innerSize (2 ^ j) (fieldSize k Δ j))

/-- The same plan as that of the interpreted output, with all scalar zeros omitted. -/
noncomputable def sitePlan (s : Served k Δ j) := layout s.selection.active j

/-- A row of candidates at a specified site and color. -/
abbrev Candidate (s : Served k Δ j) (w : Vertex s) (c : Fin (Δ + 1)) :=
  (sitePlan s).ColorRow w c

/-- A candidate and a mask-ordered seed. -/
abbrev Factor (s : Served k Δ j) (w : Vertex s) (c : Fin (Δ + 1)) :=
  Candidate s w c × Symbol k Δ j × Symbol k Δ j

/-- The physical sites selected by the actual compact price key. -/
noncomputable def sitesOn (s : Served k Δ j) :=
  rowSites (selected s.selection)

/-- Ordered ports of a row on the branch with the indicated arity. -/
noncomputable def names (s : Served k Δ j) {d : ℕ} (h : (sitesOn s).card = d) :
    Fin d ≃ ↥(sitesOn s) := ((sitesOn s).orderIsoOfFin h).toEquiv

open Classical in
/-- A two-axis entry in the actual block color test, on one site. -/
noncomputable def colorCell (s : Served k Δ j) (hj : 0 < j) (refl : Bool)
    (w : Vertex s) (c : Fin (Δ + 1)) (u v : Site k Δ j) : Bits :=
  atCell ((sitePlan s).colorRun w c (gain_ge_two hj)).value (datum s refl)
    (fun _ ↦ u) (fun _ ↦ v)

open Classical in
/-- Exact template of a single factor before ordered multiplication. -/
noncomputable def factorTemplate (s : Served k Δ j) (hj : 0 < j)
    (w : Vertex s) (c : Fin (Δ + 1)) (l : Sector k Δ j) (q : Factor s w c) :=
  ((sitePlan s).actionRun w c (gain_ge_two hj) (labelsAt (sitePlan s) w l) q).value.template

open Classical in
/-- A single factor entry at the prescribed intermediate basis ordinals. -/
noncomputable def factorCell (s : Served k Δ j) (hj : 0 < j) (refl : Bool)
    (w : Vertex s) (c : Fin (Δ + 1)) (l : Sector k Δ j)
    (q : Factor s w c) (u v : Inner k Δ j) : Bits :=
  let axis := (sitePlan s).colorPayloadBasis w
  atCell (factorTemplate s hj w c l q) (datum s refl) (axis u) (axis v)

end SpectralSoundness.Access

end
