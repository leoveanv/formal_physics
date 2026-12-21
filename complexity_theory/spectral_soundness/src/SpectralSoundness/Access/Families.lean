/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Factors
public import SpectralSoundness.Access.Offset
public import SpectralSoundness.Access.Profile
public import SpectralSoundness.Access.ChoiceLaw

/-!
# Local computation on families of served requests

All algorithms here receive a binary tape. The quantifiers over
families allow a subroutine to be used in a branch where a count
or finite choice has already been resolved. Inside every such
branch the input index is still absent from the machine.

* `admissible` tests the label sector before activating any factors.
* `contraction` uses the actual factor list in its original order.
* `orbitCell` restricts the simultaneous symmetry test to ordered ports.
* `BlockProcess` is the interface for one copy at either reader guard,
  before the aligned repetition and the final reflection.
-/

@[expose] public section

namespace SpectralSoundness.Access

open Generator Compute Input Schedule Reduction Physical Walk

variable {k Δ j d : ℕ}

/-- Canonical code of the two field elements, independent of the graph. -/
noncomputable def seedBits (k Δ j : ℕ) (p : Symbol k Δ j × Symbol k Δ j) : Bits :=
  pack (tally ((Schedule.index k Δ j) p.1).val) (tally ((Schedule.index k Δ j) p.2).val)

/-- The selected row address followed by the seed, in the order of the scan. -/
noncomputable def factorBits {s : Served k Δ j} {w : Vertex s} {c : Fin (Δ + 1)}
    (q : Factor s w c) : Bits :=
  pack (tally q.1.val.val) (seedBits k Δ j q.2)

open Classical in
/-- The label test is a property of the actual packet layout at this site. -/
noncomputable def admissible (s : Served k Δ j) (w : Vertex s) (l : Sector k Δ j) : Bool :=
  decide ((sitePlan s).Legal w (labelsAt (sitePlan s) w l))

open Classical in
/-- The nontrivial payload block of a color reject, evaluated at the indicated guard. -/
noncomputable def contraction (s : Served k Δ j) (hj : 0 < j) (refl : Bool)
    (w : Vertex s) (c : Fin (Δ + 1)) (l : Sector k Δ j) (u v : Inner k Δ j) : Bits :=
  let axis := (sitePlan s).colorPayloadBasis w
  atCell (MatrixTemplate.reject axis (factorTemplate s hj w c l)
    ((sitePlan s).factorScan w c)) (datum s refl) (axis u) (axis v)

open Classical in
/-- Exact orbit coefficient for an arbitrary selected site set in increasing order.
The value is read only on the symmetry branches of the selector. -/
noncomputable def orbitCell (s : Served k Δ j) (h : (sitesOn s).card = d)
    (u v : Fin d → Site k Δ j) : Bits :=
  let e := names s h
  let r := (sitePlan s).symmetryRejectEntry (sitesOn s) (u ∘ e.symm) (v ∘ e.symm)
  (RatPair.mk r 0).word

/-- Uniform access to one factor by its ordinal and seed, on an admitted sector. -/
def FactorProcess (k Δ j : ℕ) (hj : 0 < j) : Prop :=
  ∀ {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {w : (i : I) → Vertex (s i)} {c : I → Fin (Δ + 1)}
    (refl : Bool) (l : Sector k Δ j) (q : (i : I) → Factor (s i) (w i) (c i)),
    Feasible x (fun i ↦ (s i).tape) →
    Feasible x (fun i ↦ tally (w i).val) →
    Feasible x (fun i ↦ factorBits (q i)) →
    (∀ i, admissible (s i) (w i) l = true) →
    ∀ u v, Feasible x (fun i ↦ factorCell (s i) hj refl (w i) (c i) l (q i) u v)

/-- Uniform access to a complete legal payload block, with the color computed on tape. -/
def ProductProcess (k Δ j : ℕ) (hj : 0 < j) : Prop :=
  ∀ {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {w : (i : I) → Vertex (s i)} {c : I → Fin (Δ + 1)} (refl : Bool) (l : Sector k Δ j),
    Feasible x (fun i ↦ (s i).tape) →
    Feasible x (fun i ↦ tally (w i).val) →
    Feasible x (fun i ↦ tally (c i).val) →
    (∀ i, admissible (s i) (w i) l = true) →
    ∀ u v, Feasible x (fun i ↦ contraction (s i) hj refl (w i) (c i) l u v)

/-- Uniform access to one color check, including the illegal and off-sector cases. -/
def ColorProcess (k Δ j : ℕ) (hj : 0 < j) : Prop :=
  ∀ {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {w : (i : I) → Vertex (s i)} {c : I → Fin (Δ + 1)} (refl : Bool),
    Feasible x (fun i ↦ (s i).tape) →
    Feasible x (fun i ↦ tally (w i).val) →
    Feasible x (fun i ↦ tally (c i).val) →
    ∀ u v, Feasible x (fun i ↦ colorCell (s i) hj refl (w i) (c i) u v)

/-- Uniform access to a simultaneous symmetry test given its ordered site counters. -/
def OrbitProcess (k Δ j : ℕ) : Prop :=
  ∀ {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {d : ℕ} (h : ∀ i, (sitesOn (s i)).card = d),
    Feasible x (fun i ↦ (s i).tape) →
    (∀ b : Fin d, Feasible x (fun i ↦ tally (names (s i) (h i) b).val.val)) →
    ∀ u v, Feasible x (fun i ↦ orbitCell (s i) (h i) u v)

/-- A single uniform algorithm at each fixed pair of digit vectors, independent of
the positive list length, reader, query precision and selected check. -/
def BlockProcess (k Δ j : ℕ) (hj : 0 < j) : Prop :=
  ∀ {I : Type} {x : I → Bits} {s : I → Served k Δ j}
    {d : ℕ} (h : ∀ i, (sitesOn (s i)).card = d) (refl : Bool),
    Feasible x (fun i ↦ (s i).tape) →
    ∀ u v, Feasible x (fun i ↦ atCell (blockAt (s i) hj d (h i)) (datum (s i) refl) u v)

end SpectralSoundness.Access

end
