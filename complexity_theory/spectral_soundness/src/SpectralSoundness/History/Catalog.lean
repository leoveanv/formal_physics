/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Action

/-!
# Finite alphabet for unary histories

Four diagonal patterns handle format, the two types of initialization,
and the terminal measurement. Propagation uses a gate and two flags
indicating actual neighboring clock bits. A virtual sentinel has no port.
The active pattern on the clock is the changing bit followed by its
present neighbors, from left to right. Work operands come first.

For a gate U the residual sends the two enabled slices to the second
minus U times the first. Its squared form divided by two is the
propagation test. It vanishes on all disabled clock assignments.

* `Label` specifies a local check and `literal` encodes its catalog position.
* `arity` and `matrix` give the matching number of ports and projector.
-/

@[expose] public section

namespace SpectralSoundness.History

open Verifier Matrix
open scoped Matrix

/-- Finite check names. The Boolean flags record actual clock ports. -/
inductive Label where
  | format
  | initializeAt (left : Bool)
  | terminal
  | propagate (gate : Gate) (left right : Bool)
  deriving DecidableEq

/-- Number of clock bits touched by a propagation step. -/
def span (l r : Bool) : ℕ := l.toNat + r.toNat + 1

/-- Enabled clock pattern with center bit c. The first entry always exists. -/
def pattern (l r : Bool) (c : Fin 2) : Work (span l r) :=
  Fin.cons c (Fin.append (fun _ : Fin l.toNat ↦ 1) (fun _ : Fin r.toNat ↦ 0))

/-- Inclusion of the work basis on one enabled clock slice. -/
noncomputable def leg (a : ℕ) (l r : Bool) (c : Fin 2) :
    Matrix (Work (a + span l r)) (Work a) ℂ :=
  Matrix.of fun z w ↦ if z = Fin.append w (pattern l r c) then 1 else 0

/-- The guarded difference map, oriented from clock zero to clock one. -/
noncomputable def residual {a : ℕ} (U : QuditOperator 2 (Fin a)) (l r : Bool) :
    Matrix (Work a) (Work (a + span l r)) ℂ :=
  (leg a l r 1)ᴴ - U * (leg a l r 0)ᴴ

/-- The local matrix for propagation, before placement on the full register. -/
noncomputable def propagation {a : ℕ} (U : QuditOperator 2 (Fin a)) (l r : Bool) :
    QuditOperator 2 (Fin (a + span l r)) :=
  (2⁻¹ : ℂ) • ((residual U l r)ᴴ * residual U l r)

/-- Reject one specific classical pattern on the declared ports. -/
noncomputable def rejectWord {a : ℕ} (z : Work a) : QuditOperator 2 (Fin a) :=
  diagonal fun w ↦ if w = z then 1 else 0

namespace Label

/-- Fixed numeric names; no wire label appears inside a literal. -/
def index : Label → ℕ
  | format => 28
  | initializeAt false => 29
  | initializeAt true => 30
  | terminal => 31
  | propagate g l r => 4 * g.code + 2 * l.toNat + r.toNat

/-- At most 32 bits, including the unary terminator. -/
def literal (a : Label) : List Bool := Reduction.LiteralQuery.unary a.index

/-- Initialization includes the tested work bit and one or two boundary bits. -/
def arity : Label → ℕ
  | format => 2
  | initializeAt false => 2
  | initializeAt true => 3
  | terminal => 2
  | propagate g l r => g.arity + span l r

/-- Initialization and output port order is work bit first, then real boundary
bits in increasing order. Format reads a pair of successive clock bits. -/
noncomputable def matrix : (a : Label) → QuditOperator 2 (Fin a.arity)
  | format => rejectWord (a := 2) ![0, 1]
  | initializeAt false => rejectWord (a := 2) ![1, 0]
  | initializeAt true => rejectWord (a := 3) ![1, 1, 0]
  | terminal => rejectWord (a := 2) ![0, 1]
  | propagate g l r => propagation g.matrix l r

end Label

end SpectralSoundness.History

end
