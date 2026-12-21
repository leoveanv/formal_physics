/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Model

/-!
# Operators of a printed verifier

The list product is written with the last gate on the left. The clean
work space is parameterized by witness assignments followed by zeros.
Compressing the measured output projection to this subspace gives
the two one-copy effects. The effects need not be projections.

* `product` and `measure` describe chronological evolution and the output test.
* `inclusion` inserts the clean suffix; `effect` restricts the test to the witness.
-/

@[expose] public section

namespace SpectralSoundness.Verifier

open History Matrix
open scoped Matrix

variable {d n : ℕ}

/-- Place a gate on a larger register without changing its local matrix. -/
def Step.place (f : Fin d ↪ Fin n) (g : Step d) : Step n :=
  ⟨g.gate, g.ports.trans f⟩

/-- The gate list first applies its head to the input. -/
noncomputable def product : List (Step d) → QuditOperator 2 (Fin d)
  | [] => 1
  | g :: gs => product gs * g.matrix

/-- A measurement outcome, before taking its scalar probability. -/
noncomputable def measure (q : Fin d) (bit : Fin 2) : QuditOperator 2 (Fin d) :=
  diagonal fun z ↦ if z q = bit then 1 else 0

/-- Move the physical location of each logical qubit by the indicated permutation.
A basis amplitude is read back in the old wire order. -/
def relocate (p : Equiv.Perm (Fin d)) (y : Work d → ℂ) : Work d → ℂ :=
  fun z ↦ y (z ∘ p)

namespace Circuit

variable (V : Circuit)

/-- Initial work assignment with the witness on the first wires and all other bits zero. -/
def cleanWord (z : Work V.witness) (i : Fin V.wires) : Fin 2 :=
  if h : i.val < V.witness then z ⟨i.val, h⟩ else 0

/-- The rectangular inclusion from the witness basis into the full work register. -/
noncomputable def inclusion : Matrix (Work V.wires) (Work V.witness) ℂ :=
  Matrix.of fun z w ↦ if z = V.cleanWord w then 1 else 0

/-- The initialized computation has one column for each witness basis state. -/
noncomputable def evolve : Matrix (Work V.wires) (Work V.witness) ℂ :=
  product V.gates * V.inclusion

/-- The two effects of the measured verifier in the witness coordinates. -/
noncomputable def effect (b : Bool) : QuditOperator 2 (Fin V.witness) :=
  V.evolveᴴ * measure V.output (if b then 1 else 0) * V.evolve

end Circuit

end SpectralSoundness.Verifier

end
