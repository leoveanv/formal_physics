/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Encoding
public import SpectralSoundness.Physical.Logical

/-!
# A single rejected copy in the honest trial

The uniform placement and the sharing matrix are linear on the joint register. Apply
the logical rejection at just one seed before these maps. The resulting physical vector
will pay for all sectors in which this occurrence and seed can be read.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Hamiltonian
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} [Field F] [Fintype F] [DecidableEq F]
    (p : Plan N G B g F I)

/-- Apply one input projector to one copy before sharing and coherent placement.
This vector is not normalized: its squared mass records the cost of the logical row. -/
noncomputable def chargedCopy (ψ : (Fin N → Fin 2) → ℂ) (i : I) (α : F × F) :
    (Fin N → Fin p.dimension) → ℂ :=
  p.placed ((p.sharing *ᵥ (embedOperator (p.copyPorts i α) (p.row i).reject.val *ᵥ
    copies F ψ)) ∘ p.payloadEquiv.symm)

end SpectralSoundness.Physical.Plan

end
