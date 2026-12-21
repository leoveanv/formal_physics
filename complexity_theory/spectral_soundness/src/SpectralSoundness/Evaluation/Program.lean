/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Evaluation.Execution
import SpectralSoundness.Evaluation.Framing

/-!
# Unconditional binary evaluation of dense templates

The execution invariant counts each input read and reserves the price of
a later pop for every new word. The three arithmetic lemmas pay those
reserves even for zero numerators. No bound on intermediate widths is a
precondition of this comparison with recursive evaluation.
-/

public section

namespace SpectralSoundness.Reduction.Postfix

open Arithmetic

/-- Each basis pair contributes its complete rational word in row-major order.
The charge includes both pushes and pops of intermediate records. -/
theorem execute_dense {α : Type} {a q : ℕ} (T : MatrixTemplate α (Fin a → Fin q))
    (read : α → Priced RatPair) :
    ∃ out : Priced (List Bool),
      execute read (dense T) ⟨[], 0⟩ = some out ∧
      out.value = matrixBits (T.run read).value ∧ out.work ≤ 3 * (T.run read).work :=
  execute_dense_of_frame load_frame pairAdd_frame pairMul_frame T read

end SpectralSoundness.Reduction.Postfix

end
