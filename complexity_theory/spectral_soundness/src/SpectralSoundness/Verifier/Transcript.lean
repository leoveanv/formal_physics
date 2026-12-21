/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Verifier.Print

/-!
# Identity between the printed circuit history and the typed list

Forgetting the finite types on the physical register returns the
ordered port list, even after the spectator extension. The four families
are enumerated by the same equivalence on both sides. A check index
therefore refers to the same literal and positions in the classical
printing pass and in the operator sum.

* `tape_eq` identifies the emitted bytes with the original input serialization.
* `ports_pos` and `size_le` give the support and numerical size guarantees.
-/

public section

namespace SpectralSoundness

open Generator History

namespace History.Timeline

variable {D T L n : ℕ} (C : Timeline D T L)

/-- Erasing the address proof and the padding cast does not change any field. -/
theorem row_eq (sp : C.Sparse) (pad : D + T ≤ n) (i : Fin (count T L)) :
    inputRow (C.instanceAt sp pad) i =
      ⟨C.ports (order T L i), (C.label (order T L i)).literal⟩ := by
  let r := order T L i
  have placement_eq := C.placement_list r
  rw [List.ofFn_eq_map] at placement_eq
  exact congrArg (fun ws ↦ Row.mk ws (C.label r).literal) placement_eq

/-- All four families are read in the order of the typed occurrences. -/
theorem rows_eq (sp : C.Sparse) (pad : D + T ≤ n) :
    inputRows (C.instanceAt sp pad) = List.ofFn fun i : Fin (count T L) ↦
      let r := order T L i
      Row.mk (C.ports r) (C.label r).literal := by
  rw [inputRows, List.ofFn_eq_map]
  exact List.map_congr_left fun i _ ↦ C.row_eq sp pad i

end History.Timeline

namespace Verifier.Plan

variable {d : ℕ} (P : Plan d) (K : ℕ) (sp : ∀ i, P.uses i ≤ 3)

/-- The printed binary data are exactly the canonical original Hamiltonian encoding. -/
theorem tape_eq : P.tape K = encodeInput (P.instanceAt K sp) := by
  rw [encodeInput_eq_inputBits, instanceAt, Timeline.rows_eq]
  rfl

/-- There are no scalar shortcuts available on the printed list. -/
theorem ports_pos (i : Fin (P.instanceAt K sp).M) :
    0 < ((P.instanceAt K sp).arity i).val :=
  (P.timeline K).positive_arity (P.timeline_sparse K sp) (P.fits K) i

/-- The gate count pays for all padded sites even when the header is in binary. -/
theorem size_le : P.qubits K ≤ 4 * (P.instanceAt K sp).M + 8 :=
  P.qubits_le K

end Verifier.Plan

end SpectralSoundness

end
