/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Positive.Promotion
public import SpectralSoundness.Generator.Interpret
import SpectralSoundness.PositiveCompleteness

/-!
# Apply the comparison after giving each scalar a port

The old scalar-identity shortcut is not a small-energy test. Instead the interpreter
here reads the promoted language, with a unary check on the private wire of each
scalar occurrence. The minimum in the bounds is still that of the original input.

* `promoted_packet_bounds` composes the two-sided estimate with the semantic adapter.
  The clocked program starts on the promoted list. Its site budget includes the added
  wires; there is no assertion of an integrated bit program for the preprocessing.
-/

public section

namespace SpectralSoundness.Input

open Generator Schedule

/-- Giving each scalar a private port preserves the original density, so the same
two-sided estimate holds for every list after this preprocessing. -/
theorem promoted_packet_bounds {k Δ n j : ℕ} (hk : 2 ≤ k) (hn : 3 ≤ n) (hj : 0 < j)
    {Γ : LocalLiteralLanguage} (H : InputHamiltonianSpec Γ k Δ n) :
    let o := generated (promoteScalars H hk) hj
    let u := groundEnergy (inputHamiltonian H) / H.M
    o.sites ≤ 4 * (n + H.M) ∧
      (cap k Δ : ℝ) * min ((↑(2 ^ j : ℕ) : ℝ) * u) 1 ≤ o.energy ∧
      o.energy ≤ (copies k Δ j : ℝ) * (fieldSize k Δ j : ℝ) ^ 2 / 2 * u := by
  intro o u
  obtain ⟨_, _, _, _, _, sites, _, _, _, lower, upper⟩ :=
    positive_packet_amplification hk (hn.trans (Nat.le_add_right n H.M)) hj
      (promoteScalars H hk) (promoteScalars_arity_pos H hk)
  rw [normalizedEnergy_promoteScalars] at lower upper
  exact ⟨sites, lower, upper⟩

end SpectralSoundness.Input

end
