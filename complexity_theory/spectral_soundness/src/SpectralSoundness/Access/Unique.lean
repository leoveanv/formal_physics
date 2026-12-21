/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Access.Rule

/-!
# Uniqueness of a local decision

* `positions_unique` uses each requested label at its selected role to
  identify an actual slot. Two addresses satisfying this test agree.
* `rule_unique` then identifies the reply bits. If the threshold is not
  met, both descriptions must give the same inactive decision.

There is no selection of a preferred address in a duplicate-label sector.
The color check itself handles such a sector by immediate rejection.
-/

public section

namespace SpectralSoundness.Access

open Compute
variable {a G B : ℕ} {F : Type} [Field F] [DecidableEq F] {m : Mask a B}
    {z : Fin (2 * G - 1) ↪ F} {l : Labels G B F} {seed : F × F}

omit [DecidableEq F] in
/-- Each selected port and role has a unique address under the matching condition. -/
theorem positions_unique {R : Fin a → Finset (Fin (2 * G - 1))}
    {f g : (Σ i, ↥(R i)) ↪ Position G B F}
    (hf : correctPositions z m l seed R f) (hg : correctPositions z m l seed R g) : f = g := by
  apply Function.Embedding.ext
  rintro ⟨i, j⟩
  obtain ⟨b, h, hb⟩ := hf i j
  obtain ⟨c, k, hc⟩ := hg i j
  rw [h, k, (hc b).mpr ((hb b).mp rfl)]

/-- The mask determines the full constant-or-fetch decision, without knowing
the global locations of copies of the input word. -/
theorem rule_unique {hG : 2 ≤ G} {q : Fin 2 ↪ F} {x y : Payload G B F} {u v : Bits}
    (hu : rule z hG q m l seed x y u) (hv : rule z hG q m l seed x y v) : u = v := by
  rcases hu with ⟨ha, rfl⟩ | ⟨ha, f, hf, rfl⟩ <;>
    rcases hv with ⟨hb, rfl⟩ | ⟨hb, g, hg, rfl⟩
  · rfl
  · exact (ha hb).elim
  · exact (hb ha).elim
  · rw [positions_unique hf hg]

end SpectralSoundness.Access

end
