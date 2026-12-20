/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Amplification.Budget
public import SpectralSoundness.ShareCode.BinaryField
import Mathlib.Tactic.Positivity

/-!
# Binary field and evaluation points of the packet walk

The number of labels equals the common denominator of the endpoint distribution.
No field-element lookup needs an invalid symbol: every bit pattern of the prescribed
length denotes exactly one field element. A separate two-element inclusion identifies
the logical symbols. Recovering a symbol outside that image is a possible physical
event and must be charged to rejection.

* `alphabet` uses the first irreducible mask at the scheduled bit length.
* `slopes` selects the first distinct masks in numerical order, including zero.
* `qubit` uses the masks zero and one independently of the placement of packets.
-/

public section

namespace SpectralSoundness.Schedule

/-- A positive exponent gives at least two copies in the walk-length parameter. -/
theorem gain_ge_two {j : ℕ} (hj : 0 < j) : 2 ≤ 2 ^ j :=
  Nat.le_self_pow hj.ne' _

/-- Every label has nonzero bit length; even the length-one walk uses the base degree. -/
theorem fieldBits_pos (k Δ j : ℕ) : 0 < fieldBits k Δ j := by
  have hd : 0 < stepBits k Δ := by
    apply Nat.clog_pos (by decide : 1 < 2)
    omega
  unfold fieldBits
  positivity

/-- Every field contains the two input symbols. -/
theorem fieldSize_ge_two (k Δ j : ℕ) : 2 ≤ fieldSize k Δ j :=
  Nat.le_self_pow (fieldBits_pos k Δ j).ne' _

/-- The finite search cannot fail, so the bit-mask selector needs no default. -/
theorem modulus_found (k Δ j : ℕ) : (leastModulus (fieldBits k Δ j)).isSome := by
  obtain ⟨m, hm, _⟩ := exists_leastModulus _ (fieldBits_pos k Δ j)
  rw [hm]
  rfl

/-- First irreducible mask at this degree. The selector is the deterministic search
used by the field arithmetic, not an arbitrary abstract choice of a finite field. -/
@[expose] def modulus (k Δ j : ℕ) : ℕ :=
  (leastModulus (fieldBits k Δ j)).get (modulus_found k Δ j)

/-- The selected mask comes from the successful search at exactly this bit length. -/
theorem modulus_spec (k Δ j : ℕ) :
    leastModulus (fieldBits k Δ j) = some (modulus k Δ j) :=
  (Option.some_get (modulus_found k Δ j)).symm

/-- Field alphabet shared by all wires, roles and packets for a fixed choice of bounds. -/
abbrev alphabet (k Δ j : ℕ) :=
  GF (fieldBits_pos k Δ j) (modulus_spec k Δ j)

/-- Binary coordinates of a field element. -/
@[expose] noncomputable def index (k Δ j : ℕ) : alphabet k Δ j ≃ Fin (fieldSize k Δ j) :=
  (gfEquiv (fieldBits_pos k Δ j) (modulus_spec k Δ j)).symm

/-- The selected field has exactly as many elements as there are packet slots per role. -/
theorem card_alphabet (k Δ j : ℕ) : Fintype.card (alphabet k Δ j) = fieldSize k Δ j :=
  (Fintype.card_congr (index k Δ j)).trans (Fintype.card_fin _)

/-- Assign a different slope to each role. No nonzero condition is required. -/
@[expose] noncomputable def slopes (k Δ j : ℕ) : Fin (roles j) ↪ alphabet k Δ j :=
  (Fin.castLEEmb (roles_le_fieldSize k Δ j)).trans (index k Δ j).symm.toEmbedding

/-- The two logical basis symbols are the first two masks. -/
@[expose] noncomputable def qubit (k Δ j : ℕ) : Fin 2 ↪ alphabet k Δ j :=
  (Fin.castLEEmb (fieldSize_ge_two k Δ j)).trans (index k Δ j).symm.toEmbedding

/-- Reading off a role's slope returns its original integer index. -/
theorem index_slopes (k Δ j : ℕ) (i : Fin (roles j)) :
    (index k Δ j (slopes k Δ j i)).val = i.val := by
  simp only [slopes, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.apply_symm_apply]
  rfl

/-- Projecting a legal recovered symbol to its integer mask reads the original bit. -/
theorem index_qubit (k Δ j : ℕ) (i : Fin 2) :
    (index k Δ j (qubit k Δ j i)).val = i.val := by
  simp only [qubit, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    Equiv.apply_symm_apply]
  rfl

end SpectralSoundness.Schedule

end
