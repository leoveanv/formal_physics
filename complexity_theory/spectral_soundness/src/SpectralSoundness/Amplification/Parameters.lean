/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs

/-!
# Choosing the ceiling before the gain

Fix the locality bound k and the overlap bound Δ. The lazy walk degree, light-wire
cutoff and hard-deletion price depend only on those two numbers. They determine
a rational ceiling with integer reciprocal. Choosing a positive exponent j then
sets the gain parameter G to the j-th power of two.

The field cardinality absorbs the denominator of the averaged walk, and the number
of labels per role is that same integer. Only the soft price and resource bounds
use this large number. The quantities below are symbolic: expanding the numeral
for even one site's data width would be impractical.

* `cap` and `doublingExponent` fix the two threshold parameters.
* `fieldSize`, `copies`, `overlap` and `dataWidth` specify the packet dimensions.
-/

public section

namespace SpectralSoundness.Schedule

/-- Number of bits in a walk step. The extra factor two leaves half the degree for loops. -/
@[expose] def stepBits (k Δ : ℕ) : ℕ :=
  Nat.clog 2 (2 * (8 + (k - 1) * (Δ + 1)))

/-- Degree of the lazy walk including all padding loops. -/
@[expose] def degree (k Δ : ℕ) : ℕ := 2 ^ stepBits k Δ

/-- Reciprocal of the light-wire cutoff. -/
@[expose] def lightDenominator (k Δ : ℕ) : ℕ := 4 * k * degree k Δ

/-- The factor converting deletion mass to damaged ordered-pair mass. -/
@[expose] def damageFactor (Δ : ℕ) : ℕ := 2 + 4 * (Δ + 2)

/-- Reciprocal of the largest deletion mass used in the repair proof. -/
@[expose] def deletionDenominator (k Δ : ℕ) : ℕ :=
  2 * damageFactor Δ * lightDenominator k Δ

/-- Numerator in the variance estimate after substituting the lazy contraction. -/
@[expose] def varianceFactor (k Δ : ℕ) : ℕ := 40000 * degree k Δ - 2

/-- Price of a hard deletion, before division by the gain parameter. -/
@[expose] def hardPrice (k Δ : ℕ) : ℕ :=
  4 * k * (Δ + 1) * damageFactor Δ *
    (4 * varianceFactor k Δ * lightDenominator k Δ ^ 2 + 8)

/-- Reciprocal of the common ceiling. Neither the gain nor the instance is an argument. -/
@[expose] def capDenominator (k Δ : ℕ) : ℕ :=
  max (2 * deletionDenominator k Δ) (2 * (hardPrice k Δ + 1))

/-- The ceiling as an exact rational, suitable for specifying a promise threshold. -/
@[expose] def cap (k Δ : ℕ) : ℚ := 1 / (capDenominator k Δ : ℚ)

/-- Exponent of the first power of two sufficient to double below half the ceiling. -/
@[expose] def doublingExponent (k Δ : ℕ) : ℕ := Nat.clog 2 (2 * capDenominator k Δ)

/-- Bits needed for one element of the field with G times d to the G elements,
where G is the power of two with exponent j. -/
@[expose] def fieldBits (k Δ j : ℕ) : ℕ := j + 2 ^ j * stepBits k Δ

/-- Number of packet labels, a common denominator for all walk probabilities. -/
@[expose] def fieldSize (k Δ j : ℕ) : ℕ := 2 ^ fieldBits k Δ j

/-- The number of polynomial evaluations when any G suffice. -/
@[expose] def roles (j : ℕ) : ℕ := 2 * 2 ^ j - 1

/-- The coefficient of the surviving energy. This is paid in register width, not
in the deletion threshold. -/
@[expose] def softPrice (k Δ j : ℕ) : ℕ :=
  10 ^ 6 * k ^ 2 * roles j * (Δ + 1) * (Δ + 2) * fieldSize k Δ j ^ (k * 2 ^ j + 10)

/-- Maximum number of other checks meeting a physical occurrence. -/
@[expose] def overlap (k Δ j : ℕ) : ℕ := 2 * (Δ + 2 + fieldSize k Δ j ^ 2)

/-- Allocate a probe block to every available color, including any unused colors,
and one common reserve. The soft price is integral, so no rounding is necessary. -/
@[expose] def copies (k Δ j : ℕ) : ℕ :=
  1 + (overlap k Δ j + 1) * (2 ^ j * softPrice k Δ j)

/-- Number of data qubits at one site after repetition. The label and every one
of its payload registers use the same binary field alphabet. -/
@[expose] def dataWidth (k Δ j : ℕ) : ℕ :=
  copies k Δ j * roles j * fieldSize k Δ j * (fieldSize k Δ j + 1) * fieldBits k Δ j

end SpectralSoundness.Schedule

end
