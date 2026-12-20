/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Precision
public import SpectralSoundness.State.Validity
public import Mathlib.Data.Fintype.Inv

/-!
# Local matrix syntax and dimension-only precision bounds

An input address specifies an occurrence and two local basis vectors. Repeated reads of
an address use the same complex entry. Neither the number of occurrences nor any global
Hilbert space enters the arithmetic bounds.

* `ProjectorAddress.value` gives the exact substitution. Its unit-disk bound follows
  from contractivity on a single basis vector.
* `EntryBound` propagates a width factor and an error budget together. A proof of
  `MatrixTemplate.Within` pays for every entry, hence for the operator after charging
  just the dimension of the output table.
* `MatrixTemplate.pullback`, `tensor` and `recoveryTest` select entries by basis labels.
  `invalidReject` pads only the pass event with zeroes, never the rejection event.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

open scoped Matrix Matrix.Norms.L2Operator Kronecker

variable {α ι κ X G J : Type}

/-- An address in the original local tables. The basis type may vary with the occurrence. -/
structure ProjectorAddress (A : J → Type) where
  /-- Occurrence, not a deduplicated literal. -/
  row : J
  /-- Output basis vector in local port order. -/
  out : A row
  /-- Input basis vector in the same order. -/
  src : A row

namespace ProjectorAddress

variable {A : J → Type} [∀ j, Fintype (A j)]
  (P : ∀ j, {M : Matrix (A j) (A j) ℂ // IsOrthogonalProjector M})

/-- The semantic input to substitution, without embedding a row on all sites. -/
def value (a : ProjectorAddress A) : ℂ := (P a.row).val a.out a.src

/-- All addressed coefficients satisfy the exact-input hypothesis of the guard estimate. -/
theorem norm_value_le (a : ProjectorAddress A) : ‖value P a‖ ≤ 1 := by
  classical
  let M := (P a.row).val
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := A a.row) M
  let x : EuclideanSpace ℂ (A a.row) := PiLp.single 2 a.src 1
  have hm : IsStarProjection M :=
    (State.isOrthogonalProjector_iff_isStarProjection M).mp (P a.row).property
  have he : T x a.out = value P a := by
    change (M *ᵥ Pi.single a.src 1) a.out = _
    rw [Matrix.mulVec_single_one]
    rfl
  rw [← he]
  refine (PiLp.norm_apply_le (T x) a.out).trans ((T.le_opNorm x).trans ?_)
  rw [show ‖x‖ = 1 by rw [PiLp.norm_single, norm_one], mul_one]
  exact IsStarProjection.norm_le M hm

end ProjectorAddress

/-- Upper bounds for one expression, shared across all choices of literal addresses. -/
structure EntryBound where
  /-- Multiplier of one more than the input magnitude bit budget. -/
  width : ℕ
  /-- Absolute error amplification before the matrix dimension loss. -/
  budget : ℕ

namespace EntryBound

/-- An original complex coefficient, also allowing approximations of modulus two. -/
def literal : EntryBound := ⟨1, 2⟩

/-- Constant zero or one, both with unit denominator. -/
def unit : EntryBound := ⟨0, 1⟩

/-- The reduced numerator bounds the absolute value; the denominator also costs bits. -/
def rational (q : ℚ) : EntryBound := ⟨Nat.clog 2 (max q.num.natAbs q.den), q.num.natAbs⟩

/-- A sum needs an extra bit for the carry. The error contributions add. -/
def add (a b : EntryBound) : EntryBound := ⟨a.width + b.width + 1, a.budget + b.budget⟩

/-- Two real products contribute to each component and two terms to the error. -/
def mul (a b : EntryBound) : EntryBound :=
  ⟨2 * (a.width + b.width) + 1, 2 * a.budget * b.budget⟩

/-- Subtracting from an identity entry costs only one more addition. -/
def complement (a : EntryBound) : EntryBound := unit.add a

/-- The additive guard for a local output table of dimension d. -/
def guard (a : EntryBound) (d : ℕ) : ℕ := Nat.clog 2 (d * a.budget)

end EntryBound

namespace LiteralExpr

/-- Simultaneous width and guard invariant for a scalar subtree. -/
def Within (e : LiteralExpr α) (a : EntryBound) : Prop :=
  e.widthFactor ≤ a.width ∧ e.budget ≤ a.budget

variable {e f : LiteralExpr α} {a b : EntryBound}

/-- A missing coefficient may be filled with zero at any budget. -/
theorem within_zero (a : EntryBound) : Within (.rat (α := α) 0) a := by
  simp [Within, widthFactor, budget]

/-- Boolean masks need no extra magnitude bits. -/
theorem within_one : Within (.rat (α := α) 1) .unit := by
  simp [Within, widthFactor, budget, EntryBound.unit]

/-- Reduced rational constants pay only for their own numerator and denominator. -/
theorem within_rat (q : ℚ) : Within (.rat (α := α) q) (.rational q) := ⟨le_rfl, le_rfl⟩

/-- Addition preserves both estimates with the sum cost. -/
theorem Within.add (he : e.Within a) (hf : f.Within b) : (e.add f).Within (a.add b) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add he.1 hf.1) _, Nat.add_le_add he.2 hf.2⟩

/-- Negation only changes signs. -/
theorem Within.neg (he : e.Within a) : e.neg.Within a := he

/-- Multiplication preserves both estimates with the product cost. -/
theorem Within.mul (he : e.Within a) (hf : f.Within b) : (e.mul f).Within (a.mul b) :=
  ⟨Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add he.1 hf.1)) _,
    Nat.mul_le_mul (Nat.mul_le_mul_left _ he.2) hf.2⟩

end LiteralExpr

namespace MatrixTemplate

variable {T : MatrixTemplate α ι} {U : MatrixTemplate α κ} {a b : EntryBound}

/-- The same entry estimates must hold at all row and column labels. -/
def Within (T : MatrixTemplate α ι) (a : EntryBound) : Prop :=
  ∀ i j, (T.entry i j).Within a

/-- Expose the substitution rule for reasoning about individual coefficients. -/
theorem eval_apply (T : MatrixTemplate α ι) (v : α → ℂ) (i j : ι) :
    T.eval v i j = (T.entry i j).eval v := rfl

section Bounds

variable [Fintype ι]

/-- The common entry width bounds the worst-case array multiplier. -/
theorem Within.width_le (h : T.Within a) : T.maxEntry LiteralExpr.widthFactor ≤ a.width :=
  Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ (h i j).1

/-- A bound on the local dimension suffices; no count of input sites is charged. -/
theorem Within.guard_le (h : T.Within a) {d : ℕ} (hd : Fintype.card ι ≤ d) :
    T.guardBits ≤ a.guard d := by
  apply Nat.clog_mono_right
  exact Nat.mul_le_mul hd (Finset.sup_le fun i _ ↦ Finset.sup_le fun j _ ↦ (h i j).2)

omit [Fintype ι] in
/-- The rational output fits a linear width budget uniform over the allowed tables. -/
theorem Within.fits_evalRat (h : T.Within a) {w : α → RatPair} {bits : ℕ}
    (hw : ∀ i, (w i).fits bits) (i j : ι) :
    (T.evalRat w i j).fits (a.width * (bits + 1)) :=
  ((T.entry i j).fits_evalRat w bits hw).mono (Nat.mul_le_mul_right _ (h i j).1)

/-- The dimension-only guard can replace the actual guard even at zero requested bits. -/
theorem Within.norm_evalRat_sub_eval_le [DecidableEq ι] (h : T.Within a) {d : ℕ}
    (hd : Fintype.card ι ≤ d) (p : ℕ) {v : α → ℂ} {w : α → RatPair}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ i, ‖(w i).toComplex - v i‖ ≤ dyadicError (p + a.guard d)) :
    ‖(T.evalRat w).map RatPair.toComplex - T.eval v‖ ≤ dyadicError p := by
  apply T.norm_evalRat_sub_eval_le p hv
  intro i
  refine (hw i).trans ?_
  unfold dyadicError
  simp only [← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_left (h.guard_le hd) p))

end Bounds

/-- Read the original complex entry at each of the supplied addresses. -/
def input (addr : ι → ι → α) : MatrixTemplate α ι := ⟨fun i j ↦ .input (addr i j)⟩

/-- Substitution respects the port ordering given by the address table. -/
theorem eval_input (addr : ι → ι → α) (v : α → ℂ) :
    (input addr).eval v = Matrix.of fun i j ↦ v (addr i j) := rfl

/-- Copying an address does not change the cost of the corresponding entry. -/
theorem within_input (addr : ι → ι → α) : (input addr).Within .literal :=
  fun _ _ ↦ ⟨le_rfl, le_rfl⟩

/-- Select one occurrence from a heterogeneous family of original projectors. -/
def projector (A : J → Type) (j : J) : MatrixTemplate (ProjectorAddress A) (A j) :=
  input fun x y ↦ ⟨j, x, y⟩

/-- Reading that occurrence returns its exact local matrix, including off-diagonal phases. -/
theorem eval_projector {A : J → Type} [∀ j, Fintype (A j)]
    (P : ∀ j, {M : Matrix (A j) (A j) ℂ // IsOrthogonalProjector M}) (j : J) :
    (projector A j).eval (ProjectorAddress.value P) = (P j).val := rfl

/-- The number of occurrences does not enter the literal estimate. -/
theorem within_projector (A : J → Type) (j : J) : (projector A j).Within .literal :=
  within_input _

/-- A table of real rational coefficients, with no reads of the input. -/
def rational (q : ι → ι → ℚ) : MatrixTemplate α ι := ⟨fun i j ↦ .rat (q i j)⟩

/-- Rational constants enter complex arithmetic by the canonical cast. -/
theorem eval_rational (q : ι → ι → ℚ) (v : α → ℂ) :
    (rational q).eval v = Matrix.of fun i j ↦ (q i j : ℂ) := rfl

/-- A uniform bound on the reduced fractions suffices for the whole constant table. -/
theorem within_rational (q : ι → ι → ℚ)
    (hw : ∀ i j, (EntryBound.rational (q i j)).width ≤ a.width)
    (hb : ∀ i j, (EntryBound.rational (q i j)).budget ≤ a.budget) :
    (rational (α := α) q).Within a := fun i j ↦ ⟨hw i j, hb i j⟩

/-- The inactive test rejects nothing. -/
def zero : MatrixTemplate α ι := rational fun _ _ ↦ 0

/-- Inactive tests make a zero contribution under every substitution. -/
theorem eval_zero (v : α → ℂ) : (zero (ι := ι)).eval v = 0 := by
  ext i j
  exact Rat.cast_zero

/-- Zero may be used in place of any active template at the same bound. -/
theorem within_zero (a : EntryBound) : (zero (α := α) (ι := ι)).Within a :=
  fun _ _ ↦ LiteralExpr.within_zero _

/-- Identity on a local factor, including spectator registers. -/
def identity [DecidableEq ι] : MatrixTemplate α ι :=
  rational fun i j ↦ if i = j then 1 else 0

/-- The Kronecker delta gives the identity exactly. -/
theorem eval_identity [DecidableEq ι] (v : α → ℂ) : (identity (ι := ι)).eval v = 1 := by
  ext i j
  simp only [identity, eval_rational, Matrix.of_apply, Matrix.one_apply, apply_ite Rat.cast,
    Rat.cast_one, Rat.cast_zero]

/-- Dimension does not affect the scalar cost of an identity entry. -/
theorem within_identity [DecidableEq ι] : (identity (α := α) (ι := ι)).Within .unit := by
  intro i j
  change LiteralExpr.Within (.rat (if i = j then 1 else 0)) _
  split
  · exact LiteralExpr.within_one
  · exact LiteralExpr.within_zero _

/-- Subtract two local tables entrywise. -/
def sub (T U : MatrixTemplate α ι) : MatrixTemplate α ι :=
  ⟨fun i j ↦ .add (T.entry i j) (.neg (U.entry i j))⟩

/-- Subtraction introduces no rounding at the symbolic level. -/
theorem eval_sub (T U : MatrixTemplate α ι) (v : α → ℂ) :
    (T.sub U).eval v = T.eval v - U.eval v := by
  ext i j
  exact (sub_eq_add_neg _ _).symm

/-- The addition estimate also covers subtraction. -/
theorem Within.sub {S : MatrixTemplate α ι} (h : T.Within a) (k : S.Within b) :
    (T.sub S).Within (a.add b) := fun i j ↦ (h i j).add (k i j).neg

/-- Exchange passing and rejecting, without any spectral decision. -/
def complement [DecidableEq ι] (T : MatrixTemplate α ι) : MatrixTemplate α ι := identity.sub T

/-- Complementation is subtraction from the identity, not scalar subtraction at every entry. -/
theorem eval_complement [DecidableEq ι] (T : MatrixTemplate α ι) (v : α → ℂ) :
    T.complement.eval v = 1 - T.eval v := by rw [complement, eval_sub, eval_identity]

/-- Complementation charges only the fixed identity cost. -/
theorem Within.complement [DecidableEq ι] (h : T.Within a) :
    T.complement.Within a.complement := within_identity.sub h

/-- Use a second copy of the same rejection entry to form its reflection. -/
def reflection [DecidableEq ι] (T : MatrixTemplate α ι) : MatrixTemplate α ι :=
  T.complement.sub T

/-- The reflection is identity on passes and negated identity on rejections. -/
theorem eval_reflection [DecidableEq ι] (T : MatrixTemplate α ι) (v : α → ℂ) :
    T.reflection.eval v = 1 - (2 : ℂ) • T.eval v := by
  rw [reflection, eval_sub, eval_complement, two_smul, sub_sub]

/-- Reflection needs one extra subtraction beyond the pass operator. -/
theorem Within.reflection [DecidableEq ι] (h : T.Within a) :
    T.reflection.Within (a.complement.add a) := h.complement.sub h

/-- Read a local matrix after permuting the basis of its input and output. -/
def pullback (T : MatrixTemplate α ι) (e : κ ≃ ι) : MatrixTemplate α κ :=
  ⟨fun i j ↦ T.entry (e i) (e j)⟩

/-- Pulling a test back uses the forward map on both basis indices. -/
theorem eval_pullback (T : MatrixTemplate α ι) (e : κ ≃ ι) (v : α → ℂ) :
    (T.pullback e).eval v = (T.eval v).submatrix e e := rfl

/-- No arithmetic is needed for a change of basis by permutation. -/
theorem Within.pullback (h : T.Within a) (e : κ ≃ ι) : (T.pullback e).Within a :=
  fun i j ↦ h (e i) (e j)

/-- Transport a template in the forward direction of a basis equivalence. -/
def reindex (T : MatrixTemplate α ι) (e : ι ≃ κ) : MatrixTemplate α κ := T.pullback e.symm

/-- Forward transport agrees with the matrix reindexing convention. -/
theorem eval_reindex (T : MatrixTemplate α ι) (e : ι ≃ κ) (v : α → ℂ) :
    (T.reindex e).eval v = Matrix.reindex e e (T.eval v) := rfl

/-- Reindexing preserves the uniform entry estimates. -/
theorem Within.reindex (h : T.Within a) (e : ι ≃ κ) : (T.reindex e).Within a :=
  h.pullback e.symm

/-- Kronecker product in the ordered pair basis. -/
def tensor (T : MatrixTemplate α ι) (U : MatrixTemplate α κ) : MatrixTemplate α (ι × κ) :=
  ⟨fun i j ↦ .mul (T.entry i.1 j.1) (U.entry i.2 j.2)⟩

/-- Each coefficient is the product of the two indicated local coefficients. -/
theorem eval_tensor (T : MatrixTemplate α ι) (U : MatrixTemplate α κ) (v : α → ℂ) :
    (T.tensor U).eval v = T.eval v ⊗ₖ U.eval v := rfl

/-- Tensoring needs no contraction over intermediate basis labels. -/
theorem Within.tensor (h : T.Within a) (k : U.Within b) : (T.tensor U).Within (a.mul b) :=
  fun i j ↦ (h i.1 j.1).mul (k i.2 j.2)

/-- Act on recovered symbols and leave all garbage registers intact. -/
def recoveryTest [DecidableEq G] (T : MatrixTemplate α ι) (ρ : X ≃ ι × G) :
    MatrixTemplate α X := (T.tensor identity).pullback ρ

/-- The recovery permutation is applied before the test and undone after it. -/
theorem eval_recoveryTest [DecidableEq G] (T : MatrixTemplate α ι) (ρ : X ≃ ι × G)
    (v : α → ℂ) : (T.recoveryTest ρ).eval v = State.recoveryTest ρ (T.eval v) := by
  rw [recoveryTest, eval_pullback, eval_tensor, eval_identity, State.recoveryTest]

/-- Garbage dimensions affect the table size but not its scalar arithmetic. -/
theorem Within.recoveryTest [DecidableEq G] (h : T.Within a) (ρ : X ≃ ι × G) :
    (T.recoveryTest ρ).Within (a.mul .unit) := (h.tensor within_identity).pullback ρ

section Inclusion

variable [Fintype ι] [DecidableEq κ]

/-- Extend an event by zero outside a basis inclusion. Only table indices are inspected. -/
def pad (T : MatrixTemplate α ι) (e : ι ↪ κ) : MatrixTemplate α κ :=
  ⟨fun i j ↦ if hi : i ∈ Set.range e then
    if hj : j ∈ Set.range e then
      T.entry (e.invOfMemRange ⟨i, hi⟩) (e.invOfMemRange ⟨j, hj⟩)
    else .rat 0
  else .rat 0⟩

/-- The executable lookup is conjugation by the rectangular basis inclusion. -/
theorem eval_pad (T : MatrixTemplate α ι) (e : ι ↪ κ) (v : α → ℂ) :
    (T.pad e).eval v = State.basisInclusion e * T.eval v * (State.basisInclusion e)ᴴ := by
  classical
  ext i j
  by_cases hi : i ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨y, rfl⟩ := hj
      simp only [eval_apply, pad, Set.mem_range_self, dite_true,
        Function.Embedding.right_inv_of_invOfMemRange, Matrix.mul_apply,
        Matrix.conjTranspose_apply, State.basisInclusion_apply, e.injective.eq_iff,
        apply_ite star, star_one, star_zero, ite_mul, mul_ite, one_mul, zero_mul,
        mul_one, mul_zero, Fintype.sum_ite_eq]
    · have hne (y : ι) : j ≠ e y := fun h ↦ hj ⟨y, h.symm⟩
      simp only [eval_apply, pad, Set.mem_range_self, dite_true, hj, dite_false,
        LiteralExpr.eval, Rat.cast_zero, Matrix.mul_apply, Matrix.conjTranspose_apply,
        State.basisInclusion_apply, hne, ite_false, star_zero, mul_zero, Finset.sum_const_zero]
  · have hne (x : ι) : i ≠ e x := fun h ↦ hi ⟨x, h.symm⟩
    simp only [eval_apply, pad, hi, dite_false, LiteralExpr.eval, Rat.cast_zero,
      Matrix.mul_apply, State.basisInclusion_apply, hne, ite_false, zero_mul,
      Finset.sum_const_zero]

/-- Looking up a valid entry or inserting a zero preserves the scalar cost. -/
theorem Within.pad (h : T.Within a) (e : ι ↪ κ) : (T.pad e).Within a := by
  intro i j
  unfold MatrixTemplate.pad
  dsimp only
  split
  · split
    · exact h _ _
    · exact LiteralExpr.within_zero _
  · exact LiteralExpr.within_zero _

variable [DecidableEq ι]

/-- Reject the complement of the embedded pass space, including every invalid symbol. -/
def invalidReject (T : MatrixTemplate α ι) (e : ι ↪ κ) : MatrixTemplate α κ :=
  (T.complement.pad e).complement

/-- Even off the logical image this denotes the physical invalid-rejecting operator. -/
theorem eval_invalidReject (T : MatrixTemplate α ι) (e : ι ↪ κ) (v : α → ℂ) :
    (T.invalidReject e).eval v = State.invalidReject e (T.eval v) := by
  rw [invalidReject, eval_complement, eval_pad, eval_complement, State.invalidReject]

/-- Inclusion itself is free, while the two changes between pass and reject cost additions. -/
theorem Within.invalidReject (h : T.Within a) (e : ι ↪ κ) :
    (T.invalidReject e).Within a.complement.complement :=
  (h.complement.pad e).complement

end Inclusion

end MatrixTemplate

end SpectralSoundness.Reduction

end
