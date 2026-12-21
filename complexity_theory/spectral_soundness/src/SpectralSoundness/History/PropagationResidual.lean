/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.History.PropagationBlocks
public import SpectralSoundness.History.Projectors

/-!
# The work residual of a physical propagation term

Each local block contributes one half the squared norm of the guarded difference.
After the leg adjoints select the two endpoint patterns, the local work action
is precisely the slice of the placed gate. Summing the local squared norms restores
the full work norm, with no promise on the amplitudes.

* `local_form` computes the expectation of the residual Gram matrix.
* `embedded_form` leaves only the sum over the omitted clock bits.
-/

public section

namespace SpectralSoundness.History.Propagation

open Hamiltonian Matrix Finset
open scoped Matrix

variable {a D T : ℕ}

-- Use a complex equality first so that the scalar one half is moved just once.
private theorem square {A : Type} [Fintype A] (x : A → ℂ) :
    star x ⬝ᵥ x = (weight x : ℂ) := by
  rw [weight, Complex.ofReal_sum, dotProduct]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- The factor one half comes from the actual local projector, before any normalization. -/
theorem local_form (U : QuditOperator 2 (Fin a)) (l r : Bool)
    (u : Work (a + span l r) → ℂ) :
    (star u ⬝ᵥ propagation U l r *ᵥ u).re = weight (residual U l r *ᵥ u) / 2 := by
  rw [propagation, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, square, smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, Complex.ofReal_re]

variable (g : Fin a ↪ Fin D) (U : QuditOperator 2 (Fin a))
    (l r : Bool) (s : Fin (span l r) ↪ Fin T) (v : Work (D + T) → ℂ)

-- With both spectators held fixed, the adjoint clock legs read the two physical slices.
private theorem paired_leg (c : Rest g) (d : Rest s) (b : Fin 2) :
    (leg a l r b)ᴴ *ᵥ (fun z ↦ v (paired g s (z, (c, d)))) =
      fun x ↦ v (Fin.append (fill g x c) (fill s (pattern l r b) d)) := by
  funext x
  rw [leg_adjoint_mulVec, paired_append]

-- Spectators on the work side are the same in the identity and gate terms.
private theorem paired_residual (c : Rest g) (d : Rest s) :
    residual U l r *ᵥ (fun z ↦ v (paired g s (z, (c, d)))) =
      fun x ↦ ((fun w ↦ v (Fin.append w (fill s (pattern l r 1) d))) -
        embedOperator g U *ᵥ (fun w ↦ v (Fin.append w (fill s (pattern l r 0) d))))
          (fill g x c) := by
  rw [residual, sub_mulVec, ← mulVec_mulVec, paired_leg, paired_leg]
  funext x
  rw [Pi.sub_apply, Pi.sub_apply, embed_action]

-- Sum over all spectator and active work bits, keeping the clock fixed.
private theorem weight_fill (x : Work D → ℂ) :
    weight x = ∑ c : Rest g, weight (fun i ↦ x (fill g i c)) := by
  unfold weight
  rw [← (wireBasis (q := 2) g).symm.sum_comp, Fintype.sum_prod_type_right]
  rfl

/-- The full expectation is a sum of work residuals indexed by spectator clock words.
The two port equations specify the physical work-first ordering, not a state constraint. -/
theorem embedded_form (p : Fin (a + span l r) ↪ Fin (D + T))
    (work : ∀ j, p (Fin.castAdd (span l r) j) = Fin.castAdd T (g j))
    (clock : ∀ j, p (Fin.natAdd a j) = Fin.natAdd D (s j)) :
    (star v ⬝ᵥ embedOperator p (propagation U l r) *ᵥ v).re =
      (∑ d : Rest s, weight ((fun w ↦ v (Fin.append w (fill s (pattern l r 1) d))) -
        embedOperator g U *ᵥ (fun w ↦ v (Fin.append w (fill s (pattern l r 0) d))))) / 2 := by
  rw [paired_expectation g s p work clock, sum_div]
  refine sum_congr rfl fun d _ ↦ ?_
  rw [weight_fill g, sum_div]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [local_form, paired_residual]

end SpectralSoundness.History.Propagation

end
