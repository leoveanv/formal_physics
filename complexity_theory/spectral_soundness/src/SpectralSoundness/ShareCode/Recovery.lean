/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.ShareCode.Coefficients
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Reversible recovery from any threshold set of shares

Choose any `G` of the `2 * G - 1` distinct evaluation nodes. Interpolation identifies
strings on these roles with the full coefficient vector. On the other `G - 1` roles,
fixing the secret gives evaluation of the lower part followed by a
translation. Both changes of coordinates are bijective on all strings.

* `shareWord` evaluates the polynomial at all roles, independently of any recovery choice.
* `receivedEquiv` and `omittedEquiv` implement the two changes of coordinates.
* `recovery_eval` identifies the local permutation on every degree-below-`G` polynomial.
* `recoverWord` leaves omitted shares in place. By `recoverWord_shareWord` its output
  consists of the secret and two identical strings, parametrized bijectively by the
  lower coefficients. This is the basis identity used for coherent recovery.
-/

public section

namespace SpectralSoundness.ShareCode

open Polynomial

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] {G n : ℕ}

/-- Evaluation on a set of distinct nodes, with the size written as the degree bound
used by the caller. Its inverse is Lagrange interpolation. -/
@[expose] noncomputable def evaluationEquiv (z : ι ↪ F) (A : Finset ι) (hA : A.card = n) :
    degreeLT F n ≃ (A → F) := by
  subst n
  exact (Lagrange.funEquivDegreeLT (s := A) z.injective.injOn).toEquiv

/-- The cardinality transport in `evaluationEquiv` leaves every evaluation unchanged. -/
theorem evaluationEquiv_apply (z : ι ↪ F) (A : Finset ι) (hA : A.card = n)
    (p : degreeLT F n) (i : A) : evaluationEquiv z A hA p i = p.1.eval (z i) := by
  subst n
  rfl

variable (z : Fin (2 * G - 1) ↪ F) (hG : 2 ≤ G)
    (A : Finset (Fin (2 * G - 1))) (hA : A.card = G)

/-- Full evaluation string of the polynomial specified by the secret and lower slots. -/
@[expose] noncomputable def shareWord (s : F) (a : Fin (G - 1) → F) : Fin (2 * G - 1) → F :=
  fun i ↦ (polynomialEquiv F (G - 1) (s, a)).1.eval (z i)

include hA in
/-- Each threshold set leaves exactly as many roles as there are lower coefficients. -/
theorem card_omitted : Aᶜ.card = G - 1 := by
  rw [Finset.card_compl, Fintype.card_fin, hA]
  omega

/-- The received evaluations determine both the secret and all lower coefficients. -/
@[expose] noncomputable def receivedEquiv : F × (Fin (G - 1) → F) ≃ (A → F) :=
  (polynomialEquiv F (G - 1)).trans
    (evaluationEquiv z A (show A.card = G - 1 + 1 by omega))

/-- The received string is the restriction of the full word to the chosen roles. -/
theorem receivedEquiv_apply (s : F) (a : Fin (G - 1) → F) :
    receivedEquiv z hG A hA (s, a) = fun i : A ↦ shareWord z s a i := by
  funext i
  exact evaluationEquiv_apply z A _ _ i

/-- At fixed secret, the omitted evaluations are a permutation of the lower vectors:
first evaluate the lower part, then add the contribution of the secret. -/
@[expose] noncomputable def omittedEquiv (s : F) : (Fin (G - 1) → F) ≃ (↥Aᶜ → F) :=
  ((degreeLTEquiv F (G - 1)).symm.toEquiv.trans
    (evaluationEquiv z Aᶜ (card_omitted A hA))).trans
      (Equiv.addRight (fun i : ↥Aᶜ ↦ s * z i ^ (G - 1)))

/-- The translated evaluations are precisely the missing shares of the original word. -/
theorem omittedEquiv_apply (s : F) (a : Fin (G - 1) → F) :
    omittedEquiv z A hA s a = fun i : ↥Aᶜ ↦ shareWord z s a i := by
  funext i
  change evaluationEquiv z Aᶜ _ ((degreeLTEquiv F _).symm a) i +
    s * z i ^ (G - 1) = _
  rw [evaluationEquiv_apply, shareWord, eval_polynomialEquiv]

/-- Local basis permutation. Only the received registers are inputs; the missing
values are computed, not read from the other registers. -/
@[expose] noncomputable def recovery : (A → F) ≃ F × (↥Aᶜ → F) :=
  (receivedEquiv z hG A hA).symm.trans (Equiv.prodCongrRight (omittedEquiv z A hA))

/-- The local permutation computes the symbol and every missing share simultaneously. -/
theorem recovery_shareWord (s : F) (a : Fin (G - 1) → F) :
    recovery z hG A hA (fun i : A ↦ shareWord z s a i) =
      (s, fun i : ↥Aᶜ ↦ shareWord z s a i) := by
  rw [← receivedEquiv_apply z hG A hA, recovery, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.prodCongrRight_apply, omittedEquiv_apply]

/-- Recovery reads the designated coefficient for every polynomial of degree below
`G`, without a nonzero assumption on either the polynomial or its secret. -/
theorem recovery_eval (p : F[X]) (hp : p.degree < G) :
    recovery z hG A hA (fun i : A ↦ p.eval (z i)) =
      (p.coeff (G - 1), fun i : ↥Aᶜ ↦ p.eval (z i)) := by
  have hp' : p ∈ degreeLT F (G - 1 + 1) := by
    rwa [show G - 1 + 1 = G by omega, mem_degreeLT]
  -- Surjectivity includes polynomials whose actual degree is strictly below the secret slot.
  obtain ⟨⟨s, a⟩, he⟩ := (polynomialEquiv F (G - 1)).surjective ⟨p, hp'⟩
  have h : (polynomialEquiv F (G - 1) (s, a)).1 = p := congrArg Subtype.val he
  rw [← h, coeff_polynomialEquiv_top]
  exact recovery_shareWord z hG A hA s a

/-- On an arbitrary input string, the output is obtained by interpolating on exactly
the chosen nodes. No promise of a valid full word is needed. -/
theorem recovery_apply (y : A → F) :
    let p := (evaluationEquiv z A hA).symm y
    recovery z hG A hA y = (p.1.coeff (G - 1), fun i : ↥Aᶜ ↦ p.1.eval (z i)) := by
  intro p
  have he : (fun i : A ↦ p.1.eval (z i)) = y := by
    simp_rw [← evaluationEquiv_apply z A hA p]
    exact (evaluationEquiv z A hA).apply_symm_apply y
  exact (congrArg (recovery z hG A hA) he).symm.trans
    (recovery_eval z hG A hA p.1 (mem_degreeLT.mp p.2))

/-- Apply recovery on the selected registers and the identity on the complement,
grouping the computed and untouched strings next to one another. -/
@[expose] noncomputable def recoverWord :
    (Fin (2 * G - 1) → F) ≃ F × (↥Aᶜ → F) × (↥Aᶜ → F) := by
  let split := Equiv.piEquivPiSubtypeProd (· ∈ A) (fun _ ↦ F)
  let rest : {i // i ∉ A} ≃ ↥Aᶜ := Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)
  exact (split.trans ((recovery z hG A hA).prodCongr
    (rest.arrowCongr (Equiv.refl F)))).trans (Equiv.prodAssoc _ _ _)

/-- The last output register is literally the restriction of the input to omitted roles. -/
theorem recoverWord_apply (y : Fin (2 * G - 1) → F) :
    let r := recovery z hG A hA (fun i : A ↦ y i)
    recoverWord z hG A hA y = (r.1, r.2, fun i : ↥Aᶜ ↦ y i) :=
  rfl

/-- On an encoded basis word the two residual strings agree. For each symbol their
common value runs bijectively over the entire space of omitted strings. -/
theorem recoverWord_shareWord (s : F) (a : Fin (G - 1) → F) :
    recoverWord z hG A hA (shareWord z s a) =
      (s, omittedEquiv z A hA s a, omittedEquiv z A hA s a) := by
  simp only [recoverWord_apply, recovery_shareWord, omittedEquiv_apply]

end SpectralSoundness.ShareCode
