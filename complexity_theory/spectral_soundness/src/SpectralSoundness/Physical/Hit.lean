/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Exposure
import SpectralSoundness.Physical.Exposure.Choices
import SpectralSoundness.Physical.Exposure.Fibers

/-!
# Cost of exposing every requested packet

For each available label sector, index the possible placements of the requested
packets by one retained slot for each port and each selected rank. Each profile is
obtained from the designated targets by simultaneous swaps. The projected amplitudes
are invariant and readout transports the placement in the reference, so all profiles
have identical cost. Different profiles occupy disjoint reference columns, even
after applying the logical projector. Hence their costs add without cross terms.

* `available_eq_prod_mul_exposed` gives the exact product of slot counts, with no
  conditioning on positive mass and no independence assumption on the input.
* `available_le_exposed` charges at most B for each of the G requests per port.
-/

public section

namespace SpectralSoundness.Physical.Plan

open Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

section Exchanges

variable (keep : Fin N → Finset (Fin N)) (i : I)

-- Injectivity of the ports lets each operand specify an action on its own wire.
-- Every other wire must remain unchanged because it was not projected.
private theorem exists_row_action
    (f : ∀ a, p.SlotAction keep ((p.row i).ports a)) :
    ∃ σ : ∀ x, p.SlotAction keep x,
      (∀ a, σ ((p.row i).ports a) = f a) ∧
      ∀ x, x ∉ Set.range (p.row i).ports → σ x = fun _ _ ↦ Equiv.refl _ := by
  have he (x : Fin N) : ∃ t : p.SlotAction keep x,
      (∀ a, ∀ h : (p.row i).ports a = x, t = h ▸ f a) ∧
      (x ∉ Set.range (p.row i).ports → t = fun _ _ ↦ Equiv.refl _) := by
    by_cases hx : x ∈ Set.range (p.row i).ports
    · obtain ⟨a, rfl⟩ := hx
      refine ⟨f a, ?_, fun hn ↦ (hn ⟨a, rfl⟩).elim⟩
      intro b h
      obtain rfl := (p.row i).ports.injective h
      rfl
    · exact ⟨fun _ _ ↦ Equiv.refl _, fun a h ↦ (hx ⟨a, h⟩).elim, fun _ ↦ rfl⟩
  choose σ hσ using he
  exact ⟨σ, fun a ↦ (hσ _).1 a rfl, fun x ↦ (hσ x).2⟩

variable [Field F] [DecidableEq F] (seed : F × F)
    (target : p.Targets keep i)

-- The profile is indexed by rank, not by the identity of the selected role. In each
-- sector exchange the slot at that rank with the target on that particular role.
private theorem hitProfile_eq_preimage (v : p.HitProfile keep i) :
    ∃ σ : ∀ x, p.SlotAction keep x,
      (∀ x, x ∉ Set.range (p.row i).ports → σ x = fun _ _ ↦ Equiv.refl _) ∧
      p.hitProfile keep i seed target v =
        p.exposed keep i seed target ∘ p.permuteWord keep σ := by
  let f := fun (a : Fin (p.row i).arity) (l : Fin (2 * G - 1) → Finset F) j ↦
    Equiv.swap (target a) (slotByRank (target a) (v a) (firstRoles p.slope l seed) j)
  obtain ⟨σ, hσ, hid⟩ := p.exists_row_action keep i f
  refine ⟨σ, hid, ?_⟩
  funext c
  have hl : p.labelSets keep (p.permuteWord keep σ c) = p.labelSets keep c :=
    funext (p.componentLabels_permuteWord keep σ c)
  unfold Function.comp exposed hitProfile available
  rw [hl]
  refine congrArg (_ ∧ ·) ?_
  apply propext
  refine forall_congr' fun a ↦ forall_congr' fun j ↦ forall_congr' fun _ ↦ ?_
  let x := (p.row i).ports a
  change _ ↔ (p.permuteCloud keep x (σ x) (c x) j (target a)).1 = _
  rw [permuteCloud_apply, hσ a]
  simp only [f, Equiv.swap_apply_left]
  rfl

end Exchanges

variable [Field F] [Fintype F] [DecidableEq F] {E : Type} [Fintype E]
    (keep : Fin N → Finset (Fin N)) (i : I) (hG : 2 ≤ G) (seed : F × F)
    (target : p.Targets keep i)

/-- For a selected role all retained slots have the same cost after sorting. The full
available cost is therefore the exposed cost times the product of the numbers of
possible locations, even for an entangled state with zero-weight sectors. -/
theorem available_eq_prod_mul_exposed (φ : Matrix p.Word E ℂ) (hφ : p.rowPass keep i * φ = φ) :
    p.successCost keep i hG seed (p.restrictWord (p.available keep i seed) φ) =
      (∏ a, ((p.componentSlots keep ((p.row i).ports a)).card : ℝ) ^ G) *
        p.successCost keep i hG seed (p.restrictWord (p.exposed keep i seed target) φ) := by
  let part := p.hitProfile keep i seed target
  have : Nonempty (p.HitProfile keep i) := ⟨fun a _ ↦ target a⟩
  have hpart := p.exists_record_part keep i hG seed (p.available keep i seed) part
    (fun _ _ h ↦ h.1) (fun c _ ↦ p.exists_hitProfile keep i seed target c)
    (p.hitProfile_unique keep i seed target hG)
  rw [p.successCost_partition keep i hG seed _ part hφ hpart]
  -- Reindex the entire reference, including records from wires outside this row.
  have he (v : p.HitProfile keep i) :
      p.successCost keep i hG seed (p.restrictWord (part v) φ) =
        p.successCost keep i hG seed (p.restrictWord (p.exposed keep i seed target) φ) := by
    obtain ⟨σ, hid, hp⟩ := p.hitProfile_eq_preimage keep i seed target v
    rw [show part v = _ from hp]
    exact p.successCost_permuteWord keep i hG seed σ hid hφ _
  simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_pi_const, Fintype.card_coe, Nat.cast_pow]

omit [Field F] [DecidableEq F] [Fintype F] in
-- A retained set is a subset of a full B-slot cloud, independently on each port.
private theorem prod_slot_le :
    (∏ a, ((p.componentSlots keep ((p.row i).ports a)).card : ℝ) ^ G) ≤
      (B : ℝ) ^ ((p.row i).arity * G) := by
  calc
    _ ≤ ∏ _ : Fin (p.row i).arity, (B : ℝ) ^ G := by
      refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a _ ↦ ?_
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      apply Nat.cast_le.mpr
      exact (Finset.card_le_univ _).trans_eq (card_cloudSlots p.count p.rowSum _)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- Charging the available branch to one designated placement costs at most one
factor of B per selected role of each operand. No other wires need to pass. -/
theorem available_le_exposed (φ : Matrix p.Word E ℂ) (hφ : p.rowPass keep i * φ = φ) :
    p.successCost keep i hG seed (p.restrictWord (p.available keep i seed) φ) ≤
      (B : ℝ) ^ ((p.row i).arity * G) *
        p.successCost keep i hG seed (p.restrictWord (p.exposed keep i seed target) φ) := by
  rw [p.available_eq_prod_mul_exposed keep i hG seed target φ hφ]
  refine mul_le_mul_of_nonneg_right (p.prod_slot_le keep i) ?_
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end SpectralSoundness.Physical.Plan

end
