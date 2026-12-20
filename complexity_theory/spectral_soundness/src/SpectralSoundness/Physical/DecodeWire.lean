/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Component
public import SpectralSoundness.Packets.Roles
public import SpectralSoundness.ShareCode.Recovery
public import SpectralSoundness.State.Reset
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Option

/-!
# An unconditional decoding isometry for a cloud

The first measurement has two orthogonal records. A heavy wire always fails. For a
light wire the two amplitudes are the component projection and its complement. Failure
returns qubit zero with the entire failed word as reference. On success we separate the
measured label sets, the placements and the spectators from the sorted payload.

* `sectorRecovery` reads one field register at each of the first G available roles.
  Interpolation is a permutation on all strings, not just codewords.
* `sectorReadout` resets a shortage with the entire payload in the record. Otherwise it
  uses the measured symbol reset, which never copies a valid logical value.
* `successBasis` is injective because sorting is reversible with the placement retained.
* `decodeWire_isometry` adds the two complementary projections after cancelling the
  injective change of basis. In particular it never conditions on a successful outcome.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open Packets State
open scoped Matrix

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)

/-- Payloads in role, label, register order. Absent labels carry no input data. -/
abbrev PayloadTable (G : ℕ) (F : Type) := Fin (2 * G - 1) × F × F → F

/-- A shortage retains the whole table. A recovery keeps the validity tag, the computed
missing evaluations and the untouched field registers, padded to fixed address spaces. -/
abbrev ReadoutReference (G : ℕ) (F : Type) :=
  PayloadTable G F ⊕ Option F × (Fin (2 * G - 1) → F) × PayloadTable G F

section Readout

variable [Field F] [DecidableEq F] (hG : 2 ≤ G)
    (labels : Fin (2 * G - 1) → Finset F) (seed : F × F)

/-- A role in the selected prefix reads register b of packet a plus its slope times b. -/
def sortedAddress :
    ↥(firstRoles p.slope labels seed) ↪ Fin (2 * G - 1) × F × F where
  toFun j := (j, requestedLabel p.slope seed j, seed.2)
  inj' _ _ h := Subtype.ext (congrArg Prod.fst h)

/-- Every requested register in the sorted table is a real surviving payload, including
when the prefix is too short. No padded field symbol is used as a share. -/
theorem exists_sortedAddress_slot (keep : Fin N → Finset (Fin N)) (x : Fin N) (c : p.Cloud x)
    (hc : ∀ j, Function.Injective (p.componentPlacement keep x c j))
    (j : firstRoles p.slope (p.componentLabels keep x c) seed) :
    ∃ s : p.componentSlots keep x,
      (c j s).1 = requestedLabel p.slope seed j ∧
      p.sortedPayload keep x c (p.sortedAddress (p.componentLabels keep x c) seed j) =
        (c j s).2 seed.2 := by
  have hj := (mem_availableRoles ..).mp (firstRoles_subset p.slope _ seed j.property)
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hj
  refine ⟨s, hs, ?_⟩
  change p.sortedPayload keep x c (j, requestedLabel p.slope seed j, seed.2) = _
  rw [← hs, p.sortedPayload_apply keep x c j (hc j)]

variable (ha : (firstRoles p.slope labels seed).card = G)

/-- Split off exactly the requested shares, then recover the symbol and omitted evaluations.
The second part of the garbage contains every original register outside that selection. -/
noncomputable def sectorRecovery :
    PayloadTable G F ≃ F × (↥(firstRoles p.slope labels seed)ᶜ → F) ×
      ({a // a ∉ Set.range (p.sortedAddress labels seed)} → F) :=
  ((splitSlots (p.sortedAddress labels seed) F).trans
    ((ShareCode.recovery p.slope hG _ ha).prodCongr (Equiv.refl _))).trans
      (Equiv.prodAssoc _ _ _)

/-- The interpolation input is the restriction to the requested registers, with no
comparison to, or use of, a different set of roles on a malformed word. -/
theorem sectorRecovery_apply (u : PayloadTable G F) :
    let r := p.sectorRecovery hG labels seed ha u
    (r.1, r.2.1) = ShareCode.recovery p.slope hG _ ha (u ∘ p.sortedAddress labels seed) :=
  rfl

/-- Keep the two garbage words at their original indices. Padding embeds the varying
complements into one reference type without recording any of the selected inputs. -/
noncomputable def recoveryRecord (u : PayloadTable G F) :
    (Fin (2 * G - 1) → F) × PayloadTable G F :=
  let r := p.sectorRecovery hG labels seed ha u
  (Function.extend Subtype.val r.2.1 (fun _ ↦ 0),
    Function.extend Subtype.val r.2.2 (fun _ ↦ 0))

/-- Below threshold, return zero with the entire payload as reference. Otherwise the
qubit and its validity tag depend only on the recovered symbol, with a common tag for
both legal qubit values. -/
noncomputable def sectorReadout : PayloadTable G F ↪ Fin 2 × ReadoutReference G F := by
  by_cases h : (firstRoles p.slope labels seed).card = G
  · refine ⟨fun u ↦
      let b := resetSymbol p.qubit 0 (p.sectorRecovery hG labels seed h u).1
      (b.1, Sum.inr (b.2, p.recoveryRecord hG labels seed h u)), ?_⟩
    intro u v huv
    simp only [Prod.mk.injEq, Sum.inr.injEq, recoveryRecord] at huv
    -- Removing the padding and undoing the symbol reset reconstructs the recovery output.
    apply (p.sectorRecovery hG labels seed h).injective
    refine Prod.ext ((resetSymbol p.qubit 0).injective (Prod.ext huv.1 huv.2.1)) ?_
    exact Prod.ext (Function.extend_injective Subtype.val_injective _ huv.2.2.1)
      (Function.extend_injective Subtype.val_injective _ huv.2.2.2)
  · exact ⟨fun u ↦ (0, Sum.inl u), fun _ _ e ↦ Sum.inl.inj (congrArg Prod.snd e)⟩

/-- A shortage is a reset, retaining every input amplitude in its own record. -/
theorem sectorReadout_unavailable (hu : (firstRoles p.slope labels seed).card ≠ G)
    (u : PayloadTable G F) :
    p.sectorReadout hG labels seed u = (0, Sum.inl u) := by
  simp only [sectorReadout, dite_eq_right hu]
  rfl

/-- At threshold the remaining measurement is exactly the qubit reset, with
the interpolation garbage unchanged by the reset. -/
theorem sectorReadout_available (u : PayloadTable G F) :
    let b := resetSymbol p.qubit 0 (p.sectorRecovery hG labels seed ha u).1
    p.sectorReadout hG labels seed u =
      (b.1, Sum.inr (b.2, p.recoveryRecord hG labels seed ha u)) := by
  simp only [sectorReadout, dite_eq_left ha]
  rfl

/-- On legal symbols the tag is constant, preserving coherent superpositions. -/
theorem sectorReadout_valid (u : PayloadTable G F) (b : Fin 2)
    (hb : (p.sectorRecovery hG labels seed ha u).1 = p.qubit b) :
    p.sectorReadout hG labels seed u =
      (b, Sum.inr (none, p.recoveryRecord hG labels seed ha u)) := by
  rw [p.sectorReadout_available hG labels seed ha, hb, resetSymbol_apply_image]

/-- A symbol outside the qubit subspace resets to zero but survives in a distinct tag. -/
theorem sectorReadout_invalid (u : PayloadTable G F)
    (hb : (p.sectorRecovery hG labels seed ha u).1 ∉ Set.range p.qubit) :
    p.sectorReadout hG labels seed u =
      (0, Sum.inr (some (p.sectorRecovery hG labels seed ha u).1,
        p.recoveryRecord hG labels seed ha u)) := by
  rw [p.sectorReadout_available hG labels seed ha, resetSymbol_apply_of_notMem _ _ hb]

end Readout

section Success

variable (keep : Fin N → Finset (Fin N)) (x : Fin N)

/-- The successful branch records the sector separately from placements and spectators.
The left summand extends the basis map to collisions, whose projected amplitudes vanish. -/
abbrev SuccessReference :=
  p.Cloud x ⊕ (Fin (2 * G - 1) → Finset F) ×
    (Fin (2 * G - 1) → ↥(p.componentSlots keep x) → F) ×
    (Fin (2 * G - 1) → {s // s ∉ p.componentSlots keep x} → F × (F → F)) ×
    ReadoutReference G F

/-- Enumerate the finite records once, independently of the seed and measurement. -/
instance [Fintype F] [DecidableEq F] : Fintype (p.SuccessReference keep x) := by
  unfold SuccessReference
  infer_instance

/-- Left and right tags separate the projection failure from every successful sector. -/
abbrev WireReference := p.Cloud x ⊕ p.SuccessReference keep x

variable [Field F] [DecidableEq F] (hG : 2 ≤ G) (seed : F × F)

/-- Sort the kept payloads and process a single seed. Distinct placements and sectors
remain orthogonal even if they give the same recovered symbol. -/
noncomputable def successBasis : p.Cloud x ↪ Fin 2 × p.SuccessReference keep x := by
  classical
  refine ⟨fun c ↦
    if ∀ j, Function.Injective (p.componentPlacement keep x c j) then
      let l := p.componentLabels keep x c
      let r := p.sectorReadout hG l seed (p.sortedPayload keep x c)
      (r.1, Sum.inr (l, p.componentPlacement keep x c, p.spectators keep x c, r.2))
    else (0, Sum.inl c), ?_⟩
  intro c d h
  dsimp only at h
  split at h <;> split at h <;>
    simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq, Sum.inr_ne_inl, Sum.inl_ne_inr,
      and_false, true_and] at h
  · rename_i hc _
    -- Equal sector records force the same readout map before we compare payloads.
    obtain ⟨hb, hl, hp, he, hr⟩ := h
    rw [hl] at hb hr
    exact p.cloud_ext_of_sorted keep x hc hp he
      ((p.sectorReadout hG _ seed).injective (Prod.ext hb hr))
  · exact h

/-- In a legal sector the only operation on the sorted data is the fixed-label readout. -/
theorem successBasis_apply (c : p.Cloud x)
    (hc : ∀ j, Function.Injective (p.componentPlacement keep x c j)) :
    let l := p.componentLabels keep x c
    let r := p.sectorReadout hG l seed (p.sortedPayload keep x c)
    p.successBasis keep x hG seed c =
      (r.1, Sum.inr (l, p.componentPlacement keep x c, p.spectators keep x c, r.2)) := by
  simp only [successBasis, Function.Embedding.coeFn_mk, ite_eq_left hc]

end Success

section Branches

variable {X R : Type} [Fintype X] [DecidableEq X]

/-- Pair the failure word with a fixed qubit; a success retains the output of the
specified basis injection. The outer sum tag distinguishes these records. -/
def branchBasis (s : X ↪ Fin 2 × R) : X ⊕ X ↪ Fin 2 × (X ⊕ R) where
  toFun := Sum.elim (fun x ↦ (0, Sum.inl x)) (fun x ↦ ((s x).1, Sum.inr (s x).2))
  inj' := by
    rintro (x | x) (y | y) h <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, and_false, true_and] at h ⊢
    · exact h
    · exact s.injective (Prod.ext h.1 h.2)

variable [Fintype R] [DecidableEq (Fin 2 × (X ⊕ R))]

-- Both blocks are kept. Their Gram matrices are the two complementary projections.
private theorem branch_isometry (s : X ↪ Fin 2 × R) {P : Matrix X X ℂ}
    (h : IsStarProjection P) :
    let U := basisInclusion (branchBasis s) * Matrix.fromRows (1 - P) P
    Uᴴ * U = 1 := by
  have hp : Pᴴ = P := h.isSelfAdjoint.star_eq
  have hq : (1 - P)ᴴ = 1 - P := h.one_sub.isSelfAdjoint.star_eq
  dsimp only
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (basisInclusion _)ᴴ,
    basisInclusion_conjTranspose_mul_self, Matrix.one_mul,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows,
    hp, hq, h.isIdempotentElem.eq, h.one_sub.isIdempotentElem.eq, sub_add_cancel]

end Branches

variable [Field F] [Fintype F] [DecidableEq F] (hG : 2 ≤ G)
    (heavy : Finset (Fin N)) (keep : Fin N → Finset (Fin N)) (seed : F × F) (x : Fin N)

/-- Heavy wires have zero pass space; a light wire uses precisely its component test. -/
noncomputable def decoderPass : Matrix (p.Cloud x) (p.Cloud x) ℂ :=
  if x ∈ heavy then 0 else p.componentAccept keep x

omit [Field F] in
/-- The all-fail measurement is also projective, so the dilation works uniformly. -/
theorem isStarProjection_decoderPass : IsStarProjection (p.decoderPass heavy keep x) := by
  unfold decoderPass
  split
  · exact IsStarProjection.zero _
  · exact p.isStarProjection_componentAccept keep x

open scoped Classical in
/-- Local dilation with no postselection. The failure block resets the wire even if its
input was entangled with the other clouds or the old reference. -/
noncomputable def decodeWire : Matrix (Fin 2 × p.WireReference keep x) (p.Cloud x) ℂ :=
  let P := p.decoderPass heavy keep x
  basisInclusion (branchBasis (p.successBasis keep x hG seed)) * Matrix.fromRows (1 - P) P

/-- The cloud decoder is trace-preserving for every seed, not only after averaging. -/
theorem decodeWire_isometry :
    (p.decodeWire hG heavy keep seed x)ᴴ * p.decodeWire hG heavy keep seed x = 1 := by
  classical
  exact branch_isometry (p.successBasis keep x hG seed)
    (p.isStarProjection_decoderPass heavy keep x)

/-- Exact failure rows: zero qubit with the full complementary amplitude, and no
amplitude at the opposite qubit even when the measurement fails only partially. -/
theorem decodeWire_failure (b : Fin 2) (c d : p.Cloud x) :
    p.decodeWire hG heavy keep seed x (b, Sum.inl c) d =
      if b = 0 then (1 - p.decoderPass heavy keep x) c d else 0 := by
  classical
  by_cases hb : b = 0 <;>
    simp only [decodeWire, Matrix.mul_apply, Fintype.sum_sum_type, basisInclusion_apply,
      branchBasis, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
      Sum.inl.injEq, Sum.inl_ne_inr, hb, and_false, true_and, false_and, ite_false, ite_true,
      Matrix.fromRows_apply_inl, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq,
      Finset.sum_const_zero, add_zero]

open scoped Classical in
/-- Heavy wires bypass all data-dependent readout: the reference receives the input word
unchanged and the output is always the reset qubit. -/
theorem decodeWire_heavy (hx : x ∈ heavy) (z : Fin 2 × p.WireReference keep x) (d : p.Cloud x) :
    p.decodeWire hG heavy keep seed x z d = if z = (0, Sum.inl d) then 1 else 0 := by
  simp only [decodeWire, decoderPass, ite_eq_left hx, sub_zero, Matrix.mul_apply,
    Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
    Matrix.zero_apply, Matrix.one_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_ite,
    mul_one, Fintype.sum_ite_eq', basisInclusion_apply]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Each success row at the image of a basis word has exactly its projected amplitude.
No squaring or tracing of the payload occurs in this identity. -/
theorem decodeWire_success (c d : p.Cloud x) :
    let y := p.successBasis keep x hG seed c
    p.decodeWire hG heavy keep seed x (y.1, Sum.inr y.2) d = p.decoderPass heavy keep x c d := by
  classical
  let e := branchBasis (p.successBasis keep x hG seed)
  change p.decodeWire hG heavy keep seed x (e (Sum.inr c)) d = _
  rw [decodeWire, Matrix.mul_apply, Fintype.sum_eq_single (Sum.inr c)]
  · rw [basisInclusion_apply, ite_eq_left rfl, one_mul, Matrix.fromRows_apply_inr]
  · intro a ha
    rw [basisInclusion_apply, ite_eq_right (fun h ↦ ha (e.injective h.symm)), zero_mul]

/-- Every other output address is identically zero. Together with the failure and success
rows this describes the whole matrix, not just its columns on a code space. -/
theorem decodeWire_eq_zero_of_notMem (z : Fin 2 × p.WireReference keep x)
    (hz : z ∉ Set.range (branchBasis (p.successBasis keep x hG seed))) (d : p.Cloud x) :
    p.decodeWire hG heavy keep seed x z d = 0 := by
  classical
  rw [decodeWire, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [basisInclusion_apply, ite_eq_right (fun h ↦ hz ⟨a, h.symm⟩), zero_mul]

/-- In a light wire's legal sector the retained label sets and placement select a single
reference block. Its amplitudes come from the component projector on the original input. -/
theorem decodeWire_mul_sector {E : Type*} (hx : x ∉ heavy) (ψ : Matrix (p.Cloud x) E ℂ)
    (c : p.Cloud x) (hc : ∀ j, Function.Injective (p.componentPlacement keep x c j)) (e : E) :
    let l := p.componentLabels keep x c
    let r := p.sectorReadout hG l seed (p.sortedPayload keep x c)
    (p.decodeWire hG heavy keep seed x * ψ)
      (r.1, Sum.inr (Sum.inr (l, p.componentPlacement keep x c, p.spectators keep x c, r.2))) e =
      (p.componentAccept keep x * ψ) c e := by
  have h := p.decodeWire_success hG heavy keep seed x c
  simp only [p.successBasis_apply keep x hG seed c hc, decoderPass, ite_eq_right hx] at h
  simp only [Matrix.mul_apply, h]

end SpectralSoundness.Physical.Plan

end
