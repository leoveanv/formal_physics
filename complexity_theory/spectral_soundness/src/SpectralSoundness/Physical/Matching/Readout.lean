/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Physical.Matching.Sorted

/-!
# Comparing recovery records in a labeled sector

The global decoder recovers each wire from a sorted table. The activated projector
uses a single permutation on the physical site payload. Match them on the exposed
event before applying any logical test.

* `cloudSector_bit` equates the logical output with the reset of the physical symbol.
* `cloudSector_reference` matches the entire reference given equal recovery garbage
  and equal reset tags, retaining placement, spectators and the unused table.
  No agreement between recoveries on different role sets is needed.
-/

@[expose] public section

namespace SpectralSoundness.Physical.Plan

open State Packets

variable {N G B g : ℕ} {F I : Type} (p : Plan N G B g F I)
    [Field F] [DecidableEq F] (hG : 2 ≤ G)

-- Express both parts of the sorted readout using a separately indexed set of roles.
-- Changing that index is justified only by equality of the actual first prefixes.
private theorem readout_on_roles (L : Fin (2 * G - 1) → Finset F) (seed : F × F)
    (S : Finset (Fin (2 * G - 1))) (hS : S.card = G) (he : S = firstRoles p.slope L seed)
    (u : PayloadTable G F) (v : ↥S → F)
    (hu : ∀ j : S, u (j, requestedLabel p.slope seed j, seed.2) = v j) :
    let r := ShareCode.recovery p.slope hG S hS v
    let b := resetSymbol p.qubit 0 r.1
    let idle := fun d : {d // d ∉ Set.range (p.sortedAddress L seed)} ↦ u d
    p.sectorReadout hG L seed u =
      (b.1, Sum.inr (b.2, Function.extend Subtype.val r.2 (fun _ ↦ 0),
        Function.extend Subtype.val idle (fun _ ↦ 0))) := by
  subst S
  have hv : v = u ∘ p.sortedAddress L seed := funext fun j ↦ (hu j).symm
  subst v
  exact p.sectorReadout_available hG L seed hS u

variable (w : Fin N) (o : p.OtherSites w) (l : p.Labels w) (hl : p.Legal w l)
    (i : I) (seed : F × F) (ha : p.vertex_active w l hl i seed)

/-- The exact permutation underlying this activated physical test, before validity reset. -/
noncomputable abbrev vertexRecovery :=
  payloadRecovery p.slope hG (p.vertexRoles w l hl i seed)
    (p.card_vertexRoles w l hl i seed ha) (p.vertexAddress w l hl i seed)

variable (keep : Fin N → Finset (Fin N)) (target : p.Targets keep i)
    (ht : ∀ a, (target a).val.1 = w) (y z : p.Payload w)
    (hc : p.legalFor keep i (p.cloudSector w o l y))
    (hy : p.exposed keep i seed target (p.cloudSector w o l y))

include ht hc hy in
-- On this port recover exactly the local field symbol, with its computed missing shares.
private theorem cloudSector_readout (a : Fin (p.row i).arity) :
    let x := (p.row i).ports a
    let c := p.cloudSector w o l y x
    let L := p.componentLabels keep x c
    let u := p.sortedPayload keep x c
    let r := p.vertexRecovery hG w l hl i seed ha y
    let b := resetSymbol p.qubit 0 (r.1 a)
    let idle := fun d : {d // d ∉ Set.range (p.sortedAddress L seed)} ↦ u d
    p.sectorReadout hG L seed u =
      (b.1, Sum.inr (b.2, Function.extend Subtype.val (r.2.1 a) (fun _ ↦ 0),
        Function.extend Subtype.val idle (fun _ ↦ 0))) := by
  have he := congrFun (p.cloudSector_roles w o l y keep i seed target hl ht hy) a
  exact p.readout_on_roles hG _ seed (p.vertexRoles w l hl i seed a)
    (p.card_vertexRoles w l hl i seed ha a) he
    (p.sortedPayload keep _ (p.cloudSector w o l y ((p.row i).ports a)))
    (fun j ↦ y (p.vertexAddress w l hl i seed ⟨a, j⟩))
    (p.sortedPayload_vertexAddress w o l y keep hl i seed hc a
      (p.cloudSector_keep w keep i target ht a))

include ht hc hy in
/-- Each observed output bit comes from the same field recovery and validity reset. -/
theorem cloudSector_bit (a : Fin (p.row i).arity) :
    let x := (p.row i).ports a
    (p.successBasis keep x hG seed (p.cloudSector w o l y x)).1 =
      (resetSymbol p.qubit 0 ((p.vertexRecovery hG w l hl i seed ha y).1 a)).1 := by
  dsimp only
  rw [p.successBasis_apply keep _ hG seed _ (hc a),
    p.cloudSector_readout hG w o l hl i seed ha keep target ht y hc hy a]

include ht hc hy in
/-- Equal recovery garbage and equal reset tags force matching decoder references.
Valid symbols themselves are not part of this test. -/
theorem cloudSector_reference (a : Fin (p.row i).arity)
    (hr : (p.vertexRecovery hG w l hl i seed ha y).2 =
      (p.vertexRecovery hG w l hl i seed ha z).2)
    (hb : (resetSymbol p.qubit 0 ((p.vertexRecovery hG w l hl i seed ha y).1 a)).2 =
      (resetSymbol p.qubit 0 ((p.vertexRecovery hG w l hl i seed ha z).1 a)).2) :
    let x := (p.row i).ports a
    (p.successBasis keep x hG seed (p.cloudSector w o l y x)).2 =
      (p.successBasis keep x hG seed (p.cloudSector w o l z x)).2 := by
  let x := (p.row i).ports a
  obtain ⟨hc', hz⟩ := (p.cloudSector_event w o l y z keep i seed target).mp ⟨hc, hy⟩
  have hw := p.cloudSector_keep w keep i target ht a
  have hp := p.cloudSector_placement w o l z y keep x
  have he : p.componentLabels keep x (p.cloudSector w o l z x) =
      p.componentLabels keep x (p.cloudSector w o l y x) := by
    funext j
    rw [componentLabels, componentLabels, hp]
  -- Transfer equality of the physical idle payload to the sorted, padded table.
  have hu (d) (hd : d ∉ Set.range (p.vertexAddress w l hl i seed)) : y d = z d :=
    congrFun (congrArg Prod.snd hr) ⟨d, hd⟩
  have hu' := p.sortedPayload_idle w o l y z keep x hl i seed hu
    (congrFun (p.cloudSector_roles w o l y keep i seed target hl ht hy) a) (hc a)
  have hi :
      (fun d : {d // d ∉ Set.range
        (p.sortedAddress (p.componentLabels keep x (p.cloudSector w o l y x)) seed)} ↦
        p.sortedPayload keep x (p.cloudSector w o l y x) d) =
      (fun d : {d // d ∉ Set.range
        (p.sortedAddress (p.componentLabels keep x (p.cloudSector w o l y x)) seed)} ↦
        p.sortedPayload keep x (p.cloudSector w o l z x) d) :=
    funext fun d ↦ hu' d d.property
  change (p.successBasis keep x hG seed (p.cloudSector w o l y x)).2 =
    (p.successBasis keep x hG seed (p.cloudSector w o l z x)).2
  rw [p.successBasis_apply keep x hG seed _ (hc a),
    p.successBasis_apply keep x hG seed _ (hc' a),
    p.cloudSector_readout hG w o l hl i seed ha keep target ht y hc hy a,
    p.cloudSector_readout hG w o l hl i seed ha keep target ht z hc' hz a]
  have hs := p.spectators_cloudSector w o l y z keep x hw
  dsimp only [x] at hp he hi hs ⊢
  rw [he, hp, hs, hb, hr, hi]

end SpectralSoundness.Physical.Plan

end
