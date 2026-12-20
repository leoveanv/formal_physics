/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.Host.WitnessRecovery
public import CombinatorialSoundness.SwapSampler.Host.Completeness
public import CombinatorialSoundness.SwapSampler.Resources
public import CombinatorialSoundness.SwapSampler.InputViolation
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting rejected occurrences on the swap-sampler host

For a unit output state below the cap, the intact component supplies one nonzero active
witness. A term rejecting that witness touches an inaccessible source. Counting incidences
therefore bounds the number of rejected terms by the number of inaccessible sources times
`din + 1`. The same configuration determines both the witness and the missing addresses.

There are two ways to use the count. The Rayleigh quotient bounds the active ground
energy. Alternatively, lifting to the original register preserves the rejected indices,
so their number bounds `inputMinimumViolatedWeight H * H.M`. Both arguments keep the
original denominator, including scalar zeros.

The missing fraction is at most `3168 * ε ≤ 1 / 8` for violation fraction `ε` below the
cap. Sampling contracts its contribution by `64 * (31 / 32) ^ (2 * p)`. Since the number
of padded indices is at most `4 * k * H.M`, the common normalization costs
`4 * 64 * 3168 = 811008`. Uniform host weights identify the occurrence fraction with
the actual violated weight, and the walk schedule gives the logarithmic gain.

## Main declarations

- `witness_energy_le` bounds active energy using the rejected set.
- `host_soundness_uniform` gives the pre-schedule estimate for input energy.
- `host_no_soundness` gives the decoded host guarantee for input energy.
- `host_minimum_soundness` gives the decoded host guarantee for input violated weight.
-/

public section

namespace CombinatorialSoundness.SwapSampler

open Hamiltonian Complexity
open scoped Matrix

noncomputable section

section Energy

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

-- Any orthogonal projector satisfies `⟨v, P v⟩ ≤ ‖v‖²` because `1 - P` is an orthogonal projector.
private theorem expectation_le_norm {ι : Type} [Fintype ι] (P : HostProj ι)
    (v : EuclideanSpace ℂ ι) : (star ⇑v ⬝ᵥ (P.1 *ᵥ ⇑v)).re ≤ ‖v‖ ^ 2 := by
  classical
  have hn := projector_expectation_nonneg (hostCompl P).2 ⇑v
  change 0 ≤ (star ⇑v ⬝ᵥ ((1 - P.1) *ᵥ ⇑v)).re at hn
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re] at hn
  have hI : IsOrthogonalProjector (1 : Matrix ι ι ℂ) := ⟨Matrix.isHermitian_one, one_mul _⟩
  have he := projector_expectation hI ⇑v
  rw [Matrix.one_mulVec] at he
  rw [he, Complex.ofReal_re] at hn
  exact sub_nonneg.mp hn

-- A nonzero witness `φ` annihilated by every active projector outside `E` bounds
-- `groundEnergy (activeHamiltonian H) ≤ E.card` via the Rayleigh quotient.
private theorem active_energy_of_kernel (φ : (Fin (activeWires H).length → Fin 2) → ℂ)
    (hφ : φ ≠ 0) (E : Finset (Fin (nonemptyIndices H).length))
    (hE : ∀ i ∉ E, (activeProjector H i).1 *ᵥ φ = 0) :
    groundEnergy (activeHamiltonian H) ≤ E.card := by
  classical
  let v : EuclideanSpace ℂ _ := WithLp.toLp 2 φ
  have hv : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr ((WithLp.toLp_eq_zero 2).ne.mpr hφ)) _
  apply le_of_mul_le_mul_right _ hv
  apply (groundEnergy_rayleigh (activeHamiltonian H) v).trans
  change (star φ ⬝ᵥ ((∑ i, (1 : ℝ) • (activeProjector H i).1) *ᵥ φ)).re ≤ _
  simp only [one_smul, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  calc
    _ ≤ ∑ i : Fin (nonemptyIndices H).length, if i ∈ E then ‖v‖ ^ 2 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ E
      · rw [ite_eq_left hi]; exact expectation_le_norm (activeProjector H i) v
      · simp [hi, hE i hi]
    _ = _ := by simp [nsmul_eq_mul]

-- Each active wire belongs to at most `din + 1` input terms, so any set `E` of terms touching a
-- bad source set `I` satisfies `E.card ≤ (din + 1) * I.card`.
private theorem touched_count {N : ℕ} (ha : (activeWires H).length ≤ N) (I : Finset (Fin N))
    (E : Finset (Fin (nonemptyIndices H).length))
    (htouch : ∀ j ∈ E, ∃ l,
      (reindexedPlace H ((nonemptyIndices H).get j) l).castLE ha ∈ I) :
    E.card ≤ (din + 1) * I.card := by
  classical
  let get : Fin (nonemptyIndices H).length ↪ Fin H.M :=
    ⟨_, List.nodup_iff_injective_get.mp (nonemptyIndices_nodup H)⟩
  let Q := Finset.univ.filter fun q : Fin (activeWires H).length ↦ q.castLE ha ∈ I
  let F (q : Fin (activeWires H).length) :=
    Finset.univ.filter fun i : Fin H.M ↦ activeWire H q ∈ termWires H i
  have hQ : Q.card ≤ I.card := by
    rw [← Finset.card_map (Fin.castLEEmb ha) (s := Q)]
    apply Finset.card_le_card
    rintro q hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
    exact (Finset.mem_filter.mp hr).2
  have hsub : E.map get ⊆ Q.biUnion F := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨l, hl⟩ := htouch j hj
    refine Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_map.mpr ⟨l, Finset.mem_univ _, ?_⟩⟩⟩
    exact (DFunLike.congr_fun (reindexedPlace_trans H (get j)) l).symm
  have h := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul Q F (din + 1)
    (fun q _ ↦ incident_count_le H _))
  rw [Finset.card_map, Nat.mul_comm] at h
  exact h.trans (Nat.mul_le_mul_left _ hQ)

private theorem dataTerm_index (j : Fin (nonemptyIndices H).length) :
    let i := (nonemptyIndices H).get j
    (dataTerms H)[j.val]? = some ⟨(H.arity i).val, reindexedPlace H i, retainedLiteral H j⟩ :=
  by simp [dataTerms]

-- The Rayleigh quotient bounds the ground energy by the rejected count.
open Classical in
private theorem active_energy_le_count
    (φ : (Fin (activeWires H).length → Fin 2) → ℂ) (hφ : φ ≠ 0) :
    groundEnergy (activeHamiltonian H) ≤
      ((Finset.univ.filter fun j ↦ (activeProjector H j).1 *ᵥ φ ≠ 0).card : ℝ) := by
  apply active_energy_of_kernel H φ hφ
  intro j hj
  by_contra hh
  exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)

-- Keep the witness and the incidence estimate together, before passing to any energy.
open Classical in
private theorem witness_rejection_count (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    (ψ : (hostShape k n H).Config → ℂ) (x : (hostShape k n H).Config) (hx : ψ x ≠ 0)
    {ht : 0 < (hostShape k n H).t} {B C : Finset (Fin (hostShape k n H).V)}
    (hC : IntactHostComponent (hostShape k n H).t ht B C) (hc : 2 ≤ C.card)
    (pass : let g := hostShape k n H
      letI : NeZero g.V := ⟨(Nat.mul_pos ht ht).ne'⟩
      letI : NeZero g.b := ⟨(by change max 2 _ ≠ 0; omega)⟩
      ∀ j ∈ C, ∀ tag, HostPasses g (dataTerms H) j tag ψ) :
    let g := hostShape k n H
    let hs := (host_coding H hJ hN).side_pos
    ∃ φ : (Fin (activeWires H).length → Fin 2) → ℂ, φ ≠ 0 ∧
      (Finset.univ.filter fun j ↦ (activeProjector H j).1 *ᵥ φ ≠ 0).card ≤
        (din + 1) * (inaccessible g.side hs g.p (missingBuckets g C x)).card := by
  classical
  let g := hostShape k n H
  have coding := host_coding H hJ hN
  have hb : 2 ≤ g.b := le_max_left ..
  let : NeZero g.b := ⟨by omega⟩
  let : NeZero g.V := ⟨(Nat.mul_pos ht ht).ne'⟩
  let : NeZero g.L := ⟨by have := coding.lanes_ge; change 4 ≤ g.L at this; omega⟩
  let : NeZero g.d := ⟨by have := coding.bits_ge; change 2 ≤ g.d at this; omega⟩
  let I := inaccessible g.side coding.side_pos g.p (missingBuckets g C x)
  obtain ⟨φ, hφ, hk⟩ := common_witness_extraction (g := g) hC hc hb pass hx coding.side_pos
    coding.active_le rfl (le_max_right ..)
  let E := Finset.univ.filter fun j ↦ (activeProjector H j).1 *ᵥ φ ≠ 0
  have touch (j) (hj : j ∈ E) : ∃ l,
      (reindexedPlace H ((nonemptyIndices H).get j) l).castLE coding.active_le ∈ I := by
    by_contra! hall
    let i := (nonemptyIndices H).get j
    apply (Finset.mem_filter.mp hj).2
    apply hk j (H.arity i).val (reindexedPlace H i) (retainedLiteral H j)
      (Nat.le_of_lt_succ (H.arity i).isLt)
    · exact dataTerm_index H j
    · intro l
      by_contra hn
      exact hall l ((mem_inaccessible coding.side_pos _ _ _).mpr hn)
  exact ⟨φ, hφ, touched_count H coding.active_le I E touch⟩

/-- Active ground-energy upper bound from an intact passing component: given any nonzero branch
`ψ x ≠ 0` of a state passing all checks on `C`, `groundEnergy (activeHamiltonian H)` is at most
`(din + 1)` times the number of inaccessible padded sources relative to `missingBuckets g C x`. -/
theorem witness_energy_le (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    (ψ : (hostShape k n H).Config → ℂ) (x : (hostShape k n H).Config) (hx : ψ x ≠ 0)
    {ht : 0 < (hostShape k n H).t} {B C : Finset (Fin (hostShape k n H).V)}
    (hC : IntactHostComponent (hostShape k n H).t ht B C) (hc : 2 ≤ C.card)
    (pass : let g := hostShape k n H
      letI : NeZero g.V := ⟨(Nat.mul_pos ht ht).ne'⟩
      letI : NeZero g.b := ⟨(by change max 2 _ ≠ 0; omega)⟩
      ∀ j ∈ C, ∀ tag, HostPasses g (dataTerms H) j tag ψ) :
    let g := hostShape k n H
    let hs := (host_coding H hJ hN).side_pos
    groundEnergy (activeHamiltonian H) ≤
      ((din + 1 : ℕ) : ℝ) * (inaccessible g.side hs g.p (missingBuckets g C x)).card := by
  obtain ⟨φ, hφ, hcount⟩ := witness_rejection_count H hJ hN ψ x hx hC hc pass
  exact (active_energy_le_count H φ hφ).trans (by exact_mod_cast hcount)

end Energy

section Soundness

variable {Γ : LocalLiteralLanguage} {k din n : ℕ}

-- Combine `u * M ≤ D * I`, `I ≤ N * (64 * (31 / 32) ^ (2 * p) * (3168 * ε))`, and
-- `N ≤ 4 * (K * M)` into the explicit lower bound on `ε` (`4 * 64 * 3168 = 811008`).
private theorem normalize_sparse {u ε M N I K D : ℝ} (p : ℕ) (hM : 0 < M)
    (hK : 0 < K) (hD : 0 < D) (hε : 0 ≤ ε) (henergy : u * M ≤ D * I)
    (hbad : I ≤ N * (64 * (31 / 32 : ℝ) ^ (2 * p) * (3168 * ε))) (hpad : N ≤ 4 * (K * M)) :
    u * (32 / 31 : ℝ) ^ (2 * p) / (811008 * K * D) ≤ ε := by
  let ρ := (31 / 32 : ℝ) ^ (2 * p)
  have he : u * M ≤ (811008 * K * D * ε * ρ) * M := calc
    _ ≤ D * I := henergy
    _ ≤ D * (N * (64 * ρ * (3168 * ε))) := mul_le_mul_of_nonneg_left hbad hD.le
    _ ≤ D * (4 * (K * M) * (64 * ρ * (3168 * ε))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpad (by dsimp [ρ]; positivity)) hD.le
    _ = _ := by ring
  have inv : ρ * (32 / 31 : ℝ) ^ (2 * p) = 1 := by
    rw [← mul_pow]; norm_num
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ 811008 * K * D * ε * ρ * (32 / 31 : ℝ) ^ (2 * p) :=
      mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right he hM) (by positivity)
    _ = _ := by rw [mul_assoc _ ρ, inv, mul_one, mul_comm]

-- The variance argument uses only a lower bound on the number of rejected terms.
open Classical in
private theorem host_uniform_of_count (H : InputHamiltonianSpec Γ k din n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    {u : ℝ}
    (hlower : ∀ φ : (Fin (activeWires H).length → Fin 2) → ℂ, φ ≠ 0 →
      u * (H.M : ℝ) ≤
        ((Finset.univ.filter fun j ↦ (activeProjector H j).1 *ᵥ φ ≠ 0).card : ℝ))
    (ψ : EuclideanSpace ℂ (hostShape k n H).Config) (hψ : ‖ψ‖ = 1) :
    min (1 / 25344 : ℝ)
      (u * (32 / 31 : ℝ) ^ (2 * swapP n) /
        (811008 * (max 1 k : ℝ) * ((din + 1 : ℕ) : ℝ))) ≤
      uniformViolation (decodedHost H hJ hN).checks ψ := by
  classical
  let g := hostShape k n H
  let ε := uniformViolation (decodedHost H hJ hN).checks ψ
  have hε : 0 ≤ ε := by unfold ε uniformViolation; positivity
  by_cases large : 1 / 25344 ≤ ε
  · exact (min_le_left ..).trans large
  apply (min_le_right ..).trans
  obtain ⟨ht, hv, _, capacity, _⟩ := host_geometry H hJ hN
  have ht' : 0 < g.t := (by decide : 0 < 3).trans_le ht
  have hb : 2 ≤ g.b := le_max_left ..
  let : NeZero g.V := ⟨(Nat.mul_pos ht' ht').ne'⟩
  let : NeZero g.b := ⟨by omega⟩
  have coding := host_coding H hJ hN
  have hd : 0 < g.d := (by decide : 0 < 2).trans_le coding.bits_ge
  have hL : 0 < g.L := (by decide : 0 < 4).trans_le coding.lanes_ge
  obtain ⟨B, C, hC, hc, hdef, pass⟩ := intact_passing_component (g := g)
    ht' hv hb hd hL (dataTerms H) ψ (le_of_not_ge large)
  -- A unit vector has at least one nonzero configuration `x` anchoring the logical section.
  have nonzero : ∃ x, ψ x ≠ 0 := by
    by_contra! h
    have hz : ψ = 0 := by ext x; exact h x
    rw [hz, norm_zero] at hψ
    norm_num at hψ
  obtain ⟨x, hx⟩ := nonzero
  obtain ⟨valid, inj⟩ := intact_addresses hC hc hb pass x hx
  let T := missingBuckets g C x
  let hs := coding.side_pos
  let I := inaccessible g.side hs g.p T
  have hNpos : 0 < g.N := Nat.mul_pos hs hs
  obtain ⟨hδ, hsmall⟩ := slot_deficit hNpos capacity C hε (le_of_not_ge large) hdef T
    (missingBuckets_card C x coding.fits valid inj)
  have hp : 0 < g.p := by change 1 ≤ max 1 _; exact le_max_left ..
  have hmix : setDensity I ≤ 64 * (31 / 32 : ℝ) ^ (2 * g.p) * (3168 * ε) :=
    (sampler_variance_bound_le hs hp T hsmall).trans
      (mul_le_mul_of_nonneg_left hδ (by positivity))
  obtain ⟨φ, hφ, hcount⟩ := witness_rejection_count H hJ hN ψ x hx hC hc pass
  have hcharge : u * (H.M : ℝ) ≤ ((din + 1 : ℕ) : ℝ) * (I.card : ℝ) :=
    (hlower φ hφ).trans (by exact_mod_cast hcount)
  have hpad : g.N ≤ 4 * (k * H.M) := by
    simpa only [g, hostShape, HostShape.N, sq] using padded_square_le H hJ
  have hpadR : (g.N : ℝ) ≤ 4 * ((k : ℝ) * H.M) := by exact_mod_cast hpad
  have hK : 0 < max 1 (k : ℝ) := zero_lt_one.trans_le (le_max_left ..)
  apply normalize_sparse g.p (by exact_mod_cast H.M_pos) hK
    (by positivity) hε hcharge _ (hpadR.trans ?_)
  · have hdens : (g.N : ℝ) * setDensity I = I.card :=
      mul_div_cancel₀ _ (by exact_mod_cast hNpos.ne')
    rw [← hdens]
    exact mul_le_mul_of_nonneg_left hmix (Nat.cast_nonneg _)
  · gcongr; exact le_max_right ..

/-- Uniform occurrence-violation soundness on the full swap-sampler host: for every unit host
state `ψ`, `uniformViolation (decodedHost H hJ hN).checks ψ` is at least
`min (1 / 25344) (u * (32 / 31) ^ (2 * swapP n) / (811008 * max 1 k * (din + 1)))`, where
`u = groundEnergy (inputHamiltonian H) / H.M` uses the original input term count `H.M`. -/
theorem host_soundness_uniform (H : InputHamiltonianSpec Γ k din n)
    (hS : hasScalarOne H = false)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    {u : ℝ} (hE : groundEnergy (inputHamiltonian H) / (H.M : ℝ) = u)
    (ψ : EuclideanSpace ℂ (hostShape k n H).Config) (hψ : ‖ψ‖ = 1) :
    min (1 / 25344 : ℝ)
      (u * (32 / 31 : ℝ) ^ (2 * swapP n) /
        (811008 * (max 1 k : ℝ) * ((din + 1 : ℕ) : ℝ))) ≤
      uniformViolation (decodedHost H hJ hN).checks ψ := by
  refine host_uniform_of_count H hJ hN ?_ ψ hψ
  intro φ hφ
  rw [← active_energy_of_density H hS hE]
  exact active_energy_le_count H φ hφ

-- The host weights and the walk-length conversion are independent of the input measure.
private theorem host_gain_of_uniform (H : InputHamiltonianSpec Γ k din n)
    (hn : 3 ≤ n)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    (o : DecodedHamiltonian) (ho : decodeSwapSampler Γ (hostSpec k n H) = some o)
    {u : ℝ} (hu : 0 ≤ u)
    (bound : ∀ ψ : EuclideanSpace ℂ (hostShape k n H).Config, ‖ψ‖ = 1 →
      min (1 / 25344 : ℝ)
        (u * (32 / 31 : ℝ) ^ (2 * swapP n) /
          (811008 * (max 1 k : ℝ) * ((din + 1 : ℕ) : ℝ))) ≤
        uniformViolation (decodedHost H hJ hN).checks ψ) :
    HasCombinatorialEnergy o.checks
      (min (u * swapGain k din * (logScale n) ^ swapGainPower) swapCap) := by
  obtain rfl : o = decodedHost H hJ hN :=
    Option.some.inj (ho.symm.trans (decodeSwapSampler_host_eq H hJ hN))
  intro ψ hψ
  let g := hostShape k n H
  have hv : 0 < g.V := (by decide : 0 < 9).trans_le (host_geometry H hJ hN).2.1
  have heq := host_violatedWeight_eq_uniformViolation g hv (le_max_left ..) (Nat.succ_pos _)
    (pow_pos (by decide) _) (dataTerms H) ψ
  have hunif := bound ψ hψ
  change _ ≤ violatedWeight (decodedHost H hJ hN).checks ψ
  rw [show violatedWeight (decodedHost H hJ hN).checks ψ =
    uniformViolation (decodedHost H hJ hN).checks ψ from heq]
  refine le_trans ?_ hunif
  apply le_min
  · exact min_le_right ..
  · apply (min_le_left ..).trans
    let D := 811008 * (max 1 k : ℝ) * ((din + 1 : ℕ) : ℝ)
    have hD : 0 < D := by
      have hk : 0 < max 1 (k : ℝ) := zero_lt_one.trans_le (le_max_left ..)
      dsimp [D]; positivity
    change u * (swapGainConst / D) * (logScale n) ^ swapGainPower ≤ _
    calc
      _ = u * (swapGainConst * (logScale n) ^ swapGainPower) / D := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (swap_gain_lower hn) hu) hD.le

/-- Unconditional combinatorial soundness of the decoded swap-sampler host (`mode = 0`): for
`n ≥ 3`, `hasScalarOne H = false`, `0 < J`, and `4 * b < ⌈√a⌉²`, if
`decodeSwapSampler Γ (hostSpec k n H) = some o` and
`groundEnergy (inputHamiltonian H) / H.M = u > 0`, then `o.checks` satisfies
`HasCombinatorialEnergy o.checks (min (u * swapGain k din * (logScale n) ^ swapGainPower)
swapCap)` directly via exact uniform check weights (`swapCap = 1 / 25344`). -/
theorem host_no_soundness (H : InputHamiltonianSpec Γ k din n)
    (hn : 3 ≤ n) (hS : hasScalarOne H = false)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    (o : DecodedHamiltonian) (ho : decodeSwapSampler Γ (hostSpec k n H) = some o)
    {u : ℝ} (hu : 0 < u) (hE : groundEnergy (inputHamiltonian H) / (H.M : ℝ) = u) :
    HasCombinatorialEnergy o.checks
      (min (u * swapGain k din * (logScale n) ^ swapGainPower) swapCap) := by
  exact host_gain_of_uniform H hn hJ hN o ho hu.le (host_soundness_uniform H hS hJ hN hE)

/-- The same decoded host amplifies the least fraction of rejected original occurrences.
The active witness is lifted to a unit vector on all input wires before taking the minimum. -/
theorem host_minimum_soundness (H : InputHamiltonianSpec Γ k din n)
    (hn : 3 ≤ n) (hS : hasScalarOne H = false)
    (hJ : 0 < (nonemptyIndices H).length)
    (hN : 4 * max 2 (k * swapL n) < ceilRoot (activeWires H).length ^ 2)
    (o : DecodedHamiltonian) (ho : decodeSwapSampler Γ (hostSpec k n H) = some o) :
    HasCombinatorialEnergy o.checks
      (min (inputMinimumViolatedWeight H * swapGain k din *
        (logScale n) ^ swapGainPower) swapCap) := by
  exact host_gain_of_uniform H hn hJ hN o ho (input_minimum_nonneg H)
    (host_uniform_of_count H hJ hN (input_minimum_mul_le_active_count H hS))

end Soundness

end

end CombinatorialSoundness.SwapSampler

end
