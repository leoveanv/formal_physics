/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Reduction.LocalLiteralLanguage
public import CombinatorialSoundness.Reduction.HamiltonianSpec
public import CombinatorialSoundness.Reduction.DecodedHamiltonian
public import CombinatorialSoundness.Hamiltonian.EmbedProjector
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Bits
import Mathlib.Tactic.NormNum

/-!
# Swap-sampler compact specification decoder

This module interprets the compact numeric blocks of a `HamiltonianSpec` directly into a
certified 2-local `DecodedHamiltonian`.

## Role in the argument

`decodeSwapSampler` interprets the tables read by `parseHamiltonianSpec`. The host and fallback
modules identify the outputs on the generator's canonical tables. The completeness and
soundness proofs can then reason about the corresponding checks without repeatedly unfolding
the parser, the field arithmetic or the decoder.

## Mathematical model

The decoder dispatches directly across the four modes of `s.mode`:

- **Modes 2 and 3 (scalar fallback)**: empty block list producing a trivial 1-site, 1-check,
  2-dimensional zero (`mode = 2`) or identity (`mode = 3`) Hamiltonian with weight `1`.
- **Mode 1 (small-instance fallback)**: when the padded grid size `N = side²` satisfies
  `N ≤ 4 * b`, all `a` active qubits sit inside one local register alongside a `ceilLog J`-bit
  selector checked by two uniform weight-`1 / 2` checks: uniformity (`ready`) and conditional
  term evaluation (`readout`).
- **Mode 0 (full host)**: the honest encoding distributes `a * L` shares over `N` padded
  addresses, where `L = 16^p`. Each of the `V = t²` sites holds `b` movable slots and a
  stationary selector. Each slot contains an address and `L` symbols of `d = 4p + 1` bits each.
  In the honest state unused lanes and slots with addresses beyond the grid have zero payload.
  Each site anchors 12 checks of weight `1 / (12 * V)`: slot rotation (tag `0`), eight arc
  checks (tags `1..8`, swapping slot `0` at distinct endpoints and using zero on loops),
  local address validity (tag `9`), selector readiness (tag `10`) and erasure-decoded term
  readout (tag `11`).

The `pack` helper flattens a `v × cols` vertex-indexed table of checks into a normalized
`ProjectorEnsemble` assigning exact uniform weight `1 / (v * cols)` to every check.

## Main declarations

- `CombinatorialSoundness.decodeSwapSampler`: decode a compact `HamiltonianSpec` into
  `Option DecodedHamiltonian`.
-/

public section

namespace CombinatorialSoundness

/-- Interpret the compact tables in `s` as a 2-local check ensemble, or return `none` on
validation failure. The term table keeps positive-arity occurrences in input order. Walks
read base-16 digits most significant first. At a host site the low bits encode the slots in
index order, then come the selector bits. Field symbols use little-endian bit order. -/
@[expose] noncomputable def decodeSwapSampler (Γ : LocalLiteralLanguage)
    (s : HamiltonianSpec) : Option DecodedHamiltonian := by
  classical
  -- Basic orthogonal-projector combinators: zero, identity, basis pullback, complement,
  -- block-diagonal controlled projector, and diagonal Boolean rejection projector.
  let Proj (ι : Type) [Fintype ι] := {P : Matrix ι ι ℂ // IsOrthogonalProjector P}
  let zeroP {ι : Type} [Fintype ι] : Proj ι := ⟨0, Matrix.isHermitian_zero, mul_zero _⟩
  let oneP {ι : Type} [Fintype ι] [DecidableEq ι] : Proj ι :=
    ⟨1, Matrix.isHermitian_one, one_mul _⟩
  let pull {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (P : Proj κ) : Proj ι :=
    ⟨P.1.submatrix e e, P.2.1.submatrix e, by rw [Matrix.submatrix_mul_equiv, P.2.2]⟩
  let compl {ι : Type} [Fintype ι] [DecidableEq ι] (P : Proj ι) : Proj ι :=
    ⟨1 - P.1, Matrix.isHermitian_one.sub P.2.1, by
      simp only [sub_mul, mul_sub, one_mul, mul_one, P.2.2, sub_self, sub_zero]⟩
  let block {D C : Type} [Fintype D] [Fintype C] [DecidableEq C]
      (P : C → Proj D) : Proj (D × C) :=
    ⟨Matrix.blockDiagonal (fun c ↦ (P c).1), by
        change (Matrix.blockDiagonal _).conjTranspose = _
        simp only [Matrix.blockDiagonal_conjTranspose, (P _).2.1.eq],
      by rw [← Matrix.blockDiagonal_mul]; simp only [(P _).2.2]⟩
  let boolP {ι : Type} [Fintype ι] [DecidableEq ι] (bad : ι → Bool) : Proj ι := by
    let d := fun x ↦ if bad x then (1 : ℂ) else 0
    refine ⟨Matrix.diagonal d, Matrix.isHermitian_diagonal_iff.mpr fun x ↦ ?_, ?_⟩
    · by_cases h : bad x <;> simp [d, h, isSelfAdjoint_iff]
    · rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext x
      by_cases h : bad x <;> simp [d, h]
  -- Projector orthogonal to the uniform superposition `|+⟩^⊗s` on `s` selector bits.
  let selector (s : Nat) : Proj (Fin (2^s)) := by
    let c := ((2 : ℂ)^s)⁻¹
    let U : Matrix (Fin (2^s)) (Fin (2^s)) ℂ := fun _ _ ↦ c
    apply compl
    refine ⟨U, ?_, ?_⟩
    · ext i j
      change star c = c
      simp [c]
    · ext i j
      change (∑ _ : Fin (2^s), c * c) = c
      simp [c, nsmul_eq_mul]
  -- Projector orthogonal to the subspace of states invariant under cyclic shifts of `b` slots.
  let cycle {S : Type} [Fintype S] [DecidableEq S] (b : Nat) [NeZero b] :
      Proj (Fin b → S) := by
    let rot (j : Fin b) : Equiv.Perm (Fin b → S) :=
      { toFun := fun x i ↦ x (i + j), invFun := fun x i ↦ x (i - j)
        left_inv := fun x ↦ by ext i; simp
        right_inv := fun x ↦ by ext i; simp }
    let R (j : Fin b) := (rot j).permMatrix ℂ
    have hi (j : Fin b) : (R j).conjTranspose = R (-j) := by
      rw [show (R j).conjTranspose = ((rot j)⁻¹).permMatrix ℂ from
        Matrix.conjTranspose_permMatrix _]
      congr 1
      ext x i
      change x (i - j) = x (i + -j)
      rw [sub_eq_add_neg]
    have hm (i j : Fin b) : R i * R j = R (i + j) := by
      change (rot i).permMatrix ℂ * (rot j).permMatrix ℂ = _
      rw [← Matrix.permMatrix_mul]
      congr 1
      ext x t
      change x (t + j + i) = x (t + (i + j))
      rw [add_right_comm, add_assoc]
    let T := ∑ i, R i
    have hT : T.IsHermitian := by
      change (∑ i, R i).conjTranspose = _
      rw [Matrix.conjTranspose_sum]
      simp only [hi]
      exact Equiv.sum_comp (Equiv.neg (Fin b)) R
    have hM : T * T = (b : ℂ) • T := by
      change (∑ i, R i) * (∑ j, R j) = _
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, hm]
      have h (i : Fin b) : ∑ j, R (i + j) = T := Equiv.sum_comp (Equiv.addLeft i) R
      simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (Nat.cast_smul_eq_nsmul ℂ b T).symm
    have hb : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    apply compl
    refine ⟨(b : ℝ)⁻¹ • T, hT.smul (IsSelfAdjoint.all _), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, hM]
    ext x y
    simp [Matrix.smul_apply, Complex.real_smul, hb]
  -- Antisymmetric projector `(1 - S) / 2` for an involutive permutation `e`.
  let swapP {ι : Type} [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι)
      (h : e * e = 1) : Proj ι := by
    let S := e.permMatrix ℂ
    have hi : e⁻¹ = e := inv_eq_of_mul_eq_one_right h
    have hS : S.IsHermitian := by change (e.permMatrix ℂ).conjTranspose = _; simp [hi, S]
    have h2 : S * S = 1 := by simp [S, ← Matrix.permMatrix_mul, h]
    refine ⟨(1/2 : ℝ) • (1-S), (Matrix.isHermitian_one.sub hS).smul (IsSelfAdjoint.all _), ?_⟩
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, one_mul, mul_sub, mul_one, h2,
      smul_smul, show 1 - S - (S - 1) = (1-S)+(1-S) by abel, ← two_smul ℝ, smul_smul]
    norm_num
  -- Assemble a vertex-indexed check table into a normalized `DecodedHamiltonian`.
  let Row (v d : Nat) := (a : Fin 3) × (Fin a.val ↪ Fin v) × Proj (Fin a.val → Fin d)
  let unary {v d : Nat} (j : Fin v) (P : Proj (Fin d)) : Row v d :=
    ⟨1, ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim (α := Fin 1) ..⟩,
      pull (Equiv.funUnique (Fin 1) _) P⟩
  let pack (v d cols : Nat) (hv : 0 < v) (hd : 2 ≤ d) (hc : 0 < cols)
      (table : Fin v → Fin cols → Row v d) : DecodedHamiltonian := by
    let e : Fin (v * cols) ≃ Fin v × Fin cols := finProdFinEquiv.symm
    let row := fun i ↦ table (e i).1 (e i).2
    let wires := fun i ↦ (row i).2.1
    let overlap := fun i ↦ ((Finset.univ.erase i).filter fun j ↦
      ¬ Disjoint (Finset.univ.map (wires i)) (Finset.univ.map (wires j))).card
    let degree := Finset.univ.sup overlap
    let layout : LocalLayout v (v * cols) degree (fun i ↦ (row i).1.val) :=
      ⟨wires, fun i ↦ Finset.le_sup (f := overlap) (Finset.mem_univ i)⟩
    have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    have hc' : (cols : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    -- Every check in the `v × cols` table receives exact uniform weight `1 / (v * cols)`.
    let checks : ProjectorEnsemble v d 2 degree (v * cols) :=
      { dim_ge_two := hd, arity := fun i ↦ (row i).1, layout := layout
        term := fun i ↦ (row i).2.2, weight := fun _ ↦ 1 / ((v : ℝ) * (cols : ℝ))
        weight_nonneg := fun _ ↦ by positivity
        weight_sum := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul]
          exact mul_one_div_cancel (mul_ne_zero hv' hc') }
    exact ⟨v, d, degree, v * cols, checks⟩
  -- Trivial 1-site, 1-check scalar fallback used for modes 2 (zero) and 3 (identity).
  let scalar (certain : Bool) : DecodedHamiltonian := by
    let P : Proj (Fin 1 → Fin 2) := if certain then oneP else zeroP
    let w := Function.Embedding.refl (Fin 1)
    let lay : LocalLayout 1 1 1 (fun _ ↦ 1) := ⟨fun _ ↦ w, fun i ↦ by
      apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
      simp [Fin.eq_zero i]⟩
    let checks : ProjectorEnsemble 1 2 2 1 1 :=
      { dim_ge_two := by decide, arity := fun _ ↦ 1, layout := lay, term := fun _ ↦ P
        weight := fun _ ↦ 1, weight_nonneg := fun _ ↦ by norm_num
        weight_sum := by simp }
    exact ⟨1, 2, 1, 1, checks⟩
  -- Validation helpers for indices, duplicate-free port lists, and literal term rows.
  let witness (P : Prop) [Decidable P] : Option (PLift P) :=
    if h : P then some ⟨h⟩ else none
  let index (n i : Nat) : Option (Fin n) := if h : i < n then some ⟨i,h⟩ else none
  let listed {α : Type} [DecidableEq α] (n : Nat) (xs : List α) : Option (Fin n ↪ α) := do
    let h ← witness (n = xs.length)
    let hn ← witness xs.Nodup
    return ⟨fun i ↦ xs.get (i.cast h.down),
      (List.nodup_iff_injective_get.mp hn.down).comp (finCongr h.down).injective⟩
  let Term (a : Nat) := (h : Nat) × (Fin h ↪ Fin a) × Proj (Fin h → Fin 2)
  let term (k a : Nat) (row : List Nat) : Option (Term a) := do
    let h :: tail := row | none
    let positive ← witness (0 < h)
    guard (h ≤ k ∧ tail.length = h+1)
    let ops ← (tail.take h).mapM (index a)
    let place ← listed h ops
    let packed ← tail[h]?
    guard (0 < packed)
    -- The highest set bit is framing, not data: lower leading zeroes survive.
    let word := (List.range packed.log2).reverse.map packed.testBit
    let x := List.replicate h true ++ (false :: word)
    let ok ← witness (runBitRam Γ.recognizer.prog x
      (Γ.recognizer.C * (x.length+1)^Γ.recognizer.d) = some [true])
    return ⟨h, place, Γ.denote h word positive.down ok.down⟩
  -- Integer helpers, affine-square expander steps/walks, and GF(2^d) polynomial arithmetic.
  let ceilLog (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1
  let ceilRoot (n : Nat) := let t := Nat.sqrt n; if t*t = n then t else t+1
  let step (s label src : Nat) :=
    let x := src / s
    let y := src % s
    let sub := fun a t ↦ (a + (s - t % s)) % s
    match label with
    | 0 => ((x+2*y)%s)*s+y
    | 1 => x*s+(y+2*x)%s
    | 2 => ((x+2*y+1)%s)*s+y
    | 3 => x*s+(y+2*x+1)%s
    | 4 => sub x (2*y)*s+y
    | 5 => x*s+sub y (2*x)
    | 6 => sub x (2*y+1)*s+y
    | 7 => x*s+sub y (2*x+1)
    | _ => src
  let walk (s p src word : Nat) := ((List.range p).reverse).foldl
    (fun cur i ↦ step s (word / 16^i % 16) cur) src
  let remainder (x modulus : Nat) := ((List.range (x.log2+1)).reverse).foldl
    (fun v i ↦ if i ≥ modulus.log2 && v.testBit i then
      v ^^^ (modulus <<< (i-modulus.log2)) else v) x
  -- Mask bit i is the X^i coefficient. A reducible degree-d monic has a factor of
  -- degree at most d/2. Every positive binary mask is monic at its highest set bit.
  let leastModulus (d : Nat) :=
    let ds := List.range' 2 (2^(d/2+1)-2)
    (List.range' (2^d) (2^d)).find? fun m ↦ ds.all fun t ↦ remainder m t != 0
  let times (d modulus x y : Nat) := remainder ((List.range d).foldl
    (fun acc i ↦ if y.testBit i then acc ^^^ (x <<< i) else acc) 0) modulus
  let power (mul : Nat → Nat → Nat) (x n : Nat) := ((List.range (n.log2+1)).reverse).foldl
    (fun acc i ↦ let z := mul acc acc; if n.testBit i then mul z x else z) 1
  let lagrange (mul : Nat → Nat → Nat) (q : Nat) (points : List Nat) (atPoint : Nat)
      (samples : List Nat) := (points.zip samples).foldl (fun total entry ↦
        let others := points.filter (· != entry.1)
        let num := others.foldl (fun z y ↦ mul z (atPoint ^^^ y)) 1
        let den := others.foldl (fun z y ↦ mul z (entry.1 ^^^ y)) 1
        total ^^^ mul entry.2 (mul num (power mul den (q-2)))) 0
  -- Single-site fallback (mode 1) when the padded grid fits inside `4 * b` slots.
  let small (a J : Nat) (ha : 0 < a) (terms : List (Term a)) : DecodedHamiltonian := by
    let s := ceilLog J
    let dim := 2^s * 2^a
    let parts : Fin dim ≃ Fin (2^s) × Fin (2^a) := finProdFinEquiv.symm
    let ready := if s = 0 then zeroP else pull parts (block fun _ : Fin (2^a) ↦ selector s)
    let readTerm (i : Fin (2^s)) : Proj (Fin (2^a)) :=
      match terms[i.val]? with
      | none => zeroP
      | some ⟨_, place, P⟩ => pull finFunctionFinEquiv.symm (embedProjector place P)
    let readout := pull (parts.trans (Equiv.prodComm _ _)) (block readTerm)
    have hd : 2 ≤ dim := by
      have h : 2 ≤ 2^a := le_self_pow₀ (by decide : 1 ≤ (2 : Nat)) ha.ne'
      exact h.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    exact pack 1 dim 2 (by decide) hd (by decide)
      (fun j tag ↦ unary j (if tag.val = 0 then ready else readout))
  -- Reversible CNOT and Gauss-Jordan synthesis for binary-field share decoding.
  let cnot {W : Type} [DecidableEq W] (control target : W) : Equiv.Perm (W → Fin 2) := by
    if hc : control = target then exact Equiv.refl _ else
    let flip := Equiv.swap (0 : Fin 2) 1
    let f (x : W → Fin 2) (i : W) := if i = target ∧ x control = 1 then flip (x i) else x i
    have hf : Function.Involutive f := by
      intro x
      funext i
      by_cases ht : i = target <;> by_cases hx : x control = 1 <;> simp [f, hc, ht, hx, flip]
    exact ⟨f, f, hf, hf⟩
  -- Factor a binary linear coordinate change into reversible swaps and transvections.
  -- Gauss-Jordan reduces its matrix on the left; reverse-order gates realize the matrix.
  let synth {W : Type} [DecidableEq W] (ws : List W) (image : Nat → Nat) :
      Equiv.Perm (W → Fin 2) := Id.run do
    let indices := List.finRange ws.length
    let cols := indices.map fun j ↦ image (2^j.val)
    let mut rows := indices.map fun i ↦ indices.foldl (fun v j ↦
      if (cols[j.val]?.getD 0).testBit i.val then v ||| (1 <<< j.val) else v) 0
    let mut E := Equiv.refl (W → Fin 2)
    for i in indices do
      if let some j := indices.find? (fun j ↦
          i.val ≤ j.val && (rows[j.val]?.getD 0).testBit i.val) then
        let a := rows[i.val]?.getD 0
        let pivot := rows[j.val]?.getD 0
        rows := (rows.set i.val pivot).set j.val a
        E := ((Equiv.swap (ws.get i) (ws.get j)).arrowCongr (Equiv.refl _)).trans E
        for l in indices do
          if l != i && (rows[l.val]?.getD 0).testBit i.val then
            rows := rows.set l.val ((rows[l.val]?.getD 0) ^^^ pivot)
            E := (cnot (ws.get i) (ws.get l)).trans E
    return E
  -- The residual shear is self-inverse. The other factor is the inverse of evaluation
  -- on P from 0,Y; hence its forward action is evaluation on 0,Y from P. Distinct
  -- points and irreducibility make the binary evaluation matrix nonsingular.
  let decodeLanes {W : Type} [DecidableEq W] (d L modulus : Nat) (kept : List Nat)
      (wires : List W) : Equiv.Perm (W → Fin 2) := Id.run do
    let q := 2^d
    let mul := times d modulus
    let m := (L-1)/2
    let pts := kept.map (·+1)
    let P := pts.take (m+1)
    let U := pts.drop (m+1)
    let omitted := (List.range' 1 L).filter fun j ↦ !pts.contains j
    let targets := 0 :: (omitted ++ pts).take m
    let eval (srcPts dstPts : List Nat) (packed : Nat) :=
      let values := (List.range srcPts.length).map fun j ↦ (packed >>> (j*d)) % q
      (dstPts.map fun z ↦ lagrange mul q srcPts z values).foldr (fun x ys ↦ x + q*ys) 0
    let pivots := wires.take ((m+1)*d)
    let tail := wires.drop ((m+1)*d)
    let mut shear := Equiv.refl (W → Fin 2)
    for i in List.finRange pivots.length do
      let col := eval P U (2^i.val)
      for j in List.finRange tail.length do
        if col.testBit j.val then shear := shear.trans (cnot (pivots.get i) (tail.get j))
    return shear.trans (synth pivots (eval targets P)).symm
  let unwalk (s p dest word : Nat) := (List.range p).foldl (fun x i ↦
    let label := word / 16^i % 16
    step s (if label < 4 then label+4 else if label < 8 then label-4 else label) x) dest
  -- Full swap-sampler host Hamiltonian (mode 0) on `V = t²` vertices of the affine square.
  let host (a J k p side t b d L modulus : Nat) (hv : 0 < t*t) (hb : 2 ≤ b)
      (hd : 0 < d) (hL : 0 < L) (terms : List (Term a)) : DecodedHamiltonian := by
    let v := t*t
    letI : NeZero v := ⟨hv.ne'⟩
    letI : NeZero b := ⟨by omega⟩
    let addrBits := ceilLog (b*v)
    -- Slots use low address bits, then increasing field-symbol lanes. Above all slots
    -- sit the index and then k masks; zero index bits never remove the host masks.
    let nIdx := ceilLog J
    let selBits := nIdx+k*L
    let q := 2^d
    let A := 2^addrBits
    let slotDim := q^L * A
    let dim := 2^selBits * slotDim^b
    let Slots := Fin b → Fin slotDim
    let Sel := Fin (2^selBits)
    let W := Fin b × (Fin L × Fin d)
    let parts : Fin dim ≃ Slots × Sel := finProdFinEquiv.symm.trans
      (((Equiv.refl _).prodCongr finFunctionFinEquiv.symm).trans (Equiv.prodComm _ _))
    let spl : Fin slotDim ≃ (Fin L → Fin d → Fin 2) × Fin A := finProdFinEquiv.symm.trans
      ((finFunctionFinEquiv.symm.trans
        (Equiv.piCongrRight fun _ ↦ finFunctionFinEquiv.symm)).prodCongr
        (Equiv.refl _))
    let dataE : (Fin b → Fin L → Fin d → Fin 2) ≃ (W → Fin 2) :=
      (Equiv.piCongrRight fun _ ↦ (Equiv.curry _ _ _).symm).trans (Equiv.curry _ _ _).symm
    let Control := (Fin b → Fin A) × Sel
    let flat : Fin dim ≃ (W → Fin 2) × Control :=
      parts.trans (((((Equiv.piCongrRight fun _ ↦ spl).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).trans (dataE.prodCongr (Equiv.refl _))).prodCongr
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
    let addrBad (x : Fin dim) :=
      let ids := (List.finRange b).map fun j ↦ ((flat x).2.1 j).val
      !(decide ids.Nodup) || ids.any (fun z ↦ b*v ≤ z)
    let action (ctrl : Control) : Option (Proj (W → Fin 2)) := do
      let addr := ctrl.1
      let sel := ctrl.2.val
      let ⟨h, op, P⟩ ← terms[sel % 2^nIdx]?
      let plans ← (List.finRange h).mapM fun i ↦ do
        let kept := (List.finRange L).filter fun w ↦ sel.testBit (nIdx+i.val*L+w.val)
        guard (kept.length = L-L/4)
        let lanes ← kept.mapM fun w ↦ do
          let [j] := (List.finRange b).filter (fun j ↦ (addr j).val < side*side &&
            unwalk side p (addr j).val w.val == (op i).val) | none
          return (j,w)
        let ws : List W := lanes.flatMap fun (j,w) ↦ (List.finRange d).map fun z ↦ (j,w,z)
        -- Increasing lane and low-bit-first symbol order: the first wire receives bit 0
        -- of g(0). Distinct words can fetch different lanes of the same physical slot.
        let first :: _ := ws | none
        return (first, decodeLanes d L modulus (kept.map Fin.val) ws)
      let place ← listed h (plans.map Prod.fst)
      let E := plans.foldl (fun e plan ↦ e.trans plan.2) (Equiv.refl (W → Fin 2))
      return pull E (embedProjector place P)
    let readout := pull flat (block fun ctrl ↦ (action ctrl).getD zeroP)
    let rotation := pull parts (block fun _ : Sel ↦ cycle b)
    let ready := pull (parts.trans (Equiv.prodComm _ _)) (block fun _ : Slots ↦ selector selBits)
    let pair := ((Equiv.refl (Fin 2)).arrowCongr parts).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    let pairE := pair.trans
      ((Equiv.curry (Fin 2) (Fin b) (Fin slotDim)).symm.prodCongr (Equiv.refl _))
    let ix : Equiv.Perm (Fin 2 × Fin b) := Equiv.swap (0,0) (1,0)
    let S := ix.arrowCongr (Equiv.refl (Fin slotDim))
    have ss : S*S = 1 := by
      apply Equiv.ext
      intro x
      funext j
      change x (ix.symm (ix.symm j)) = x j
      simp [ix]
    let swap := pull pairE (block fun _ : Fin 2 → Sel ↦ swapP S ss)
    let table (j : Fin v) (tag : Fin 12) : Row v dim := by
      if tag.val = 0 then exact unary j rotation
      else if tag.val ≤ 8 then
        let z : Fin v := Fin.ofNat v (step t (tag.val-1) j.val)
        if hj : j = z then exact unary j zeroP
        else exact ⟨2, Function.Embedding.twoEmbeddingEquiv.symm ⟨(j,z), hj⟩, swap⟩
      else if tag.val = 9 then exact unary j (boolP addrBad)
      else if tag.val = 10 then exact unary j ready
      else exact unary j readout
    have hq : 2 ≤ q := le_self_pow₀ (by decide : 1 ≤ (2 : Nat)) hd.ne'
    have hslot : 2 ≤ slotDim := (hq.trans (le_self_pow₀ (by omega) hL.ne')).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
    have hdim : 2 ≤ dim := (hslot.trans (le_self_pow₀ (by omega) (NeZero.ne b))).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    exact pack v dim 12 hv hdim (by decide) table
  -- The non-scalar header stores `J`, the number of retained positive-arity rows. The original
  -- count `M` enters the input energy density in the proof, not the output specification.
  exact do
    if 2 ≤ s.mode.val then
      guard s.blocks.isEmpty
      return scalar (s.mode.val == 3)
    let [[[n,k,a,J,p]], active, rows, field, walks, arcs, checks] := s.blocks | none
    let ha ← witness (0 < a)
    guard (0 < J ∧ rows.length = J ∧ active.length = a)
    let ids ← active.mapM fun row ↦ do
      let [x] := row | none
      return x
    guard (ids.Pairwise (· < ·) ∧ ids.all (· < n))
    guard (p = max 1 ((n+2).size.log2 / 16))
    let terms ← rows.mapM (term k a)
    let used := terms.flatMap fun ⟨h,op,_⟩ ↦ (List.finRange h).map (fun i ↦ (op i).val)
    guard ((List.range a).all used.contains)
    let L := 16^p
    let b := max 2 (k*L)
    let side := ceilRoot a
    let N := side*side
    if N ≤ 4*b then
      guard (s.mode.val = 1 ∧ field.isEmpty ∧ walks.isEmpty ∧ arcs.isEmpty ∧
        checks = [[3,0],[4,0]])
      return small a J ha.down terms
    guard (s.mode.val = 0)
    let d := 4*p+1
    let modulus ← leastModulus d
    guard (field = [d :: modulus :: List.range' 1 L])
    let expectedWalks := (List.range N).flatMap fun src ↦
      (List.range L).map fun word ↦ [src,word,walk side p src word]
    guard (walks = expectedWalks)
    let t := ceilRoot ((N+b-1)/b)
    let V := t*t
    let hv ← witness (0 < V)
    let expectedArcs := (List.range V).flatMap fun j ↦
      (List.range 8).map fun l ↦ [j,l,step t l j]
    guard (arcs = expectedArcs)
    let expectedChecks := (List.range V).flatMap fun j ↦ [[0,j]] ++
      ((List.range 8).map fun l ↦ [1,j,l,step t l j]) ++ [[2,j],[3,j],[4,j]]
    guard (checks = expectedChecks)
    return host a J k p side t b d L modulus hv.down (le_max_left ..) (Nat.succ_pos _)
      (pow_pos (by decide) _) terms

end CombinatorialSoundness

end
