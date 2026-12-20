/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.SwapSampler.ShareCode.Interpolation

/-!
# Reversible CNOT/swap synthesis and lane-decoding permutations

This module formalizes the reversible binary-linear wire permutations used by
`decodeSwapSampler` to decode retained shares in place on any register of wires
`W → Fin 2`.

## Role in the argument

An active readout applies `decodeLanesPerm d L modulus kept wires` for each operand, then tests
one joint projector on the decoded bits. The decoder permutes all basis strings, including
those outside the code. For a valid mask on distinct wires, it first applies an involutive
CNOT shear from pivots to residual wires, then the inverse of the linear map synthesized by
Gauss–Jordan elimination (`synthPerm`) on the pivots. Downstream,
`SwapSampler.ShareCode.ErasureReadout` uses `decodeLanesPerm_fold`, `synthPerm_exact`, and
`shearFold_exact` to determine the exact action on polynomial codewords, while the host YES and NO
proofs use the support, locality, equivariance, and commutativity lemmas proved here for arbitrary
bit strings.

## Mathematical objects and invariants

- **Elementary CNOT gate (`cnotPerm`)**: an involutive basis permutation (`cnotPerm_symm`) that
  XORs wire `control` into wire `target` whenever `control ≠ target` and acts as the identity
  otherwise.
- **Gauss-Jordan linear synthesis (`synthPerm`)**: given a wire list `ws` and column oracle
  `image`, builds the bit-packed row matrix whose `j`-th column is `image (2^j)` and performs
  row-swaps and row-XORs to reduce it to the identity while accumulating the corresponding wire
  swaps and CNOT gates in reverse order. When the columns represent a `ZMod 2`-linear isomorphism
  `M` on distinct wires `ws`, `synthPerm_exact` proves that the forward action of `synthPerm`
  equals `M` on the restricted bit vector.
- **Two-stage lane decoder (`decodeLanesPerm`)**: splits the retained evaluation points into
  `(L - 1) / 2 + 1` pivot points `P` and residual points `U`, and forms the target list
  `decoderTargets L pts` (`0` followed by omitted points and padding). First `shearFold` XORs the
  `P → U` interpolation image of the pivot wires into the tail wires; then `(synthPerm pivots ...)`
  is applied in reverse (`symm`) to invert `targets → P` and thereby map `P` to `targets`.
- **Structural wire laws (`WireLaw`)**: a uniform relational induction over swaps, CNOTs,
  composition, and inversion simultaneously proves off-support invariance
  (`decodeLanesPerm_of_notMem`), restriction locality (`decodeLanesPerm_eqOn`), wire-relabeling
  equivariance (`decodeLanesPerm_map`), and commutativity on disjoint wire registers
  (`decodeLanesPerm_disjoint_apply`, `decodeLanesPerm_commute`).

## Main declarations

- `cnotPerm`, `synthPerm`, `decodeLanesPerm`: executable reversible CNOT, Gauss-Jordan synthesis,
  and lane-decoding permutations matching `CombinatorialSoundness.decodeSwapSampler`.
- `evalPacked`, `decoderTargets`, `shearFold`, `decodeLanesPerm_fold`: packed evaluation oracle,
  canonical target point order, residual shear fold, and factorization of `decodeLanesPerm`.
- `cnotPerm_apply`, `cnotPerm_symm`, `cnotPerm_of_ne_target`, `synthPerm_of_notMem`,
  `decodeLanesPerm_of_notMem`, `decodeLanesPerm_eqOn`, `decodeLanesPerm_map`,
  `decodeLanesPerm_disjoint_apply`, `decodeLanesPerm_commute`: total wire-level laws valid on all
  bit strings.
- `bitField`, `bitField_xor`, `restrictBits`, `primeBit`: bit extraction and wire-restriction
  conversions into `ZMod 2`.
- `synthPerm_exact`, `shearFold_exact`: exact `ZMod 2`-linear semantics of Gauss-Jordan synthesis
  and the residual CNOT shear.
-/

public section

namespace CombinatorialSoundness.SwapSampler

/-- Reversible CNOT permutation on bit assignments `W → Fin 2`: flips `target` when `control` is
`1` and `control ≠ target`, and acts as the identity when `control = target`. -/
@[expose] def cnotPerm {W : Type} [DecidableEq W] (control target : W) :
    Equiv.Perm (W → Fin 2) := by
  if hc : control = target then exact Equiv.refl _ else
  let flip := Equiv.swap (0 : Fin 2) 1
  let f (x : W → Fin 2) (i : W) := if i = target ∧ x control = 1 then flip (x i) else x i
  have hf : Function.Involutive f := by
    intro x
    funext i
    by_cases ht : i = target <;> by_cases hx : x control = 1 <;> simp [f, hc, ht, hx, flip]
  exact ⟨f, f, hf, hf⟩

-- Factor a binary linear coordinate change into reversible swaps and transvections: Gauss-Jordan
-- reduces its matrix on the left, and composing gates in reverse order realizes the forward map.

/-- Build a permutation by Gauss–Jordan elimination. On distinct wires, if the columns
`image (2^j)` specify an invertible binary map, the circuit realizes it (`synthPerm_exact`). -/
@[expose] def synthPerm {W : Type} [DecidableEq W] (ws : List W) (image : Nat → Nat) :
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
          E := (cnotPerm (ws.get i) (ws.get l)).trans E
  return E

-- With distinct wires the residual shear is self-inverse. The second factor reverses evaluation
-- from the target nodes to `P`. For a valid mask, distinct nodes in the selected field give
-- an invertible change of coordinates, so the decoder recovers the values at the target nodes.

/-- Total permutation of bit assignments for the retained lanes `kept`. With valid field,
mask and wire data, the first stage shears pivots into residuals; the second inverts the
`targets → pivots` evaluation map. Both stages act on arbitrary bit strings. -/
@[expose] def decodeLanesPerm {W : Type} [DecidableEq W] (d L modulus : Nat) (kept : List Nat)
    (wires : List W) : Equiv.Perm (W → Fin 2) := Id.run do
  let q := 2^d
  let mul := gfTimes d modulus
  let m := (L-1)/2
  let pts := kept.map (·+1)
  let P := pts.take (m+1)
  let U := pts.drop (m+1)
  let omitted := (List.range' 1 L).filter fun j ↦ !pts.contains j
  let targets := 0 :: (omitted ++ pts).take m
  let eval (srcPts dstPts : List Nat) (packed : Nat) :=
    let values := (List.range srcPts.length).map fun j ↦ (packed >>> (j*d)) % q
    (dstPts.map fun z ↦ gfLagrange mul q srcPts z values).foldr (fun x ys ↦ x + q*ys) 0
  let pivots := wires.take ((m+1)*d)
  let tail := wires.drop ((m+1)*d)
  let mut shear := Equiv.refl (W → Fin 2)
  for i in List.finRange pivots.length do
    let col := eval P U (2^i.val)
    for j in List.finRange tail.length do
      if col.testBit j.val then shear := shear.trans (cnotPerm (pivots.get i) (tail.get j))
  return shear.trans (synthPerm pivots (eval targets P)).symm

section Gates

variable {W : Type} [DecidableEq W]

-- Initial row-packed binary matrix constructed from the basis-column oracle `image`.
private def startRows (n : ℕ) (image : ℕ → ℕ) : List ℕ :=
  let is := List.finRange n
  let cols := is.map fun j ↦ image (2 ^ j.val)
  is.map fun i ↦ is.foldl (fun v j ↦
    if (cols[j.val]?.getD 0).testBit i.val then v ||| (1 <<< j.val) else v) 0

-- Inner elimination step: clear column `i` in row `l ≠ i` and prepend the matching CNOT gate.
private def addRow {n : ℕ} (wire : Fin n → W) (i : Fin n) (pivot : ℕ)
    (s : List ℕ × Equiv.Perm (W → Fin 2)) (l : Fin n) : List ℕ × Equiv.Perm (W → Fin 2) :=
  if l != i && (s.1[l.val]?.getD 0).testBit i.val then
    (s.1.set l.val (s.1[l.val]?.getD 0 ^^^ pivot), (cnotPerm (wire i) (wire l)).trans s.2)
  else s

-- Outer elimination step for column `i`: find a pivot at or below row `i`, swap it into place, and
-- clear all other entries in column `i`.
private def pivotRow {n : ℕ} (wire : Fin n → W)
    (s : List ℕ × Equiv.Perm (W → Fin 2)) (i : Fin n) : List ℕ × Equiv.Perm (W → Fin 2) :=
  let is := List.finRange n
  match is.find? (fun j ↦ i.val ≤ j.val && (s.1[j.val]?.getD 0).testBit i.val) with
  | none => s
  | some j =>
    let rows := (s.1.set i.val (s.1[j.val]?.getD 0)).set j.val (s.1[i.val]?.getD 0)
    let e := ((Equiv.swap (wire i) (wire j)).arrowCongr (Equiv.refl _)).trans s.2
    is.foldl (addRow wire i (s.1[j.val]?.getD 0)) (rows, e)

-- Rewrite an `Id`-monad `for` loop with unconditional `yield` into `List.foldl`.
private theorem id_loop {A B : Type} (ls : List A) (s : B)
    (f : A → B → Id (ForInStep B)) (g : B → A → B)
    (he : ∀ a b, f a b = .yield (g b a)) : forIn ls s f = ls.foldl g s := by
  have hh : f = fun a b ↦ pure (f := Id) (.yield (g b a)) := funext₂ he
  rw [hh]
  exact List.forIn_pure_yield_eq_foldl _ _

-- Pure `foldl` reformulation of the imperative `Id.run do` body of `synthPerm`.
private theorem synthPerm_fold (ws : List W) (image : ℕ → ℕ) :
    synthPerm ws image = ((List.finRange ws.length).foldl (pivotRow ws.get)
      (startRows ws.length image, Equiv.refl _)).2 := by
  unfold synthPerm
  dsimp only [Id.run, bind, pure, Id.instMonad]
  apply congrArg Prod.snd
  apply id_loop
  intro i s
  dsimp only [pivotRow]
  cases hj : (List.finRange ws.length).find?
      (fun j ↦ i.val ≤ j.val && (s.1[j.val]?.getD 0).testBit i.val) with
  | none => rfl
  | some j =>
    apply congrArg ForInStep.yield
    simp only [Prod.mk.eta]
    apply id_loop
    intro l b
    dsimp only [addRow]
    split <;> rfl

/-- Polynomial evaluation on packed little-endian `d`-bit symbols, matching the wire decoder:
unpacks `src.length` symbols from `packed`, interpolates to each point in `dst`, and repacks the
resulting `d`-bit symbols little-endian. -/
@[expose] def evalPacked (d m : ℕ) (src dst : List ℕ) (packed : ℕ) : ℕ :=
  let values := (List.range src.length).map fun j ↦ (packed >>> (j * d)) % (2 ^ d)
  (dst.map fun z ↦ gfLagrange (gfTimes d m) (2 ^ d) src z values).foldr
    (fun x ys ↦ x + 2 ^ d * ys) 0

/-- Decoder nodes start at `0` and take up to `(L - 1) / 2` more points, using omitted labels
in increasing order before the supplied points. For a legal mask every omitted label fits,
and the extra points are taken from the retained lanes in list order. -/
@[expose] def decoderTargets (L : ℕ) (pts : List ℕ) : List ℕ :=
  0 :: (((List.range' 1 L).filter fun j ↦ !pts.contains j) ++ pts).take ((L - 1) / 2)

/-- Pure `foldl` form of the residual CNOT shear layer from pivot wires `piv` into tail wires
`tail` controlled by the binary column matrix `image (2^i)`. -/
@[expose] def shearFold {n k : ℕ} (piv : Fin n → W) (tail : Fin k → W) (image : ℕ → ℕ) :
    Equiv.Perm (W → Fin 2) :=
  (List.finRange n).foldl (fun e i ↦ (List.finRange k).foldl
    (fun a j ↦ if (image (2 ^ i.val)).testBit j.val then a.trans (cnotPerm (piv i) (tail j))
      else a) e) (Equiv.refl _)

/-- Factorization of `decodeLanesPerm` into the pure residual shear `shearFold` followed by the
inverse of Gauss-Jordan synthesis `synthPerm` on the pivot register. -/
theorem decodeLanesPerm_fold (d L m : ℕ) (kept : List ℕ) (wires : List W) :
    let k := (L - 1) / 2 + 1
    let pts := kept.map (· + 1)
    let piv := wires.take (k * d)
    let tail := wires.drop (k * d)
    decodeLanesPerm d L m kept wires =
      (shearFold piv.get tail.get (evalPacked d m (pts.take k) (pts.drop k))).trans
        (synthPerm piv (evalPacked d m (decoderTargets L pts) (pts.take k))).symm := by
  dsimp only [decodeLanesPerm, shearFold, Id.run, bind, pure, Id.instMonad]
  congr 1
  apply id_loop
  intro i e
  apply congrArg ForInStep.yield
  apply id_loop
  intro j a
  have hy {A : Type} (b : Bool) (x y : A) :
      (if b then ForInStep.yield x else .yield y) = .yield (if b then x else y) := by
    cases b <;> rfl
  exact hy _ _ _

-- Relational closure package for propagating a relation `P` between wire permutations across
-- `refl`, wire swaps, CNOTs, composition, and inversion.
private structure WireLaw {V : Type} [DecidableEq V] (R : W → V → Prop)
    (P : Equiv.Perm (W → Fin 2) → Equiv.Perm (V → Fin 2) → Prop) : Prop where
  refl : P (Equiv.refl _) (Equiv.refl _)
  swap : ∀ {a b c t}, R a c → R b t →
    P ((Equiv.swap a b).arrowCongr (Equiv.refl _)) ((Equiv.swap c t).arrowCongr (Equiv.refl _))
  cnot : ∀ {a b c t}, R a c → R b t → P (cnotPerm a b) (cnotPerm c t)
  trans : ∀ {a b c t}, P a c → P b t → P (a.trans b) (c.trans t)
  symm : ∀ {a b}, P a b → P a.symm b.symm

-- Relational transport through the Gauss-Jordan elimination loop.
private theorem synthFold_law {V : Type} [DecidableEq V] {n : ℕ}
    {R : W → V → Prop} {P} (law : WireLaw R P) (u : Fin n → W) (v : Fin n → V)
    (huv : ∀ i, R (u i) (v i)) (image : ℕ → ℕ) :
    P ((List.finRange n).foldl (pivotRow u) (startRows n image, Equiv.refl _)).2
      ((List.finRange n).foldl (pivotRow v) (startRows n image, Equiv.refl _)).2 := by
  apply And.right (a := ((List.finRange n).foldl (pivotRow u) (startRows n image, Equiv.refl _)).1 =
    ((List.finRange n).foldl (pivotRow v) (startRows n image, Equiv.refl _)).1)
  apply List.foldl_rel (f := pivotRow u) (g := pivotRow v)
    (r := fun s t ↦ s.1 = t.1 ∧ P s.2 t.2) ⟨rfl, law.refl⟩
  rintro i _ ⟨rows, e⟩ ⟨_, f⟩ ⟨rfl, hef⟩
  dsimp only [pivotRow]
  split
  · exact ⟨rfl, hef⟩
  · rename_i j _
    apply List.foldl_rel (f := addRow u i _) (g := addRow v i _)
      (r := fun s t ↦ s.1 = t.1 ∧ P s.2 t.2)
      ⟨rfl, law.trans (law.swap (huv i) (huv j)) hef⟩
    rintro l _ ⟨rows, e⟩ ⟨_, f⟩ ⟨rfl, hef⟩
    dsimp only [addRow]
    split
    · exact ⟨rfl, law.trans (law.cnot (huv i) (huv l)) hef⟩
    · exact ⟨rfl, hef⟩

private theorem synthPerm_law {V : Type} [DecidableEq V] {R : W → V → Prop} {P}
    (law : WireLaw R P) {ws : List W} {vs : List V} (hr : List.Forall₂ R ws vs) (image : ℕ → ℕ) :
    P (synthPerm ws image) (synthPerm vs image) := by
  rw [synthPerm_fold, synthPerm_fold]
  have aux {n k : ℕ} (u : Fin n → W) (v : Fin k → V) (he : n = k)
      (huv : ∀ i, R (u i) (v (Fin.cast he i))) :
      P ((List.finRange n).foldl (pivotRow u) (startRows n image, Equiv.refl _)).2
        ((List.finRange k).foldl (pivotRow v) (startRows k image, Equiv.refl _)).2 := by
    subst k
    exact synthFold_law law u v huv _
  apply aux _ _ hr.length_eq
  exact fun i ↦ hr.get i.isLt ((Fin.cast hr.length_eq i).isLt)

private theorem shearFold_law {V : Type} [DecidableEq V] {R : W → V → Prop} {P}
    (law : WireLaw R P) {n k : ℕ} {u : Fin n → W} {v : Fin n → V}
    {ut : Fin k → W} {vt : Fin k → V}
    (hu : ∀ i, R (u i) (v i)) (ht : ∀ j, R (ut j) (vt j)) (image : ℕ → ℕ) :
    P (shearFold u ut image) (shearFold v vt image) := by
  apply List.foldl_rel law.refl
  intro i _ e f hef
  apply List.foldl_rel hef
  intro j _ e f hef
  split
  · exact law.trans hef (law.cnot (hu i) (ht j))
  · exact hef

private theorem shearLists_law {V : Type} [DecidableEq V] {R : W → V → Prop} {P}
    (law : WireLaw R P) {a b : List W} {c t : List V} (ha : List.Forall₂ R a c)
    (hb : List.Forall₂ R b t) (image : ℕ → ℕ) :
    P (shearFold a.get b.get image) (shearFold c.get t.get image) := by
  have aux {n k n' k' : ℕ} (u : Fin n → W) (v : Fin n' → V) (w : Fin k → W) (z : Fin k' → V)
      (he : n = n') (he' : k = k') (hu : ∀ i, R (u i) (v (Fin.cast he i)))
      (hw : ∀ j, R (w j) (z (Fin.cast he' j))) :
      P (shearFold u w image) (shearFold v z image) := by
    subst n' k'
    exact shearFold_law law hu hw image
  apply aux _ _ _ _ ha.length_eq hb.length_eq
  · exact fun i ↦ ha.get i.isLt ((Fin.cast ha.length_eq i).isLt)
  · exact fun i ↦ hb.get i.isLt ((Fin.cast hb.length_eq i).isLt)

private theorem decoder_law {V : Type} [DecidableEq V] {R : W → V → Prop} {P}
    (law : WireLaw R P) {ws : List W} {vs : List V} (hr : List.Forall₂ R ws vs)
    (d L m : ℕ) (kept : List ℕ) :
    P (decodeLanesPerm d L m kept ws) (decodeLanesPerm d L m kept vs) := by
  rw [decodeLanesPerm_fold, decodeLanesPerm_fold]
  exact law.trans (shearLists_law law (List.forall₂_take _ hr) (List.forall₂_drop _ hr) _)
    (law.symm (synthPerm_law law (List.forall₂_take _ hr) _))

/-- Pointwise evaluation rule for `cnotPerm c t` at wire `w`. -/
theorem cnotPerm_apply (c t : W) (x : W → Fin 2) (w : W) :
    cnotPerm c t x w = if c ≠ t ∧ w = t ∧ x c = 1 then Equiv.swap 0 1 (x w) else x w := by
  by_cases hc : c = t <;> simp [cnotPerm, hc]

/-- Every `cnotPerm c t` is self-inverse. -/
theorem cnotPerm_symm (c t : W) : (cnotPerm c t).symm = cnotPerm c t := by
  unfold cnotPerm
  split <;> rfl

/-- `cnotPerm c t` leaves every wire other than its target `t` unchanged. -/
theorem cnotPerm_of_ne_target (c t : W) (x : W → Fin 2) {w : W} (hw : w ≠ t) :
    cnotPerm c t x w = x w := by simp [cnotPerm_apply, hw]

-- Instantiation of `WireLaw` certifying that wires outside the touched set are never modified.
private theorem fixed_law (w : W) :
    WireLaw (fun a (b : W) ↦ a ≠ w ∧ a = b) (fun e _ ↦ ∀ x, e x w = x w) where
  refl _ := rfl
  swap := by
    intro a b c t ha hb x
    change x ((Equiv.swap a b) w) = x w
    rw [Equiv.swap_apply_of_ne_of_ne ha.1.symm hb.1.symm]
  cnot := fun _ hb x ↦ cnotPerm_of_ne_target _ _ x hb.1.symm
  trans := fun he hf x ↦ (hf _).trans (he x)
  symm := fun {e} _ he x ↦ by simpa using (he (e.symm x)).symm

/-- `synthPerm ws image` acts as the identity on every wire `w ∉ ws`. -/
theorem synthPerm_of_notMem (ws : List W) (image : ℕ → ℕ) {w : W} (hw : w ∉ ws)
    (x : W → Fin 2) : synthPerm ws image x w = x w := by
  exact synthPerm_law (fixed_law w) ((List.forall₂_same (l := ws)).mpr
    (fun a ha ↦ ⟨fun e ↦ hw (e ▸ ha), rfl⟩)) image x

/-- `decodeLanesPerm` acts as the identity on every wire `w ∉ ws`, for arbitrary bit strings. -/
theorem decodeLanesPerm_of_notMem (d L m : ℕ) (kept : List ℕ) (ws : List W) {w : W}
    (hw : w ∉ ws) (x : W → Fin 2) : decodeLanesPerm d L m kept ws x w = x w := by
  exact decoder_law (fixed_law w) ((List.forall₂_same (l := ws)).mpr
    (fun a ha ↦ ⟨fun e ↦ hw (e ▸ ha), rfl⟩)) _ _ _ _ x

-- Instantiation of `WireLaw` certifying that agreement on `ws` is preserved in both directions.
private theorem eqOn_law (ws : List W) :
    WireLaw (fun a (b : W) ↦ a = b ∧ a ∈ ws)
      (fun e f ↦ ∀ x y, (∀ w ∈ ws, x w = y w) ↔ ∀ w ∈ ws, e x w = f y w) := by
  have hswap {a b : W} (ha : a ∈ ws) (hb : b ∈ ws) {w : W} (hw : w ∈ ws) :
      (Equiv.swap a b) w ∈ ws := by
    rw [Equiv.swap_apply_def]
    split <;> first | assumption | split <;> assumption
  have hcnot {a b : W} (ha : a ∈ ws) {x y : W → Fin 2} (he : ∀ w ∈ ws, x w = y w) :
      ∀ w ∈ ws, cnotPerm a b x w = cnotPerm a b y w := by
    intro w hw
    simp only [cnotPerm_apply, he w hw, he a ha]
  constructor
  · exact fun _ _ ↦ Iff.rfl
  · rintro a b _ _ ⟨rfl, ha⟩ ⟨rfl, hb⟩ x y
    constructor
    · exact fun he w hw ↦ he _ (hswap ha hb hw)
    · intro he w hw
      simpa using he _ (hswap ha hb hw)
  · rintro a b _ _ ⟨rfl, ha⟩ ⟨rfl, _⟩ x y
    refine ⟨hcnot ha, fun he ↦ ?_⟩
    have hh := hcnot (b := b) ha he
    have inv (z : W → Fin 2) : cnotPerm a b (cnotPerm a b z) = z :=
      by simpa only [cnotPerm_symm] using (cnotPerm a b).symm_apply_apply z
    simpa only [inv] using hh
  · exact fun he hf x y ↦ (he x y).trans (hf _ _)
  · intro e f he x y
    simpa using (he (e.symm x) (f.symm y)).symm

/-- Locality of `decodeLanesPerm`: the output bits on `ws` depend only on the input bits on `ws`,
even on non-codeword assignments. -/
theorem decodeLanesPerm_eqOn (d L m : ℕ) (kept : List ℕ) (ws : List W) (x y : W → Fin 2)
    (hxy : ∀ w ∈ ws, x w = y w) :
    ∀ w ∈ ws, decodeLanesPerm d L m kept ws x w = decodeLanesPerm d L m kept ws y w :=
  (decoder_law (eqOn_law ws) (List.forall₂_same.mpr (fun _ hw ↦ ⟨rfl, hw⟩)) d L m kept x y).mp hxy

/-- Relabeling wires along a bijection `σ : W ≃ V` conjugates `decodeLanesPerm` across the whole
basis space, including on dishonest payloads. -/
theorem decodeLanesPerm_map {V : Type} [DecidableEq V] (σ : W ≃ V) (d L m : ℕ)
    (kept : List ℕ) (ws : List W) :
    let rename := σ.arrowCongr (Equiv.refl (Fin 2))
    decodeLanesPerm d L m kept (ws.map σ) =
      rename.symm.trans ((decodeLanesPerm d L m kept ws).trans rename) := by
  let rename := σ.arrowCongr (Equiv.refl (Fin 2))
  have law : WireLaw (fun w v ↦ σ w = v) (fun e f ↦ ∀ x, f (rename x) = rename (e x)) := by
    constructor
    · exact fun _ ↦ rfl
    · rintro a b _ _ rfl rfl x
      funext v
      obtain ⟨w, rfl⟩ := σ.surjective v
      change x (σ.symm ((Equiv.swap (σ a) (σ b)) (σ w))) = x ((Equiv.swap a b) (σ.symm (σ w)))
      by_cases ha : w = a <;> by_cases hb : w = b <;>
        simp [Equiv.swap_apply_def, σ.injective.eq_iff, ha, hb]
    · rintro a b _ _ rfl rfl x
      funext v
      obtain ⟨w, rfl⟩ := σ.surjective v
      change cnotPerm (σ a) (σ b) (rename x) (σ w) = cnotPerm a b x (σ.symm (σ w))
      simp [cnotPerm_apply, rename]
    · intro a b c t ha hb x
      exact (congrArg t (ha x)).trans (hb (a x))
    · intro a b he x
      apply b.injective
      rw [Equiv.apply_symm_apply, he, Equiv.apply_symm_apply]
  have hr : List.Forall₂ (fun w v ↦ σ w = v) ws (ws.map σ) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl)
  have he := decoder_law law hr d L m kept
  apply Equiv.ext
  intro x
  have hh := he (rename.symm x)
  rw [rename.apply_symm_apply] at hh
  exact hh

/-- Composing two lane decoders on disjoint wire lists `a` and `b` acts as the first decoder on
`a`, as the second decoder on `b`, and as the identity outside `a ∪ b`. -/
theorem decodeLanesPerm_disjoint_apply (d L m d' L' m' : ℕ) (kept kept' : List ℕ)
    (a b : List W) (hab : Disjoint a.toFinset b.toFinset) (x : W → Fin 2) :
    let e := decodeLanesPerm d L m kept a
    let f := decodeLanesPerm d' L' m' kept' b
    (∀ w ∈ a, (e.trans f) x w = e x w) ∧ (∀ w ∈ b, (e.trans f) x w = f x w) ∧
      ∀ w ∉ a, w ∉ b → (e.trans f) x w = x w := by
  have hn {w : W} (ha : w ∈ a) (hb : w ∈ b) := Finset.disjoint_left.mp hab
    (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb)
  refine ⟨fun w hw ↦ decodeLanesPerm_of_notMem _ _ _ _ b (hn hw) _, ?_, ?_⟩
  · exact decodeLanesPerm_eqOn _ _ _ _ b _ x
      (fun w hw ↦ decodeLanesPerm_of_notMem _ _ _ _ a (fun ha ↦ hn ha hw) x)
  · intro w ha hb
    exact (decodeLanesPerm_of_notMem _ _ _ _ b hb _).trans
      (decodeLanesPerm_of_notMem _ _ _ _ a ha x)

/-- Two lane decoders supported on disjoint wire lists commute as permutations of `W → Fin 2`. -/
theorem decodeLanesPerm_commute (d L m d' L' m' : ℕ) (kept kept' : List ℕ)
    (a b : List W) (hab : Disjoint a.toFinset b.toFinset) :
    let e := decodeLanesPerm d L m kept a
    let f := decodeLanesPerm d' L' m' kept' b
    e.trans f = f.trans e := by
  apply Equiv.ext
  intro x
  funext w
  have h₁ := decodeLanesPerm_disjoint_apply d L m d' L' m' kept kept' a b hab x
  have h₂ := decodeLanesPerm_disjoint_apply d' L' m' d L m kept' kept b a hab.symm x
  by_cases ha : w ∈ a
  · exact (h₁.1 _ ha).trans (h₂.2.1 _ ha).symm
  by_cases hb : w ∈ b
  · exact (h₁.2.1 _ hb).trans (h₂.1 _ hb).symm
  exact (h₁.2.2 _ ha hb).trans (h₂.2.2 _ hb ha).symm

/-- Coefficient at bit position `i` of a packed binary column, interpreted in `ZMod 2`. -/
@[expose] def bitField (v i : ℕ) : ZMod 2 := if v.testBit i then 1 else 0

/-- Bit extraction turns bitwise XOR into addition in `ZMod 2`. -/
theorem bitField_xor (v w i : ℕ) :
    bitField (v ^^^ w) i = bitField v i + bitField w i := by
  simp only [bitField, Nat.testBit_xor]
  cases v.testBit i <;> cases w.testBit i <;> decide

private def wordAt (rs : List ℕ) {n : ℕ} (i : Fin n) : ℕ := rs[i.val]?.getD 0

private def rowMatrix (n : ℕ) (rs : List ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j ↦ bitField (wordAt rs i) j.val

-- `startRows` transposes the column oracle `image (2^j)` into a row-major bit-packed matrix.
private theorem startRows_matrix (n : ℕ) (image : ℕ → ℕ) (i j : Fin n) :
    rowMatrix n (startRows n image) i j = bitField (image (2 ^ j.val)) i.val := by
  let is := List.finRange n
  let cols := is.map fun j ↦ image (2 ^ j.val)
  let hit (k : Fin n) := (wordAt cols k).testBit i.val
  let op (v : ℕ) (k : Fin n) := if hit k then v ||| (1 <<< k.val) else v
  have aux (ls : List (Fin n)) (v : ℕ) :
      (ls.foldl op v).testBit j.val = (v.testBit j.val || (decide (j ∈ ls) && hit j)) := by
    induction ls generalizing v with
    | nil => simp
    | cons k ks ih =>
      rw [List.foldl_cons, ih]
      by_cases hj : j = k
      · subst k
        cases hh : hit j <;> simp [op, hh, Nat.testBit_or, Nat.one_shiftLeft]
      · have hk : k.val ≠ j.val := fun e ↦ hj (Fin.ext e.symm)
        cases hh : hit k <;> simp [op, hh, hj, hk, Nat.testBit_or, Nat.one_shiftLeft]
  have hget (g : Fin n → ℕ) (k : Fin n) : wordAt (is.map g) k = g k := by
    simp [wordAt, is]
  change bitField (wordAt (is.map _) i) j.val = _
  rw [hget]
  change (if (is.foldl op 0).testBit j.val then _ else _) = _
  rw [aux]
  simp [is, hit, cols, hget, bitField]

private def swapRows {n : ℕ} (rs : List ℕ) (i j : Fin n) : List ℕ :=
  (rs.set i.val (wordAt rs j)).set j.val (wordAt rs i)

private def xorRow {n : ℕ} (rs : List ℕ) (l : Fin n) (v : ℕ) : List ℕ :=
  rs.set l.val (wordAt rs l ^^^ v)

private theorem wordAt_set {n : ℕ} {rs : List ℕ} (hr : rs.length = n)
    (i j : Fin n) (v : ℕ) : wordAt (rs.set i.val v) j = if j = i then v else wordAt rs j := by
  by_cases h : j = i
  · subst j
    simp [wordAt, List.getElem?_set_self (by rw [hr]; exact i.isLt)]
  · have hij : i.val ≠ j.val := fun he ↦ h (Fin.ext he.symm)
    simp [wordAt, List.getElem?_set_ne hij, h]

private theorem wordAt_swap {n : ℕ} {rs : List ℕ} (hr : rs.length = n) (i j a : Fin n) :
    wordAt (swapRows rs i j) a = wordAt rs (Equiv.swap i j a) := by
  simp only [swapRows, wordAt_set (hr := (List.length_set ..).trans hr), wordAt_set hr]
  by_cases hi : a = i <;> by_cases hj : a = j <;> simp_all [Equiv.swap_apply_def]

private def addCoordinate {n : ℕ} (i l : Fin n) (x : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun a ↦ if a = l then x l + x i else x a

private theorem addCoordinate_inv {n : ℕ} {i l : Fin n} (hil : i ≠ l) :
    Function.Involutive (addCoordinate i l) := by
  intro x
  funext a
  by_cases h : a = l <;> simp [addCoordinate, h, hil, add_assoc, CharTwo.add_self_eq_zero]

private theorem xorRow_matrix {n : ℕ} {rs : List ℕ} (hr : rs.length = n) (i l a j : Fin n) :
    rowMatrix n (xorRow rs l (wordAt rs i)) a j =
      addCoordinate i l (fun b ↦ rowMatrix n rs b j) a := by
  simp only [rowMatrix, xorRow, wordAt_set hr, addCoordinate]
  split <;> simp [bitField_xor]

private theorem xorRow_mulVec {n : ℕ} {rs : List ℕ} (hr : rs.length = n) (i l : Fin n)
    (v : Fin n → ZMod 2) : (rowMatrix n (xorRow rs l (wordAt rs i))).mulVec v =
      addCoordinate i l ((rowMatrix n rs).mulVec v) := by
  funext a
  by_cases ha : a = l <;>
    simp [Matrix.mulVec, dotProduct, xorRow_matrix hr, addCoordinate, ha, add_mul,
      Finset.sum_add_distrib]

private theorem swapRows_mulVec {n : ℕ} {rs : List ℕ} (hr : rs.length = n) (i j : Fin n)
    (v : Fin n → ZMod 2) (a : Fin n) :
    (rowMatrix n (swapRows rs i j)).mulVec v a = (rowMatrix n rs).mulVec v (Equiv.swap i j a) := by
  simp [Matrix.mulVec, dotProduct, rowMatrix, wordAt_swap hr]

/-- Restrict a global bit assignment `x : W → Fin 2` along an indexed wire family `u : Fin n → W`
and view the resulting bits as a vector in `Fin n → ZMod 2`. -/
@[expose] def restrictBits {n : ℕ} (u : Fin n → W) (x : W → Fin 2) : Fin n → ZMod 2 :=
  fun i ↦ x (u i)

private theorem cnot_restrict {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    {i l : Fin n} (hil : i ≠ l) (x : W → Fin 2) :
    restrictBits u (cnotPerm (u i) (u l) x) = addCoordinate i l (restrictBits u x) := by
  funext a
  change cnotPerm (u i) (u l) x (u a) = _
  rw [cnotPerm_apply]
  by_cases ha : a = l
  · subst a
    have hh : ∀ b c : Fin 2, (if c = 1 then Equiv.swap 0 1 b else b) =
        HAdd.hAdd (α := ZMod 2) (β := ZMod 2) b c := by decide
    simpa [hu.eq_iff, hil, addCoordinate, restrictBits] using hh (x (u l)) (x (u i))
  · simp [hu.ne ha, ha, addCoordinate, restrictBits]

private theorem swap_restrict {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    (i j a : Fin n) : Equiv.swap (u i) (u j) (u a) = u (Equiv.swap i j a) := by
  by_cases hi : a = i <;> by_cases hj : a = j <;> simp [Equiv.swap_apply_def, hu.eq_iff, hi, hj]

-- Loop invariant of Gauss-Jordan synthesis: the current matrix `R` stays invertible and satisfies
-- `restrict (E⁻¹ x) = R * M⁻¹ * restrict x`, so reducing `R` to `I` makes `E` realize `M`.
private structure SynthInv {n : ℕ} (u : Fin n → W)
    (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (s : List ℕ × Equiv.Perm (W → Fin 2)) : Prop where
  len : s.1.length = n
  inj : Function.Injective (rowMatrix n s.1).mulVec
  effect : ∀ x, restrictBits u (s.2.symm x) =
    (rowMatrix n s.1).mulVec (M.symm (restrictBits u x))

omit [DecidableEq W] in
private theorem startRows_inv {n : ℕ} (u : Fin n → W) (image : ℕ → ℕ)
    (M : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (hm : ∀ i j : Fin n, bitField (image (2 ^ j.val)) i = M (Pi.single j 1) i) :
    SynthInv u M (startRows n image, Equiv.refl _) := by
  let A := rowMatrix n (startRows n image)
  have he : A.mulVecLin = M.toLinearMap := by
    apply LinearMap.pi_ext
    intro j r
    have h₀ : A.mulVec (Pi.single j 1) = M (Pi.single j 1) := by
      rw [Matrix.mulVec_single_one]
      exact funext fun i ↦ (startRows_matrix n image i j).trans (hm i j)
    have h₁ : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    obtain rfl | rfl := h₁ r
    · simp
    · exact h₀
  have hh (v : Fin n → ZMod 2) : A.mulVec v = M v := LinearMap.congr_fun he v
  refine ⟨by simp [startRows], fun a b hab ↦ M.injective ((hh a).symm.trans (hab.trans (hh b))),
    fun x ↦ ?_⟩
  exact ((hh _).trans (M.apply_symm_apply _)).symm

private theorem inv_swap {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    {M s} (h : SynthInv u M s) (i j : Fin n) :
    SynthInv u M (swapRows s.1 i j, ((Equiv.swap (u i) (u j)).arrowCongr (Equiv.refl _)).trans
      s.2) := by
  refine ⟨by simp [swapRows, h.len], ?_, ?_⟩
  · intro a b hab
    apply h.inj
    funext l
    have hh := congrFun hab (Equiv.swap i j l)
    simpa only [swapRows_mulVec h.len, Equiv.swap_apply_self] using hh
  · intro x
    funext a
    rw [swapRows_mulVec h.len, ← h.effect]
    change s.2.symm x (Equiv.swap (u i) (u j) (u a)) = _
    rw [swap_restrict hu]
    rfl

private theorem inv_xor {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    {M s} (h : SynthInv u M s) {i l : Fin n} (hil : i ≠ l) :
    SynthInv u M (xorRow s.1 l (wordAt s.1 i), (cnotPerm (u i) (u l)).trans s.2) := by
  refine ⟨by simp [xorRow, h.len], ?_, ?_⟩
  · intro a b hab
    apply h.inj
    apply (addCoordinate_inv hil).injective
    simpa only [xorRow_mulVec h.len] using hab
  · intro x
    change restrictBits u ((cnotPerm (u i) (u l)).symm (s.2.symm x)) = _
    rw [cnotPerm_symm, cnot_restrict hu hil, h.effect, xorRow_mulVec h.len]

-- Columns `0 .. k - 1` have already been reduced to standard unit vectors.
private def Normal {n : ℕ} (k : ℕ) (rs : List ℕ) : Prop :=
  ∀ (a j : Fin n), j.val < k → rowMatrix n rs a j = if a = j then 1 else 0

-- Invertibility plus column-`< i` normalization guarantees a nonzero pivot in column `i` at or
-- below row `i` (otherwise column `i` would lie in the span of columns `0 .. i - 1`).
private theorem pivot_exists {n : ℕ} {rs : List ℕ} (i : Fin n)
    (hinj : Function.Injective (rowMatrix n rs).mulVec) (hn : Normal (n := n) i.val rs) :
    ∃ j : Fin n, i ≤ j ∧ (wordAt rs j).testBit i = true := by
  by_contra! h
  let A := rowMatrix n rs
  let v (k : Fin n) := A k i
  have hv (k : Fin n) (hk : i ≤ k) : v k = 0 := by
    simp [v, A, rowMatrix, bitField, h k hk]
  have hfix : A.mulVec v = v := by
    funext a
    change ∑ j : Fin n, A a j * v j = v a
    calc
      _ = ∑ j : Fin n, (if a = j then (1 : ZMod 2) else 0) * v j := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : j.val < i.val
        · rw [show A a j = _ from hn a j hj]
        · simp [hv j (not_lt.mp hj)]
      _ = _ := by simp
  have he : Pi.single i (1 : ZMod 2) = v := hinj
    ((A.mulVec_single_one i).trans hfix.symm)
  have hi := congrFun he i
  simp [hv i (le_refl _)] at hi

private def Solved {n : ℕ} (i k : Fin n) (rs : List ℕ) : Prop :=
  rowMatrix n rs k i = if k = i then 1 else 0

-- Inner-loop invariant while clearing column `i` using the swapped pivot row.
private structure Clearing {n : ℕ} (u : Fin n → W) (M) (i : Fin n) (pivot : ℕ)
    (s : List ℕ × Equiv.Perm (W → Fin 2)) : Prop where
  inv : SynthInv u M s
  normal : Normal (n := n) i.val s.1
  pivot_eq : wordAt s.1 i = pivot
  pivot_bit : pivot.testBit i = true

private theorem clear_step {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    {M s i pivot} (hs : Clearing u M i pivot s) (l : Fin n) :
    let t := addRow u i pivot s l
    Clearing u M i pivot t ∧ Solved i l t.1 ∧ ∀ k, Solved i k s.1 → Solved i k t.1 := by
  dsimp only [addRow]
  split
  · rename_i htest
    obtain ⟨hl, hb⟩ := Bool.and_eq_true_iff.mp htest
    have hl' : l ≠ i := by simpa using hl
    change (wordAt s.1 l).testBit i = true at hb
    let rs := xorRow s.1 l pivot
    have he : ∀ a j, rowMatrix n rs a j =
        addCoordinate i l (fun b ↦ rowMatrix n s.1 b j) a := by
      intro a j
      dsimp only [rs]
      rw [← hs.pivot_eq, xorRow_matrix hs.inv.len]
    have hni (j : Fin n) (hj : j.val < i.val) : i ≠ j := fun e ↦ by subst j; omega
    have norm' : Normal (n := n) i.val rs := by
      intro a j hj
      rw [he]
      simp only [addCoordinate, hs.normal l j hj, hs.normal i j hj, hs.normal a j hj,
        ite_eq_right (hni j hj), add_zero]
      by_cases hal : a = l <;> simp [hal]
    have hd : Solved i l rs := by
      rw [Solved, he]
      simp [addCoordinate, hl', rowMatrix, bitField, hb, hs.pivot_eq, hs.pivot_bit,
        CharTwo.add_self_eq_zero]
    refine ⟨⟨hs.pivot_eq ▸ inv_xor hu hs.inv hl'.symm, norm', ?_, hs.pivot_bit⟩, hd, ?_⟩
    · change wordAt (s.1.set _ _) i = _
      simp [wordAt_set hs.inv.len, hl'.symm, hs.pivot_eq]
    · intro k hk
      by_cases hkl : k = l
      · subst k
        exact hd
      · change Solved i k rs
        rw [Solved, he, addCoordinate, ite_eq_right hkl]
        exact hk
  · rename_i htest
    refine ⟨hs, ?_, fun _ hk ↦ hk⟩
    by_cases hli : l = i
    · subst l
      simp [Solved, rowMatrix, bitField, hs.pivot_eq, hs.pivot_bit]
    · have hbit : (wordAt s.1 l).testBit i = false := by
        simpa [hli, wordAt] using htest
      simp [Solved, rowMatrix, bitField, hli, hbit]

private theorem clear_loop {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    {M i pivot} (ks : List (Fin n)) (s) (hs : Clearing u M i pivot s) :
    let t := ks.foldl (addRow u i pivot) s
    Clearing u M i pivot t ∧ ∀ k, k ∈ ks ∨ Solved i k s.1 → Solved i k t.1 := by
  induction ks generalizing s with
  | nil => exact ⟨hs, fun _ hk ↦ hk.resolve_left (List.not_mem_nil)⟩
  | cons l ks ih =>
    obtain ⟨ht, hl, hkeep⟩ := clear_step hu hs l
    obtain ⟨hf, hh⟩ := ih _ ht
    refine ⟨hf, fun k hk ↦ hh k ?_⟩
    rcases hk with hk | hk
    · obtain rfl | hk := List.mem_cons.mp hk
      · exact Or.inr hl
      · exact Or.inl hk
    · exact Or.inr (hkeep _ hk)

private theorem pivot_step {n : ℕ} {u : Fin n → W} (hu : Function.Injective u)
    {M s} (hs : SynthInv u M s) (i : Fin n) (hn : Normal (n := n) i.val s.1) :
    SynthInv u M (pivotRow u s i) ∧ Normal (n := n) (i.val + 1) (pivotRow u s i).1 := by
  obtain ⟨b, hb, hbit⟩ := pivot_exists i hs.inj hn
  let pred (j : Fin n) := decide (i.val ≤ j.val) && (wordAt s.1 j).testBit i.val
  have hex : ((List.finRange n).find? pred).isSome :=
    List.find?_isSome.mpr ⟨b, List.mem_finRange _, by simp [pred, hb, hbit]⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hex
  have hpred := List.find?_some hj
  obtain ⟨hij, hbit'⟩ := Bool.and_eq_true_iff.mp hpred
  have hij' : i.val ≤ j.val := of_decide_eq_true hij
  let t := (swapRows s.1 i j, ((Equiv.swap (u i) (u j)).arrowCongr (Equiv.refl _)).trans s.2)
  have ht : Clearing u M i (wordAt s.1 j) t := by
    refine ⟨inv_swap hu hs _ _, ?_, ?_, hbit'⟩
    · intro a k hk
      change bitField (wordAt (swapRows s.1 i j) a) k = _
      rw [wordAt_swap hs.len]
      have he := hn (Equiv.swap i j a) k hk
      change rowMatrix n s.1 (Equiv.swap i j a) k = _
      rw [he]
      have hki : k ≠ i := fun e ↦ by subst k; omega
      have hkj : k ≠ j := fun e ↦ by subst k; omega
      simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hki hkj]
    · change wordAt (swapRows s.1 i j) i = _
      rw [wordAt_swap hs.len, Equiv.swap_apply_left]
  obtain ⟨hf, hn'⟩ := clear_loop hu (List.finRange n) t ht
  dsimp only [pivotRow]
  rw [show (List.finRange n).find? (fun j ↦ decide (i.val ≤ j.val) &&
    (s.1[j.val]?.getD 0).testBit i.val) = some j from hj]
  refine ⟨hf.inv, fun a k hk ↦ ?_⟩
  by_cases he : k = i
  · subst k
    exact hn' _ (Or.inl (List.mem_finRange _))
  · exact hf.normal _ _ (by have hh : k.val ≠ i.val := Fin.val_ne_of_ne he; omega)

/-- The gate accumulator `synthPerm` realizes the *forward* binary linear isomorphism `M` whose
columns are the basis images `image (2^j)` on duplicate-free wires `ws`. -/
theorem synthPerm_exact (ws : List W) (hw : ws.Nodup) (image : ℕ → ℕ)
    (M : (Fin ws.length → ZMod 2) ≃ₗ[ZMod 2] (Fin ws.length → ZMod 2))
    (hm : ∀ i j : Fin ws.length, bitField (image (2 ^ j.val)) i = M (Pi.single j 1) i)
    (x : W → Fin 2) :
    (fun i ↦ (show ZMod 2 from synthPerm ws image x (ws.get i))) =
      M (fun i ↦ (show ZMod 2 from x (ws.get i))) := by
  let n := ws.length
  let is := List.finRange n
  let init := (startRows n image, Equiv.refl (W → Fin 2))
  let state (k : ℕ) := (is.take k).foldl (pivotRow ws.get) init
  have inv (k : ℕ) (hk : k ≤ n) : SynthInv ws.get M (state k) ∧ Normal (n := n) k (state k).1 := by
    induction k with
    | zero => exact ⟨startRows_inv ws.get image M hm, fun _ _ hlt ↦ (Nat.not_lt_zero _ hlt).elim⟩
    | succ k ih =>
      have hk' : k < n := hk
      have hi : k < is.length := by simpa [is] using hk'
      obtain ⟨hs, hn⟩ := ih (by omega)
      have hh := pivot_step (fun _ _ he ↦ hw.get_inj_iff.mp he) hs (⟨k, hk'⟩ : Fin n) hn
      simpa only [state, List.take_succ_eq_append_getElem hi, List.foldl_append, List.foldl_cons,
        List.foldl_nil, is, List.getElem_finRange, Fin.cast_mk] using hh
  obtain ⟨hs, hn⟩ := inv n (le_refl _)
  have tall : is.take n = is := List.take_of_length_le (by simp [is])
  have he : synthPerm ws image = (state n).2 := by
    rw [synthPerm_fold]
    change _ = (List.foldl (pivotRow ws.get) init (is.take n)).2
    rw [tall]
  have hid : rowMatrix n (state n).1 = 1 := by
    ext a j
    rw [Matrix.one_apply]
    exact hn a j j.isLt
  have hh := hs.effect ((state n).2 x)
  rw [Equiv.symm_apply_apply, hid, Matrix.one_mulVec] at hh
  rw [he]
  exact (M.apply_symm_apply _).symm.trans (congrArg M hh.symm)

/-- View a wire bit `Fin 2` as an element of `ZMod 2`. -/
@[expose] def primeBit (v : Fin 2) : ZMod 2 := v

private def shearGate {n k : ℕ} (u : Fin n → W) (v : Fin k → W) (image : ℕ → ℕ)
    (i : Fin n) (e : Equiv.Perm (W → Fin 2)) (j : Fin k) : Equiv.Perm (W → Fin 2) :=
  if (image (2 ^ i.val)).testBit j.val then e.trans (cnotPerm (u i) (v j)) else e

private theorem target_add {c t : W} (hne : c ≠ t) (x : W → Fin 2) :
    primeBit (cnotPerm c t x t) =
      primeBit (x t) + primeBit (x c) := by
  rw [cnotPerm_apply]
  have hh : ∀ b c : Fin 2, primeBit (if c = 1 then Equiv.swap 0 1 b else b) =
      primeBit b + primeBit c := by decide
  simpa [hne] using hh (x t) (x c)

private theorem shearGate_piv {n k : ℕ} (u : Fin n → W) (v : Fin k → W)
    (huv : ∀ a b, u a ≠ v b) (image : ℕ → ℕ) (i : Fin n) (j : Fin k) (e : Equiv.Perm (W → Fin 2))
    (x : W → Fin 2) (a : Fin n) : shearGate u v image i e j x (u a) = e x (u a) := by
  unfold shearGate
  split
  · exact cnotPerm_of_ne_target _ _ _ (huv _ _)
  · rfl

private theorem shearGate_tail {n k : ℕ} (u : Fin n → W) (v : Fin k → W) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (image : ℕ → ℕ) (i : Fin n) (j : Fin k) (e : Equiv.Perm (W → Fin 2))
    (x : W → Fin 2) (b : Fin k) :
    primeBit (shearGate u v image i e j x (v b)) = primeBit (e x (v b)) +
      (if b = j then bitField (image (2 ^ i.val)) b * primeBit (e x (u i)) else 0) := by
  unfold shearGate
  by_cases hb : b = j
  · subst b
    split <;> rename_i hh
    · simpa [bitField, hh] using target_add (huv i j) (e x)
    · simp [bitField, hh]
  · split
    · simpa only [ite_eq_right hb, add_zero, Equiv.trans_apply] using
        congrArg primeBit (cnotPerm_of_ne_target (u i) (v j) (e x) (hv.ne hb))
    · simp

-- Folding a single pivot wire `u i` across a duplicate-free subset `ls` of tail wires adds the
-- `i`-th column of `image` into the tail bits while leaving every pivot wire untouched.
private theorem shearColumn {n k : ℕ} (u : Fin n → W) (v : Fin k → W) (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (image : ℕ → ℕ) (i : Fin n) (ls : List (Fin k)) (hls : ls.Nodup)
    (e : Equiv.Perm (W → Fin 2)) (x : W → Fin 2) :
    let f := ls.foldl (shearGate u v image i) e
    (∀ a, f x (u a) = e x (u a)) ∧ ∀ b, primeBit (f x (v b)) = primeBit (e x (v b)) +
      if b ∈ ls then bitField (image (2 ^ i.val)) b * primeBit (e x (u i)) else 0 := by
  induction ls generalizing e with
  | nil => simp
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hls
    obtain ⟨hp, ht⟩ := ih hjs (shearGate u v image i e j)
    refine ⟨fun a ↦ (hp _).trans (shearGate_piv _ _ huv _ _ _ _ _ _), fun b ↦ ?_⟩
    rw [List.foldl_cons, ht, shearGate_tail u v hv huv, shearGate_piv u v huv]
    by_cases hb : b = j
    · subst b
      simp [hj]
    · simp [hb]

/-- Exact action of `shearFold u v image` on disjoint pivot wires `u` and injective tail wires `v`:
every pivot wire is preserved and each tail bit `v b` receives the `ZMod 2`-linear combination
`∑ i, bitField (image (2^i)) b * x (u i)`. -/
theorem shearFold_exact {n k : ℕ} (u : Fin n → W) (v : Fin k → W)
    (hv : Function.Injective v)
    (huv : ∀ a b, u a ≠ v b) (image : ℕ → ℕ) (x : W → Fin 2) :
    let f := shearFold u v image
    (∀ a, f x (u a) = x (u a)) ∧ ∀ b, primeBit (f x (v b)) = primeBit (x (v b)) +
      ∑ i : Fin n, bitField (image (2 ^ i.val)) b * primeBit (x (u i)) := by
  let step (e : Equiv.Perm (W → Fin 2)) (i : Fin n) :=
    (List.finRange k).foldl (shearGate u v image i) e
  have aux (ls : List (Fin n)) (e : Equiv.Perm (W → Fin 2)) :
      let f := ls.foldl step e
      (∀ a, f x (u a) = e x (u a)) ∧ ∀ b, primeBit (f x (v b)) =
        primeBit (e x (v b)) + (ls.map fun i ↦
          bitField (image (2 ^ i.val)) b * primeBit (e x (u i))).sum := by
    induction ls generalizing e with
    | nil => simp
    | cons i ls ih =>
      have hh := shearColumn u v hv huv image i _ (List.nodup_finRange k) e x
      obtain ⟨ha, hb⟩ := ih (step e i)
      refine ⟨fun a ↦ (ha a).trans (hh.1 a), fun b ↦ ?_⟩
      change primeBit (ls.foldl step (step e i) x (v b)) = _
      rw [hb]
      change primeBit ((List.finRange k).foldl _ e x (v b)) + _ = _
      rw [hh.2]
      simp only [List.mem_finRange, ite_true, List.map_cons, List.sum_cons, add_assoc]
      congr 2
      apply congrArg List.sum
      apply List.map_congr_left
      intro j _
      rw [show step e i x (u j) = e x (u j) from hh.1 j]
  have hh := aux (List.finRange n) (Equiv.refl _)
  refine ⟨hh.1, fun b ↦ (hh.2 b).trans ?_⟩
  simp [← List.sum_toFinset _ (List.nodup_finRange n)]

end Gates

end CombinatorialSoundness.SwapSampler
