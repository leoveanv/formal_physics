/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Reduction.Expression
public import SpectralSoundness.Complexity.BitRAM.Macros
import Mathlib.Tactic.GCongr

/-!
# Work of signed and reduced arithmetic

Count arithmetic by independent invocations of verified unsigned routines, each starting
with its two operands and fresh scratch. The price includes its compiled code, the whole
bounded scratch configuration at every tick and an extra linear sign and copy allowance.
This is a compositional arithmetic cost, not a compiled caller or a bound on Lean's runtime.

* `WordOp.call_trace` supplies the register result and bounds the sum of actual squared
  configuration charges on the compiled trace of each invocation.
* `Arithmetic.euclid` charges a test and a long division at every nonterminal step.
  Two successive remainders halve the first argument. Normalization then divides both
  magnitudes by the computed gcd, including when the numerator is zero.
* `Arithmetic.add` and `Arithmetic.mul` construct reduced fractions. The cost estimates
  include both cross products before cancellation, the carry, and the denominator product.
  `Reduction.EvaluationCost` uses these routines for every real and imaginary component.
-/

@[expose] public section

namespace SpectralSoundness.Reduction

open Complexity.BitRAM

/-- A computed value paired with its arithmetic and data movement charge. -/
structure Priced (α : Type) where
  /-- Output, independent of the bookkeeping. -/
  value : α
  /-- Total charge, not the work of calculating the charge itself. -/
  work : ℕ

/-- The arithmetic instruction set; sign bits are handled separately. -/
inductive WordOp where
  /-- Unsigned sum. -/
  | add
  /-- Magnitude difference, truncated at zero. -/
  | sub
  /-- Strict comparison and equality flags. -/
  | cmp
  /-- Shift and add. -/
  | mul
  /-- Binary long division, returning quotient and remainder. -/
  | div

namespace WordOp

/-- Actual structured code for one unsigned arithmetic invocation. -/
def stmt : WordOp → Stmt
  | .add => stmtAdd
  | .sub => stmtSub
  | .cmp => stmtCmp
  | .mul => stmtMul
  | .div => stmtDivMod

/-- First two registers on return, including the unused second register on addition. -/
def output (x y : ℕ) : WordOp → ℕ × ℕ
  | .add => (x + y, 1)
  | .sub => (x - y, 1)
  | .cmp => ((decide (x < y)).toNat, (decide (x = y)).toNat)
  | .mul => (x * y, 0)
  | .div => (x / y, x % y)

/-- One clock covers ripple, multiplication with two full operands, and division. -/
def ticks (w : ℕ) : ℕ :=
  (100 + 110 * (w + w)) + (21 + (w + w) * (1200 * (w + w + 1))) +
    (40 + 32 * w + w * (2028 * (2 * w + 4)))

/-- Private scratch space of a single call, not the storage for an expression. -/
def caps (w : ℕ) : RamCaps := ⟨w, 16 * (2 * w + 4), 0⟩

/-- Program and program-counter part of the configuration width. -/
def codeBits (op : WordOp) : ℕ :=
  let p := compileStmt 0 op.stmt
  1 + p.length.size + ramCodeSize p

/-- A constant independent of operand width, covering all five programs. -/
def codeAllowance : ℕ :=
  codeBits .add + codeBits .sub + codeBits .cmp + codeBits .mul + codeBits .div

-- Heap addresses are bounded even in value. Replacing their bit sizes by their
-- values gives a polynomial without logarithms.
private theorem code_le (op : WordOp) : op.codeBits ≤ codeAllowance := by
  unfold codeAllowance
  cases op <;> omega

/-- Polynomial majorant for the per-step configuration width of an isolated call. -/
def configuration (w : ℕ) : ℕ :=
  let a := 16 * (2 * w + 4)
  32 + ticks w + 4 * (1 + (w + 2 * ticks w + 1)) + a * (2 + a) + codeAllowance

/-- Bill at the worst step width and reserve sixteen linear sweeps for copies and signs. -/
def charge (w : ℕ) : ℕ :=
  (ticks w + 4) * (configuration w + 1) ^ 2 + 16 * (w + 1)

/-- The clock grows with the largest of the two operand widths. -/
theorem charge_mono : Monotone charge := by
  intro a b h
  have ht : ticks a ≤ ticks b := by unfold ticks; gcongr
  have hc : configuration a ≤ configuration b := by unfold configuration; dsimp; gcongr
  unfold charge
  gcongr

-- The scratch bank is local to this arithmetic block.
private theorem execute (op : WordOp) {x y w : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ w) :
    ∃ t : RamTape, Exec [] (caps w).addresses op.stmt ((RamTape.mk [] []).bank x y 0 0)
      (t.bank (op.output x y).1 (op.output x y).2 0 0) false (ticks w) := by
  let t := RamTape.mk [] []
  have hr : rippleClock x y ≤ ticks w := by unfold ticks rippleClock; omega
  cases op with
  | add => exact ⟨t, (stmtAdd_exec t x y 0 0).weaken hr⟩
  | sub => exact ⟨t, (stmtSub_exec t x y 0 0).weaken hr⟩
  | cmp => exact ⟨t, (stmtCmp_exec t x y 0 0).weaken hr⟩
  | mul =>
    exact ⟨_, (stmtMul_exec t x y 0 0 (w + w) (by exact List.nodup_nil)
      (Nat.add_le_add hx hy) (by simp only [caps]; omega)).weaken (by unfold ticks; omega)⟩
  | div =>
    exact ⟨_, (stmtDivMod_exec t x y 0 0 w (by exact List.nodup_nil) hx hy le_rfl).weaken
      (by unfold ticks; omega)⟩

/-- A register-level run for each isolated operation, and its bit-work envelope.
This makes no assertion about wiring several invocations into a single program. -/
theorem runs (op : WordOp) {x y w : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ w) :
    let c := (caps w).grow (ticks w)
    (∃ t : RamTape, op.stmt.Runs [] c ((RamTape.mk [] []).bank x y 0 0)
      (t.bank (op.output x y).1 (op.output x y).2 0 0) false (ticks w)) ∧
    (ticks w + 4) * (stepWorkBound (compileStmt 0 op.stmt) 0 c.markSpace + 1) ^ 2 ≤
      charge w := by
  obtain ⟨t, ht⟩ := op.execute hx hy
  refine ⟨⟨t, ht.runs (caps w) rfl ?_⟩, ?_⟩
  · refine ⟨fun j ↦ ?_, by simp [RamData.atPc, RamTape.bank], le_rfl⟩
    simp only [RamData.atPc, RamTape.bank, caps]
    split_ifs <;> first | exact hx | exact hy | exact Nat.zero_le _
  · have hc := code_le op
    dsimp only [codeBits] at hc
    have ha : (16 * (2 * w + 4)).size ≤ 16 * (2 * w + 4) :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    have hm := Nat.mul_le_mul_left (16 * (2 * w + 4)) (Nat.add_le_add_left ha 2)
    have h : stepWorkBound (compileStmt 0 op.stmt) 0
        ((caps w).grow (ticks w)).markSpace ≤ configuration w := by
      simp only [stepWorkBound, caps, RamCaps.grow, RamCaps.markSpace, configuration]
      omega
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) 2)).trans
      (Nat.le_add_right ..)

/-- Charge an operation at its actual unsigned operand sizes. -/
def call (op : WordOp) (x y : ℕ) : Priced (ℕ × ℕ) :=
  ⟨op.output x y, charge (max x.size y.size)⟩

/-- Trace of one compiled arithmetic block. Its charge is the sum of the actual
squared configuration charges up to, but not including, its fall-through address. -/
inductive Charged (p : List BitRamInstruction) : BitRamState → BitRamState → ℕ → Prop where
  /-- No instruction, hence no bit work. -/
  | done (s) : Charged p s s 0
  /-- Execute a fetched non-halt instruction, billing the pre-step state. -/
  | step {s t i k} (fetch : p[s.pc]? = some i) (live : i.op.val ≠ 0)
      (tail : Charged p (ramNext [] i s) t k) :
      Charged p s t ((ramWork p 0 s + 1) ^ 2 + k)

-- The heap is initially empty, and never has duplicate addresses during a call.
private theorem charged_of_run {p : List BitRamInstruction} {c : RamCaps}
    {s t : BitRamState} {k : ℕ} (h : BlockRun p [] c s t k) (hd : s.ones.Nodup) :
    ∃ b, Charged p s t b ∧ b ≤ k * (stepWorkBound p 0 c + 1) ^ 2 := by
  induction h with
  | refl => exact ⟨_, .done _, Nat.zero_le _⟩
  | step fetch live fit _ ih =>
    obtain ⟨b, hb, hcost⟩ := ih (ramNext_nodup hd ..)
    obtain ⟨hp, _⟩ := List.getElem?_eq_some_iff.mp fetch
    have hu := Nat.succ_le_succ (ramWork_le 0 hp fit hd)
    refine ⟨_, .step fetch live hb, ?_⟩
    rw [Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add hcost (Nat.pow_le_pow_left hu 2)

/-- The integer operation used by the evaluator has a compiled instruction trace,
from initialized operand registers to the stated outputs, within its actual bill. -/
theorem call_trace (op : WordOp) (x y : ℕ) :
    let p := compileStmt 0 op.stmt
    let r := op.call x y
    ∃ (t : RamTape) (b : ℕ), Charged p (((RamTape.mk [] []).bank x y 0 0).atPc 0)
      ((t.bank r.value.1 r.value.2 0 0).atPc p.length) b ∧ b ≤ r.work := by
  let p := compileStmt 0 op.stmt
  have hp : Placed p 0 (compileStmt 0 op.stmt) := by
    intro j i h
    rw [Nat.zero_add]
    exact h
  obtain ⟨⟨t, ht⟩, h⟩ := op.runs (Nat.le_max_left x.size y.size) (Nat.le_max_right ..)
  obtain ⟨k, pc, hk, hr, he⟩ := ht.compiled p 0 hp
  change pc = 0 + p.length at he
  rw [Nat.zero_add] at he
  subst pc
  obtain ⟨b, hb, hcost⟩ := charged_of_run hr List.nodup_nil
  exact ⟨t, b, hb, hcost.trans ((Nat.mul_le_mul_right _ (hk.trans (Nat.le_succ _))).trans h)⟩

/-- Pad an invocation to any common word size. -/
theorem call_le (op : WordOp) {x y w : ℕ} (hx : x.size ≤ w) (hy : y.size ≤ w) :
    (op.call x y).work ≤ charge w := charge_mono (max_le hx hy)

end WordOp

namespace Arithmetic

open WordOp

/-- Euclid's algorithm, with a zero test even at the last recursive call. -/
def euclid (a b : ℕ) : Priced ℕ :=
  let test := call .cmp a 0
  if _h : a = 0 then ⟨b, test.work⟩
  else
    let div := call .div b a
    let rest := euclid div.value.2 a
    ⟨rest.value, test.work + div.work + rest.work⟩
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)

/-- The charged remainder sequence returns the same gcd as rational normalization. -/
theorem euclid_value (a b : ℕ) : (euclid a b).value = a.gcd b := by
  rw [euclid]
  by_cases h : a = 0
  · subst a
    simp only [↓reduceDIte, Nat.gcd_zero_left]
  · simp only [h, ↓reduceDIte]
    change (euclid (b % a) a).value = _
    rw [euclid_value, ← Nat.gcd_rec]
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

-- The remainder is below the divisor and at most the dividend less the divisor.
private theorem half {a r : ℕ} (hr : 0 < r) (ha : r ≤ a) : 2 * (a % r) < a := by
  have h := Nat.mod_lt a hr
  have k : a % r ≤ a - r := (Nat.mod_eq_sub_mod ha).le.trans (Nat.mod_le ..)
  omega

-- Keep the physical width fixed as the first argument loses a bit every two calls.
private theorem euclid_bound {a b k w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w)
    (hk : a < 2 ^ k) : (euclid a b).work ≤ (4 * k + 1) * charge w := by
  induction k generalizing a b with
  | zero =>
    have hz : a = 0 := by simpa using hk
    subst a
    rw [euclid]
    simpa only [↓reduceDIte, Nat.mul_zero, Nat.zero_add, Nat.one_mul] using
      call_le .cmp ha (show Nat.size 0 ≤ w from Nat.zero_le _)
  | succ k ih =>
    have test := call_le .cmp ha (show Nat.size 0 ≤ w from Nat.zero_le _)
    rw [euclid]
    split
    · exact test.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · rename_i hn
      have hr := Nat.mod_lt b (Nat.pos_of_ne_zero hn)
      have hs := (Nat.size_le_size hr.le).trans ha
      have test' := call_le .cmp hs (show Nat.size 0 ≤ w from Nat.zero_le _)
      change _ + (euclid (b % a) a).work ≤ _
      have first := call_le .div hb ha
      rw [euclid]
      split
      · change _ + (call .cmp (b % a) 0).work ≤ _
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.mul_le_mul_right (charge w) (show 2 ≤ 4 * (k + 1) by omega)
        omega
      · rename_i hp
        have h := half (Nat.pos_of_ne_zero hp) hr.le
        rw [pow_succ] at hk
        have hrec := ih ((Nat.size_le_size (Nat.mod_le a (b % a))).trans ha) hs
          (by omega)
        have hlast := call_le .div ha hs
        change _ + (_ + (euclid (a % (b % a)) (b % a)).work) ≤ _
        rw [show 4 * (k + 1) + 1 = 4 + (4 * k + 1) by omega, Nat.add_mul]
        omega

/-- Each pair of divisions consumes at least one bit of the first argument. -/
theorem euclid_le {a b w : ℕ} (ha : a.size ≤ w) (hb : b.size ≤ w) :
    (euclid a b).work ≤ (4 * w + 1) * charge w :=
  euclid_bound ha hb (Nat.size_le.mp ha)

/-- Use only the zero and sign bits to attach a factor's sign to a supplied value. -/
def applySign (s z : ℤ) : ℤ := if s < 0 then -z else if s = 0 then 0 else z

/-- Sign selection does not require another integer multiplication. -/
theorem applySign_eq (s z : ℤ) : applySign s z = s.sign * z := by
  unfold applySign
  split
  · rename_i h
    rw [Int.sign_eq_neg_one_of_neg h, neg_one_mul]
  · split
    · subst s
      rw [Int.sign_zero, zero_mul]
    · rw [Int.sign_eq_one_of_pos (by omega), one_mul]

/-- Return the sign to the exact magnitude quotient after the two final divisions. -/
def parts (n : ℤ) (d : ℕ) : Priced (ℤ × ℕ) :=
  let g := euclid n.natAbs d
  let p := call .div n.natAbs g.value
  let q := call .div d g.value
  ⟨(applySign n p.value.1, q.value.1), g.work + p.work + q.work⟩

/-- The charged pair is already reduced, with the original sign on its numerator. -/
theorem parts_value (n : ℤ) {d : ℕ} (hd : d ≠ 0) :
    (parts n d).value = ((Rat.normalize n d hd).num, (Rat.normalize n d hd).den) := by
  simp only [parts, euclid_value, call, output, applySign_eq, Rat.num_normalize,
    Rat.den_normalize, Int.natCast_ediv]
  rw [← Int.mul_ediv_assoc _ (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ..)),
    Int.sign_mul_natAbs]

/-- Package the computed pair without another gcd. Normalization appears only in proofs. -/
def reduce (n : ℤ) (d : ℕ) (hd : d ≠ 0) : Priced ℚ :=
  let t := parts n d
  have h : t.value = _ := parts_value n hd
  ⟨⟨t.value.1, t.value.2, by rw [h]; exact (Rat.normalize n d hd).den_nz,
    by rw [h]; exact (Rat.normalize n d hd).reduced⟩, t.work⟩

/-- Exact agreement with the canonical reduced fraction. -/
theorem reduce_value (n : ℤ) {d : ℕ} (hd : d ≠ 0) :
    (reduce n d hd).value = Rat.normalize n d hd :=
  Rat.ext (congrArg Prod.fst (parts_value n hd)) (congrArg Prod.snd (parts_value n hd))

/-- The divisor costs no more bits than the positive denominator. -/
theorem reduce_le {n : ℤ} {d w : ℕ} (hd : d ≠ 0) (hn : n.natAbs.size ≤ w) (hm : d.size ≤ w) :
    (reduce n d hd).work ≤ (4 * w + 3) * charge w := by
  have hg := (Nat.size_le_size (Nat.gcd_le_right n.natAbs (Nat.pos_of_ne_zero hd))).trans hm
  change (parts n d).work ≤ _
  simp only [parts, euclid_value]
  refine (Nat.add_le_add (Nat.add_le_add (euclid_le hn hm) (call_le .div hn hg))
    (call_le .div hm hg)).trans ?_
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- Multiply magnitudes; multiplication by a sign is just sign selection. -/
def product (x y : ℤ) : Priced ℤ :=
  let p := call .mul x.natAbs y.natAbs
  ⟨applySign x (applySign y p.value.1), p.work⟩

/-- The sign-magnitude product implements integer multiplication. -/
theorem product_value (x y : ℤ) : (product x y).value = x * y := by
  change applySign x (applySign y ((x.natAbs * y.natAbs : ℕ) : ℤ)) = _
  rw [applySign_eq, applySign_eq, ← Int.mul_assoc, ← Int.sign_mul, ← Int.natAbs_mul,
    Int.sign_mul_natAbs]

/-- Compare magnitudes and add matching signs or subtract the smaller magnitude. -/
def signedSum (x y : ℤ) : Priced ℤ :=
  let a := x.natAbs
  let b := y.natAbs
  let cmp := call .cmp a b
  let z := if decide (x < 0) = decide (y < 0) then
      let p := call .add a b
      Priced.mk (if x < 0 then -(p.value.1 : ℤ) else (p.value.1 : ℤ)) p.work
    else if cmp.value.1 = 1 then
      let p := call .sub b a
      Priced.mk (if y < 0 then -(p.value.1 : ℤ) else (p.value.1 : ℤ)) p.work
    else
      let p := call .sub a b
      Priced.mk (if x < 0 then -(p.value.1 : ℤ) else (p.value.1 : ℤ)) p.work
  ⟨z.value, cmp.work + z.work⟩

/-- Opposite signs require no negative unsigned intermediate. -/
theorem signedSum_value (x y : ℤ) : (signedSum x y).value = x + y := by
  simp only [signedSum, call, output, Bool.toNat_eq_one, decide_eq_true_eq,
    decide_eq_decide]
  split_ifs <;> dsimp only <;> omega

/-- Three integer products and a signed sum precede normalization. -/
def add (x y : ℚ) : Priced ℚ :=
  let a := product x.num y.den
  let b := product y.num x.den
  let n := signedSum a.value b.value
  let d := call .mul x.den y.den
  let q := reduce n.value d.value.1 (Nat.mul_ne_zero x.den_nz y.den_nz)
  ⟨q.value, a.work + b.work + n.work + d.work + q.work⟩

/-- Both products are formed before cancellation, not after gcd preconditioning. -/
def mul (x y : ℚ) : Priced ℚ :=
  let n := product x.num y.num
  let d := call .mul x.den y.den
  let q := reduce n.value d.value.1 (Nat.mul_ne_zero x.den_nz y.den_nz)
  ⟨q.value, n.work + d.work + q.work⟩

/-- The explicit sum implements addition on reduced rationals. -/
theorem add_value (x y : ℚ) : (add x y).value = x + y := by
  simp only [add, signedSum_value, product_value, Rat.add_def]
  exact reduce_value _ (Nat.mul_ne_zero x.den_nz y.den_nz)

/-- The explicit product implements multiplication on reduced rationals. -/
theorem mul_value (x y : ℚ) : (mul x y).value = x * y := by
  simp only [mul, product_value, Rat.mul_def]
  exact reduce_value _ (Nat.mul_ne_zero x.den_nz y.den_nz)

/-- A common polynomial charge for one rational operation. An inclusive magnitude
bound of two to the b requires b plus one unsigned bits. -/
def componentWork (b : ℕ) : ℕ := (4 * (b + 1) + 8) * charge (b + 1)

/-- The same polynomial may be used for smaller intermediate components. -/
theorem componentWork_mono : Monotone componentWork := by
  intro b c h
  exact Nat.mul_le_mul (by omega) (charge_mono (Nat.succ_le_succ h))

-- A magnitude may attain the power of two exactly.
private theorem bits {x b : ℕ} (h : x ≤ 2 ^ b) : x.size ≤ b + 1 :=
  (Nat.size_le_size h).trans Nat.size_pow.le

/-- A component copy, including a possible sign change, uses one invocation allowance. -/
def move (q : ℚ) : ℕ := charge (max q.num.natAbs.size q.den.size)

/-- Even the copy of a zero or a unit has positive work. -/
theorem move_pos (q : ℚ) : 0 < move q := by
  unfold move charge
  omega

variable {x y : ℚ} {a b : ℕ}

/-- The sign and copy allowance fits inside a component budget. -/
theorem move_le (hx : RatPair.component_fits x a) : move x ≤ componentWork a :=
  (charge_mono (max_le (bits hx.1) (bits hx.2))).trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

-- The two sign decisions and the magnitude computation need at most two word calls.
private theorem sum_bound {m n : ℤ} {w : ℕ}
    (hm : m.natAbs.size ≤ w) (hn : n.natAbs.size ≤ w) :
    (signedSum m n).work ≤ 2 * charge w := by
  rw [two_mul]
  simp only [signedSum]
  refine Nat.add_le_add (call_le .cmp hm hn) ?_
  split
  · exact call_le .add hm hn
  · split
    · exact call_le .sub hn hm
    · exact call_le .sub hm hn

-- Both signed cross products have been materialized before the carry is charged.
private theorem cross_bound (hx : RatPair.component_fits x a)
    (hy : RatPair.component_fits y b) :
    (x.num * (y.den : ℤ)).natAbs ≤ 2 ^ (a + b) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast, pow_add]
  exact Nat.mul_le_mul hx.1 hy.2

/-- Cross multiplication, the signed carry, and the full reduction fit one budget. -/
theorem add_le (hx : RatPair.component_fits x a) (hy : RatPair.component_fits y b) :
    (add x y).work ≤ componentWork (a + b + 1) := by
  let c := a + b + 1
  have hx' := hx.mono (show a ≤ c by unfold c; omega)
  have hy' := hy.mono (show b ≤ c by unfold c; omega)
  have ha : (product x.num y.den).work ≤ charge (c + 1) :=
    call_le .mul (bits hx'.1) (by rw [Int.natAbs_natCast]; exact bits hy'.2)
  have hb : (product y.num x.den).work ≤ charge (c + 1) :=
    call_le .mul (bits hy'.1) (by rw [Int.natAbs_natCast]; exact bits hx'.2)
  have h₁ := cross_bound hx hy
  have h₂ := cross_bound hy hx
  rw [Nat.add_comm b a] at h₂
  have hs := sum_bound (w := c + 1) ((bits h₁).trans (Nat.le_succ _))
    ((bits h₂).trans (Nat.le_succ _))
  have hn : (x.num * (y.den : ℤ) + y.num * (x.den : ℤ)).natAbs ≤ 2 ^ c := by
    rw [show c = a + b + 1 from rfl, pow_succ, Nat.mul_two]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add h₁ h₂)
  have hd : x.den * y.den ≤ 2 ^ c := by
    refine (Nat.mul_le_mul hx.2 hy.2).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hd' := call_le .mul (bits hx'.2) (bits hy'.2)
  have hr := reduce_le (Nat.mul_ne_zero x.den_nz y.den_nz) (bits hn) (bits hd)
  simp only [add, signedSum_value, product_value]
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hb) hs) hd')
    hr).trans ?_
  change _ ≤ (4 * (c + 1) + 8) * charge (c + 1)
  unfold c
  rw [Nat.add_mul (4 * _) 3, Nat.add_mul (4 * _) 8]
  omega

/-- The unreduced numerator and denominator products each fit the summed exponents. -/
theorem mul_le (hx : RatPair.component_fits x a) (hy : RatPair.component_fits y b) :
    (mul x y).work ≤ componentWork (a + b) := by
  have hx' := hx.mono (Nat.le_add_right a b)
  have hy' := hy.mono (Nat.le_add_left b a)
  have hn : (x.num * y.num).natAbs ≤ 2 ^ (a + b) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hx.1 hy.1
  have hd : x.den * y.den ≤ 2 ^ (a + b) := by
    rw [pow_add]
    exact Nat.mul_le_mul hx.2 hy.2
  have ha : (product x.num y.num).work ≤ charge (a + b + 1) :=
    call_le .mul (bits hx'.1) (bits hy'.1)
  have hb := call_le .mul (bits hx'.2) (bits hy'.2)
  have hr := reduce_le (Nat.mul_ne_zero x.den_nz y.den_nz) (bits hn) (bits hd)
  simp only [mul, product_value]
  refine (Nat.add_le_add (Nat.add_le_add ha hb) hr).trans ?_
  unfold componentWork
  rw [Nat.add_mul (4 * _) 3, Nat.add_mul (4 * _) 8]
  omega

end Arithmetic

end SpectralSoundness.Reduction

end
