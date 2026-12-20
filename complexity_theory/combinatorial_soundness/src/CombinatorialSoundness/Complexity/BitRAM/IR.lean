/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import CombinatorialSoundness.Complexity.BitRAM.RunBitRam
public import CombinatorialSoundness.Complexity.BitEncoding
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Bitwise

/-!
# Structured bit-RAM intermediate representation and bounded compilation

This module defines a structured control-flow language (`Stmt`) targeting the clocked bit-RAM
machine (`runBitRam`), a relocatable compiler (`compileStmt`), explicit bit-work accounting
(`RamCaps`, `stepWorkBound`, `Stmt.Runs`), and a high-level execution judgment (`Exec`) that
infers polynomial register and output bounds automatically from step counts.

## Role in the argument

All polynomial-time macros in `Complexity.BitRAM.Macros` and the swap-sampler check generator
are written as `Stmt` terms and verified against `Exec`. At the top level, `Exec.compiled_halts`
translates any halting `Exec` derivation from the all-zero state directly into an exact
`runBitRam` evaluation under an explicit polynomial bit-work budget.

## Mathematical objects and key invariants

- **Sparse heap and one-step transition (`memOfOnes`, `writeOnes`, `ramNext`)**: models the
  machine heap as a duplicate-free list of set addresses (`writeOnes_nodup`, `ramNext_nodup`)
  denoting a total bit map (`memOfOnes_write`).
- **Uniform resource caps and work bound (`RamCaps`, `RamCaps.Fits`, `stepWorkBound`)**:
  `ramWork_le` bounds `ramWork` using the program, input length, register widths, output length
  and an exclusive heap-address limit. Duplicate-freeness bounds the live entries by this limit.
- **Odd-marker compilation (`guardCode`, `stmtBody`, `compileStmt`)**: because the bit-RAM ISA
  has only conditional jumps (`jump if zero`, `jump if odd`) and four registers, compiled blocks
  keep register `3` encoded as `2 * r3 + 1` at internal control points so `jump if odd 3` acts
  as an unconditional jump while preserving all four logical registers. This costs exactly one
  extra register bit (`RamCaps.markSpace`).
- **Relocatable compositional runs (`Placed`, `Passage`, `Stmt.Runs`)**: `Placed p pc code`
  embeds compiled blocks at arbitrary offsets without prefix or suffix alignment assumptions;
  `Stmt.Runs` composes straight-line steps, branches, loops, and early halts compositionally.
- **Address-checked source execution (`Exec`, `Exec.runs`, `Exec.compiled_halts`)**: callers
  prove only dynamic heap-address bounds (`RamPrim.addressOk`); `Exec.runs` infers uniform
  register and output growth via `RamCaps.grow` (at most 2 register bits and 1 output bit per
  step) without weakening the address cap, and `Exec.heap_frame` guarantees virtual memory is
  untouched outside the certified address cap.

## Main declarations

- `memOfOnes`, `writeOnes`, `writeOnes_nodup`, `memOfOnes_write`, `ramNext`, `ramNext_nodup`:
  sparse heap and fetch-free step transition.
- `RamCaps`, `RamCaps.Fits`, `ramCodeSize`, `ramWork`, `stepWorkBound`, `ramWork_le`, `BlockRun`,
  `runFrom`, `AtHalt`, `runBitRam_of_halts`: resource caps and bounded operational traces.
- `Placed`, `RamData`, `RamPrim`, `RamTest`, `Stmt`, `guardCode`, `stmtBody`, `compileStmt`,
  `stmtBody_length`, `compileStmt_length`: structured IR and relocatable compiler.
- `RamCaps.markSpace`, `RamCaps.Allows`, `Passage`, `Stmt.Runs`: compositional machine-level
  specifications.
- `RamTape`, `RamTape.bank`, `RamTape.Fits`, `primList`, `primResult`, `stmtDigit`,
  `stmtLoadConst`, `stmtMeasureInputLen`: calling frame and basic IR statements.
- `RamCaps.Sub`, `RamCaps.grow`, `RamPrim.addressOk`, `Exec`, `Exec.runs`, `Exec.widenAddress`,
  `Exec.heap_frame`, `primAccess`, `primList_exec`, `stmtDigit_exec`, `stmtLoadConst_exec`,
  `stmtMeasureInputLen_exec`, `Exec.compiled_halts`: high-level execution judgment and
  machine transfer theorem.
-/

public section

namespace CombinatorialSoundness.Complexity.BitRAM

/-- Interpret the sparse list of set heap addresses `ones` as a total bit map (initially
everywhere `false`). -/
@[expose] def memOfOnes (ones : List ℕ) (a : ℕ) : Bool := decide (a ∈ ones)

/-- Update the sparse heap `ones` at address `addr` with the low bit `value % 2`, matching
bit-RAM opcode `10`. -/
@[expose] def writeOnes (ones : List ℕ) (addr value : ℕ) : List ℕ :=
  if value % 2 = 0 then ones.erase addr else if addr ∈ ones then ones else addr :: ones

/-- Sparse heap writes preserve duplicate-freeness of the set-address list. -/
theorem writeOnes_nodup {xs : List ℕ} (h : xs.Nodup) (a v : ℕ) : (writeOnes xs a v).Nodup := by
  unfold writeOnes
  split
  · exact h.erase a
  · split <;> simp_all

/-- Pointwise bit-map law for `writeOnes` on a duplicate-free heap list. -/
theorem memOfOnes_write {xs : List ℕ} (h : xs.Nodup) (a v x : ℕ) :
    memOfOnes (writeOnes xs a v) x = if x = a then v % 2 == 1 else memOfOnes xs x := by
  rcases Nat.mod_two_eq_zero_or_one v with hv | hv <;>
    by_cases hx : x = a <;> by_cases ha : a ∈ xs <;>
    simp_all [memOfOnes, writeOnes, h.mem_erase_iff]

/-- Fetch-free single-step state transition for non-halt bit-RAM instructions, matching the
opcode dispatch inside `runBitRam`. -/
@[expose] def ramNext (input : List Bool) (i : BitRamInstruction) (st : BitRamState) :
    BitRamState :=
  let src := st.reg i.src
  let dst := st.reg i.dst
  let next := {st with pc := st.pc + 1}
  let put := fun v : ℕ ↦ {next with reg := fun j ↦ if j = i.dst then v else st.reg j}
  match i.op.val with
  | 1 => put 0
  | 2 => put src
  | 3 => put (dst + 1)
  | 4 => put (dst / 2)
  | 5 => put (2 * dst)
  | 6 => if src = 0 then {next with pc := i.target} else next
  | 7 => if src % 2 = 1 then {next with pc := i.target} else next
  | 8 => match input[src]? with
    | none => put 2
    | some true => put 1
    | some false => put 0
  | 9 => put (if src ∈ st.ones then 1 else 0)
  | 10 => {next with ones := writeOnes st.ones src dst}
  | _ => {next with revOut := (src % 2 == 1) :: st.revOut}

/-- Every non-halt instruction preserves duplicate-freeness of `st.ones`. -/
theorem ramNext_nodup {st : BitRamState} (h : st.ones.Nodup) (x : List Bool)
    (i : BitRamInstruction) : (ramNext x i st).ones.Nodup := by
  unfold ramNext
  dsimp only
  split <;> first | exact h | exact writeOnes_nodup h .. | split <;> exact h

/-- Uniform resource bounds across a bit-RAM run: maximum register bit width `regBits`,
exclusive heap-address bound `addresses`, and maximum output bit count `output`. -/
structure RamCaps where
  regBits : ℕ
  addresses : ℕ
  output : ℕ

/-- State-level admissibility predicate for `RamCaps`. Heap duplicate-freeness and program-counter
bounds are tracked separately from execution traces. -/
structure RamCaps.Fits (c : RamCaps) (st : BitRamState) : Prop where
  regs (j : Fin 4) : (st.reg j).size ≤ c.regBits
  heap (a : ℕ) : a ∈ st.ones → a < c.addresses
  out : st.revOut.length ≤ c.output

/-- Exact program-encoding size term charged inside `runBitRam`. -/
@[expose] def ramCodeSize (p : List BitRamInstruction) : ℕ :=
  (p.map fun i ↦ 8 + (1 + i.target.size)).sum

/-- State-dependent pre-square configuration bit-width `W` billed at each step of `runBitRam`. -/
@[expose] def ramWork (p : List BitRamInstruction) (n : ℕ) (st : BitRamState) : ℕ :=
  32 + n + st.revOut.length + (1 + st.pc.size) +
    (List.ofFn (fun j : Fin 4 ↦ 1 + (st.reg j).size)).sum +
    (st.ones.map (fun a ↦ 1 + (1 + a.size))).sum + ramCodeSize p

/-- Uniform per-step pre-square work upper bound determined purely by program `p`, input length
`n`, and resource caps `c` (independent of write history because the heap is a set). -/
@[expose] def stepWorkBound (p : List BitRamInstruction) (n : ℕ) (c : RamCaps) : ℕ :=
  32 + n + c.output + (1 + p.length.size) + 4 * (1 + c.regBits) +
    c.addresses * (2 + c.addresses.size) + ramCodeSize p

-- Uniform bound on a mapped list sum when each term is bounded by `m`.
private theorem map_sum_bound {α : Type} (f : α → ℕ) (xs : List α) (m : ℕ)
    (h : ∀ a ∈ xs, f a ≤ m) : (xs.map f).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h a (.head _)) (ih fun b hb ↦ h b (.tail _ hb))

/-- Any in-range, duplicate-free state satisfying `c.Fits st` has configuration width bounded by
`stepWorkBound p n c`. -/
theorem ramWork_le {p : List BitRamInstruction} {c : RamCaps} {st : BitRamState}
    (n : ℕ) (hp : st.pc < p.length) (h : c.Fits st) (hd : st.ones.Nodup) :
    ramWork p n st ≤ stepWorkBound p n c := by
  -- Duplicate-freeness bounds the number of live heap entries by the exclusive address cap.
  have hl : st.ones.length ≤ c.addresses := by
    simpa using hd.length_le_of_subset (l₂ := List.range c.addresses)
      fun a ha ↦ List.mem_range.mpr (h.heap a ha)
  have hs := map_sum_bound (fun a : ℕ ↦ 1 + (1 + a.size)) st.ones (2 + c.addresses.size)
    fun a ha ↦ by have := Nat.size_le_size (h.heap a ha).le; omega
  have hr := map_sum_bound id (List.ofFn fun j : Fin 4 ↦ 1 + (st.reg j).size) (1 + c.regBits)
    fun a ha ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha; exact Nat.add_le_add_left (h.regs j) 1
  simp only [List.map_id_fun, id_eq, List.length_ofFn] at hr
  have hm := Nat.mul_le_mul_right (2 + c.addresses.size) hl
  have hc := Nat.size_le_size hp.le
  have ho := h.out
  unfold ramWork stepWorkBound
  omega

/-- Trace of exactly `n` paid non-halt bit-RAM steps from state `s` to state `t`, certifying
`c.Fits` before every instruction fetch. -/
inductive BlockRun (p : List BitRamInstruction) (x : List Bool) (c : RamCaps) :
    BitRamState → BitRamState → ℕ → Prop where
  | refl (s) : BlockRun p x c s s 0
  | step {s t i n} (fetch : p[s.pc]? = some i) (live : i.op.val ≠ 0) (fit : c.Fits s)
      (tail : BlockRun p x c (ramNext x i s) t n) : BlockRun p x c s t (n + 1)

namespace BlockRun

variable {p : List BitRamInstruction} {x : List Bool} {c : RamCaps} {s t u : BitRamState}

/-- Transitive composition of two consecutive `BlockRun` traces, summing their step counts. -/
protected theorem trans {m n} (h : BlockRun p x c s t m) (g : BlockRun p x c t u n) :
    BlockRun p x c s u (m + n) := by
  induction h with
  | refl => simpa using g
  | step f a w _ ih => simpa only [Nat.succ_add] using BlockRun.step f a w (ih g)

/-- Duplicate-freeness of the sparse heap is preserved across any `BlockRun`. -/
protected theorem nodup {n} (h : BlockRun p x c s t n) (hd : s.ones.Nodup) : t.ones.Nodup := by
  induction h with
  | refl => exact hd
  | step _ _ _ _ ih => exact ih (ramNext_nodup hd ..)

end BlockRun

/-- Direct alias for the two-clock tail-recursive loop `runBitRam.go` from an arbitrary state
`st`. -/
@[expose] def runFrom (p : List BitRamInstruction) (x : List Bool) (ticks fuel : ℕ)
    (st : BitRamState) : Option (List Bool) :=
  runBitRam.go p x (fun a ↦ 1 + a.size) (ramCodeSize p) ticks fuel st

-- One-step unfolding of `runFrom` in terms of `ramWork` and `ramNext`.
private theorem runFrom_succ (p : List BitRamInstruction) (x : List Bool) (t f : ℕ)
    (s : BitRamState) : runFrom p x (t + 1) f s = (do
      let i ← p[s.pc]?
      let cost := (ramWork p x.length s + 1) ^ 2
      if f < cost then none else
        if i.op.val = 0 then some s.revOut.reverse else
          runFrom p x t (f - cost) (ramNext x i s)) := by rfl

/-- Halting configuration predicate: `s` satisfies `c.Fits` and fetches a halt instruction
(`op = 0`), whose fetch cost is still paid by `runBitRam`. -/
structure AtHalt (p : List BitRamInstruction) (c : RamCaps) (s : BitRamState) : Prop where
  fit : c.Fits s
  fetch : ∃ i : BitRamInstruction, p[s.pc]? = some i ∧ i.op.val = 0

-- Transfer a `BlockRun` ending in `AtHalt` to `runFrom` once ticks and squared work budget suffice.
private theorem runFrom_of_halts {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {s t : BitRamState} {n ticks fuel : ℕ} (h : BlockRun p x c s t n) (stop : AtHalt p c t)
    (hd : s.ones.Nodup) (ht : n + 1 ≤ ticks)
    (hf : (n + 1) * (stepWorkBound p x.length c + 1) ^ 2 ≤ fuel) :
    runFrom p x ticks fuel s = some t.revOut.reverse := by
  induction h generalizing ticks fuel with
  | refl s =>
    obtain ⟨i, hi, hz⟩ := stop.fetch
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ticks ≠ 0 by omega)
    have hb := ramWork_le x.length (List.getElem?_eq_some_iff.mp hi).choose stop.fit hd
    have hc : (ramWork p x.length s + 1) ^ 2 ≤ fuel :=
      (Nat.pow_le_pow_left (Nat.succ_le_succ hb) 2).trans (by simpa using hf)
    rw [runFrom_succ]
    simp [hi, show i.op = 0 from Fin.ext hz, Nat.not_lt_of_ge hc]
  | @step s t i n hi hl fit _ ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show ticks ≠ 0 by omega)
    have hb := ramWork_le x.length (List.getElem?_eq_some_iff.mp hi).choose fit hd
    have hc : (ramWork p x.length s + 1) ^ 2 ≤ (stepWorkBound p x.length c + 1) ^ 2 :=
      Nat.pow_le_pow_left (Nat.succ_le_succ hb) 2
    rw [Nat.succ_mul] at hf
    rw [runFrom_succ]
    have next := ih stop (ramNext_nodup hd ..) (ticks := k)
      (fuel := fuel - (ramWork p x.length s + 1) ^ 2) (by omega) (by omega)
    simpa [hi, show i.op ≠ 0 from fun e ↦ hl (congrArg Fin.val e),
      show ¬ fuel < (ramWork p x.length s + 1) ^ 2 by omega] using next

/-- Transfer a bounded trace from the all-zero initial state ending in `AtHalt` directly to
`runBitRam`, given sufficient tick and squared bit-work fuel. -/
theorem runBitRam_of_halts {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {s : BitRamState} {n fuel : ℕ} (h : BlockRun p x c ⟨0, fun _ ↦ 0, [], []⟩ s n)
    (stop : AtHalt p c s) (ht : n + 1 ≤ fuel)
    (hf : (n + 1) * (stepWorkBound p x.length c + 1) ^ 2 ≤ fuel) :
    runBitRam p x fuel = some s.revOut.reverse := runFrom_of_halts h stop (.nil) ht hf

/-- Slice-embedding predicate asserting that `code` appears contiguously inside `p` starting at
offset `base`, with no constraint on instructions outside that slice. -/
@[expose] def Placed {α : Type} (p : List α) (base : ℕ) (code : List α) : Prop :=
  ∀ ⦃j i⦄, code[j]? = some i → p[base + j]? = some i

namespace Placed

variable {α : Type} {p a b : List α} {i : α} {k : ℕ}

/-- Project a placed concatenation `a ++ b` to its left prefix `a` at the same base address. -/
theorem left (h : Placed p k (a ++ b)) : Placed p k a := by
  intro j i hi
  exact h ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose).trans hi)

/-- Project a placed concatenation `a ++ b` to its right suffix `b` at offset `k + a.length`. -/
theorem right (h : Placed p k (a ++ b)) : Placed p (k + a.length) b := by
  intro j i hi
  rw [Nat.add_assoc]
  apply h
  rwa [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

/-- Fetch the first instruction of a nonempty placed slice `i :: a` at index `k`. -/
theorem head (h : Placed p k (i :: a)) : p[k]? = some i := by
  simpa using h (j := 0) rfl

/-- Project a nonempty placed slice `i :: a` to its tail `a` at offset `k + 1`. -/
theorem tail (h : Placed p k (i :: a)) : Placed p (k + 1) a := by
  simpa using (Placed.right (a := [i]) h)

end Placed

/-- Program-counter-free logical machine state: four register values, sparse heap list, and
reversed output buffer. -/
structure RamData where
  reg : Fin 4 → ℕ
  ones : List ℕ
  revOut : List Bool

namespace RamData

/-- Attach a concrete program counter `pc` to logical state `d` to form a `BitRamState`. -/
@[expose] def atPc (d : RamData) (pc : ℕ) : BitRamState := ⟨pc, d.reg, d.ones, d.revOut⟩

/-- Functional update of logical register `r` to value `v`, leaving all other fields unchanged. -/
@[expose] def put (d : RamData) (r : Fin 4) (v : ℕ) : RamData :=
  {d with reg := fun j ↦ if j = r then v else d.reg j}

/-- Reading back the register just updated by `put` yields the written value `v`. -/
@[simp] theorem put_same (d : RamData) (r : Fin 4) (v : ℕ) : (d.put r v).reg r = v := by
  simp [put]

/-- Reading any register `j ≠ r` after `d.put r v` returns its previous value `d.reg j`. -/
@[simp] theorem put_other {j r : Fin 4} (h : j ≠ r) (d : RamData) (v : ℕ) :
    (d.put r v).reg j = d.reg j := by simp [put, h]

/-- Two consecutive updates to the same register `r` collapse to the second update. -/
@[simp] theorem put_twice (d : RamData) (r : Fin 4) (u v : ℕ) :
    (d.put r u).put r v = d.put r v := by
  unfold put
  congr 1
  funext j
  by_cases h : j = r <;> simp [h]

/-- Writing a register's existing value back to itself leaves `RamData` unchanged. -/
@[simp] theorem put_back (d : RamData) (r : Fin 4) : d.put r (d.reg r) = d := by
  unfold put
  congr 1
  funext j
  split <;> simp_all

/-- Extensionality for `RamData` from pointwise register equality plus heap and output equality. -/
theorem ext_regs {a b : RamData} (r : ∀ i, a.reg i = b.reg i)
    (hm : a.ones = b.ones) (ho : a.revOut = b.revOut) : a = b := by
  cases a; cases b; congr 1; exact funext r

/-- Internal control-flow encoding: shift register `3` left and set bit `0` to `1` so
`jump if odd 3` acts as an unconditional jump without sacrificing any logical register. -/
@[expose] def marked (d : RamData) : RamData := d.put 3 (2 * d.reg 3 + 1)

/-- Intermediate state halfway through marking register `3` (`2 * d.reg 3`, before adding `1`). -/
@[expose] def doubled (d : RamData) : RamData := d.put 3 (2 * d.reg 3)

end RamData

/-- Target-free primitive bit-RAM operations that always fall through to `pc + 1` and cannot
jump outside their enclosing block. -/
inductive RamPrim where
  | zero (r : Fin 4)
  | mov (dst src : Fin 4)
  | inc (r : Fin 4)
  | shr (r : Fin 4)
  | shl (r : Fin 4)
  | inRead (dst addr : Fin 4)
  | memRead (dst addr : Fin 4)
  | memWrite (value addr : Fin 4)
  | outWrite (src : Fin 4)

namespace RamPrim

/-- Assemble a target-free `RamPrim` into its concrete `BitRamInstruction` (target `0`). -/
@[expose] def instr : RamPrim → BitRamInstruction
  | .zero r => ⟨1, r, r, 0⟩
  | .mov d s => ⟨2, d, s, 0⟩
  | .inc r => ⟨3, r, r, 0⟩
  | .shr r => ⟨4, r, r, 0⟩
  | .shl r => ⟨5, r, r, 0⟩
  | .inRead d s => ⟨8, d, s, 0⟩
  | .memRead d s => ⟨9, d, s, 0⟩
  | .memWrite d s => ⟨10, d, s, 0⟩
  | .outWrite s => ⟨11, s, s, 0⟩

/-- Logical state transition of a `RamPrim` on input tape `x`. -/
@[expose] def apply (x : List Bool) (d : RamData) : RamPrim → RamData
  | .zero r => d.put r 0
  | .mov t s => d.put t (d.reg s)
  | .inc r => d.put r (d.reg r + 1)
  | .shr r => d.put r (d.reg r / 2)
  | .shl r => d.put r (2 * d.reg r)
  | .inRead t s => d.put t (match x[d.reg s]? with
    | none => 2 | some true => 1 | some false => 0)
  | .memRead t s => d.put t (if d.reg s ∈ d.ones then 1 else 0)
  | .memWrite v a => {d with ones := writeOnes d.ones (d.reg a) (d.reg v)}
  | .outWrite r => {d with revOut := (d.reg r % 2 == 1) :: d.revOut}

-- Concrete instruction execution matches logical `apply` and increments `pc` by `1`.
private theorem next (a : RamPrim) (x : List Bool) (d : RamData) (b : ℕ) :
    ramNext x a.instr (d.atPc b) = (a.apply x d).atPc (b + 1) := by
  cases a <;> try rfl
  case inRead t s =>
    cases he : x[d.reg s]? with
    | none => simp [ramNext, instr, apply, RamData.atPc, RamData.put, he]; rfl
    | some v => cases v <;> simp [ramNext, instr, apply, RamData.atPc, RamData.put, he] <;> rfl

end RamPrim

/-- Conditional branch tests natively supported by the bit-RAM instruction set: zero test
(opcode `6`) and odd-parity test (opcode `7`). -/
inductive RamTest where
  | zero (r : Fin 4)
  | odd (r : Fin 4)

/-- Evaluate a `RamTest` against the unmarked logical registers of `d`. -/
@[expose] def RamTest.holds (t : RamTest) (d : RamData) : Bool := match t with
  | .zero r => d.reg r == 0
  | .odd r => d.reg r % 2 == 1

/-- Assemble a `RamTest` with jump destination `pc` into its conditional branch instruction. -/
@[expose] def RamTest.instr (t : RamTest) (pc : ℕ) : BitRamInstruction := match t with
  | .zero r => ⟨6, r, r, pc⟩
  | .odd r => ⟨7, r, r, pc⟩

/-- Structured control-flow IR over `RamPrim` and `RamTest`. The loop polarity `continueOn` lets
both native tests (`zero` and `odd`) act as either entry or exit conditions. -/
inductive Stmt where
  | skip
  | halt
  | emit (a : RamPrim)
  | seq (first second : Stmt)
  | branch (test : RamTest) (yes no : Stmt)
  | loop (test : RamTest) (continueOn : Bool) (body : Stmt)

/-- Conditional statement branching on register `r` equaling zero. -/
@[expose] def Stmt.ifZero (r : Fin 4) := Stmt.branch (.zero r)

/-- Conditional statement branching on register `r` being odd. -/
@[expose] def Stmt.ifOdd (r : Fin 4) := Stmt.branch (.odd r)

/-- Loop repeating its body while register `r` is nonzero. -/
@[expose] def Stmt.whileNonZero (r : Fin 4) := Stmt.loop (.zero r) false

/-- Loop repeating its body while register `r` is odd. -/
@[expose] def Stmt.whileOdd (r : Fin 4) := Stmt.loop (.odd r) true

/-- Exact number of machine instructions emitted by `stmtBody` for a structured statement. -/
@[expose] def Stmt.width : Stmt → ℕ
  | .skip => 0
  | .halt => 2
  | .emit _ => 4
  | .seq a b => a.width + b.width
  | .branch _ a b => 8 + a.width + 1 + b.width
  | .loop _ _ a => 8 + a.width + 1

/-- 8-instruction branch guard placed at `base`: unmarks register `3`, tests `t`, re-marks
register `3` on both arms, and jumps unconditionally to `yes` or `no`. -/
@[expose] def guardCode (base : ℕ) (t : RamTest) (yes no : ℕ) : List BitRamInstruction :=
  [(RamPrim.shr 3).instr, t.instr (base + 5), (RamPrim.shl 3).instr, (RamPrim.inc 3).instr,
    (RamTest.odd 3).instr no, (RamPrim.shl 3).instr, (RamPrim.inc 3).instr,
    (RamTest.odd 3).instr yes]

/-- Compile a `Stmt` at offset `base` under the internal odd-marker invariant on register `3`
(unmarking register `3` immediately before `halt`). -/
@[expose] def stmtBody (base : ℕ) : Stmt → List BitRamInstruction
  | .skip => []
  | .halt => [(RamPrim.shr 3).instr, ⟨0, 0, 0, 0⟩]
  | .emit a => [(RamPrim.shr 3).instr, a.instr, (RamPrim.shl 3).instr, (RamPrim.inc 3).instr]
  | .seq a b => stmtBody base a ++ stmtBody (base + a.width) b
  | .branch t a b => guardCode base t (base + 8) (base + 8 + a.width + 1) ++
    (stmtBody (base + 8) a ++ ((RamTest.odd 3).instr (base + 8 + a.width + 1 + b.width) ::
      stmtBody (base + 8 + a.width + 1) b))
  | .loop t polarity a =>
    let body := base + 8
    let donePc := body + a.width + 1
    guardCode base t (if polarity then body else donePc) (if polarity then donePc else body) ++
      (stmtBody body a ++ [(RamTest.odd 3).instr base])

/-- The instruction count of `stmtBody base s` equals `s.width`, independent of `base`. -/
theorem stmtBody_length (base : ℕ) (s : Stmt) : (stmtBody base s).length = s.width := by
  induction s generalizing base <;> simp [stmtBody, Stmt.width, guardCode, *] <;> omega

/-- Compile a `Stmt` at offset `base` into a self-contained, relocatable machine block that
enters and exits with ordinary unmarked registers. -/
@[expose] def compileStmt (base : ℕ) (s : Stmt) : List BitRamInstruction :=
  (RamPrim.shl 3).instr :: (RamPrim.inc 3).instr ::
    (stmtBody (base + 2) s ++ [(RamPrim.shr 3).instr])

/-- `compileStmt base s` emits exactly `s.width + 3` machine instructions. -/
theorem compileStmt_length (base : ℕ) (s : Stmt) : (compileStmt base s).length = s.width + 3 := by
  simp [compileStmt, stmtBody_length]

/-- Reserve one additional register bit in `c` to hold the internal odd control-flow marker in
register `3`. -/
@[expose] def RamCaps.markSpace (c : RamCaps) : RamCaps := {c with regBits := c.regBits + 1}

/-- Logical-state admissibility under resource caps `c` (ignoring `pc`). -/
@[expose] def RamCaps.Allows (c : RamCaps) (d : RamData) : Prop := c.Fits (d.atPc 0)

namespace RamCaps.Allows

variable {c : RamCaps} {d : RamData}

/-- Updating register `r` to a value whose bit length fits in `c.regBits` preserves `c.Allows`. -/
protected theorem put {r : Fin 4} {v : ℕ} (h : c.Allows d) (hv : v.size ≤ c.regBits) :
    c.Allows (d.put r v) := by
  refine ⟨fun j ↦ ?_, h.heap, h.out⟩
  change (if j = r then v else d.reg j).size ≤ _
  split
  · exact hv
  · exact h.regs j

/-- Lift logical admissibility `c.Allows d` to `c.Fits (d.atPc pc)` at any program counter `pc`. -/
protected theorem atPc (h : c.Allows d) (pc : ℕ) : c.Fits (d.atPc pc) := ⟨h.regs, h.heap, h.out⟩

/-- An unmarked logical state admitted by `c` also fits inside `c.markSpace`. -/
protected theorem plain (h : c.Allows d) (pc : ℕ) : c.markSpace.Fits (d.atPc pc) :=
  ⟨fun j ↦ (h.regs j).trans (Nat.le_succ _), h.heap, h.out⟩

-- Encoding `r3 ↦ 2 * r3 + 1` adds at most one bit to register `3`.
private theorem stampSize (h : c.Allows d) : (2 * d.reg 3 + 1).size ≤ c.regBits + 1 := by
  have hv := Nat.size_le.mp (h.regs 3)
  change d.reg 3 < 2 ^ c.regBits at hv
  rw [Nat.size_le, Nat.pow_succ]
  omega

/-- Marking register `3` fits inside `c.markSpace` at any program counter `pc`. -/
protected theorem marked (h : c.Allows d) (pc : ℕ) : c.markSpace.Fits (d.marked.atPc pc) :=
  (RamCaps.Allows.put (r := 3) (c := c.markSpace) (h.plain 0) (stampSize h)).atPc pc

/-- Doubling register `3` (before adding `1`) fits inside `c.markSpace` at any `pc`. -/
protected theorem doubled (h : c.Allows d) (pc : ℕ) : c.markSpace.Fits (d.doubled.atPc pc) :=
  (RamCaps.Allows.put (r := 3) (c := c.markSpace) (h.plain 0)
    ((Nat.size_le_size (Nat.le_succ _)).trans (stampSize h))).atPc pc

end RamCaps.Allows

-- Execute one placed `RamPrim` in a single `BlockRun` step.
private theorem primStep {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {pc : ℕ} {a : RamPrim} {d : RamData} (f : p[pc]? = some a.instr) (h : c.Fits (d.atPc pc)) :
    BlockRun p x c (d.atPc pc) ((a.apply x d).atPc (pc + 1)) 1 := by
  rw [← RamPrim.next]
  exact .step f (by cases a <;> simp [RamPrim.instr]) h (.refl _)

-- Execute one placed conditional branch instruction in a single `BlockRun` step.
private theorem testStep {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {pc dst : ℕ} {t : RamTest} {d : RamData} (f : p[pc]? = some (t.instr dst))
    (h : c.Fits (d.atPc pc)) : BlockRun p x c (d.atPc pc)
      (d.atPc (if t.holds d then dst else pc + 1)) 1 := by
  have he : ramNext x (t.instr dst) (d.atPc pc) =
      d.atPc (if t.holds d then dst else pc + 1) := by
    cases t with
    | zero r => by_cases q : d.reg r = 0 <;> simp [ramNext, RamTest.instr, RamTest.holds,
        RamData.atPc, q]
    | odd r => by_cases q : d.reg r % 2 = 1 <;> simp [ramNext, RamTest.instr, RamTest.holds,
        RamData.atPc, q]
  rw [← he]
  exact .step f (by cases t <;> simp [RamTest.instr]) h (.refl _)

-- Strip the odd marker bit from register `3` via `shr 3`.
private theorem unmarkStep {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {d : RamData} {pc : ℕ} (f : p[pc]? = some (RamPrim.shr 3).instr) (h : c.Allows d) :
    BlockRun p x c.markSpace (d.marked.atPc pc) (d.atPc (pc + 1)) 1 := by
  simpa [RamPrim.apply, RamData.marked, show (2 * d.reg 3 + 1) / 2 = d.reg 3 by omega] using
    primStep (x := x) f (h.marked pc)

-- Re-apply the odd marker bit to register `3` via `shl 3; inc 3`.
private theorem markSteps {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {d : RamData} {pc : ℕ} (f : p[pc]? = some (RamPrim.shl 3).instr)
    (g : p[pc + 1]? = some (RamPrim.inc 3).instr) (h : c.Allows d) :
    BlockRun p x c.markSpace (d.atPc pc) (d.marked.atPc (pc + 2)) 2 := by
  have a := primStep (x := x) f (h.plain pc)
  have b := primStep (x := x) g (h.doubled (pc + 1))
  exact a.trans (by simpa [RamPrim.apply, RamData.marked, RamData.doubled] using b)

-- Because register `3` is odd in `d.marked`, `jump if odd 3` transfers unconditionally to `target`.
private theorem jumpStep {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {d : RamData} {pc target : ℕ} (f : p[pc]? = some ((RamTest.odd 3).instr target))
    (h : c.Allows d) : BlockRun p x c.markSpace (d.marked.atPc pc) (d.marked.atPc target) 1 := by
  simpa [RamTest.holds, RamData.marked] using testStep (x := x) f (h.marked pc)

-- Execute an 8-instruction `guardCode` block in exactly 5 physical steps on either branch outcome.
private theorem guardSteps {p : List BitRamInstruction} {x : List Bool} {c : RamCaps}
    {d : RamData} {pc yes no : ℕ} {test : RamTest} (h : c.Allows d)
    (f : Placed p pc (guardCode pc test yes no)) : BlockRun p x c.markSpace
      (d.marked.atPc pc) (d.marked.atPc (if test.holds d then yes else no)) 5 := by
  have a := unmarkStep (x := x) (f (j := 0) rfl) h
  have b := testStep (x := x) (f (j := 1) rfl) (h.plain (pc + 1))
  cases ht : test.holds d with
  | false =>
    have m := markSteps (x := x) (f (j := 2) rfl) (f (j := 3) rfl) h
    have j := jumpStep (x := x) (f (j := 4) rfl) h
    exact (a.trans (by simpa [ht] using b)).trans (m.trans j)
  | true =>
    have m := markSteps (x := x) (f (j := 5) rfl) (f (j := 6) rfl) h
    have j := jumpStep (x := x) (f (j := 7) rfl) h
    exact (a.trans (by simpa [ht] using b)).trans (m.trans j)

/-- Bounded execution from concrete state `s` to logical state `e` within `budget` non-halt
steps: if `early = false`, control falls through to `pc = ret`; if `early = true`, control stops
at a paid `AtHalt` configuration. -/
@[expose] def Passage (p : List BitRamInstruction) (x : List Bool) (c : RamCaps)
    (s : BitRamState) (ret : ℕ) (e : RamData) (early : Bool) (budget : ℕ) : Prop :=
  ∃ k pc, k ≤ budget ∧ BlockRun p x c s (e.atPc pc) k ∧
    (if early then AtHalt p c (e.atPc pc) else pc = ret)

namespace Passage

variable {p : List BitRamInstruction} {x : List Bool} {c : RamCaps} {s t : BitRamState}
  {e : RamData} {ret k l : ℕ} {early : Bool}

/-- Lift a `BlockRun` arriving at fall-through offset `ret` into a normal `Passage`. -/
protected theorem normal (h : BlockRun p x c s (e.atPc ret) k) : Passage p x c s ret e false k :=
  ⟨k, ret, le_rfl, h, rfl⟩

/-- Relax the step budget of a `Passage` to any larger bound `l ≥ k`. -/
protected theorem weaken (h : Passage p x c s ret e early k) (hle : k ≤ l) :
    Passage p x c s ret e early l := by
  obtain ⟨m, j, hm, ht, he⟩ := h
  exact ⟨m, j, hm.trans hle, ht, he⟩

/-- Prepend a `k`-step `BlockRun` prefix to a `Passage`, adding `k` to the step budget. -/
protected theorem prepend (a : BlockRun p x c s t k) (b : Passage p x c t ret e early l) :
    Passage p x c s ret e early (k + l) := by
  obtain ⟨n, j, hn, ht, he⟩ := b
  exact ⟨k + n, j, Nat.add_le_add_left hn k, a.trans ht, he⟩

/-- Sequence a normal `Passage` landing at `mid` with a following `Passage` starting at `mid`. -/
protected theorem thenDo {d : RamData} {mid : ℕ} (a : Passage p x c s mid d false k)
    (b : Passage p x c (d.atPc mid) ret e early l) : Passage p x c s ret e early (k + l) := by
  obtain ⟨n, j, hn, ht, hj⟩ := a
  change j = mid at hj
  subst j
  exact (Passage.prepend ht b).weaken (Nat.add_le_add_right hn l)

/-- An early-halting `Passage` ignores its nominal fall-through target `ret`. -/
protected theorem stopped {other : ℕ} (h : Passage p x c s ret e true k) :
    Passage p x c s other e true k := h

end Passage

/-- Relocatable compositional specification of `Stmt`: for every enclosing program `p` and offset
`pc` hosting `stmtBody pc s`, execution from `d.marked` finishes in at most `budget` physical
steps (at `e.marked` on normal exit, or at unmarked `e` on early halt) under `c.markSpace`. -/
structure Stmt.Runs (s : Stmt) (x : List Bool) (c : RamCaps) (d e : RamData)
    (early : Bool) (budget : ℕ) : Prop where
  initial : c.Allows d
  result : c.Allows e
  body (p : List BitRamInstruction) (pc : ℕ) (h : Placed p pc (stmtBody pc s)) :
    Passage p x c.markSpace (d.marked.atPc pc) (pc + s.width)
      (if early then e else e.marked) early budget

namespace Stmt.Runs

variable {x : List Bool} {c : RamCaps} {d e z : RamData} {a b : Stmt} {early : Bool} {k l : ℕ}

/-- Relax the physical step budget of a `Stmt.Runs` derivation. -/
protected theorem weaken (h : a.Runs x c d e early k) (hl : k ≤ l) : a.Runs x c d e early l :=
  ⟨h.initial, h.result, fun p pc f ↦ (h.body p pc f).weaken hl⟩

/-- `Stmt.skip` executes in `0` physical steps without changing logical state. -/
protected theorem skip (h : c.Allows d) : Stmt.skip.Runs x c d d false 0 :=
  ⟨h, h, fun _ _ _ ↦ .normal (.refl _)⟩

/-- `Stmt.emit op` executes in `4` physical steps (unmark, primitive, mark). -/
protected theorem emit (op : RamPrim) (h : c.Allows d) (he : c.Allows (op.apply x d)) :
    (Stmt.emit op).Runs x c d (op.apply x d) false 4 := by
  refine ⟨h, he, fun p pc f ↦ .normal ?_⟩
  have t := unmarkStep (x := x) (f (j := 0) rfl) h
  have u := primStep (x := x) (f (j := 1) rfl) (h.plain (pc + 1))
  exact (t.trans u).trans (markSteps (f (j := 2) rfl) (f (j := 3) rfl) he)

/-- `Stmt.halt` unmarks register `3` in `1` step and stops at a paid halt instruction. -/
protected theorem halt (h : c.Allows d) : Stmt.halt.Runs x c d d true 1 := by
  refine ⟨h, h, fun p pc f ↦ ⟨1, pc + 1, le_rfl, unmarkStep (f (j := 0) rfl) h, ?_⟩⟩
  exact ⟨h.plain _, ⟨_, f (j := 1) rfl, rfl⟩⟩

/-- Sequential composition when the first statement terminates normally. -/
protected theorem seq (ha : a.Runs x c d e false k) (hb : b.Runs x c e z early l) :
    (a.seq b).Runs x c d z early (k + l) := by
  refine ⟨ha.initial, hb.result, fun p pc f ↦ ?_⟩
  have g : Placed p (pc + a.width) (stmtBody (pc + a.width) b) := by
    simpa only [stmtBody_length] using f.right
  simpa only [Stmt.width, Nat.add_assoc] using (ha.body p pc f.left).thenDo (hb.body p _ g)

/-- Short-circuit sequential composition when the first statement halts early. -/
protected theorem seq_halt (ha : a.Runs x c d e true k) (b : Stmt) :
    (a.seq b).Runs x c d e true k :=
  ⟨ha.initial, ha.result, fun p pc f ↦ (ha.body p pc f.left).stopped⟩

private theorem guard_length (pc y n : ℕ) (t : RamTest) : (guardCode pc t y n).length = 8 := rfl

-- Decompose a placed `branch` compilation into its guard, true arm, skip jump, and false arm.
private theorem branch_parts {pc : ℕ} {p : List BitRamInstruction} {t : RamTest}
    (f : Placed p pc (stmtBody pc (.branch t a b))) :
    let y := pc + 8
    let n := y + a.width + 1
    Placed p pc (guardCode pc t y n) ∧ Placed p y (stmtBody y a) ∧
      p[y + a.width]? = some ((RamTest.odd 3).instr (n + b.width)) ∧ Placed p n (stmtBody n b) :=
  ⟨f.left, by simpa only [guard_length] using f.right.left,
    by simpa only [guard_length, stmtBody_length] using f.right.right.head,
    by simpa only [guard_length, stmtBody_length] using f.right.right.tail⟩

/-- Conditional branch rule: pays `5` steps for the guard plus at most `1` step to jump past the
false arm, so `6 + k` steps suffice in both branches. -/
protected theorem branch (t : RamTest)
    (h : (if t.holds d then a else b).Runs x c d e early k) :
    (Stmt.branch t a b).Runs x c d e early (6 + k) := by
  refine ⟨h.initial, h.result, fun p pc f ↦ ?_⟩
  obtain ⟨hg, hy, hj, hn⟩ := branch_parts f
  have g := guardSteps (x := x) h.initial hg
  cases ht : t.holds d with
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at g h
    have v := Passage.prepend g (h.body p _ hn)
    simpa only [Stmt.width, Nat.add_assoc] using v.weaken (show 5 + k ≤ 6 + k by omega)
  | true =>
    simp only [ht, ↓reduceIte] at g h
    have v := Passage.prepend g (h.body p _ hy)
    cases early with
    | true => exact v.stopped.weaken (by omega)
    | false =>
      have u := v.thenDo (Passage.normal (jumpStep (x := x) hj h.result))
      simpa only [Stmt.width, Nat.add_assoc, Bool.false_eq_true, ↓reduceIte] using
        u.weaken (show 5 + k + 1 ≤ 6 + k by omega)

-- Decompose a placed `loop` compilation into its guard, body, and back-edge jump.
private theorem loop_parts {pc : ℕ} {p : List BitRamInstruction} {t : RamTest} {on : Bool}
    (f : Placed p pc (stmtBody pc (.loop t on a))) :
    let y := pc + 8
    let n := y + a.width + 1
    Placed p pc (guardCode pc t (if on then y else n) (if on then n else y)) ∧
      Placed p y (stmtBody y a) ∧ p[y + a.width]? = some ((RamTest.odd 3).instr pc) :=
  ⟨f.left, by simpa only [guard_length] using f.right.left,
    by simpa only [guard_length, stmtBody_length] using f.right.right.head⟩

/-- Loop exit rule: when `t.holds d ≠ on`, the guard exits the loop in `5` steps. -/
protected theorem loop_exit {t : RamTest} {on : Bool} (hd : c.Allows d) (h : t.holds d ≠ on) :
    (Stmt.loop t on a).Runs x c d d false 5 := by
  refine ⟨hd, hd, fun p pc f ↦ .normal ?_⟩
  have g := guardSteps (x := x) hd (loop_parts f).1
  cases on <;> cases ht : t.holds d <;> simp_all [Stmt.width, Nat.add_assoc]

/-- Loop step rule: when `t.holds d = on` and one body iteration exits normally in `k` steps,
the loop pays `6 + k` steps (guard + body + back-edge) plus the remaining `l` steps. -/
protected theorem loop_step {t : RamTest} {on : Bool} (h : t.holds d = on)
    (ha : a.Runs x c d e false k) (hb : (Stmt.loop t on a).Runs x c e z early l) :
    (Stmt.loop t on a).Runs x c d z early (6 + k + l) := by
  refine ⟨ha.initial, hb.result, fun p pc f ↦ ?_⟩
  obtain ⟨hg, hy, hj⟩ := loop_parts f
  have g := guardSteps (x := x) ha.initial hg
  have gg : BlockRun p x c.markSpace (d.marked.atPc pc) (d.marked.atPc (pc + 8)) 5 := by
    cases on <;> simpa [h] using g
  have v := Passage.prepend gg (ha.body p _ hy)
  have u := v.thenDo (.normal (jumpStep (x := x) hj ha.result))
  exact (u.thenDo (hb.body p _ f)).weaken (by omega)

/-- Loop early-halt rule: when `t.holds d = on` and the body halts in `k` steps, the loop halts
in `5 + k` steps without taking the back-edge. -/
protected theorem loop_halt {t : RamTest} {on : Bool} (h : t.holds d = on)
    (ha : a.Runs x c d e true k) : (Stmt.loop t on a).Runs x c d e true (5 + k) := by
  refine ⟨ha.initial, ha.result, fun p pc f ↦ ?_⟩
  obtain ⟨hg, hy, _⟩ := loop_parts f
  have g := guardSteps (x := x) ha.initial hg
  have gg : BlockRun p x c.markSpace (d.marked.atPc pc) (d.marked.atPc (pc + 8)) 5 := by
    cases on <;> simpa [h] using g
  exact (Passage.prepend gg (ha.body p _ hy)).stopped

/-- Relocation theorem for `compileStmt`: wraps `stmtBody` with entry marking (`2` steps) and
normal-exit unmarking (`1` step), giving a `Passage` over unmarked registers at any offset `pc`. -/
protected theorem compiled (h : a.Runs x c d e early k) (p : List BitRamInstruction) (pc : ℕ)
    (f : Placed p pc (compileStmt pc a)) : Passage p x c.markSpace (d.atPc pc)
      (pc + (compileStmt pc a).length) e early (k + 3) := by
  have m := markSteps (x := x) (f (j := 0) rfl) (f (j := 1) rfl) h.initial
  have b := h.body p (pc + 2) f.tail.tail.left
  have v := Passage.prepend m b
  cases early with
  | true => exact v.stopped.weaken (by omega)
  | false =>
    have he := unmarkStep (x := x) f.tail.tail.right.head h.result
    rw [stmtBody_length] at he
    have u := v.thenDo (Passage.normal he)
    rw [compileStmt_length, show pc + (a.width + 3) = pc + 2 + a.width + 1 by omega]
    exact u.weaken (by omega)

end Stmt.Runs

/-- Non-register state frame shared across macro calls: sparse heap addresses and reversed output
stream. -/
structure RamTape where
  heap : List ℕ
  output : List Bool

/-- Assemble a `RamData` state from a `RamTape` frame and explicit values for registers
`0, 1, 2, 3`. -/
@[expose] def RamTape.bank (t : RamTape) (a b u v : ℕ) : RamData :=
  ⟨fun i ↦ if i = 0 then a else if i = 1 then b else if i = 2 then u else v, t.heap, t.output⟩

/-- Resource-cap admissibility for the heap and output components of a `RamTape`. -/
@[expose] def RamTape.Fits (t : RamTape) (c : RamCaps) : Prop :=
  (∀ a ∈ t.heap, a < c.addresses) ∧ t.output.length ≤ c.output

/-- Register `0` of `t.bank a b u v` equals `a`. -/
@[simp] theorem bank_get0 (t : RamTape) (a b u v : ℕ) : (t.bank a b u v).reg 0 = a := rfl

/-- Register `1` of `t.bank a b u v` equals `b`. -/
@[simp] theorem bank_get1 (t : RamTape) (a b u v : ℕ) : (t.bank a b u v).reg 1 = b := rfl

/-- Register `2` of `t.bank a b u v` equals `u`. -/
@[simp] theorem bank_get2 (t : RamTape) (a b u v : ℕ) : (t.bank a b u v).reg 2 = u := rfl

/-- Register `3` of `t.bank a b u v` equals `v`. -/
@[simp] theorem bank_get3 (t : RamTape) (a b u v : ℕ) : (t.bank a b u v).reg 3 = v := rfl

private theorem fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega

/-- Updating register `0` of `t.bank a b u v` replaces the first slot. -/
@[simp] theorem bank_put0 (t : RamTape) (a b u v z : ℕ) :
    (t.bank a b u v).put 0 z = t.bank z b u v := by
  refine RamData.ext_regs ?_ rfl rfl
  intro j; rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Updating register `1` of `t.bank a b u v` replaces the second slot. -/
@[simp] theorem bank_put1 (t : RamTape) (a b u v z : ℕ) :
    (t.bank a b u v).put 1 z = t.bank a z u v := by
  refine RamData.ext_regs ?_ rfl rfl
  intro j; rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Updating register `2` of `t.bank a b u v` replaces the third slot. -/
@[simp] theorem bank_put2 (t : RamTape) (a b u v z : ℕ) :
    (t.bank a b u v).put 2 z = t.bank a b z v := by
  refine RamData.ext_regs ?_ rfl rfl
  intro j; rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Updating register `3` of `t.bank a b u v` replaces the fourth slot. -/
@[simp] theorem bank_put3 (t : RamTape) (a b u v z : ℕ) :
    (t.bank a b u v).put 3 z = t.bank a b u z := by
  refine RamData.ext_regs ?_ rfl rfl
  intro j; rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Eta-expansion identity showing `RamTape.bank` represents every `RamData` losslessly. -/
theorem bank_eta (d : RamData) : (RamTape.mk d.ones d.revOut).bank
    (d.reg 0) (d.reg 1) (d.reg 2) (d.reg 3) = d := by
  refine RamData.ext_regs ?_ rfl rfl
  intro j; rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Straight-line composition of a list of primitive operations (`[]` compiles to `Stmt.skip`). -/
@[expose] def primList : List RamPrim → Stmt
  | [] => .skip
  | a :: as => .seq (.emit a) (primList as)

/-- Exact logical state produced by executing a straight-line list of primitives on input `x`. -/
@[expose] def primResult (x : List Bool) (d : RamData) : List RamPrim → RamData
  | [] => d
  | a :: as => primResult x (a.apply x d) as

/-- Append one compile-time bit `b` to the binary accumulator in register `r`. -/
@[expose] def stmtDigit (r : Fin 4) (b : Bool) : Stmt :=
  if b then primList [.shl r, .inc r] else .emit (.shl r)

/-- Load an arbitrary natural constant `v` into register `r` by emitting its binary expansion at
compile time (using `O(v.size)` instructions rather than unary increments). -/
@[expose] def stmtLoadConst (r : Fin 4) (v : ℕ) : Stmt :=
  Nat.binaryRec (motive := fun _ ↦ Stmt) (.emit (.zero r))
    (fun b _ s ↦ s.seq (stmtDigit r b)) v

/-- Scan the input tape with register `0` until EOF (detected by halving the input trit `0/1/2`
to `0/0/1` in register `1`), leaving `x.length` in register `0` and `1` in register `1`. -/
@[expose] def stmtMeasureInputLen : Stmt :=
  (primList [.zero 0, .inRead 1 0, .shr 1]).seq
    (.loop (.zero 1) true (primList [.inc 0, .inRead 1 0, .shr 1]))

-- Every bit-RAM input read returns a trit in `0, 1, 2`.
private theorem read_trit_cap (x : List Bool) (i : ℕ) :
    (match x[i]? with | none => 2 | some true => 1 | some false => 0) ≤ 2 := by
  cases x[i]? with
  | none => decide
  | some b => cases b <;> decide

-- Halving the input trit yields `0` in bounds and `1` at or past EOF.
private theorem read_trit_eof (x : List Bool) (i : ℕ) :
    (match x[i]? with | none => 2 | some true => 1 | some false => 0) / 2 =
      (if i < x.length then 0 else 1) := by
  by_cases h : i < x.length
  · rw [List.getElem?_eq_getElem h, ite_eq_left h]
    cases x[i] <;> rfl
  · rw [List.getElem?_eq_none (by omega), ite_eq_right h]
    rfl

/-- Componentwise order on `RamCaps` for weakening resource bounds. -/
structure RamCaps.Sub (c b : RamCaps) : Prop where
  regs : c.regBits ≤ b.regBits
  heap : c.addresses ≤ b.addresses
  out : c.output ≤ b.output

/-- Weakening of state admissibility along `RamCaps.Sub`. -/
protected theorem RamCaps.Fits.relax {a b : RamCaps} {s : BitRamState} (h : a.Fits s)
    (w : a.Sub b) : b.Fits s := ⟨fun j ↦ (h.regs j).trans w.regs,
  fun j hj ↦ lt_of_lt_of_le (h.heap j hj) w.heap, h.out.trans w.out⟩

/-- Weakening of `BlockRun` resource caps along `RamCaps.Sub`. -/
protected theorem BlockRun.relax {p : List BitRamInstruction} {x : List Bool} {a b : RamCaps}
    {s t : BitRamState} {k : ℕ} (h : BlockRun p x a s t k) (w : a.Sub b) :
    BlockRun p x b s t k := by
  induction h with
  | refl => exact .refl _
  | step f l h _ ih => exact .step f l (h.relax w) ih

/-- Weakening of `Stmt.Runs` resource caps along `RamCaps.Sub`. -/
protected theorem Stmt.Runs.relax {x : List Bool} {a b : RamCaps} {s : Stmt} {d e : RamData}
    {early : Bool} {k : ℕ} (h : s.Runs x a d e early k) (w : a.Sub b) : s.Runs x b d e early k := by
  have hw : a.markSpace.Sub b.markSpace := ⟨Nat.succ_le_succ w.regs, w.heap, w.out⟩
  refine ⟨h.initial.relax w, h.result.relax w, fun p pc f ↦ ?_⟩
  obtain ⟨n, j, hn, ht, hj⟩ := h.body p pc f
  refine ⟨n, j, hn, ht.relax hw, ?_⟩
  cases early with
  | false => exact hj
  | true => exact ⟨(AtHalt.fit hj).relax hw, AtHalt.fetch hj⟩

/-- Automatic per-step growth bound used by `Exec.runs`: adds at most `2` register bits and `1`
output bit per physical step while preserving the verified heap-address cap unchanged. -/
@[expose] def RamCaps.grow (c : RamCaps) (k : ℕ) : RamCaps :=
  ⟨c.regBits + 2 * k, c.addresses, c.output + k⟩

private theorem grow_sub (c : RamCaps) {k l : ℕ} (h : k ≤ l) : (c.grow k).Sub (c.grow l) :=
  ⟨Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _, le_rfl, Nat.add_le_add_left h _⟩

private theorem grow_add (c : RamCaps) (k l : ℕ) : (c.grow k).grow l = c.grow (k + l) := by
  simp [RamCaps.grow, Nat.mul_add, Nat.add_assoc]

/-- Dynamic heap-address side condition for a primitive operation: memory reads and writes must
index strictly below `cap`, while register/input/output primitives are unconditionally safe. -/
@[expose] def RamPrim.addressOk (a : RamPrim) (cap : ℕ) (d : RamData) : Prop := match a with
  | .memWrite _ r | .memRead _ r => d.reg r < cap
  | _ => True

/-- High-level structured execution judgment with explicit step budget `k` and exclusive heap
address cap `addr`. Only actual heap accesses require address checks; register-width and
output-length bounds are inferred automatically by `Exec.runs`. -/
inductive Exec (x : List Bool) (addr : ℕ) : Stmt → RamData → RamData → Bool → ℕ → Prop where
  | skip (d) : Exec x addr .skip d d false 0
  | halt (d) : Exec x addr .halt d d true 1
  | emit (a d) (safe : a.addressOk addr d) : Exec x addr (.emit a) d (a.apply x d) false 4
  | seq {a b d e z k l h} : Exec x addr a d e false k → Exec x addr b e z h l →
      Exec x addr (.seq a b) d z h (k + l)
  | seq_halt {a b d e k} : Exec x addr a d e true k → Exec x addr (.seq a b) d e true k
  | branch {t a b d e h k} : Exec x addr (if t.holds d then a else b) d e h k →
      Exec x addr (.branch t a b) d e h (6 + k)
  | exitLoop {t on a d} : t.holds d ≠ on → Exec x addr (.loop t on a) d d false 5
  | nextLoop {t on a d e z h k l} : t.holds d = on → Exec x addr a d e false k →
      Exec x addr (.loop t on a) e z h l → Exec x addr (.loop t on a) d z h (6 + k + l)
  | stopLoop {t on a d e k} : t.holds d = on → Exec x addr a d e true k →
      Exec x addr (.loop t on a) d e true (5 + k)
  | weaken {a d e h k l} : Exec x addr a d e h k → k ≤ l → Exec x addr a d e h l

-- Any single primitive fits inside `c.grow 4` (8 extra register bits and 4 output bits).
private theorem prim_grow {c : RamCaps} {d : RamData} (x : List Bool) (a : RamPrim)
    (h : c.Allows d) (ok : a.addressOk c.addresses d) : (c.grow 4).Allows (a.apply x d) := by
  have hg : (c.grow 4).Allows d := h.relax (grow_sub c (k := 0) (by decide))
  have cap (r : Fin 4) : d.reg r < 2 ^ c.regBits := Nat.size_le.mp (h.regs r)
  have pos := Nat.two_pow_pos c.regBits
  have large : 2 ^ (c.grow 4).regBits = 2 ^ c.regBits * 256 := by
    change 2 ^ (c.regBits + 8) = _
    rw [Nat.pow_add]
  have put (r : Fin 4) (v : ℕ) (hv : v < 2 ^ c.regBits * 256) : (c.grow 4).Allows (d.put r v) :=
    hg.put (Nat.size_le.mpr (large ▸ hv))
  cases a with
  | zero r => exact put r 0 (by omega)
  | mov r s => exact put r _ (by have := cap s; omega)
  | inc r => exact put r _ (by have := cap r; omega)
  | shr r => exact put r _ (by have := cap r; omega)
  | shl r => exact put r _ (by have := cap r; omega)
  | inRead r s => exact put r _ (by have := read_trit_cap x (d.reg s); omega)
  | memRead r s => exact put r _ (by split <;> omega)
  | memWrite v s =>
    refine ⟨hg.regs, fun a ha ↦ ?_, hg.out⟩
    change a ∈ writeOnes d.ones (d.reg s) (d.reg v) at ha
    unfold writeOnes at ha
    split at ha
    · exact h.heap a (List.mem_of_mem_erase ha)
    · split at ha
      · exact h.heap a ha
      · rcases List.mem_cons.mp ha with rfl | hm
        · exact ok
        · exact h.heap a hm
  | outWrite r =>
    refine ⟨hg.regs, hg.heap, ?_⟩
    have ho : d.revOut.length ≤ c.output := h.out
    change d.revOut.length + 1 ≤ c.output + 4
    omega

/-- Uniform simulation theorem: every `Exec` derivation yields a `Stmt.Runs` derivation under
automatically grown resource caps `c.grow k`. -/
protected theorem Exec.runs {x : List Bool} {addr : ℕ} {a : Stmt} {d e : RamData}
    {h : Bool} {k : ℕ} (exec : Exec x addr a d e h k) (c : RamCaps) (ha : c.addresses = addr)
    (hd : c.Allows d) : a.Runs x (c.grow k) d e h k := by
  induction exec generalizing c with
  | skip => exact Stmt.Runs.skip hd
  | halt => exact (Stmt.Runs.halt hd).relax (grow_sub c (k := 0) (by decide))
  | emit a d ok =>
    exact Stmt.Runs.emit a (hd.relax (grow_sub c (k := 0) (l := 4) (by decide)))
      (prim_grow x a hd (ha ▸ ok))
  | @seq _ _ _ _ _ m _ _ _ _ ih jh =>
    have a := ih c ha hd
    have b := jh (c.grow m) ha a.result
    rw [grow_add] at b
    exact (a.relax (grow_sub c (Nat.le_add_right ..))).seq b
  | seq_halt _ ih => exact (ih c ha hd).seq_halt _
  | branch _ ih => exact (Stmt.Runs.branch _ (ih c ha hd)).relax (grow_sub c (by omega))
  | exitLoop hh => exact (Stmt.Runs.loop_exit hd hh).relax (grow_sub c (k := 0) (by decide))
  | @nextLoop _ _ _ _ _ _ _ m _ hh _ _ ih jh =>
    have a := ih c ha hd
    have b := jh (c.grow m) ha a.result
    rw [grow_add] at b
    exact Stmt.Runs.loop_step hh (a.relax (grow_sub c (by omega))) (b.relax (grow_sub c (by omega)))
  | stopLoop hh _ ih => exact (Stmt.Runs.loop_halt hh (ih c ha hd)).relax (grow_sub c (by omega))
  | weaken _ hl ih => exact ((ih c ha hd).weaken hl).relax (grow_sub c hl)

/-- Monotonicity of `Exec` in its exclusive heap-address cap. -/
protected theorem Exec.widenAddress {x : List Bool} {a b k : ℕ} {s : Stmt} {d e : RamData}
    {stop : Bool} (run : Exec x a s d e stop k) (hle : a ≤ b) : Exec x b s d e stop k := by
  induction run with
  | skip => exact .skip _
  | halt => exact .halt _
  | emit op d h =>
    apply Exec.emit
    cases op <;> first | trivial | exact lt_of_lt_of_le h hle
  | seq _ _ h g => exact h.seq g
  | seq_halt _ h => exact h.seq_halt
  | branch _ h => exact .branch h
  | exitLoop h => exact .exitLoop h
  | nextLoop q _ _ h g => exact .nextLoop q h g
  | stopLoop q _ h => exact .stopLoop q h
  | weaken _ hl h => exact h.weaken hl

/-- Frame theorem for `Exec`: every execution preserves heap duplicate-freeness and leaves every
virtual memory address at or above its certified cap `cap` unchanged. -/
theorem Exec.heap_frame {x : List Bool} {cap k : ℕ} {s : Stmt} {d e : RamData} {stop : Bool}
    (run : Exec x cap s d e stop k) (hd : d.ones.Nodup) : e.ones.Nodup ∧
      ∀ a, cap ≤ a → memOfOnes e.ones a = memOfOnes d.ones a := by
  induction run with
  | skip | halt | exitLoop => exact ⟨hd, fun _ _ ↦ rfl⟩
  | emit op d ok =>
    cases op <;> try exact ⟨hd, fun _ _ ↦ rfl⟩
    case memWrite v p =>
      refine ⟨writeOnes_nodup hd .., fun a ha ↦ ?_⟩
      exact (memOfOnes_write hd _ _ _).trans (ite_eq_right (show a ≠ d.reg p by
        change d.reg p < cap at ok; omega))
  | seq _ _ ih jh | nextLoop _ _ _ ih jh =>
    obtain ⟨h₁, f₁⟩ := ih hd
    obtain ⟨h₂, f₂⟩ := jh h₁
    exact ⟨h₂, fun a ha ↦ (f₂ a ha).trans (f₁ a ha)⟩
  | seq_halt _ ih | branch _ ih | stopLoop _ _ ih | weaken _ _ ih => exact ih hd

/-- Address-safety conjunction for every primitive step in a straight-line sequence `primList`. -/
@[expose] def primAccess (x : List Bool) (cap : ℕ) (d : RamData) : List RamPrim → Prop
  | [] => True
  | a :: as => a.addressOk cap d ∧ primAccess x cap (a.apply x d) as

/-- Straight-line execution rule: a safe list of `as.length` primitives runs in `4 * as.length`
steps and yields `primResult x d as`. -/
theorem primList_exec {x : List Bool} {addr : ℕ} {d : RamData} (as : List RamPrim)
    (ok : primAccess x addr d as) :
    Exec x addr (primList as) d (primResult x d as) false (4 * as.length) := by
  induction as generalizing d with
  | nil => exact .skip d
  | cons a as ih =>
    simpa only [primList, primResult, List.length_cons, Nat.mul_succ, Nat.add_comm] using
      (Exec.emit a d ok.1).seq (ih ok.2)

/-- Execution contract for `stmtDigit`: appends one compile-time bit `b` onto register `r` in at
most `8` physical steps. -/
theorem stmtDigit_exec {x : List Bool} {addr : ℕ} (d : RamData) (r : Fin 4) (b : Bool) :
    Exec x addr (stmtDigit r b) d (d.put r (Nat.bit b (d.reg r))) false 8 := by
  cases b with
  | false => exact (Exec.emit (.shl r) d trivial).weaken (by decide)
  | true =>
    simpa [stmtDigit, primResult, RamPrim.apply] using
      primList_exec (x := x) (addr := addr) (d := d) [.shl r, .inc r] ⟨trivial, trivial, trivial⟩

/-- Load `v` into register `r` within `4 + 8 * v.size` physical steps, leaving the other
registers and the tape untouched. Zero digits need no increment. -/
theorem stmtLoadConst_exec {x : List Bool} {addr : ℕ} (d : RamData) (r : Fin 4) (v : ℕ) :
    Exec x addr (stmtLoadConst r v) d (d.put r v) false (4 + 8 * v.size) := by
  induction v using Nat.binaryRec' with
  | zero => exact Exec.emit (.zero r) d trivial
  | bit b n hn ih =>
    have hp := Nat.bit_ne_zero_iff.mpr hn
    have g := stmtDigit_exec (x := x) (addr := addr) (d.put r n) r b
    unfold stmtLoadConst
    rw [Nat.binaryRec_eq b n (.inr hn)]
    simpa only [stmtLoadConst, RamData.put_same, RamData.put_twice, Nat.size_bit hp, Nat.mul_succ,
      Nat.add_assoc] using ih.seq g

/-- Execution contract for `stmtMeasureInputLen`: computes `x.length` in register `0` (with `1`
in register `1` and registers `2, 3` preserved) in `17 + 18 * x.length` physical steps. -/
theorem stmtMeasureInputLen_exec {x : List Bool} {addr : ℕ} (t : RamTape) (a b u v : ℕ) :
    Exec x addr stmtMeasureInputLen (t.bank a b u v) (t.bank x.length 1 u v) false
      (17 + 18 * x.length) := by
  let flag := fun i ↦ if i < x.length then 0 else 1
  have pre : Exec x addr (primList [.zero 0, .inRead 1 0, .shr 1]) (t.bank a b u v)
      (t.bank 0 (flag 0) u v) false 12 := by
    have h := primList_exec (x := x) (addr := addr) (d := t.bank a b u v)
      [.zero 0, .inRead 1 0, .shr 1] ⟨trivial, trivial, trivial, trivial⟩
    simpa [primResult, RamPrim.apply, read_trit_eof, flag] using h
  -- Advance cursor `i` from `0` to `x.length`, stopping once the shifted trit reaches `1`.
  let rec scan (i : ℕ) (hi : i ≤ x.length) :
      Exec x addr (.loop (.zero 1) true (primList [.inc 0, .inRead 1 0, .shr 1]))
        (t.bank i (flag i) u v) (t.bank x.length 1 u v) false (5 + 18 * (x.length - i)) := by
    by_cases q : i < x.length
    · have step : Exec x addr (primList [.inc 0, .inRead 1 0, .shr 1]) (t.bank i (flag i) u v)
          (t.bank (i + 1) (flag (i + 1)) u v) false 12 := by
        have h := primList_exec (x := x) (addr := addr) (d := t.bank i (flag i) u v)
          [.inc 0, .inRead 1 0, .shr 1] ⟨trivial, trivial, trivial, trivial⟩
        simpa [primResult, RamPrim.apply, read_trit_eof, flag] using h
      exact (Exec.nextLoop (t := .zero 1) (on := true) (by simp [RamTest.holds, flag, q]) step
        (scan (i + 1) (by omega))).weaken (by omega)
    · obtain rfl : i = x.length := by omega
      simpa [flag] using (Exec.exitLoop (x := x) (addr := addr) (t := .zero 1) (on := true)
        (a := primList [.inc 0, .inRead 1 0, .shr 1]) (d := t.bank x.length 1 u v)
        (by simp [RamTest.holds]))
  termination_by x.length - i
  exact (pre.seq (scan 0 (Nat.zero_le _))).weaken (by omega)

/-- From a halting `Exec` derivation with budget `k` and zero initial state, the compiled
program returns `some e.revOut.reverse`. Allow `k + 4` steps including the wrapper and halt;
each costs at most `(W + 1)^2`, with `W` given by `stepWorkBound` at `(c.grow k).markSpace`. -/
theorem Exec.compiled_halts {x : List Bool} {stmt : Stmt} {e : RamData} {k fuel : ℕ} {c : RamCaps}
    (run : Exec x c.addresses stmt ⟨fun _ ↦ 0, [], []⟩ e true k)
    (hf : (k + 4) * (stepWorkBound (compileStmt 0 stmt) x.length (c.grow k).markSpace + 1) ^ 2 ≤
      fuel) : runBitRam (compileStmt 0 stmt) x fuel = some e.revOut.reverse := by
  let p := compileStmt 0 stmt
  have hd : c.Allows ⟨fun _ ↦ 0, [], []⟩ := ⟨fun _ ↦ Nat.zero_le _, by simp [RamData.atPc],
    Nat.zero_le _⟩
  have placed : Placed p 0 (compileStmt 0 stmt) := by
    intro j i h
    rw [Nat.zero_add]
    exact h
  obtain ⟨n, pc, hn, ht, stop⟩ := ((run.runs c rfl hd).compiled p 0 placed)
  have hc : 1 ≤ (stepWorkBound p x.length (c.grow k).markSpace + 1) ^ 2 :=
    Nat.pow_pos (Nat.succ_pos _)
  have htick := Nat.mul_le_mul_left (k + 4) hc
  change (k + 4) * (stepWorkBound p x.length (c.grow k).markSpace + 1) ^ 2 ≤ fuel at hf
  apply runBitRam_of_halts ht stop (by omega)
  exact (Nat.mul_le_mul_right _ (show n + 1 ≤ k + 4 by omega)).trans hf

end CombinatorialSoundness.Complexity.BitRAM

end
