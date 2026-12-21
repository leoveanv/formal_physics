/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Adapter.Stream

/-!
# Physical emission of tagged literals

* `emitTagged` loads the packed word and the original arity at a row boundary. Collecting
  the digits puts the high bit first and leaves registers zero and two holding the two
  possible tag bits. The output loop shifts past the high bit before its first write.
* `emitTagged_trace` pays for both loads and the loop from the cell width alone. Even a
  zero packed word emits the tag and no payload, without assuming that parsing succeeded.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Complexity.BitRAM

/-- Write a scalar tag and the unframed payload, preserving all logical cells for the
next iteration. Register three retains the arity across digit collection. -/
@[expose] def emitTagged (k : ℕ) : Stmt :=
  let load := stmtGeneratorPair k GeneratorVar.packed.slot GeneratorVar.arity.slot
  let tag := Stmt.ifZero 3 (.emit (.outWrite 2)) (.emit (.outWrite 0))
  let setup := primList [.mov 2 1, .shr 2, .shr 2]
  let send := Stmt.whileNonZero 2 (primList [.shr 1, .shr 2, .outWrite 1])
  load.seq ((Stmt.emit (.mov 1 2)).seq (stmtCollect.seq (tag.seq (setup.seq send))))

-- The quadratic budget dominates fixed scalar offsets times the width, even on empty input.
private theorem scale_bound (k X limit : ℕ) :
    1024 * (1024 + X + generatorWidth k X) ≤ generatorScale k X limit ^ 2 := by
  rw [sq]
  apply Nat.mul_le_mul <;> unfold generatorScale <;> omega

-- Only scalar slots are accessed. Bound the binary address literal by the slot base itself.
private theorem field_bounds (k X limit : ℕ) (v : GeneratorVar) :
    generatorAddress k X v.slot + 2 * generatorWidth k X < generatorCap k X limit ∧
      generatorAccessCost k X v.slot ≤ generatorUnit k X limit := by
  have offset : 64 + v.slot ≤ 320 := by unfold GeneratorVar.slot; omega
  have addr := Nat.mul_le_mul_right (4 * generatorWidth k X) offset
  have stride : 2 ^ (k.size + 9) ≤ 4 * generatorWidth k X := by
    have := Nat.le_mul_of_pos_right (2 ^ (k.size + 7)) (Nat.two_pow_pos X.size)
    rw [show k.size + 9 = (k.size + 7) + 2 by omega, pow_add]
    unfold generatorWidth
    omega
  have lit := Nat.mul_le_mul offset stride
  have digits (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have := digits ((64 + v.slot) * 2 ^ (k.size + 9))
  have := digits X
  have := scale_bound k X limit
  unfold generatorAddress generatorCap generatorAccessCost generatorUnit
  omega

-- After collection the two branches can write their bit directly, without changing registers.
private theorem tag_exec {x : List Bool} {addr : ℕ} (t : RamTape) (w arity : ℕ) :
    Exec x addr (.ifZero 3 (.emit (.outWrite 2)) (.emit (.outWrite 0)))
      (t.bank 0 w 1 arity) ((t.send [arity == 0]).bank 0 w 1 arity) false 10 := by
  refine Exec.branch (k := 4) ?_
  cases h : arity == 0 <;> rw [RamTest.holds, bank_get3, h]
  · exact Exec.emit (.outWrite 0) _ trivial
  · exact Exec.emit (.outWrite 2) _ trivial

-- Register one still contains the digit to skip. Register two looks two places ahead:
-- it is positive exactly when shifting off that digit will expose another data bit.
private theorem send_tail {x : List Bool} {addr : ℕ} (t : RamTape) (bs : List Bool) (v : ℕ) :
    ∃ r, Exec x addr (.whileNonZero 2 (primList [.shr 1, .shr 2, .outWrite 1]))
      (t.bank 0 (bitStack bs) (bitStack bs / 2 / 2) v)
      ((t.send (bs.drop 1)).bank 0 r 0 v) false (5 + 18 * (bs.drop 1).length) := by
  induction bs generalizing t with
  | nil =>
    exact ⟨1, Exec.exitLoop (t := .zero 2) (on := false) (by simp [RamTest.holds, bitStack])⟩
  | cons b bs ih =>
    cases bs with
    | nil =>
      simp only [bitStack, Nat.bit_div_two]
      exact ⟨_, Exec.exitLoop (t := .zero 2) (on := false) (by simp [RamTest.holds])⟩
    | cons c bs =>
      have step : Exec x addr (primList [.shr 1, .shr 2, .outWrite 1])
          (t.bank 0 (bitStack (b :: c :: bs)) (bitStack bs) v)
          ((t.send [c]).bank 0 (bitStack (c :: bs)) (bitStack bs / 2) v) false 12 := by
        have bit : (Nat.bit c (bitStack bs) % 2 == 1) = c := by cases c <;> simp
        have run := primList_exec (x := x) (addr := addr)
          (d := t.bank 0 (bitStack (b :: c :: bs)) (bitStack bs) v)
          [.shr 1, .shr 2, .outWrite 1] (by trivial)
        simp only [primResult, RamPrim.apply, bank_get1, bank_put1, bank_get2, bank_put2,
          bitStack, Nat.bit_div_two, bit] at run
        exact run
      obtain ⟨r, rest⟩ := ih (t.send [c])
      simp only [bitStack, Nat.bit_div_two] at rest
      have run := Exec.nextLoop (t := .zero 2) (on := false)
        (by simp [RamTest.holds, (bitStack_pos bs).ne']) step rest
      refine ⟨r, ?_⟩
      simpa [Stmt.whileNonZero, bitStack, Nat.bit_div_two, Nat.mul_add, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm] using run

/-- The suffix runs from any register bank under the usual heap cap. Neither a well-formed
packed word nor a bound on the numerical value of the arity is required. -/
theorem emitTagged_trace {k limit : ℕ} {x : List Bool} (s : GeneratorState)
    (t : RamTape) (a b u v : ℕ) (env : GeneratorEnv k x.length s.cells t)
    (ho : t.output = s.output) :
    GeneratorTrace k x limit (emitTagged k) t a b u v (false, s.send (taggedSuffix s))
      (64 * generatorUnit k x.length limit) := by
  let cap := generatorCap k x.length limit
  have hp := field_bounds k x.length limit .packed
  have ha := field_bounds k x.length limit .arity
  obtain ⟨z, hz, hout, load⟩ := stmtGeneratorPair_exec (addr := cap) k
    GeneratorVar.packed.slot GeneratorVar.arity.slot a b u v env (fun i hi ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact hp.1
      · exact ha.1)
  let p := s.get .packed
  let n := s.get .arity
  let w := p.bits.reverse
  let out := z.send [n == 0]
  have init := Exec.emit (x := x) (addr := cap) (.mov 1 2) (z.bank p n 1 n) trivial
  simp only [RamPrim.apply, bank_get2, bank_put1] at init
  have collect := stmtCollect_exec (x := x) (addr := cap) z p [] 1 n
  simp only [List.append_nil] at collect
  have tag := tag_exec (x := x) (addr := cap) z (bitStack w) n
  have setup := primList_exec (x := x) (addr := cap) (d := out.bank 0 (bitStack w) 1 n)
    [.mov 2 1, .shr 2, .shr 2] (by trivial)
  simp only [primResult, RamPrim.apply, bank_get1, bank_get2, bank_put2] at setup
  obtain ⟨r, send⟩ := send_tail (x := x) (addr := cap) out w n
  have run := load.seq (init.seq (collect.seq (tag.seq (setup.seq send))))
  dsimp only [out] at run
  rw [RamTape.send_send] at run
  refine ⟨z.send (taggedSuffix s), 0, r, 0, n, ⟨hz.nodup, hz.fits, hz.cell⟩, ?_, run.weaken ?_⟩
  · change (taggedSuffix s).reverse ++ z.output = (taggedSuffix s).reverse ++ s.output
    rw [hout, ho]
  · have fits : p.size ≤ generatorWidth k x.length := env.fits _
    have len : (w.drop 1).length ≤ p.size := by simp [w, Nat.size_eq_bits_len]
    have := scale_bound k x.length limit
    simp only [List.length_cons, List.length_nil]
    unfold generatorUnit at hp ha ⊢
    omega

end SpectralSoundness.Generator

end
