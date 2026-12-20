/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Emission
public import SpectralSoundness.Generator.Parse

/-!
# A clocked compiler from input bits to preprocessing tables

One fixed command for locality bound `k` reads the explicit occurrences. After the first pass
it branches on the scalar latch and active count, writes the tag and copies three saved cells.
The frame rule preserves the sorted array and the rewind point across these writes. The two
existing emitters then stream the names and indexed rows, including in the scalar branches.

* `compile_tables` proves normal completion and identifies the raw binary stream.
* `tableCompiler_output` transfers this to the bit-RAM clock on `encodeInput`.
* `tableCompiler_correct` also decodes that very output to the typed preprocessing data.

The result concerns the input tables only. It does not construct packet tests or evaluate
the literals copied into the table.
-/

public section

namespace SpectralSoundness.Generator

open Complexity Input

namespace GeneratorCmd

/-- Emit one of three codes by testing the live latch first and the live array length second. -/
@[expose] def writeTableTag : GeneratorCmd :=
  .branch .certain (.constants [TableTag.identity.code])
    (.branch .a (.constants [TableTag.active.code]) (.constants [TableTag.zero.code]))

/-- Copy the original header and latch after the tag. In particular use `M`, not `J`. -/
@[expose] def writeTableHeader : GeneratorCmd :=
  writeTableTag.seq (.writes [.n, .M, .certain])

/-- The scan supplies the complete header and dictionary; replay supplies the packed rows. -/
@[expose] def compileTables (k : ℕ) : GeneratorCmd :=
  (firstPass k).seq (writeTableHeader.seq (writeNames.seq writeRows))

end GeneratorCmd

/-- The command, clock and logical cell width policy depend only on the locality bound. -/
@[expose] def tableCompiler (k : ℕ) : PolyTime := (GeneratorCmd.compileTables k).toPolyTime k

-- A nonzero latch takes precedence even if the machine also collected active addresses.
private theorem write_table_tag (k d : ℕ) (x : List Bool) (s : GeneratorState)
    (b : Bool) (a : ℕ) (hb : s.get .certain = b.toNat) (ha : s.get .a = a) :
    GeneratorCmd.writeTableTag.eval k d x s =
      (false, s.send (gammaEncode (TableTag.select b a).code)) := by
  unfold GeneratorState.get at hb ha
  cases b <;> cases a <;>
    simp [GeneratorCmd.writeTableTag, GeneratorCmd.eval, hb, ha, TableTag.select]

-- The count of distinct names in the scan is the length of the sorted dictionary.
private theorem write_table_header (k n : ℕ) (rows : List Row) (s : GeneratorState)
    (ready : RowsReady k n rows s) :
    Runs k 0 (inputBits n rows) .writeTableHeader s (fun z ↦
      z.sent = s.sent ++ (rawTables n rows).header.encode) := by
  have count : s.get .a = (generatorActive rows).length :=
    ready.scan.names.count.trans (Finset.length_sort ..).symm
  apply next_run (write_table_tag k 0 _ s _ _ ready.scan.certain count)
  refine ⟨_, writes_eval .., ?_⟩
  simp [sent_send, get_send, ready.wireBound, ready.count, ready.scan.certain,
    rawTables, TableHeader.encode, List.append_assoc]

/-- On every arity-bounded tape the actual command completes both passes and emits all fields.
No canonical-word or overlap promise is needed for the raw serialization result. -/
theorem compile_tables (k n : ℕ) (rows : List Row) (rowBound : ∀ r ∈ rows, r.wires.length ≤ k) :
    Runs k 0 (inputBits n rows) (.compileTables k) generatorInitial (fun z ↦
      z.sent = (rawTables n rows).encode) := by
  apply bind_run (first_pass k n rows rowBound)
  intro s ⟨ready, empty⟩ _
  apply bind_run (write_table_header k n rows s ready)
  intro u header f
  -- Writing the metadata cannot disturb the dictionary or the saved position for replay.
  have saved := ready.frame f (by decide) (by decide)
  apply bind_run (write_names k 0 n rows u saved.scan.names)
  intro v names g
  apply post_run (write_rows k 0 n rows v rowBound (saved.frame g (by decide) (by decide)))
  intro z bits _
  rw [bits, names, header, empty, List.nil_append]
  rfl

variable {Γ : LocalLiteralLanguage} {k din n : ℕ} (H : InputHamiltonianSpec Γ k din n)

/-- The clock is polynomial in the actual tape length, not the numerical ambient wire bound. -/
theorem tableCompiler_output :
    let machine := tableCompiler k
    let x := encodeInput H
    runBitRam machine.prog x (machine.C * (x.length + 1) ^ machine.d) =
      some (inputTables H).encode := by
  obtain ⟨z, run, bits⟩ := compile_tables k n (inputRows H) (inputRows_arity H)
  rw [← encodeInput_eq_inputBits H] at run
  rw [rawTables_inputRows] at bits
  have actual := (GeneratorCmd.compileTables k).toPolyTime_output k (encodeInput H)
  rw [run] at actual
  exact actual.trans (congrArg some bits)

/-- The returned bits and their parse agree with the specified branch, both original counts,
the canonical scalar latch, the sorted original addresses and every retained row in order. -/
theorem tableCompiler_correct :
    let machine := tableCompiler k
    let x := encodeInput H
    let result := runBitRam machine.prog x (machine.C * (x.length + 1) ^ machine.d)
    result = some (inputTables H).encode ∧
      result.bind parseTables = some
        ⟨⟨TableTag.select (hasScalarOne H) (activeWires H).length, n, H.M, hasScalarOne H⟩,
          activeWires H, reindexedRows H⟩ := by
  intro machine x result
  have output : result = some (inputTables H).encode := tableCompiler_output H
  refine ⟨output, ?_⟩
  rw [output, Option.bind_some]
  exact parseTables_encode (inputTables H)

end SpectralSoundness.Generator

end
