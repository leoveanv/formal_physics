/-
Copyright (c) 2026 Leoveanu-Condrei Claudiu. All rights reserved.
Released under GPL-3.0-only license as described in the file LICENSE.
Authors: Leoveanu-Condrei Claudiu
-/
module

public import SpectralSoundness.Generator.Rows

/-!
# Tagged literal output at a row boundary

The ordinary generator emits gamma codes for natural fields. The original input format
instead puts unescaped bits after the length of a literal. For a row program retaining
its original arity and sentinel-packed word, append precisely the scalar tag and the
payload. A failed parse or a width guard stops the stream without a spurious suffix.
-/

@[expose] public section

namespace SpectralSoundness.Generator

/-- A zero arity tags a scalar. Drop only the high sentinel, not low zero bits. -/
def taggedSuffix (s : GeneratorState) : List Bool :=
  (s.get .arity == 0) :: (s.get .packed).bits.reverse.drop 1

/-- One normal iteration appends the raw suffix after the ordinary command's fields. -/
def taggedStep (k : ℕ) (body : GeneratorCmd) (x : List Bool) (s : GeneratorState) :
    Bool × GeneratorState :=
  match body.eval k 1 x s with
  | (true, z) => (true, z)
  | (false, z) => (false, z.send (taggedSuffix z))

/-- The header sets M. Count it down in the depth-zero counter slot, respecting
the same numerical loop guard as ordinary generator commands. -/
def taggedStream (k : ℕ) (header body : GeneratorCmd) (x : List Bool) : List Bool :=
  match header.eval k 0 x generatorInitial with
  | (true, s) => s.sent
  | (false, s) =>
    let m := s.get .M
    if m ≤ generatorWidth k x.length then
      (generatorIter (taggedStep k body x) 1 m (s.put 1 m)).2.sent
    else s.sent

end SpectralSoundness.Generator

end
