/-
Copyright 2026 Tyler Wildberger.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Specification, Axiom, and Declaration-Block Audit (`Audit.lean`)

Verifies at elaboration time that:
1. All four public theorems in `Solution.lean` (`erdos_1015`, `erdos_1015.variants.linear`,
   `erdos_1015.variants.root`, `erdos_1015.variants.upper`) depend strictly on standard Lean axioms
   inside `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0`
   `Lean.ofReduceBool` / `native_decide`, and `0` custom axioms).
2. `Challenge.lean` and `Solution.lean` share identical public definition blocks from
   `namespace SimpleGraph` through `erdos_1015.answer`.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos1015.erdos_1015,
    ``Erdos1015.erdos_1015.variants.linear,
    ``Erdos1015.erdos_1015.variants.root,
    ``Erdos1015.erdos_1015.variants.upper
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
  let thisFile : System.FilePath := ⟨← getFileName⟩
  let baseDir : System.FilePath := thisFile.parent.getD ⟨"."⟩
  let chalSrc ← IO.FS.readFile (baseDir / "Challenge.lean")
  let solSrc ← IO.FS.readFile (baseDir / "Solution.lean")
  let defMarker := "  R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t"
  let chalTail := (chalSrc.splitOn "namespace SimpleGraph").drop 1
  let solTail := (solSrc.splitOn "namespace SimpleGraph").drop 1
  match chalTail, solTail with
  | [cBody], [sBody] =>
    match cBody.splitOn defMarker with
    | prefixPart :: _ =>
      if !(sBody.startsWith (prefixPart ++ defMarker)) then
        throwError "Solution.lean definition block diverges from frozen Challenge.lean prefix!"
    | [] => throwError "Definition marker missing in Challenge.lean"
  | _, _ => throwError "Expected single `namespace SimpleGraph` block"

#check Erdos1015.erdos_1015
#check Erdos1015.erdos_1015.variants.linear
#check Erdos1015.erdos_1015.variants.root
#check Erdos1015.erdos_1015.variants.upper
