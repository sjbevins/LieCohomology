import Lean
import LieCohomology

/-!
# Audit of the verified library (`lake test`)

* `#audit_axioms LieCohomology` fails unless every declaration in every module under
  `LieCohomology` depends, transitively, only on Lean's standard axioms `propext`,
  `Classical.choice` and `Quot.sound`. `lake build --wfail` already rejects a `sorry` written in
  the library; this also catches what produces no warning there: a declared `axiom`, a `sorry`
  reached through another package, and the per-declaration axioms that `native_decide` and
  `bv_decide` add (they trust compiled code rather than the kernel). If such a computation is ever
  accepted deliberately, record the trust assumption next to the theorem and exempt it here by name.
* `#assert_no_imports_from Experimental` fails if the verified library imports, directly or
  indirectly, any draft file. Lean's built-in `assert_not_imported` needs exact module names, not
  prefixes.

Every file under `LieCohomology/` reaches this audit through `LieCohomology.lean`; CI checks that
with `lake exe mk_all --check --lib LieCohomology`.

This file is deliberately not a `module`: a non-module file imports complete module data, including
proofs, which `collectAxioms` must traverse.
-/

open Lean Elab Command

/-- `#audit_axioms P` checks every declaration of every module whose name starts with `P`. -/
elab "#audit_axioms " pfx:ident : command => do
  let header := (← getEnv).header
  let mut modules : Nat := 0
  let mut checked : Nat := 0
  let mut flagged : Array MessageData := #[]
  for i in [0:header.moduleNames.size] do
    let mod := header.moduleNames[i]!
    unless pfx.getId.isPrefixOf mod do continue
    modules := modules + 1
    for decl in header.moduleData[i]!.constNames do
      if decl.isInternal then continue
      checked := checked + 1
      let extra := (← collectAxioms decl).filter
        (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
      unless extra.isEmpty do
        flagged := flagged.push m!"{decl} ({mod}) uses {extra}"
  if flagged.isEmpty then
    logInfo m!"{checked} declarations in {modules} modules under {pfx.getId}: \
      standard axioms only"
  else
    logError m!"{flagged.size} of {checked} declarations under {pfx.getId} use other axioms:\n\
      {MessageData.joinSep flagged.toList "\n"}"

/-- `#assert_no_imports_from P₁ P₂ …` fails if any module whose name starts with some `Pᵢ` is
imported, directly or indirectly. -/
elab "#assert_no_imports_from " pfxs:(ppSpace ident)+ : command => do
  let pfx := pfxs.map (·.getId)
  let bad := (← getEnv).header.moduleNames.filter fun m => pfx.any (·.isPrefixOf m)
  if bad.isEmpty then
    logInfo m!"no module under {pfx.toList} is imported"
  else
    logError m!"the verified library must not import {bad.toList}"

#audit_axioms LieCohomology
#assert_no_imports_from Experimental
