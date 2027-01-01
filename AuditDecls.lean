import Lean
import LieCohomology

/-!
# Declaration manifest for the PR audit bot

`#audit_decls_json LieCohomology` prints one JSON object per line on standard output for every
non-internal constant of every module under `LieCohomology`:

* `name`, `module`, `kind` (`theorem`, `def`, `opaque`, `axiom`, `inductive`, `constructor`,
  `recursor`, `quot`);
* `axioms`: the axioms the constant depends on transitively, other than Lean's standard
  `propext`, `Classical.choice` and `Quot.sound` (empty for a clean declaration);
* `line`: the line of the declaration's name in its source file, when known;
* for theorems only, `type`: the pretty-printed statement, and `doc`: the docstring, if any.

`scripts/audit_lean_pr.py` runs this file with `lake env lean AuditDecls.lean` and parses the lines
that start with `{`. Like `Audit.lean`, this file is deliberately not a `module` and is not imported
by `LieCohomology.lean`, so that `collectAxioms` traverses the proofs.
-/

open Lean Elab Command Meta

/-- The kind of a constant, as a short string. -/
def auditDeclKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- `#audit_decls_json P` prints a JSON line for every declaration of every module under `P`. -/
elab "#audit_decls_json " pfx:ident : command => do
  let env ← getEnv
  let header := env.header
  let mut count : Nat := 0
  let mut flagged : Nat := 0
  for i in [0:header.moduleNames.size] do
    let mod := header.moduleNames[i]!
    unless pfx.getId.isPrefixOf mod do continue
    for decl in header.moduleData[i]!.constNames do
      if decl.isInternal then continue
      let some ci := env.find? decl | continue
      count := count + 1
      let extra := (← collectAxioms decl).filter
        (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
      unless extra.isEmpty do flagged := flagged + 1
      let mut fields : List (String × Json) :=
        [("name", toJson decl.toString), ("module", toJson mod.toString),
         ("kind", toJson (auditDeclKind ci)),
         ("axioms", toJson (extra.map (·.toString)))]
      if let some rng ← findDeclarationRanges? decl then
        fields := fields ++ [("line", toJson rng.selectionRange.pos.line)]
      if ci matches .thmInfo _ then
        let ty ← liftTermElabM do
          withOptions (fun o => o.setBool `pp.unicode.fun true) do
            return (← ppExpr ci.type).pretty 1000000
        fields := fields ++ [("type", toJson ty)]
        if let some doc ← findDocString? env decl then
          fields := fields ++ [("doc", toJson doc)]
      IO.println (Json.mkObj fields).compress
  logInfo m!"audit_decls_json: {count} declarations, {flagged} with non-standard axioms"

#audit_decls_json LieCohomology
