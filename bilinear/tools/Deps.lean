import BinaryMM
import Lean

/- Extract local direct edges from the imported .olean data, without rechecking any project code.
   Every BinaryMM module precedes this command, and no external module imports BinaryMM.
   Membership uses module indices so private and generated declarations are included. -/
open Lean

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

private def spanText (x : DeclarationRange) :=
  s!"{x.pos.line}:{x.pos.column}-{x.endPos.line}:{x.endPos.column}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ".lake/index/edges.tsv" .write
  let modules ← IO.FS.Handle.mk ".lake/index/modules.tsv" .write
  let owners ← IO.FS.Handle.mk ".lake/index/owners.tsv" .write
  let names := env.header.moduleNames
  let ours := names.map fun m => (Name.mkSimple "BinaryMM").isPrefixOf m
  let mut cnt : Nat := 0
  let mut spans : Nat := 0
  for i in [:names.size] do
    if ours[i]! then
      let m := names[i]!
      let data := env.header.moduleData[i]!
      modules.putStrLn s!"{i}\t{m}\t{data.constants.size}\t{data.extraConstNames.size}"
      for imp in data.imports do
        if (Name.mkSimple "BinaryMM").isPrefixOf imp.module then
          modules.putStrLn s!"{i}\t\t{imp.module}"
      for c in data.constants do
        if let some j := env.getModuleIdxFor? c.name then
          if j.toNat != i then
            owners.putStrLn s!"{c.name}\t{j.toNat}"
        cnt := cnt + 1
        let mut loc := "\t"
        if let some rg ← findDeclarationRangesCore? c.name then
          spans := spans + 1
          loc := s!"{spanText rg.range}\t{spanText rg.selectionRange}"
        let mut d := s!"{i}\t{c.name}\t{kind c}\t{loc}"
        for n in c.getUsedConstantsAsSet do
          if n != c.name then
            if let some j := env.getModuleIdxFor? n then
              if ours[j.toNat]! then
                d := d ++ "\t" ++ n.toString
        out.putStrLn d
  owners.flush
  modules.flush
  out.flush
  logInfo m!"Exported {cnt} constants with {spans} declaration ranges."

#print axioms Audit43.Binary.matrix_multiplication
