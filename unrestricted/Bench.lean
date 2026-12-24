module

public import Check14.Prefix

@[expose] public section

open Fourteen.Search
def main : IO Unit := do
  IO.println "computing orbit and restriction tables"
  match report 2 with
  | none => throw (IO.userError "a check failed")
  | some counts => IO.println counts
