import Binary425Exact.Restricted

/-! Print each checked list as its length followed by its product pairs. -/

def main : IO Unit := do
  for pairs in [Restricted425.ninety, Restricted425.ninetyTwo] do
    IO.println pairs.length
    for (a,b) in pairs do
      IO.println s!"{a} {b}"
