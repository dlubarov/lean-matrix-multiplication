import Binary425Exact.Products
import Binary425Exact.Separators

/-! Print shape, two multiplier masks and two product masks for each case. -/

def main : IO Unit := do
  for z in Separators425.residual do
    for (a,b) in Products425.products z do
      IO.println s!"{z.1} {z.2.1} {z.2.2} {a} {b}"
