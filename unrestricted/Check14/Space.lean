module

public import Std

@[expose] public section

/-! Compact binary subspaces. Rows of a basis are ordered by decreasing pivot. -/
namespace Fourteen.Search

abbrev Basis := List Nat

def reduce : Basis → Nat → Nat
  | [], v => v
  | x::xs, v => reduce xs (min v (v ^^^ x))

def insertRow : Basis → Nat → Basis
  | [], v => if v == 0 then [] else [v]
  | x::xs, v =>
    if v == 0 then x::xs
    else if v.log2 > x.log2 then v::x::xs
    else x :: insertRow xs (min v (v ^^^ x))

def basisOf (xs : Array Nat) : Basis := xs.foldl insertRow []

def adjoin (p : Array Nat) (x : Nat) := p ++ p.map (fun v => v ^^^ x)
def points (b : Basis) : Array Nat := b.foldl adjoin #[0]

/-- Enumerate each unordered binary plane in a specified array exactly once. -/
def plane (a b : Nat) : Bool := b < a && (a ^^^ b) < b

end Fourteen.Search
