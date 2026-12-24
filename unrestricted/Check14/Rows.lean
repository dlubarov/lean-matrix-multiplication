module
public import Check14.Space
@[expose] public section
namespace Fourteen.Search

abbrev Rows := Fin 12 → Nat

def productRows (a b : Nat) : Rows := fun i =>
  (if a.testBit i.val then b else 0) ^^^ (if b.testBit i.val then a else 0)

def plusRows (a b : Rows) : Rows := fun i => a i ^^^ b i

def rankTest (r : Rows) (threshold : Nat) : Bool :=
  let a := Array.ofFn r
  a.all (· < 4096) && threshold < (basisOf a).length

def sameRows (r s : Rows) : Bool :=
  (List.finRange 12).all (fun i => r i == s i)

structure TwoPairs where
  l : Nat
  m : Nat
  u : Nat
  v : Nat
  deriving Inhabited

def TwoPairs.total (d : TwoPairs) : Rows :=
  plusRows (productRows d.l d.m) (productRows d.u d.v)
end Fourteen.Search
