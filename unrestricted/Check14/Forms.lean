module
public import Check14.Signals
public import Check14.Leaves
@[expose] public section
namespace Fourteen.Search

/-- The checker can use any selection of entries and any linear
parametrization satisfying the supplied equations. -/
abbrev Cell := Fin 3 × Fin 3
structure Chart where
  xs : Array Nat
  cells : List Cell
  deriving Inhabited

def liftBit (r i v : Nat) : Nat := if r.testBit i then v else 0

def Chart.pull (d : Chart) (r : Nat) : Nat :=
  let q (i : Nat) := liftBit r i d.xs[i]!
  (q 0 ^^^ q 1 ^^^ q 2) ^^^ (q 3 ^^^ q 4 ^^^ q 5) ^^^
    (q 6 ^^^ q 7 ^^^ q 8) ^^^ (q 9 ^^^ q 10 ^^^ q 11)

def Chart.line (d : Chart) (e : Cell) : Rows :=
  plusRows (productRows d.xs[e.1.val]! d.xs[e.2.val+6]!)
    (productRows d.xs[e.1.val+3]! d.xs[e.2.val+9]!)

def pickRows (r : List Rows) (c : Nat) : Rows := fun i =>
  match r with
  | [] => 0
  | a::as => (if c.testBit 0 then a i else 0) ^^^ pickRows as (c/2) i

def Chart.rows (d : Chart) := pickRows (d.cells.map d.line)

def chartHint (b : List Nat) : Chart := Id.run do
  let v := basisOf b.toArray
  let s := slice b.toArray
  let xs := (Array.range 12).map fun i => Id.run do
    let w := reduce v (1 <<< i)
    let mut t := 0
    for k in [:s.free.size] do
      if s.free[k]! &&& w != 0 then t := t ||| (1 <<< k)
    return t
  let n := s.free.size
  let mut bs := []
  let mut cells := #[]
  for i in List.finRange 3 do for j in List.finRange 3 do
    let w := wedge n xs[i.val]! xs[j.val+6]! ^^^ wedge n xs[i.val+3]! xs[j.val+9]!
    if reduce bs w != 0 then
      bs := insertRow bs w
      cells := cells.push (i,j)
  return ⟨xs,cells.toList⟩

structure Hints where
  p : Basis
  pairs : Array (Option TwoPairs)
  deriving Inhabited

def getHints (b : List Nat) : Hints :=
  let s := slice b.toArray
  ⟨s.ordinary,s.pairs.map fun a =>
    if a.size == 4 then some ⟨a[0]!,a[1]!,a[2]!,a[3]!⟩ else none⟩

def Hints.atC (h : Hints) (c : Nat) : Option TwoPairs := h.pairs[c]?.join

def Hints.check (h : Hints) (c : Nat) (r : Rows) : Bool :=
  if c == 0 then true else
  if spanned h.p c then rankTest r 0 else
    match h.atC c with
    | none => rankTest r 4
    | some d => rankTest r 2 && d.small && sameRows r d.total

def rankChecks (j : Job) (d : Chart) (h : Hints) (n : Nat) : Bool :=
  let rs := d.rows
  j.2 ≤ n+1 && j.1.all (fun x => d.pull x == 0) &&
    h.p.length < n && (points h.p).all (· < 2^n) &&
    (List.range (2^n)).all fun c => h.check c (rs c)
end Fourteen.Search
