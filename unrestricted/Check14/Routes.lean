module
public import Check14.Conditions
@[expose] public section
namespace Fourteen.Search

/-- Three elementary row changes, two inner changes and transposition.
Transposition conjugates row operations to column operations. -/
@[inline] def moveMask (k z : Nat) : Nat :=
  if k == 0 then z ^^^ ((z &&& 9) <<< 1)
  else if k == 1 then z ^^^ ((z &&& 18) <<< 1)
  else if k == 2 then z ^^^ ((z &&& 36) >>> 2)
  else if k == 3 then z ^^^ ((z &&& 7) <<< 3) ^^^ ((z &&& 3584) >>> 3)
  else if k == 4 then z ^^^ ((z &&& 56) >>> 3) ^^^ ((z &&& 448) <<< 3)
  else ((z &&& 63) <<< 6) ||| (z >>> 6)

/-- The last two steps change basis in the factor plane. -/
@[inline] def step (k x y : Nat) : Nat × Nat :=
  if k == 6 then (y,x) else if k == 7 then (x,x ^^^ y) else (moveMask k x, moveMask k y)

@[inline] def idx (x y : Nat) := x * 4096 + y
abbrev Reps := Array (Array Nat)

def routes (reps : Reps) : Array Nat := Id.run do
  let mut q := #[]
  let mut table := Array.replicate (4096*4096) 0
  for i in [1:reps.size] do
    let row := reps[i]!
    let atI := idx row[0]! row[1]!
    q := q.push atI
    table := table.set! atI i
  for i in [:4096*4096] do
    if i >= q.size then break
    let r := q[i]!
    let x := r >>> 12
    let y := r &&& 4095
    let depth := (table[r]! / 128 + 1) * 128
    for k in [:8] do
      let (a,b) := step k x y
      let t := idx a b
      if table[t]! == 0 then
        table := table.set! t (depth+k)
        q := q.push t
  return table

/-- No trust in the breadth-first search is needed. Each entry must
point directly to a representative or to a strictly smaller entry. -/
def routeOK (reps : Reps) (p : Array Nat) (x y : Nat) : Bool :=
  let d := p[idx x y]!
  if d == 0 then !startOK x y
  else if d < 128 then
    d < reps.size && reps[d]![0]! == x && reps[d]![1]! == y
  else
    let (a,b) := step (d%128) x y
    a < 4096 && b < 4096 && 0 < p[idx a b]! && p[idx a b]! < d

def routed (reps : Reps) (p : Array Nat) : Bool :=
  let masks := List.range 4096
  masks.all (fun x => masks.all (routeOK reps p x))

def coverCheck (reps : Reps) : Bool := routed reps (routes reps)

/-- In addition to coverage, check that every rejected two-cut uses
a route to a rejected representative, or has dependent equations. -/
def pairRoute (h : Tables) (p : Array Nat) (x y : Nat) : Bool :=
  if x == 0 || y == 0 || x == y  then true
  else
    let d := p[idx x y]!
    if d < 128 then d != 0
    else
      let (a,b) := step (d%128) x y
      a != 0 && b != 0 && a != b && h.second a b == h.second x y

def allPairs (h : Tables) (p : Array Nat) : Bool :=
  let masks := List.range 4096
  masks.all fun x => masks.all (pairRoute h p x)

def exceptional (h : Tables) (x : Nat) :=
  (List.range 4096).filter fun t => h.second x t == 2

def contained (x y z t : Nat) : Bool :=
  [0,x,y,y ^^^ x,z,z ^^^ x,y ^^^ z,y ^^^ z ^^^ x].contains t

def thin (h : Tables) (x : Nat) : Bool :=
  if pureForm x then true else
    let ls := exceptional h x
    let y := ls.headD 0
    let z := (ls.find? (fun t => !contained x y 0 t)).getD 0
    ls.all (contained x y z) &&
      [1,2,4,8].any (fun t => t != x && h.second x t != 2)

def thinAll (h : Tables) := (List.range 4096).all (thin h)
end Fourteen.Search
