module
public import Check14.Routes
@[expose] public section
namespace Fourteen.Search

@[inline] def fits3 (t : Trio) (n : Nat) : Bool :=
  t.1 < n && t.2.1 < n && t.2.2 < n

@[inline] def fuse (u v : Trio) : Trio :=
  (u.1+64*v.1,u.2.1+64*v.2.1,u.2.2+64*v.2.2)

@[inline] def fromRow (r : Array Nat) : Trio := (r[0]!,r[1]!,r[2]!)
@[inline] def unpack (n : Nat) : Trio := (n/4096,n/64%64,n%64)
@[inline] def place3 (t : Trio) := t.1*4096+t.2.1*64+t.2.2

@[inline] def simultaneous (k : Nat) (t : Trio) : Trio :=
  (moveMask k t.1, moveMask k t.2.1, moveMask k t.2.2)

/-- Three elementary changes in the equation basis, the two inner shears
and transposition. Rows and columns are handled separately. -/
@[inline] def advance (k : Nat) (t : Trio) : Trio :=
  if k == 0 then (t.1,t.1 ^^^ t.2.1,t.2.2)
  else if k == 1 then (t.1,t.2.1,t.2.1 ^^^ t.2.2)
  else if k == 2 then (t.2.2 ^^^ t.1,t.2.1,t.2.2)
  else simultaneous k t

structure Paths where
  sides : Array Trio
  own : Array Nat
  joint : Array Nat
  deriving Inhabited

/-- Propose routes on 64^3 half-triples and on pairs of canonical
half-triples. This is only a certificate generator. -/
def paths (o : Orbit) : Paths := Id.run do
  let mut sides := Array.replicate o.count (0,0,0)
  let mut marked := Array.replicate o.count false
  let mut own := Array.replicate 262144 0
  let mut q := #[]
  for r in [1:o.reps.size] do
    let t := fromRow o.reps[r]!
    for u in #[lhs3 t, rhs3 t] do
      let a := sideId o u
      if !marked[a]! then
        sides := sides.set! a u
        marked := marked.set! a true
        let n := place3 u
        q := q.push n
        own := own.set! n 1
  for n in [:262144] do
    let u := unpack n
    let a := sideId o u
    if !marked[a]! then
      sides := sides.set! a u
      marked := marked.set! a true
      q := q.push n
      own := own.set! n 1
  for i in [:262144] do
    if i >= q.size then break
    let n := q[i]!
    let u := unpack n
    let d := (own[n]!/3+1)*3
    for k in [:3] do
      let v := place3 (simultaneous k u)
      if own[v]! == 0 then
        own := own.set! v (d+k)
        q := q.push v
  let mut moves := #[]
  for k in [:5] do
    let l := sides.map fun u => sideId o (lhs3 (advance k (fuse u (0,0,0))))
    let r := sides.map fun v => sideId o (rhs3 (advance k (fuse (0,0,0) v)))
    moves := moves.push (l,r)
  let m := o.count
  let mut joint := Array.replicate (m*m) 0
  q := #[]
  for r in [1:o.reps.size] do
    let t := fromRow o.reps[r]!
    let z := sideId o (lhs3 t)*m + sideId o (rhs3 t)
    q := q.push z
    joint := joint.set! z 1
  for i in [:m*m] do
    if i >= q.size then break
    let n := q[i]!
    let a := n/m
    let b := n%m
    let d := (joint[n]!/6+1)*6
    for k in [:6] do
      let z := if k == 5 then b*m+a else moves[k]!.1[a]!*m + moves[k]!.2[b]!
      if joint[z]! == 0 then
        joint := joint.set! z (d+k)
        q := q.push z
  return ⟨sides,own,joint⟩

def sideOK (o : Orbit) (p : Paths) (u : Trio) : Bool :=
  let i := sideId o u
  let d := p.own[place3 u]!
  i < p.sides.size && fits3 p.sides[i]! 64 &&
    (if d < 3 then p.sides[i]! == u else
      let v := simultaneous (d%3) u
      fits3 v 64 && sideId o v == i && p.own[place3 v]! < d)

def sidesOK (o : Orbit) (p : Paths) : Bool :=
  let s := List.range 64
  s.all fun x => s.all fun y => s.all fun z => sideOK o p (x,y,z)

def jointOK (h : Tables) (p : Paths) (i j : Nat) : Bool :=
  if keep h i j then true else
  let o := h.three
  let t := fuse p.sides[i]! p.sides[j]!
  let d := p.joint[i*o.count+j]!
  fits3 t 4096 &&
    (if d < 6 then
      let r := id3 o i j
      r != 0 && r < o.reps.size && fromRow o.reps[r]! == t && !h.passThree[r]!
    else
      let v := advance (d%6) t
      let a := sideId o (lhs3 v)
      let b := sideId o (rhs3 v)
      fits3 v 4096 && !keep h a b && p.joint[a*o.count+b]! < d)

def jointsOK (h : Tables) (p : Paths) : Bool :=
  let s := List.range p.sides.size
  s.all fun i => s.all fun j => jointOK h p i j

def verifyPaths (h : Tables) : Bool :=
  let p := paths h.three
  sidesOK h.three p && jointsOK h p

end Fourteen.Search
