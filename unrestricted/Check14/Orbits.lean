module

public import Check14.Space

@[expose] public section

namespace Fourteen.Search
/-! Orbit table for two and three linear constraints, also used for the first gate.
For a pair of equation lists, store the spans of the triples of coefficient
vectors. Traverse all orbits of the two remaining changes of basis and swap. -/

structure Orbit where
  d : Nat
  rows : Array Nat
  count : Nat
  labels : Array Nat
  reps : Array (Array Nat)
  deriving Inhabited

@[inline] def Orbit.lookup (o : Orbit) (x y z : Nat) : Nat :=
  let d := o.d
  let col := fun (j : Nat) =>
    let extract := fun (a : Nat) =>
      ((a >>> j) &&& 1) ||| (((a >>> (j+3)) &&& 1) <<< d)
    (extract x) ||| ((extract y) <<< 1) ||| ((extract z) <<< 2)
  let side := fun j =>
    o.rows[((col j <<< (4*d)) ||| (col (j+1) <<< (2*d)) ||| col (j+2))]!
  o.labels[side 0 * o.count + side 6]!

def key (x y z : Nat) : Nat :=
  (1 <<< x) ||| (1 <<< y) ||| (1 <<< z) ||| (1 <<< (x ^^^ y)) |||
    (1 <<< (x ^^^ z)) ||| (1 <<< (y ^^^ z)) ||| (1 <<< (x ^^^ y ^^^ z)) ||| 1

def move (d : Nat) (rows : Array Nat) (ls : Array (Array Nat))
    (i j : Nat) (inner : Bool) : Array Nat :=
  let trans := fun x : Nat =>
    if inner then x ^^^ (((x >>> (d*i)) &&& ((1 <<< d)-1)) <<< (d*j))
    else x ^^^ (((x >>> i) &&& (1 ||| (1 <<< d))) <<< j)
  ls.map fun t =>
    rows[((trans t[0]! <<< (4*d)) ||| (trans t[1]! <<< (2*d)) ||| trans t[2]!)]!

def representative (d : Nat) (a b : Array Nat) : Array Nat := Id.run do
  let mut out := #[]
  for t in [:d] do
    let mut v := 0
    for j in [:12] do
      let r := (if j < 6 then a else b)[j%3]!
      v := v ||| (((r >>> (d*((j/3)%2)+t)) &&& 1) <<< j)
    out := out.push v
  return out

def orbits (d : Nat) : Orbit := Id.run do
  let n := 1 <<< (2*d)
  let mut names : Std.HashMap Nat Nat := {}
  let mut ls := #[]
  let mut rows := #[]
  for x in [:n] do for y in [:n] do for z in [:n] do
    let k := key x y z
    let idx := names.getD k ls.size
    if idx == ls.size then
      names := names.insert k idx
      ls := ls.push #[x,y,z]
    rows := rows.push idx
  let count := ls.size
  let mut moves := #[]
  for i in [:d] do for j in [:d] do
    if i != j then
      let perm := move d rows ls i j false
      moves := moves.push (perm,perm)
  for i in [:2] do
    moves := moves.push (move d rows ls i (1-i) true, move d rows ls (1-i) i true)
  -- Slot 0 denotes dependent equations. Assign it only after the traversal.
  let mut labels := Array.replicate (count*count) 0
  let mut reps : Array (Array Nat) := #[#[]]
  for k in [:count*count] do
    if labels[k]! != 0 then continue
    let eqs := representative d ls[k/count]! ls[k%count]!
    let mut id := count*count+1
    if (basisOf eqs).length == d then
      id := reps.size
      reps := reps.push eqs
    labels := labels.set! k id
    let mut q := #[k]
    for i in [:count*count] do
      if i >= q.size then break
      let a := q[i]! / count
      let b := q[i]! % count
      let l := b*count+a
      if labels[l]! == 0 then
        labels := labels.set! l id
        q := q.push l
      for g in moves do
        let t := g.1[a]! * count + g.2[b]!
        if labels[t]! == 0 then
          labels := labels.set! t id
          q := q.push t
  return ⟨d,rows,count,labels.map (fun v => if v >= reps.size then 0 else v),reps⟩

end Fourteen.Search
