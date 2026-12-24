module

public import Check14.Slice
public import Check14.Orbits

@[expose] public section

namespace Fourteen.Search
structure Tables where
  two : Orbit
  three : Orbit
  passTwo : Array Nat
  passThree : Array Bool
  -- Number of full three-cuts, number of sparse cases and fourth cuts tested.
  full : Nat
  sparse : Nat
  fourth : Nat
  deriving Inhabited

abbrev Trio := Nat × Nat × Nat

@[inline] def lhs3 (t : Trio) : Trio := (t.1%64,t.2.1%64,t.2.2%64)
@[inline] def rhs3 (t : Trio) : Trio := (t.1/64,t.2.1/64,t.2.2/64)

/-- Read the three two-slot rows on a single side of the input. -/
@[inline] def sideId (o : Orbit) (t : Trio) : Nat :=
  let col := fun (j : Nat) =>
    let extract := fun (a : Nat) => (a >>> j) &&& 9
    extract t.1 ||| (extract t.2.1 <<< 1) ||| (extract t.2.2 <<< 2)
  o.rows[((col 0 <<< 12) ||| (col 1 <<< 6) ||| col 2)]!

@[inline] def id3 (o : Orbit) (i j : Nat) := o.labels[i*o.count+j]!

@[inline] def keep (t : Tables) (i j : Nat) : Bool :=
  let l := id3 t.three i j
  l == 0 || t.passThree[l]!

/-- Test dependence on the first two forms directly. An unknown orbit
is conservatively retained by the next test. -/
@[inline] def Tables.third (t : Tables) (a b c : Nat) : Bool :=
  if c == 0 || c == a || c == b || c == a ^^^ b then false
  else keep t (sideId t.three (lhs3 (a,b,c))) (sideId t.three (rhs3 (a,b,c)))

@[inline] def Tables.second (t : Tables) (a b : Nat) : Nat :=
  t.passTwo[t.two.lookup a b 0]!

def buildTables (two three : Orbit) : Option Tables := Id.run do
  let mut passThree := #[false]
  let mut sparse := 0
  let mut full := 0
  let mut fourth := 0
  for i in [1:three.reps.size] do
    let r := three.reps[i]!
    let s := slice r
    if s.free.size != 9 then return none
    if s.forms.size == 512 then
      full := full+1
      let good := oneExtra s
      if good && s.ordinary.length != 9 then return none
      passThree := passThree.push good
    else if s.forms.size == 256 && s.ordinary.length ≤ 1 then
      sparse := sparse+1
      for l in [1:s.loses.size] do
        if s.loses[l]! then continue
        fourth := fourth+1
        let f := slice (r.push (s.lift l))
        if f.forms.size != 256 || oneExtra f then return none
      passThree := passThree.push false
    else
      passThree := passThree.push true
  let mut passTwo := #[0]
  for i in [1:two.reps.size] do
    let r := two.reps[i]!
    let s := slice r
    if s.free.size != 10 then return none
    if s.forms.size < 512 then
      passTwo := passTwo.push 2
      continue
    if oneExtra s then return none
    let mut all := true
    let mut outside := false
    let mut valid := #[false]
    for a in [1:s.loses.size] do
      let ok := passThree[three.lookup r[0]! r[1]! (s.lift a)]!
      valid := valid.push ok
      if s.loses[a]! then
        if !ok then all := false
      else if ok then outside := true
    if s.ordinary.isEmpty && outside then
      outside := false
      for a in [1:s.loses.size] do
        if !valid[a]! then continue
        for b in [1:a] do
          if valid[b]! && valid[a ^^^ b]! then outside := true
    passTwo := passTwo.push (if all && (s.ordinary.length >= 2 || outside) then 1 else 0)
  return some ⟨two,three,passTwo,passThree,full,sparse,fourth⟩

def tables (d : Nat) := buildTables (orbits d) (orbits (d+1))
def diagnostic (t : Tables) : Array Nat :=
  #[t.two.reps.size-1,t.three.reps.size-1,t.full,t.sparse,t.fourth,
    (t.passThree.filter id).size,(t.passTwo.filter (· == 1)).size,
    (t.passTwo.filter (· == 2)).size]

end Fourteen.Search
