module

public import Check14.Tables

@[expose] public section

namespace Fourteen.Search

@[inline] def pureForm (x : Nat) : Bool :=
  let u := if x < 64 then x else x >>> 6
  (x < 64 || x &&& 63 == 0) && (u >>> 3 == 0 || u &&& 7 == 0 || u &&& 7 == u >>> 3)

def block (x y : Nat) (a b : Nat := 0) : Bool := Id.run do
  let mut l := []
  let mut r := []
  for z in #[x,y,a,b] do
    l := insertRow (insertRow l (z &&& 7)) ((z >>> 3) &&& 7)
    r := insertRow (insertRow r ((z >>> 6) &&& 7)) (z >>> 9)
  return l.length ≤ 1 && r.length ≤ 1

/-- Two independent equations and the residual parities of the first two gates. -/
structure Cut where
  r : Nat
  t : Nat
  u : Nat
  w : Nat
  deriving Inhabited

@[inline] def Cut.residue (g : Cut) (l : Nat) : Nat :=
  (l &&& 4095) ^^^ (if l.testBit 12 then g.u else 0)
    ^^^ (if l.testBit 13 then g.w else 0)

@[inline] def Cut.accepts (h : Tables) (g : Cut) (l : Nat) : Bool :=
  h.third g.r g.t (g.residue l)

def common (h : Tables) (x y l : Nat) : Bool :=
  h.second x l != 0 && h.second y l != 0 && h.second (x ^^^ y) l != 0

def shifted (h : Tables) (x y l : Nat) : Bool :=
  h.second x (l ^^^ y) != 0 && h.second y (l ^^^ x) != 0 &&
    h.second (x ^^^ y) (l ^^^ x) != 0

/-- Filter the 14-bit input masks by all full two-cuts. Return none if
there is a possible third plane, or if a consistency check fails. -/
def thirdPlanes (h : Tables) (x y a b k : Nat) : Option Nat := Id.run do
  let c := a ^^^ b
  let mut cuts := #[]
  for r in #[x,y,x ^^^ y] do
    for u in #[0,if r == x then y else x] do
      let l := a ^^^ (k*u)
      let m := b ^^^ (k*u)
      for t in #[l,m,c] do
        let status := h.second r t
        if status == 0 then return none
        if status == 2 then continue
        for w in #[0,if t == l then c else l] do
          cuts := cuts.push (Cut.mk r t u w)
  if cuts.isEmpty then return none
  let mut vs := #[]
  let mut count := 0
  for f in [1:16384] do
    if cuts.all (fun g => Cut.accepts h g f) then vs := vs.push f
  for m in vs do for n in vs do
    if plane m n && vs.contains (m ^^^ n) then
      count := count+1
      if m >= 4096 then return none
      if #[m,n,m ^^^ n].all (fun f => !pureForm f && common h x y f &&
          (k == 1 || common h a b f)) then return none
  return some count

def prefixes (h : Tables) : Option (Array Nat) := Id.run do
  let mut starts := 0
  let mut repeated := 0
  let mut pairs := #[0,0]
  let mut excluded := #[0,0]
  let mut tested := #[0,0]
  for i in [1:h.two.reps.size] do
    let eqs := h.two.reps[i]!
    let x := eqs[0]!
    let y := eqs[1]!
    if pureForm x || pureForm y || pureForm (x ^^^ y) then continue
    starts := starts+1
    let cand := (Array.range 4096).filter (common h x y)
    if block x y then
      repeated := repeated+1
      for l in cand do
        if !block x y l && (!pureForm l || shifted h x y l) then return none
    for a in cand do for b in cand do
      let c := a ^^^ b
      if b >= a || pureForm c || !common h x y c then continue
      for k in [:2] do
        if k == 0 && (b <= c || pureForm a || pureForm b) then continue
        if k == 1 && (!shifted h x y a || !shifted h x y b) then continue
        pairs := pairs.modify k (· + 1)
        if block x y a b then
          excluded := excluded.modify k (· + 1)
        else
          match thirdPlanes h x y a b k with
          | none => return none
          | some n => tested := tested.modify k (· + n)
  return some (#[starts,repeated] ++ pairs ++ excluded ++ tested)

def report (d : Nat) : Option (Array Nat) := do
  let h ← tables d
  let counts ← prefixes h
  return diagnostic h ++ counts

end Fourteen.Search
