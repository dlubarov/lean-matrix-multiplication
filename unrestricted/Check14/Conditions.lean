module
public import Check14.Prefix
@[expose] public section

/-! A second formulation of the last enumeration, as bounded universal
quantification. It gives statements about individual masks rather than
relying on a comparison of totals. -/
namespace Fourteen.Search

def startOK (x y : Nat) : Bool :=
  !(pureForm x || pureForm y || pureForm (x ^^^ y))

/-- In representative coordinates the block, if present, uses the
last row and last column, the bit positions 2, 5, 8 and 11. -/
def inside (z : Nat) : Bool := z &&& 1755 == 0

def repeatOK (h : Tables) (x y l : Nat) : Bool :=
  !inside l && (!pureForm l || shifted h x y l)

def secondOK (h : Tables) (x y a b k : Nat) : Bool :=
  let c := a ^^^ b
  b < a && !pureForm c && common h x y c && !(inside x && inside y && inside a && inside b) &&
    (if k == 0 then c < b && !pureForm a && !pureForm b
     else shifted h x y a && shifted h x y b)

/-- For a first and second gate, try every factor and both possible
values at each step. Only full two-cuts impose a third-gate condition. -/
def obligations (h : Tables) (x y a b k : Nat) : List Cut :=
  [x,y,x ^^^ y].flatMap fun r =>
    [0,if r == x then y else x].flatMap fun u =>
      let l := a ^^^ (k*u)
      let m := b ^^^ (k*u)
      let c := a ^^^ b
      [l,m,c].flatMap fun t =>
        if h.second r t == 2 then [] else
        [⟨r,t,u,0⟩, ⟨r,t,u,if t == l then c else l⟩]

def passes (h : Tables) (cuts : List Cut) (z : Nat) : Bool :=
  z != 0 && cuts.all (fun g => g.accepts h z)

def compatibleThird (h : Tables) (x y a b k m n : Nat) : Bool :=
  plane m n && (m >= 4096 || [m,n,m ^^^ n].all (fun f =>
    !pureForm f && common h x y f && (k == 1 || common h a b f)))

def rejectsThird (h : Tables) (x y a b k : Nat) : Bool :=
  let cuts := obligations h x y a b k
  let live := (List.range 16384).filter (passes h cuts)
  live.all fun m => live.all fun n =>
    !(compatibleThird h x y a b k m n && live.contains (m ^^^ n))

def rejectsFirst (h : Tables) (x y : Nat) : Bool :=
  let live := (List.range 4096).filter (common h x y)
  (!(inside x && inside y) || live.all (fun l => !repeatOK h x y l)) &&
    live.all fun a => live.all fun b => [0,1].all fun k =>
      !secondOK h x y a b k || rejectsThird h x y a b k

def rejects (h : Tables) : Bool :=
  (List.range h.two.reps.size).all fun i =>
    if i == 0 then true else
    let eqs := h.two.reps[i]!
    let x := eqs[0]!
    let y := eqs[1]!
    !startOK x y || rejectsFirst h x y

end Fourteen.Search
