module
public import Check14.Triples
@[expose] public section
namespace Fourteen.Search

def spanned (b : List Nat) (z : Nat) : Bool :=
  reduce (basisOf b.toArray) z == 0

def proposedPlane (b : List Nat) (ls : List Nat) : Nat × Nat :=
  let p := (ls.find? fun t => !spanned b t).getD 0
  let q := (ls.find? fun t => !spanned (p::b) t).getD 0
  (p,q)

def pairTest (h : Tables) (x y : Nat) : Bool :=
  let keep := h.third x y
  let ls := (List.range 4096).filter keep
  let pq := proposedPlane [x,y] ls
  (ls.all (spanned [pq.1,pq.2,x,y])) ||
    (ls.all fun t => ls.all fun u => !keep (t ^^^ u)) ||
    (((x == 160 && y == 2308) || (x == 2306 && y == 160)) && !keep 1028)

def allParents (h : Tables) : Bool :=
  (List.range h.two.reps.size).all fun i =>
    if i == 0 then true else
      let r := h.two.reps[i]!
      let x := r[0]!
      let y := r[1]!
      if h.second x y == 0 then x < 4096 && y < 4096 && pairTest h x y else true

end Fourteen.Search
