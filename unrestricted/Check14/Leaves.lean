module
public import Check14.Parents
@[expose] public section
namespace Fourteen.Search

abbrev Job := List Nat × Nat

def equations (r : Array Nat) := [r[0]!,r[1]!,r[2]!]

def fourths (s : Slice) : List Nat :=
  ((List.range s.loses.size).filter (fun i => i != 0 && !s.loses[i]!)).map s.lift

def choices (b : List Nat) (s : Slice) : Nat × Nat :=
  proposedPlane b (((List.range s.loses.size).filter (fun i => s.loses[i]!)).map s.lift)

/-- Each parity outside the proposed plane is equivalent to an explicit
fourth cut on the common zero locus of the three original forms. -/
def extraOK (b : List Nat) (s : Slice) : Bool :=
  let pq := choices b s
  let ys := fourths s
  !ys.isEmpty && (List.range 4096).all fun t =>
    spanned (pq.1::pq.2::b) t || ys.any fun y => spanned b (t ^^^ y)

def pairJobs (h : Tables) (i : Nat) : List Job :=
  let r := h.two.reps[i]!
  if i == 0 || h.second r[0]! r[1]! == 2 then [] else [([r[0]!,r[1]!],10)]

def tripleJobs (h : Tables) (i : Nat) : List Job :=
  if i == 0 || h.passThree[i]! then [] else
    let b := equations h.three.reps[i]!
    let s := slice b.toArray
    if s.forms.size == 256 then (fourths s).map fun t => (b ++ [t],9)
    else [(b,10)]

def jobs (h : Tables) : List Job :=
  (List.range h.two.reps.size).flatMap (pairJobs h) ++
    (List.range h.three.reps.size).flatMap (tripleJobs h)

def parents3 (h : Tables) : Bool :=
  (List.range h.three.reps.size).all fun i =>
    if i == 0 || h.passThree[i]! then true else
      let b := equations h.three.reps[i]!
      let s := slice b.toArray
      if s.forms.size == 256 then extraOK b s else true

def leafTest (j : Job) : Bool :=
  let s := slice j.1.toArray
  s.forms.size == (1 <<< (j.2-1)) && !oneExtra s

def leavesOK (h : Tables) : Bool :=
  let js := jobs h
  js.length == 11028 && js.all leafTest

end Fourteen.Search
