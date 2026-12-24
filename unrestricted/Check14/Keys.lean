module
public import Check14.Forms
@[expose] public section
namespace Fourteen.Search

abbrev SignalTable := Array (List Tone)
abbrev Bucket := Std.HashMap Nat Basis

def signals (h : Hints) (n : Nat) : SignalTable :=
  (Array.range (2^n)).map fun c => ((h.atC c).map tones).getD []

@[inline] def signalAt (s : SignalTable) (c : Nat) := s[c]?.getD []

@[inline] def idKey (l r : Nat) := (l <<< 12) ||| r

def firstKeys (d : TwoPairs) : List Nat :=
  let t := (d.l &&& d.m) ^^^ (d.u &&& d.v)
  let xs := (tones d).map (fun x => t ^^^ x.1)
  xs.flatMap fun x => xs.filterMap fun y =>
    if x != 0 && y != 0 && x != y then some (idKey x y) else none

@[inline] def bitIndex (l : Nat) (b : Bool) := 2*l + b.toNat

def marks (ys : List Tone) : Array Bool := Id.run do
  let mut m := Array.replicate 8192 false
  for y in ys do
    let j := bitIndex y.1 y.2
    if h : j < m.size then m := m.set j true
  return m

def signedKeys (s : SignalTable) (a b c : Nat) : List Nat :=
  let ys := signalAt s (c ^^^ a ^^^ b)
  let m := marks ys
  let ok := ys.all fun y => m[bitIndex y.1 y.2]?.getD false
  (signalAt s c).flatMap fun i =>
    (signalAt s (c ^^^ a)).flatMap fun j =>
      (signalAt s (c ^^^ b)).filterMap fun k =>
        let l := i.1 ^^^ j.1
        let sign := !((i.2 != j.2) != k.2)
        if !ok || m[bitIndex (l ^^^ k.1) sign]?.getD false then
          some (idKey l (i.1 ^^^ k.1))
        else none

def groups (p : Basis) (keys : Nat → List Nat) (cs : List Nat) : Bucket :=
  cs.foldl (fun m c =>
    (keys c).foldl (fun m k => m.insert k (insertRow (m.getD k p) c)) m) ∅

def shortGroups (n : Nat) (p : Basis) (keys : Nat → List Nat) (cs : List Nat) : Bool :=
  (groups p keys cs).toList.all fun e => e.2.length < n

def coarse (h : Hints) (c : Nat) := ((h.atC c).map firstKeys).getD []

def matchingKeys (n : Nat) (h : Hints) (s : SignalTable) (cs : List Nat) (a b : Nat) : Bool :=
  let ls := cs.filter fun c => !(signalAt s (c ^^^ a)).isEmpty &&
    !(signalAt s (c ^^^ b)).isEmpty && !(signalAt s (c ^^^ a ^^^ b)).isEmpty
  (ls.foldl insertRow h.p).length < n ||
    (a == 0 && b == 0 && shortGroups n h.p (coarse h) ls) ||
    shortGroups n h.p (signedKeys s a b) ls

def keyChecks (n : Nat) (h : Hints) : Bool :=
  let s := signals h n
  let cs := (List.range (2^n)).filter fun c => !(signalAt s c).isEmpty && !spanned h.p c
  let ps := (points h.p).toList
  ps.all fun a => ps.all (matchingKeys n h s cs a)

/-- Independently certify a single proposed obstruction. -/
def certify (j : Job) : Bool :=
  let n := j.2-1
  let h := getHints j.1
  rankChecks j (chartHint j.1) h n && keyChecks n h
end Fourteen.Search
