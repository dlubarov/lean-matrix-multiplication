module

public import Check14.Space

@[expose] public section

namespace Fourteen.Search

/-- Pack the square-free coefficients of a product into the lower triangle. -/
def wedge (n a b : Nat) : Nat := Id.run do
  let mut w := 0
  let mut offset := 0
  for i in [1:n] do
    let u := if (a >>> i) &&& 1 == 1 then b else 0
    let v := if (b >>> i) &&& 1 == 1 then a else 0
    w := w ||| (((u ^^^ v) &&& ((1 <<< i)-1)) <<< offset)
    offset := offset+i
  return w

@[inline] def tri (i : Nat) := i*(i-1)/2

/-- Select two paired rows of the alternating matrix. Subtracting their
wedge leaves an alternating matrix of rank two less. -/
def pairRows (n w : Nat) : Nat × Nat := Id.run do
  let mut i := n-1
  for _ in [:n] do
    if w >>> (tri i) != 0 then break
    i := i-1
  let a := w >>> (tri i)
  let j := a.log2
  let mut b := (w >>> (tri j)) &&& ((1 <<< j)-1)
  for k in [j+1:i+1] do
    b := b ||| (((w >>> (tri k+j)) &&& 1) <<< k)
  return (a,b)

structure Slice where
  /-- A basis of the original dual modulo the equations. -/
  free : Array Nat
  /-- Packed quadratic classes of the independent target combinations. -/
  forms : Array Nat
  /-- Basis of the span of rank-two labels, indexed by the compact labels. -/
  ordinary : Basis
  /-- Factors whose removal loses an output. -/
  loses : Array Bool
  /-- Rank-four labels and the two pairs giving each of their polars. -/
  four : Array Nat
  pairs : Array (Array Nat)
  deriving Inhabited

def Slice.lift (s : Slice) (a : Nat) : Nat := Id.run do
  let mut u := 0
  for i in [:s.free.size] do
    if a >>> i &&& 1 == 1 then u := u ||| s.free[i]!
  return u

def slice (eqs : Array Nat) : Slice := Id.run do
  let b := basisOf eqs
  let free := (Array.range 12).filterMap fun i =>
    if b.any (fun r => r.log2 == i) then none else some (1 <<< i)
  let n := free.size
  let mut xs := #[]
  for i in [:12] do
    let v := reduce b (1 <<< i)
    let mut x := 0
    for k in [:n] do
      if free[k]! &&& v != 0 then x := x ||| (1 <<< k)
    xs := xs.push x
  let mut basis := []
  let mut forms := #[0]
  for i in [:3] do for j in [:3] do
    let w := wedge n xs[i]! xs[j+6]! ^^^ wedge n xs[i+3]! xs[j+9]!
    if reduce basis w != 0 then
      basis := insertRow basis w
      let m := forms.size
      for k in [:m] do forms := forms.push (forms[k]! ^^^ w)
  let mut ordinary := []
  let mut loses := Array.replicate (1 <<< n) false
  let mut four := #[]
  let mut pairs := Array.replicate forms.size #[]
  for c in [1:forms.size] do
    let w := forms[c]!
    let (l,m) := pairRows n w
    let w' := w ^^^ wedge n l m
    if w' == 0 then
      ordinary := insertRow ordinary c
      for a in #[l,m,l ^^^ m] do loses := loses.set! a true
    else
      let (u,v) := pairRows n w'
      if w' == wedge n u v then
        four := four.push c
        pairs := pairs.set! c #[l,m,u,v]
  return ⟨free, forms, ordinary, loses, four, pairs⟩

/-- Sixteen frequencies of the canonical rank-four quadratic, ordered by the
coordinates of its two pairs. The extra translation removes their diagonal. -/
def spectrum (p : Array Nat) : Array Nat :=
  if p.size != 4 then #[] else
    let t := (p[0]! &&& p[1]!) ^^^ (p[2]! &&& p[3]!)
    (points p.toList).map (· ^^^ t)

@[inline] def neg (i : Nat) : Bool :=
  ((i &&& 3) == 3) != ((i &&& 12) == 12)

def matching (s : Slice) (a b : Nat) : Array Nat :=
  s.four.filter fun c =>
    reduce s.ordinary c != 0 && !s.pairs[c ^^^ a]!.isEmpty &&
    !s.pairs[c ^^^ b]!.isEmpty && !s.pairs[c ^^^ a ^^^ b]!.isEmpty

/-- For a fixed pair of quadratic parts, group all admissible labels
by the two linear parts of the inputs of the first escaping gate. -/
def compatible (s : Slice) (spec : Array (Array Nat)) (a b : Nat) : Bool := Id.run do
  let cs := matching s a b
  let dim := s.forms.size.log2
  if (cs.foldl insertRow s.ordinary).length < dim then return false
  let mut keys : Std.HashMap Nat Basis := {}
  for c in cs do
    let u := spec[c]!
    let v := spec[c ^^^ a]!
    let x := spec[c ^^^ b]!
    let y := spec[c ^^^ a ^^^ b]!
    let mut signs := Array.replicate s.loses.size 0
    for j in [:16] do signs := signs.set! y[j]! (if neg j then 2 else 1)
    -- With both quadratic parts zero, translating all four frequencies
    -- by the same direction preserves the parity of the four signs.
    let linear := a == 0 && b == 0
    for i in [:(if linear then 1 else 16)] do
      for j in [:16] do
        for k in [:16] do
          if linear && !plane j k then continue
          let parity := neg i != neg j
          let sign := if parity != neg k then 1 else 2
          if signs[u[i]! ^^^ v[j]! ^^^ x[k]!]! != sign then continue
          let l := u[i]! ^^^ v[j]!
          let r := u[i]! ^^^ x[k]!
          let mut key := (l <<< 10) ||| r
          if linear then
            let m := max l (max r (l ^^^ r))
            key := (m <<< 10) ||| (min l (min r (l ^^^ r)))
          let h := insertRow (keys.getD key s.ordinary) c
          if h.length == dim then return true
          keys := keys.insert key h
  return false

def oneExtra (s : Slice) : Bool := Id.run do
  if s.ordinary.length == s.forms.size.log2 then return true
  let p := points s.ordinary
  let spec := s.pairs.map spectrum
  for a in p do for b in p do
    if (b == 0 || plane a b) && compatible s spec a b then return true
  return false

end Fourteen.Search
