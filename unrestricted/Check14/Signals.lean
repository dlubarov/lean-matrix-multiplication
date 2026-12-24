module
public import Check14.Rows
@[expose] public section
namespace Fourteen.Search

abbrev Tone := Nat × Bool

def switches := [false,true]

def TwoPairs.small (d : TwoPairs) : Bool :=
  d.l < 4096 && d.m < 4096 && d.u < 4096 && d.v < 4096

@[inline] def TwoPairs.tone (d : TwoPairs) (a b i j : Bool) : Tone :=
  let t := (d.l &&& d.m) ^^^ (d.u &&& d.v)
  (t ^^^ (if a then d.l else 0) ^^^ (if b then d.m else 0) ^^^
    (if i then d.u else 0) ^^^ (if j then d.v else 0), (a && b) != (i && j))

def tones (d : TwoPairs) : List Tone :=
  switches.flatMap fun a => switches.flatMap fun b =>
    switches.flatMap fun i => switches.map fun j => d.tone a b i j
end Fourteen.Search
