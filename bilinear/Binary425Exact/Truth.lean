import Binary425Exact.OrbitReduction

/-!
# Bit-parallel separator test

Bit number u + 32 v of a truth table corresponds to a choice of right
input. Each row has four possible pairs of left bits. Record separately
which right inputs permit a contribution of zero or one to the proposed
linear equation. Combining two tables adds the contributions modulo two.
This handles the zero multiplier without any uniqueness assumption.
-/

set_option autoImplicit false
namespace Truth425
open Catalog425 MoveBits425

abbrev Quad := Fin 4 → ℕ
abbrev Five := Fin 5 → ℕ
abbrev Case := ℕ × Pair

def allBits : ℕ := 2^1024 - 1
def neg (m : ℕ) := allBits ^^^ m
def lane (j : ℕ) := allBits / (2^(2^j) + 1) * 2^(2^j)
def lo (j : Fin 5) := lane j.val
def hi (j : Fin 5) := lane (j.val + 5)

def gate (a : ℕ) (j : ℕ) (v : ℕ) := if a.testBit j then v else 0

def dot (m : ℕ) (v : Five) :=
  gate m 0 (v 0) ^^^ gate m 1 (v 1) ^^^ gate m 2 (v 2) ^^^ gate m 3 (v 3) ^^^ gate m 4 (v 4)

def scaled (p : Pair) : Quad := ![dot p.1 lo, dot p.2 lo, dot p.1 hi, dot p.2 hi]

def times (a : ℕ) (u v : ℕ) : Five :=
  ![gate a 0 u,gate a 1 u ^^^ gate a 0 v,gate a 2 u ^^^ gate a 1 v,
    gate a 3 u ^^^ gate a 2 v,gate a 3 v]

def image (k : ℕ) (i : Fin 4) : Five :=
  let term := fun j => times (table k i j) (lo j) (hi j)
  fun t => term 0 t ^^^ term 1 t ^^^ term 2 t ^^^ term 3 t ^^^ term 4 t

def agree (a b : Five) : ℕ := neg
  ((a 0 ^^^ b 0) ||| (a 1 ^^^ b 1) ||| (a 2 ^^^ b 2) ||| (a 3 ^^^ b 3) ||| (a 4 ^^^ b 4))

def plain (l : Quad) : Five := ![l 0,l 1,l 2,l 3,0]
def moved (l : Quad) : Five := ![0,l 0,l 1,l 2,l 3]
def both (l : Quad) : Five := fun i => plain l i ^^^ moved l i

def outcomes (a : Five) (l : Quad) (f g : ℕ) : Pair :=
  let r := agree a (plain l)
  let s := agree a (moved l)
  let t := agree a (both l)
  (agree a 0 ||| (r &&& neg f) ||| (s &&& neg g) ||| (t &&& neg (f ^^^ g)),
   (r &&& f) ||| (s &&& g) ||| (t &&& (f ^^^ g)))

def combine (a b : Pair) : Pair :=
  ((a.1 &&& b.1) ||| (a.2 &&& b.2), (a.1 &&& b.2) ||| (a.2 &&& b.1))

/-- Four successive ten-bit blocks for x, then four for y. -/
def coeffs (q : ℕ) (i : Fin 4) (y : Bool) := q >>> (10*i.val + if y then 40 else 0)

def form (m : ℕ) := dot m lo ^^^ dot (m >>> 5) hi

def atRow (z : Case) (q : ℕ) (i : Fin 4) :=
  outcomes (image z.1 i) (scaled z.2) (form (coeffs q i false)) (form (coeffs q i true))

def odd (z : Case) (q : ℕ) :=
  let row := atRow z q
  (combine (combine (row 0) (row 1)) (combine (row 2) (row 3))).2

/-- On the output, the two cross terms add. -/
def detects (q : ℕ) : Bool :=
  decide (∃ i : Fin 4, ∃ j : Fin 5,
    ((coeffs q i false >>> 5).testBit j.val) ≠ ((coeffs q i true).testBit j.val))

def excludes (z : Case) (q : ℕ) : Bool := detects q && odd z q == 0

def sieve : List Case → List ℕ → List Case
  | [], _ => []
  | z :: zs, [] => z :: zs
  | z :: zs, q :: qs => if excludes z q then sieve zs qs else z :: sieve zs qs

end Truth425
