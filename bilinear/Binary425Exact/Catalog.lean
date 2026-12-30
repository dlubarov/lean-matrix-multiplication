import Binary425Exact.MinimumShape

/-!
# Enumerating the anchored cubic shapes

We only enumerate the two last entries of each row. Each entry is the
natural number whose binary digits are its polynomial coefficients,
starting with the constant coefficient. A pair of degree-one preimages
for the last coordinate gives strong restrictions on all four rows.
-/

set_option autoImplicit false
namespace Catalog425

abbrev Pair := ℕ × ℕ

def pairs (n : ℕ) : List Pair :=
  (List.range n).flatMap fun a => (List.range n).map fun b => (a,b)

def num (p : Pair) := p.1 + 16 * p.2
def plus (p q : Pair) : Pair := (p.1 ^^^ q.1, p.2 ^^^ q.2)
def clearBit (n : ℕ) := if n &&& 2 = 0 then n else n ^^^ 6
def clear (p : Pair) : Pair := (clearBit p.1,clearBit p.2)
def rankDigit (n : ℕ) := if n = 0 then 16 else n
def rankRow (p : Pair) := if num p = 0 then 256 else num p

/-- Multiplication of a cubic by a linear polynomial, with no truncation. -/
def actDigit (n k : ℕ) :=
  (if k % 2 = 1 then n else 0) ^^^ (if 2 ≤ k then 2*n else 0)
def act (p w : Pair) := actDigit p.1 w.1 ^^^ actDigit p.2 w.2

def lower (b : Pair) : Bool :=
  decide (rankDigit b.1 ≤ rankDigit b.2) && decide (b.2 ≤ (b.2 ^^^ b.1))

def preimages (b : Pair) (t : ℕ) := (pairs 4).filter fun w => act b w == t

def multiple (n : ℕ) : Bool := n == 0 || n == 6 || n == 12 || n == 10

def clean (a : Pair) : Bool := a.1 &&& 2 == 0 && a.2 &&& 2 == 0

def options (b u v : Pair) : List Pair :=
  ((pairs 16).filter clean).filter fun a =>
    multiple (act a u) && multiple (act a v) && decide (num a ≤ num (clear (plus a b)))

def compatible (a b : Pair) : Bool :=
  decide (num a ≤ num (plus a b)) && decide (num b ≤ num (plus b a))

def sortedPair (a b : Pair) : Bool := decide (rankRow a ≤ rankRow b) && compatible a b

def pack (a b c d : Pair) := num a + 256 * (num b + 256 * (num c + 256 * num d))

def triples (d : Pair) (rows : List Pair) : List ℕ :=
  rows.flatMap fun a => (rows.filter (sortedPair a)).flatMap fun b =>
    ((rows.filter (sortedPair b)).filter (compatible a)).map fun c => pack a b c d

def raw : List ℕ :=
  ((pairs 16).filter lower).flatMap fun b =>
    (preimages b 6).flatMap fun u =>
      (preimages b 12).flatMap fun v => triples b (options b u v)

def catalog := raw.eraseDups

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 4096 in
theorem count : catalog.length = 105 := by decide +kernel

theorem distinct : catalog.Nodup := List.nodup_eraseDups

theorem mem_pairs {n : ℕ} {a : Pair} (h : a.1 < n) (k : a.2 < n) : a ∈ pairs n :=
  List.mem_flatMap.mpr ⟨a.1,List.mem_range.mpr h,
    List.mem_map.mpr ⟨a.2,List.mem_range.mpr k,rfl⟩⟩

theorem mem_triples {a b c d : Pair} {rows : List Pair} (ha : a ∈ rows) (hb : b ∈ rows)
    (hc : c ∈ rows) (ab : sortedPair a b) (bc : sortedPair b c) (ac : compatible a c) :
    pack a b c d ∈ triples d rows :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨hb,ab⟩,
    List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hc,bc⟩,ac⟩,rfl⟩⟩⟩

theorem mem_catalog {a b c d u v : Pair} (hd : d ∈ pairs 16) (l : lower d)
    (hu : u ∈ pairs 4) (hv : v ∈ pairs 4) (e : act d u = 6) (f : act d v = 12)
    (h : pack a b c d ∈ triples d (options d u v)) : pack a b c d ∈ catalog :=
  List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨d,List.mem_filter.mpr ⟨hd,l⟩,List.mem_flatMap.mpr
      ⟨u,List.mem_filter.mpr ⟨hu,beq_iff_eq.mpr e⟩,List.mem_flatMap.mpr
        ⟨v,List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr f⟩,h⟩⟩⟩)

end Catalog425
