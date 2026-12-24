module
public import Check14.Conditions
@[expose] public section

namespace Fourteen.Search
variable {h : Tables} {x y a b k m n : Nat}

/-- The first product in representative coordinates. -/
structure Start (h : Tables) (x y : Nat) : Prop where
  represented : ∃ i, i < h.two.reps.size ∧ i ≠ 0 ∧
    h.two.reps[i]![0]! = x ∧ h.two.reps[i]![1]! = y
  factors : startOK x y

/-- The second product has the form (a + k g)(a + b). -/
structure Pair (h : Tables) (x y a b k : Nat) : Prop extends Start h x y where
  rangeA : a < 4096
  rangeB : b < 4096
  bit : k = 0 ∨ k = 1
  cutA : common h x y a
  cutB : common h x y b
  rest : secondOK h x y a b k

/-- Individual inputs to a proposed third gate must satisfy every full two-cut. -/
def Valid (h : Tables) (x y a b k z : Nat) : Prop :=
  z ≠ 0 ∧ ∀ g ∈ obligations h x y a b k, g.accepts h z = true

structure Triple (h : Tables) (x y a b k m n : Nat) : Prop extends Pair h x y a b k where
  rangeM : m < 16384
  rangeN : n < 16384
  left : Valid h x y a b k m
  right : Valid h x y a b k n
  sum : Valid h x y a b k (m ^^^ n)
  last : compatibleThird h x y a b k m n

theorem Start.reject (p : Start h x y) (e : rejects h = true) : rejectsFirst h x y = true := by
  obtain ⟨i,hi,ni,rfl,rfl⟩ := p.represented
  have f := List.all_eq_true.mp e i (List.mem_range.mpr hi)
  simpa only [beq_eq_false_iff_ne.mpr ni,Bool.false_eq_true,↓reduceIte,
    p.factors,Bool.not_true,Bool.false_or] using f

theorem Start.noRepeat (p : Start h x y) (e : rejects h = true) (b : (inside x && inside y) = true)
    {z : Nat} (r : z < 4096) (c : common h x y z = true) (u : ¬inside z) :
    pureForm z = true ∧ shifted h x y z = false := by
  have f := (Bool.and_eq_true_iff.mp (p.reject e)).1
  simp only [b,Bool.not_true,Bool.false_or] at f
  have q := List.all_eq_true.mp f z (List.mem_filter.mpr ⟨List.mem_range.mpr r,c⟩)
  simpa [repeatOK,u] using q

theorem Pair.reject (p : Pair h x y a b k) (e : rejects h = true) :
    rejectsThird h x y a b k = true := by
  have f := (Bool.and_eq_true_iff.mp (p.toStart.reject e)).2
  have g := List.all_eq_true.mp f a (List.mem_filter.mpr ⟨List.mem_range.mpr p.rangeA,p.cutA⟩)
  have u := List.all_eq_true.mp g b (List.mem_filter.mpr ⟨List.mem_range.mpr p.rangeB,p.cutB⟩)
  have j := List.all_eq_true.mp u k (by simp [p.bit])
  simpa [p.rest] using j

theorem Triple.refute (p : Triple h x y a b k m n) (e : rejects h = true) : False := by
  let live := (List.range 16384).filter (passes h (obligations h x y a b k))
  have mem (z : Nat) (r : z < 16384) (v : Valid h x y a b k z) : z ∈ live :=
    List.mem_filter.mpr ⟨List.mem_range.mpr r, Bool.and_eq_true_iff.mpr
      ⟨bne_iff_ne.mpr v.1,List.all_eq_true.mpr v.2⟩⟩
  have g := List.all_eq_true.mp (p.toPair.reject e) m (mem _ p.rangeM p.left)
  have t := List.all_eq_true.mp g n (mem _ p.rangeN p.right)
  have u : live.contains (m ^^^ n) = true := List.contains_iff_mem.mpr
    (mem _ (Nat.xor_lt_two_pow (n := 14) p.rangeM p.rangeN) p.sum)
  exact Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp t) (Bool.and_eq_true_iff.mpr ⟨p.last,u⟩)

end Fourteen.Search
