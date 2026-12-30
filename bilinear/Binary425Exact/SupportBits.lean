import Binary425Exact.SupportRank

/-!
# Checking all sums in parallel

One column per product, one bit per subset of the chosen rows. Each
column records which sums are one at that product. Intersect columns
to find the sums covering a given support, then take the union over
all supports. This is a sufficient test for `SupportRank425.verify`.
-/

set_option autoImplicit false
namespace SupportBits425
open SupportRank425

def width (l : List ℕ) : ℕ := 2 ^ l.length
def ones (l : List ℕ) : ℕ := 2 ^ width l - 1

def column : List ℕ → ℕ → ℕ
  | [],_ => 0
  | a::l,i =>
    let t := column l i
    (t &&& ones l) ||| ((if a.testBit i then ones l ^^^ t else t) <<< width l)

theorem low (a : ℕ) (l : List ℕ) (i j : ℕ) (h : j < width l) :
    (column (a::l) i).testBit j = (column l i).testBit j := by
  simp [column,ones,Nat.testBit_or,
    Nat.testBit_shiftLeft,h,Nat.not_le_of_lt h]

theorem high (a : ℕ) (l : List ℕ) (i j : ℕ) (h : j < width l) :
    (column (a::l) i).testBit (width l+j) = (a.testBit i ^^ (column l i).testBit j) := by
  cases b : a.testBit i <;>
    simp [column,ones,Nat.testBit_or,Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft,Nat.testBit_xor,h,b]

theorem twice (a : ℕ) (l : List ℕ) : width (a::l) = width l + width l := by
  simp [width,pow_succ,mul_two]

theorem full (l B : List ℕ) (x : ℕ)
    (h : ∀ j < width l, ∀ y : ℕ, (∀ i, y.testBit i = (x.testBit i ^^ (column l i).testBit j)) →
      B.any (contains y) = true) : coset B l x = true := by
  induction l generalizing x with
  | nil => exact h 0 (by decide) x (by simp [column])
  | cons a l ih =>
    rw [coset,Bool.and_eq_true]
    constructor
    · apply ih
      intro j m y q
      apply h j (by rw [twice]; omega)
      intro i
      rw [low _ _ _ _ m,q]
    · apply ih
      intro j m y q
      apply h (width l+j) (by rw [twice]; omega)
      intro i
      rw [high _ _ _ _ m,q,Nat.testBit_xor,Bool.xor_assoc]

theorem nonempty (l B : List ℕ)
    (h : ∀ j < width l, 0 < j → ∀ y : ℕ, (∀ i, y.testBit i = (column l i).testBit j) →
      B.any (contains y) = true) : verify B l = true := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [verify,Bool.and_eq_true]
    constructor
    · apply full
      intro j m y q
      apply h (width l+j) (by rw [twice]; omega) (by omega)
      intro i
      rw [high _ _ _ _ m,q]
    · apply ih
      intro j m p y q
      apply h j (by rw [twice]; omega) p
      intro i
      rw [low _ _ _ _ m,q]

def mask : List ℕ → ℕ
  | [] => 0
  | i::t => 2^i ||| mask t

def cover (l : List ℕ) : List ℕ → ℕ
  | [] => ones l
  | i::t => column l i &&& cover l t

def combine (l : List ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | t::ts => cover l t ||| combine l ts

theorem hit (l t : List ℕ) (j y : ℕ)
    (q : ∀ i, y.testBit i = (column l i).testBit j) (h : (cover l t).testBit j = true) :
    contains y (mask t) = true := by
  unfold contains
  rw [beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  induction t with
  | nil => simp [mask]
  | cons k t ih =>
    rw [cover,Nat.testBit_and,Bool.and_eq_true] at h
    have u := ih h.2
    rw [Nat.testBit_and] at u
    by_cases v : k = i
    · subst k
      simp [mask,Nat.testBit_and,Nat.testBit_or,q,h.1]
    simp [mask,Nat.testBit_and,Nat.testBit_or,v,u]

theorem any (l : List ℕ) (ts : List (List ℕ)) (j y : ℕ)
    (q : ∀ i, y.testBit i = (column l i).testBit j) (h : (combine l ts).testBit j = true) :
    (ts.map mask).any (contains y) = true := by
  induction ts with
  | nil => simp [combine] at h
  | cons t ts ih =>
    rw [combine,Nat.testBit_or,Bool.or_eq_true] at h
    rw [List.map_cons,List.any_cons,Bool.or_eq_true]
    exact h.imp (hit l t j y q) ih

theorem sound (l B : List ℕ) (ts : List (List ℕ)) (e : ts.map mask = B)
    (ok : combine l ts ||| 1 = ones l) : verify B l = true := by
  subst B
  apply nonempty
  intro j m p y q
  apply any _ _ _ _ q
  have a := congrArg (fun n : ℕ => n.testBit j) ok
  change (combine l ts ||| 1).testBit j = (ones l).testBit j at a
  have z := Nat.testBit_lt_two_pow (show 1 < 2^j from one_lt_pow₀ (by decide) p.ne')
  simpa [ones,Nat.testBit_or,Nat.testBit_two_pow_sub_one,m,z] using a

end SupportBits425
