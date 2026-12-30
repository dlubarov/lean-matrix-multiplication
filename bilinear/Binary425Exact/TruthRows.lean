import Binary425Exact.TruthPoly

/-!
# Combining the two possible parities of each row

A solution to a row equation sets the bit for its contribution to the
linear functional. Combining disjoint groups of rows preserves this fact
for the sum of their contributions.
-/

set_option autoImplicit false
noncomputable section
namespace TruthRows425
open Binary425 Shapes425 Truth425 TruthBits425 TruthPoly425 Polynomial Catalog425
open ResidualLine425 (binary)

theorem test_neg (m : ℕ) {n : ℕ} (lt : n < 1024) :
    (Truth425.neg m).testBit n = !(m.testBit n) := by
  rw [Truth425.neg,Nat.testBit_xor,allBits,Nat.testBit_two_pow_sub_one,decide_eq_true lt]
  simp

theorem quartic_coeff (n) (a : Five) (i : Fin 5) :
    (quartic n a).coeff i.val = get n (a i) := by
  fin_cases i <;> simp [quartic,coeff_C,coeff_X]

theorem agrees {n : ℕ} (lt : n < 1024) {a b : Five}
    (h : quartic n a = quartic n b) : (agree a b).testBit n := by
  have inj : Function.Injective bit := by
    intro x y
    cases x <;> cases y <;> simp [bit]
  have e (i : Fin 5) : (a i).testBit n = (b i).testBit n := by
    apply inj
    exact (quartic_coeff n a i).symm.trans ((congrArg (fun p : F[X] => p.coeff i.val) h).trans
      (quartic_coeff n b i))
  simp [agree,test_neg _ lt,Nat.testBit_xor,Nat.testBit_or,e]

theorem no_bits (n) : quartic n 0 = 0 := by simp [quartic,get_zero]
theorem straight (n) (l : Quad) : quartic n (plain l) = cubic n l := by
  simp [quartic,plain,TruthPoly425.cubic,get_zero]
theorem shifted (n) (l : Quad) : quartic n (moved l) = cubic n l * X := by
  simp [quartic,moved,TruthPoly425.cubic,get_zero]
  ring
theorem sum_both (n) (l : Quad) : quartic n (both l) = cubic n l * (1+X) := by
  unfold Truth425.both
  rw [quartic_add,straight,shifted,mul_add,mul_one]

def Holds (n : ℕ) (r : Pair) (x : F) : Prop :=
  if x = 0 then r.1.testBit n = true else r.2.testBit n = true

theorem combine_holds {n : ℕ} {a b : Pair} {x y : F}
    (h : Holds n a x) (k : Holds n b y) : Holds n (combine a b) (x+y) := by
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl <;>
    simp [Holds,ZModModule.add_self] at h k ⊢ <;>
    simp [combine,Nat.testBit_or,Nat.testBit_and,h,k]

theorem allowed {n : ℕ} (lt : n < 1024) (a : Five) (l : Quad) (f g : ℕ) (x y : F)
    (h : quartic n a = cubic n l * lin x y) :
    Holds n (outcomes a l f g) (x * get n f + y * get n g) := by
  rcases binary x with rfl|rfl <;> rcases binary y with rfl|rfl
  · have e := agrees (a:=a) (b:=0) lt (by simpa [no_bits,lin] using h)
    simp [Holds,outcomes,Nat.testBit_or,e]
  · have e := agrees (a:=a) (b:=moved l) lt (by simpa [shifted,lin] using h)
    cases z : g.testBit n <;> simp [Holds,outcomes,TruthBits425.get,bit,test_neg _ lt,
      Nat.testBit_or,Nat.testBit_and,z,e]
  · have e := agrees (a:=a) (b:=plain l) lt (by simpa [straight,lin] using h)
    cases z : f.testBit n <;> simp [Holds,outcomes,TruthBits425.get,bit,test_neg _ lt,
      Nat.testBit_or,Nat.testBit_and,z,e]
  · have e := agrees (a:=a) (b:=both l) lt (by simpa [sum_both,lin] using h)
    rw [one_mul,one_mul,← TruthBits425.xor]
    cases z : f.testBit n <;> cases w : g.testBit n <;> simp [Holds,outcomes,TruthBits425.get,bit,test_neg _ lt,
      Nat.testBit_or,Nat.testBit_and,z,w,e]

end TruthRows425
end
