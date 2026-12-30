import Binary425Exact.Packing

/-!
# Reading the two required images in five bits

Multiplying a cubic by a linear form gives at most five coefficients.
The first three columns absorb multiples of β by a linear form. In the
fourth row we must hit each requested value exactly.
-/

set_option autoImplicit false
noncomputable section
namespace TargetBits425
open Binary425 ShapeOrbit425 Shapes425 MinimumShape425 Catalog425 Packing425 Polynomial

abbrev Linear := Fin 2 → F
def small (a : Linear) : ℕ := (a 0).val + 2*(a 1).val
def five (a b c d e : F) := four a b c d + 16 * e.val
def bits (p : F[X]) := five (p.coeff 0) (p.coeff 1) (p.coeff 2) (p.coeff 3) (p.coeff 4)

set_option maxHeartbeats 4000000 in
private theorem add_five : ∀ a b c d e f g h i j : F,
    five (a+f) (b+g) (c+h) (d+i) (e+j) = five a b c d e ^^^ five f g h i j := by
  decide +kernel

theorem bits_add (p q : F[X]) : bits (p+q) = bits p ^^^ bits q := by
  simp only [bits,coeff_add,add_five]

theorem bits_poly (a : Digit) : bits (poly a) = digit a := by
  simp [bits,five,four,poly,digit,Fin.sum_univ_succ,coeff_C,coeff_X]

theorem bits_shift (a : Digit) : bits (X*poly a) = 2 * digit a := by
  simp [bits,five,four,coeff_X_mul,poly,digit,Fin.sum_univ_succ,coeff_C,coeff_X]
  ring

theorem linear (p : Linear) : poly p = C (p 0) + C (p 1) * X := by
  simp [poly,Fin.sum_univ_succ]

theorem bits_mul (a : Digit) (p : Linear) :
    bits (poly a * poly p) = actDigit (digit a) (small p) := by
  rw [linear]
  rcases ResidualLine425.binary (p 0) with h|h <;>
    rcases ResidualLine425.binary (p 1) with g|g <;>
    simp [h,g,small,actDigit,show (1:F).val = 1 from rfl,mul_add,mul_comm _ X,bits_add,bits_poly,bits_shift]
  rfl

theorem poly_beta : poly betaBits = beta := by
  simp [poly,betaBits,Fin.sum_univ_succ,beta,add_comm]

theorem bits_beta : bits beta = 6 := by
  rw [← poly_beta,bits_poly]
  decide +kernel

theorem bits_X_beta : bits (X*beta) = 12 := by
  rw [← poly_beta,bits_shift]
  decide +kernel

theorem small_lt (p : Linear) : small p < 4 := by
  have := ZMod.val_lt (p 0)
  have := ZMod.val_lt (p 1)
  unfold small
  omega

theorem bits_multiple (p : Linear) : multiple (bits (beta*poly p)) := by
  rw [← poly_beta,bits_mul,show digit betaBits = 6 by decide +kernel]
  exact (show ∀ i : Fin 4, multiple (actDigit 6 i.val) by decide +kernel) ⟨_,small_lt p⟩

def tailValue (a : Byte) (v : Fin 5 → Linear) :=
  poly (a 0) * poly (v 3) + poly (a 1) * poly (v 4)

def pairOf (v : Fin 5 → Linear) : Pair := (small (v 3), small (v 4))

theorem bits_tail (a : Byte) (v : Fin 5 → Linear) :
    bits (tailValue a v) = act (encode a) (pairOf v) := by
  rw [tailValue,bits_add,bits_mul,bits_mul]
  rfl

theorem last_row (S : Shape) (v : Fin 5 → Linear) :
    ∑ j, entry S 3 j * poly (v j) = tailValue (S 3) v := by
  simp [Fin.sum_univ_succ,entry,tailValue]

theorem top_row (S : Shape) (v : Fin 5 → Linear) (i : Fin 3) :
    ∑ j, entry S i.castSucc j * poly (v j) =
      beta * poly (v i.castSucc.castSucc) + tailValue (S i.castSucc) v := by
  fin_cases i <;> simp [Fin.sum_univ_succ,entry,tailValue]

theorem witness {S : Shape} {q : F[X]} (h : reaches S q) :
    ∃ w ∈ pairs 4, act (encode (S 3)) w = bits q ∧
      ∀ i : Fin 3, multiple (act (encode (S i.castSucc)) w) := by
  obtain ⟨v,k⟩ := h
  refine ⟨pairOf v,mem_pairs (small_lt (v 3)) (small_lt (v 4)),?_,fun i => ?_⟩
  · rw [← bits_tail,← last_row,k,ite_eq_left rfl]
  · have e := k i.castSucc
    have n : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    rw [top_row,ite_eq_right n] at e
    have r := eq_neg_of_add_eq_zero_right e
    rw [ZModModule.neg_eq_self] at r
    rw [← bits_tail,r]
    exact bits_multiple _

end TargetBits425
end
