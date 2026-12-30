import Binary425Exact.TruthBits

/-!
# Pointwise polynomial semantics

At the position of u,v, the five masks store coefficients in increasing
degree. The left hand side is G(u+Xv), the right hand multiplier consists
of the four binary dot products with c,d.
-/

set_option autoImplicit false
noncomputable section
namespace TruthPoly425
open Binary425 Shapes425 Truth425 TruthBits425 PairBits425 Polynomial
open Grid425 MoveBits425 Packing425 MinimumShape425

def cubic (n : ℕ) (a : Quad) : F[X] :=
  C (get n (a 0)) + C (get n (a 1))*X + C (get n (a 2))*X^2 + C (get n (a 3))*X^3

def quartic (n : ℕ) (a : Five) : F[X] :=
  C (get n (a 0)) + C (get n (a 1))*X + C (get n (a 2))*X^2 +
  C (get n (a 3))*X^3 + C (get n (a 4))*X^4

theorem quartic_add (n) (a b : Five) :
    quartic n (fun j => a j ^^^ b j) = quartic n a + quartic n b := by
  simp only [quartic,TruthBits425.xor,map_add]
  ring

theorem as_bits (a : ShapeOrbit425.Digit) (i : Fin 4) : get i.val (digit a) = a i := by
  have h : ∀ w x y z : F, ∀ j : Fin 4,
      get j.val (four w x y z) = ![w,x,y,z] j := by decide +kernel
  rw [show digit a = four (a 0) (a 1) (a 2) (a 3) from rfl,h]
  fin_cases i <;> rfl

theorem times_at (n) (a : ShapeOrbit425.Digit) (u v : ℕ) :
    quartic n (times (digit a) u v) = poly a * lin (get n u) (get n v) := by
  have e₀ : get 0 (digit a) = a 0 := as_bits a 0
  have e₁ : get 1 (digit a) = a 1 := as_bits a 1
  have e₂ : get 2 (digit a) = a 2 := as_bits a 2
  have e₃ : get 3 (digit a) = a 3 := as_bits a 3
  unfold Truth425.times; simp [quartic,TruthBits425.xor,get_gate,e₀,e₁,e₂,e₃,poly,Fin.sum_univ_succ,lin]
  ring

theorem image_at (k : ℕ) (u v : X5) (i : Fin 4) :
    quartic (pos u v) (Truth425.image k i) =
      ∑ j, entry (decode k) i j * lin (u j) (v j) := by
  have each (j : Fin 5) :
      quartic (pos u v) (times (table k i j) (lo j) (hi j)) =
        entry (decode k) i j * lin (u j) (v j) := by
    rw [← encode_table,encodeGrid,times_at,lower,upper,poly_anchored]
  simp only [Truth425.image]
  rw [quartic_add,quartic_add,quartic_add,quartic_add]
  simp [each,Fin.sum_univ_succ,add_assoc]

theorem lin_sq (u v : F) : (lin u v)^2 = C u + X^2 * C v := by
  have e (w : F) : w^2 = w := by revert w; decide
  rw [lin,add_sq,two_mul,ZModModule.add_self,zero_mul,add_zero,mul_pow,← map_pow,
    ← map_pow,e,e]

theorem mult_at (c d u v : X5) :
    multiplier c d u v = C (TruthBits425.eval c u) + C (TruthBits425.eval d u)*X +
      C (TruthBits425.eval c v)*X^2 + C (TruthBits425.eval d v)*X^3 := by
  simp only [multiplier,TruthBits425.eval,map_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [lin_sq]
  simp only [lin,map_mul]
  ring

theorem scaled_at (p : Catalog425.Pair) (u v : X5) :
    cubic (pos u v) (scaled p) = multiplier (read p.1) (read p.2) u v := by
  have l (m) := get_dot m _ _ _ (lower u v)
  have h (m) := get_dot m _ _ _ (upper u v)
  simp [cubic,scaled,l,h,mult_at]

end TruthPoly425
end
