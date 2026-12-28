import BinaryMM.C44Conclusion

/-!
# The coefficient equations

The theorem at the end states the rank bound using just natural numbers and
arrays of bits. It gives a second way to read the main statement without
project definitions, linear maps, or even a matrix product in the hypotheses.
-/

set_option autoImplicit false

namespace BinaryMM
open Finset

private abbrev Bit := ZMod 2
private abbrev Idx := Fin 4
private abbrev Mat4 := Matrix Idx Idx Bit

private def form (c : Idx → Idx → Bit) : Mat4 →ₗ[Bit] Bit where
  toFun A := ∑ i, ∑ j, c i j * A i j
  map_add' A B := by simp only [Matrix.add_apply,mul_add,sum_add_distrib]
  map_smul' s A := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_left_comm _ s]

private theorem expand (A B : Mat4) (a b : Idx → Idx → Bit) (c : Bit) :
    (form a A * form b B) * c =
      ∑ i, ∑ j, ∑ k, ∑ l, (a i j * b k l * c) * (A i j * B k l) := by
  change ((∑ i, ∑ j, a i j * A i j) * (∑ k, ∑ l, b k l * B k l)) * c = _
  simp only [sum_mul]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ac_rfl

/-- If a sum of n simple tensors gives the multiplication tensor coefficient
by coefficient over the field of two elements, then n is at least 43. -/
theorem coefficient_bound
    (n : ℕ) (a b c : Fin n → Fin 4 → Fin 4 → ZMod 2)
    (coeff : ∀ i j k l u v : Fin 4,
      (∑ t, a t i j * b t k l * c t u v) = if i = u ∧ j = k ∧ l = v then 1 else 0) :
    43 ≤ n := by
  suffices 43 ≤ Fintype.card (Fin n) by simpa using this
  apply Audit43.Binary.matrix_multiplication
    (fun t => form (a t)) (fun t => form (b t)) (fun t => Matrix.of (c t))
  intro A B
  ext u v
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,expand]
  symm
  rw [sum_comm]
  calc
    _ = ∑ i, ∑ j, ∑ k, ∑ l, (∑ t, a t i j * b t k l * c t u v) * (A i j * B k l) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_mul]
    _ = _ := by
      simp only [coeff,ite_mul,one_mul,zero_mul,ite_and]
      simp

end BinaryMM

#print axioms BinaryMM.coefficient_bound

#print axioms Audit43.Binary.matrix_multiplication
