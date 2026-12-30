import Binary425Exact.BinaryGrowth

/-!
# Constant words in the second product

Subtract the lift of the output coordinates. The residual is in the
intersection of the second product and the output kernel. When it
vanishes on a binary word w, split the identity into a square plus t
times a square. This recovers two identities used to multiply w by
individual left coordinates.
-/

noncomputable section
namespace ResidualWords425
open Binary425 BinaryGrowth425 Module FirstProduct425 WordGrowth425 Directions425
open Polynomial Finset
open scoped Classical

variable {J : Type} [Fintype J]
variable {a : J → Left} {b : J → Right} {p : J → Out}

def correction (a : J → Left) (b : J → Right) (p : J → Out) (w : J → R) :=
  ∑ q : Fin 4 × Fin 5, output p w q • (leftWord a q.1 ^ 2 * rightWord b q.2)

def residual (a : J → Left) (b : J → Right) (p : J → Out) :
    (J → R) →ₗ[R] (J → R) where
  toFun w := β • w - correction a b p w
  map_add' u v := by
    simp only [correction,map_add,Pi.add_apply,add_smul,sum_add_distrib,smul_add]
    abel
  map_smul' c w := by
    simp only [correction, map_smul, Pi.smul_apply,smul_eq_mul, RingHom.id_apply,
      smul_sub,smul_sum,smul_smul,mul_comm β c]

theorem residual_mem (form : valid a b p) {w : J → R} (h : w ∈ space a b) :
    residual a b p w ∈ (space a b ⊓ (output p).ker : Submodule R (J → R)) := by
  change β • w - ∑ q : Fin 4 × Fin 5, output p w q •
    (leftWord a q.1 ^ 2 * rightWord b q.2) ∈ _
  constructor
  · exact (space a b).sub_mem ((space a b).smul_mem _ h)
      ((space a b).sum_mem fun q _ => (space a b).smul_mem _ (square_mem _ _ _ _))
  · apply LinearMap.mem_ker.mpr
    rw [map_sub,sub_eq_zero,map_smul,map_sum]
    ext k
    simp only [map_smul,(rules form).2,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    simp [Pi.single_apply,mul_comm]

theorem diff_square (x : R) : diff (x^2) = 0 := by
  apply diff_of _ (x.num^2) (x.denom^2) (by rw [map_pow]; exact pow_ne_zero _ (nz x))
  · rw [map_pow,map_pow,← mul_pow,den]
  have zero (p : F[X]) : derivative (p^2) = 0 := by
    rw [sq,derivative_mul,mul_comm _ (derivative p),← two_mul,show (2:F[X]) = 0 by exact CharP.cast_eq_zero F[X] 2,zero_mul]
  rw [zero,zero,map_zero,zero_mul,mul_zero,add_zero]

theorem split_square (x y z : R) (bit : z ^ 2 = z)
    (eq : β * z = x^2 + t * y^2) : x = t * z ∧ y = z := by
  have e : (t*z)^2 + t*z^2 = x^2 + t*y^2 := by
    rw [mul_pow,bit,← add_mul]
    exact eq
  have f := congrArg diff e
  simp only [diff_add,diff_square,diff_tmul,mul_zero,add_zero,zero_add] at f
  have inj : Function.Injective (frobenius R 2) := (frobenius R 2).injective
  rw [f] at e
  exact ⟨(inj (add_right_cancel e)).symm,(inj f).symm⟩

def part (a : J → Left) (b : J → Right) (p : J → Out) (w : J → R) (k : Fin 2) :=
  ∑ q : Fin 4 × Fin 5, output p w q • (leftWord a q.1 * liftB (B b k) q.2)

private theorem sum_sq {ι : Type} [Fintype ι] (f : ι → R) :
    (∑ i, f i)^2 = ∑ i, (f i)^2 := by
  simpa only [frobenius_def] using map_sum (frobenius R 2) f univ

theorem bit_sq (x : F) : (algebraMap F R x)^2 = algebraMap F R x := by
  rw [← map_pow,show x^2 = x from (show ∀ y : F, y^2 = y by decide) x]

theorem correction_eq (a : J → Left) (b : J → Right) (p : J → Out)
    (w : J → R) (bit : w^2 = w) :
    correction a b p w = part a b p w 1 ^ 2 + t • (part a b p w 0 ^ 2) := by
  have out (q) : output p w q ^ 2 = output p w q := by
    change (∑ j, algebraMap F R (p j q.1 q.2) * w j)^2 = _
    rw [sum_sq]
    apply sum_congr rfl
    intro j _
    rw [mul_pow,bit_sq,show w j ^ 2 = w j from congrFun bit j]
  ext j
  simp only [correction,part,Pi.pow_apply,Pi.smul_apply,Pi.add_apply,
    Finset.sum_apply,Pi.mul_apply,smul_eq_mul,sum_sq,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro q _
  simp only [rightWord,mixed,liftB,mul_pow,out,bit_sq]
  ring

theorem parts {w : J → R} (bit : w^2 = w) (zero : residual a b p w = 0) :
    part a b p w 1 = t • w ∧ part a b p w 0 = w := by
  have e : β • w = correction a b p w := sub_eq_zero.mp zero
  rw [correction_eq a b p w bit] at e
  have z (j : J) := split_square (part a b p w 1 j) (part a b p w 0 j) (w j)
    (congrFun bit j) (congrFun e j)
  exact ⟨funext fun j => (z j).1,funext fun j => (z j).2⟩

def bitWord (v : J → F) : J → R := fun j => algebraMap F R (v j)

omit [Fintype J] in
theorem bit_square (w : J → F) : bitWord w ^ 2 = bitWord w :=
  funext fun j => bit_sq (w j)

omit [Fintype J] in
theorem bit_mul (w v : J → F) : bitWord (w * v) = bitWord w * bitWord v :=
  funext fun j => map_mul _ (w j) (v j)

theorem part_mem (form : valid a b p) (len : Fintype.card J = 32) (w : J → R)
    (i : Fin 4) (k l : Fin 2) (ne : k ≠ l) :
    bitWord (A a k i) * part a b p w l ∈ space a b := by
  rw [part,Finset.mul_sum]
  refine (space a b).sum_mem ?_
  intro q _
  rw [mul_smul_comm,mul_left_comm]
  apply (space a b).smul_mem
  apply act_mem
  rw [(kernel form len).1]
  apply LinearMap.mem_ker.mpr
  change output p (liftB (A a k) i * liftB (B b l) q.2) = 0
  rw [blocks form,ite_eq_right ne]

/-- A binary word whose residual vanishes stays in the second product
after multiplication by any individual left coordinate. -/
theorem close (form : valid a b p) (len : Fintype.card J = 32)
    (w : J → F) (h : residual a b p (bitWord w) = 0) (i : Fin 4) (k : Fin 2) :
    bitWord (A a k i * w) ∈ space a b := by
  obtain ⟨e,g⟩ := parts (bit_square w) h
  rw [bit_mul]
  fin_cases k
  · have m := part_mem form len (bitWord w) i 0 1 (by decide)
    rw [e,mul_smul_comm] at m
    have nz : t ≠ 0 := fun h => t_valid (by simp [h])
    have h := (space a b).smul_mem t⁻¹ m
    rw [inv_smul_smul₀ nz] at h
    exact h
  · rw [← g]
    exact part_mem form len _ i 1 0 (by decide)

theorem zero_of_twenty (form : valid a b p) (len : Fintype.card J = 32)
    (twenty : finrank R (space a b) = 20) (v : J → R) (hv : v ∈ space a b) :
    residual a b p v = 0 := by
  have h := (growth form len).1
  have d : (space a b ⊓ (output p).ker : Submodule R (J → R)) = ⊥ := by
    symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    rw [finrank_bot]
    omega
  have m := residual_mem form hv
  rwa [d,Submodule.mem_bot] at m

end ResidualWords425
end
