import Binary425Exact.TruthRows

/-!
# Linear functionals on products

A separator has four 4 by 5 coefficient matrices, one for each block.
It vanishes on every admissible product. On a target matrix only the
two cross blocks contribute, so different cross blocks contradict the
spanning condition.
-/

set_option autoImplicit false
noncomputable section
namespace Functional425
open Binary425 Shapes425 Truth425 TruthBits425 TruthPoly425 TruthRows425 PairBits425
open Projection425 (Z prod Spans)

def contribution (q : ℕ) (x y : X4) (u v : X5) (i : Fin 4) :=
  x i * get (pos u v) (form (coeffs q i false)) +
  y i * get (pos u v) (form (coeffs q i true))

def scalar (q : ℕ) (x y : X4) (u v : X5) := ∑ i, contribution q x y u v i

theorem vanishes {z : Case} {q : ℕ} (h : odd z q = 0) {x y : X4} {u v : X5}
    (p : lift (Packing425.decode z.1) (read z.2.1) (read z.2.2) x y u v) :
    scalar q x y u v = 0 := by
  have a (i : Fin 4) : Holds (pos u v) (atRow z q i) (contribution q x y u v i) := by
    apply allowed (bound u v)
    rw [image_at,scaled_at]
    exact p i
  have e := combine_holds (combine_holds (a 0) (a 1)) (combine_holds (a 2) (a 3))
  have k : contribution q x y u v 0 + contribution q x y u v 1 +
      (contribution q x y u v 2 + contribution q x y u v 3) = scalar q x y u v := by
    simp [scalar,Fin.sum_univ_succ,add_assoc]
  rw [k,Holds] at e
  by_contra n
  rw [ite_eq_right n] at e
  change (odd z q).testBit _ = true at e
  simp [h] at e

abbrev Coeff := Fin 4 → X5

def pair (a : Coeff) (M : Z) : F := ∑ i, eval (a i) (M i)

def tally (a : Coeff) (x : X4) (u : X5) := ∑ i, x i * eval (a i) u

def mat (q : ℕ) (y v : Bool) : Coeff :=
  fun i => read (if v then coeffs q i y >>> 5 else coeffs q i y)

theorem blocks (q : ℕ) (x y : X4) (u v : X5) :
    scalar q x y u v =
      (tally (mat q false false) x u + tally (mat q false true) x v) +
      (tally (mat q true false) y u + tally (mat q true true) y v) := by
  simp only [scalar,contribution,get_form,mul_add,Finset.sum_add_distrib]
  rfl

variable {J : Type} [Fintype J]

theorem weights (a : Coeff) (x : J → X4) (u : J → X5) (w : J → F) :
    ∑ t, w t * tally a (x t) (u t) = pair a (Projection425.combine (prod x u) w) := by
  simp only [tally,pair,eval,Projection425.combine,LinearMap.coe_mk,AddHom.coe_mk,Matrix.sum_apply,
    Matrix.smul_apply,prod,Matrix.of_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intros
  apply Finset.sum_congr rfl
  intros
  ring

theorem pair_zero (a : Coeff) : pair a 0 = 0 := by simp [pair,eval]

theorem pair_single (a : Coeff) (i : Fin 4) (j : Fin 5) :
    pair a (Matrix.single i j 1) = a i j := by
  simp [pair,eval,Matrix.single_apply,ite_and]

theorem separates {q : ℕ} (d : detects q) {x y : J → X4} {u v : J → X5}
    (s : Spans x y u v) (h : ∀ j, scalar q (x j) (y j) (u j) (v j) = 0) : False := by
  obtain ⟨i,j,n⟩ := of_decide_eq_true d
  obtain ⟨w,h₁,h₂,h₃,h₄⟩ := s (Matrix.single i j 1)
  have e : ∑ t, w t * scalar q (x t) (y t) (u t) (v t) = 0 := by simp [h]
  simp only [blocks,mul_add,Finset.sum_add_distrib,weights,h₁,h₂,h₃,h₄,pair_zero,pair_single,
    zero_add,add_zero] at e
  have f := eq_neg_of_add_eq_zero_left e
  rw [ZModModule.neg_eq_self] at f
  have inj : Function.Injective bit := by intro a b; cases a <;> cases b <;> simp [bit]
  apply n
  apply inj
  exact (coord _ j).trans (f.trans (coord _ j).symm)

theorem excludes_sound {z : Case} {q : ℕ} (h : excludes z q) :
    ¬ success (Packing425.decode z.1) (read z.2.1) (read z.2.2) := by
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp h
  rintro ⟨x,y,u,v,s,p⟩
  exact separates d s (fun j => vanishes (beq_iff_eq.mp e) (p j))

end Functional425
end
