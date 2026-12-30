import Binary425Exact.Labels

/-!
# From the residual generator to equations on all dependencies

At a position j expand the identity (g₀ j + X g₁ j) f = B in F₂[X].
Apply the output functionals to the two contractions of a relation
among the alternating rows. The resulting identities compute every
row of the weighted sum of the left labels tensored with those rows.
-/

set_option autoImplicit false
noncomputable section
namespace Moments425
open Binary425 BinaryGrowth425 CrossRows425 ResidualRank425 Cubic425 Labels425
open Polynomial Module ResidualWords425
open scoped Classical

variable {J : Type} {a : J → Left} {b : J → Right} {p : J → Out}

def weighted (a : J → Left) (b : J → Right) (S : Finset J) (k : Fin 2) (i : Fin 4) : Row :=
  ∑ j ∈ S, A a k i j • T a b j

def moment (a : J → Left) (g : J → F) (S : Finset J) (k : Fin 2) (i : Fin 4) :=
  ∑ j ∈ S, A a k i j * g j

structure Equations (a : J → Left) (b : J → Right) (g h : J → F) (r s v w : Row) : Prop where
  degree : h = 0 ∨ w = 0
  first : ∀ S, ∑ j ∈ S, T a b j = 0 → ∀ i,
    weighted a b S 0 i = moment a g S 0 i • v + moment a h S 0 i • s + moment a g S 1 i • r
  second : ∀ S, ∑ j ∈ S, T a b j = 0 → ∀ i,
    weighted a b S 1 i = moment a g S 1 i • s + moment a h S 1 i • r +
      (moment a g S 0 i • w + moment a h S 0 i • v)

def lin (x y : F) : F[X] := C x + X * C y

theorem compare (x y : F) (f : F[X]) (v : Bits) (e : lin x y * f = poly v) :
    v 0 1 = x * f.coeff 0 ∧ v 0 0 = x * f.coeff 1 + y * f.coeff 0 ∧
    v 1 1 = x * f.coeff 2 + y * f.coeff 1 ∧ v 1 0 = x * f.coeff 3 + y * f.coeff 2 := by
  obtain ⟨e₀,e₁,e₂,e₃⟩ := coeffs v
  rw [← e₀,← e₁,← e₂,← e₃,← e]
  simp only [lin,add_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_mul_zero,add_zero,
    coeff_X_mul]
  trivial

theorem last_zero {x y : F} (hy : y ≠ 0) (f : F[X]) (v : Bits)
    (e : lin x y * f = poly v) : f.coeff 3 = 0 := by
  by_cases z : f = 0
  · simp [z]
  have ne : (lin x y).coeff 1 ≠ 0 := by simpa [lin] using hy
  have pos := le_natDegree_of_ne_zero ne
  have n : lin x y ≠ 0 := by intro h; simp [h] at ne
  obtain ⟨q,d,eval⟩ := (PolynomialLine425.polynomial (by decide : 0 < 4) _).mp (Generator425.degree v)
  have eq : q = poly v := RatFunc.algebraMap_injective F eval
  rw [eq,← e,natDegree_mul n z] at d
  exact coeff_eq_zero_of_natDegree_lt (by omega)

variable [Fintype J]

def blockRow (a : J → Left) (b : J → Right) (p : J → Out) (k l : Fin 2) (j : J) : Row :=
  fun c => pay p (CrossRank425.columns a b c) (raw (a j) (b j) k l)

theorem contraction (a : J → Left) (b : J → Right) (p : J → Out)
    (S : Finset J) (rel : ∑ j ∈ S, T a b j = 0) (i : Fin 4) (l : Fin 2) :
    ∑ j ∈ S, (A a 0 i j • blockRow a b p 1 l j + A a 1 i j • blockRow a b p 0 l j) = 0 := by
  funext c
  have e (j) : block l i (T a b j) =
      A a 0 i j • raw (a j) (b j) 1 l + A a 1 i j • raw (a j) (b j) 0 l := by
    ext k m
    change minor (a j) i k * y (b j) l m =
      x (a j) 0 i * (x (a j) 1 k * y (b j) l m) + x (a j) 1 i * (x (a j) 0 k * y (b j) l m)
    rw [minor,ZModModule.sub_eq_add]
    ring
  have z := congrArg (pay p (CrossRank425.columns a b c)) (congrArg (block l i) rel)
  simp only [map_sum,e,map_add,map_smul,map_zero] at z
  rw [Finset.sum_apply]
  exact z

theorem poly_eq {g h : J → F} {c : Index} {f : F[X]}
    (e : ev f • (bitWord g + t • bitWord h) = CubicWords425.col a b p c) (j : J) :
    lin (g j) (h j) * f = poly (LiftRank425.entry a b p (a j) (b j) c) := by
  apply RatFunc.algebraMap_injective F
  rw [← Encoding425.word_eq] at e
  change ev _ = _
  rw [map_mul,lin,map_add,map_mul,CubicWords425.constant,CubicWords425.constant,mul_comm]
  exact congrFun e j

theorem calculation {g h : J → F} (f : Index → F[X])
    (e : ∀ c, ev (f c) • (bitWord g + t • bitWord h) = CubicWords425.col a b p c) :
    Equations a b g h (fun c => (f c).coeff 0) (fun c => (f c).coeff 1)
      (fun c => (f c).coeff 2) (fun c => (f c).coeff 3) := by
  have eq (j : J) (c : Index) := compare _ _ _ _ (poly_eq (e c) j)
  simp only [LiftRank425.entry,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mask,blockWord,
    ZModModule.sub_eq_add,ite_true,show (0:Fin 2) ≠ 1 by decide,show (1:Fin 2) ≠ 0 by decide,
    ite_false,mul_one,mul_zero,zero_add] at eq
  have all (S : Finset J) (rel : ∑ j ∈ S, T a b j = 0) (i : Fin 4) :=
    TwoLabels425.coefficients S (T a b) (blockRow a b p 0 1) (blockRow a b p 0 0)
      (blockRow a b p 1 1) (blockRow a b p 1 0) (A a 0 i) (A a 1 i) g h
      (fun c => (f c).coeff 0) (fun c => (f c).coeff 1)
      (fun c => (f c).coeff 2) (fun c => (f c).coeff 3)
      (fun j => funext fun c => (eq j c).1)
      (fun j => by rw [add_comm]; exact funext fun c => (eq j c).2.1)
      (fun j => by rw [add_comm]; exact funext fun c => (eq j c).2.2.1)
      (fun j => funext fun c => (eq j c).2.2.2)
      (contraction a b p S rel i 1)
      (by simpa only [add_comm] using contraction a b p S rel i 0)
  refine ⟨?_,fun S r i => (all S r i).1,fun S r i => (all S r i).2⟩
  by_cases z : h = 0
  · exact .inl z
  obtain ⟨j,hj⟩ := Function.ne_iff.mp z
  exact .inr (funext fun c => last_zero hj _ _ (poly_eq (e c) j))

end Moments425
end
