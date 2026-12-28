import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Derivative

/-!
# The binary 4 × 2 by 2 × 5 product needs at least 32 products of linear forms

Check with Lean 4.37.0 and Mathlib v4.37.0 on the Lean search path.
The final statement Binary425.matrix_multiplication uses ordinary Mathlib
matrices. No additional project files or computational certificates are required.

* The input columns over the rational function field give twenty independent
  products after squaring. Before squaring they lie in a kernel.
* Growth.rigid finds a common vector if this kernel has dimension at most eleven.
* Differentiation in ten extracts six off-diagonal products in addition to the squares.
* The alternating trilinear form in cubic forces two more dimensions.
* The lemma count yields a contradiction. The last part translates the
  formula on arbitrary matrices into these coordinate conditions.
-/

set_option autoImplicit false

noncomputable section
namespace Binary425

abbrev F := ZMod 2
abbrev V := Fin 4 → F
abbrev U := Fin 5 → F
abbrev M := Fin 4 → U

def tri {I : Type} [Fintype I] (u v w : I → F) : F := ∑ i, u i * v i * w i

def readAt {I : Type} (s : Finset I) : (I → F) →ₗ[F] (s → F) :=
  LinearMap.pi fun i => LinearMap.proj i.val

def Rank32 : Prop :=
  ∀ (J : Type) [Fintype J] (l : V × V →ₗ[F] (J → F))
    (m : M →ₗ[F] (J → F)) (n : U × U →ₗ[F] (J → F)),
    (∀ (z : V × V) (x : M) (y : U × U),
      (∑ i, ∑ j, x i j * (y.1 j * z.1 i + y.2 j * z.2 i)) =
      tri (l z) (m x) (n y)) → 32 ≤ Fintype.card J

def mixed {J : Type} {K S : Type} [Field K] [Algebra F K] (t : K) (a b : J → S → F) (j : J) (i : S) :=
  algebraMap F K (a j i) + t * algebraMap F K (b j i)

theorem two_bits {K : Type} [Field K] [Algebra F K] [CharP K 2] {t : K}
    (nt : t ≠ 0) (no : t ≠ 1) {x y : F} (p : x ≠ 0 ∨ y ≠ 0) :
    algebraMap F K x + t * algebraMap F K y ≠ 0 := by
  have either : ∀ z : F, z = 0 ∨ z = 1 := by decide
  have m : (1 : K) + t ≠ 0 := by
    intro z
    have v := eq_neg_of_add_eq_zero_right z
    have one : -(1:K) = 1 := neg_eq_of_add_eq_zero_left (by
      rw [one_add_one_eq_two]; exact CharP.cast_eq_zero K 2)
    exact no (v.trans one)
  rcases either x with rfl|rfl <;> rcases either y with rfl|rfl <;>
    simp_all only [map_zero,map_one,ne_eq,not_true_eq_false,or_self,mul_zero,
      zero_add,add_zero,mul_one,one_ne_zero,not_false_eq_true,or_true,true_or]

end Binary425
end
/-! The quotient rule over the binary rational function field. -/
noncomputable section
namespace Binary425

open Polynomial
abbrev R := RatFunc F
abbrev ev := algebraMap F[X] R
def t : R := ev X
def diff (x : R) : R :=
  (ev (derivative x.num) - x * ev (derivative x.denom)) / ev x.denom

theorem nz (x : R) : ev x.denom ≠ 0 :=
  RatFunc.algebraMap_ne_zero x.denom_ne_zero

theorem den (x : R) : x * ev x.denom = ev x.num :=
  ((div_eq_iff (nz x)).mp (RatFunc.num_div_denom x)).symm

theorem calc_diff (x : R) (a b : F[X]) (h : x * ev b = ev a) :
    diff x * ev b + x * ev (derivative b) = ev (derivative a) := by
  have eq : x.num * b = a * x.denom := by
    apply RatFunc.algebraMap_injective F
    change ev (_ * _) = ev (_ * _)
    rw [map_mul,map_mul,← den,← h]
    ring
  have g := congrArg (fun z => ev (derivative z)) eq
  simp only [derivative_mul,map_add,map_mul,← den,← h] at g
  apply mul_right_cancel₀ (nz x)
  unfold diff
  rw [add_mul,mul_right_comm,div_mul_cancel₀ _ (nz x)]
  linear_combination g

theorem diff_of (x : R) (a b : F[X]) (n : ev b ≠ 0)
    (h : x * ev b = ev a) (z : R)
    (e : z * ev b + x * ev (derivative b) = ev (derivative a)) :
    diff x = z :=
  mul_right_cancel₀ n (add_right_cancel ((calc_diff x a b h).trans e.symm))

theorem diff_add (x y : R) : diff (x+y) = diff x + diff y := by
  apply diff_of _ (x.num*y.denom+y.num*x.denom) (x.denom*y.denom)
    (by rw [map_mul]; exact mul_ne_zero (nz x) (nz y))
  · rw [map_add,map_mul,map_mul,map_mul,← den,← den]
    ring
  have p := calc_diff x _ _ (den x)
  have q := calc_diff y _ _ (den y)
  simp only [derivative_mul,map_add,map_mul,← p,← q,← den]
  ring

theorem diff_tmul (x : R) : diff (t*x) = x + t*diff x := by
  apply diff_of _ (X*x.num) x.denom (nz x)
  · rw [map_mul,mul_assoc,den]; rfl
  have p := calc_diff x _ _ (den x)
  rw [derivative_mul,derivative_X,map_add,map_mul,map_mul,map_one,← p,← den,t]
  ring

theorem diff_zero : diff 0 = 0 := by
  have h := diff_add 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show diff 0 + diff 0 = diff 0 + 0 by rw [← h,add_zero]))

end Binary425
end

noncomputable section
namespace Binary425
abbrev Out20 (K : Type) := Fin 4 × Fin 5 → K
def liftB {J S : Type} (x : J → S → F) (j : J) (s : S) : R := algebraMap F R (x j s)

end Binary425
end

/-! Dimension increments for adjoining the image of a subspace. -/
noncomputable section
namespace Binary425.Growth
open Module

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

def step (V : Submodule K E) (a b c : E →ₗ[K] E) :=
  V ⊔ V.map a ⊔ V.map b ⊔ V.map c

def pure (V : Submodule K E) (a b c : E →ₗ[K] E) :=
  step V a b c ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c

variable {A B C : Submodule K E} {f g : E →ₗ[K] E}

private theorem image_dim (B : Submodule K E) (f : E →ₗ[K] E) :
    finrank K (B.map f) + finrank K (B ⊓ f.ker : Submodule K E) = finrank K B := by
  have e : (f.domRestrict B).ker.map B.subtype = B ⊓ f.ker := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_add_finrank_ker]

theorem increment (A B : Submodule K E) (f : E →ₗ[K] E) :
    finrank K (A ⊔ B.map f : Submodule K E) +
      finrank K (B ⊓ A.comap f : Submodule K E) = finrank K A + finrank K B := by
  have e : (B ⊓ A.comap f : Submodule K E).map f = A ⊓ B.map f := by
    ext x
    constructor
    · rintro ⟨y,⟨m,h⟩,rfl⟩
      exact ⟨h,⟨y,m,rfl⟩⟩
    rintro ⟨h,y,m,rfl⟩
    exact ⟨y,⟨m,h⟩,rfl⟩
  have z : B ⊓ A.comap f ⊓ f.ker = B ⊓ f.ker := by
    ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨h,n⟩
    exact ⟨⟨h,Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp n]; exact A.zero_mem)⟩,n⟩
  have t := image_dim (B ⊓ A.comap f) f
  rw [e,z] at t
  have := image_dim B f
  have := Submodule.finrank_sup_add_finrank_inf_eq A (B.map f)
  omega

theorem bound (inc : C ≤ B) (small : C.map f ≤ A) :
    finrank K (A ⊔ B.map f : Submodule K E) + finrank K C ≤ finrank K A + finrank K B := by
  rw [← increment A B f]
  exact Nat.add_le_add_left
    (Submodule.finrank_mono (le_inf inc (Submodule.map_le_iff_le_comap.mp small))) _

theorem tight (inc : C ≤ B) (small : C.map f ≤ A)
    (large : finrank K A + finrank K B ≤ finrank K (A ⊔ B.map f : Submodule K E) + finrank K C) :
    B ⊓ A.comap f = C := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf inc (Submodule.map_le_iff_le_comap.mp small))
  have := increment A B f
  omega

omit [FiniteDimensional K E] in
theorem swap (h : Commute f g) (x : E) : f (g x) = g (f x) :=
  LinearMap.congr_fun h.eq x

omit [FiniteDimensional K E] in
theorem commute_map (h : Commute f g) (a : C.map g ≤ B) :
    (C.map f).map g ≤ B.map f := by
  rintro _ ⟨_,⟨x,m,rfl⟩,rfl⟩
  exact ⟨g x,a ⟨_,m,rfl⟩,swap h x⟩

end Binary425.Growth
end

/-! Commutativity transports the kernel of the first operator. -/
noncomputable section
namespace Binary425.Growth
open Module

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W L : Submodule K E} {a b c : E →ₗ[K] E}

omit [FiniteDimensional K E] in
theorem hits_first (ab : Commute a b) (av : V₁ = V ⊔ V.map a)
    (_i : V ≤ W) (bw : V.map b ≤ W) :
    (V ⊓ V.comap a : Submodule K E).map b ≤ W ⊓ W.comap a ∧
    V₁.map b ≤ W ⊔ W.map a := by
  constructor
  · rintro _ ⟨x,m,rfl⟩
    refine ⟨bw ⟨x,m.1,rfl⟩,Submodule.mem_comap.mpr ?_⟩
    rw [swap ab]
    exact bw ⟨a x,m.2,rfl⟩
  rw [av,Submodule.map_sup]
  exact sup_le (bw.trans le_sup_left) ((commute_map ab bw).trans le_sup_right)

end Binary425.Growth
end

/-! At equality some nonzero vector is sent back into the original space by all three operators. -/
noncomputable section
namespace Binary425.Growth
open Module

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W L : Submodule K E} {a b c : E →ₗ[K] E}

private theorem common_ordered (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (big : finrank K W + 3 ≤ finrank K (W ⊔ (V.map a).map a : Submodule K E))
    (cb : finrank K (V₁ ⊔ V.map c : Submodule K E) ≤ finrank K V₂)
    (dv : finrank K V = 5) (dw : finrank K W ≤ 11)
    (large : 20 ≤ finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔
      (V.map c).map c : Submodule K E)) :
    ∃ x ∈ V, x ≠ 0 ∧ a x ∈ V ∧ b x ∈ V ∧ c x ∈ V := by
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bW : V.map b ≤ W := by
    apply le_trans _ inc''
    rw [bv]; exact le_sup_right
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  have decr : finrank K W + finrank K V₁ ≤ finrank K V₂ + finrank K V₂ := by
    have z := Submodule.finrank_sup_add_finrank_inf_eq V₂ (V₁ ⊔ V.map c)
    rw [← sup_assoc,sup_eq_left.mpr inc',← cv] at z
    have l := Submodule.finrank_mono
      (le_inf inc' (le_sup_left (b:=V.map c)))
    omega
  have s : V₁.map b ≤ W ⊔ W.map a := by
    rw [av,Submodule.map_sup]
    exact sup_le (bW.trans le_sup_left) ((commute_map ab bW).trans le_sup_right)
  have t : V₂.map c ≤ W ⊔ W.map a ⊔ W.map b := by
    rw [bv,av,Submodule.map_sup,Submodule.map_sup]
    exact sup_le ((sup_le (cW.trans le_sup_left) ((commute_map ac cW).trans le_sup_right)).trans
      le_sup_left) ((commute_map bc cW).trans le_sup_right)
  have m := bound i aW
  have n := bound (inc'.trans inc'') s
  have o := bound inc'' t
  have r := Submodule.finrank_mono (sup_le_sup
    (sup_le_sup (sup_le_sup (le_refl W) (Submodule.map_mono (f:=a) aW))
      (Submodule.map_mono (f:=b) bW)) (Submodule.map_mono (f:=c) cW))
  have r₁ : finrank K V₁ ≤ 9 := by omega
  have p := increment V V a
  rw [← av] at p
  by_cases good : finrank K W + finrank K W ≤
      finrank K (W ⊔ W.map a : Submodule K E) + finrank K V
  · have ha := tight i aW good
    have pos : 0 < finrank K (V ⊓ V.comap a : Submodule K E) := by omega
    have := Module.finrank_pos_iff.mp pos
    obtain ⟨x,nx⟩ := exists_ne (0 : ↥(V ⊓ V.comap a : Submodule K E))
    refine ⟨x.val,x.property.1,fun h => nx (Subtype.ext h),x.property.2,?_,?_⟩
    · exact ha.le ((hits_first ab av i bW).1 ⟨x.val,x.property,rfl⟩)
    · exact ha.le ((hits_first ac av i cW).1 ⟨x.val,x.property,rfl⟩)
  -- The first step leaves at most one extra kernel dimension modulo V.
  -- Equality in the second step implies that b detects everything outside V₁.
  have lower := bound inc aW
  have first_map : W ⊔ V₁.map a = W ⊔ (V.map a).map a := by
    rw [av,Submodule.map_sup,← sup_assoc,sup_eq_left.mpr aW]
  rw [first_map] at lower
  have ta : V₁ ⊓ W.comap a = V := by
    apply tight inc aW
    rw [first_map]
    omega
  have tb := tight (inc'.trans inc'') s (by omega)
  let H := V ⊓ V.comap a
  let Q := W ⊓ W.comap a
  have vq : V ≤ Q := le_inf i (Submodule.map_le_iff_le_comap.mp aW)
  have aux : V ⊔ H.map b ≤ Q := sup_le vq (hits_first ab av i bW).1
  have cap := increment W W a
  have lim := Submodule.finrank_mono aux
  have q := increment V H b
  have pos : 0 < finrank K (H ⊓ V.comap b : Submodule K E) := by
    unfold Q H at lim
    unfold H at q ⊢
    omega
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨x,nx⟩ := exists_ne (0 : ↥(H ⊓ V.comap b : Submodule K E))
  refine ⟨x.val,x.property.1.1,fun h => nx (Subtype.ext h),x.property.1.2,x.property.2,?_⟩
  have cx : c x.val ∈ V₁ := by
    rw [← tb]
    refine ⟨cW ⟨_,x.property.1.1,rfl⟩,Submodule.mem_comap.mpr ?_⟩
    rw [swap bc]
    exact (cW.trans le_sup_left) ⟨_,x.property.2,rfl⟩
  exact ta.le ⟨cx,((hits_first ac av i cW).1 ⟨x.val,x.property.1,rfl⟩).2⟩

private theorem pick_first (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (big : finrank K (step V a b c) + 3 ≤
      finrank K (step V a b c ⊔ (V.map a).map a : Submodule K E))
    (dv : finrank K V = 5) (dw : finrank K (step V a b c) ≤ 11)
    (large : 20 ≤ finrank K (pure V a b c)) :
    ∃ x ∈ V, x ≠ 0 ∧ a x ∈ V ∧ b x ∈ V ∧ c x ∈ V := by
  rcases le_total (finrank K (V ⊔ V.map a ⊔ V.map c : Submodule K E))
    (finrank K (V ⊔ V.map a ⊔ V.map b : Submodule K E)) with e|e
  · exact common_ordered ab ac bc rfl rfl rfl big e dv dw large
  have s : step V a b c = step V a c b := sup_right_comm _ _ _
  have u : pure V a b c = pure V a c b := by rw [pure,pure,s]; exact sup_right_comm _ _ _
  rw [u] at large
  rw [s] at dw big
  obtain ⟨x,h,n,p,q,r⟩ := common_ordered ac ab bc.symm rfl rfl rfl big e dv dw large
  exact ⟨x,h,n,p,r,q⟩

theorem rigid (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (dv : finrank K V = 5) (dw : finrank K (step V a b c) ≤ 11)
    (large : 20 ≤ finrank K (pure V a b c)) :
    ∃ x ∈ V, x ≠ 0 ∧ a x ∈ V ∧ b x ∈ V ∧ c x ∈ V := by
  let W := step V a b c
  by_cases ha : finrank K W + 3 ≤ finrank K (W ⊔ (V.map a).map a : Submodule K E)
  · exact pick_first ab ac bc ha dv dw large
  by_cases hb : finrank K W + 3 ≤ finrank K (W ⊔ (V.map b).map b : Submodule K E)
  · have s : step V a b c = step V b a c := by unfold step; rw [sup_right_comm V]
    have u : pure V a b c = pure V b a c := by
      rw [pure,pure,s,sup_right_comm (step V b a c)]
    unfold W at hb
    rw [u] at large
    rw [s] at dw hb
    obtain ⟨x,h,n,p,q,r⟩ := pick_first ab.symm bc ac hb dv dw large
    exact ⟨x,h,n,q,p,r⟩
  have hc : finrank K W + 3 ≤ finrank K (W ⊔ (V.map c).map c : Submodule K E) := by
    have z (U Z : Submodule K E) (i : W ≤ U) :
        finrank K (U ⊔ Z : Submodule K E) + finrank K W ≤
        finrank K U + finrank K (W ⊔ Z : Submodule K E) := by
      have q := Submodule.finrank_sup_add_finrank_inf_eq U (W ⊔ Z)
      rw [← sup_assoc,sup_eq_left.mpr i] at q
      have p := Submodule.finrank_mono (le_inf i (le_sup_left (b:=Z)))
      omega
    have q := z (W ⊔ (V.map a).map a) ((V.map b).map b) le_sup_left
    have r := z (W ⊔ (V.map a).map a ⊔ (V.map b).map b) ((V.map c).map c)
      (le_sup_left.trans le_sup_left)
    change 20 ≤ finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔
      (V.map c).map c : Submodule K E) at large
    change finrank K W ≤ 11 at dw
    omega
  have s : step V a b c = step V c a b := by
    unfold step
    rw [sup_right_comm (V ⊔ V.map a : Submodule K E),sup_right_comm V]
  have u : pure V a b c = pure V c a b := by
    rw [pure,pure,s,sup_right_comm (step V c a b ⊔ (V.map a).map a : Submodule K E),
      sup_right_comm (step V c a b)]
  unfold W at hc
  rw [u] at large
  rw [s] at dw hc
  obtain ⟨x,h,n,p,q,r⟩ := pick_first ac.symm bc.symm ab hc dv dw large
  exact ⟨x,h,n,q,r,p⟩

end Binary425.Growth
end

/-! A linear combination nonzero on the joint support, and a basis for the normalized span. -/
noncomputable section
namespace Binary425
open Module
open scoped Classical

variable {K S : Type} [Field K] [Fintype S]

theorem avoid [Infinite K] (x y : S → K) :
    ∃ a : K, ∀ i : S, (x + a • y) i = 0 → x i = 0 ∧ y i = 0 := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i : S => -x i / y i))
  refine ⟨a,fun i z => ?_⟩
  change x i + a * y i = 0 at z
  by_cases zero : y i = 0
  · exact ⟨by simpa [zero] using z,zero⟩
  have e : a = -x i / y i := (eq_div_iff zero).mpr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans z))
  exact (ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)).elim

def pivot (X : Fin 4 → S → K) (a b c : K) :=
  X 0 + a • X 1 + b • X 2 + c • X 3

theorem pivot_exists [Infinite K] (X : Fin 4 → S → K)
    (active : ∀ i, ∃ j, X j i ≠ 0) :
    ∃ a b c : K, ∀ i : S, pivot X a b c i ≠ 0 := by
  obtain ⟨a,p⟩ := avoid (X 0) (X 1)
  obtain ⟨b,q⟩ := avoid (X 0 + a • X 1) (X 2)
  obtain ⟨c,r⟩ := avoid (X 0 + a • X 1 + b • X 2) (X 3)
  refine ⟨a,b,c,fun i z => ?_⟩
  obtain ⟨e,h3⟩ := r i z
  obtain ⟨f,h2⟩ := q i e
  obtain ⟨h0,h1⟩ := p i f
  obtain ⟨j,n⟩ := active i
  apply n
  fin_cases j <;> assumption

def times (x : S → K) : (S → K) →ₗ[K] (S → K) :=
  LinearMap.mulLeft K x

omit [Fintype S] in
theorem times_comm (x y : S → K) : Commute (times x) (times y) := by
  apply LinearMap.ext
  intro z
  change x * (y * z) = y * (x * z)
  exact mul_left_comm _ _ _

omit [Fintype S] in
theorem scale_sq [CharP K 2] (x y : S → K) (a : K) :
    (x + a • y)^2 = x^2 + a^2 • y^2 := by
  ext i
  simp only [Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_sq,show (2:K) = 0 by exact CharP.cast_eq_zero K 2,zero_mul,
    zero_mul,add_zero,mul_pow]

omit [Fintype S] in
theorem pivot_sq [CharP K 2] (X : Fin 4 → S → K) (a b c : K) :
    pivot X a b c ^ 2 = X 0^2 + a^2 • X 1^2 + b^2 • X 2^2 + c^2 • X 3^2 := by
  rw [pivot,scale_sq,scale_sq,scale_sq]

omit [Fintype S] in
theorem cancel_pivot {u : S → K} (hu : ∀ i, u i ≠ 0) (x y : S → K) :
    u * (x / u * y) = x * y := by
  ext i
  simp only [Pi.mul_apply,Pi.div_apply,← mul_assoc,mul_div_cancel₀ _ (hu i)]

omit [Fintype S] in
theorem cancel_square {u : S → K} (hu : ∀ i, u i ≠ 0) (x y : S → K) :
    u^2 * ((x / u)^2 * y) = x^2 * y := by
  rw [div_pow]
  exact cancel_pivot (u:=u^2) (fun i => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hu i)) _ _

end Binary425
end

/-! The first products cancel. The squared rows see the full output. -/
noncomputable section
namespace Binary425
open Module
open scoped Classical

variable {K S : Type} [Field K] [Fintype S]

def normalStep (H : Submodule K (S → K)) (X : Fin 4 → S → K) (u : S → K) :=
  Growth.step H (times (X 1 / u)) (times (X 2 / u)) (times (X 3 / u))

def normalPure (H : Submodule K (S → K)) (X : Fin 4 → S → K) (u : S → K) :=
  Growth.pure H (times (X 1 / u)) (times (X 2 / u)) (times (X 3 / u))

variable {X : Fin 4 → S → K} {B : Fin 5 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 5 → K)} {u : S → K} {a b c : K}

omit [Fintype S] in
theorem normal_inc (H : Submodule K (S → K)) (X : Fin 4 → S → K) (u : S → K) :
    H ≤ normalPure H X u := by
  unfold normalPure Growth.pure Growth.step
  exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans
    (le_sup_left.trans (le_sup_left.trans le_sup_left))))

omit [Fintype S] in
theorem mul_row [CharP K 2] {H : Submodule K (S → K)} (hu : ∀ i, pivot X a b c i ≠ 0)
    (j : Fin 4) {y : S → K} (hy : y ∈ H) :
    (X j / pivot X a b c)^2 * y ∈ normalPure H X (pivot X a b c) := by
  let u := pivot X a b c
  let T := normalPure H X u
  have inc : H ≤ T := normal_inc _ _ _
  have row (l : Fin 4) (p : (H.map (times (X l/u))).map (times (X l/u)) ≤ T) :
      (X l/u)^2*y ∈ T := by
    rw [sq,mul_assoc]
    exact p (Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩)
  have m1 := row 1 (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have m2 := row 2 (le_sup_right.trans le_sup_left)
  have m3 := row 3 le_sup_right
  fin_cases j
  · have h0 : (X 0/u)^2*y + a^2 • ((X 1/u)^2*y) + b^2 • ((X 2/u)^2*y) +
        c^2 • ((X 3/u)^2*y) = y := by
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,Pi.div_apply,smul_eq_mul,div_pow]
      have he := congrFun (pivot_sq X a b c) i
      simp only [Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
      change (u i)^2 = _ at he
      have h := hu i
      change u i ≠ 0 at h
      field_simp
      rw [← he,mul_comm]
    have t3 := (T.add_mem_iff_left (T.smul_mem (c^2) m3)).mp
      (h0.symm ▸ inc hy : _ + c^2 • ((X 3/u)^2*y) ∈ T)
    have t2 := (T.add_mem_iff_left (T.smul_mem (b^2) m2)).mp t3
    exact (T.add_mem_iff_left (T.smul_mem (a^2) m1)).mp t2
  · exact m1
  · exact m2
  exact m3

end Binary425
end

/-! Count the available columns by projecting to one row or to all twenty outputs. -/
noncomputable section
namespace Binary425
open Module
open scoped Classical

variable {K S : Type} [Field K] [Fintype S]

def words (D : Submodule K (S → K)) (B : Fin 5 → S → K) :=
  D ⊔ Submodule.span K (Set.range B)

omit [Fintype S] in
theorem words_mem (B : Fin 5 → S → K) (D : Submodule K (S → K)) (i : Fin 5) :
    B i ∈ words D B :=
  (show Submodule.span K (Set.range B) ≤ words D B from le_sup_right)
    (Submodule.subset_span (Set.mem_range_self i))

omit [Fintype S] in
theorem single_surjective {J E : Type} [Fintype J] [AddCommGroup E] [Module K E]
    [DecidableEq J] (A : E →ₗ[K] (J → K))
    (h : ∀ j : J, ∃ x, A x = Pi.single j 1) : Function.Surjective A := by
  choose f g using h
  intro y
  refine ⟨∑ j, y j • f j,?_⟩
  rw [map_sum]
  ext k
  simp [map_smul,g,Finset.sum_apply,Pi.single_apply]

theorem room_for_output {J : Type} [Fintype J] (A : (S → K) →ₗ[K] (J → K))
    (H : Submodule K (S → K)) (sur : Function.Surjective (A.domRestrict H)) :
    Fintype.card J + finrank K (H ⊓ A.ker : Submodule K (S → K)) = finrank K H := by
  have eq : (A.domRestrict H).ker.map H.subtype = H ⊓ A.ker := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact ⟨y.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  have q := (A.domRestrict H).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi] at q

variable {X : Fin 4 → S → K} {B : Fin 5 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 5 → K)} {u : S → K} {a b c : K}

theorem words_dim
    (zero : ∀ j, ∀ d ∈ D, P (X j^2*d) = 0)
    (paid : ∀ j k, P (X j^2 * B k) = Pi.single (j,k) 1) :
    finrank K D + 5 ≤ finrank K (words D B) := by
  let J : Out20 K →ₗ[K] (Fin 5 → K) :=
    LinearMap.pi fun k => LinearMap.proj (0,k)
  let A := J.comp (P.comp (times (X 0^2)))
  have sur : Function.Surjective (A.domRestrict (words D B)) := by
    apply single_surjective
    intro j
    refine ⟨⟨B j,words_mem B D j⟩,?_⟩
    change J (P (X 0^2*B j)) = _
    rw [paid]
    ext i
    simp [J,Pi.single_apply]
  have eq := room_for_output _ _ sur
  have inc : D ≤ (words D B ⊓ A.ker : Submodule K (S → K)) := by
    apply le_inf le_sup_left
    intro x m
    change J (P (X 0^2*x)) = 0
    rw [zero _ _ m,map_zero]
  rw [Fintype.card_fin] at eq
  have := Submodule.finrank_mono inc
  omega

end Binary425
end

/-! After normalization the first products lie in the kernel of a surjective map. -/
noncomputable section
namespace Binary425
open Module
open scoped Classical

variable {K S : Type} [Field K] [Fintype S]

variable {X : Fin 4 → S → K} {B : Fin 5 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 5 → K)} {u : S → K} {a b c : K}

omit [Fintype S] in
theorem null_words
    (zero : ∀ j, ∀ d ∈ D, P (X j*d) = 0)
    (cancel : ∀ j k, P (X j * B k) = 0)
    (j : Fin 4) : ∀ y ∈ words D B, P (X j*y) = 0 := by
  have h : words D B ≤ (P.comp (times (X j))).ker := by
    refine sup_le (fun d m => zero j d m) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k,rfl⟩
    exact cancel _ _
  exact fun _ m => h m

theorem step_dim
    (zero : ∀ j, ∀ d ∈ D, P (X j*d) = 0)
    (cancel : ∀ j k, P (X j * B k) = 0)
    (paid : ∀ j k, P (X j^2 * B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot X a b c i ≠ 0) :
    finrank K (normalStep (words D B) X (pivot X a b c)) + 20 ≤ Fintype.card S := by
  let u := pivot X a b c
  let A := P.comp (times u)
  have sur : Function.Surjective A := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨(X j^2 / u) * B k,?_⟩
    change P (u*(X j^2 / u * B k)) = _
    rw [cancel_pivot hu,paid]
  have d := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at d
  have null := null_words zero cancel
  have main : words D B ≤ A.ker := by
    intro y m
    change P ((X 0 + a • X 1 + b • X 2 + c • X 3)*y) = 0
    simp only [add_mul,smul_mul_assoc,map_add,map_smul,null _ _ m,smul_zero,add_zero]
  have nxt (j : Fin 4) : (words D B).map (times (X j/u)) ≤ A.ker := by
    rintro _ ⟨y,m,rfl⟩
    change P (u*(X j/u*y)) = 0
    rw [cancel_pivot hu,null _ _ m]
  have inc : normalStep (words D B) X (pivot X a b c) ≤ A.ker :=
    sup_le (sup_le (sup_le main (nxt 1)) (nxt 2)) (nxt 3)
  have := Submodule.finrank_mono inc
  omega

omit [Fintype S] in
theorem pivot_blank [CharP K 2] (zero : ∀ j, ∀ d ∈ D, P (X j^2*d) = 0)
    (a b c : K) :
    D ≤ (P.comp (times (pivot X a b c ^ 2))).ker := by
  intro y m
  change P (pivot X a b c ^ 2 * y) = 0
  rw [pivot_sq]
  simp only [add_mul,smul_mul_assoc,map_add,map_smul,zero _ _ m,smul_zero,add_zero]

end Binary425
end

/-! A formula of length at most 25 would identify the two spaces up to scaling. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {K S : Type} [Field K] [Fintype S]
variable {X : Fin 4 → S → K} {B : Fin 5 → S → K} {P : (S → K) →ₗ[K] Out20 K} {a b c : K}

omit [Fintype S] in
theorem words_upper (B : Fin 5 → S → K) : finrank K (words ⊥ B) ≤ 5 := by
  rw [words,bot_sup_eq]
  let T : (Fin 5 → K) →ₗ[K] (S → K) :=
    { toFun := fun r => ∑ j, r j • B j
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have le : Submodule.span K (Set.range B) ≤ T.range := by
    intro x hx
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have m := T.finrank_range_le
  rw [finrank_pi,Fintype.card_fin] at m
  exact (Submodule.finrank_mono le).trans m

theorem common [CharP K 2]
    (cancel : ∀ j k, P (X j*B k) = 0)
    (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot X a b c i ≠ 0) (lim : Fintype.card S ≤ 31) :
    ∃ (l : S → K) (G : Fin 4 → Fin 5 → K),
      (∃ i, G i ≠ 0) ∧ ∀ j, ∑ k, G j k • B k = l * X j := by
  let H := words ⊥ B
  let u := pivot X a b c
  let W := normalStep H X u
  let Z := normalPure H X u
  let A := P.comp (times (u^2))
  have upper : finrank K W + 20 ≤ Fintype.card S :=
    step_dim (D:=⊥) (by simp) cancel paid hu
  have lower : finrank K H = 5 := by
    have h : finrank K (⊥ : Submodule K (S → K)) + 5 ≤ finrank K H :=
      words_dim (by simp) paid
    exact le_antisymm (words_upper B) (by omega)
  have sur : Function.Surjective (A.domRestrict Z) := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨⟨_,mul_row hu j (words_mem B ⊥ k)⟩,?_⟩
    change P (u^2 * ((X j/u)^2 * B k)) = _
    rw [cancel_square hu,paid]
  have room := room_for_output _ _ sur
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at room
  have w : finrank K W ≤ 11 := by omega
  have z : 20 ≤ finrank K Z := by omega
  obtain ⟨x,mx,nx,p,q,r⟩ := Growth.rigid H (times (X 1/u)) (times (X 2/u)) (times (X 3/u))
    (times_comm _ _) (times_comm _ _) (times_comm _ _) lower w z
  let l := x / u
  have id : l * u = x := by
    ext i
    exact div_mul_cancel₀ (x i) (hu i)
  have xl (j) : l * X j = times (X j/u) x := by
    change x/u * X j = X j/u * x
    ext i
    simp only [Pi.mul_apply, Pi.div_apply]
    ring
  have e : l * X 0 + a • (l * X 1) + b • (l * X 2) + c • (l * X 3) = x := by
    simpa only [u,pivot,mul_add,mul_smul_comm] using id
  rw [← xl] at p q r
  have all (j) : l * X j ∈ H := by
    fin_cases j
    · rw [← e] at mx
      exact (H.add_mem_iff_left (H.smul_mem a p)).mp
        ((H.add_mem_iff_left (H.smul_mem b q)).mp ((H.add_mem_iff_left (H.smul_mem c r)).mp mx))
    · exact p
    · exact q
    exact r
  simp only [H,words,bot_sup_eq,Submodule.mem_span_range_iff_exists_fun] at all
  choose G g using all
  refine ⟨l,G,?_,g⟩
  by_contra! n
  simp only [n,Pi.zero_apply,zero_smul,sum_const_zero] at g
  apply nx
  rw [← e,← g,← g,← g,← g]
  simp

end Binary425
end

/-! The scaled generators are independent, by independence after squaring. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {K S : Type} [Field K]
variable {X : Fin 4 → S → K} {B : Fin 5 → S → K} {P : (S → K) →ₗ[K] Out20 K} {a b c : K}

variable {l : S → K} {G : Fin 4 → Fin 5 → K}

theorem eval_row (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (g : ∀ j, ∑ k, G j k • B k = l * X j) (i j x : Fin 4) (y : Fin 5) :
    P (X i^2 * (l * X j)) (x,y) = if x = i then G j y else 0 := by
  rw [← g]
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,paid,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply,Prod.mk.injEq]
  by_cases e : x = i <;> simp [e]

theorem independent [CharP K 2]
    (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (g : ∀ j, ∑ k, G j k • B k = l * X j)
    (nz : ∃ i, G i ≠ 0) : LinearIndependent K G := by
  obtain ⟨p,n⟩ := nz
  obtain ⟨q,hq⟩ := Function.ne_iff.mp n
  change G p q ≠ 0 at hq
  apply Fintype.linearIndependent_iff.mpr
  intro r h j
  have z : ∑ i, r i • (l*X i) = 0 := by
    simp only [← g,smul_sum,smul_smul]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    have := congrFun h k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at this
    rw [← sum_smul,this,zero_smul]
  have w : ∑ i, (r i)^2 • (X i^2 * (l * X p)) = 0 := by
    ext x
    by_cases e : l x = 0
    · simp [Finset.sum_apply,e]
    have v : (∑ i, r i * X i x) = 0 := by
      have f := congrFun z x
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Pi.zero_apply] at f
      apply (mul_eq_zero.mp (show l x * ∑ i, r i * X i x = 0 from ?_)).resolve_left e
      rw [mul_sum,← f]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    have u := congrArg (frobenius K 2) v
    simp only [map_sum,map_zero,frobenius_def,mul_pow] at u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply,
      Pi.zero_apply,← mul_assoc,← sum_mul,u,zero_mul]
  have f := congrFun (congrArg P w) (j,q)
  simp only [map_zero,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    eval_row paid g,Pi.zero_apply] at f
  simp [eq_comm,hq] at f
  exact by_contra fun n => pow_ne_zero 2 n f.symm

end Binary425
end

/-! Differentiating a common rescaling recovers the six alternating products. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {S : Type}
variable {X X' : Fin 4 → S → R} {B B' : Fin 5 → S → R} {l : S → R} {G : Fin 4 → Fin 5 → R}
variable {P : (S → R) →ₗ[R] Out20 R}

def slope {J : Type} (X X' : J → S → R) : Prop :=
  ∀ i s v, diff (v * X i s) = diff v * X i s + v * X' i s

theorem mixed_slope {J : Type} (a b : J → S → F) :
    slope (mixed t a b) (fun i s => algebraMap F R (b i s)) := by
  intro i s v
  have pair : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases pair (a i s) with h|h <;> rcases pair (b i s) with k|k <;>
    simp [mixed,h,k,diff_zero,mul_add,diff_add,mul_comm v t,diff_tmul] <;> ring

theorem diff_sum (g : Fin 5 → R) : diff (∑ i, g i) = ∑ i, diff (g i) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,diff_add]

theorem derived (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (j : Fin 4) :
    (diff ∘ l) * X j + l * X' j =
      (∑ k, diff (G j k) • B k) + ∑ k, G j k • B' k := by
  ext s
  have h := congrArg diff (congrFun (g j) s)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,diff_sum,
    hx _ _ _,hb _ _ _,sum_add_distrib] at h
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
    Pi.add_apply] using h.symm

def readRow (K : Type) [Field K] (x : Fin 4) : Out20 K →ₗ[K] (Fin 5 → K) :=
  LinearMap.pi fun y => LinearMap.proj (x,y)

theorem plain_row (paid : ∀ j k, P (X j*B k) = Pi.single (j,k) 1)
    (i x : Fin 4) (v : Fin 5 → R) :
    readRow R x (P (X i * ∑ k, v k • B k)) = if x = i then v else 0 := by
  ext y
  change P (X i * ∑ k, v k • B k) (x,y) = _
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,paid,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply,Prod.mk.injEq]
  by_cases e : x = i <;> simp [e]

theorem polar_row (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (i j x : Fin 4) :
    readRow R x (P ((diff ∘ l) * (X i * X j))) =
      (if x = i then G j else 0) - (if x = j then G i else 0) := by
  have h := congrArg (fun y => readRow R x (P (X i * y))) (derived g hx hb j)
  have e : X i * ((diff ∘ l) * X j) = (diff ∘ l) * (X i * X j) := mul_left_comm _ _ _
  have d : X i * (l * X' j) = X' j * (∑ k, G i k • B k) := by rw [g]; ac_rfl
  have z : P (X i * ∑ k, diff (G j k) • B k) = 0 := by
    simp only [mul_sum,mul_smul_comm,map_sum,map_smul,cancel,smul_zero,sum_const_zero]
  simp only [mul_add,map_add,e,d,z,zero_add] at h
  rw [plain_row db, plain_row dx] at h
  exact eq_sub_of_add_eq h

end Binary425
end

/-! Six off-diagonal outputs and four independent squares cost ten dimensions. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {S : Type} [Fintype S]
variable {X X' : Fin 4 → S → R} {B B' : Fin 5 → S → R} {l : S → R} {G : Fin 4 → Fin 5 → R}
variable {P Q : (S → R) →ₗ[R] Out20 R}
variable {D : Fin 4 → (Fin 5 → R) →ₗ[R] R}

abbrev Above := {p : Fin 4 × Fin 4 // p.1 < p.2}

def offDiag (P : (S → R) →ₗ[R] Out20 R) (l : S → R)
    (D : Fin 4 → (Fin 5 → R) →ₗ[R] R) : (S → R) →ₗ[R] (Above → R) :=
  LinearMap.pi fun p => (D p.val.2).comp
    ((readRow R p.val.1).comp (P.comp (times (diff ∘ l))))

omit [Fintype S] in
theorem off_diag (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (d : ∀ i j, D i (G j) = if i = j then 1 else 0)
    (i j : Fin 4) (le : i ≤ j) (p : Above) :
    offDiag P l D (X i * X j) p = if p.val = (i,j) then 1 else 0 := by
  obtain ⟨⟨x,y⟩,lt⟩ := p
  change x < y at lt
  change D y (readRow R x (P ((diff ∘ l) * (X i * X j)))) =
    if (x,y) = (i,j) then 1 else 0
  rw [polar_row g hx hb cancel dx db, map_sub]
  simp only [Prod.mk.injEq,apply_ite (D y),d,map_zero]
  split_ifs <;> first | omega | simp_all

end Binary425
end

namespace Binary425
open Module Submodule

/-- Complete the family with one coordinate vector and read the five dual coordinates. -/
theorem dual {K : Type} [Field K] {G : Fin 4 → Fin 5 → K} (ind : LinearIndependent K G) :
    ∃ (D : Fin 4 → (Fin 5 → K) →ₗ[K] K) (α : (Fin 5 → K) →ₗ[K] K) (k : Fin 5),
      (∀ i j, D i (G j) = if i = j then 1 else 0) ∧
      (∀ j, α (G j) = 0) ∧ α (Pi.single k 1) = 1 := by
  have h : ∃ k : Fin 5, Pi.single k 1 ∉ span K (Set.range G) := by
    by_contra! all
    have eq : span K (Set.range G) = ⊤ := by
      apply top_unique
      rw [← (Pi.basisFun K (Fin 5)).span_eq]
      apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [Pi.basisFun_apply]
      exact all i
    have := finrank_span_eq_card ind
    rw [eq,finrank_top,finrank_pi] at this
    simp at this
  obtain ⟨k,hk⟩ := h
  let b := basisOfLinearIndependentOfCardEqFinrank (ind.option hk) (by simp)
  have e (i : Fin 4) : b (some i) = G i := by
    rw [show ⇑b = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
    rfl
  have z : b none = Pi.single k 1 := by
    rw [show ⇑b = _ from coe_basisOfLinearIndependentOfCardEqFinrank _ _]
    rfl
  refine ⟨fun i => b.coord (some i), b.coord none, k, ?_, ?_, ?_⟩
  · intro i j
    rw [← e j]
    simp [Basis.coord_apply, Finsupp.single_apply]
  · intro j
    rw [← e j]
    simp [Basis.coord_apply]
  · rw [← z]
    simp [Basis.coord_apply]

end Binary425

/-! The ten products of the common rescaling. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {S : Type} [Fintype S]
variable {X X' : Fin 4 → S → R} {B B' : Fin 5 → S → R}
variable {l : S → R} {G : Fin 4 → Fin 5 → R}
variable {P Q : (S → R) →ₗ[R] Out20 R}
variable {D : Fin 4 → (Fin 5 → R) →ₗ[R] R}

def doubles (X : Fin 4 → S → R) (l : S → R) :=
  Submodule.span R (Set.range fun p : Fin 4 × Fin 4 => l * X p.1 * X p.2)

omit [Fintype S] in
theorem pair_mem (i j : Fin 4) : l * X i * X j ∈ doubles X l :=
  Submodule.subset_span ⟨(i,j), rfl⟩

omit [Fintype S] in
theorem null_pair (g : ∀ j, ∑ k, G j k • B k = l * X j)
    (zero : ∀ j k, Q (X j*B k) = 0) :
    doubles X l ≤ Q.ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  change Q (l * X i * X j) = 0
  rw [← g,mul_comm]
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,zero,smul_zero,sum_const_zero]

theorem ten (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (paid : ∀ j k, Q (X j^2*B k) = Pi.single (j,k) 1)
    (d : ∀ i j, D i (G j) = if i = j then 1 else 0) :
    10 ≤ finrank R (doubles X l) := by
  let H := doubles X l
  let T := (offDiag P l D).comp (times l⁻¹)
  let U := H ⊓ T.ker
  have off_value (i j : Fin 4) (le : i ≤ j) (p : Above) :
      T (l * X i * X j) p = if p.val = (i,j) then 1 else 0 := by
    rw [← off_diag g hx hb cancel dx db d i j le p]
    change D _ (readRow R _ (P ((diff ∘ l) * (l⁻¹ * (l * X i * X j))))) =
      D _ (readRow R _ (P ((diff ∘ l) * (X i * X j))))
    have eq : (diff ∘ l) * (l⁻¹ * (l * X i * X j)) = (diff ∘ l) * (X i * X j) := by
      ext s
      by_cases h : l s = 0
      · simp [h,diff_zero]
      simp only [Pi.mul_apply, Pi.inv_apply,Function.comp_apply]
      rw [← mul_assoc (l s)⁻¹,← mul_assoc (l s)⁻¹,inv_mul_cancel₀ h,one_mul]
    rw [eq]
  have sqr (i : Fin 4) : l * X i * X i ∈ U := by
    refine ⟨pair_mem _ _, LinearMap.mem_ker.mpr ?_⟩
    ext p
    rw [off_value _ _ le_rfl]
    have n : p.val ≠ (i,i) := by
      intro e
      have := p.property
      rw [e] at this
      exact lt_irrefl _ this
    simp [n]
  have off : Function.Surjective (T.domRestrict H) := by
    apply single_surjective
    rintro ⟨⟨i,j⟩,lt⟩
    refine ⟨⟨_,pair_mem i j⟩,?_⟩
    ext p
    change T (l * X i * X j) p = _
    rw [off_value i j (le_of_lt lt), Pi.single_apply]
    simp only [Subtype.ext_iff]
  let diag : (S → R) →ₗ[R] (Fin 4 → R) :=
    LinearMap.pi fun i => (D 0).comp ((readRow R i).comp (Q.comp (times (X 0))))
  have ds : Function.Surjective (diag.domRestrict U) := by
    apply single_surjective
    intro i
    refine ⟨⟨_,sqr i⟩,?_⟩
    ext x
    change D 0 (readRow R x (Q (X 0 * (l * X i * X i)))) = _
    have eq : readRow R x (Q (X 0 * (l * X i * X i))) = if x = i then G 0 else 0 := by
      ext y
      change Q (X 0 * (l * X i * X i)) (x,y) = _
      rw [show X 0 * (l * X i * X i) = X i^2 * (l * X 0) by ring, eval_row paid g]
      split <;> rfl
    rw [eq]
    simp [d,apply_ite (D 0),Pi.single_apply]
  have two := room_for_output _ _ off
  have four := room_for_output _ _ ds
  rw [show Fintype.card Above = 6 by decide] at two
  rw [Fintype.card_fin] at four
  change 6 + finrank R U = finrank R (doubles X l) at two
  omega
end Binary425
end

/-
A fifth input supplies at least two extra quadratic products.
Cubic products give a scalar alternating three-form for each output functional.
-/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical

def combo {K S : Type} [Field K] (A : Fin 4 → S → K) :
    (Fin 4 → K) →ₗ[K] (S → K) where
  toFun r := ∑ i, r i • A i
  map_add' _ _ := by simp [add_smul,sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum,mul_smul]

namespace Cubic

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]
abbrev Four (K : Type) := Fin 4 → K
abbrev Form (K : Type) [Field K] := Four K →ₗ[K] K

private theorem vec_double [CharP K 2] (z : W) : z + z = 0 := by
  rw [← one_smul K z, ← add_smul, CharTwo.add_self_eq_zero, zero_smul]

private theorem sq_add {S : Type} [CharP K 2] (x y : S → K) : (x+y)^2 = x^2 + y^2 := by
  ext i
  exact add_pow_char (x i) (y i) 2

private theorem missing [CharP K 2] (A : Four K →ₗ[K] W)
    (small : finrank K A.range ≤ 1) :
    ∃ y : Four K, ∀ z : Four K, ∃ c : K, A (z + c • y) = 0 := by
  obtain ⟨u,h⟩ := finrank_le_one_iff.mp small
  obtain ⟨y,rfl⟩ := A.surjective_rangeRestrict u
  refine ⟨y,fun z => ?_⟩
  obtain ⟨c,hc⟩ := h (A.rangeRestrict z)
  have q : c • A y = A z := congrArg Subtype.val hc
  exact ⟨c,by rw [map_add,map_smul,q,vec_double (K:=K)]⟩

private def proj (i : Fin 4) : Form K := LinearMap.proj i

private theorem missing_coord [CharP K 2] (A : Four K →ₗ[K] W)
    (small : finrank K A.range ≤ 1) (M : Form K →ₗ[K] Four K) :
    ∃ i : Fin 4, ∀ j : Fin 4, ∃ c : K, A (M (proj j + c • proj i)) = 0 := by
  by_cases h : ∀ i, A (M (proj i)) = 0
  · exact ⟨0,fun j => ⟨0,by simp [h]⟩⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  have n : A.rangeRestrict (M (proj i)) ≠ 0 := fun eq => hi (congrArg Subtype.val eq)
  have : Nontrivial A.range := ⟨_,_,n⟩
  have pos : 0 < finrank K A.range := finrank_pos_iff.mpr this
  refine ⟨i,fun j => ?_⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ n).mp (show finrank K A.range = 1 by omega)
    (A.rangeRestrict (M (proj j)))
  have q : c • A (M (proj i)) = A (M (proj j)) := congrArg Subtype.val hc
  exact ⟨c,by rw [map_add,map_smul,map_add,map_smul,q,vec_double (K:=K)]⟩

/-- The mixed terms in the cubic identity have distinct powers of the scalar. -/
private theorem polar [CharP K 2] [Infinite K] (A : Four K →ₗ[K] W) (M : Form K →ₗ[K] Four K)
    (zero : ∀ f, A (M f) = 0 → f (M f ^ 2) = 0)
    (f g : Form K) (hf : A (M f) = 0) (hg : A (M g) = 0) : g (M f ^ 2) = 0 := by
  have all (c : K) : c^2 * g (M f ^ 2) + c * f (M g ^ 2) = 0 := by
    have hc := zero (g+c • f) (by rw [map_add,map_smul,map_add,map_smul,hf,hg,smul_zero,zero_add])
    rw [map_add,map_smul,sq_add,smul_pow,LinearMap.add_apply,LinearMap.smul_apply,
      map_add,map_smul,zero g hg,map_add,map_smul,zero f hf,smul_zero,add_zero,zero_add] at hc
    exact hc
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  simp only [mem_insert,mem_singleton,not_or] at hc
  have id := all 1
  rw [one_pow,one_mul,one_mul] at id
  have e : c * (c-1) * g (M f ^ 2) = 0 := by
    calc
      _ = (c^2 * g (M f ^ 2) + c * f (M g ^ 2)) - c * (g (M f ^ 2) + f (M g ^ 2)) := by ring
      _ = 0 := by rw [all,id,mul_zero,sub_zero]
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero hc.1 (sub_ne_zero.mpr hc.2))

/-- If the quotient map A has rank at most one, choose y completing its kernel
and one coordinate functional completing the kernel of A ∘ M. A functional f
is then determined by A(Mf), that one coordinate of Mf and f(y²). This would
embed the four-dimensional dual into a space of dimension at most three. -/
private theorem rank [CharP K 2] [Infinite K]
    (A : Four K →ₗ[K] W) (M : Form K →ₗ[K] Four K)
    (diag : ∀ f, A (M f) = 0 → f (M f ^ 2) = 0)
    (ann : ∀ f, M f = 0 → ∀ y, A y = 0 → f (y ^ 2) = 0) :
    2 ≤ finrank K A.range := by
  by_contra! h
  obtain ⟨y,hy⟩ := missing A (by omega)
  obtain ⟨i,hi⟩ := missing_coord A (by omega) M
  let L := (A.rangeRestrict.comp M).prod
    (((proj i).comp M).prod (Dual.eval K (Four K) (y^2)))
  have inj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro f e
    have n : A (M f) = 0 := congrArg (fun z => z.1.val) e
    have p : proj i (M f) = (0:K) := congrArg (fun z => z.2.1) e
    have s : f (y^2) = 0 := congrArg (fun z => z.2.2) e
    have m : M f = 0 := by
      ext j
      obtain ⟨c,hc⟩ := hi j
      have q := polar A M diag f (proj j + c • proj i) n hc
      rw [LinearMap.add_apply,LinearMap.smul_apply] at q
      change (M f j)^2 + c • (M f i)^2 = 0 at q
      change M f i = 0 at p
      rw [p,zero_pow (by decide : 2 ≠ 0),smul_zero,add_zero] at q
      exact sq_eq_zero_iff.mp q
    have van (z) : f (z ^ 2) = 0 := by
      obtain ⟨c,hc⟩ := hy z
      have hz := ann f m _ hc
      rw [sq_add,smul_pow,map_add,map_smul,s,smul_zero,add_zero] at hz
      exact hz
    apply LinearMap.ext
    intro z
    have ez : ∑ j, z j • (Pi.single j (1:K) : Four K)^2 = z := by
      ext j
      simp [Finset.sum_apply, Pi.pow_apply, Pi.single_apply]
    suffices f (∑ j, z j • (Pi.single j (1:K) : Four K)^2) = 0 by rw [ez] at this; exact this
    simp only [map_sum,map_smul,van,smul_zero,sum_const_zero]
  have size := LinearMap.finrank_le_finrank_of_injective inj
  change finrank K (Four K →ₗ[K] K) ≤ finrank K (A.range × K × K) at size
  rw [finrank_linearMap,finrank_prod,finrank_prod,finrank_self,finrank_pi,Fintype.card_fin] at size
  omega

variable {S : Type}
variable (X : Fin 4 → S → K) (l x : S → K) (P : (S → K) →ₗ[K] Four K)

/-- The four values on the triples, indexed by the missing basis vector. -/
private def slice : Fin 4 → Four K :=
  ![P (l * X 1 * X 2 * X 3), P (l * X 0 * X 2 * X 3),
    P (l * X 0 * X 1 * X 3), P (l * X 0 * X 1 * X 2)]

private def radical : Form K →ₗ[K] Four K :=
  LinearMap.pi fun i => Dual.eval K (Four K) (slice X l P i)

/-- In Fin 4 the sum of all four indices is 2. -/
private def alt (v : Four K) (i j k : Fin 4) : K :=
  if i=j ∨ i=k ∨ j=k then 0 else v (2-i-j-k)

/-- The vector of complementary triple values is in the radical. -/
private theorem contract [CharP K 2] (v : Four K) (i j : Fin 4) :
    ∑ k, v k * alt v i j k = 0 := by
  have add (a b : K) : a*b + b*a = 0 := by rw [mul_comm b,CharTwo.add_self_eq_zero]
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_four,alt]
  all_goals exact add _ _

private theorem entry (zero : ∀ i j, P (l * X i ^ 2 * X j) = 0)
    (f : Form K) (i j k : Fin 4) :
    f (P (l * X i * X j * X k)) = alt (radical X l P f) i j k := by
  unfold alt
  split
  · rename_i h
    rcases h with rfl|rfl|rfl
    · rw [mul_assoc l,← sq,zero,map_zero]
    · rw [mul_right_comm _ (X j),mul_assoc l,← sq,zero,map_zero]
    · rw [mul_assoc (l*X i),← sq,mul_right_comm l,zero,map_zero]
  · rename_i h
    change f _ = f (slice X l P (2-i-j-k))
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals try exact False.elim (h (by decide))
    all_goals norm_num [slice]
    all_goals (congr 2; ring)

private theorem square [CharP K 2] (paid : ∀ i, P (x * X i ^ 2) = Pi.single i 1)
    (y : Four K) : P (x * combo X y ^ 2) = y ^ 2 := by
  have sqr : combo X y ^ 2 = ∑ i, y i ^ 2 • X i ^ 2 := by
    change (∑ i, y i • X i)^2 = _
    ext s
    simp only [Pi.pow_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_pow_char]
    simp only [mul_pow]
  rw [sqr]
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,paid]
  ext i
  simp [Pi.single_apply]

/-- Multiply the quadratic relation by the same linear form once more. -/
private theorem kill [CharP K 2] (zero : ∀ i j, P (l * X i ^ 2 * X j) = 0)
    (paid : ∀ i, P (x * X i ^ 2) = Pi.single i 1) (f : Form K) (y : Four K)
    (mem : combo (fun i => x * X i) y ∈
      Submodule.span K (Set.range fun p : Fin 4 × Fin 4 => l * X p.1 * X p.2))
    (van : ∀ i j, ∑ k, y k * alt (radical X l P f) i j k = 0) :
    f (y ^ 2) = 0 := by
  let L : (S → K) →ₗ[K] K :=
    f.comp (P.comp (LinearMap.mulRight K (combo X y)))
  have span : Submodule.span K (Set.range fun p : Fin 4 × Fin 4 => l * X p.1 * X p.2) ≤
      L.ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change f (P (l * X i * X j * ∑ k, y k • X k)) = 0
    simp only [mul_sum,mul_smul_comm,map_sum,map_smul,smul_eq_mul,entry X l P zero]
    exact van i j
  have h := span mem
  change f (P (combo (fun i => x * X i) y * combo X y)) = 0 at h
  have mul : combo (fun i => x * X i) y = x * combo X y := by
    change (∑ k, y k • (x * X k)) = x * (∑ k, y k • X k)
    rw [mul_sum]
    simp only [mul_smul_comm]
  rw [mul,mul_assoc,← sq,square X x P paid] at h
  exact h

end Cubic

/-- A fifth direction contributes at least two dimensions beyond the symmetric square. -/
theorem cubic {K S : Type} [Field K] [Infinite K] [CharP K 2] [Fintype S]
    (X : Fin 4 → S → K) (l x : S → K) (P : (S → K) →ₗ[K] (Fin 4 → K))
    (zero : ∀ i j, P (l * X i ^ 2 * X j) = 0)
    (paid : ∀ i, P (x * X i ^ 2) = Pi.single i 1) :
    let W := Submodule.span K (Set.range fun p : Fin 4 × Fin 4 => l * X p.1 * X p.2)
    2 ≤ finrank K (LinearMap.range (W.mkQ.comp (combo (fun i => x * X i)))) := by
  intro W
  apply Cubic.rank _ (Cubic.radical X l P)
  · intro f h
    apply Cubic.kill X l x P zero paid f _ ((Submodule.Quotient.mk_eq_zero W).mp h)
    exact Cubic.contract _
  · intro f hf y h
    apply Cubic.kill X l x P zero paid f y ((Submodule.Quotient.mk_eq_zero W).mp h)
    intro i j
    simp [hf,Cubic.alt]

end Binary425
end

/-! The last two dimensions from the fifth column. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {S : Type} [Fintype S]
variable {X X' : Fin 4 → S → R} {B B' : Fin 5 → S → R}
variable {l : S → R} {G : Fin 4 → Fin 5 → R}
variable {P Q : (S → R) →ₗ[R] Out20 R}

theorem count
    (g : ∀ j, ∑ k, G j k • B k = l * X j)
    (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (zero : ∀ j k, Q (X j * B k) = 0)
    (paid : ∀ j k, Q (X j^2 * B k) = Pi.single (j,k) 1)
    (nz : ∃ i, G i ≠ 0) :
    32 ≤ Fintype.card S := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨D,α,k,d,ag,ak⟩ := dual (independent paid g nz)
  have first := ten g hx hb cancel dx db paid d
  let H := doubles X l
  let T : (S → R) →ₗ[R] (Fin 4 → R) :=
    LinearMap.pi fun i => α.comp ((readRow R i).comp Q)
  have empty (i j : Fin 4) : T (l * X i ^ 2 * X j) = 0 := by
    ext r
    change α (readRow R r (Q (l * X i ^ 2 * X j))) = 0
    have eq : readRow R r (Q (l * X i ^ 2 * X j)) = if r = i then G j else 0 := by
      ext s
      change Q (l * X i ^ 2 * X j) (r,s) = _
      rw [show l * X i ^ 2 * X j = X i ^ 2 * (l * X j) by ac_rfl,eval_row paid g]
      split <;> rfl
    rw [eq]
    split <;> simp [ag]
  have hit (i : Fin 4) : T (B k * X i ^ 2) = Pi.single i 1 := by
    ext r
    change α (readRow R r (Q (B k * X i ^ 2))) = _
    have eq : readRow R r (Q (B k * X i ^ 2)) =
        if r = i then (Pi.single k 1 : Fin 5 → R) else 0 := by
      rw [mul_comm, paid]
      ext s
      change (Pi.single (i,k) 1 : Out20 R) (r,s) = _
      by_cases h : r = i <;> simp [Pi.single_apply,Prod.mk.injEq,h]
    rw [eq]
    by_cases h : r = i <;> simp [h,ak]
  let A := H.mkQ.domRestrict Q.ker
  let C := combo fun i => B k * X i
  have second : 2 ≤ finrank R (H.mkQ.comp C).range := cubic X l (B k) T empty hit
  have sub : (H.mkQ.comp C).range ≤ A.range := by
    rintro _ ⟨y,rfl⟩
    have z : C y ∈ Q.ker := by
      change Q (∑ i, y i • (B k * X i)) = 0
      simp only [mul_comm (B k),map_sum,map_smul,zero,smul_zero,sum_const_zero]
    exact ⟨⟨_,z⟩,rfl⟩
  have ker : A.ker.map Q.ker.subtype = doubles X l := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero H).mp m
    intro h
    exact ⟨⟨x,null_pair g zero h⟩,(Submodule.Quotient.mk_eq_zero H).mpr h,rfl⟩
  rw [← ker,Submodule.finrank_map_subtype_eq] at first
  have le := Submodule.finrank_mono sub
  have total := A.finrank_range_add_finrank_ker
  have sur : Function.Surjective Q := by
    apply single_surjective
    rintro ⟨i,j⟩
    exact ⟨_,paid i j⟩
  have all := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at all
  omega

end Binary425
end

/-! Combine the two binary rows over the rational function field. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {S : Type} [Fintype S]
variable {P : (S → R) →ₗ[R] Out20 R}
theorem t_valid : t^2 + t ≠ 0 := by
  have n : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have m : t ≠ 1 := by
    intro h
    have e : (Polynomial.X : Polynomial F) = 1 :=
      RatFunc.algebraMap_injective F (by change ev _ = ev _; rw [map_one]; exact h)
    have z := congrArg (fun q : Polynomial F => Polynomial.derivative q) e
    simp at z
  rw [sq,← add_one_mul]
  refine mul_ne_zero ?_ n
  intro h
  apply m
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_eq_of_add_eq_zero_left (by
    rw [one_add_one_eq_two]
    exact CharP.cast_eq_zero R 2)

theorem double (r : R) : r + r = 0 := by
  rw [← two_mul,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul]

omit [Fintype S] in
theorem mixed_eq {J : Type} (x y : J → S → F) (j : J) :
    mixed t x y j = liftB x j + t • liftB y j := rfl

omit [Fintype S] in
theorem binary_sq (x y : Fin 4 → S → F) (j : Fin 4) :
    mixed t x y j ^ 2 = liftB x j + t^2 • liftB y j := by
  have idemp (x : F) : x^2 = x := by revert x; decide
  ext s
  simp only [Pi.pow_apply,mixed,add_sq,show (2:R) = 0 by exact CharP.cast_eq_zero R 2,
    zero_mul,add_zero,mul_pow,← map_pow,idemp,liftB,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem binary_cost {u v : Fin 4 → S → F} {w z : Fin 5 → S → F}
    (act : ∀ s, ∃ i, u i s ≠ 0 ∨ v i s ≠ 0)
    (h00 : ∀ j k, P (liftB u j * liftB w k) = 0)
    (h01 : ∀ j k, P (liftB u j * liftB z k) = Pi.single (j,k) 1)
    (h10 : ∀ j k, P (liftB v j * liftB w k) = Pi.single (j,k) 1)
    (h11 : ∀ j k, P (liftB v j * liftB z k) = 0) : 32 ≤ Fintype.card S := by
  let X := mixed t u v
  let B := mixed t w z
  let Q := (t^2+t)⁻¹ • P
  have dx (j k) : P (liftB v j * B k) = Pi.single (j,k) 1 := by
    rw [show B k = _ from mixed_eq w z k,mul_add,mul_smul_comm,map_add,map_smul,h10,h11,
      smul_zero,add_zero]
  have db (j k) : P (X j * liftB z k) = Pi.single (j,k) 1 := by
    rw [show X j = _ from mixed_eq u v j,add_mul,smul_mul_assoc,map_add,map_smul,h01,h11,
      smul_zero,add_zero]
  have first (j k) : P (liftB u j * B k) = t • Pi.single (j,k) 1 := by
    rw [show B k = _ from mixed_eq w z k,mul_add,mul_smul_comm,map_add,map_smul,h00,h01,zero_add]
  have cancel (j k) : P (X j * B k) = 0 := by
    rw [show X j = _ from mixed_eq u v j,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,
      ← add_smul,double,zero_smul]
  have zero (j k) : Q (X j * B k) = 0 := by simp [Q,cancel]
  have pay (j k) : Q (X j^2 * B k) = Pi.single (j,k) 1 := by
    change (t^2+t)⁻¹ • P (mixed t u v j^2 * B k) = _
    rw [binary_sq,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,← add_smul,add_comm t,
      inv_smul_smul₀ t_valid]
  have active (s) : ∃ i, X i s ≠ 0 := by
    obtain ⟨i,h⟩ := act s
    have n := t_valid
    exact ⟨i,two_bits (fun e => n (by simp [e])) (fun e => n (by simp [e,double])) h⟩
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨a,b,c,hu⟩ := pivot_exists X active
  by_contra! lt
  obtain ⟨l,G,nz,g⟩ := common zero pay hu (by omega)
  exact lt.not_ge (count g (mixed_slope u v) (mixed_slope w z) cancel dx db zero pay nz)

end Binary425
end

/-! The unconditional two-row rank bound in binary coordinates. -/
noncomputable section
namespace Binary425
open Module Finset
open scoped Classical
variable {J : Type} [Fintype J]

private def matrixUnit (p : Fin 4 × Fin 5) : M := Pi.single p.1 (Pi.single p.2 1)

def evaluator (m : M →ₗ[F] (J → F)) (S : Finset J) : (S → R) →ₗ[R] Out20 R where
  toFun a p := ∑ i : S, algebraMap F R (m (matrixUnit p) i) * a i
  map_add' x y := by ext p; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by ext p; simp [Finset.mul_sum,mul_left_comm]

theorem cost32 : Rank32 := by
  intro J inst l m n e
  let S := univ.filter fun i : J => ∃ z, l z i ≠ 0
  let u (i : Fin 4) : S → F := readAt S (l (Pi.single i 1,0))
  let v (i : Fin 4) : S → F := readAt S (l (0,Pi.single i 1))
  let w (i : Fin 5) : S → F := readAt S (n (0,Pi.single i 1))
  let z (i : Fin 5) : S → F := readAt S (n (Pi.single i 1,0))
  let P := evaluator m S
  have act (s : S) : ∃ i, u i s ≠ 0 ∨ v i s ≠ 0 := by
    obtain ⟨⟨x,y⟩,on⟩ := (mem_filter.mp s.property).2
    by_contra! a
    apply on
    have e : (x,y) = ∑ i : Fin 4, (x i • (Pi.single i 1,0) + y i • (0,Pi.single i 1) : V × V) := by
      ext j <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum,Finset.sum_apply]
    exact sum_eq_zero (fun i _ => by
      have hi : l (Pi.single i 1,0) s.val = 0 := (a i).1
      have hj : l (0,Pi.single i 1) s.val = 0 := (a i).2
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,hi,hj,smul_zero,add_zero])
  let toK (a : J → F) : S → R := fun i => algebraMap F R (a i)
  have prod (r : V × V) (y : U × U) (i : Fin 4) (j : Fin 5) :
      P (toK (l r) * toK (n y)) (i,j) =
        algebraMap F R (y.1 j * r.1 i + y.2 j * r.2 i) := by
    let f (k : J) := l r k * m (matrixUnit (i,j)) k * n y k
    have h : y.1 j * r.1 i + y.2 j * r.2 i = ∑ k, f k := by
      simpa [matrixUnit,Pi.single_apply,ite_apply,tri,f] using e r (matrixUnit (i,j)) y
    have eq : ∑ k : S, f k = ∑ k, f k := by
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro k _ hk
      have off : l r k = 0 := by
        by_contra t
        exact hk (mem_filter.mpr ⟨mem_univ _,r,t⟩)
      simp [f,off]
    rw [h,← eq,map_sum]
    change (∑ k : S, algebraMap F R (m (matrixUnit (i,j)) k) *
      (algebraMap F R (l r k) * algebraMap F R (n y k))) = _
    apply sum_congr rfl
    intro k _
    simp only [f,map_mul]; ac_rfl
  have d : 32 ≤ Fintype.card S := by
    apply binary_cost (w:=w) (z:=z) (P:=P) act
    · intro i j
      ext ⟨x,y⟩
      change P (toK (l (Pi.single i 1,0)) * toK (n (0,Pi.single j 1))) (x,y) = 0
      rw [prod]
      simp
    · intro i j
      ext ⟨x,y⟩
      have h := prod (Pi.single i 1,0) (Pi.single j 1,0) x y
      change P (toK (l (Pi.single i 1,0)) * toK (n (Pi.single j 1,0))) (x,y) = _
      rw [h]
      simp [Pi.single_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    · intro i j
      ext ⟨x,y⟩
      have h := prod (0,Pi.single i 1) (0,Pi.single j 1) x y
      change P (toK (l (0,Pi.single i 1)) * toK (n (0,Pi.single j 1))) (x,y) = _
      rw [h]
      simp [Pi.single_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    intro i j
    ext ⟨x,y⟩
    change P (toK (l (0,Pi.single i 1)) * toK (n (Pi.single j 1,0))) (x,y) = 0
    rw [prod]
    simp
  rw [Fintype.card_coe] at d
  exact d.trans (card_le_univ _)

end Binary425
end

/-! The same statement using ordinary Mathlib matrices. -/
noncomputable section
namespace Binary425
open Finset

def left : V × V →ₗ[F] Matrix (Fin 4) (Fin 2) F where
  toFun y := Matrix.of fun j l => if l = 0 then y.1 j else y.2 j
  map_add' y z := by ext j l; by_cases h : l = 0 <;> simp [h]
  map_smul' r y := by ext j l; by_cases h : l = 0 <;> simp [h]

def right : U × U →ₗ[F] Matrix (Fin 2) (Fin 5) F where
  toFun z := Matrix.of fun l i => if l = 0 then z.1 i else z.2 i
  map_add' y z := by ext l i; by_cases h : l = 0 <;> simp [h]
  map_smul' r y := by ext l i; by_cases h : l = 0 <;> simp [h]

def testOutput (z : M) : Matrix (Fin 4) (Fin 5) F →ₗ[F] F where
  toFun X := ∑ i, ∑ k, X i k * z i k
  map_add' X Y := by simp only [Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' r X := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

def outputForms {J : Type} (p : J → Matrix (Fin 4) (Fin 5) F) : M →ₗ[F] (J → F) where
  toFun z i := testOutput z (p i)
  map_add' x y := by
    funext i
    change ∑ j, ∑ k, p i j k * (x j k + y j k) =
      (∑ j, ∑ k, p i j k * x j k) + ∑ j, ∑ k, p i j k * y j k
    simp only [mul_add,sum_add_distrib]
  map_smul' r x := by
    funext i
    change ∑ j, ∑ k, p i j k * (r * x j k) = r * ∑ j, ∑ k, p i j k * x j k
    simp only [mul_sum,mul_left_comm _ r]

/-- Every exact bilinear algorithm for the 4 × 2 by 2 × 5 product over the
field of two elements requires at least 32 products of linear forms. -/
theorem matrix_multiplication {J : Type} [Fintype J]
    (a : J → Matrix (Fin 4) (Fin 2) (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (b : J → Matrix (Fin 2) (Fin 5) (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : J → Matrix (Fin 4) (Fin 5) (ZMod 2))
    (formula : ∀ A B, A * B = ∑ i, (a i A * b i B) • p i) :
    32 ≤ Fintype.card J := by
  apply cost32 J (LinearMap.pi fun i => (a i).comp left) (outputForms p)
    (LinearMap.pi fun i => (b i).comp right)
  intro z x y
  have eq : (∑ i, ∑ j, x i j * (y.1 j * z.1 i + y.2 j * z.2 i)) =
      testOutput x (left z * right y) := by
    change _ = ∑ i, ∑ j, (left z * right y) i j * x i j
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_comm (x i j)]
    simp [Matrix.mul_apply,Fin.sum_univ_two,left,right,mul_comm]
  rw [eq,formula,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  change (a i (left z) * b i (right y)) * testOutput x (p i) =
    a i (left z) * testOutput x (p i) * b i (right y)
  rw [mul_right_comm]

end Binary425
end

#print axioms Binary425.matrix_multiplication
