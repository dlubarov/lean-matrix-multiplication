import Binary425Exact.Minimal
import Binary425Exact.ResidualLine

/-!
# Eliminating the crosses

Choose a basis among the images of xv in the quotient by the three
matched blocks. There are at least four further full left positions
when h ≥ 13 and f ≥ 11. Contraction of an alternating row recovers the
left coordinates multiplied by the corresponding cross coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace CrossRows425
open Projection425 Minimal425 Module
open scoped Classical

variable {J : Type} [Fintype J]

abbrev Index := Fin 4 × Fin 4 × Fin 2 × Fin 5
abbrev Row := Index → F

def x (a : Input) (k : Fin 2) (i : Fin 4) := a (Matrix.single i k 1)
def y (b : Other) (k : Fin 2) (j : Fin 5) := b (Matrix.single k j 1)

def minor (a : Input) (i k : Fin 4) := x a 0 i * x a 1 k - x a 0 k * x a 1 i

def row (a : Input) : Other →ₗ[F] Row where
  toFun b c := minor a c.1 c.2.1 * y b c.2.2.1 c.2.2.2
  map_add' b d := by ext c; simp [y,mul_add]
  map_smul' r b := by ext c; simp [y,mul_left_comm]

def block (k : Fin 2) (i : Fin 4) : Row →ₗ[F] Z where
  toFun r := Matrix.of fun d j => r (i,d,k,j)
  map_add' r s := by ext; rfl
  map_smul' r s := by ext; rfl

def E (a : J → Input) (b : J → Other) := joint (cols a 0) (cols a 1) (rows b 1) (rows b 0)

def pair (a : J → Input) (b : J → Other) (k l : Fin 2) :=
  prod (cols a k) (rows b l)

def cross (a : J → Input) (b : J → Other) := pair a b 0 0

structure Chart (a : J → Input) (b : J → Other) (n : ℕ) where
  f : Fin n → J
  coeff : Fin n → J → F
  pivot : ∀ i, Full (a (f i))
  unit : ∀ i k, coeff i (f k) = if k = i then 1 else 0
  coords : ∀ i, ∃ φ : Dual F Z, E a b ≤ φ.ker ∧ ∀ j, φ (cross a b j) = coeff i j
  recover : ∀ φ : Dual F Z, E a b ≤ φ.ker → ∀ j,
    φ (cross a b j) = ∑ i, coeff i j * φ (cross a b (f i))

variable {a : J → Input} {b : J → Other} {p : J → Z} {n : ℕ}

theorem chart (form : Formula a b p) :
    ∃ n, n + finrank F (E a b) = 20 ∧ Nonempty (Chart a b n) := by
  let D := E a b
  let m := D.mkQ ∘ cross a b
  have top : Submodule.span F (Set.range m) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨z,rfl⟩ := D.mkQ_surjective t
    obtain ⟨w,hw,_⟩ := realize a b p form z
    rw [← hw]
    change D.mkQ (∑ i, w i • cross a b i) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  let r := finrank F (Submodule.span F (Set.range m))
  have dim : r + finrank F D = 20 := by
    unfold r
    rw [top,finrank_top,D.finrank_quotient_add_finrank]
    simp [Z,finrank_matrix]
  obtain ⟨v,hv,sp,li⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range m)
  choose f hf using hv
  let B : Basis (Fin r) F (Z ⧸ D) := Basis.mk li (by rw [sp,top])
  have eq (i) : B i = m (f i) := by
    unfold B
    rw [Basis.mk_apply,hf]
  let c := fun (i : Fin r) (j : J) => B.repr (m j) i
  refine ⟨r,dim,⟨⟨f,c,?_,?_,?_,?_⟩⟩⟩
  · intro i
    exact (cross_full (cols a 0) (cols a 1) (rows b 1) (rows b 0) (f i)
      (show m (f i) ≠ 0 by rw [hf]; exact li.ne_zero i)).1
  · intro i k
    unfold c
    simp [← eq k,Finsupp.single_apply,eq_comm]
  · intro i
    refine ⟨(B.coord i).comp D.mkQ,?_,fun j => rfl⟩
    intro w hw
    rw [LinearMap.mem_ker,LinearMap.comp_apply,
      show D.mkQ w = 0 from (Submodule.Quotient.mk_eq_zero D).mpr hw,map_zero]
  · intro φ h j
    let g := D.liftQ φ h
    have expand : m j = ∑ i, c i j • m (f i) := by
      simp only [← eq,c]
      exact (B.sum_repr (m j)).symm
    have e := congrArg g expand
    rw [map_sum] at e
    simp only [map_smul,smul_eq_mul] at e
    exact e

variable (C : Chart a b n)

def outside (C : Chart a b n) (j : J) := Full (a j) ∧ ∀ i, j ≠ C.f i

theorem four (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) :
    ∃ n, ∃ C : Chart a b n, 4 ≤ size (outside C) := by
  obtain ⟨n,dim,⟨D⟩⟩ := chart form
  have h : 13 ≤ finrank F (E a b) := by
    by_contra! lt
    obtain ⟨f,hf⟩ := extract (cols a 0) (cols a 1) (rows b 1) (rows b 0)
      (realize a b p form) (n:=8) (by change 8 + finrank F (E a b) ≤ 20; omega)
    exact eight _ _ _ _ hf
  have big : 11 ≤ count a := (eleven eight seven six a b p form len).2.1
  let T := Finset.univ.filter (fun j => Full (a j))
  let U := Finset.univ.filter (outside D)
  have cov : T ⊆ U ∪ Finset.univ.image D.f := by
    intro j hj
    by_cases mem : j ∈ Finset.univ.image D.f
    · exact Finset.mem_union_right _ mem
    apply Finset.mem_union_left
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2,
      fun i e => mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)⟩
  have k := (Finset.card_le_card cov).trans (Finset.card_union_le _ _)
  have small : (Finset.univ.image D.f).card ≤ n := by
    simpa using (Finset.card_image_le (s:=Finset.univ) (f:=D.f))
  have t : count a = T.card := by simp [count,size,Fintype.card_subtype,T]
  have u : size (outside D) = U.card := by simp [size,Fintype.card_subtype,U]
  exact ⟨n,D,by omega⟩

private theorem corners (φ : Dual F Z) (h : E a b ≤ φ.ker) (j : J) :
    φ (pair a b 0 1 j) = 0 ∧ φ (pair a b 1 0 j) = 0 ∧
    φ (pair a b 1 1 j) = φ (cross a b j) := by
  let X := cols a 0
  let Y := cols a 1
  let U := rows b 1
  let V := rows b 0
  have mem (g : J → Z) : g j ∈ (combine g).range :=
    ⟨Pi.single j 1,by simp [combine,Pi.single_apply,ite_smul]⟩
  have p : φ (pair a b 0 1 j) = 0 := LinearMap.mem_ker.mp
    (h (Submodule.mem_sup_left (Submodule.mem_sup_left (mem _))))
  have q : φ (pair a b 1 0 j) = 0 := LinearMap.mem_ker.mp
    (h (Submodule.mem_sup_left (Submodule.mem_sup_right (mem _))))
  have r : φ (prod (X+Y) (U+V) j) = 0 := LinearMap.mem_ker.mp
    (h (Submodule.mem_sup_right (mem _)))
  have e : prod (X+Y) (U+V) j =
      pair a b 0 1 j + pair a b 1 0 j + pair a b 1 1 j + cross a b j := by
    ext
    simp only [prod,cross,pair,X,Y,U,V,Matrix.of_apply,Pi.add_apply,Matrix.add_apply]
    ring
  rw [e,map_add,map_add,map_add,p,q,zero_add,zero_add] at r
  exact ⟨p,q,add_right_cancel (r.trans (ZModModule.add_self _).symm)⟩

def reduced (C : Chart a b n) (j : J) :=
  row (a j) (b j) + ∑ i, C.coeff i j • row (a (C.f i)) (b (C.f i))

theorem read (r : Fin n) (k : Fin 2) (i : Fin 4) :
    ∃ ψ : Dual F Row, ∀ j, ψ (row (a j) (b j)) = C.coeff r j * x (a j) k i := by
  obtain ⟨φ,h,eq⟩ := C.coords r
  have e (l j) : block l i (row (a j) (b j)) =
      x (a j) 0 i • pair a b 1 l j - x (a j) 1 i • pair a b 0 l j := by
    ext
    simp only [block,row,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,minor,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,pair,prod,cols,rows,x,y]
    ring
  refine ⟨φ.comp (block (if k = 0 then 1 else 0) i),fun j => ?_⟩
  obtain ⟨p,q,s⟩ := corners φ h j
  fin_cases k
  · simp [e,p,s,eq,mul_comm]
  · have neg (t : F) : -t = t := by revert t; decide
    simp [e,q,show pair a b 0 0 = cross a b from rfl,eq,neg,mul_comm]

theorem detect (r : Fin n) (k : Fin 2) (i : Fin 4) :
    ∃ ψ : Dual F Row, ∀ j, ψ (reduced C j) =
      C.coeff r j * (x (a j) k i + x (a (C.f r)) k i) := by
  obtain ⟨ψ,h⟩ := read C r k i
  refine ⟨ψ,fun j => ?_⟩
  simp [reduced,h,C.unit,mul_add,ite_mul,mul_ite]

end CrossRows425
end
