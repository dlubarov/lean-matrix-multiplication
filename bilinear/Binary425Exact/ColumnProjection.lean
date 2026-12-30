import Binary424
import Binary425Exact.ProductSpan

/-!
# Projecting the five columns onto four

For any split surjection on row vectors, projecting all four blocks of
a product preserves its product form. If the original products span all
outputs, any basis of projected products gives a four-column algorithm.
Binary424 then bounds the kernel of the projection on the defect space.
-/

set_option autoImplicit false
noncomputable section
namespace ColumnProjection425
open Module Projection425
open scoped Matrix

abbrev Q := Matrix (Fin 4) (Fin 4) F
abbrev T := Matrix (Fin 5) (Fin 4) F
abbrev H := Matrix (Fin 2) (Fin 4) F
abbrev Defect := Q × Q × Q

def project (E : T) : Z →ₗ[F] Q where
  toFun M := M * E
  map_add' A B := Matrix.add_mul A B E
  map_smul' r A := Matrix.smul_mul r A E

def defects4 (E : T) : D →ₗ[F] Defect :=
  (project E).prodMap ((project E).prodMap (project E))

def all4 (E : T) : Z × D →ₗ[F] Q × Defect :=
  (project E).prodMap (defects4 E)

def blocks4 (x y u v : X) : Q × Defect :=
  (Matrix.vecMulVec x v, Matrix.vecMulVec x u, Matrix.vecMulVec y v,
   Matrix.vecMulVec (x + y) (u + v))

theorem project_blocks (E : T) (x y : X) (u v : Y) :
    all4 E (blocks x y u v) = blocks4 x y (u ᵥ* E) (v ᵥ* E) := by
  change (Matrix.vecMulVec x v * E, Matrix.vecMulVec x u * E,
    Matrix.vecMulVec y v * E, Matrix.vecMulVec (x+y) (u+v) * E) = _
  simp only [blocks4, Matrix.vecMulVec_mul, Matrix.add_vecMul]

def right4 (u v : X) : H →ₗ[F] F where
  toFun B := (∑ j, B 0 j * v j) + ∑ j, B 1 j * u j
  map_add' A B := by simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r A := by simp [Finset.mul_sum,mul_add,mul_assoc]

def eval4 (A : L) (B : H) : Q × Defect →ₗ[F] F where
  toFun t := ∑ i, ∑ j,
    (A i 0 * B 0 j * t.1 i j + A i 0 * B 1 j * t.2.1 i j +
     A i 1 * B 0 j * t.2.2.1 i j +
     A i 1 * B 1 j * (t.2.2.2 i j - t.2.1 i j - t.2.2.1 i j - t.1 i j))
  map_add' s t := by
    simp only [Prod.fst_add,Prod.snd_add,Matrix.add_apply,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  map_smul' r s := by
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem eval_blocks (A : L) (B : H) (x y u v : X) :
    eval4 A B (blocks4 x y u v) = left x y A * right4 u v B := by
  simp only [eval4,LinearMap.coe_mk,AddHom.coe_mk,blocks4,Matrix.vecMulVec_apply,
    Pi.add_apply,left,right4,← Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem eval_unit (A : L) (B : H) (r c : Fin 4) :
    eval4 A B (Matrix.single r c 1,0) = (A * B) r c := by
  simp [eval4,Matrix.single_apply,Matrix.mul_apply,Fin.sum_univ_two,
    mul_ite,ite_and,ZModModule.neg_eq_self,Finset.sum_add_distrib]

/-- A spanning list on the projected space gives a four-column algorithm. -/
theorem card_bound {J : Type} [Fintype J] (f : J → Q × Defect)
    (form : ∀ j, ∃ x y u v, f j = blocks4 x y u v)
    (out : ∀ z : Q, (z,(0 : Defect)) ∈ Submodule.span F (Set.range f)) :
    26 ≤ Fintype.card J := by
  choose x y u v h using form
  have expand (r c : Fin 4) := (Submodule.mem_span_range_iff_exists_fun F).mp
    (out (Matrix.single r c 1))
  choose w hw using expand
  apply Binary424.matrix_multiplication (fun j => left (x j) (y j))
    (fun j => right4 (u j) (v j)) (fun j => Matrix.of fun r c => w r c j)
  intro A B
  ext r c
  rw [← eval_unit A B r c,← hw r c,map_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,h,eval_blocks,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,smul_eq_mul,mul_comm]

theorem project_span (W : Space) (E : T) (P : Z) (split : P * E = 1)
    (s : Set (Z × D)) (full : Submodule.span F s = (⊤ : Submodule F Z).prod W) :
    Submodule.span F (all4 E '' s) = (⊤ : Submodule F Q).prod (W.map (defects4 E)) := by
  rw [← Submodule.map_span,full]
  apply le_antisymm
  · rintro _ ⟨⟨z,a⟩,m,rfl⟩
    exact ⟨Submodule.mem_top,a,m.2,rfl⟩
  · rintro ⟨z,b⟩ ⟨_,a,m,rfl⟩
    refine ⟨(z * P,a),⟨Submodule.mem_top,m⟩,?_⟩
    change ((z * P) * E, defects4 E a) = _
    rw [Matrix.mul_assoc,split,Matrix.mul_one]

theorem projected_bound (W : Space) (E : T) (P : Z) (split : P * E = 1)
    (full : Complete W) : 10 ≤ finrank F (W.map (defects4 E)) := by
  classical
  let s := all4 E '' lifts W
  have sp : Submodule.span F s = (⊤ : Submodule F Q).prod (W.map (defects4 E)) :=
    project_span W E P split _ full
  obtain ⟨f,m,e,_⟩ := Submodule.exists_fun_fin_finrank_span_eq F s
  have form (j) : ∃ x y u v, f j = blocks4 x y u v := by
    obtain ⟨_,⟨_,x,y,u,v,rfl⟩,k⟩ := m j
    exact ⟨_,_,_,_,k.symm.trans (project_blocks E x y u v)⟩
  have q := card_bound f form (by
    intro z
    rw [e,sp]
    exact ⟨Submodule.mem_top,Submodule.zero_mem _⟩)
  rw [Fintype.card_fin,sp,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,finrank_top] at q
  have size : finrank F Q = 16 := by simp [Q,finrank_matrix]
  omega

/-- At most two of the twelve defect dimensions can be lost. -/
theorem kernel_bound (W : Space) (d : finrank F W = 12) (full : Complete W)
    (E : T) (P : Z) (split : P * E = 1) :
    finrank F ((defects4 E).domRestrict W).ker ≤ 2 := by
  have h := LinearMap.finrank_range_add_finrank_ker ((defects4 E).domRestrict W)
  rw [LinearMap.range_domRestrict] at h
  have := projected_bound W E P split full
  omega

/-- Completeness relative to any of the product lists implies ordinary completeness. -/
theorem complete_of_active {z : Truth425.Case} {W : Space} (c : ProductSpan425.complete z W) :
    Complete W := by
  unfold Complete
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ m => ⟨Submodule.mem_top,m.1⟩
  rw [← c]
  apply Submodule.span_mono
  intro a m
  obtain ⟨x,y,u,v,e,_⟩ := ProductSpan425.mem_available m.1
  exact ⟨m.2,x,y,u,v,e⟩

def takeFour : T := Matrix.of fun i j => if i = j.castSucc then 1 else 0

theorem project_apply (M : Z) (i j : Fin 4) :
    project takeFour M i j = M i j.castSucc := by
  change (M * takeFour) i j = _
  simp [takeFour,Matrix.mul_apply]

theorem section_four : takeFour.transpose * takeFour = 1 := by
  ext i j
  change (project takeFour takeFour.transpose) i j = _
  rw [project_apply]
  simp [takeFour,Matrix.one_apply,eq_comm]

def vertical (W : Space) : Space := W ⊓ (defects4 takeFour).ker

theorem vertical_dim (W : Space) :
    finrank F (W.map (defects4 takeFour)) + finrank F (vertical W) = finrank F W := by
  have h : ((defects4 takeFour).domRestrict W).ker.map W.subtype = vertical W := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    exact fun t => ⟨⟨_,t.1⟩,t.2,rfl⟩
  rw [← h,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_add_finrank_ker]

theorem fifth_bound {z : Truth425.Case} {W : Space}
    (d : finrank F W = 12) (c : ProductSpan425.complete z W) :
    finrank F (vertical W) ≤ 2 := by
  have := vertical_dim W
  have := projected_bound W _ _ section_four (complete_of_active c)
  omega

end ColumnProjection425
end
