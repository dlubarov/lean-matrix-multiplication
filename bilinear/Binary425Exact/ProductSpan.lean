import Binary425Exact.ProductTest
import Binary425Exact.SeparatorReduction

/-!
# Products and the defect space

The product list is exhaustive. A length-32 solution is equivalent to
a twelve-dimensional defect space for which the surviving products span
all twenty outputs together with the full space of permitted defects.
-/

set_option autoImplicit false
noncomputable section
namespace ProductSpan425
open Binary425 Shapes425 Products425 ProductTest425
open Truth425 (Case)
open TruthBits425 Catalog425 Packing425 PairBits425 Module
open Projection425 (Z D Space blocks prod combine defects Spans)

def product (p : Pair) := blocks (lx p.1) (ly p.1) (ru p.2) (rv p.2)

def available (z : Case) : Set (Z × D) :=
  {t | ∃ p ∈ products z, t = product p}

def active (z : Case) (W : Space) : Set (Z × D) :=
  {t | t ∈ available z ∧ t.2 ∈ W}

def complete (z : Case) (W : Space) :=
  Submodule.span F (active z W) = (⊤ : Submodule F Z).prod W

theorem mem_available {z : Case} {t : Z × D} (h : t ∈ available z) :
    ∃ x y u v, t = blocks x y u v ∧
      lift (decode z.1) (read z.2.1) (read z.2.2) x y u v := by
  obtain ⟨⟨a,b⟩,m,rfl⟩ := h
  obtain ⟨⟨la,_⟩,⟨lb,_⟩,_⟩ := (mem_products _ _ _).mp m
  refine ⟨lx a,ly a,ru b,rv b,rfl,?_⟩
  exact ((exact_list z _ _ _ _).mp (by rw [left_back a la,pos_back b lb]; exact m)).2.2

theorem mem_or_zero {z : Case} {x y : X4} {u v : X5}
    (h : lift (decode z.1) (read z.2.1) (read z.2.2) x y u v) :
    blocks x y u v ∈ available z ∨ blocks x y u v = 0 := by
  by_cases l : left x y = 0
  · have e : left x y = ProductTest425.left 0 0 := l.trans (by decide +kernel)
    have a := congrArg lx e
    have b := congrArg ly e
    simp only [lx_left,ly_left] at a b
    right
    subst x y
    ext <;> simp [blocks,Projection425.outer]
  by_cases r : pos u v = 0
  · have e : pos u v = pos 0 0 := r.trans (by decide +kernel)
    have a := congrArg ru e
    have b := congrArg rv e
    simp only [ru_pos,rv_pos] at a b
    right
    subst u v
    ext <;> simp [blocks,Projection425.outer]
  left
  exact ⟨_,(exact_list z x y u v).mpr ⟨l,r,h⟩,by simp [product,lx_left,ly_left,ru_pos,rv_pos]⟩

variable {J : Type} [Fintype J] (x y : J → X4) (u v : J → X5)

def terms (j : J) := blocks (x j) (y j) (u j) (v j)

theorem combine_terms (w : J → F) :
    (∑ j, w j • terms x y u v j) = (combine (prod x v) w,defects x y u v w) := by
  apply Prod.ext
  · simp [terms,blocks,combine,prod,Projection425.outer,Prod.fst_sum]
  · apply Prod.ext
    · simp [terms,blocks,defects,combine,prod,Projection425.outer,Prod.fst_sum,Prod.snd_sum]
    · apply Prod.ext <;>
        simp [terms,blocks,defects,combine,prod,Projection425.outer,Prod.fst_sum,Prod.snd_sum]

theorem defect_term (j : J) : (terms x y u v j).2 ∈ (defects x y u v).range := by
  classical
  refine ⟨Pi.single j 1,?_⟩
  have h := congrArg Prod.snd (combine_terms x y u v (Pi.single j 1))
  simpa [Pi.single_apply,ite_smul] using h.symm

theorem full_span (s : Spans x y u v) :
    Submodule.span F (Set.range (terms x y u v)) =
    (⊤ : Submodule F Z).prod (defects x y u v).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨Submodule.mem_top,defect_term x y u v i⟩
  rintro ⟨a,b⟩ ⟨_,w,rfl⟩
  obtain ⟨q,h₁,h₂,h₃,h₄⟩ := s (a - combine (prod x v) w)
  have zero : defects x y u v q = 0 := by
    simp only [defects,LinearMap.prod_apply,Function.prod,Prod.mk_eq_zero,
      Projection425.prodL,Projection425.prodR,h₁,h₂,h₃,h₄,zero_add,add_zero,ZModModule.add_self,and_self]
  apply (Submodule.mem_span_range_iff_exists_fun F).mpr
  exact ⟨q+w,by rw [combine_terms,map_add,map_add,h₁,zero,sub_add_cancel,zero_add]⟩

theorem dim (s : Spans x y u v) (len : Fintype.card J = 32) :
    finrank F (defects x y u v).range = 12 := by
  obtain ⟨p,b⟩ := Projection425.basis_of_spans x y u v s
  have h := Projection425.dimension _ _ _ (Projection425.extend_basis _ _ _ b) len
  have c₀ : Projection425.cols (fun j => Projection425.left (x j) (y j)) 0 = x := by
    funext j i; simp [Projection425.cols,Projection425.left,Matrix.single_apply]
  have c₁ : Projection425.cols (fun j => Projection425.left (x j) (y j)) 1 = y := by
    funext j i; simp [Projection425.cols,Projection425.left,Matrix.single_apply]
  have r₀ : Projection425.rows (fun j => Projection425.right (u j) (v j)) 0 = v := by
    funext j i; simp [Projection425.rows,Projection425.right,Matrix.single_apply]
  have r₁ : Projection425.rows (fun j => Projection425.right (u j) (v j)) 1 = u := by
    funext j i; simp [Projection425.rows,Projection425.right,Matrix.single_apply]
  rwa [c₀,c₁,r₀,r₁] at h

theorem solution_space {z : Case} (h : SeparatorReduction425.Solves z) :
    ∃ W : Space, finrank F W = 12 ∧ complete z W := by
  obtain ⟨x,y,u,v,s,p⟩ := h
  let W := (defects x y u v).range
  refine ⟨W,dim x y u v s (by simp),?_⟩
  unfold complete
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ m => ⟨Submodule.mem_top,m.2⟩
  change (⊤ : Submodule F Z).prod (defects x y u v).range ≤ _
  rw [← full_span x y u v s]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  rcases mem_or_zero (p i) with m|e
  · exact Submodule.subset_span ⟨m,defect_term x y u v i⟩
  · rw [terms,e]
    exact Submodule.zero_mem _

theorem space_solution {z : Case} {W : Space} (d : finrank F W = 12) (h : complete z W) :
    SeparatorReduction425.Solves z := by
  have size : finrank F (Submodule.span F (active z W)) = 32 := by
    rw [h,(Submodule.prodEquiv (⊤ : Submodule F Z) W).finrank_eq,finrank_prod,finrank_top,d]
    simp [Z,finrank_matrix]
  have base := Submodule.exists_fun_fin_finrank_span_eq F (active z W)
  rw [size] at base
  obtain ⟨B,m,sp,_⟩ := base
  choose x y u v e p using fun i => mem_available (m i).1
  refine ⟨x,y,u,v,?_,p⟩
  intro a
  have inside : (a,(0 : D)) ∈ Submodule.span F (Set.range B) := by
    rw [sp,h]
    exact ⟨Submodule.mem_top,W.zero_mem⟩
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp inside
  have eq : B = terms x y u v := funext e
  rw [eq,combine_terms] at hw
  simp only [defects,LinearMap.prod_apply,Function.prod,Prod.mk.injEq,Prod.mk_eq_zero] at hw
  obtain ⟨a₁,a₂,a₃,a₄⟩ := hw
  refine ⟨w,a₁,a₂,a₃,?_⟩
  rw [Projection425.prodL,Projection425.prodR,Projection425.prodR,a₁,a₂,a₃,zero_add,add_zero] at a₄
  exact add_left_cancel (a₄.trans (ZModModule.add_self a).symm)

theorem solves_iff (z : Case) :
    SeparatorReduction425.Solves z ↔ ∃ W : Space, finrank F W = 12 ∧ complete z W :=
  ⟨solution_space,fun ⟨_,d,h⟩ => space_solution d h⟩

def Excluded : Prop :=
  ∀ z ∈ Separators425.residual, ∀ W : Space, finrank F W = 12 → ¬ complete z W

theorem exclusion_iff : Excluded ↔ SeparatorReduction425.Excluded := by
  simp only [Excluded,SeparatorReduction425.Excluded,solves_iff,not_exists,not_and]

theorem rank_eq_33_iff (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Excluded :=
  (SeparatorReduction425.rank_eq_33_iff eight seven six).trans exclusion_iff.symm

theorem exact_ranks (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (scaled : Excluded) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  SeparatorReduction425.exact_ranks eight seven six (exclusion_iff.mp scaled)

end ProductSpan425
end
