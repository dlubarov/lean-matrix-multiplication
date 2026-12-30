import Binary425Exact.FortyOrbit

/-!
# Projection costs on any complete space

Recover a spanning formula while retaining the original defect space.
This lets the projection exclusions impose a cost bound on the same
space that occurs in the fifth-column search.
-/

set_option autoImplicit false
noncomputable section
namespace FortyCost425
open Module Projection425
open ProductSpan425 (combine_terms terms)

theorem supported {J : Type} [Fintype J] (W : Space) (x y : J → X) (u v : J → Y)
    (sp : Submodule.span F (Set.range (terms x y u v)) = (⊤ : Submodule F Z).prod W) :
    Spans x y u v ∧ (defects x y u v).range = W := by
  have mem (a : Z) (t : D) :
      t ∈ W ↔ ∃ w, (combine (prod x v) w, defects x y u v w) = (a,t) := by
    have h : t ∈ W ↔ (a,t) ∈ Submodule.span F (Set.range (terms x y u v)) := by
      rw [sp]
      exact ⟨fun z => ⟨Submodule.mem_top,z⟩,fun z => z.2⟩
    rw [h,Submodule.mem_span_range_iff_exists_fun]
    simp only [combine_terms]
  constructor
  · intro z
    obtain ⟨w,hw⟩ := (mem z 0).mp W.zero_mem
    simp only [defects,LinearMap.prod_apply,Function.prod,Prod.mk.injEq,Prod.mk_eq_zero] at hw
    obtain ⟨a,b,c,k⟩ := hw
    refine ⟨w,a,b,c,?_⟩
    rw [prodL,prodR,prodR,a,b,c,zero_add,add_zero] at k
    exact add_left_cancel (k.trans (ZModModule.add_self z).symm)
  ext t
  constructor
  · rintro ⟨w,rfl⟩
    let a := combine (prod x v) w
    exact (mem a (defects x y u v w)).mpr ⟨w,rfl⟩
  intro h
  obtain ⟨w,q⟩ := (mem 0 t).mp h
  exact ⟨w,congrArg Prod.snd q⟩

theorem realization (W : Space) (dim : finrank F W = 12) (full : Complete W) :
    ∃ (x y : Fin 32 → X) (u v : Fin 32 → Y),
      Spans x y u v ∧ (defects x y u v).range = W := by
  classical
  have size : finrank F (Submodule.span F (lifts W)) = 32 := by
    rw [full,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,finrank_top,dim]
    simp [Z,finrank_matrix]
  have s := Submodule.exists_fun_fin_finrank_span_eq F (lifts W)
  rw [size] at s
  obtain ⟨B,m,sp,_⟩ := s
  choose x y u v e using fun i => (m i).2
  have eq : B = terms x y u v := funext e
  rw [eq,full] at sp
  exact ⟨x,y,u,v,supported W x y u v sp⟩

theorem lower (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    {W : Space} (dim : finrank F W = 12) (full : Complete W) : 13 ≤ h W ∧ 15 ≤ d W := by
  obtain ⟨x,y,u,v,s,e⟩ := realization W dim full
  obtain ⟨a,b⟩ := proj x y u v
  rw [e] at a b
  have hd : h W ≤ d W := by rw [a,b]; exact joint_le_total x y u v
  have big : 13 ≤ h W := by
    by_contra! t
    obtain ⟨f,q⟩ := extract x y u v s (n:=8) (by omega)
    exact eight _ _ _ _ q
  refine ⟨big,?_⟩
  by_contra! z
  by_cases t : h W = 13
  · exact seven W dim t (by omega) full
  exact six W dim (by omega) (by omega) full

end FortyCost425
end
