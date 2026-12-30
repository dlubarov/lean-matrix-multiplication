import Binary425Exact.ColumnProjection

/-!
# Pure fifth-column products

Write K for a space of defects supported in the fifth column. Each
pure product is on one of three linear graphs, according to its two
right bits. Each graph uses the kernel of a different block projection
on K. The three projections are jointly injective, so the ranks of
these kernels sum to at most twice the dimension of K.
-/

set_option autoImplicit false
noncomputable section
namespace FifthColumn425
open Module Projection425 ColumnProjection425

def p : D →ₗ[F] Z := LinearMap.fst F Z (Z × Z)
def q : D →ₗ[F] Z := (LinearMap.fst F Z Z).comp (LinearMap.snd F Z (Z × Z))
def r : D →ₗ[F] Z := (LinearMap.snd F Z Z).comp (LinearMap.snd F Z (Z × Z))

def graph (K : Space) (f g : D →ₗ[F] Z) : Submodule F (Z × D) :=
  (K ⊓ f.ker).map (g.prod LinearMap.id)

theorem mem_graph {a : Z × D} {K : Space} (f g : D →ₗ[F] Z) (m : a.2 ∈ K)
    (z : f a.2 = 0) (e : g a.2 = a.1) : a ∈ graph K f g :=
  ⟨a.2,⟨m,LinearMap.mem_ker.mpr z⟩,Prod.ext e rfl⟩

theorem graph_dim (K : Space) (f g : D →ₗ[F] Z) :
    finrank F (K.map f) + finrank F (graph K f g) ≤ finrank F K := by
  have e : (f.domRestrict K).ker.map K.subtype = K ⊓ f.ker := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  have dim : finrank F (K.map f) + finrank F (K ⊓ f.ker : Space) = finrank F K := by
    rw [← e,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,
      LinearMap.finrank_range_add_finrank_ker]
  exact (Nat.add_le_add_left (Submodule.finrank_map_le (g.prod LinearMap.id)
    (K ⊓ f.ker)) _).trans_eq dim

def graphs (K : Space) :=
  graph K p (q+r) ⊔ graph K q 0 ⊔ graph K r p

theorem graphs_dim (K : Space) : finrank F (graphs K) ≤ 2 * finrank F K := by
  have cover : K ≤ (K.map p).prod ((K.map q).prod (K.map r)) :=
    fun a m => ⟨⟨a,m,rfl⟩,⟨a,m,rfl⟩,⟨a,m,rfl⟩⟩
  have rank := Submodule.finrank_mono cover
  rw [(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,
    (Submodule.prodEquiv _ _).finrank_eq,finrank_prod] at rank
  have hp := graph_dim K p (q+r)
  have hq := graph_dim K q 0
  have hr := graph_dim K r p
  have j := Submodule.finrank_sup_add_finrank_inf_eq (graph K p (q+r)) (graph K q 0)
  have k := Submodule.finrank_sup_add_finrank_inf_eq (graph K p (q+r) ⊔ graph K q 0)
    (graph K r p)
  unfold graphs
  omega

theorem outside {W : Space} {a : Z × D} (m : a ∈ lifts (vertical W))
    (i : Fin 4) (j : Fin 5) (hj : j ≠ 4) :
    a.2.1 i j = 0 ∧ a.2.2.1 i j = 0 ∧ a.2.2.2 i j = 0 ∧ a.1 i j = 0 := by
  have h : defects4 takeFour a.2 = 0 := LinearMap.mem_ker.mp m.1.2
  obtain ⟨k,rfl⟩ : ∃ k : Fin 4, k.castSucc = j := ⟨⟨j.val,by omega⟩,rfl⟩
  change (project takeFour a.2.1,project takeFour a.2.2.1,project takeFour a.2.2.2) = 0 at h
  simp only [Prod.mk_eq_zero] at h
  have part (M : Z) (e : project takeFour M = 0) : M i k.castSucc = 0 := by
    rw [← project_apply M i k,e]; rfl
  have h₁ := part _ h.1
  have h₂ := part _ h.2.1
  have h₃ := part _ h.2.2
  refine ⟨h₁,h₂,h₃,?_⟩
  have bit : ∀ x y u v : F, x*u = 0 → y*v = 0 → (x+y)*(u+v) = 0 → x*v = 0 := by decide
  obtain ⟨x,y,u,v,rfl⟩ := m.2
  exact bit (x i) (y i) (u k.castSucc) (v k.castSucc) h₁ h₂ h₃

theorem classified {W : Space} {a : Z × D} (m : a ∈ lifts (vertical W)) :
    a ∈ graphs (vertical W) := by
  have o := outside m
  obtain ⟨k,x,y,u,v,rfl⟩ := m
  by_cases hu : u 4 = 0
  · refine (le_sup_left.trans le_sup_left : graph (vertical W) p (q+r) ≤ _)
      (mem_graph p (q+r) k ?_ ?_)
    · ext i j
      by_cases h : j = 4
      · subst j; simp [p,blocks,outer,hu]
      · exact (o i j h).1
    · ext i j
      by_cases h : j = 4
      · subst j
        simp [q,r,blocks,outer,hu,add_mul]
        rw [add_left_comm,ZModModule.add_self,add_zero]
      · obtain ⟨_,e,f,g⟩ := o i j h
        change (blocks x y u v).2.2.1 i j + (blocks x y u v).2.2.2 i j = _
        rw [e,f,g,add_zero]
  by_cases hv : v 4 = 0
  · refine (le_sup_right.trans le_sup_left : graph (vertical W) q 0 ≤ _)
      (mem_graph q 0 k ?_ ?_)
    · ext i j
      by_cases h : j = 4
      · subst j; simp [q,blocks,outer,hv]
      · exact (o i j h).2.1
    · ext i j
      by_cases h : j = 4
      · subst j; simp [blocks,outer,hv]
      · exact (o i j h).2.2.2.symm
  have eq : v 4 = u 4 := (show ∀ a b : F, a ≠ 0 → b ≠ 0 → a = b by decide) _ _ hv hu
  refine (le_sup_right : graph (vertical W) r p ≤ _) (mem_graph r p k ?_ ?_)
  · ext i j
    by_cases h : j = 4
    · subst j; simp [r,blocks,outer,eq,ZModModule.add_self]
    · exact (o i j h).2.2.1
  · ext i j
    by_cases h : j = 4
    · subst j; simp [p,blocks,outer,eq]
    · exact (o i j h).1.trans (o i j h).2.2.2.symm

theorem pure_bound (W : Space) :
    finrank F (Submodule.span F (lifts (vertical W))) ≤ 2 * finrank F (vertical W) :=
  (Submodule.finrank_mono (Submodule.span_le.mpr fun _ m => classified m)).trans
    (graphs_dim (vertical W))

/-- A vertical defect forces the entire product to be vertical. -/
theorem kernel_iff {W : Space} {a : Z × D} (m : a ∈ lifts W) :
    a ∈ lifts (vertical W) ↔ all4 takeFour a = 0 := by
  constructor
  · intro h
    refine Prod.ext ?_ (LinearMap.mem_ker.mp h.1.2)
    change project takeFour a.1 = 0
    ext i j
    rw [project_apply]
    exact (outside h i j.castSucc (Fin.castSucc_ne_last j)).2.2.2
  · intro h
    exact ⟨⟨m.1,LinearMap.mem_ker.mpr (congrArg Prod.snd h)⟩,m.2⟩

private theorem left_unique {x y u v x' y' u' v' : X}
    (e : blocks4 x y u v = blocks4 x' y' u' v') (n : blocks4 x y u v ≠ 0) :
    x = x' ∧ y = y' := by
  have bit : ∀ a b s t c d l m : F, (s ≠ 0 ∨ t ≠ 0) →
      a*t = c*m → a*s = c*l → b*t = d*m → (a+b)*(s+t) = (c+d)*(l+m) →
      (l ≠ 0 ∨ m ≠ 0) → a = c ∧ b = d := by decide
  obtain ⟨j,h,h'⟩ : ∃ j, (u j ≠ 0 ∨ v j ≠ 0) ∧ (u' j ≠ 0 ∨ v' j ≠ 0) := by
    by_contra! k
    apply n
    ext i l <;> by_cases z : u l ≠ 0 ∨ v l ≠ 0
    all_goals
      first
      | rw [e]; simp [blocks4,Matrix.vecMulVec_apply,(k l z).1,(k l z).2]
      | push Not at z; simp [blocks4,Matrix.vecMulVec_apply,z.1,z.2]
  have s (i : Fin 4) : x i = x' i ∧ y i = y' i := by
    exact bit _ _ (u j) (v j) _ _ (u' j) (v' j) h
      (congrArg (fun a => a.1 i j) e) (congrArg (fun a => a.2.1 i j) e)
      (congrArg (fun a => a.2.2.1 i j) e) (congrArg (fun a => a.2.2.2 i j) e) h'
  exact ⟨funext fun i => (s i).1,funext fun i => (s i).2⟩

theorem difference {W : Space} {a b : Z × D} (ha : a ∈ lifts W) (hb : b ∈ lifts W)
    (e : all4 takeFour a = all4 takeFour b) (n : all4 takeFour a ≠ 0) :
    a - b ∈ lifts (vertical W) := by
  have m : (a - b).2 ∈ vertical W := by
    refine ⟨W.sub_mem ha.1 hb.1,LinearMap.mem_ker.mpr ?_⟩
    exact congrArg Prod.snd (show all4 takeFour (a - b) = 0 by rw [map_sub,e,sub_self])
  obtain ⟨x,y,u,v,rfl⟩ := ha.2
  obtain ⟨x',y',u',v',rfl⟩ := hb.2
  rw [project_blocks,project_blocks] at e
  rw [project_blocks] at n
  obtain ⟨rfl,rfl⟩ := left_unique e n
  refine ⟨m,x,y,u-u',v-v',?_⟩
  ext i j <;> simp [blocks,outer,mul_sub]
  ring

end FifthColumn425
end
