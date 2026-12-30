import Binary425Exact.FifthColumn

/-!
# Choosing the projected products

Quotient out the span of all pure fifth-column products. A basis in the
quotient needs one lift per selected projection, and the projections
are distinct and nonzero. They span the required projected space.
-/

set_option autoImplicit false
noncomputable section
namespace FifthBasis425
open Module Projection425 ColumnProjection425 FifthColumn425 ProductSpan425

def pure (W : Space) := Submodule.span F (lifts (vertical W))

def target (W : Space) := (⊤ : Submodule F Z).prod W

theorem pure_le (W : Space) : pure W ≤ target W :=
  Submodule.span_le.mpr fun _ m => ⟨Submodule.mem_top,m.1.1⟩

theorem pure_zero (W : Space) : pure W ≤ (all4 takeFour).ker := by
  apply Submodule.span_le.mpr
  intro a m
  exact LinearMap.mem_ker.mpr ((kernel_iff (W:=W) (a:=a) ⟨m.1.1,m.2⟩).mp m)

theorem size {W : Space} (d : finrank F W = 12) :
    finrank F ((target W).map (pure W).mkQ) + finrank F (pure W) = 32 := by
  have e : ((pure W).mkQ.domRestrict (target W)).ker.map (target W).subtype = pure W := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      have h : x.val ∈ (pure W).mkQ.ker := m
      rwa [Submodule.ker_mkQ] at h
    intro h
    refine ⟨⟨_,pure_le W h⟩,?_,rfl⟩
    change y ∈ (pure W).mkQ.ker
    rwa [Submodule.ker_mkQ]
  have h := LinearMap.finrank_range_add_finrank_ker ((pure W).mkQ.domRestrict (target W))
  rw [LinearMap.range_domRestrict,← Submodule.finrank_map_subtype_eq (target W),e] at h
  rw [h,target,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,finrank_top,d]
  simp [Z,finrank_matrix]

theorem real_product {z : Truth425.Case} {W : Space} {a : Z × D} (m : a ∈ active z W) :
    a ∈ lifts W := by
  obtain ⟨x,y,u,v,e,_⟩ := mem_available m.1
  exact ⟨m.2,x,y,u,v,e⟩

/-- Choose exactly 32 minus the pure rank, with pairwise distinct projections. -/
theorem select {z : Truth425.Case} {W : Space} (d : finrank F W = 12) (c : complete z W) :
    ∃ b : Fin (32 - finrank F (pure W)) → Z × D,
      (∀ i, b i ∈ active z W) ∧ (∀ i, all4 takeFour (b i) ≠ 0) ∧
      Function.Injective (all4 takeFour ∘ b) ∧
      Submodule.span F (Set.range b) ⊔ pure W = target W := by
  classical
  let s := (pure W).mkQ '' active z W
  have hs : Submodule.span F s = (target W).map (pure W).mkQ := by
    unfold s
    rw [← Submodule.map_span,c]
    rfl
  have base := Submodule.exists_fun_fin_finrank_span_eq F s
  have n : finrank F (Submodule.span F s) = 32 - finrank F (pure W) := by
    rw [hs]
    have := size d
    omega
  rw [n] at base
  obtain ⟨a,m,sp,ind⟩ := base
  choose b good eb using (show ∀ i, ∃ t ∈ active z W, (pure W).mkQ t = a i from m)
  have nz (i) : all4 takeFour (b i) ≠ 0 := by
    intro e
    have k : b i ∈ pure W := Submodule.subset_span ((kernel_iff (real_product (good i))).mpr e)
    apply ind.ne_zero i
    rw [← eb]
    exact (Submodule.Quotient.mk_eq_zero _).mpr k
  refine ⟨b,good,nz,?_,?_⟩
  · intro i j h
    have sub : b i - b j ∈ pure W :=
      Submodule.subset_span (difference (real_product (good i)) (real_product (good j)) h (nz i))
    apply ind.injective
    rw [← eb,← eb,← LinearMap.sub_mem_ker_iff,Submodule.ker_mkQ]
    exact sub
  · have k : a = (pure W).mkQ ∘ b := funext fun i => (eb i).symm
    rw [k,Set.range_comp,← Submodule.map_span,hs] at sp
    have e := congrArg (Submodule.comap (pure W).mkQ) sp
    rwa [Submodule.comap_map_eq,Submodule.comap_map_eq,Submodule.ker_mkQ,
      sup_eq_left.mpr (pure_le W)] at e

theorem projected_span {W : Space} {J : Type} {b : J → Z × D}
    (sp : Submodule.span F (Set.range b) ⊔ pure W = target W) :
    Submodule.span F (Set.range (all4 takeFour ∘ b)) =
      (⊤ : Submodule F Q).prod (W.map (defects4 takeFour)) := by
  have zero : (pure W).map (all4 takeFour) = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨a,m,rfl⟩
    exact LinearMap.mem_ker.mp (pure_zero W m)
  have e := congrArg (Submodule.map (all4 takeFour)) sp
  rw [Submodule.map_sup,zero,sup_bot_eq] at e
  rw [Set.range_comp,← Submodule.map_span,e]
  have g := project_span W _ _ section_four (target W : Set (Z × D)) (Submodule.span_eq _)
  rwa [← Submodule.map_span,Submodule.span_eq] at g

/-- The two rank checks on a subset of projections before solving for the last bits. -/
theorem projected_ranks {W : Space} {J : Type} {b : J → Z × D}
    (d : finrank F W = 12) (sp : Submodule.span F (Set.range b) ⊔ pure W = target W) :
    let S := Submodule.span F (Set.range (all4 takeFour ∘ b))
    finrank F (S.map (LinearMap.snd F Q Defect)) + finrank F (vertical W) = 12 ∧
    finrank F S + finrank F (vertical W) = 28 := by
  change _ ∧ _
  rw [projected_span sp]
  have e : ((⊤ : Submodule F Q).prod (W.map (defects4 takeFour))).map
      (LinearMap.snd F Q Defect) = W.map (defects4 takeFour) := by
    apply le_antisymm
    · rintro _ ⟨a,m,rfl⟩
      exact m.2
    exact fun a m => ⟨(0,a),⟨Submodule.mem_top,m⟩,rfl⟩
  rw [e,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,finrank_top]
  have dim : finrank F Q = 16 := by simp [Q,finrank_matrix]
  have := vertical_dim W
  omega

def viable (z : Truth425.Case) (W : Space) : Prop :=
    let s := finrank F (pure W)
    let k := finrank F (vertical W)
    k ≤ 2 ∧ s ≤ 2 * k ∧
    ∃ b : Fin (32 - s) → Z × D,
      (∀ i, b i ∈ active z W) ∧ (∀ i, all4 takeFour (b i) ≠ 0) ∧
      Function.Injective (all4 takeFour ∘ b) ∧
      Submodule.span F (Set.range b) ⊔ pure W = target W ∧
      (let S := Submodule.span F (Set.range (all4 takeFour ∘ b))
       finrank F (S.map (LinearMap.snd F Q Defect)) + k = 12 ∧ finrank F S + k = 28)

/-- A complete list must provide sufficiently many distinct nonzero projections. -/
theorem required {z : Truth425.Case} {W : Space} (d : finrank F W = 12) (c : complete z W) :
    viable z W := by
  obtain ⟨b,m,n,i,sp⟩ := select d c
  exact ⟨fifth_bound d c,pure_bound W,b,m,n,i,sp,projected_ranks d sp⟩

end FifthBasis425
end
