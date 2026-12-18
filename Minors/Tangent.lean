module

public import Minors.Generic

/-! Rank accounting with free squares. As the space H of first variations
grows, we also count the restricted kernel elements whose diagonals vanish
on the annihilator of H. -/
@[expose] public section
namespace Minors
open Module Submodule
noncomputable section

variable {F U V J D ι : Type} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V]
variable (K : Submodule F (U × U → F)) (L : V →ₗ[F] U) (M : D → V →ₗ[F] U)

def supported (H : Submodule F (Dual F V)) : Submodule F (U × U → F) where
  carrier := {R | R ∈ K ∧ ∀ a x, x ∈ H.dualCoannihilator → R (L x,M a x) = 0}
  zero_mem' := ⟨zero_mem _,fun _ _ _ => rfl⟩
  add_mem' := fun h k => ⟨K.add_mem h.1 k.1,fun a x hx => by
    rw [Pi.add_apply,h.2 a x hx,k.2 a x hx,zero_add]⟩
  smul_mem' := fun c _ h => ⟨K.smul_mem c h.1,fun a x hx => by
    rw [Pi.smul_apply,h.2 a x hx,smul_zero]⟩

lemma supp_mono {H H' : Submodule F (Dual F V)} (le : H ≤ H') :
    supported K L M H ≤ supported K L M H' :=
  fun _ h => ⟨h.1,fun a x hx => h.2 a x (dualCoannihilator_anti le hx)⟩

instance supp_finite [FiniteDimensional F K] (H : Submodule F (Dual F V)) :
    FiniteDimensional F (supported K L M H) :=
  Submodule.finiteDimensional_of_le (show supported K L M H ≤ K from fun _ h => h.1)

variable [FiniteDimensional F V] [FiniteDimensional F K]

/-- A group adding a full extra dimension must either overlap the old
space or add a new kernel element. -/
lemma charge (H A : Submodule F (Dual F V)) (d : ℕ) (hd : finrank F A ≤ d+1)
    (z : V) (gen : A ≤ LinearMap.ker (Dual.eval F V z) → A = ⊥)
    (R : J → U × U → F) (hR : ∀ j, R j ∈ K)
    (T : J → D → V → Dual F V)
    (val : ∀ j a y x, T j a y x = R j (L x,M a y))
    (skew : ∀ j a x y, R j (L x,M a y) + R j (L y,M a x) = 0)
    (mem : ∀ j a y, T j a y ∈ A) :
    ∃ H' : Submodule F (Dual F V), H ≤ H' ∧
      finrank F H' + finrank F (supported K L M H) ≤
        finrank F H + d + finrank F (supported K L M H') ∧
      ∀ j a, T j a z ∈ H' := by
  by_cases van : ∀ j a, R j (L z,M a z) = 0
  · let B := A ⊓ LinearMap.ker (Dual.eval F V z)
    have dim : finrank F B ≤ d := by
      by_cases he : A ≤ LinearMap.ker (Dual.eval F V z)
      · unfold B; rw [gen he,bot_inf_eq,finrank_bot]; omega
      have lt : B < A := lt_of_le_not_ge inf_le_left (fun h => he (h.trans inf_le_right))
      have := Submodule.finrank_lt_finrank_of_lt lt
      omega
    refine ⟨H ⊔ B,le_sup_left,?_,fun j a => mem_sup_right ⟨mem j a z,?_⟩⟩
    · have := Submodule.finrank_sup_add_finrank_inf_eq H B
      have := Submodule.finrank_mono (supp_mono K L M (show H ≤ H ⊔ B from le_sup_left))
      omega
    · change T j a z z = 0
      rw [val,van]
  push Not at van
  obtain ⟨j,a,nz⟩ := van
  refine ⟨H ⊔ A,le_sup_left,?_,fun j a => mem_sup_right (mem j a z)⟩
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq H A
  have le := supp_mono K L M (show H ≤ H ⊔ A from le_sup_left)
  by_cases dis : H ⊓ A = ⊥
  · have lt : supported K L M H < supported K L M (H ⊔ A) := by
      apply lt_of_le_not_ge le
      intro bad
      have h : R j ∈ supported K L M (H ⊔ A) := by
        refine ⟨hR j,fun b x hx => ?_⟩
        rw [← val]
        exact (mem_dualCoannihilator x).mp hx _ (mem_sup_right (mem j b x))
      have hz : z ∈ H.dualCoannihilator ⊔ A.dualCoannihilator := by
        rw [← Subspace.dualCoannihilator_inf,dis,dualCoannihilator_bot]
        exact Submodule.mem_top
      obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
      have kill (w) : R j (L y,M a w) = 0 := by
        rw [← val]; exact (mem_dualCoannihilator y).mp hy _ (mem j a w)
      have add (u v w) : R j (L (u+v),M a w) = R j (L u,M a w) + R j (L v,M a w) := by
        rw [← val,map_add,val,val]
      apply nz
      have e := skew j a x (x+y)
      rw [add,kill,add_zero] at e
      rw [add,kill,add_zero]
      simpa only [(bad h).2 a x hx,add_zero] using e
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega
  have hn : finrank F (H ⊓ A : Submodule F (Dual F V)) ≠ 0 := mt Submodule.finrank_eq_zero.mp dis
  have := Submodule.finrank_mono le
  omega


def variation (f g : ι → Dual F U) (c : ι → F) (s : Finset ι) (a : D) (z : V) :
    Dual F V :=
  ∑ i ∈ s, c i • (g i (M a z) • (f i).comp L + f i (M a z) • (g i).comp L)

omit [FiniteDimensional F V] in
lemma variation_eval (f g : ι → Dual F U) (c : ι → F) (s : Finset ι) (a : D) (z x : V) :
    variation L M f g c s a z x = chunk f g c s (L x,M a z) := by
  rw [chunk_eval]
  simp only [variation,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.comp_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

variable [Fintype ι]

lemma accumulate (f g : ι → Dual F U) (c : J → ι → F) (z : V)
    (fg : ∀ i, f i (L z) = 0 → (f i).comp L = 0)
    (gg : ∀ i, g i (L z) = 0 → (g i).comp L = 0)
    (skew : ∀ j s, restrictPair L (chunk f g (c j) s) = 0 →
      ∀ a x y, chunk f g (c j) s (L x,M a y) + chunk f g (c j) s (L y,M a x) = 0)
    (hk : ∀ j s, restrictPair L (chunk f g (c j) s) = 0 → chunk f g (c j) s ∈ K)
    (hz : ∀ j, restrictPair L (chunk f g (c j) Finset.univ) = 0) :
    ∃ H : Submodule F (Dual F V),
      finrank F H + finrank F (supported K L M ⊥) ≤
        finrank F (qs (fun i => (f i).comp L) (fun i => (g i).comp L) Finset.univ) +
          finrank F (supported K L M H) ∧
      ∀ j a, variation L M f g (c j) Finset.univ a z ∈ H := by
  classical
  let u i := (f i).comp L
  let v i := (g i).comp L
  let P (s : Finset ι) (d : ℕ) :=
    (∀ j, restrictPair L (chunk f g (c j) s) = 0) →
    ∀ H : Submodule F (Dual F V), ∃ H' : Submodule F (Dual F V), H ≤ H' ∧
      finrank F H' + finrank F (supported K L M H) ≤
        finrank F H + d + finrank F (supported K L M H') ∧
      ∀ j a, variation L M f g (c j) s a z ∈ H'
  have small (s d) (hd : finrank F (fs u v s) ≤ d+1) : P s d := by
    intro h H
    apply charge K L M H (fs u v s) d hd z _ (fun j => chunk f g (c j) s)
      (fun j => hk j s (h j)) (fun j => variation L M f g (c j) s)
      (fun j => variation_eval L M f g (c j) s) (fun j => skew j s (h j))
    · intro j a y
      apply Submodule.sum_mem
      intro i hi
      apply Submodule.smul_mem
      apply Submodule.add_mem <;> apply Submodule.smul_mem
      · exact subset_span (.inl ⟨i,hi,rfl⟩)
      · exact subset_span (.inr ⟨i,hi,rfl⟩)
    · intro le
      apply le_bot_iff.mp
      apply span_le.mpr
      rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact fg i (le (show u i ∈ fs u v s from subset_span (.inl ⟨i,hi,rfl⟩)))
      · exact gg i (le (show v i ∈ fs u v s from subset_span (.inr ⟨i,hi,rfl⟩)))
  have inc (j s) : restrictPair L (chunk f g (c j) s) ∈ qs u v s := by
    rw [chunk,map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    exact Submodule.smul_mem _ _ (subset_span ⟨i,hi,rfl⟩)
  have join (s t : Finset ι) (d e) (st : Disjoint s t) (dis : Disjoint (qs u v s) (qs u v t))
      (ps : P s d) (pt : P t e) : P (s ∪ t) (d+e) := by
    intro h H
    have zs (j) : restrictPair L (chunk f g (c j) s) = 0 := by
      apply Submodule.disjoint_def.mp dis _ (inc j s)
      have eq := h j
      rw [chunk,Finset.sum_union st,map_add] at eq
      rw [chunk,eq_neg_of_add_eq_zero_left eq]
      exact Submodule.neg_mem _ (inc j t)
    have zt (j) : restrictPair L (chunk f g (c j) t) = 0 := by
      have eq := h j
      rw [show chunk f g (c j) (s ∪ t) = chunk f g (c j) s + chunk f g (c j) t
        from Finset.sum_union st,map_add,zs j,zero_add] at eq
      exact eq
    obtain ⟨A,ha,da,ma⟩ := ps zs H
    obtain ⟨B,hb,db,mb⟩ := pt zt A
    refine ⟨B,ha.trans hb,by omega,?_⟩
    intro j a
    rw [variation,Finset.sum_union st]
    exact B.add_mem (hb (ma j a)) (mb j a)
  obtain ⟨H,_,dim,mem⟩ := group_induction u v P small join hz ⊥
  rw [finrank_bot,zero_add] at dim
  exact ⟨H,dim,mem⟩


def diff (P : U → F) (x : U × U) : F := P (x.1+x.2) - P x.1 - P x.2

/-- The targets have zero restrictions and zero tangent diagonals.
Only their polar forms need to be computed. -/
theorem restriction_bound [Infinite F] [Fintype J] [Fintype D]
    {A : Type} [Fintype A] (extra : A → Dual F V)
    (B : V →ₗ[F] U) (N : D → V →ₗ[F] U) (P : J → U × U → F)
    (li : LinearIndependent F P) (f g : ι → Dual F U) (c : J → ι → F)
    (rep : ∀ j u v, ∑ i, c j i * quad (f i) (g i) (u,v) = P j (u,v))
    (zero : ∀ j t x y, P j (pencil B N t x,pencil B N t y) = 0)
    (diag : ∀ j t a x, P j (pencil B N t x,N a x) = 0) :
    ∃ (z : V) (t : D → F) (H : Submodule F (Dual F V)),
      (∀ i, extra i z = 0 → extra i = 0) ∧
      Fintype.card J + finrank F H ≤ Fintype.card ι ∧
      ∀ j a (h : Dual F V), (∀ x, P j (pencil B N t x,N a z) = h x) → h ∈ H := by
  classical
  obtain ⟨t,skew⟩ := choose_parameter B N f g c
  let L := pencil B N t
  let u i := (f i).comp L
  let v i := (g i).comp L
  obtain ⟨z,hz⟩ := generic_linear
    (Finset.univ.image extra ∪ (Finset.univ.image u ∪ Finset.univ.image v))
  let Q i := quad (f i) (g i)
  let W := span F (Set.range Q)
  let K := W ⊓ LinearMap.ker (restrictPair L)
  let _ : FiniteDimensional F W := FiniteDimensional.span_of_finite F (Set.finite_range Q)
  let _ : FiniteDimensional F K := Submodule.finiteDimensional_of_le (show K ≤ W from inf_le_left)
  have hk (j s) (h : restrictPair L (chunk f g (c j) s) = 0) : chunk f g (c j) s ∈ K :=
    ⟨W.sum_mem fun i _ => W.smul_mem _ (subset_span (Set.mem_range_self i)),h⟩
  have eq (j) : chunk f g (c j) Finset.univ = P j := by
    funext p
    simpa only [chunk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using rep j p.1 p.2
  have vanish (j) : restrictPair L (chunk f g (c j) Finset.univ) = 0 := by
    rw [eq]; funext p; exact zero j t p.1 p.2
  obtain ⟨H,dim,mem⟩ := accumulate K L N f g c z
    (fun i => hz _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
    (fun i => hz _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem v (Finset.mem_univ i))))) skew hk vanish
  refine ⟨z,t,H,fun i => hz _ (Finset.mem_union_left _
    (Finset.mem_image_of_mem extra (Finset.mem_univ i))),?_,?_⟩
  · have le : span F (Set.range P) ≤ supported K L N ⊥ := by
      apply span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨eq j ▸ hk j _ (vanish j),fun a x _ => diag j t a x⟩
    have low := Submodule.finrank_mono le
    rw [finrank_span_eq_card li] at low
    have up := Submodule.finrank_mono (show supported K L N H ≤ K from fun _ h => h.1)
    have im : W.map (restrictPair L) = qs u v Finset.univ := by
      unfold W qs
      rw [Submodule.map_span,← Set.range_comp,Finset.coe_univ,Set.image_univ]
      rfl
    have rk : finrank F (W.map (restrictPair L)) + finrank F K = finrank F W :=
      rankMap _ _
    rw [im] at rk
    have hw : finrank F W ≤ Fintype.card ι := finrank_range_le_card Q
    change finrank F H + finrank F (supported K L N ⊥) ≤ finrank F (qs u v Finset.univ) + finrank F (supported K L N H) at dim
    omega
  · intro j a h he
    have e : variation L N f g (c j) Finset.univ a z = h := by
      apply LinearMap.ext
      intro x
      rw [variation_eval,eq]; exact he x
    exact e ▸ mem j a
