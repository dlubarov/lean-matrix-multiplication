module

public import Minors.Split

/-! Group restricted products by growing a maximal subset of a basis.
An expansion straddling the cut would let us enlarge it. -/
@[expose] public section

namespace Minors
open Module Submodule
noncomputable section
variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]

lemma fs_one [FiniteDimensional F V] (a b : ι → Dual F V) (i : ι) :
    finrank F (fs a b {i}) ≤ 2 := by
  classical
  have h := finrank_span_finset_le_card (R:=F) ({a i,b i} : Finset (Dual F V))
  rw [Set.finrank, Finset.coe_insert, Finset.coe_singleton] at h
  have le : fs a b {i} ≤ span F {a i,b i} := by
    apply span_le.mpr
    rintro _ (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> simp only [Finset.mem_coe, Finset.mem_singleton] at hj <;> subst j <;> apply subset_span <;> simp
  exact (Submodule.finrank_mono le).trans (h.trans (show ({a i,b i} : Finset _).card ≤ 2 by by_cases he : a i = b i <;> simp [he]))

variable [FiniteDimensional F V]

lemma split_basis [DecidableEq ι] (a b : ι → Dual F V) (s : Finset ι) (hs : s.Nonempty) :
    ∃ t ⊆ s, t.Nonempty ∧ finrank F (fs a b t) ≤ t.card+1 ∧
      ∀ u v : Dual F V, quad u v ∈ qs a b s →
      quad u v ∈ qs a b t ∨ quad u v ∈ qs a b (s \ t) := by
  classical
  let C := s.powerset.filter (fun t => finrank F (fs a b t) ≤ t.card + 1)
  obtain ⟨i,hi⟩ := hs
  have one : {i} ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.singleton_subset_iff.mpr hi), by simpa using fs_one a b i⟩
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image C Finset.card ⟨_,one⟩
  obtain ⟨hts,hgood⟩ := Finset.mem_filter.mp ht
  have sub := Finset.mem_powerset.mp hts
  have pos := hmax _ one
  refine ⟨t,sub,Finset.card_pos.mp (by simpa using pos),hgood,?_⟩
  intro u v h
  have sup : qs a b t ⊔ qs a b (s \ t) = qs a b s := by
    unfold qs
    rw [← span_union, ← Set.image_union, ← Finset.coe_union, Finset.union_sdiff_of_subset sub]
  rw [← sup] at h
  obtain ⟨X,hX,Y,hY,he⟩ := Submodule.mem_sup.mp h
  by_cases xn : X = 0
  · exact Or.inr (by simpa [xn,← he] using hY)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' F).mp hY
  let d := (s \ t).filter (fun j => c j ≠ 0)
  have ce : ∑ j : d, c j • quad (a j) (b j) = Y := by
    rw [← Finset.sum_subtype d (fun _ => Iff.rfl) (fun j => c j • quad (a j) (b j))]
    exact (Finset.sum_filter_of_ne (p:=fun j => c j ≠ 0) (fun j _ hj hzero => hj (by simp [hzero]))).trans hc
  have hj (j : d) : c j ≠ 0 := (Finset.mem_filter.mp j.property).2
  have bound := add_factors a b t d u v X xn hX (fun j => c j) hj (by rw [ce,he])
  have ds := show d ⊆ s \ t from Finset.filter_subset _ _
  have dj : Disjoint t d := Finset.disjoint_left.mpr fun _ ht' hd =>
    (Finset.mem_sdiff.mp (ds hd)).2 ht'
  have mem : t ∪ d ∈ C := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset sub (ds.trans Finset.sdiff_subset)),?_⟩
    rw [Finset.card_union_of_disjoint dj]; omega
  have le := hmax _ mem
  rw [Finset.card_union_of_disjoint dj] at le
  have em : d = ∅ := Finset.card_eq_zero.mp (by omega)
  have yn : Y = 0 := by
    rw [← ce]
    rw [← Finset.sum_subtype d (fun _ => Iff.rfl) (fun j => c j • quad (a j) (b j)),em,Finset.sum_empty]
  exact Or.inl (by simpa [yn,← he] using hX)

omit [FiniteDimensional F V] in
lemma fs_zero_single [DecidableEq ι] (a b : ι → Dual F V) (i : ι)
    (h : quad (a i) (b i) = 0) : finrank F (fs a b {i}) ≤ 1 := by
  have aux (u : Dual F V) (ha : a i ∈ F ∙ u) (hb : b i ∈ F ∙ u) : finrank F (fs a b {i}) ≤ 1 := by
    have h : fs a b {i} ≤ F ∙ u := by
      apply span_le.mpr
      rintro _ (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩) <;> simp only [Finset.mem_coe, Finset.mem_singleton] at hj
      · exact hj.symm ▸ ha
      · exact hj.symm ▸ hb
    refine (Submodule.finrank_mono h).trans ?_
    by_cases hu : u = 0
    · rw [hu,span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton hu).le
  by_cases ha : a i = 0
  · exact aux (b i) (by simp [ha]) (mem_span_singleton_self _)
  obtain ⟨x,hx⟩ : ∃ x, a i x ≠ 0 := by
    by_contra! hn; exact ha (LinearMap.ext hn)
  have hb : b i = (-(b i x) / a i x) • a i := by
    ext y
    have e := congrFun h (x,y)
    change a i x * b i y + b i x * a i y = 0 at e
    simp only [LinearMap.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  exact aux (a i) (mem_span_singleton_self _) (mem_span_singleton.mpr ⟨_,hb.symm⟩)

/-- Induct over groups without storing a partition. -/
lemma group_induction [Fintype ι] [DecidableEq ι] (a b : ι → Dual F V)
    (P : Finset ι → ℕ → Prop)
    (small : ∀ s d, finrank F (fs a b s) ≤ d+1 → P s d)
    (join : ∀ s t d e, Disjoint s t → Disjoint (qs a b s) (qs a b t) →
      P s d → P t e → P (s ∪ t) (d+e)) :
    P Finset.univ (finrank F (qs a b Finset.univ)) := by
  classical
  let Q i := quad (a i) (b i)
  obtain ⟨β,i,inj,eq,li⟩ := exists_linearIndependent' F Q
  let _ := Fintype.ofInjective _ inj
  let u := a ∘ i
  let v := b ∘ i
  have aux (s : Finset β) (T : Finset ι)
      (mem : ∀ j ∈ T, Q j ∈ qs u v s) : P T s.card := by
    induction s using Finset.strongInductionOn generalizing T with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl|hs
      · have zero (j) (hj : j ∈ T) : Q j = 0 := by simpa [qs] using mem j hj
        clear mem
        induction T using Finset.induction_on with
        | empty => apply small; unfold fs; rw [Finset.coe_empty,Set.image_empty,Set.image_empty,Set.union_empty,span_empty,finrank_bot]; omega
        | @insert j T hj h =>
          have e := zero j (Finset.mem_insert_self _ _)
          have h1 := small {j} 0 (fs_zero_single a b j e)
          have h2 := h (fun k hk => zero k (Finset.mem_insert_of_mem hk))
          have z : qs a b {j} = ⊥ := by simp [qs,show quad (a j) (b j) = 0 from e]
          simpa using join _ _ _ _ (Finset.disjoint_singleton_left.mpr hj) (by rw [z]; simp) h1 h2
      obtain ⟨t,sub,ne,dim,split⟩ := split_basis u v s hs
      let p j := Q j ∈ qs u v t ∧ Q j ≠ 0
      let A := T.filter p
      let B := T.filter (fun j => ¬ p j)
      have ma (j) (hj : j ∈ A) : Q j ∈ qs u v t := (Finset.mem_filter.mp hj).2.1
      have mb (j) (hj : j ∈ B) : Q j ∈ qs u v (s \ t) := by
        obtain ⟨h,h'⟩ := Finset.mem_filter.mp hj
        by_cases z : Q j = 0
        · rw [z]; exact zero_mem _
        exact (split _ _ (mem j h)).resolve_left (fun e => h' ⟨e,z⟩)
      have dis : Disjoint (qs u v t) (qs u v (s \ t)) := li.disjoint_span_image
        (Set.disjoint_left.mpr fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
      have l : qs a b A ≤ qs u v t := span_le.mpr (by rintro _ ⟨j,h,rfl⟩; exact ma j h)
      have r : qs a b B ≤ qs u v (s \ t) := span_le.mpr (by rintro _ ⟨j,h,rfl⟩; exact mb j h)
      have pa : P A t.card := by
        by_cases h : t = s
        · apply small
          have le : fs a b A ≤ fs u v t := by
            have both (j) (hj : j ∈ A) : a j ∈ fs u v t ∧ b j ∈ fs u v t := by
              have z := (Finset.mem_filter.mp hj).2.2
              exact product_in u v t _ _ (ma j hj) z
            apply span_le.mpr
            rintro _ (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)
            · exact (both j hj).1
            · exact (both j hj).2
          exact (Submodule.finrank_mono le).trans dim
        exact ih t (lt_of_le_of_ne sub h) A ma
      have ss : s \ t ⊂ s := by
        refine ⟨Finset.sdiff_subset,?_⟩
        obtain ⟨j,hj⟩ := ne
        exact fun h => (Finset.mem_sdiff.mp (h (sub hj))).2 hj
      have ab : Disjoint A B := Finset.disjoint_left.mpr fun _ h k => (Finset.mem_filter.mp k).2 (Finset.mem_filter.mp h).2
      have res := join A B _ _ ab (dis.mono l r) pa (ih _ ss B mb)
      rw [show A ∪ B = T from Finset.filter_union_filter_not_eq _ _,
        Finset.card_sdiff_of_subset sub, Nat.add_sub_of_le (Finset.card_le_card sub)] at res
      exact res
  have e : qs a b Finset.univ = span F (Set.range Q) := by simp [qs,Q]
  rw [e,← eq,finrank_span_eq_card li]
  rw [← Finset.card_univ]
  apply aux
  intro j _
  have h : qs u v Finset.univ = span F (Set.range Q) := by
    unfold qs
    rw [Finset.coe_univ,Set.image_univ]
    exact eq
  rw [h]
  exact subset_span (Set.mem_range_self _)
