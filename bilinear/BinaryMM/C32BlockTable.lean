import BinaryMM.C31Full

/-!
# 32. Strengthening the two-row support table
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.TableProof
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- TableStart
/-! Starting bounds from ruling planes of size eighteen and triples of size twenty-three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {ξ : Level}

def base : Level := ⟨13,24,25,27,29,32⟩

def All (ξ : Level) (a b c : M →ₗ[F] (I → F)) := Data ξ a ∧ Data ξ b ∧ Data ξ c

omit [Fintype I] in
theorem All.cycle (f : All ξ a b c) : All ξ b c a := ⟨f.2.1,f.2.2,f.1⟩

omit [Fintype I] in
theorem All.reverse (f : All ξ a b c) :
    All ξ (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) :=
  ⟨f.2.2.flip,f.2.1.flip,f.1.flip⟩

omit [Fintype I] in
theorem seed_data (pa : Planes a) (fa : FullRulings a) (p : PlaneSupports a) :
    Data done a := by
  refine ⟨pa,fa,?_⟩
  intro H s f m
  obtain ⟨z,l,r,d,g,i,j,k,t⟩ := p _ _ f m
  exact ⟨z,l,r,d,g,i,j,k,t⟩

theorem to_base (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (f : All done a b c) : Data base a := by
  obtain ⟨pa,pb,pc⟩ := f
  refine ⟨pa.plane,pa.full,?_⟩
  intro H s fit m
  obtain ⟨u,v,w,t,_,_,r,x,y⟩ := pa.layer _ _ fit m
  refine ⟨u,v,w,t,fun d => (floor e n pa pb pc fit m d).1,?_,r,x,y⟩
  intro d
  change 25 ≤ s.card
  rcases m with w|h
  · have := narrow_cost e n pa.plane pb.plane pc.plane fit w d
    omega
  have := low_cost e n pa.plane pb.plane pc.plane fit h d
  omega

omit [Fintype I] in
theorem seed_rule (pa : Start18 a) (fa : FullRulings a) : RulingStart a := by
  intro v m
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact fun H d s f => (by decide : 17 ≤ 23).trans ((pa v m).1.2 H d s f)
  · exact fun H d s f => (by decide : 22 ≤ 28).trans ((fa v m).1 H d s f)
  · exact fun H d s f => (by decide : 17 ≤ 23).trans ((pa v m).2.2 H d s f)
  exact fun H d s f => (by decide : 22 ≤ 28).trans ((fa v m).2 H d s f)

theorem initial (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) : All base a b c := by
  obtain ⟨⟨ra,rb,rc⟩,fa,fb,fc⟩ := from_eighteen e n pa pb pc
  obtain ⟨qa,qb,qc⟩ := support_iteration e n (seed_rule pa fa) (seed_rule pb fb) (seed_rule pc fc)
  have st : All done a b c := ⟨seed_data ra fa qa,seed_data rb fb qb,seed_data rc fc qc⟩
  exact ⟨to_base e n st,to_base e.cycle n st.cycle,to_base e.cycle.cycle n st.cycle.cycle⟩
end

-- TableCoordinate
/-! A rank-one complement to the kernel of a chosen list of evaluations. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {ξ : Level}

omit [Fintype I] in
theorem coordinate_cut (g : M →ₗ[F] (I → F)) :
    ∃ (J : Type) (_ : Fintype J) (p q : J → V) (l : M →ₗ[F] (J → F)) (r : M →ₗ[F] M),
      Fintype.card J = finrank F g.range ∧
      (∀ y, g (r y) = 0) ∧ (∀ y, y = r y + ∑ j, l y j • ruling (p j) (q j)) := by
  let d (t : Fin 4 × Fin 4) := g.rangeRestrict (ruling (unit t.1) (unit t.2))
  have sp : ⊤ ≤ Submodule.span F (Set.range d) := by
    rintro ⟨_,x,rfl⟩ _
    have eq : x = ∑ i, ∑ j, x i j • ruling (unit j) (unit i) := by
      ext i j
      simp [unit,ruling]
    change g.rangeRestrict x ∈ _
    rw [eq,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  obtain ⟨J,f,inj,eq,li⟩ := exists_linearIndependent' F d
  let _ : Fintype J := Fintype.ofInjective f inj
  let B := Basis.mk li (eq.symm ▸ sp)
  let l := B.equivFun.toLinearMap.comp g.rangeRestrict
  let p (j : J) := unit (f j).1
  let q (j : J) := unit (f j).2
  let y : M →ₗ[F] M := ∑ j, ((LinearMap.proj j).comp l).smulRight (ruling (p j) (q j))
  have value (x) : y x = ∑ j, l x j • ruling (p j) (q j) := by
    unfold y
    rw [LinearMap.sum_apply]
    rfl
  refine ⟨J,inferInstance,p,q,l,LinearMap.id-y,(finrank_eq_card_basis B).symm,?_,?_⟩
  · intro x
    change g (x-y x) = 0
    rw [map_sub,value,map_sum,sub_eq_zero]
    have z := congrArg Subtype.val (B.sum_repr (g.rangeRestrict x))
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower] at z
    simp only [map_smul]
    have val (w : M) : (g.rangeRestrict w).val = g w := rfl
    simpa only [l,B,Basis.coe_mk,d,p,q,Function.comp_apply,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,Basis.equivFun_apply,val] using z.symm
  intro x
  rw [← value]
  exact (sub_add_cancel x (y x)).symm
end

-- TableRestore
/-! Each rank-one direction costs two terms on a plane block. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {ξ : Level}

theorem images_eq (H : Space) : finrank F (images (rev H)) = width H := by
  refine le_antisymm ((images_dim _).trans_eq ?_) ?_
  · rw [height,rev_rev]
  rw [← rev_rev H]
  change height (rev H) ≤ finrank F (images (rev (rev (rev H))))
  rw [rev_rev]
  exact height_le (fun _ m v => annihilates m v)

def through (v y : V) : M →ₗ[F] F where
  toFun A := dot (mv A y) v
  map_add' := by intros; simp [mv_sum]
  map_smul' := by
    intro c A
    have z : mv (c • A) y = c • mv A y := by
      ext
      simp [mv,mul_assoc,mul_sum]
    rw [z,map_smul,LinearMap.smul_apply]
    rfl

theorem restore_two (w : width H = 2) (p q : V) :
    ∃ (l : Fin 2 → Geo.D H) (a : Fin 2 → Geo.D M),
      (∀ i, ∃ z, l i z ≠ 0) ∧
      ∀ (z : H) (A : M), trABC A (ruling p q) z.val = ∑ i, l i z * a i A := by
  let W := images (rev H)
  have d := (images_eq H).trans w
  let B : Basis (Fin 2) F W := (Module.finBasis F W).reindex (finCongr d)
  let f := ((rowAction p).domRestrict H).codRestrict W (fun x => by
    change rowAction p x.val ∈ images (rev H)
    rw [← see_row]
    exact annihilates (rev_mem x.property) p)
  let g (j : Fin 2) : Geo.D H := ((LinearMap.proj j).comp B.equivFun.toLinearMap).comp f
  have non : ∃ l : Geo.D H, l ≠ 0 := by
    have pos : 0 < finrank F H := by
      by_contra! no
      have e := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)
      have : width H = 0 := by
        rw [e]
        unfold width
        have h : evaluate (⊥ : Space) = 0 := by
          apply LinearMap.ext
          intro v
          apply LinearMap.ext
          intro z
          funext i
          have ez : z.val = 0 := z.property
          change mv z.val v i = 0
          simp [ez,mv]
        rw [h,LinearMap.range_zero,finrank_bot]
      omega
    let _ : Nontrivial (Geo.D H) := finrank_pos_iff.mp
      (show 0 < finrank F (H →ₗ[F] F) by rw [finrank_linearMap_self]; exact pos)
    exact exists_ne _
  obtain ⟨l,nl⟩ := non
  refine ⟨fun j => if g j = 0 then l else g j,
    fun j => if g j = 0 then 0 else through (B j).val q,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact DFunLike.ne_iff.mp nl
    exact DFunLike.ne_iff.mp (by assumption)
  intro z A
  have e : ∑ i, g i z • (B i).val = rowAction p z.val := by
    have val : (f z).val = rowAction p z.val := rfl
    have eq := congrArg Subtype.val (B.sum_repr (f z))
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,g,LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap,Basis.equivFun_apply,val,LinearMap.proj_apply] using eq
  rw [trace_ruling]
  change dot (mv A q) (rowAction p z.val) = _
  rw [← e,map_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  by_cases hi : g i = 0
  · simp [hi]
  rw [ite_eq_right hi,ite_eq_right hi,map_smul]
  rfl
end

-- TableRepair
/-! Normalizing the formula on the complement of a prefix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {ξ : Level}

variable {X : Type} [AddCommGroup X] [Module F X] {J : Type}

def glue (l : X →ₗ[F] (I → F)) (r : X →ₗ[F] (J → F)) :
    X →ₗ[F] (I ⊕ J → F) where
  toFun x := Sum.elim (l x) (r x)
  map_add' x y := by ext (i|j) <;> simp
  map_smul' c x := by ext (i|j) <;> simp

theorem tri_glue [Fintype J] (u v w : I → F) (l m n : J → F) :
    tri (Sum.elim u l) (Sum.elim v m) (Sum.elim w n) = tri u v w + tri l m n := by
  simp [tri,Fintype.sum_sum_type]

theorem repair (w : width H = 2) (rep : Formula H h a b) (s : Finset I) :
    ∃ (J : Type) (_ : Fintype J) (r : M →ₗ[F] M)
      (u : H →ₗ[F] (J → F)) (v l : M →ₗ[F] (J → F)),
      Fintype.card J = 2 * finrank F ((readAt s).comp b).range ∧
      (∀ i, ∃ z, u z i ≠ 0) ∧ (∀ y i, i ∈ s → b (r y) i = 0) ∧
      (∀ y, l y = 0 → r y = y) ∧
      ∀ (z : H) x y, trABC x y z.val = tri (readAt sᶜ (h z)) (readAt sᶜ (a x)) (readAt sᶜ (b (r y))) +
        tri (u z) (v x) (l y) := by
  obtain ⟨L,inst,p,q,f,r,size,miss,dec⟩ := coordinate_cut ((readAt s).comp b)
  choose u v hu eq using fun j => restore_two w (p j) (q j)
  let U := LinearMap.pi fun i : L × Fin 2 => u i.1 i.2
  let V' := LinearMap.pi fun i : L × Fin 2 => v i.1 i.2
  let F' := LinearMap.pi fun i : L × Fin 2 => (LinearMap.proj i.1).comp f
  have out (y i) (m : i ∈ s) : b (r y) i = 0 := congrFun (miss y) ⟨i,m⟩
  refine ⟨L × Fin 2,inferInstance,r,U,V',F',?_,fun i => hu _ _,out,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,size,mul_comm]
  · intro y hy
    have z (j : L) : f y j = 0 := congrFun hy (j,0)
    simpa only [z,zero_smul,sum_const_zero,add_zero] using (dec y).symm
  intro z x y
  have off : trABC x (r y) z.val =
      tri (readAt sᶜ (h z)) (readAt sᶜ (a x)) (readAt sᶜ (b (r y))) := by
    rw [rep]
    let m (i : I) := h z i * a x i * b (r y) i
    change ∑ i, m i = ∑ i : ↥sᶜ, m i.val
    rw [← sum_subtype sᶜ (fun _ => Iff.rfl) m]
    symm
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact mul_eq_zero_of_right _ (out y i (by simpa using hi))
  let A : M →ₗ[F] F :=
    { toFun t := tri (h z) (a x) (b t)
      map_add' := by intros; simp [tri,mul_add,sum_add_distrib]
      map_smul' := by intros; simp [tri,mul_sum,mul_left_comm] }
  have val (t) : A t = trABC x t z.val := (rep _ _ _).symm
  rw [← val,← off,← val]
  conv => lhs; rw [dec y,map_add,map_sum]
  congr 1
  unfold tri
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  rw [map_smul,val,eq j,smul_eq_mul,mul_comm,sum_mul]
  rfl
end

-- TablePrefix
/-! Every set of positions can be replaced simultaneously with the remaining
pivots. This gives a budget for the support of any prefix of the relations. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {ξ : Level}

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {D : Submodule F (I → F)} {k : ℕ}

omit [FiniteDimensional F X] in
theorem cost_on {X₀ : Type} [AddCommGroup X₀] [Module F X₀] (rep : Formula H h a b) (price : Cost H k)
    (act : ∀ i, ∃ z, h z i ≠ 0)
    (j : X₀ →ₗ[F] (I → F)) (orth : ∀ z p y, tri (h z) (j p) (b y) = 0)
    (u : X →ₗ[F] M) (miss : ∀ z : H, ∀ x y, trABC x (u y) z.val = 0) :
    k + finrank F j.range + finrank F (b.comp u).range ≤ Fintype.card I := by
  obtain ⟨t,f,g,num,del⟩ := two_sided_elimination h a b j (b.comp u) act orth
    (fun z x y => (rep z x _).symm.trans (miss z x y)) (fun z p y => orth z p (u y))
  have r : Formula H ((readAt t).comp h) ((readAt t).comp f) ((readAt t).comp g) := by
    intro z x y
    rw [rep,del]
    exact sum_subtype t (fun _ => Iff.rfl) (fun i => h z i * f x i * g y i)
  have v := price t _ _ _ r
  rw [Fintype.card_coe] at v
  omega

theorem prefix_bound (w : width H = 2) (rep : Formula H h a b) (price : Cost H k)
    (act : ∀ i, ∃ z, h z i ≠ 0)
    (orth : ∀ z (p : D) y, tri (h z) p.val (b y) = 0)
    (u : X →ₗ[F] M) (miss : ∀ z : H, ∀ x y, trABC x (u y) z.val = 0) (s : Finset I) :
    k + finrank F ((readAt sᶜ).comp D.subtype).range + finrank F (b.comp u).range ≤
      sᶜ.card + 2 * finrank F ((readAt s).comp b).range := by
  obtain ⟨J,inst,r,L,R,C,size,live,off,proj,eq⟩ := repair w rep s
  let l := glue ((readAt sᶜ).comp h) L
  let m := glue ((readAt sᶜ).comp a) R
  let q := glue ((readAt sᶜ).comp (b.comp r)) C
  let j := glue ((readAt sᶜ).comp D.subtype) (0 : D →ₗ[F] (J → F))
  have form : Formula H l m q := by
    intro z x y
    rw [eq,← tri_glue]
    rfl
  have active : ∀ i, ∃ z, l z i ≠ 0 := by
    rintro (i|i)
    · exact act i
    exact live i
  have rel (z : H) (p : D) (y : M) : tri (l z) (j p) (q y) = 0 := by
    have zz := tri_glue (readAt sᶜ (h z)) (readAt sᶜ p.val) (readAt sᶜ (b (r y)))
      (L z) 0 (C y)
    have empty : tri (L z) 0 (C y) = 0 := by simp [tri]
    refine zz.trans ?_
    rw [empty,add_zero,← orth z p (r y)]
    let f (i : I) := h z i * p.val i * b (r y) i
    change ∑ i : ↥sᶜ, f i.val = ∑ i, f i
    rw [← sum_subtype sᶜ (fun _ => Iff.rfl) f]
    apply sum_subset (subset_univ _)
    intro i _ hi
    exact mul_eq_zero_of_right _ (off y i (by simpa using hi))
  have left : j.ker ≤ ((readAt sᶜ).comp D.subtype).ker := by
    intro p hp
    exact LinearMap.mem_ker.mpr (funext fun i => congrFun (LinearMap.mem_ker.mp hp) (.inl i))
  have right : (q.comp u).ker ≤ (b.comp u).ker := by
    intro x hx
    have eq := LinearMap.mem_ker.mp hx
    have e := proj (u x) (funext fun i => congrFun eq (.inr i))
    apply LinearMap.mem_ker.mpr
    funext i
    change b (u x) i = 0
    rw [← e]
    by_cases mi : i ∈ s
    · exact off _ _ mi
    exact congrFun eq (.inl ⟨i,mem_compl.mpr mi⟩)
  have bound := cost_on form price active j rel u miss
  rw [Fintype.card_sum,Fintype.card_coe,size] at bound
  have := Submodule.finrank_mono left
  have := Submodule.finrank_mono right
  have := j.finrank_range_add_finrank_ker
  have := ((readAt sᶜ).comp D.subtype).finrank_range_add_finrank_ker
  have := (q.comp u).finrank_range_add_finrank_ker
  have := (b.comp u).finrank_range_add_finrank_ker
  omega
end

-- TableChange
/-! Local changes of coordinates within sets of equal labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def swapAdd (i j : I) : (I → F) →ₗ[F] (I → F) :=
  LinearMap.id + (LinearMap.proj i).smulRight (Pi.single j 1)

def plusAt (ne : i ≠ j) : (I → F) ≃ₗ[F] (I → F) :=
  LinearEquiv.ofInvolutive (swapAdd i j) (by
    intro x
    funext k
    change x k + x i * (Pi.single j 1 : I → F) k +
      (x i + x i * (Pi.single j 1 : I → F) i) * (Pi.single j 1 : I → F) k = x k
    simp only [Pi.single_eq_of_ne ne,mul_zero,add_zero,add_assoc,twice])

omit [Fintype I] in
theorem plus_at (ne : i ≠ j) (x : I → F) (k : I) :
    plusAt ne x k = x k + x i * (Pi.single j 1 : I → F) k := rfl

structure Change (h : H →ₗ[F] (I → F)) where
  f : (I → F) ≃ₗ[F] (I → F)
  g : (I → F) ≃ₗ[F] (I → F)
  keep : ∀ x u v, tri (h x) (f u) (g v) = tri (h x) u v
  left : ∀ u i, u i ≠ 0 → ∃ j, Same h i j ∧ f u j ≠ 0
  right : ∀ v i, v i ≠ 0 → ∃ j, Same h i j ∧ g v j ≠ 0

namespace Change

def start (h : H →ₗ[F] (I → F)) : Change h :=
  ⟨LinearEquiv.refl F _,LinearEquiv.refl F _,fun _ _ _ => rfl,
    fun _ i m => ⟨i,fun _ => rfl,m⟩,fun _ i m => ⟨i,fun _ => rfl,m⟩⟩

omit [Fintype I] in
private theorem shift (ne : i ≠ j) (s : Same h i j)
    (v : I → F) (k : I) (nz : v k ≠ 0) : ∃ l, Same h k l ∧ plusAt ne v l ≠ 0 := by
  by_cases e : k = j
  · subst k
    by_cases hit : v i = 0
    · exact ⟨j,fun _ => rfl,by simpa [plus_at,hit] using nz⟩
    exact ⟨i,fun x => (s x).symm,by simpa [plus_at,ne] using hit⟩
  exact ⟨k,fun _ => rfl,by simpa [plus_at,e] using nz⟩

private theorem preserve (ne : i ≠ j) (s : Same h i j)
    (x : H) (u v : I → F) :
    tri (h x) (plusAt ne u) (plusAt ne.symm v) = tri (h x) u v := by
  let t := h x i * u i * v j
  have eq (k : I) :
      h x k * plusAt ne u k * plusAt ne.symm v k =
      h x k * u k * v k + ((if k = i then t else 0) + if k = j then t else 0) := by
    by_cases a : k = i
    · subst k
      simp [t,plus_at,ne,mul_add]
    by_cases b : k = j
    · subst k
      simp [t,plus_at,a,mul_add,add_mul,s x]
    simp [a,b,plus_at]
  unfold tri
  simp only [eq,sum_add_distrib]
  simp [twice]

def step (e : Change h) (ne : i ≠ j) (s : Same h i j) : Change h where
  f := e.f.trans (plusAt ne)
  g := e.g.trans (plusAt ne.symm)
  keep := fun x u v => (preserve ne s x (e.f u) (e.g v)).trans (e.keep x u v)
  left := by
    intro u k nz
    obtain ⟨l,r,m⟩ := e.left u k nz
    obtain ⟨t,w,n⟩ := shift ne s _ _ m
    exact ⟨t,fun x => (r x).trans (w x),n⟩
  right := by
    intro v k nz
    obtain ⟨l,r,m⟩ := e.right v k nz
    obtain ⟨t,w,n⟩ := shift (h:=h) ne.symm (fun x => (s x).symm) _ _ m
    exact ⟨t,fun x => (r x).trans (w x),n⟩

end Change
end

-- TableFreeze
/-! Freeze the coordinates that already occurred in a prefix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

structure Fix (e : Change h) (s : Finset I) (f : Change h) : Prop where
  first : ∀ d, ∀ i ∈ s, f.f d i = e.f d i
  second : ∀ d, ∀ i ∈ s, f.g d i = e.g d i
  supported : ∀ d, onSet s (e.f d) ↔ onSet s (f.f d)

theorem Fix.refl (e : Change h) (s : Finset I) : Fix e s e :=
  ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,fun _ => Iff.rfl⟩

theorem Fix.all (r : Fix e s f) (m : onSet s (e.f d)) : f.f d = e.f d := by
  funext i
  by_cases a : i ∈ s
  · exact r.first _ _ a
  exact ((r.supported d).mp m i a).trans (m i a).symm

theorem Fix.smaller (r : Fix e t f) (sub : s ⊆ t) : Fix e s f := by
  refine ⟨fun d _ k => r.first d _ (sub k),fun d _ k => r.second d _ (sub k),fun d => ?_⟩
  have on {v : I → F} (k : onSet s v) : onSet t v := fun i n => k i (mt (@sub i) n)
  constructor
  · intro k
    rwa [r.all (on k)]
  intro k
  rwa [← r.all ((r.supported _).mpr (on k))]

theorem Fix.trans (r : Fix e s f) (q : Fix f s g) : Fix e s g :=
  ⟨fun d i m => (q.first d i m).trans (r.first d i m),
   fun d i m => (q.second d i m).trans (r.second d i m),
   fun d => (r.supported d).trans (q.supported d)⟩

theorem Fix.step (e : Change h) (ne : i ≠ j) (he : Same h i j)
    (a : i ∉ s) (b : j ∉ s) : Fix e s (e.step ne he) := by
  have x (d : I → F) (k : I) (hk : k ≠ j) : (e.step ne he).f d k = e.f d k := by
    change plusAt ne (e.f d) k = _
    simp [plus_at,hk]
  refine ⟨fun d k m => x d k (by rintro rfl; contradiction),?_,?_⟩
  · intro d k m
    change plusAt ne.symm (e.g d) k = _
    have n : k ≠ i := by rintro rfl; contradiction
    simp [plus_at,n]
  intro d
  constructor
  · intro z k n
    change plusAt ne (e.f d) k = _
    simp [plus_at,z k n,z i a]
  intro z k n
  have eq := (x d i ne).symm.trans (z i a)
  have van := z k n
  change plusAt ne (e.f d) k = _ at van
  simpa [plus_at,eq] using van

def hit (s : Finset I) (v : I → F) : Finset I := univ.filter fun i => i ∉ s ∧ v i ≠ 0

theorem has : i ∈ hit s v ↔ i ∉ s ∧ v i ≠ 0 := by simp [hit]

theorem hit_disjoint (s : Finset I) (v : I → F) : Disjoint s (hit s v) :=
  disjoint_left.mpr fun _ m k => (has.mp k).1 m

theorem grows {v : I → F} : 0 < (hit s v).card ↔ ¬ onSet s v := by
  rw [card_pos]
  simp only [Finset.Nonempty,has,onSet]
  push Not
  rfl

theorem covered (s : Finset I) (v : I → F) : onSet (s ∪ hit s v) v := by
  intro i m
  exact of_not_not fun n => m (mem_union_right _ (has.mpr ⟨fun a => m (mem_union_left _ a),n⟩))

def LowerStep (e : Change h) (D : Submodule F (I → F)) (s : Finset I) (m : ℕ) : Prop :=
  ∀ f : Change h, Fix e s f → ∀ d ∈ D, ¬ onSet s (f.f d) → m ≤ (hit s (f.f d)).card

end Change
end

-- TablePick
/-! Minimize over the next relation and over all still-available changes of
basis. A repeated label among its new positions would permit one more shear. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def inside (e : Change h) (D : Submodule F (I → F)) (s : Finset I) : Submodule F (I → F) :=
  D ⊓ ((readAt sᶜ).comp e.f.toLinearMap).ker

theorem inside_iff : d ∈ e.inside D s ↔ d ∈ D ∧ onSet s (e.f d) :=
  ⟨fun p => ⟨p.1,fun _ n => congrFun (LinearMap.mem_ker.mp p.2) ⟨_,mem_compl.mpr n⟩⟩,
   fun p => ⟨p.1,LinearMap.mem_ker.mpr (funext fun j => p.2 _ (mem_compl.mp j.property))⟩⟩

theorem Fix.inside (r : Fix e s f) (D : Submodule F (I → F)) :
    f.inside D s = e.inside D s := by
  ext d
  rw [inside_iff,inside_iff,r.supported]

theorem pick (large : finrank F (e.inside D s) < finrank F D) :
    ∃ f : Change h, Fix e s f ∧ ∃ d ∈ D, ¬ onSet s (f.f d) ∧
      LowerStep f D s (hit s (f.f d)).card := by
  let P (m : ℕ) := ∃ f : Change h, Fix e s f ∧ ∃ d ∈ D, ¬ onSet s (f.f d) ∧
    (hit s (f.f d)).card = m
  have ex : ∃ m, P m := by
    have miss : ¬ D ≤ e.inside D s :=
      fun inc => not_le.mpr large (Submodule.finrank_mono inc)
    obtain ⟨d,md,out⟩ := Set.not_subset.mp miss
    exact ⟨_,e,Fix.refl _ _,d,md,fun eq => out (inside_iff.mpr ⟨md,eq⟩),rfl⟩
  obtain ⟨f,l,d,md,nz,eq⟩ := Nat.find_spec ex
  refine ⟨f,l,d,md,nz,?_⟩
  intro g k v mv out
  rw [eq]
  exact Nat.find_min' ex ⟨g,l.trans k,v,mv,out,rfl⟩

theorem distinct (md : d ∈ D) (q : LowerStep e D s (hit s (e.f d)).card)
    (mi : i ∈ hit s (e.f d)) (mj : j ∈ hit s (e.f d)) (eq : Same h i j) :
    i = j := by
  by_contra ne
  let f := e.step ne eq
  have k : Fix e s f := Fix.step e ne eq (has.mp mi).1 (has.mp mj).1
  have same (l : I) (n : l ≠ j) : f.f d l = e.f d l := by
    change plusAt ne (e.f d) l = _
    simp [plus_at,n]
  have vanish : f.f d j = 0 := by
    change plusAt ne (e.f d) j = _
    rw [plus_at,(binary_scalar _).resolve_left (has.mp mi).2,
      (binary_scalar _).resolve_left (has.mp mj).2]
    simp [twice]
  have pos : ¬ onSet s (f.f d) := fun u => (has.mp mi).2 ((same i ne).symm.trans
    (u _ (has.mp mi).1))
  have lim := q _ k _ md pos
  have small : hit s (f.f d) ⊆ (hit s (e.f d)).erase j := by
    intro t m
    obtain ⟨out,n⟩ := has.mp m
    have ne : t ≠ j := by rintro rfl; contradiction
    exact mem_erase.mpr ⟨ne,has.mpr ⟨out,by rwa [← same _ ne]⟩⟩
  exact not_lt.mpr lim ((card_le_card small).trans_lt (card_erase_lt_of_mem mj))

end Change
end

-- TableResidual
/-! Griesmer's residual distance inequality and exact increase of the
dimension represented on a prefix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem increase (md : d ∈ D) (nz : ¬ onSet s (e.f d))
    (q : LowerStep e D s (hit s (e.f d)).card) :
    finrank F (e.inside D (s ∪ hit s (e.f d))) = finrank F (e.inside D s) + 1 := by
  let T := hit s (e.f d)
  let P := e.inside D s
  let Q := e.inside D (s ∪ T)
  have exist : d ∈ Q := inside_iff.mpr ⟨md,covered _ _⟩
  have strict : P < Q := by
    refine lt_of_le_not_ge ?_ (fun k => nz (inside_iff.mp (k exist)).2)
    intro v hv
    obtain ⟨m,l⟩ := inside_iff.mp hv
    exact inside_iff.mpr ⟨m,fun i n => l i (fun j => n (mem_union_left _ j))⟩
  have sub : Q ≤ P ⊔ F ∙ d := by
    intro x hx
    obtain ⟨m,k⟩ := inside_iff.mp hx
    by_cases free : onSet s (e.f x)
    · exact (le_sup_left : P ≤ P ⊔ F ∙ d) (inside_iff.mpr ⟨m,free⟩)
    have eq : hit s (e.f x) = T := by
      apply eq_of_subset_of_card_le _ (q _ (Fix.refl _ _) _ m free)
      intro i h
      obtain ⟨o,n⟩ := has.mp h
      exact (mem_union.mp (of_not_not fun g => n (k i g))).resolve_left o
    refine Submodule.mem_sup.mpr ⟨x-d,inside_iff.mpr ⟨D.sub_mem m md,?_⟩,
      d,Submodule.mem_span_singleton_self _,sub_add_cancel _ _⟩
    intro i no
    rw [map_sub,Pi.sub_apply,sub_eq_zero]
    by_cases h : i ∈ T
    · have a := (has.mp (show i ∈ hit s (e.f x) by rwa [eq])).2
      exact ((binary_scalar _).resolve_left a).trans
        ((binary_scalar _).resolve_left (has.mp h).2).symm
    have off : i ∉ s ∪ T := fun k => (mem_union.mp k).elim no h
    exact (k i off).trans (covered _ _ i off).symm
  have nd : d ≠ 0 := fun z => nz (fun i _ => by rw [z,map_zero]; rfl)
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_lt_finrank_of_lt strict
  have lim := Submodule.finrank_sup_add_finrank_inf_eq P (F ∙ d)
  rw [finrank_span_singleton nd] at lim
  change finrank F Q = finrank F P + 1
  omega

theorem residual (md : d ∈ D) (q : LowerStep e D s (hit s (e.f d)).card) :
    LowerStep e D (s ∪ hit s (e.f d)) ((hit s (e.f d)).card.succ / 2) := by
  let T := hit s (e.f d)
  intro f k v mv nz
  have sub : s ⊆ s ∪ T := subset_union_left
  have same := k.all (covered _ _)
  have a : ¬ onSet s (f.f v) := fun h => nz (fun i m => h i (mt (@sub i) m))
  have b : ¬ onSet s (f.f (v+d)) := by
    intro h
    apply nz
    intro i m
    have p := h i (mt (@sub i) m)
    rw [map_add,same,Pi.add_apply,covered _ _ i m,add_zero] at p
    exact p
  have l := q f (k.smaller sub) _ mv a
  have r := q f (k.smaller sub) _ (D.add_mem mv md) b
  let R := hit (s ∪ T) (f.f v)
  let U := hit s (f.f v)
  let W := hit s (f.f (v+d))
  have cap : U ∪ W ⊆ T ∪ R := by
    intro i m
    by_cases t : i ∈ T
    · exact mem_union_left _ t
    apply mem_union_right
    rcases mem_union.mp m with c|c
    · exact has.mpr ⟨fun z => (mem_union.mp z).elim (has.mp c).1 t,(has.mp c).2⟩
    obtain ⟨o,n⟩ := has.mp c
    have u : i ∉ s ∪ T := fun z => (mem_union.mp z).elim o t
    rw [map_add,same,Pi.add_apply,covered _ _ i u,add_zero] at n
    exact has.mpr ⟨u,n⟩
  have both : U ∩ W ⊆ R := by
    intro i m
    obtain ⟨o,n⟩ := has.mp (mem_inter.mp m).1
    refine has.mpr ⟨fun z => ?_,n⟩
    have t := (mem_union.mp z).resolve_left o
    apply (has.mp (mem_inter.mp m).2).2
    rw [map_add,same,Pi.add_apply,(binary_scalar _).resolve_left n,
      (binary_scalar _).resolve_left (has.mp t).2,twice]
  have := card_le_card both
  have := (card_le_card cap).trans (card_union_le T R)
  have := card_union_add_card_inter U W
  change T.card ≤ U.card at l
  change T.card ≤ W.card at r
  change T.card.succ / 2 ≤ R.card
  omega

end Change
end

-- TablePatch
/-! Each new patch consumes at least the rank of its labels. We charge this
against the rank of the matrix forms on the union, with no separate product
space needed. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def back (e : Change h) (b : M →ₗ[F] (I → F)) : M →ₗ[F] (I → F) :=
  e.g.toLinearMap.comp b

def readRank {X : Type} [AddCommGroup X] [Module F X] (l : X →ₗ[F] (I → F))
    (s : Finset I) := finrank F ((readAt s).comp l).range

def spent (e : Change h) (b : M →ₗ[F] (I → F)) (s : Finset I) :=
  s.card - readRank (e.back b) s

theorem budget (e : Change h) (b : M →ₗ[F] (I → F)) (s : Finset I) :
    e.spent b s + readRank (e.back b) s = s.card := by
  have le := Submodule.finrank_le ((readAt s).comp (e.back b)).range
  rw [finrank_pi,Fintype.card_coe] at le
  exact Nat.sub_add_cancel le

theorem Fix.cost (r : Fix e s f) (b : M →ₗ[F] (I → F)) :
    f.spent b s = e.spent b s := by
  have e : (readAt s).comp (f.back b) = (readAt s).comp (e.back b) :=
    LinearMap.ext (fun x => funext fun i => r.second _ _ i.property)
  rw [spent,spent,readRank,readRank,e]

theorem patch (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0)
    (e : Change h) (md : d ∈ D) (s : Finset I) :
    let T := hit s (e.f d)
    e.spent b s + readRank h T ≤ e.spent b (s ∪ T) := by
  intro T
  let l := e.back b
  let w := (LinearMap.id : F →ₗ[F] F).smulRight (readAt T (e.f d))
  have rel (u : F) (z : H) (y : away l s) :
      tri (w u) ((readAt T).comp h z) (project l (away l s) T y) = 0 := by
    let p (i : I) := h z i * e.f d i * l y.val i
    have z0 : ∑ i, p i = 0 := (e.keep _ _ _).trans (ort z ⟨_,md⟩ y.val)
    have sum : ∑ i : T, p i.val = 0 := by
      rw [← sum_subtype T (fun _ => Iff.rfl) p,← z0]
      apply sum_subset (subset_univ _)
      intro i _ n
      by_cases m : i ∈ s
      · exact mul_eq_zero_of_right _ (away_iff.mp y.property i m)
      have a : e.f d i = 0 := of_not_not fun k => n (has.mpr ⟨m,k⟩)
      simp [p,a]
    unfold tri
    rw [← mul_zero u,← sum,mul_sum]
    apply sum_congr rfl
    intro i _
    change u * e.f d i * h z i * l y.val i = u * (h z i * e.f d i * l y.val i)
    ac_rfl
  have live (i : T) : ∃ u, w u i ≠ 0 :=
    ⟨1,by change 1 * e.f d i ≠ 0; rw [one_mul]; exact (has.mp i.property).2⟩
  have lim : readRank h T + loss l s T ≤ T.card :=
    (rank_pair _ _ _ live rel).trans_eq (Fintype.card_coe _)
  have rise : readRank l s + loss l s T = readRank l (s ∪ T) := by
    have u := loss_eq l s T
    unfold away at u
    have := ((readAt s).comp l).finrank_range_add_finrank_ker
    have := ((readAt (s ∪ T)).comp l).finrank_range_add_finrank_ker
    unfold readRank
    omega
  have p := e.budget b s
  have q := e.budget b (s ∪ T)
  rw [card_union_of_disjoint (hit_disjoint s (e.f d))] at q
  change e.spent b (s ∪ T) + readRank (e.back b) (s ∪ T) = s.card + T.card at q
  unfold l at rise lim
  omega

theorem patch_log (act : Active h) (md : d ∈ D)
    (q : LowerStep e D s (hit s (e.f d)).card) :
    let T := hit s (e.f d)
    T.card < 2 ^ readRank h T := by
  intro T
  let L := marks h T
  let p (i : T) : L := ⟨mark h i,marked i.property⟩
  have inj : Function.Injective p := by
    intro i j eq
    apply Subtype.ext
    exact distinct md q i.property j.property
      (fun z => DFunLike.congr_fun (congrArg Subtype.val eq) z)
  obtain ⟨inst,card⟩ := binary_size L
  rw [readRank,← marks_rank,← card,← Fintype.card_coe]
  refine Fintype.card_lt_of_injective_not_surjective p inj ?_
  intro all
  obtain ⟨i,z⟩ := all 0
  obtain ⟨v,m⟩ := act i
  exact m (DFunLike.congr_fun (congrArg Subtype.val z) v)

end Change
end

-- TableReprice
/-! The budget for any prefix survives an arbitrary admissible change of basis. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X] {k : ℕ}

theorem reprice (e : Change h) (w : width H = 2) (rep : Formula H h a b) (price : Cost H k)
    (act : Active h)
    (orth : ∀ z (p : D) y, tri (h z) p.val (b y) = 0)
    (u : X →ₗ[F] M) (miss : ∀ z : H, ∀ x y, trABC x (u y) z.val = 0) (s : Finset I) :
    k + finrank F D + finrank F (b.comp u).range + 2 * e.spent b s ≤
      Fintype.card I + finrank F (e.inside D s) + s.card := by
  let A := e.f.toLinearMap.comp a
  let B := e.back b
  let P := D.map e.f.toLinearMap
  have form : Formula H h A B := fun z x y =>
    (rep z x y).trans (e.keep z (a x) (b y)).symm
  have o (z : H) (p : P) (y : M) : tri (h z) p.val (B y) = 0 := by
    obtain ⟨_,d,md,rfl⟩ := p
    exact (e.keep z d (b y)).trans (orth z ⟨d,md⟩ y)
  have bound := prefix_bound w form price act o u miss s
  have bd : finrank F (B.comp u).range = finrank F (b.comp u).range := by
    have eq : (B.comp u).ker = (b.comp u).ker := by
      ext x
      rw [LinearMap.mem_ker,LinearMap.mem_ker]
      exact map_eq_zero_iff e.g e.g.injective
    have d := (B.comp u).finrank_range_add_finrank_ker
    rw [eq] at d
    exact Nat.add_right_cancel (d.trans (b.comp u).finrank_range_add_finrank_ker.symm)
  rw [bd,card_compl] at bound
  let l := (readAt sᶜ).comp e.f.toLinearMap
  have range : ((readAt sᶜ).comp P.subtype).range = (l.domRestrict D).range := by
    rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.range_domRestrict]
    ext z
    constructor
    · rintro ⟨_,⟨x,m,rfl⟩,rfl⟩
      exact ⟨x,m,rfl⟩
    rintro ⟨x,m,rfl⟩
    exact ⟨_,⟨x,m,rfl⟩,rfl⟩
  rw [range] at bound
  have eq := (l.domRestrict D).finrank_range_add_finrank_ker
  have ker : (l.domRestrict D).ker = l.ker.comap D.subtype := rfl
  rw [ker,← Submodule.finrank_map_subtype_eq D,Submodule.map_comap_subtype] at eq
  change finrank F (l.domRestrict D).range + finrank F (e.inside D s) = finrank F D at eq
  have lim := e.budget b s
  have sz := card_le_univ s
  unfold readRank at lim
  unfold B at bound
  omega

theorem spent_room (e : Change h) (b : M →ₗ[F] (I → F)) (s : Finset I) :
    e.spent b s + finrank F b.range ≤ Fintype.card I := by
  have rank : finrank F (e.back b).range = finrank F b.range := by
    rw [back,LinearMap.range_comp]
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj fun _ _ m => Subtype.ext (e.g.injective m)
  have bound := rank_after (e.back b) s
  rw [rank] at bound
  have lim := e.budget b s
  unfold readRank at lim
  omega

end Change
end

-- TableTest
/-! Numeric recursion for flags. The number of remaining relations is the
recursion parameter. The running cost is only a lower bound. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

structure Test where
  positions : ℕ
  relations : ℕ
  forms : ℕ
  slack : ℕ
  more : ℕ → ℕ → ℕ
  exit : ℕ → ℕ → Bool

namespace Test
variable {t : Test} {k q r m : ℕ}

def fee (t : Test) (k u : ℕ) := max (Nat.log2 u + 1) (t.more k u)

def cheap (t : Test) (k q r : ℕ) : Bool :=
  decide (q ≤ t.positions ∧ r + t.forms ≤ t.positions ∧
    2*r + k ≤ q + t.relations + t.slack)

def check (t : Test) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, q, r, _ => !(t.cheap 0 q r) || t.exit q r
  | k+1, q, r, m => !(t.cheap (k+1) q r) ||
      (List.range (t.positions+1-q-m)).all fun i =>
        t.check k (q+(m+i)) (r+t.fee k (m+i)) ((m+i+1)/2)

theorem next (p : t.check (k+1) q r m = true) (c : t.cheap (k+1) q r = true)
    (u : ℕ) (lo : m ≤ u) (hi : q+u ≤ t.positions) :
    t.check k (q+u) (r+t.fee k u) ((u+1)/2) = true := by
  rw [check,c,Bool.not_true,Bool.false_or,List.all_eq_true] at p
  have use := p (u-m) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at use
  exact use

theorem stop (p : t.check 0 q r m = true) (c : t.cheap 0 q r = true) :
    t.exit q r = true := by
  rwa [check,c,Bool.not_true,Bool.false_or] at p

end Test

structure Run (t : Test) (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F))
    (D : Submodule F (I → F)) : Prop where
  act : Active h
  ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0
  len : Fintype.card I = t.positions
  rk : finrank F D = t.relations
  cnt : t.forms ≤ finrank F b.range
  bound : ∀ (e : Change h) (s : Finset I),
    2 * e.spent b s ≤ s.card + finrank F (e.inside D s) + t.slack
  high : ∀ (s : Finset I) (k : ℕ), t.more k s.card ≤ Change.readRank h s
  done : ∀ (e : Change h) (s : Finset I) (r : ℕ), r ≤ e.spent b s →
    finrank F (e.inside D s) = t.relations → t.exit s.card r ≠ true
end

-- TableFlags
/-! Correctness of the flag search. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Run

variable {t : Test}

theorem impossible (r : Run t h b D) {m : ℕ}
    (start : Change.LowerStep (Change.start h) D ∅ m)
    (checked : t.check t.relations 0 0 m = true) : False := by
  suffices step : ∀ k (e : Change h) (s : Finset I) (p m : ℕ),
      finrank F (e.inside D s) + k = t.relations → p ≤ e.spent b s →
      Change.LowerStep e D s m → t.check k s.card p m = true → False by
    apply step _ _ _ 0 _ _ (Nat.zero_le _) start (by rw [card_empty]; exact checked)
    have bot : (Change.start h).inside D ∅ = ⊥ := by
      apply le_bot_iff.mp
      intro x m
      exact show x = 0 from funext fun i => (Change.inside_iff.mp m).2 i (notMem_empty _)
    rw [bot,finrank_bot,zero_add]
  intro k
  induction k with
  | zero =>
    intro e s p m count cost _ ck
    have lim := e.spent_room b s
    have a := card_le_univ s
    have v := r.len
    have z := r.cnt
    have h := r.bound e s
    exact r.done _ _ _ cost (by omega) (Test.stop ck (by unfold Test.cheap; exact decide_eq_true (by omega)))
  | succ k ih =>
    intro e s p m count cost req ck
    have lim := e.spent_room b s
    have a := card_le_univ s
    have v := r.len
    have z := r.cnt
    have c := r.bound e s
    have small : t.cheap (k+1) s.card p = true := by
      unfold Test.cheap
      exact decide_eq_true (by omega)
    obtain ⟨f,fixed,d,md,nz,low⟩ := Change.pick (e:=e) (D:=D) (s:=s)
      (by rw [r.rk]; omega)
    let T := Change.hit s (f.f d)
    have pos : T.card ≠ 0 := (Change.grows.mpr nz).ne'
    have size : (s ∪ T).card = s.card + T.card :=
      card_union_of_disjoint (Change.hit_disjoint _ _)
    have add : finrank F (f.inside D (s ∪ T)) = finrank F (e.inside D s)+1 :=
      by rw [← fixed.inside D]; exact Change.increase md nz low
    have gain : t.fee k T.card ≤ Change.readRank h T :=
      max_le ((Nat.log2_lt pos).mpr (Change.patch_log r.act md low)) (r.high T k)
    have h := Change.patch r.ort f md s
    change f.spent b s + Change.readRank _ T ≤ f.spent b (s ∪ T) at h
    rw [fixed.cost] at h
    have bnd := card_le_univ (s ∪ T)
    refine ih f (s ∪ T) (p+t.fee k T.card) _ (by omega)
      ((Nat.add_le_add cost gain).trans h) (Change.residual md low) ?_
    rw [size]
    exact Test.next ck small T.card (req f fixed d md nz) (by omega)

end Run
end

-- TableThreeTests
/-! Three small flag enumerations. At twenty-nine all the relations among
the forms are spent, with at least two positions left over. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

def t25 : Test := ⟨25,5,16,0,fun _ _ => 0, fun _ _ => false⟩
def t27 : Test := ⟨27,5,16,0,fun _ _ => 0, fun _ _ => false⟩
def t29 : Test := ⟨29,5,16,0,fun _ u => if 6 ≤ u then 4 else 0,
    fun q r => decide (q+2 ≤ 29 ∧ 13 ≤ r)⟩

set_option maxHeartbeats 800000 in
theorem test25 : t25.check 5 0 0 7 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem test27 : t27.check 5 0 0 9 = true := by decide +kernel

set_option maxHeartbeats 800000 in
theorem test29 : t29.check 5 0 0 11 = true := by decide +kernel
end

-- TableBoard
/-! The framework for applying the flag search to an actual support. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

structure Board (ξ : Level) (a b c : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) : Prop where
  eq : Exact a b c
  n : Fintype.card I ≤ 42
  data : All ξ a b c
  width : Costing.width H = 2
  actual : IsSupport (a.domRestrict H) s

def front (a : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) :=
  project a H s

def echoes (b : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) :=
  ((readAt s).comp (b.comp (pack H))).range

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem fits : Fits a H s := fun _ m => on_actual f.actual ⟨_,m⟩

theorem dim : finrank F (echoes b H s) + finrank F (away b s) = 8 := by
  have h := exact_charge f.eq f.fits
  rw [f.width] at h
  change finrank F (away b s) + finrank F (echoes b H s) + _ = 16 at h
  omega

omit [Fintype I] f in
theorem rank : finrank F ((readAt s).comp c).range + finrank F (away c s) = 16 :=
  ((readAt s).comp c).finrank_range_add_finrank_ker.trans Weak.matrix_dim

theorem form : Formula H (front a H s) ((readAt s).comp b) ((readAt s).comp c) :=
  restricted_identity f.eq.cycle H s f.actual

theorem act : Active (front a H s) := fun i => (f.actual i).mp i.property

theorem ort (x : H) (p : echoes b H s) (y : M) :
    tri (front a H s x) p.val ((readAt s).comp c y) = 0 := by
  obtain ⟨_,z,rfl⟩ := p
  exact (f.form x (pack H z) y).symm.trans (vanish H x z y)

theorem run {t : Test} {k : ℕ} (cost : Cost H k) (sz : s.card = t.positions)
    (num : finrank F (away b s) + t.relations = 8)
    (cnt : finrank F (away c s) + t.forms ≤ 16)
    (sl : s.card + finrank F (away c s) + 4*height H ≤ k + t.relations + 16 + t.slack)
    (high : ∀ (S : Finset s) (j : ℕ), t.more j S.card ≤ Change.readRank (front a H s) S)
    (done : ∀ (e : Change (front a H s)) (S : Finset s) (r : ℕ),
      r ≤ e.spent ((readAt s).comp c) S →
      finrank F (e.inside (echoes b H s) S) = t.relations → t.exit S.card r ≠ true) :
    Run t (front a H s) ((readAt s).comp c) (echoes b H s) := by
  have d := f.dim
  have l := rank (s:=s) (c:=c)
  refine ⟨f.act,f.ort,(Fintype.card_coe _).trans sz,by omega,by omega,?_,high,done⟩
  intro E S
  let u := transpose4.comp (pack (rev H))
  have miss (z : H) (x y) : trABC x (u y) z.val = 0 := by
    rw [trace_reverse,trace_cycle]
    exact vanish (rev H) ((turn H).symm z) y (transpose4 x)
  have h := E.reprice f.width f.form cost f.act f.ort u miss S
  rw [Fintype.card_coe] at h
  have eq := exact_charge_right f.eq f.fits
  change finrank F (away c s) + finrank F (((readAt s).comp c).comp u).range +
    4*height H = 16 at eq
  omega

end Board
end

-- TableLabels
/-! Prices for the span of selected labels, and a multiplicity bound. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem complement (T : Finset s) :
    let r := Change.readRank (front a H s) T
    ∃ L : Space, L ≤ H ∧ finrank F L + r = finrank F H ∧
      Fits a L (Tᶜ.image Subtype.val) := by
  let g := (readAt T).comp (front a H s)
  refine ⟨g.ker.map H.subtype,H.map_subtype_le _,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq,add_comm]
    exact g.finrank_range_add_finrank_ker
  rintro _ ⟨x,hx,rfl⟩ i mi
  by_cases q : i ∈ s
  · let j : s := ⟨i,q⟩
    have hj : j ∈ T := of_not_not fun n =>
      mi (mem_image.mpr ⟨j,mem_compl.mpr n,rfl⟩)
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨j,hj⟩
  exact f.fits _ x.property i q

theorem labels (T : Finset s) :
    ∃ d : ℕ, d + Change.readRank (front a H s) T = finrank F H ∧
      ξ.allows d (s.card-T.card) := by
  obtain ⟨L,l,d,t⟩ := f.complement T
  have m := f.data.1.layer _ _ t (.inl ((width_mono l).trans f.width.le))
  rw [card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe] at m
  exact ⟨_,d,m⟩

theorem mult (i : s) :
    ∃ d : ℕ, finrank F H ≤ d+1 ∧
      ξ.allows d (s.card-(Boundary.group (front a H s) i).card) := by
  let G := Boundary.group (front a H s) i
  obtain ⟨d,q,m⟩ := f.labels G
  have le : marks (front a H s) G ≤ F ∙ mark (front a H s) i := by
    apply marks_le.mpr
    intro j hj
    have eq : Same (front a H s) i j := (mem_filter.mp hj).2
    have r : mark (front a H s) j = mark (front a H s) i :=
      LinearMap.ext (fun x => (eq x).symm)
    exact r.symm ▸ Submodule.mem_span_singleton_self _
  have k := Submodule.finrank_mono le
  have nz : mark (front a H s) i ≠ 0 := by
    obtain ⟨x,hx⟩ := f.act i
    exact fun z => hx (DFunLike.congr_fun z x)
  rw [marks_rank,finrank_span_singleton nz] at k
  unfold Change.readRank at q
  exact ⟨d,by omega,m⟩

theorem one (small : ∀ d l, finrank F H ≤ d+1 → ξ.allows d l → s.card ≤ l+1)
    {i j : s} (e : Same (front a H s) i j) : i = j := by
  let G := Boundary.group (front a H s) i
  obtain ⟨d,q,m⟩ := f.mult i
  have high : s.card ≤ s.card-G.card+1 := small _ _ q m
  have lo := card_le_univ G
  rw [Fintype.card_coe] at lo
  exact card_le_one.mp (show G.card ≤ 1 by omega) i (show i ∈ G from
    mem_filter.mpr ⟨mem_univ i,fun _ => rfl⟩) j (show j ∈ G from mem_filter.mpr ⟨mem_univ j,e⟩)

end Board
end

-- TableDistance
/-! A nonzero restricted message gives one more matrix in the opposite plane
block in addition to the whole subspace already off the list. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

theorem distance {d : s → F} (m : d ∈ echoes b H s) (n : d ≠ 0)
    (T : Finset s) (fit : onSet T d) :
    ∃ k l, finrank F (away b s) < k ∧ ξ.allows k l ∧ s.card + l ≤ 42 + T.card := by
  let U := Tᶜ.image Subtype.val
  let P := (pack H).range
  let K := P ⊓ away b U
  have inc : away b s ≤ K :=
    le_inf (packed_off f.eq f.fits) (off_le _ (by
      intro i mi
      obtain ⟨j,_,rfl⟩ := mem_image.mp mi
      exact j.property))
  have strict : away b s < K := by
    apply lt_of_le_of_ne inc
    intro eq
    obtain ⟨v,rfl⟩ := m
    have k : pack H v ∈ K := by
      refine ⟨LinearMap.mem_range_self _ _,away_iff.mpr ?_⟩
      intro i mi
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mi
      exact fit _ (mem_compl.mp mj)
    exact n (LinearMap.mem_ker.mp (show pack H v ∈ away b s by rwa [eq]))
  have ht : height K ≤ 2 := by
    have dim := dims H
    rw [f.width] at dim
    have l : finrank F (orth H) ≤ 2 := by omega
    exact (height_mono (show K ≤ P from inf_le_left)).trans
      ((intoP_height (orth H)).trans l)
  have fits : Fits b K Uᶜ := fun x hx => off_fit b U x hx.2
  refine ⟨_,_,Submodule.finrank_lt_finrank_of_lt strict,f.data.2.1.layer _ _ fits (.inr ht),?_⟩
  have lim := f.n
  have := card_le_univ T
  rw [Fintype.card_coe] at this
  have := card_le_univ s
  rw [card_compl,card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe]
  omega

theorem start {m : ℕ} (small : ∀ d l, finrank F H ≤ d+1 → ξ.allows d l → s.card ≤ l+1)
    (lo : ∀ k l, finrank F (away b s) < k → ξ.allows k l → 42 + m ≤ s.card+l) :
    Change.LowerStep (Change.start (front a H s)) (echoes b H s) ∅ m := by
  intro g _ d md nz
  have n : d ≠ 0 := fun e => nz (fun i _ => by rw [e,map_zero]; rfl)
  let T := Change.hit ∅ (g.f d)
  have fit : onSet T d := by
    intro i ni
    by_contra h
    obtain ⟨j,eq,nz⟩ := g.left _ _ h
    rw [← f.one small eq] at nz
    exact ni (Change.has.mpr ⟨notMem_empty _,nz⟩)
  obtain ⟨k,l,a,b,c⟩ := f.distance md n T fit
  have := lo k l a b
  change m ≤ T.card
  omega

end Board
end

-- TableLeft
/-! A pair of leftover coordinates when the ambient list has no additional
relations. The five remaining dimensions force a ruling in the other slot. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

omit [Fintype I] f in
theorem away_rank (e : Change (front a H s)) (T : Finset s) :
    let B := e.back ((readAt s).comp c)
    finrank F (away B T) + T.card = 16 + e.spent ((readAt s).comp c) T := by
  intro B
  have z := e.budget ((readAt s).comp c) T
  change e.spent ((readAt s).comp c) T + finrank F ((readAt T).comp B).range = _ at z
  have d := ((readAt T).comp B).finrank_range_add_finrank_ker
  rw [Weak.matrix_dim] at d
  unfold away
  omega

theorem thin_left (small : ∀ d l, finrank F H ≤ d+1 → ξ.allows d l → s.card ≤ l+1)
    (e : Change (front a H s)) (T : Finset s) :
    let U := T.image Subtype.val
    let L := away (e.back ((readAt s).comp c)) T
    Fits c L Uᶜ ∧ 2 * Costing.width L + finrank F H ≤ 8 + Tᶜ.card := by
  intro U L
  have fit : Fits c L Uᶜ := by
    intro x m i ni
    obtain ⟨j,n,rfl⟩ := mem_image.mp (show i ∈ U by simpa using ni)
    by_contra bad
    have z : (readAt s).comp c x j ≠ 0 := bad
    obtain ⟨k,eq,y⟩ := e.right _ j z
    rw [← f.one small eq] at y
    exact y (away_iff.mp m _ n)
  refine ⟨fit,?_⟩
  obtain ⟨G,l,d,g⟩ := f.complement Tᶜ
  rw [compl_compl] at g
  have p := behind f.eq g fit (fun _ m n => mem_compl.mp n m)
  have lim := (rectangle G).trans (Nat.mul_le_mul_right _ ((width_mono l).trans f.width.le))
  have r := ((readAt Tᶜ).comp (front a H s)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at r
  unfold Change.readRank at d
  omega

theorem no_pair (small : ∀ d l, finrank F H ≤ d+1 → ξ.allows d l → s.card ≤ l+1)
    (e : Change (front a H s)) (T : Finset s) (big : 7 ≤ finrank F H)
    (len : s.card = 29) (sz : T.card + 2 ≤ 29) (cost : 13 ≤ e.spent ((readAt s).comp c) T) :
    False := by
  obtain ⟨U,sub,num⟩ := exists_subsuperset_card_eq (subset_univ T) (show T.card ≤ 27 by omega)
    (by rw [card_univ,Fintype.card_coe,len]; decide)
  let B := e.back ((readAt s).comp c)
  have high : 2 ≤ finrank F (away B U) := by
    have d : finrank F (away B T) + T.card = _ := away_rank e T
    have := grow_off B sub
    omega
  obtain ⟨fit,cap⟩ := f.thin_left small e U
  rw [card_compl,Fintype.card_coe] at cap
  have w : Costing.width (away B U) ≤ 1 := by
    change 2 * Costing.width (away B U) + _ ≤ _ at cap
    omega
  have p := thin_two f.data.2.2.plane fit w high
  rw [card_compl,card_image_of_injective _ Subtype.val_injective] at p
  have := f.n
  omega

end Board
end

-- TableEdge
/-! At each of the three extremal lengths the opposite rank is five and
full image is necessary. The first distance comes from dimension four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board ξ a b c H s)
include f

def Edge (d n : ℕ) : Prop :=
  d = 5 ∧ n = 25 ∨ d = 6 ∧ n = 27 ∨ d = 7 ∧ n = 29

theorem gap (four : ξ.four = 24) (edge : Edge (finrank F H) s.card) :
    height H = 4 ∧ finrank F (away b s) = 3 ∧ finrank F (away c s) = 0 ∧
    Cost H (s.card-5) := by
  unfold Edge at edge
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have cap := (rectangle H).trans (Nat.mul_le_mul_right _ f.width.le)
  obtain ⟨k,p,r⟩ := flipped_rate (H:=H) (by omega) f.width (by omega)
  have pay := actual_cost f.eq p f.actual
  rw [f.width] at pay
  have total : sᶜ.card ≤ 17 := by
    have := f.n
    rw [card_compl]
    omega
  have left : finrank F (away b s) ≤ 3 := by
    have h := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
    unfold Level.allows at h
    omega
  have right : finrank F (away c s) ≤ 1 := by
    by_contra! high
    have := thin_two f.data.2.2.plane (off_fit c s) (by omega) high
    omega
  unfold Rate at r
  have hi : height H = 4 := by omega
  have rem := (rectangle (away c s)).trans
    (Nat.mul_le_mul (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
  exact ⟨hi,by omega,by omega,weak p (by omega)⟩

theorem exact_edge (four : ξ.four = 24) (edge : Edge (finrank F H) s.card)
    (small : ∀ d l, finrank F H ≤ d+1 → ξ.allows d l → s.card ≤ l+1) : False := by
  obtain ⟨ht,d,r,p⟩ := f.gap four edge
  have start := f.start (m:=s.card-18) small (by
    intro k l m h
    unfold Level.allows at h
    unfold Edge at edge
    omega)
  rcases edge with ⟨g,n⟩|⟨g,n⟩|⟨g,n⟩
  · have run := f.run (t:=t25) p n (by rw [d]; rfl) (by rw [r]; decide)
      (by rw [ht,r,n]; decide) (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ => by exact Bool.false_ne_true)
    rw [n] at start
    exact run.impossible start test25
  · have run := f.run (t:=t27) p n (by rw [d]; rfl) (by rw [r]; decide)
      (by rw [ht,r,n]; decide) (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ => by exact Bool.false_ne_true)
    rw [n] at start
    exact run.impossible start test27
  have run := f.run (t:=t29) p n (by rw [d]; rfl) (by rw [r]; decide)
    (by rw [ht,r,n]; decide) (by
      intro T k
      obtain ⟨d,eq,v⟩ := f.labels T
      unfold Level.allows at v
      change (if 6 ≤ T.card then 4 else 0) ≤ _
      split <;> omega) (by
      intro e T v high _ stop
      change decide (T.card + 2 ≤ 29 ∧ 13 ≤ v) = true at stop
      obtain ⟨small',lo⟩ := of_decide_eq_true stop
      exact f.no_pair small e T g.ge n small' (lo.trans high))
  rw [n] at start
  exact run.impossible start test29

end Board
end

-- TableRaised
/-! Raise dimensions five, six and seven in that order. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

variable {ψ : Level} {k m : ℕ}

structure Lift (ξ ψ : Level) (k m : ℕ) : Prop where
  edge : Board.Edge k m
  four : ξ.four = 24
  price : ∀ l, ξ.allows k l → m ≤ l
  lower : ∀ d l, k ≤ d+1 → ξ.allows d l → m ≤ l+1
  advance : ∀ d l, ξ.allows d l → (k ≤ d → m < l) → ψ.allows d l

theorem boost (h : Lift ξ ψ k m) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (f : All ξ a b c) (w : Costing.width H ≤ 2)
    (fit : Fits a H s) (d : k ≤ finrank F H) : m < s.card := by
  obtain ⟨L,l,dl⟩ := take_dim _ d
  have fit' : Fits a L s := fun _ m => fit _ (l m)
  obtain ⟨p,sup,sub⟩ := trim fit'
  have fl : Fits a L p := fun _ m => on_actual sup ⟨_,m⟩
  have w' := (width_mono l).trans w
  have use := f.1.layer _ _ fl (.inl w')
  rw [dl] at use
  have low := h.price p.card use
  have edge := h.edge
  have full : Costing.width L = 2 := by
    by_contra! sm
    have := f.1.thin fl (by omega)
    unfold Board.Edge at edge
    omega
  by_contra! bad
  have sz := card_le_card sub
  have b : Board ξ a b c L p := ⟨e,n,f,full,sup⟩
  have eq : p.card = m := by omega
  exact b.exact_edge h.four (by rw [eq,dl]; exact edge)
    (by rw [eq,dl]; exact h.lower)

theorem advance_data (h : Lift ξ ψ k m) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (f : All ξ a b c) : Data ψ a := by
  refine ⟨f.1.plane,f.1.full,?_⟩
  intro H s fit sm
  apply h.advance _ _ (f.1.layer _ _ fit sm)
  intro d
  rcases sm with w|ht
  · exact boost h e n f w fit d
  exact boost h e.reverse.cycle.cycle n f.reverse.cycle.cycle ht (fits_flip fit)
    (by rw [dim_rev]; exact d)

theorem advance (h : Lift ξ ψ k m) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (f : All ξ a b c) : All ψ a b c :=
  ⟨advance_data h e n f,advance_data h e.cycle n f.cycle,
    advance_data h e.cycle.cycle n f.cycle.cycle⟩

def five : Level := ⟨13,24,26,27,29,32⟩
def six : Level := ⟨13,24,26,28,29,32⟩
def raised : Level := ⟨13,24,26,28,30,32⟩

theorem up5 : Lift base five 5 25 := by
  refine ⟨.inl ⟨rfl,rfl⟩,rfl,?_,?_,?_⟩ <;>
    simp only [base,five,Level.allows] <;> intros <;> omega

theorem up6 : Lift five six 6 27 := by
  refine ⟨.inr (.inl ⟨rfl,rfl⟩),rfl,?_,?_,?_⟩ <;>
    simp only [five,six,Level.allows] <;> intros <;> omega

theorem up7 : Lift six raised 7 29 := by
  refine ⟨.inr (.inr ⟨rfl,rfl⟩),rfl,?_,?_,?_⟩ <;>
    simp only [six,raised,Level.allows] <;> intros <;> omega

theorem first_flags (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) : All raised a b c :=
  advance up7 e n (advance up6 e n (advance up5 e n (initial e n pa pb pc)))
end

-- TableSplitFour
/-! A full eight-dimensional rectangle can be used twice to compute
the unrestricted trace, by splitting the intermediate four-space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

theorem right_mem (d : finrank F H = 8) (w : width H = 2)
    {p : V →ₗ[F] V} (hp : orth H ≤ p.ker) (x : M) : Boundary.right p x ∈ H := by
  let L := H ⊔ (Boundary.right p).range
  have old : orth H ≤ orth L := by
    intro v hv
    apply mem_orth.mpr
    intro t ht
    obtain ⟨z,hz,_,⟨y,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ht
    have pz := LinearMap.mem_ker.mp (hp hv)
    have zz := mem_orth.mp hv z hz
    ext i
    change (∑ j, (z i j + ∑ k, y i k * p (unit j) k) * v j) = 0
    simp_rw [add_mul,sum_add_distrib]
    rw [show ∑ j, z i j * v j = 0 from congrFun zz i,zero_add]
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    simp_rw [mul_assoc,mul_comm (p _ k),← mul_sum,Boundary.column_sum,pz,Pi.zero_apply,mul_zero]
  have small : width L ≤ 2 := by
    have := Submodule.finrank_mono old
    have := dims L
    have := dims H
    omega
  have eq : H = L := Submodule.eq_of_le_of_finrank_le le_sup_left
    ((rectangle L).trans ((Nat.mul_le_mul small (Eighteen.area L).2).trans_eq d.symm))
  rw [eq]
  exact (show _ ≤ L from le_sup_right) (LinearMap.mem_range_self _ _)

theorem split_four (H : Space) (w : width H = 2) :
    ∃ p q r s : V →ₗ[F] V, orth H ≤ p.ker ∧ orth H ≤ q.ker ∧
      ∀ v, p (r v) + q (s v) = v := by
  let E := ↥(evaluate H).range
  let f : V →ₗ[F] E := (evaluate H).rangeRestrict
  let : Module.Free F E := Module.Free.of_divisionRing F E
  let : Module.Projective F E := Module.Projective.of_free
  obtain ⟨u,g⟩ := LinearMap.exists_rightInverse_of_surjective (evaluate H).rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  let t := LinearEquiv.ofFinrankEq (R:=F) (E × E) V (by rw [finrank_prod,vdim]; change width H + width H = 4; omega)
  refine ⟨(t.toLinearMap.comp (LinearMap.inl F E E)).comp f,
    (t.toLinearMap.comp (LinearMap.inr F E E)).comp f,
    u.comp ((LinearMap.fst F E E).comp t.symm.toLinearMap),
    u.comp ((LinearMap.snd F E E).comp t.symm.toLinearMap),?_,?_,?_⟩
  · intro v hv
    have z : f v = 0 := Subtype.ext (LinearMap.mem_ker.mp hv)
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,z,map_zero])
  · intro v hv
    have z : f v = 0 := Subtype.ext (LinearMap.mem_ker.mp hv)
    exact LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,z,map_zero])
  intro v
  have z (x) : f (u x) = x := DFunLike.congr_fun g x
  change t (f (u (t.symm v).1), 0) + t (0, f (u (t.symm v).2)) = _
  rw [← map_add,z,z]
  simp
end

-- TableDouble
/-! Double a formula on a full rectangle to apply the square costs. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

theorem split_trace {p q r s : V →ₗ[F] V} (h : ∀ v, p (r v) + q (s v) = v)
    (x y z : M) :
    trABC x y z = trABC (Boundary.left r y) z (Boundary.right p x) +
      trABC (Boundary.left s y) z (Boundary.right q x) := by
  rw [trace_cycle (Boundary.left r y),trace_cycle (Boundary.left s y),
    Boundary.change_output,Boundary.change_output,trace_cycle z x _,trace_cycle z x _]
  have eq : Boundary.left p (Boundary.left r y) + Boundary.left q (Boundary.left s y) = y := by
    ext i j
    exact congrFun (h (fun k => y k j)) i
  conv => lhs; rw [← eq]
  simp only [trABC,Pi.add_apply,add_mul,sum_add_distrib,mul_add]

def joinRows {X : Type} [AddCommGroup X] [Module F X] (f g : X →ₗ[F] (I → F)) :
    X →ₗ[F] (I ⊕ I → F) where
  toFun x := Sum.elim (f x) (g x)
  map_add' x y := by ext i; cases i <;> simp [map_add]
  map_smul' l x := by ext i; cases i <;> simp [map_smul]

def Half (H G : Space) (h : H →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F))
    (l : G →ₗ[F] (I → F)) : Prop :=
  ∀ z : H, ∀ x, ∀ y : G, trABC x y.val z.val = tri (h z) (a x) (l y)

variable {l : G →ₗ[F] (I → F)}

theorem doubled (d : finrank F H = 8) (w : width H = 2)
    (rep : Half H G h a l) {k : ℕ} (price : Cost G k) :
    k ≤ 2 * Fintype.card I := by
  obtain ⟨p,q,r,s,hp,hq,z⟩ := split_four H w
  let f := h.comp ((Boundary.right p).codRestrict H (right_mem d w hp))
  let g := h.comp ((Boundary.right q).codRestrict H (right_mem d w hq))
  have res := price (I ⊕ I) (joinRows l l) (joinRows f g)
    (joinRows (a.comp (Boundary.left r)) (a.comp (Boundary.left s))) (by
      intro b x y
      rw [split_trace z,rep ⟨_,right_mem d w hp x⟩ _ b,rep ⟨_,right_mem d w hq x⟩ _ b]
      unfold tri
      rw [Fintype.sum_sum_type]
      congr 1 <;> apply sum_congr rfl <;> intro i _
      · change f x i * _ * l b i = l b i * f x i * _
        rw [mul_comm _ (l b i),mul_assoc]
        rfl
      · change g x i * _ * l b i = l b i * g x i * _
        rw [mul_comm _ (l b i),mul_assoc]
        rfl)
  rwa [Fintype.card_sum,← two_mul] at res
end

-- TableHalf
/-! Prices for a full block restricted in the adjacent slot. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {l : G →ₗ[F] (I → F)}

def squareFee (u : ℕ) : ℕ := if u ≤ 3 then 4*u else if u = 4 then 13 else 17
def halfFee (u : ℕ) : ℕ := if u ≤ 3 then 2*u else if u = 4 then 7 else u+4

theorem unrestricted (G : Space) : Cost G (squareFee (finrank F G)) := by
  have hi : finrank F G ≤ width G * height G := rectangle _
  have wl := Eighteen.area G
  unfold squareFee
  split
  · by_cases w : finrank F G ≤ width G
    · exact weak (flat G) (by omega)
    by_cases ht : finrank F G ≤ height G
    · exact cost_rev (weak (flat (rev G)) (by unfold height at ht; omega))
    have r := hi.trans (Nat.mul_le_mul_right _ (show width G ≤ 2 by omega))
    have q := hi.trans (Nat.mul_le_mul_left _ (show height G ≤ 2 by omega))
    exact weak (retain_cost G (by omega)) (by omega)
  split
  · exact Boundary.cost_13 _ (by omega)
  by_cases w : 3 ≤ width G
  · exact weak (retain_cost G (by omega)) (by omega)
  have r := hi.trans (Nat.mul_le_mul_right _ (show width G ≤ 2 by omega))
  unfold height at r wl
  exact cost_rev (weak (retain_cost _ (by rw [dim_rev]; omega)) (by rw [dim_rev]; omega))

theorem Half.shrink (rep : Half H G h a l) (s : Finset I) :
    ∃ K : Space, finrank F G ≤ finrank F K + s.card ∧
      ∃ r : K →ₗ[F] (↥sᶜ → F), Half H K ((readAt sᶜ).comp h) ((readAt sᶜ).comp a) r := by
  let L := (readAt s).comp l
  let K := L.ker.map G.subtype
  have le : K ≤ G := G.map_subtype_le _
  refine ⟨K,?_,(readAt sᶜ).comp (l.comp (Submodule.inclusion le)),?_⟩
  · unfold K
    rw [Submodule.finrank_map_subtype_eq]
    have dim := L.finrank_range_add_finrank_ker
    have cap := L.range.finrank_le
    rw [finrank_pi,Fintype.card_coe] at cap
    omega
  intro z x y
  rw [show y.val = (Submodule.inclusion le y).val from rfl,rep]
  let f (i : I) := h z i * a x i * l (Submodule.inclusion le y) i
  change ∑ i, f i = ∑ i : ↥sᶜ, f i.val
  rw [← sum_subtype sᶜ (fun _ => Iff.rfl) f]
  symm
  apply sum_subset (subset_univ _)
  intro i _ ni
  have mem : Submodule.inclusion le y ∈ L.ker := by
    obtain ⟨_,q,u,rfl⟩ := y
    exact u
  exact mul_eq_zero_of_right _ (congrFun (LinearMap.mem_ker.mp mem) ⟨i,by simpa using ni⟩)

theorem Half.price (d : finrank F H = 8) (w : width H = 2) (rep : Half H G h a l) :
    halfFee (finrank F G) ≤ Fintype.card I := by
  by_cases high : 5 ≤ finrank F G
  · obtain ⟨s,_,len⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset I))
      (show (∅ : Finset I).card ≤ min (finrank F G-5) (Fintype.card I) by simp)
      (by rw [card_univ]; omega)
    obtain ⟨K,num,r,use⟩ := rep.shrink s
    have b := doubled d w use (unrestricted K)
    rw [Fintype.card_coe,card_compl] at b
    unfold squareFee at b
    unfold halfFee
    split_ifs at * <;> omega
  have := doubled d w rep (unrestricted G)
  unfold squareFee at this
  unfold halfFee
  split_ifs at * <;> omega
end

-- TableHalfLimit
/-! Kill any prefix of the last forms and use the remaining pivots. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem residual_price (d : finrank F H = 8) (w : width H = 2) (rep : Formula H h a b)
    (act : Active h) (ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0)
    (e : Change h) (s : Finset I) :
    halfFee (finrank F (away (e.back b) s)) + s.card + finrank F D ≤
      Fintype.card I + finrank F (e.inside D s) := by
  let f := (readAt sᶜ).comp e.f.toLinearMap
  let r := (readAt sᶜ).comp h
  let L := away (e.back b) s
  let l := ((readAt sᶜ).comp (e.back b)).domRestrict L
  have short (z : H) (x : I → F) (y : L) :
      tri (r z) (f x) (l y) = tri (h z) x (b y.val) := by
    rw [← e.keep]
    let u (i : I) := h z i * e.f x i * e.g (b y.val) i
    change ∑ i : ↥sᶜ, u i.val = ∑ i, u i
    rw [← sum_subtype sᶜ (fun _ => Iff.rfl) u]
    apply sum_subset (subset_univ _)
    intro i _ ni
    exact mul_eq_zero_of_right _ (away_iff.mp y.property _ (by simpa using ni))
  obtain ⟨t,A,B,num,del⟩ := two_sided_elimination r (f.comp a) l (f.domRestrict D)
    (0 : L →ₗ[F] (↥sᶜ → F)) (fun i => act i) (fun z p y => (short z p y).trans (ort z p y))
    (by simp [tri]) (by simp [tri])
  have form : Half H L ((readAt t).comp r) ((readAt t).comp A) ((readAt t).comp B) := by
    intro z x y
    rw [rep,← short,← LinearMap.comp_apply f a,del]
    exact sum_subtype t (fun _ => Iff.rfl) (fun i => r z i * A x i * B y i)
  have cap := Half.price d w form
  rw [Fintype.card_coe] at cap
  rw [Fintype.card_coe,card_compl] at num
  have dim := (f.domRestrict D).finrank_range_add_finrank_ker
  have ker : (f.domRestrict D).ker = f.ker.comap D.subtype := rfl
  rw [ker,← Submodule.finrank_map_subtype_eq D,Submodule.map_comap_subtype] at dim
  change finrank F (f.domRestrict D).range + finrank F (e.inside D s) = finrank F D at dim
  change halfFee (finrank F L) + _ + _ ≤ _
  have := card_le_univ s
  omega

end Change
end

-- TableShortCode
/-! Residual and collision bounds on the weights of a short binary code. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Forbidden

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  {R : X →ₗ[F] (I → F)} {x y : X} {n k d : ℕ}

theorem middle (lo : ∀ x, x ≠ 0 → d ≤ mass (R x))
    (big : Fintype.card I + 2 ≤ mass (R x) + finrank F X)
    (eq : mass (R x) = 2*d → d%2 = 1 ∧ Fintype.card I + 3 ≤ mass (R x) + finrank F X) :
    2*d < mass (R x) := by
  let S := univ.filter fun i => R x i = 1
  let L := (readAt Sᶜ).comp R
  let U := if mass (R x) = 2*d then L.ker ⊓ (parity R).ker else L.ker
  have size : S.card = mass (R x) := by simp [S,mass,TwentyThree.one]
  have siz := card_le_univ S
  rw [size] at siz
  have cap := L.range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_compl,size] at cap
  have rank := L.finrank_range_add_finrank_ker
  have many : 2 ≤ finrank F U := by
    unfold U
    by_cases h : mass (R x) = 2*d
    · rw [ite_eq_left h]
      have := (eq h).2
      have := scalar_cut (parity R)
      have := (L.ker ⊔ (parity R).ker).finrank_le
      have := Submodule.finrank_sup_add_finrank_inf_eq L.ker (parity R).ker
      omega
    rw [ite_eq_right h]
    omega
  have out : ¬ U ≤ F ∙ x := by
    intro sub
    have h := Submodule.finrank_mono sub
    by_cases z : x = 0
    · rw [z,Submodule.span_singleton_eq_bot.mpr rfl,finrank_bot] at h
      omega
    rw [finrank_span_singleton z] at h
    omega
  obtain ⟨y,my,ny⟩ := Set.not_subset.mp out
  have nz : y ≠ 0 := fun e => ny (e.symm ▸ Submodule.zero_mem _)
  have xy : x+y ≠ 0 := fun e => ny ((Square.add_zero_iff x y).mp e ▸ Submodule.mem_span_singleton_self x)
  have sub : U ≤ L.ker := by unfold U; split; exact inf_le_left; exact le_rfl
  have same : mass (R y) + mass (R (x+y)) = mass (R x) := by
    unfold mass
    rw [← sum_add_distrib,map_add]
    apply sum_congr rfl
    intro i _
    rw [Pi.add_apply]
    by_cases m : i ∈ S
    · rw [(mem_filter.mp m).2]
      exact (show ∀ t : F, TwentyThree.one t + TwentyThree.one (1+t) = TwentyThree.one 1 by decide) _
    have off : R y i = 0 :=
      congrFun (LinearMap.mem_ker.mp (sub my)) ⟨i,mem_compl.mpr m⟩
    rw [off,add_zero,show TwentyThree.one 0 = 0 by decide,zero_add]
  have := lo y nz
  have := lo _ xy
  by_contra! bad
  have exactSize : mass (R x) = 2*d := by omega
  have odd := (eq exactSize).1
  have zy : parity R y = 0 := LinearMap.mem_ker.mp (show y ∈ (parity R).ker by
    unfold U at my
    rw [ite_eq_left exactSize] at my
    exact my.2)
  have := padded R y
  rw [zy,show TwentyThree.one 0 = 0 by decide] at this
  omega

omit [FiniteDimensional F X] in
theorem triangle (R : X →ₗ[F] (I → F)) (x y : X) :
    mass (R x) + mass (R y) + mass (R (x+y)) ≤ 2 * Fintype.card I := by
  have h := sum_le_sum (s:=univ) (fun i _ =>
    (show ∀ a b : F, TwentyThree.one a + TwentyThree.one b + TwentyThree.one (a+b) ≤ 2 by decide) (R x i) (R y i))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_comm] at h
  rw [map_add]
  exact h

end Forbidden
end

-- TableWitness
/-! Exclude the four short codes by one degree-two sign inequality.
The bound 2i+d > 2n permits at most one exceptional large weight. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Forbidden

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  {R : X →ₗ[F] (I → F)} {x y : X} {n k d : ℕ}

structure Witness (n k d : ℕ) (a b : ℤ) (t : ℤ) (u v : ℤ) : Prop where
  posA : 0 ≤ a
  posB : 0 ≤ b
  posT : 0 ≤ t
  posV : 0 ≤ v
  row : ∀ i : Fin (n+1), d ≤ i.val →
    (n+2 ≤ i.val+k → (i.val = 2*d → d%2 = 1 ∧ n+3 ≤ i.val+k) → 2*d < i.val) →
      Early.score n a 1 0 b a i.val + t ≤ if 2*n < 2*i.val+d then v else 0
  zero : Early.score n a 1 0 b a 0 + t ≤ u
  gap : u+v < 2^k*t

theorem impossible {a b t u v : ℤ} (w : Witness n k d a b t u v)
    (dim : k ≤ finrank F X) (len : Fintype.card I ≤ n)
    (lo : ∀ x, x ≠ 0 → d ≤ mass (R x)) : False := by
  obtain ⟨inst,card⟩ := binary_size X
  have p := Early.positive R len (Early.const_pos w.posA)
    (Early.const_pos (show (0:ℤ) ≤ 1 by decide)) (Early.const_pos le_rfl)
    (Early.const_pos w.posB) (Early.const_pos w.posA)
  let T := univ.filter fun x : X => 2*n < 2*mass (R x) + d
  have single : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro x mx y my
    by_contra ne
    have := (mem_filter.mp mx).2
    have := (mem_filter.mp my).2
    have := lo (x+y) ((Square.add_zero_iff x y).not.mpr ne)
    have := triangle R x y
    omega
  have bound (x : X) (_ : x ∈ univ) :
      Early.score n a 1 0 b a (mass (R x)) + t ≤
        (if x = 0 then u else 0) + v * (if x ∈ T then 1 else 0) := by
    by_cases z : x = 0
    · rw [z,map_zero,show mass (0 : I → F) = 0 by simp [mass,TwentyThree.one],ite_eq_left rfl]
      have := w.posV
      have := w.zero
      split <;> simp only [mul_one,mul_zero] <;> omega
    have sz : mass (R x) ≤ n := by
      simp only [mass,TwentyThree.one,sum_boole,Nat.cast_id]
      exact (card_le_univ _).trans len
    have r := w.row ⟨_,Nat.lt_succ_of_le sz⟩ (lo x z) (fun big eq =>
      middle lo (by dsimp only at big; omega) (fun h => ⟨(eq h).1,by have := (eq h).2; dsimp only at this; omega⟩))
    simpa [z,T,mul_ite] using r
  have up := sum_le_sum bound
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,
    sum_ite_eq' _ _ (fun _ => u),ite_eq_left (mem_univ _),← mul_sum,sum_boole] at up
  have small : (univ.filter fun x => x ∈ T) = T := by ext; simp
  rw [small] at up
  have vt : v * (T.card : ℤ) ≤ v := mul_le_of_le_one_right w.posV (by omega)
  have nt : (2:ℤ)^k * t ≤ (Fintype.card X : ℤ) * t := by
    apply mul_le_mul_of_nonneg_right _ w.posT
    rw [cardF]
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) dim
  have := w.gap
  omega

theorem nine : Witness 9 5 4 0 0 24 240 240 := by constructor <;> decide +kernel
theorem twelve : Witness 12 5 5 1 1 30 576 288 := by constructor <;> decide +kernel
theorem thirteen : Witness 13 6 5 0 1 30 576 576 := by constructor <;> decide +kernel

end Forbidden
end

-- TableSegment
/-! Any segment of a minimum-distance flag carries its own short code. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem segment (e : Change h) (q : LowerStep e D s m) (sub : s ⊆ t) :
    ∃ K : Submodule F (↥(t \ s) → F),
      finrank F K + finrank F (e.inside D s) = finrank F (e.inside D t) ∧
      ∀ x : K, x ≠ 0 → m ≤ mass x.val := by
  let L := e.inside D t
  let g := ((readAt (t \ s)).comp e.f.toLinearMap).domRestrict L
  have off {x : L} : g x = 0 ↔ onSet s (e.f x.val) := by
    constructor
    · intro z i ni
      by_cases u : i ∈ t
      · exact congrFun z ⟨i,mem_sdiff.mpr ⟨u,ni⟩⟩
      exact (inside_iff.mp x.property).2 i u
    intro r
    exact funext fun i => r _ (mem_sdiff.mp i.property).2
  have ker : g.ker.map L.subtype = e.inside D s := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact inside_iff.mpr ⟨(inside_iff.mp y.property).1,off.mp (LinearMap.mem_ker.mp hy)⟩
    intro a
    obtain ⟨v,p⟩ := inside_iff.mp a
    exact ⟨⟨x,inside_iff.mpr ⟨v,fun i n => p _ (mt (@sub i) n)⟩⟩,
      LinearMap.mem_ker.mpr (off.mpr p),rfl⟩
  refine ⟨g.range,?_,?_⟩
  · rw [← ker,Submodule.finrank_map_subtype_eq]
    exact g.finrank_range_add_finrank_ker
  rintro ⟨_,x,rfl⟩ nz
  have nx : ¬ onSet s (e.f x.val) := fun l => nz (Subtype.ext (off.mpr l))
  have h' := q _ (Fix.refl _ _) _ (inside_iff.mp x.property).1 nx
  have eq : (hit s (e.f x.val)).card = mass (g x) := by
    let p : I → ℕ := fun i => TwentyThree.one (e.f x.val i)
    change _ = ∑ i : ↥(t \ s), p i.val
    rw [← sum_subtype _ (fun _ => Iff.rfl) p]
    have eq' : hit s (e.f x.val) = (t \ s).filter (fun i => e.f x.val i = 1) := by
      ext i
      rw [has,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨a,b⟩
        exact ⟨⟨of_not_not fun n => b ((inside_iff.mp x.property).2 i n),a⟩,
          (binary_scalar _).resolve_left b⟩
      rintro ⟨⟨_,b⟩,c⟩
      exact ⟨b,c.symm ▸ one_ne_zero⟩
    rw [eq']
    simp [p,TwentyThree.one]
  exact h'.trans_eq eq

theorem LowerStep.twelve (q : LowerStep e D s m) (sub : s ⊆ t) (lo : 5 ≤ m)
    (gap : finrank F (e.inside D s) + 5 ≤ finrank F (e.inside D t)) :
    s.card+12 < t.card := by
  by_contra! small
  obtain ⟨K,dim,min⟩ := segment e q sub
  exact Forbidden.impossible Forbidden.twelve (R:=K.subtype) (by omega)
    (by rw [Fintype.card_coe,card_sdiff_of_subset sub]; omega)
    (fun x n => lo.trans (min x n))

end Change
end

-- TableFresh
/-! In an equal split all three messages are shortest. Any two active
coordinates then have distinct labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def Fresh (h : H →ₗ[F] (I → F)) (s : Finset I) : Prop :=
  ∀ ⦃i j⦄, i ∈ s → j ∈ s → Same h i j → i = j

omit [Fintype I] in
theorem Fresh.sub (l : Fresh h t) (u : s ⊆ t) : Fresh h s :=
  fun _ _ a b => l (u a) (u b)

omit [Fintype I] in
theorem Fresh.count (fresh : Fresh h s) (act : Active h) :
    s.card < 2 ^ readRank h s := by
  let L := marks h s
  let p (i : s) : L := ⟨mark h i,marked i.property⟩
  have inj : Function.Injective p := by
    intro i j eq
    apply Subtype.ext
    exact fresh i.property j.property
      (fun z => DFunLike.congr_fun (congrArg Subtype.val eq) z)
  obtain ⟨inst,card⟩ := binary_size L
  rw [readRank,← marks_rank,← card,← Fintype.card_coe]
  refine Fintype.card_lt_of_injective_not_surjective p inj ?_
  intro all
  obtain ⟨i,z⟩ := all 0
  obtain ⟨v,m⟩ := act i
  exact m (DFunLike.congr_fun (congrArg Subtype.val z) v)

omit [Fintype I] in
theorem Fresh.fills (fresh : Fresh h s) (act : Active h)
    (eq : s.card + 1 = 2 ^ readRank h s) {l : Geo.D H} (m : l ∈ marks h s) (n : l ≠ 0) :
    ∃ i ∈ s, mark h i = l := by
  let L := marks h s
  obtain ⟨inst,card⟩ := binary_size L
  let p (i : s) : L := ⟨mark h i,marked i.property⟩
  have inj : Function.Injective p := by
    intro i j eq
    apply Subtype.ext
    exact fresh i.property j.property
      (fun z => DFunLike.congr_fun (congrArg Subtype.val eq) z)
  have r : univ.image p = univ.erase 0 := by
    apply eq_of_subset_of_card_le
    · intro x mx
      obtain ⟨i,_,rfl⟩ := mem_image.mp mx
      obtain ⟨v,b⟩ := act i
      exact mem_erase.mpr ⟨fun z => b (DFunLike.congr_fun (congrArg Subtype.val z) v),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _),card_image_of_injective _ inj,
      card_univ,card_univ,Fintype.card_coe,card]
    rw [readRank,← marks_rank] at eq
    change 2 ^ finrank F (marks h s) - 1 ≤ _
    omega
  have b : (⟨l,m⟩ : L) ∈ univ.image p := by
    rw [r]
    exact mem_erase.mpr ⟨fun z => n (congrArg Subtype.val z),mem_univ _⟩
  obtain ⟨i,_,hi⟩ := mem_image.mp b
  exact ⟨i,i.property,congrArg Subtype.val hi⟩

omit [Fintype I] in
theorem Fresh.separated (fresh : Fresh h (p ∪ q)) (act : Active h)
    (pq : Disjoint p q) (eq : p.card + 1 = 2 ^ readRank h p)
    (eq' : q.card + 1 = 2 ^ readRank h q) :
    readRank h p + readRank h q = readRank h (p ∪ q) := by
  have bot : marks h p ⊓ marks h q = ⊥ := by
    apply le_bot_iff.mp
    intro l ml
    change l = 0
    by_contra ne
    obtain ⟨i,mi,a⟩ := (fresh.sub subset_union_left).fills act eq ml.1 ne
    obtain ⟨j,mj,b⟩ := (fresh.sub subset_union_right).fills act eq' ml.2 ne
    have z := fresh (mem_union_left _ mi) (mem_union_right _ mj)
      (fun x => DFunLike.congr_fun (a.trans b.symm) x)
    exact disjoint_left.mp pq mi (z.symm ▸ mj)
  have := Submodule.finrank_sup_add_finrank_inf_eq (marks h p) (marks h q)
  rw [← marks_union,bot,finrank_bot,add_zero,marks_rank,marks_rank,marks_rank] at this
  exact this.symm

omit [Fintype I] in
theorem rank_union (h : H →ₗ[F] (I → F)) (p q t : Finset I) :
    readRank h (p ∪ q ∪ t) + readRank h p ≤ readRank h (p ∪ q) + readRank h (p ∪ t) := by
  have inc : marks h p ≤ marks h (p ∪ q) ⊓ marks h (p ∪ t) :=
    le_inf (marks_le.mpr fun _ m => marked (mem_union_left _ m))
      (marks_le.mpr fun _ m => marked (mem_union_left _ m))
  have d := Submodule.finrank_sup_add_finrank_inf_eq (marks h (p ∪ q)) (marks h (p ∪ t))
  rw [← marks_union,show p ∪ q ∪ (p ∪ t) = p ∪ q ∪ t by ext; simp; tauto] at d
  simp only [readRank,← marks_rank]
  exact (Nat.add_le_add_left (Submodule.finrank_mono inc) _).trans_eq d

end Change
end

-- TablePattern
/-! A gain of 2m followed by m splits the new positions into three
m-sets. Each of the three orders can be used to price the same union. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

structure Pattern (h : H →ₗ[F] (I → F)) (e : Change h) (D : Submodule F (I → F))
    (s t : Finset I) (m : ℕ) (p q r : Finset I) : Prop where
  all : t = s ∪ (p ∪ q ∪ r)
  a : p.card = m
  b : q.card = m
  c : r.card = m
  ab : Disjoint p q
  ac : Disjoint p r
  bc : Disjoint q r
  sh : LowerStep e D s (2*m)
  x : ∃ x ∈ D, hit s (e.f x) = p ∪ q
  y : ∃ y ∈ D, hit s (e.f y) = q ∪ r
  z : ∃ z ∈ D, hit s (e.f z) = p ∪ r

theorem pattern (md : d ∈ D) (mv : v ∈ D) (low : LowerStep e D s (2*m))
    (l : (hit s (e.f d)).card = 2*m)
    (r : (hit (s ∪ hit s (e.f d)) (e.f v)).card = m)
    (pos : 0 < m) :
    ∃ p q u, Pattern h e D s ((s ∪ hit s (e.f d)) ∪ hit (s ∪ hit s (e.f d)) (e.f v))
      m p q u := by
  let S := hit s (e.f d)
  let T := hit s (e.f v)
  let U := hit (s ∪ S) (e.f v)
  let p := S \ T
  let q := S ∩ T
  have su : U = T \ S := by
    ext i
    simp only [U,T,has,mem_union,mem_sdiff]
    tauto
  have x : S = p ∪ q := by ext i; simp only [p,q,mem_union,mem_sdiff,mem_inter]; tauto
  have y : T = q ∪ U := by rw [su]; ext i; simp only [q,mem_union,mem_sdiff,mem_inter]; tauto
  have a : Disjoint p q := disjoint_left.mpr fun i hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).2
  have z : Disjoint S U := by
    rw [su]
    exact disjoint_left.mpr fun i m n => (mem_sdiff.mp n).2 m
  have b : Disjoint p U := z.mono_left (sdiff_subset)
  have c : Disjoint q U := z.mono_left inter_subset_left
  have u : hit s (e.f (d+v)) = p ∪ U := by
    rw [su]
    ext i
    simp only [p,S,T,mem_union,mem_sdiff,has,map_add,Pi.add_apply]
    rcases binary_scalar (e.f d i) with h|h <;> rcases binary_scalar (e.f v i) with g|g <;>
      simp [h,g,twice]
  have large {d} {p : Finset I} (md : d ∈ D) (val : hit s (e.f d) = p ∪ U)
      (ds : Disjoint p U) : m ≤ p.card := by
    have len : (hit s (e.f d)).card = p.card + m := by rw [val,card_union_of_disjoint ds,r]
    have := low _ (Fix.refl _ _) _ md (grows.mp (by omega))
    omega
  have l₁ := large mv y c
  have l₂ := large (D.add_mem md mv) u b
  have eq : p.card + q.card = 2*m := (card_union_of_disjoint a).symm.trans
    ((congrArg card x.symm).trans l)
  refine ⟨p,q,U,?_,by omega,by omega,r,a,b,c,low,⟨d,md,x⟩,⟨v,mv,y⟩,⟨_,D.add_mem md mv,u⟩⟩
  change s ∪ S ∪ U = _
  rw [← x,union_assoc]

end Change
end

-- TableSectors
/-! Rank bounds on the three sectors determined by a sharp split. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

namespace Pattern
variable {r : Finset I} (P : Pattern h e D s t m p q r)
include P

theorem rotate : Pattern h e D s t m q r p :=
  ⟨by rw [P.all]; ac_rfl,P.b,P.c,P.a,P.bc,P.ab.symm,P.ac.symm,P.sh,P.y,
    by rw [union_comm r p]; exact P.z,by rw [union_comm q p]; exact P.x⟩

theorem fresh : Fresh h (p ∪ q) := by
  obtain ⟨x,mx,eq⟩ := P.x
  have low := P.sh
  rw [← show (hit s (e.f x)).card = 2*m by rw [eq,card_union_of_disjoint P.ab,P.a,P.b,two_mul]] at low
  rw [← eq]
  exact fun _ _ => distinct mx low

theorem ranks (act : Active h) :
    m < 2 ^ readRank h p ∧ 2*m < 2 ^ readRank h (p ∪ q) := by
  have a := (P.fresh.sub subset_union_left).count act
  have b := P.fresh.count act
  rw [P.a] at a
  rw [card_union_of_disjoint P.ab,P.a,P.b,← two_mul] at b
  exact ⟨a,b⟩

theorem price (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0) :
    e.spent b s + readRank h (p ∪ q) + readRank h r ≤ e.spent b t := by
  obtain ⟨x,mx,sx⟩ := P.x
  obtain ⟨y,my,sy⟩ := P.y
  have er : hit (s ∪ (p ∪ q)) (e.f y) = r := by
    have un : hit (s ∪ (p ∪ q)) (e.f y) = hit s (e.f y) \ (p ∪ q) := by
      ext i; simp only [has,mem_sdiff,mem_union]; tauto
    rw [un,sy]
    ext i
    rw [mem_sdiff,mem_union,mem_union]
    exact ⟨fun h => h.1.resolve_left fun m => h.2 (.inr m),
      fun m => ⟨.inr m,fun k => k.elim (fun i => disjoint_left.mp P.ac i m)
        (fun i => disjoint_left.mp P.bc i m)⟩⟩
  have a := patch ort e mx s
  have b' := patch ort e my (s ∪ (p ∪ q))
  simp only [sx,er] at a b'
  rw [P.all,← union_assoc]
  exact (Nat.add_le_add_right a _).trans b'

theorem six_three (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0)
    (len : m = 3) : e.spent b s + 6 ≤ e.spent b t := by
  have a := P.price ort
  have b' := P.rotate.price ort
  have c := P.rotate.rotate.price ort
  obtain ⟨x,u⟩ := P.ranks act
  obtain ⟨y,v⟩ := P.rotate.ranks act
  obtain ⟨z,w⟩ := P.rotate.rotate.ranks act
  rw [len] at x y z u v w
  have xp : 2 ≤ readRank h p := (Nat.log2_lt (by decide : 3 ≠ 0)).mpr x
  have yp : 2 ≤ readRank h q := (Nat.log2_lt (by decide : 3 ≠ 0)).mpr y
  have zp : 2 ≤ readRank h r := (Nat.log2_lt (by decide : 3 ≠ 0)).mpr z
  have up : 3 ≤ readRank h (p ∪ q) := (Nat.log2_lt (by decide : 6 ≠ 0)).mpr u
  have vp : 3 ≤ readRank h (q ∪ r) := (Nat.log2_lt (by decide : 6 ≠ 0)).mpr v
  have wp : 3 ≤ readRank h (r ∪ p) := (Nat.log2_lt (by decide : 6 ≠ 0)).mpr w
  by_contra! small
  have := P.fresh.separated act P.ab
    (by rw [P.a,len,show readRank h p = 2 by omega]; decide)
    (by rw [P.b,len,show readRank h q = 2 by omega]; decide)
  omega

end Pattern

end Change
end

-- TableTail
/-! Restrict the rectangle by killing selected labels. The unused
message pivots are still available, including on inactive positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def tail (h : H →ₗ[F] (I → F)) (t : Finset I) :=
  ((readAt t).comp h).ker.map H.subtype

omit [Fintype I] in
theorem tail_le (h : H →ₗ[F] (I → F)) (t : Finset I) : tail h t ≤ H :=
  H.map_subtype_le _

omit [Fintype I] in
theorem tail_size (h : H →ₗ[F] (I → F)) (t : Finset I) :
    readRank h t + finrank F (tail h t) = finrank F H := by
  unfold tail
  rw [Submodule.finrank_map_subtype_eq]
  exact ((readAt t).comp h).finrank_range_add_finrank_ker

omit [Fintype I] in
theorem tail_zero (z : tail h t) {i : I} (m : i ∈ t) :
    h (Submodule.inclusion (tail_le h t) z) i = 0 := by
  obtain ⟨_,x,hx,rfl⟩ := z
  exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,m⟩

theorem first_del (rep : Formula H h a b)
    {X : Type} [AddCommGroup X] [Module F X]
    (r : X →ₗ[F] (I → F)) (ort : ∀ z d y, tri (h z) (r d) (b y) = 0)
    {k : ℕ} (price : Cost H k) : k + finrank F r.range ≤ Fintype.card I := by
  obtain ⟨S,_,len,bij⟩ := information r.range.subtype _ (all_detect r.range.injective_subtype)
  obtain ⟨dx,form⟩ := solve_on a r.range.subtype S bij
  let j := a - r.range.subtype.comp dx
  have short : Formula H ((readAt Sᶜ).comp h) ((readAt Sᶜ).comp j) ((readAt Sᶜ).comp b) := by
    intro z x y
    have zz : tri (h z) (dx x).val (b y) = 0 := by
      obtain ⟨d,hd⟩ := (dx x).property
      exact hd ▸ ort z d y
    have e : tri (h z) (a x) (b y) = tri (h z) (j x) (b y) := by
      change _ = tri _ (a x - (dx x).val) _
      simp only [tri,Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
      unfold tri at zz
      rw [zz,sub_zero]
    rw [rep,e]
    let p (i : I) := h z i * j x i * b y i
    change ∑ i, p i = ∑ i : ↥Sᶜ, p i.val
    rw [← sum_subtype _ (fun _ => Iff.rfl) p]
    symm
    apply sum_subset (subset_univ _)
    intro i _ mi
    have r : j x i = 0 := sub_eq_zero.mpr (form x i (by simpa using mi))
    simp [p,r]
  have := price _ _ _ _ short
  rw [Fintype.card_coe,card_compl,len] at this
  have := card_le_univ S
  omega

theorem tail_cost (rep : Formula H h a b) (e : Change h)
    (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0) (s : Finset I)
    {k : ℕ} (price : Cost (tail h s) k) :
    k + s.card + finrank F D ≤ Fintype.card I + finrank F (e.inside D s) := by
  let u := Submodule.inclusion (tail_le h s)
  let r := (readAt sᶜ).comp e.f.toLinearMap
  let A := r.comp a
  let B := (readAt sᶜ).comp (e.back b)
  let l := (readAt sᶜ).comp (h.comp u)
  have eq (z : tail h s) (v : I → F) (y : M) : tri (l z) (r v) (B y) = tri (h (u z)) v (b y) := by
    rw [← e.keep]
    let p (i : I) := h (u z) i * e.f v i * e.g (b y) i
    change ∑ i : ↥sᶜ, p i.val = ∑ i, p i
    rw [← sum_subtype _ (fun _ => Iff.rfl) p]
    apply sum_subset (subset_univ _)
    intro i _ ni
    have r : h (u z) i = 0 := tail_zero z (by simpa using ni)
    simp [p,r]
  have use : Formula (tail h s) l A B := fun z x y => (rep (u z) x y).trans (eq z (a x) y).symm
  have cost := first_del use (r.domRestrict D)
    (fun z d y => (eq z d y).trans (ort (u z) d y)) price
  rw [Fintype.card_coe,card_compl] at cost
  have dim := (r.domRestrict D).finrank_range_add_finrank_ker
  have ker : (r.domRestrict D).ker = r.ker.comap D.subtype := rfl
  rw [ker,← Submodule.finrank_map_subtype_eq D,Submodule.map_comap_subtype] at dim
  change finrank F (r.domRestrict D).range + finrank F (e.inside D s) = finrank F D at dim
  have := card_le_univ s
  omega

end Change
end

-- TableSixteen
/-! The exact opening 16,8 would put two dimensions of the rectangle
off the first twenty-four positions, leaving only four terms. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

namespace Pattern
variable {r : Finset I} (P : Pattern h e D s t m p q r)
include P

theorem sixteen (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0)
    (rep : Formula H h a b)
    (start : s = ∅) (len : m = 8)
    (room : Fintype.card I + finrank F (e.inside D t) < 8 + t.card + finrank F D)
    (large : 8 ≤ finrank F H) :
    10 ≤ e.spent b t := by
  have a := P.price ort
  have c := P.rotate.rotate.price ort
  obtain ⟨x,_⟩ := P.ranks act
  obtain ⟨y,_⟩ := P.rotate.ranks act
  obtain ⟨z,_⟩ := P.rotate.rotate.ranks act
  rw [len] at x y z
  have xp : 4 ≤ readRank h p := (Nat.log2_lt (by decide : 8 ≠ 0)).mpr x
  have yp : 4 ≤ readRank h q := (Nat.log2_lt (by decide : 8 ≠ 0)).mpr y
  have zp : 4 ≤ readRank h r := (Nat.log2_lt (by decide : 8 ≠ 0)).mpr z
  have ub := rank_union h p q r
  rw [union_comm r p] at c
  have d := tail_size h t
  rw [P.all,start,empty_union] at d
  have eq : t = p ∪ q ∪ r := by rw [P.all,start,empty_union]
  rw [← eq] at d ub
  by_contra! low
  have big : 2 ≤ finrank F (tail h t) := by omega
  have cost := tail_cost rep e ort t (unrestricted (tail h t))
  unfold squareFee at cost
  split_ifs at cost <;> omega

end Pattern

end Change
end

-- TableSpare
/-! A high-rank complement needs enough independent forms on the prefix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

theorem spare (rep : Formula H h a b) (e : Change h) (s : Finset I) :
    e.spent b s + 4 * height (tail h sᶜ) ≤ s.card := by
  let Z := away (e.back b) s
  let u := Submodule.inclusion (tail_le h sᶜ)
  have kill (x : tail h sᶜ) (y : M) (z : Z) : trABC x.val y z.val = 0 := by
    rw [trace_cycle]
    have eq := (rep (u x) y z.val).trans (e.keep _ _ _).symm
    refine eq.trans ?_
    apply sum_eq_zero
    intro i _
    by_cases m : i ∈ s
    · exact mul_eq_zero_of_right _ (away_iff.mp z.property _ m)
    have off : h (u x) i = 0 := tail_zero x (mem_compl.mpr m)
    rw [off,zero_mul,zero_mul]
  have le : height (tail h sᶜ) ≤ finrank F (orth Z) := by
    apply height_le
    intro x hx y
    apply mem_orth.mpr
    intro z hz
    ext i
    have eq : trABC x (ruling (unit i) y) z = 0 := kill ⟨x,hx⟩ _ ⟨z,hz⟩
    rw [trace_ruling] at eq
    have r (k) : rowAction (unit i) z k = z i k := by
      change ∑ j, unit i j * z j k = _
      simp [unit]
    simp_rw [r] at eq
    simpa only [mv,Pi.zero_apply,mul_comm] using eq
  have high := (rectangle Z).trans (Nat.mul_le_mul_left _ (Eighteen.area Z).2)
  have dim := dims Z
  have total := e.budget b s
  have alt : readRank (e.back b) s + finrank F Z = 16 :=
    ((readAt s).comp (e.back b)).finrank_range_add_finrank_ker.trans Weak.matrix_dim
  omega

theorem last_fifteen (rep : Formula H h a b) (w : width H ≤ 2)
    (dim : 8 ≤ finrank F H)
    (e : Change h) (s : Finset I) (len : s.card = 17)
    (cost : 11 ≤ e.spent b s) : 6 ≤ readRank h sᶜ := by
  have high := e.spare rep s
  have low := (rectangle (tail h sᶜ)).trans (Nat.mul_le_mul_right _
    ((width_mono (tail_le _ _)).trans w))
  have := tail_size h sᶜ
  omega

end Change
end

-- TableHistory
/-! Keep one previous step for the (6,3) and (16,8) tests. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

variable {u p r : ℕ}

def History (e : Change h) (D : Submodule F (I → F)) (b : M →ₗ[F] (I → F))
    (s : Finset I) (u p : ℕ) : Prop :=
  0 < u → ∃ A : Finset I, ∃ d ∈ D, LowerStep e D A u ∧
    (hit A (e.f d)).card = u ∧ A ∪ hit A (e.f d) = s ∧ p ≤ e.spent b A

theorem History.move (o : History e D b s u p) (l : Fix e s f) : History f D b s u p := by
  intro pos
  obtain ⟨A,d,md,q,len,eq,c⟩ := o pos
  have sub : A ⊆ s := eq ▸ subset_union_left
  have fix := l.smaller sub
  have stay := l.all (show onSet s (e.f d) by rw [← eq]; exact covered _ _)
  refine ⟨A,d,md,fun g i => q g (fix.trans i),?_⟩
  rw [stay,fix.cost]
  exact ⟨len,eq,c⟩

theorem LowerStep.down (lo : LowerStep e D s m) (l : p ≤ m) : LowerStep e D s p :=
  fun f fix d md n => l.trans (lo f fix d md n)

theorem History.use {z : ℕ} (o : History e D b s u p)
    (md : d ∈ D) (len : (hit s (e.f d)).card = z)
    (pos : 0 < z) (tw : u = 2*z) :
    ∃ A : Finset I, A.card + u = s.card ∧ p ≤ e.spent b A ∧
      ∃ q r t, Pattern h e D A (s ∪ hit s (e.f d)) z q r t := by
  obtain ⟨A,v,mv,q,c,eq,cost⟩ := o (by omega)
  subst s
  refine ⟨A,?_,cost,pattern mv md (by rw [← tw]; exact q) (c.trans tw) len pos⟩
  rw [card_union_of_disjoint (hit_disjoint A (e.f v)),c]

theorem History.six (o : History e D b s 6 p)
    (act : Active h) (ort : ∀ x (d : D) y, tri (h x) d.val (b y) = 0)
    (md : d ∈ D) (len : (hit s (e.f d)).card = 3) :
    p + 6 ≤ e.spent b (s ∪ hit s (e.f d)) := by
  obtain ⟨A,_,cost,q,r,t,l⟩ := o.use md len (by decide) rfl
  exact (Nat.add_le_add_right cost _).trans (l.six_three act ort rfl)

theorem History.sixteen (o : History e D b s 16 p)
    (act : Active h) (ort : ∀ x (d : D) y, tri (h x) d.val (b y) = 0)
    (rep : Formula H h a b)
    (md : d ∈ D) (len : (hit s (e.f d)).card = 8)
    (first : s.card = 16) (size : Fintype.card I ≤ 32)
    (dim : 8 ≤ finrank F H)
    (num : finrank F (e.inside D (s ∪ hit s (e.f d))) + 4 ≤ finrank F D) :
    10 ≤ e.spent b (s ∪ hit s (e.f d)) := by
  obtain ⟨A,sz,_,q,r,t,l⟩ := o.use md len (by decide) rfl
  apply l.sixteen act ort rep (card_eq_zero.mp (by omega)) rfl _ dim
  rw [card_union_of_disjoint (hit_disjoint s (e.f d))]
  omega

end Change
end

-- TableNeed
/-! Track length requirements from a full five-message suffix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Change

variable {e f g : Change h} {d v : I → F} {m : ℕ}

def Need (e : Change h) (D : Submodule F (I → F)) (s : Finset I) (n : ℕ) : Prop :=
  ∀ (f : Change h), Fix e s f → ∀ t, s ⊆ t →
    finrank F (f.inside D t) = finrank F D → n ≤ t.card

def require (k q u n : ℕ) : ℕ :=
  if k = 4 ∧ 5 ≤ u then max n (q+13) else n

theorem Need.more {n k : ℕ} (need : Need e D s n) (fix : Fix e s f)
    (low : LowerStep f D s m)
    (left : finrank F (f.inside D s) + (k+1) = finrank F D)
    (sub : s ⊆ t) :
    Need f D t (require k s.card m n) := by
  intro g l T incl num
  have h := l.smaller sub
  have prev := need g (fix.trans h) T (sub.trans incl) num
  unfold require
  split
  · rename_i yes
    refine max_le prev ?_
    have lo : LowerStep g D s m := fun e k => low e (h.trans k)
    apply lo.twelve (sub.trans incl) yes.2
    rw [h.inside,num]
    omega
  exact prev

theorem Need.done {n : ℕ} (need : Need e D s n)
    (all : finrank F (e.inside D s) = finrank F D) : n ≤ s.card :=
  need _ (Fix.refl _ _) s (Subset.refl _) all

end Change
end

-- TableThirtyTwo
/-! Six-message test at thirty-two positions, with a first rank of three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Full32
open Change
variable {k q r u p v n : ℕ}

def valid (k q r : ℕ) : Bool :=
  decide (2*r+k ≤ q+6 ∧ halfFee (16+r-q) + q + k ≤ 32)

def fee (q r v : ℕ) :=
  max (Nat.log2 v + 1) (if q = 17 ∧ 11 ≤ r ∧ v = 15 then 6 else
    if 9 ≤ v then 5 else if 7 ≤ v then 4 else if q = 0 then 3 else 0)

def adjust (k q r u p v : ℕ) :=
  if u = 6 ∧ v = 3 then p+6 else
    if u = 16 ∧ q = 16 ∧ v = 8 ∧ 4 ≤ k then 10 else r + fee q r v

def minimum (u : ℕ) := max 1 ((u+1)/2)

def check : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, q, r, _, _, n => !(valid 0 q r) || decide (q < n)
  | k+1, q, r, u, p, n => !(valid (k+1) q r) ||
      (List.range (33-q-minimum u)).all fun i =>
        let v := minimum u + i
        check k (q+v) (adjust k q r u p v) v r (require k q v n)

theorem next_step (ck : check (k+1) q r u p n = true) (good : valid (k+1) q r = true)
    (v : ℕ) (lo : minimum u ≤ v) (hi : q+v ≤ 32) :
    check k (q+v) (adjust k q r u p v) v r (require k q v n) = true := by
  rw [check,good,Bool.not_true,Bool.false_or,List.all_eq_true] at ck
  have use := ck (v-minimum u) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at use
  exact use

set_option maxHeartbeats 1600000 in
theorem closed : check 6 0 0 0 0 0 = true := by decide +kernel

end Full32
end

-- TableFullState
/-! Abstract geometric hypotheses used by the full-block test. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Full32
open Change
variable {k q r u p v n : ℕ}

def First (h : H →ₗ[F] (I → F)) (D : Submodule F (I → F)) : Prop :=
  ∀ (e : Change h) (d : I → F), d ∈ D → d ≠ 0 → 3 ≤ readRank h (hit ∅ (e.f d))

structure State (h : H →ₗ[F] (I → F)) (a b : M →ₗ[F] (I → F))
    (D : Submodule F (I → F)) : Prop where
  form : Formula H h a b
  width : Costing.width H = 2
  rows : finrank F H = 8
  size : Fintype.card I = 32
  dim : finrank F D = 6
  act : Active h
  ort : ∀ z (p : D) y, tri (h z) p.val (b y) = 0
  bound : ∀ (e : Change h) (s : Finset I), 2*e.spent b s ≤ s.card + finrank F (e.inside D s)
  price : ∀ s, (9 ≤ s.card → 5 ≤ readRank h s) ∧ (7 ≤ s.card → 4 ≤ readRank h s)
  init : First h D

namespace State
variable (f : State h a b D) {e : Change h} {d : I → F}
include f

theorem valid_at (count : finrank F (e.inside D s) + k = 6) (pay : r ≤ e.spent b s) :
    valid k s.card r = true := by
  have high := e.residual_price f.rows f.width f.form f.act f.ort s
  rw [f.dim,f.size] at high
  have big : finrank F (away (e.back b) s) + s.card = 16 + e.spent b s := by
    have z := e.budget b s
    change e.spent b s + finrank F ((readAt s).comp (e.back b)).range = _ at z
    have := ((readAt s).comp (e.back b)).finrank_range_add_finrank_ker.trans Weak.matrix_dim
    unfold away
    omega
  have := f.bound e s
  unfold valid
  apply decide_eq_true
  refine ⟨by omega,?_⟩
  unfold halfFee at high ⊢
  split_ifs at high ⊢ <;> omega

theorem paid (md : d ∈ D) (low : LowerStep e D s (hit s (e.f d)).card)
    (nz : ¬ onSet s (e.f d)) (pay : r ≤ e.spent b s) :
    fee s.card r (hit s (e.f d)).card ≤ readRank h (hit s (e.f d)) := by
  refine max_le ((Nat.log2_lt (grows.mpr nz).ne').mpr (patch_log f.act md low)) ?_
  split
  · rename_i late
    obtain ⟨a,b,c⟩ := late
    have eq : hit s (e.f d) = sᶜ := by
      apply eq_of_subset_of_card_le (fun _ m => mem_compl.mpr (has.mp m).1)
      rw [card_compl,f.size,a,c]
    rw [eq]
    exact last_fifteen f.form f.width.le f.rows.ge _ _ a (b.trans pay)
  split
  · exact (f.price _).1 (by assumption)
  split
  · exact (f.price _).2 (by assumption)
  split
  · rename_i start
    rw [card_eq_zero.mp start]
    exact f.init e d md (fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl))
  exact Nat.zero_le _

end State
end Full32
end

-- TableFullWalk
/-! Soundness of all six steps of the full-rectangle test. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

namespace Full32
open Change
variable {k q r u p v n : ℕ}

namespace State
variable (f : State h a b D) {e : Change h} {d : I → F}
include f

theorem update (md : d ∈ D) (low : LowerStep e D s (hit s (e.f d)).card)
    (nz : ¬ onSet s (e.f d)) (pay : r ≤ e.spent b s) (prev : History e D b s u p)
    (rank : finrank F (e.inside D (s ∪ hit s (e.f d))) + k = finrank F D) :
    adjust k s.card r u p (hit s (e.f d)).card ≤ e.spent b (s ∪ hit s (e.f d)) := by
  unfold adjust
  split
  · rename_i h
    obtain ⟨rfl,a⟩ := h
    exact prev.six f.act f.ort md a
  split
  · rename_i h
    obtain ⟨rfl,a,b,c⟩ := h
    exact prev.sixteen f.act f.ort f.form md b a f.size.le f.rows.ge (by omega)
  exact (Nat.add_le_add pay (f.paid md low nz pay)).trans (patch f.ort e md s)

theorem walk (k : ℕ) (e : Change h) (s : Finset I) (r u p n : ℕ)
    (count : finrank F (e.inside D s) + k = finrank F D) (pay : r ≤ e.spent b s)
    (prev : History e D b s u p) (need : Need e D s n)
    (m : LowerStep e D s ((u+1)/2))
    (ck : check k s.card r u p n = true) : False := by
  induction k generalizing e s r u p n with
  | zero =>
    have val := f.valid_at (count.trans f.dim) pay
    rw [check,val,Bool.not_true,Bool.false_or] at ck
    exact (of_decide_eq_true ck).not_ge (need.done count)
  | succ k ih =>
    obtain ⟨g,hg,d,md,nz,low⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have cnt : finrank F (g.inside D s) + (k+1) = finrank F D := by rwa [hg.inside]
    have amount : r ≤ g.spent b s := by rwa [hg.cost]
    let T := hit s (g.f d)
    have next : finrank F (g.inside D (s ∪ T)) + k = finrank F D := by
      have eq := increase md nz low
      unfold T
      omega
    have charge := f.update md low nz amount (prev.move hg) next
    have eq : (s ∪ T).card = s.card + T.card := card_union_of_disjoint (hit_disjoint _ _)
    have high := card_le_univ (s ∪ T)
    rw [f.size,eq] at high
    refine ih g (s ∪ T) _ T.card r (require k s.card T.card n)
      next charge (fun _ => ⟨s,d,md,low,rfl,rfl,amount⟩)
      (need.more hg low cnt subset_union_left) (residual md low) ?_
    rw [eq]
    exact next_step ck (f.valid_at (count.trans f.dim) pay) T.card
      (max_le (grows.mpr nz) (m _ hg _ md nz)) high

theorem impossible : False := by
  apply f.walk 6 (Change.start h) ∅ 0 0 0 0 _ (Nat.zero_le _)
    (fun m => by omega) (fun _ _ _ _ _ => Nat.zero_le _) (fun _ _ _ _ _ => Nat.zero_le _)
    (by rw [card_empty]; exact closed)
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  rw [bot,finrank_bot,zero_add,f.dim]

end State

end Full32
end

-- TableCheap
/-! A full rectangle on 32 positions has to admit an unusually cheap
first message. Include all positions bearing one of the hit labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board raised a b c H s)
include f

theorem at_full (d : finrank F H = 8) (m : s.card = 32) :
    finrank F (away b s) = 2 ∧ ¬ Full32.First (front a H s) (echoes b H s) := by
  have u := (rectangle H).trans (Nat.mul_le_mul_right _ f.width.le)
  have lim := Eighteen.area H
  have ht : height H = 4 := by omega
  have p := cost_rev (Rect.block_cost26 (H:=rev H) (by rw [dim_rev,d])
    (by unfold height; rw [rev_rev]; exact f.width.le))
  have pay := bill f.eq f.actual p
  rw [f.width,ht] at pay
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have rc : finrank F (away c s) = 0 := by
    have := (rectangle (away c s)).trans (Nat.mul_le_mul
      (show Costing.width (away c s) ≤ 0 by omega) (Eighteen.area _).2)
    omega
  have rb : finrank F (away b s) = 2 := by
    have bound := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
    rw [card_compl] at bound
    have := f.n
    simp only [Level.allows,raised] at bound
    omega
  refine ⟨rb,?_⟩
  intro init
  have run := f.run (t:=⟨32,6,16,0,fun _ _ => 0,fun _ _ => false⟩) p m
    (by rw [rb]; rfl) (by rw [rc]; decide) (by rw [ht,rc,m]; decide)
    (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ => Bool.false_ne_true)
  apply Full32.State.impossible (h:=front a H s) (a:=(readAt s).comp b)
    (b:=(readAt s).comp c) (D:=echoes b H s)
  refine ⟨f.form,f.width,d,run.len,run.rk,f.act,f.ort,run.bound,?_,init⟩
  intro S
  obtain ⟨l,eq,info⟩ := f.labels S
  simp only [Level.allows,raised] at info
  omega

theorem cheap_message (d : finrank F H = 8) (m : s.card = 32) :
    ∃ v ∈ echoes b H s, v ≠ 0 ∧ ∃ T : Finset s, onSet T v ∧ T.card ≤ 4 := by
  have k := (f.at_full d m).2
  unfold Full32.First at k
  push Not at k
  obtain ⟨e,v,mem,nz,r⟩ := k
  let U := Change.hit ∅ (e.f v)
  let T := univ.filter fun i : s => v i ≠ 0
  have sub : marks (front a H s) T ≤ marks (front a H s) U := by
    apply marks_le.mpr
    intro i hi
    obtain ⟨j,z,n⟩ := e.left v i (mem_filter.mp hi).2
    rw [show mark (front a H s) i = mark (front a H s) j from LinearMap.ext z]
    exact marked (Change.has.mpr ⟨notMem_empty _,n⟩)
  refine ⟨v,mem,nz,T,fun i u => of_not_not fun n => u (mem_filter.mpr ⟨mem_univ _,n⟩),?_⟩
  have l := Submodule.finrank_mono sub
  rw [marks_rank,marks_rank] at l
  change Change.readRank (front a H s) T ≤ Change.readRank (front a H s) U at l
  obtain ⟨k,eq,info⟩ := f.labels T
  change Change.readRank (front a H s) U < 3 at r
  simp only [Level.allows,raised] at info
  omega

end Board
end

-- TableLifted
/-! Lifting that message with the two dimensions off the list gives
a three-space on at most fourteen positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board raised a b c H s)
include f

theorem lifted (d : finrank F H = 8) (m : s.card = 32) :
    ∃ (K : Space) (U : Finset I), away b s ≤ K ∧ K ≤ (pack H).range ∧
      height K ≤ 2 ∧ finrank F K = 3 ∧ Fits b K U ∧ U.card ≤ 14 := by
  obtain ⟨v,hv,n,T,fit,len⟩ := f.cheap_message d m
  let U := Tᶜ.image Subtype.val
  let P := (pack H).range
  let K := P ⊓ away b U
  have inc : away b s ≤ K :=
    le_inf (packed_off f.eq f.fits) (off_le _ (by
      intro i mi
      obtain ⟨j,_,rfl⟩ := mem_image.mp mi
      exact j.property))
  have strict : away b s < K := by
    apply lt_of_le_of_ne inc
    intro eq
    obtain ⟨v,rfl⟩ := hv
    have k : pack H v ∈ K := by
      refine ⟨LinearMap.mem_range_self _ _,away_iff.mpr ?_⟩
      intro i mi
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mi
      exact fit _ (mem_compl.mp mj)
    exact n (LinearMap.mem_ker.mp (show pack H v ∈ away b s by rwa [eq]))
  have ht : height K ≤ 2 := by
    have dim := dims H
    rw [f.width] at dim
    have l : finrank F (orth H) ≤ 2 := by omega
    exact (height_mono (show K ≤ P from inf_le_left)).trans
      ((intoP_height (orth H)).trans l)
  have fits : Fits b K Uᶜ := fun x hx => off_fit b U x hx.2
  have size : Uᶜ.card ≤ 14 := by
    have := f.n
    rw [card_compl,card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe]
    omega
  have rank := f.data.2.1.layer _ _ fits (.inr ht)
  simp only [Level.allows,raised] at rank
  have := Submodule.finrank_lt_finrank_of_lt strict
  have := (f.at_full d m).1
  exact ⟨K,Uᶜ,inc,inf_le_left,ht,by omega,fits,size⟩

end Board
end

-- TableTight
/-! Three-dimensional tests with exactly twelve terms left.
No two distinct short words in such a test meet. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {x y z : H}

omit [Fintype I] in
theorem free (p : Planes a) (fit : Fits a H s) (low : s.card < 21) : NoRuling H := by
  rintro K sub ⟨v,P,n,d,h|h⟩
  · have m := (p v n).1 P d s (fun y => fit _ (sub (by rw [h]; exact ⟨y,rfl⟩)))
    omega
  have m := (p v n).2 P d s (fun y => fit _ (sub (by rw [h]; exact ⟨y,rfl⟩)))
  omega

theorem one_price (e : Exact a b c) {x : M} (nx : x ≠ 0) :
    4 ≤ Raise.rankOn c (supp a x) ∧ Raise.rankOn c (supp a x) ≤ (supp a x).card := by
  have low : 1 ≤ height (lineOf x) := by
    have h := (rectangle (lineOf x)).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
    rw [show finrank F (lineOf x) = 1 from finrank_span_singleton nx] at h
    omega
  have lim := (back e (fits a x)).2
  have cap := (rectangle (away c (supp a x))).trans
    (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have d := Raise.full_rank c (supp a x)
  have r := Raise.rank_rel c (supp a x)
  omega

structure Tight3 (a b c : M →ₗ[F] (I → F)) (H : Space) (s : Finset I) : Prop where
  eq : Exact a b c
  ind : IndependentPairs b c
  actual : IsSupport (a.domRestrict H) s
  wide : width H = 2
  high : height H = 3
  dim : finrank F H = 3
  nr : NoRuling H
  cap : leftOver s.card (height H) (finrank F (away b s)) (finrank F (away c s)) ≤ 12

namespace Tight3
variable (t : Tight3 a b c H s)
include t

theorem fit : Fits a H s := fun _ m => on_actual t.actual ⟨_,m⟩

theorem form : Formula H ((readAt s).comp (a.domRestrict H))
    ((readAt s).comp b) ((readAt s).comp c) := restricted_identity t.eq.cycle H s t.actual

theorem short (small : (supp a x.val).card ≤ 7) : xr x ≤ 1 := by
  have h := word_cost t.form x
  change 4*xr x ≤ wt _ _ at h
  rw [mass_wt,read_weight t.fit] at h
  change 4*xr x ≤ (supp a x.val).card at h
  omega

theorem apart (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (hx : xr x ≤ 1) (hy : xr y ≤ 1) :
    Disjoint (supp a x.val) (supp a y.val) := by
  apply disjoint_left.mpr
  intro i m l
  have z := no_mix t.form t.nr (mask_closed t.eq t.actual t.wide t.high t.cap) (t.ind.read s)
    nx ny ne hx hy
  have ip : i ∈ s := (t.actual i).mpr ⟨x,fun e =>
    one_ne_zero ((mem_filter.mp m).2.symm.trans e)⟩
  have q := congrFun z ⟨i,ip⟩
  change a x.val i * a y.val i = 0 at q
  rw [(mem_filter.mp m).2,(mem_filter.mp l).2,one_mul] at q
  exact one_ne_zero q

theorem points :
    ∃ (x y z : H), x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      xr x ≤ 1 ∧ xr y ≤ 1 ∧ xr z ≤ 1 ∧
      s = supp a x.val ∪ supp a y.val ∪ supp a z.val := by
  obtain ⟨u,f,g,rep,size⟩ := actual_terms t.eq t.actual t.wide
  have := t.cap
  have := t.high
  have := t.dim
  obtain ⟨J,inst,v,S,cs,_,hit⟩ := flat_blocks rep t.nr (by rw [Fintype.card_coe]; omega) (by omega)
  have low (j : J) : xr (v j) ≤ 1 := by
    have sub : ones (surviving a H s u) Finset.univ (v j) ⊆ S j := by
      intro i m
      apply (hit j i).mpr
      rw [(Finset.mem_filter.mp m).2]
      exact one_ne_zero
    have := (word_cost rep (v j)).trans ((Finset.card_le_card sub).trans_eq (cs j))
    omega
  have count : (univ : Finset J).card = 3 := by
    rw [card_univ,← finrank_eq_card_basis v,t.dim]
  obtain ⟨i,j,k,ij,ik,jk,all⟩ := card_eq_three.mp count
  exact ⟨_,_,_,v.ne_zero i,v.ne_zero j,v.ne_zero k,
    fun m => ij (v.injective m),fun m => ik (v.injective m),fun m => jk (v.injective m),
    low i,low j,low k,Raise.basis_cover v t.actual all⟩

end Tight3
end

-- TableTiny
/-! Thirteen is impossible. At fourteen and fifteen, equality holds
in the twelve-term bound and every pair incurs zero excess rank. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {e : Exact a b c}

namespace Board
variable (f : Board raised a b c H s)
include f

theorem at_three (d : finrank F H = 3) (m : s.card ≤ 15) (ind : IndependentPairs b c) :
    Tight3 a b c H s ∧ 14 ≤ s.card ∧ s.card = 12 + charge b H s := by
  have lo := f.data.1.layer _ _ f.fits (.inl f.width.le)
  rw [d] at lo
  simp only [raised,Level.allows] at lo
  obtain ⟨lb,lc⟩ := neighbour_caps f.eq f.fits
  rw [f.width] at lb
  have hh : 2 ≤ height H := by
    by_contra! small
    have := (f.data.1.thin f.fits (.inr (by omega))).2.1 d.ge
    omega
  have hi := (Eighteen.area H).2
  have n := f.n
  have cap {g : M →ₗ[F] (I → F)} (r : Data raised g)
      (w : Costing.width (away g s) ≤ 2 ∨ height (away g s) ≤ 2) :
      finrank F (away g s) + s.card ≤ 20 := by
    have p := r.layer _ _ (off_fit g s) w
    rw [card_compl] at p
    simp only [Level.allows,raised] at p
    omega
  have b' := cap f.data.2.1 (.inr (by omega))
  have bill₃ := bill f.eq f.actual (unrestricted H)
  rw [d,show squareFee 3 = 12 by rfl,f.width] at bill₃
  have ht : height H = 3 := by
    have c' := cap f.data.2.2 (.inl (by omega))
    have bill₄ := bill f.eq f.actual (cost_rev (flat (rev H)))
    rw [f.width] at bill₄
    change 4 * height H + _ + _ ≤ _ at bill₄
    omega
  have c' := (rectangle (away c s)).trans
    (Nat.mul_le_mul (show Costing.width (away c s) ≤ 1 by omega) (Eighteen.area _).2)
  have z : finrank F (away b s) ≤ 6 := by
    have p := f.data.2.1.layer _ _ (off_fit b s) (.inr (by omega))
    rw [card_compl] at p
    simp only [Level.allows,raised] at p
    omega
  have cost := exact_charge f.eq f.fits
  rw [f.width] at cost
  refine ⟨⟨f.eq,ind,f.actual,f.width,ht,d,free f.data.1.plane f.fits (by omega),?_⟩,
    by omega,by omega⟩
  unfold leftOver
  omega

end Board

theorem tiny (e : Exact a b c) (n : Fintype.card I ≤ 42) (all : All raised a b c)
    (ind : IndependentPairs b c) (fit : Fits a H s) (w : width H ≤ 2)
    (d : finrank F H = 3) (m : s.card ≤ 15) :
    ∃ p, p ⊆ s ∧ Tight3 a b c H p ∧ 14 ≤ p.card ∧ p.card = 12 + charge b H p := by
  obtain ⟨p,sup,sub⟩ := trim fit
  have full : width H = 2 := by
    by_contra! miss
    have := (all.1.thin fit (.inl (by omega))).2.1 d.ge
    omega
  have f : Board raised a b c H p := ⟨e,n,all,full,sup⟩
  exact ⟨p,sub,f.at_three d ((card_le_card sub).trans m) ind⟩
end

-- TablePairCost
/-! A pair of disjoint words occupies at most the complement of the
bound for width two at the remaining dimension. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {x y z : H}
namespace Tight3
variable (t : Tight3 a b c H s)
include t

theorem union_cost (n : Fintype.card I ≤ 42) (p : Data ξ c)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (hx : xr x ≤ 1) (hy : xr y ≤ 1) :
    ∃ d l, 16 ≤ d + Raise.rankOn c (supp a x.val) + Raise.rankOn c (supp a y.val) ∧
      ξ.allows d l ∧ (supp a x.val).card + (supp a y.val).card + l ≤ 42 := by
  let S := supp a x.val ∪ supp a y.val
  have w := Raise.two_out t.eq t.nr nx ny ne
  have use := p.layer _ _ (off_fit c S) (.inl w)
  have high := Raise.full_rank c S
  have lim := Raise.rank_union t.ind (supp a x.val) (supp a y.val)
  change Raise.rankOn c S + _ ≤ _ at lim
  refine ⟨_,_,by omega,use,?_⟩
  rw [← card_union_of_disjoint (t.apart nx ny ne hx hy)]
  change S.card + Sᶜ.card ≤ _
  rw [card_compl]
  have := card_le_univ S
  omega

theorem sizes (n : Fintype.card I ≤ 42) (p : Data ξ c) :
    ∃ (x y z : H), x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      xr x ≤ 1 ∧ xr y ≤ 1 ∧ xr z ≤ 1 ∧
      (supp a x.val).card + (supp a y.val).card + (supp a z.val).card = s.card ∧
      charge b H s + (Raise.rankOn c (supp a x.val) + Raise.rankOn c (supp a y.val) +
         Raise.rankOn c (supp a z.val)) ≤ s.card ∧
      ∀ (x y : H), x ≠ 0 → y ≠ 0 → x ≠ y → xr x ≤ 1 → xr y ≤ 1 →
        ∃ d l, 16 ≤ d + Raise.rankOn c (supp a x.val) + Raise.rankOn c (supp a y.val) ∧
          ξ.allows d l ∧ (supp a x.val).card + (supp a y.val).card + l ≤ 42 := by
  obtain ⟨x,y,z,nx,ny,nz,xy,xz,yz,u,v,w,eq⟩ := t.points
  have i := t.apart nx ny xy u v
  have j := t.apart nx nz xz u w
  have k := t.apart ny nz yz v w
  have size : (supp a x.val).card + (supp a y.val).card + (supp a z.val).card = s.card := by
    rw [eq,card_union_of_disjoint (disjoint_union_left.mpr ⟨j,k⟩),card_union_of_disjoint i]
  have l := Raise.tally_bill t.eq t.ind t.nr nx ny xy u v z eq.le
  exact ⟨x,y,z,nx,ny,nz,xy,xz,yz,u,v,w,size,by omega,fun _ _ => t.union_cost n p⟩

theorem tight_pair (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) (hx : xr x ≤ 1) (hy : xr y ≤ 1)
    (rx : Raise.rankOn c (supp a x.val) = 4)
    (ry : Raise.rankOn c (supp a y.val) = 4) :
    let T := supp a x.val ∪ supp a y.val
    width (away c T) ≤ 2 ∧ finrank F (away c T) = 8 ∧
      T.card = (supp a x.val).card + (supp a y.val).card := by
  intro T
  have w := Raise.two_out t.eq t.nr nx ny ne
  have hi := (rectangle (away c T)).trans (Nat.mul_le_mul w (Eighteen.area _).2)
  have sum := Raise.full_rank c T
  have rank := Raise.rank_union t.ind (supp a x.val) (supp a y.val)
  rw [rx,ry] at rank
  change Raise.rankOn c T + _ ≤ 4+4 at rank
  exact ⟨w,by omega,card_union_of_disjoint (t.apart nx ny ne hx hy)⟩

end Tight3
end

-- TablePickPair
/-! In a split three-space on fourteen, the two largest words have
union ten. At fifteen some pair uses ten or more positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {x y z : H}
namespace Tight3
variable (t : Tight3 a b c H s)
include t

theorem pick_pair (n : Fintype.card I ≤ 42) (p : Data raised c)
    (m : 14 ≤ s.card) (pay : s.card = 12 + charge b H s) :
    ∃ x y : M, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ (supp a x).card ≤ 6 ∧ (supp a y).card ≤ 6 ∧
      let T := supp a x ∪ supp a y
      T.card = 10 ∧ width (away c T) ≤ 2 ∧ finrank F (away c T) = 8 := by
  obtain ⟨x,y,z,nx,ny,nz,xy,xz,yz,u,v,w,len,lim,pc⟩ := t.sizes n p
  have a₁ : x.val ≠ 0 := fun h => nx (Subtype.ext h)
  have a₂ : y.val ≠ 0 := fun h => ny (Subtype.ext h)
  have a₃ : z.val ≠ 0 := fun h => nz (Subtype.ext h)
  obtain ⟨bx,lx⟩ := one_price t.eq a₁
  obtain ⟨by',ly⟩ := one_price t.eq a₂
  obtain ⟨bz,lz⟩ := one_price t.eq a₃
  obtain ⟨d₁,t₁,e₁,c₁,k₁⟩ := pc _ _ nx ny xy u v
  obtain ⟨d₂,t₂,e₂,c₂,k₂⟩ := pc _ _ nx nz xz u w
  obtain ⟨d₃,t₃,e₃,c₃,k₃⟩ := pc _ _ ny nz yz v w
  have r₁ : Raise.rankOn c (supp a x.val) = 4 := by omega
  have r₂ : Raise.rankOn c (supp a y.val) = 4 := by omega
  have r₃ : Raise.rankOn c (supp a z.val) = 4 := by omega
  have f₁ : 32 ≤ t₁ := c₁.2.2.2.2.2.2.2.2 (by omega)
  have f₂ : 32 ≤ t₂ := c₂.2.2.2.2.2.2.2.2 (by omega)
  have f₃ : 32 ≤ t₃ := c₃.2.2.2.2.2.2.2.2 (by omega)
  have e : (supp a x.val).card + (supp a y.val).card = 10 ∨
      (supp a x.val).card + (supp a z.val).card = 10 ∨
      (supp a y.val).card + (supp a z.val).card = 10 := by omega
  rcases e with h|h|h
  · obtain ⟨a,b,c⟩ := t.tight_pair nx ny xy u v r₁ r₂
    exact ⟨_,_,a₁,a₂,fun e => xy (Subtype.ext e),by omega,by omega,c.trans h,a,b⟩
  · obtain ⟨a,b,c⟩ := t.tight_pair nx nz xz u w r₁ r₃
    exact ⟨_,_,a₁,a₃,fun e => xz (Subtype.ext e),by omega,by omega,c.trans h,a,b⟩
  obtain ⟨a,b,c⟩ := t.tight_pair ny nz yz v w r₂ r₃
  exact ⟨_,_,a₂,a₃,fun e => yz (Subtype.ext e),by omega,by omega,c.trans h,a,b⟩

end Tight3
end

-- TableThird
/-! Two prescribed short words leave a third short word disjoint
from both. At weight four all irrelevant evaluations vanish there. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {x y z : H}
namespace Tight3
variable (t : Tight3 a b c H s)
include t

theorem third {X Y : M} (len : s.card ≤ 14)
    (mx : X ∈ H) (my : Y ∈ H) (nx : X ≠ 0) (ny : Y ≠ 0)
    (sx : (supp a X).card ≤ 6) (sy : (supp a Y).card ≤ 6)
    (sum : (supp a X ∪ supp a Y).card = 10) :
    ∃ Z ∈ H, Z ≠ 0 ∧ (supp a Z).card = 4 ∧ Disjoint (supp a Z) (supp a X ∪ supp a Y) := by
  obtain ⟨x,y,z,nx',ny',nz',xy,xz,yz,u,v,w,_⟩ := t.points
  let X' : H := ⟨X,mx⟩
  let Y' : H := ⟨Y,my⟩
  obtain ⟨Z,nZ,r,zx,zy⟩ : ∃ Z : H, Z ≠ 0 ∧ xr Z ≤ 1 ∧ Z ≠ X' ∧ Z ≠ Y' := by
    by_contra! bad
    have l := bad x nx' u
    have m := bad y ny' v
    have n := bad z nz' w
    grind
  have d₁ := t.apart nZ (show X' ≠ 0 from fun h => nx (congrArg Subtype.val h)) zx r
    (t.short (show (supp a X').card ≤ 7 from sx.trans (by decide)))
  have d₂ := t.apart nZ (show Y' ≠ 0 from fun h => ny (congrArg Subtype.val h)) zy r
    (t.short (show (supp a Y').card ≤ 7 from sy.trans (by decide)))
  have d : Disjoint (supp a Z.val) (supp a X ∪ supp a Y) := disjoint_union_right.mpr ⟨d₁,d₂⟩
  have sub (x : H) : supp a x.val ⊆ s := fun i m => (t.actual i).mpr ⟨x,fun z =>
    one_ne_zero ((mem_filter.mp m).2.symm.trans z)⟩
  have size := card_le_card (union_subset (sub Z) (union_subset (sub X') (sub Y')))
  change (supp a Z.val ∪ (supp a X ∪ supp a Y)).card ≤ _ at size
  rw [card_union_of_disjoint d,sum] at size
  have n : Z.val ≠ 0 := fun h => nZ (Subtype.ext h)
  have k := one_price t.eq n
  exact ⟨Z,Z.property,n,by omega,d⟩

end Tight3

theorem four_silent (e : Exact a b c) {X B : M} (nz : X ≠ 0)
    (small : (supp a X).card = 4)
    (kill : ∀ C, trABC B C X = 0) : ∀ i ∈ supp a X, b B i = 0 := by
  have r := (one_price e nz).1
  have l := Raise.rank_rel c (supp a X)
  have bot : Raise.Rel c (supp a X) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have z := Raise.local_rel e X B kill
  rw [bot] at z
  exact fun i m => congrFun (show readAt (supp a X) (b B) = 0 from z) ⟨i,m⟩
end

-- TableNoPair
/-! A full rectangle with two short complementary directions cannot
exist on 32 positions. Transpose the lifted three-space for splitting. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ : Level} {x y z : H}

theorem no_pair10 (e : Exact a b c) (n : Fintype.card I ≤ 42) (all : All raised a b c)
    (ind : IndependentPairs b c) {X Y : M}
    (nx : X ≠ 0) (ny : Y ≠ 0) (sx : (supp a X).card ≤ 6) (sy : (supp a Y).card ≤ 6)
    (size : s.card = 10) (id : s = supp a X ∪ supp a Y)
    (w : width (away c s) ≤ 2) (d : finrank F (away c s) = 8) : False := by
  let H := away c s
  have hi : width H = 2 := by
    have k := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    change width H ≤ 2 at w
    change finrank F H = 8 at d
    omega
  obtain ⟨p,sup,sub⟩ := trim (off_fit c s)
  have live : Fits c H p := fun _ m => on_actual sup ⟨_,m⟩
  have m : p.card = 32 := by
    have lo := all.2.2.layer _ _ live (.inl w)
    have lim := card_le_card sub
    rw [card_compl] at lim
    change finrank F H = 8 at d
    simp only [Level.allows,raised] at lo
    omega
  have eq : p = sᶜ := eq_of_subset_of_card_le sub (by rw [card_compl]; omega)
  have f : Board raised c a b H p := ⟨e.cycle.cycle,n,all.cycle.cycle,hi,sup⟩
  obtain ⟨K,U,inc,cut,ht,dim,fit,q⟩ := f.lifted d m
  have fitsK {z : M} (sz : supp a z ⊆ s) : transpose4 z ∈ rev K := by
    apply rev_mem
    apply inc
    apply away_iff.mpr
    intro i mi
    rw [eq] at mi
    exact miss (fun g => mem_compl.mp mi (sz g))
  have mx : transpose4 X ∈ rev K := fitsK (by rw [id]; exact subset_union_left)
  have my : transpose4 Y ∈ rev K := fitsK (by rw [id]; exact subset_union_right)
  obtain ⟨t,subT,split,_,_⟩ := tiny e.reverse.cycle.cycle n all.reverse.cycle.cycle ind.flip
    (fits_flip fit) ht (by rw [dim_rev,dim]) (by omega)
  have nz {z : M} (h : z ≠ 0) : transpose4 z ≠ 0 := fun v => h (congrArg transpose4 v)
  obtain ⟨Z,kz,nZ,small,dis⟩ := split.third ((card_le_card subT).trans q)
    mx my (nz nx) (nz ny) sx sy (id ▸ size)
  obtain ⟨z,hz,rfl⟩ := kz
  change (supp a z).card = 4 at small
  change Disjoint (supp a z) (supp a X ∪ supp a Y) at dis
  rw [← id] at dis
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (supp a z).card by omega)
  have ip : i ∈ p := eq.symm ▸ mem_compl.mpr (disjoint_left.mp dis mi)
  obtain ⟨C,hC⟩ := (sup i).mp ip
  apply hC
  apply four_silent e.reverse.cycle.cycle nZ small _ i mi (B:=transpose4 C.val)
  intro B
  rw [trace_reverse]
  obtain ⟨v,hv⟩ := cut hz
  exact hv ▸ vanish H C v (transpose4 B)

theorem no_tiny (e : Exact a b c) (n : Fintype.card I ≤ 42) (all : All raised a b c)
    (ind : IndependentPairs b c) (fit : Fits a H s) (w : width H ≤ 2)
    (d : finrank F H = 3) : 16 ≤ s.card := by
  by_contra! m
  obtain ⟨p,_,t,l,q⟩ := tiny e n all ind fit w d (by omega)
  obtain ⟨X,Y,nx,ny,_,x,y,size,u,v⟩ := t.pick_pair n all.2.2 l q
  exact no_pair10 e n all ind nx ny x y size rfl u v
end

-- TableAcross
/-! Transfer any new row of the table to every orientation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {D : Submodule F (I → F)} {i j : I}

variable {ξ ψ : Level} {k m : ℕ}

structure Across (ξ : Level) (a b c : M →ₗ[F] (I → F)) : Prop where
  eq : Exact a b c
  n : Fintype.card I ≤ 42
  data : All ξ a b c
  ab : IndependentPairs a b
  bc : IndependentPairs b c
  ca : IndependentPairs c a

namespace Across
variable (e : Across ξ a b c)
include e

theorem cycle : Across ξ b c a := ⟨e.eq.cycle,e.n,e.data.cycle,e.bc,e.ca,e.ab⟩

theorem reverse : Across ξ (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) :=
  ⟨e.eq.reverse,e.n,e.data.reverse,e.bc.flip,e.ab.flip,e.ca.flip⟩

theorem board (sup : IsSupport (a.domRestrict H) s) (w : width H = 2) :
    Board ξ a b c H s := ⟨e.eq,e.n,e.data,w,sup⟩

omit e in
def Row (I : Type) [Fintype I] (ξ : Level) (k m : ℕ) : Prop :=
  ∀ ⦃a b c : M →ₗ[F] (I → F)⦄, Across ξ a b c → ∀ ⦃H : Space⦄ ⦃s : Finset I⦄,
    Fits a H s → width H ≤ 2 → finrank F H = k → m ≤ s.card

theorem row (step : Row I ξ k m) (fit : Fits a H s) (small : width H ≤ 2 ∨ height H ≤ 2)
    (d : k ≤ finrank F H) : m ≤ s.card := by
  obtain ⟨L,l,g⟩ := take_dim _ d
  have fit' : Fits a L s := fun _ p => fit _ (l p)
  rcases small with u|v
  · exact step e fit' ((width_mono l).trans u) g
  exact step e.reverse.cycle.cycle (fits_flip fit') ((height_mono l).trans v)
    ((dim_rev L).trans g)

theorem push_data (step : Row I ξ k m) (advance : ∀ d l, ξ.allows d l →
    (k ≤ d → m ≤ l) → ψ.allows d l) : Data ψ a :=
  ⟨e.data.1.plane,e.data.1.full,fun _ _ fit sm =>
    advance _ _ (e.data.1.layer _ _ fit sm) (e.row step fit sm)⟩

theorem push (step : Row I ξ k m) (advance : ∀ d l, ξ.allows d l →
    (k ≤ d → m ≤ l) → ψ.allows d l) : Across ψ a b c :=
  ⟨e.eq,e.n,⟨e.push_data step advance,e.cycle.push_data step advance,
    e.cycle.cycle.push_data step advance⟩,e.ab,e.bc,e.ca⟩

theorem setup (fit : Fits a H s) (w : width H ≤ 2)
    (d : 3 ≤ finrank F H) (short : 5 ≤ finrank F H ∨ s.card < 25) :
    ∃ p, p ⊆ s ∧ Board ξ a b c H p := by
  obtain ⟨p,hp,sub⟩ := trim fit
  refine ⟨p,sub,e.board hp ?_⟩
  by_contra! bad
  have h := e.data.1.thin fit (.inl (by omega))
  omega

end Across
end

end Audit43.Binary.Eight.Early.TableProof
end
