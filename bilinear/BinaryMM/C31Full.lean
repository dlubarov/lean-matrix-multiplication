import BinaryMM.C30RaisingPlanes

/-!
# 31. The full ruling bound
-/

set_option autoImplicit false

-- NarrowSquare
/-! Consequences for six and seven dimensions. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.NarrowGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

theorem square20 (H : Space) (d : finrank F H = 6) (w : width H = 3) (ht : height H = 3) :
    Cost H 20 := by
  have o := FrobeniusRows.eight_extra H ht.le (by omega)
  rwa [w] at o

theorem wide24 (H : Space) (d : finrank F H = 7) (w : width H = 4) (ht : height H = 3) :
    Cost H 24 := by
  have o := FrobeniusRows.eight_extra H ht.le (by omega)
  rwa [w] at o

theorem square19 (H : Space) (d : finrank F H = 6) (w : width H = 3) (ht : height H = 3) :
    Cost H 19 := weak (square20 H d w ht) (by decide)

theorem wide23 (H : Space) (d : finrank F H = 7) (w : width H = 4) (ht : height H = 3) :
    Cost H 23 := weak (wide24 H d w ht) (by decide)

end Audit43.Binary.Eight.Early.NarrowGrowth
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FullSupport
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Boundary Finset SquareGrowth

-- FullPivot
/-! Adding a short residual word forces an opposite ruling
supported on the original positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S : Finset I}
  {u : V} {P : Submodule F V}

private theorem extra {H : Space} (d : finrank F H = 7)
    (w : width H = 4) (ht : height H ≤ 3) : Cost H 23 := by
  by_cases h : height H = 3
  · exact NarrowGrowth.wide23 H d w h
  have r := rectangle H
  rw [w] at r
  exact weak (growth_three H (by omega) (by omega)) (by omega)

omit [Fintype I] in
private theorem hit {r : V →ₗ[F] (I → F)} {T : Finset I} {i : I} (m : i ∈ T)
    {y : V} (hy : r y i ≠ 0) : 0 < finrank F ((readAt T).comp r).range := by
  by_contra! bad
  have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bad)
  have z := LinearMap.mem_range_self ((readAt T).comp r) y
  rw [eq] at z
  exact hy (congrFun (show ((readAt T).comp r) y = 0 from z) ⟨i,m⟩)

theorem force_opposite (e : Exact a b c) (hu : u ≠ 0) (n : Fintype.card I ≤ 42)
    (cs : S.card = 22) (loc : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (off : away c S ≤ (rowAction u).ker) (zc : finrank F (away c S) = 6)
    (x : (rowAction u).ker) (nz : project c (rowAction u).ker S x ≠ 0)
    (t : Finset S) (ct : t.card ≤ 3) (fit : onSet t (project c (rowAction u).ker S x)) :
    ∃ v : V, v ≠ 0 ∧ ∀ y : V, ∀ i ∉ S, a (imageRuling v y) i = 0 := by
  let T : Finset I := Sᶜ ∪ t.image Subtype.val
  let H := (rowAction u).ker ⊓ away c Tᶜ
  have cap : T.card ≤ 23 := by
    have h := card_union_le Sᶜ (t.image Subtype.val)
    rw [card_compl,card_image_of_injective _ Subtype.val_injective] at h
    unfold T
    omega
  have le : away c S ≤ H := by
    refine le_inf off (in_short ?_)
    intro z hz i m
    exact off_fit c S _ hz i fun p => m (mem_union_left _ p)
  have hx : x.val ∈ H := by
    refine ⟨x.property,LinearMap.mem_ker.mpr ?_⟩
    funext i
    have m := mem_compl.mp i.property
    have si : i.val ∈ S := of_not_not fun q => m (mem_union_left _ (mem_compl.mpr q))
    exact fit ⟨i.val,si⟩ fun q => m (mem_union_right _ (mem_image.mpr ⟨_,q,rfl⟩))
  have big := Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge le
    (fun sub => nz (LinearMap.mem_ker.mp (sub hx))))
  have ht := into_three hu (show H ≤ (rowAction u).ker from inf_le_left)
  obtain ⟨W,actual,sub⟩ := trim (show Fits c H T from fun z hz => inside_fit c T z hz.2)
  have upper := (card_le_card sub).trans cap
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  have wi : i.val ∈ W := (actual i).mpr ⟨⟨_,hx⟩,hi⟩
  obtain ⟨y,hy⟩ := (loc i).mp i.property
  have pos : 0 < finrank F ((readAt W).comp (b.comp (ruling u))).range :=
    hit (r:=b.comp (ruling u)) wi (y:=y.val) hy
  have charge := pays e (Weak.all_seven sq22 H (by omega) ht) actual
    (imageRuling 0) (ruling u)
    (fun z v w => common_kills _ v w z.val (by ext; simp [mv]))
    (fun z v w => Audit43.kills v u w ⟨z.val,z.property.1⟩)
  have narrow : width H < 4 := by
    have wh := (Eighteen.area H).1
    by_contra! bad
    have charge' := pays e (extra (H:=H) (by omega) (by omega) ht) actual
      (imageRuling 0) (ruling u)
      (fun z v w => common_kills _ v w z.val (by ext; simp [mv]))
      (fun z v w => Audit43.kills v u w ⟨z.val,z.property.1⟩)
    omega
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=orth H) (by
    intro bad
    have := dims H
    rw [bad,finrank_bot] at this
    omega)
  have charge' := pays e (Weak.all_seven sq22 H (by omega) ht) actual
    (imageRuling v) (ruling u)
    (fun z y w => common_kills _ y w z.val (mem_orth.mp hv _ z.property))
    (fun z y w => Audit43.kills y u w ⟨z.val,z.property.1⟩)
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨v,nv,fun y i mi => ?_⟩
  by_contra bad
  have wi : i ∈ W := eq.symm ▸ (show i ∈ T from mem_union_left _ (mem_compl.mpr mi))
  have := hit (r:=a.comp (imageRuling v)) wi (y:=y) bad
  omega
end

-- FullTwentyThree
/-! Full binary rulings in length at most forty-two require twenty-three
positions, in either orientation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S : Finset I}
  {u : V} {P : Submodule F V}

theorem row23 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) : Lower (b.comp (ruling u)) 4 23 := by
  intro P p T t
  let h := (b.comp (ruling u)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (t x i f)
  apply le_trans _ (card_le_card sub)
  by_contra! bad
  have lo := (full_rulings e n u hu).1 P p S (fun x => on_actual s x)
  have cs : S.card = 22 := by omega
  have near := ruling_neighbours e hu (P:=P) (by rw [p]; decide) s
  have bd := near.small_dim
  rw [p] at bd
  have ga : finrank F (away a S) ≤ 0 := by omega
  have zc : finrank F (away c S) = 6 := by
    have := near.budget
    by_contra ne
    have high := Weak.all_seven sq22 (away c S) (by omega) near.large_height
    have pay := Weak.basic_cost e high (off_fit c S)
    rw [card_compl] at pay
    omega
  let r := planeCode (b.comp (ruling u)) P S
  have act : Active r := fun i => (s i).mp i.property
  have lim : ∀ i, (group r i).card ≤ 4 :=
    small_groups _ (Advance.lower18 e n u hu) cs s p
  obtain ⟨eq,dim,cap,_⟩ := split22 e cs s ga zc
  have d := dim
  rw [eq] at d
  apply packed22 act lim ((Fintype.card_coe _).trans cs) d cap
  rw [← eq]
  rintro _ ⟨x,rfl⟩ nz t fit
  by_contra! short
  obtain ⟨v,nv,ga⟩ := force_opposite e hu n cs s near.killed zc x nz t (by omega) fit
  exact no_opposite e hu nv ga s eq dim cap lim

theorem full23 (e : Exact a b c) (n : Fintype.card I ≤ 42) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 4 23 ∧ Lower (b.comp (imageRuling u)) 4 23 := by
  rw [← flip_row]
  exact ⟨row23 e n hu,row23 e.reverse n hu⟩
end

end Audit43.Binary.Eight.Early.FullSupport
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Block WideGrowth

-- EqDetect
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

/-- At equality, each position on the full-height side gives a simple row
evaluation. Removing the position preserves full height only if the opposite
code supplies a unit there. -/
theorem guarded (e : Exact a b c) (act : ∀ i, ∃ x, c x i ≠ 0)
    (s : IsSupport (a.domRestrict H) S) (h : height H = 4)
    (bd : S.card + 4 * width H + finrank F (away b S) ≤ 32)
    (i : I) (mi : i ∈ S) : TwentyOne.Weak (evaluate (rev H)).range (flippedList a H) i := by
  have f : Fits a H S := fun x hx => on_actual s ⟨x,hx⟩
  let l := (LinearMap.proj i).comp (a.domRestrict H)
  let K := l.ker.map H.subtype
  have sub : K ≤ H := H.map_subtype_le _
  apply height_drop sub _ (fun z eq => ⟨z,eq,rfl⟩)
  by_contra! high
  have d : Cost K 16 := cost_rev (weak (flat _) (by
    change 16 ≤ 4 * height K
    omega))
  have fit : Fits a K (S.erase i) := by
    rintro _ ⟨x,m,rfl⟩ j nj
    by_cases t : j = i
    · subst j; exact LinearMap.mem_ker.mp m
    exact f x.val x.property j (fun z => nj (mem_erase.mpr ⟨t,z⟩))
  have z := (containing_cost e d fit).1
  rw [card_erase_of_mem mi] at z
  have up := grow_off b (erase_subset i S)
  rw [card_erase_of_mem mi] at up
  have w := width_mono sub
  have r := card_pos.mpr (show S.Nonempty from ⟨i,mi⟩)
  have eq := Submodule.eq_of_le_of_finrank_le (orth_anti sub) (by
    have := dims H
    have := dims K
    omega)
  have lt : away b S < away b (S.erase i) := by
    refine lt_of_le_of_ne (off_le _ (erase_subset i S)) ?_
    intro h
    rw [← h] at z
    omega
  obtain ⟨y,my,ny⟩ := exists_mem_notMem_of_lt lt
  obtain ⟨t,et⟩ := packed_off e fit my
  let u (j : Fin 4) : orth H := ⟨(t j).val,eq.ge (t j).property⟩
  have ey : pack H u = y := et
  have yi : b y i ≠ 0 := by
    intro p
    apply ny
    refine away_iff.mpr (fun j mj => ?_)
    by_cases t : j = i
    · rwa [t]
    exact away_iff.mp my _ (mem_erase.mpr ⟨t,mj⟩)
  obtain ⟨x,nx⟩ := (s i).mp mi
  obtain ⟨z,nz⟩ := act i
  have bad := Costing.vanish H x u z
  rw [ey,e.cycle,tri,sum_eq_single_of_mem i (mem_univ _)] at bad
  · exact mul_ne_zero (mul_ne_zero yi nz) nx bad
  intro j _ ji
  by_cases m : j ∈ S
  · rw [away_iff.mp my _ (mem_erase.mpr ⟨ji,m⟩),zero_mul,zero_mul]
  rw [f _ x.property j m,mul_zero]

omit [Fintype I] in
theorem same_image {G : Space} {x y : G} {v w : V} {g : G →ₗ[F] (I → F)}
    {i : I} (weak : TwentyOne.Weak (evaluate G).range g i)
    (tx : Thin (evaluate G).range x v) (ty : Thin (evaluate G).range y w)
    (hx : g x i ≠ 0) (hy : g y i ≠ 0) : v = w := by
  obtain ⟨d,m,n,z⟩ := weak
  have e := (binary_scalar _).resolve_left hx
  have f := (binary_scalar _).resolve_left hy
  have eq : d x = d y := sub_eq_zero.mp (by rw [← map_sub]; apply z; simp [e,f])
  have live : d x ≠ 0 := by
    intro l
    apply n
    apply LinearMap.ext
    intro r
    rcases binary_scalar (g r i) with a|a
    · exact z r a
    have q := z (r-x) (by simp [e,a])
    rwa [map_sub,l,sub_zero] at q
  have ex := (on_line (tx d m)).resolve_left live
  have ey := (on_line (ty d m)).resolve_left (eq ▸ live)
  exact ex.symm.trans (eq.trans ey)
end

-- EqTag
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem row_bucket_of_weak (e : Exact a b c)
    (weak : ∀ i ∈ S, TwentyOne.Weak (evaluate (rev H)).range (flippedList a H) i)
    (s : IsSupport (a.domRestrict H) S) (h : height H = 4) (w : width H = 2)
    (d : finrank F H = 4) :
    ∃ (u : V), u ≠ 0 ∧ ∃ P : Submodule F V, 2 ≤ finrank F P ∧ ∃ T ⊆ S,
      (∀ x : P, onSet T (a (ruling u x.val))) ∧
      4 ≤ finrank F P + finrank F ↥(H ⊓ part a (S \ T)) ∧
      H ≤ P.map (ruling u) ⊔ (H ⊓ part a (S \ T)) := by
  let g := flippedList a H
  have det : Detects g (S.filter (TwentyOne.Weak (evaluate (rev H)).range g)) := by
    intro x miss
    apply (turn H).injective
    rw [map_zero]
    apply Subtype.ext
    apply inject_left e (u:=unit 0) (by intro k; exact one_ne_zero (show (1:F) = 0 by
      simpa [unit] using congrFun k 0)) (s:=univ.filter (fun i => ∃ y, b (ruling (unit 0) y) i ≠ 0))
      (fun i => by simp)
    funext i
    change g x i = a 0 i
    rw [map_zero,Pi.zero_apply]
    by_cases m : i.val ∈ S
    · exact miss _ (mem_filter.mpr ⟨m,weak _ m⟩)
    exact on_actual s (turn H x) _ m
  have dim : finrank F (evaluate (rev H)).range = finrank F (rev H) :=
    h.trans ((dim_rev H).trans d).symm
  obtain ⟨J,inst,v,u,thin⟩ := weak_basis dim det
  have tag (j : J) : rowBits (v j) ≠ 0 ∧ u j ≠ 0 ∧
      (turn H (v j)).val = ruling (u j) (rowBits (v j)) := by
    obtain ⟨z,t,k⟩ := outer_bits (v.ne_zero j) (thin j)
    refine ⟨z,t,?_⟩
    change transpose4 (v j).val = _
    rw [k]
    ext r s
    exact mul_comm _ _
  have seen (j : J) : u j ∈ Out (rev H) := by
    obtain ⟨r,n,eq⟩ := outer_bits (v.ne_zero j) (thin j)
    obtain ⟨k,hk⟩ := Function.ne_iff.mp r
    have t : rowBits (v j) k = 1 := (binary_scalar _).resolve_left hk
    have z := values (rev H) (v j) (unit k)
    rw [eq,mv_simple] at z
    simpa [dot,unit,t] using z
  have rep : ∃ j k, j ≠ k ∧ u j = u k := by
    obtain ⟨instX,m⟩ := binary_size (Out (rev H))
    have cnt := pts_count (X:=Out (rev H))
    rw [out_dim,height,rev_rev,w] at cnt
    let y : J → pts (Out (rev H)) := fun j => ⟨⟨u j,seen j⟩,
      mem_pts.mpr fun z => (tag j).2.1 (congrArg Subtype.val z)⟩
    by_contra! no
    have inj : Function.Injective y := fun j k q => by
      by_contra n
      exact no j k n (congrArg (fun t => t.val.val) q)
    have z := Fintype.card_le_of_injective y inj
    rw [← finrank_eq_card_basis v,dim_rev,d,Fintype.card_coe] at z
    omega
  obtain ⟨j,k,ne,q⟩ := rep
  let T := S.filter fun i => ∃ r, u r = u j ∧ g (v r) i ≠ 0
  let P := (part a T).comap (ruling (u j))
  have m (l : J) (t : u l = u j) : rowBits (v l) ∈ P := by
    apply Submodule.mem_comap.mpr
    rw [← t,← (tag l).2.2]
    refine away_iff.mpr (fun i hi => ?_)
    by_contra live
    exact mem_compl.mp hi (mem_filter.mpr ⟨(s i).mpr ⟨turn H (v l),live⟩,l,t,live⟩)
  have diff : rowBits (v j) ≠ rowBits (v k) := by
    intro same
    apply ne
    apply v.injective
    apply (turn H).injective
    apply Subtype.ext
    rw [(tag j).2.2,(tag k).2.2,same,q]
  have dimP := Weak.two_members (tag j).1 (tag k).1 diff (m j rfl) (m k q.symm)
  refine ⟨u j,(tag j).2.1,P,dimP,T,filter_subset _ _,
    fun x => inside_fit _ _ _ x.property,?_⟩
  let A := P.map (ruling (u j))
  let B := H ⊓ part a (S \ T)
  let L := H.subtype.comp (turn H).toLinearMap
  have sub : H ≤ A ⊔ B := by
    have le : Submodule.span F (Set.range v) ≤ (A ⊔ B).comap L := by
      apply Submodule.span_le.mpr
      rintro _ ⟨l,rfl⟩
      apply Submodule.mem_comap.mpr
      by_cases t : u l = u j
      · apply (show A ≤ A ⊔ B from le_sup_left)
        exact ⟨_,m l t,t ▸ (tag l).2.2.symm⟩
      apply (show B ≤ A ⊔ B from le_sup_right)
      refine ⟨(turn H (v l)).property,away_iff.mpr ?_⟩
      intro i hi
      by_contra live
      have mi := (s i).mpr ⟨turn H (v l),live⟩
      obtain ⟨r,e',hr⟩ := (mem_filter.mp (show i ∈ T from by
        by_contra t
        exact mem_compl.mp hi (mem_sdiff.mpr ⟨mi,t⟩))).2
      exact t ((same_image (weak i mi) (thin l) (thin r) live hr).trans e')
    rw [v.span_eq] at le
    intro x hx
    have y := Submodule.mem_comap.mp (le (Submodule.mem_top (x:=(turn H).symm ⟨x,hx⟩)))
    simpa [L] using y
  have k := Submodule.finrank_mono sub
  rw [d] at k
  have z : finrank F A ≤ finrank F P := Submodule.finrank_map_le _ _
  have q := Submodule.finrank_sup_add_finrank_inf_eq A B
  refine ⟨?_,sub⟩
  change 4 ≤ finrank F P + finrank F B
  exact k.trans ((Nat.le_add_right _ _).trans (q.le.trans (Nat.add_le_add_right z _)))

theorem row_bucket (e : Exact a b c) (act : ∀ i, ∃ x, c x i ≠ 0)
    (s : IsSupport (a.domRestrict H) S) (h : height H = 4) (w : width H = 2)
    (d : finrank F H = 4) (bd : S.card + 4 * width H + finrank F (away b S) ≤ 32) :
    ∃ (u : V), u ≠ 0 ∧ ∃ P : Submodule F V, 2 ≤ finrank F P ∧ ∃ T ⊆ S,
      (∀ x : P, onSet T (a (ruling u x.val))) ∧
      4 ≤ finrank F P + finrank F ↥(H ⊓ part a (S \ T)) := by
  obtain ⟨v,hv,P,p,T,st,fit,l,_⟩ := row_bucket_of_weak e (guarded e act s h bd) s h w d
  exact ⟨v,hv,P,p,T,st,fit,l⟩
end

end Audit43.Binary.Eight.Early.Edge
end

noncomputable section
namespace Audit43.Binary.Eight.Early.NextFull
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Boundary Finset SquareGrowth WideGrowth

-- NextFullBase
/-! The space disjoint from a full ruling on twenty-three positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

theorem small_square (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (fit : Fits c K S) (cs : S.card ≤ 19) (d : 4 ≤ finrank F K)
    (w : width K ≤ 2) (h : height K ≤ 2) : False := by
  obtain ⟨T,actual,sub⟩ := trim fit
  obtain ⟨pa,pb,pc⟩ := block_table e n
  have f : Fits c K T := fun x hx => on_actual actual ⟨x,hx⟩
  have ct := (pc K T f (.inl w)).fourth d
  have sz := card_le_card sub
  have max := (rectangle K).trans (Nat.mul_le_mul w h)
  have bnd := actual_cost e.cycle.cycle (price_four (H:=K) (by omega)) actual
  obtain ⟨r,t⟩ := neighbour_caps e.cycle.cycle f
  have wa : 2 ≤ width K := by
    by_contra! bad
    have := (rectangle K).trans (Nat.mul_le_mul (show width K ≤ 1 by omega) h)
    omega
  have wh : 2 ≤ height K := by
    by_contra! bad
    have := (rectangle K).trans (Nat.mul_le_mul w (show height K ≤ 1 by omega))
    omega
  have sa := (pa _ _ (off_fit a T) (.inr (by omega))).sixth
  have sb := (pb _ _ (off_fit b T) (.inl (by omega))).sixth
  rw [card_compl] at sa sb
  omega

theorem base (e : Exact a b c) (n : Fintype.card I ≤ 42) (fit : Fits c Z S)
    (cs : S.card ≤ 19) (d : 5 ≤ finrank F Z) (ht : height Z ≤ 3) :
    Base Z ∧ width Z = 3 := by
  have cap := (block_table e n).2.2
  have h : height Z = 3 := by
    by_contra ne
    have := (cap Z S fit (.inr (by omega))).fifth d
    omega
  have w : width Z = 3 := by
    by_contra ne
    by_cases small : width Z ≤ 2
    · have := (cap Z S fit (.inl small)).fifth d
      omega
    have := (Eighteen.area Z).1
    have := Weak.basic_cost e (retain_cost Z (by omega)) fit
    omega
  refine ⟨⟨d,h,?_⟩,w⟩
  intro K le dim
  by_cases high : 3 ≤ width K ∨ 3 ≤ height K
  · have cost : Cost K 16 := high.elim (width_three dim) (height_three dim)
    constructor
    · by_contra! low
      have := Weak.basic_cost e (Costing.cut le cost
        (n:=20) (by omega)) fit
      omega
    by_contra! low
    have rev : Cost (rev K) 16 := cost_rev (by rw [rev_rev]; exact cost)
    have := Weak.basic_cost e (cost_rev (Costing.cut (rev_mono le) rev
      (n:=20) (by change 20 + 4 * height K ≤ 16 + 4 * height Z; omega))) fit
    omega
  push Not at high
  exact (small_square e n (K:=K) (fun _ m => fit _ (le m)) cs dim (by omega) (by omega)).elim

theorem high18 (e : Exact a b c) (n : Fintype.card I ≤ 42) (fit : Fits c Z S)
    (cs : S.card ≤ 19) (d : 5 ≤ finrank F Z) (ht : height Z ≤ 3) :
    Cost Z 18 := by
  obtain ⟨h,w⟩ := base e n fit cs d ht
  intro J inst g f l rep
  by_contra! small
  exact short_square (show Formula Z g f l from rep) h w (by omega)
end

-- NextFullCharge
/-! Local rank charges on a containing support. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

abbrev tag (r : V →ₗ[F] (I → F)) (W : Finset I) := ((readAt W).comp r).ker
abbrev rankOn (r : V →ₗ[F] (I → F)) (W : Finset I) :=
  finrank F ((readAt W).comp r).range

omit [Fintype I] in
theorem tag_iff {r : V →ₗ[F] (I → F)} {x : V} :
    x ∈ tag r S ↔ ∀ i ∈ S, r x i = 0 :=
  ⟨fun p i m => congrFun (LinearMap.mem_ker.mp p) ⟨i,m⟩,
    fun p => LinearMap.mem_ker.mpr (funext fun i => p _ i.property)⟩

omit [Fintype I] in
theorem balance (r : V →ₗ[F] (I → F)) (W : Finset I) :
    rankOn r W + finrank F (tag r W) = 4 :=
  ((readAt W).comp r).finrank_range_add_finrank_ker.trans vdim

omit [Fintype I] in
theorem rank_drop (r : V →ₗ[F] (I → F)) (sub : T ⊆ S) :
    rankOn r S + T.card ≤ rankOn r T + S.card := by
  let l := ((readAt (S \ T)).comp r).domRestrict (tag r T)
  have inc : l.ker.map (tag r T).subtype ≤ tag r S := by
    rintro _ ⟨x,m,rfl⟩
    refine tag_iff.mpr fun i hi => ?_
    by_cases hit : i ∈ T
    · exact tag_iff.mp x.property i hit
    exact congrFun (LinearMap.mem_ker.mp m) ⟨i,mem_sdiff.mpr ⟨hi,hit⟩⟩
  have low := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at low
  have bound := l.range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset sub] at bound
  have := card_le_card sub
  have := balance r S
  have := balance r T
  have := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥(tag r T))
    (V₂:=↥(S \ T) → F) l
  omega

theorem pay_on {m : ℕ} (e : Exact a b c) (cost : Cost Z m) (fit : Fits c Z S)
    (vZ : v ∈ orth Z) (uz : Z ≤ (rowAction u).ker)
    {P : Finset I} (act : ∀ i ∈ P, ∃ x ∈ Z, c x i ≠ 0) :
    m + rankOn (a.comp (imageRuling v)) S + rankOn (b.comp (ruling u)) P ≤ S.card := by
  obtain ⟨T,actual,sub⟩ := trim fit
  have pt : P ⊆ T := by
    intro i m
    obtain ⟨x,hx,nx⟩ := act _ m
    exact (actual i).mpr ⟨⟨x,hx⟩,nx⟩
  have p := pays e cost actual (imageRuling v) (ruling u)
    (fun z y w => common_kills _ y w z.val (mem_orth.mp vZ _ z.property))
    (fun z y w => Audit43.kills y u w ⟨z.val,uz z.property⟩)
  have anti : tag (b.comp (ruling u)) T ≤ tag (b.comp (ruling u)) P :=
    fun _ hx => tag_iff.mpr fun j m => tag_iff.mp hx j (pt m)
  have := Submodule.finrank_mono anti
  have := balance (b.comp (ruling u)) T
  have := balance (b.comp (ruling u)) P
  have := rank_drop (a.comp (imageRuling v)) sub
  change m + rankOn (a.comp (imageRuling v)) T + rankOn (b.comp (ruling u)) T ≤ T.card at p
  omega
end

-- NextFullFrame
/-! A ruling on 23 + t positions with five or more disjoint dimensions.
The extra eight products force exactly five in either case t = 0, 1. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

structure Frame (t : ℕ) (a b c : M →ₗ[F] (I → F)) (u v : V) (S : Finset I) : Prop where
  e : Exact a b c
  n : Fintype.card I ≤ 42
  hu : u ≠ 0
  nv : v ≠ 0
  cs : S.card = 23 + t
  actual : IsSupport (b.comp (ruling u)) S
  killed : away c S ≤ (rowAction u).ker
  d : finrank F (away c S) = 5
  h : height (away c S) = 3
  w : width (away c S) = 3
  kernel : v ∈ orth (away c S)

abbrev opp (a : M →ₗ[F] (I → F)) (v : V) (S : Finset I) :=
  tag (a.comp (imageRuling v)) Sᶜ

abbrev Frame23 (a b c : M →ₗ[F] (I → F)) := Frame 0 a b c

theorem frame_of_high {t : ℕ} (e : Exact a b c) (n : Fintype.card I ≤ 42) (hu : u ≠ 0)
    (cs : S.card = 23 + t) (actual : IsSupport (b.comp (ruling u)) S)
    (d : 5 ≤ finrank F (away c S)) (kill : away c S ≤ (rowAction u).ker)
    (ht : height (away c S) ≤ 3) : ∃ v : V, Frame t a b c u v S := by
  obtain ⟨q,w⟩ := base e n (off_fit c S) (by rw [card_compl]; omega) d ht
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=orth (away c S)) (by
    intro bad
    have := dims (away c S)
    rw [bad,finrank_bot] at this
    omega)
  have five : finrank F (away c S) = 5 := by
    by_contra no
    have price := FrobeniusRows.eight_extra _ ht (by omega)
    rw [w] at price
    have lim := Weak.basic_cost e price (off_fit c S)
    rw [card_compl] at lim
    omega
  exact ⟨v,e,n,hu,nv,cs,actual,kill,five,q.ht,w,hv⟩

theorem build (e : Exact a b c) (n : Fintype.card I ≤ 42) (hu : u ≠ 0)
    (cs : S.card = 23) (actual : IsSupport (b.comp (ruling u)) S) :
    ∃ v : V, Frame23 a b c u v S := by
  have act : IsSupport ((b.comp (ruling u)).domRestrict ⊤) S := by
    intro i
    rw [actual i]
    exact ⟨fun ⟨x,h⟩ => ⟨⟨x,Submodule.mem_top⟩,h⟩,fun ⟨x,h⟩ => ⟨x.val,h⟩⟩
  have near := ruling_neighbours e hu (P:=⊤) (by rw [finrank_top,vdim]; decide) act
  have d : 5 ≤ finrank F (away c S) := by
    have cap := near.small_dim
    rw [finrank_top,vdim] at cap
    have := near.budget
    omega
  exact frame_of_high (t:=0) e n hu cs actual d near.killed near.large_height

namespace Frame

variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem bound : Sᶜ.card ≤ 19 - t := by
  rw [card_compl]
  have := q.cs
  have := q.n
  omega

theorem size : 3 + t ≤ finrank F (opp a v S) := by
  have cost := high18 q.e q.n (off_fit c S) (q.bound.trans (Nat.sub_le _ t)) q.d.ge q.h.le
  have m := pay_on q.e cost (off_fit c S) q.kernel q.killed (P:=∅)
    (fun i t => (notMem_empty i t).elim)
  have := balance (a.comp (imageRuling v)) Sᶜ
  have := q.bound
  unfold opp
  omega

theorem broad (i : S) : (group (ruled b u S) i).card ≤ 5 + t := by
  let r := b.comp (ruling u)
  let g := group (ruled b u S) i
  let f := (LinearMap.proj i).comp (ruled b u S)
  have nz : f ≠ 0 := by
    obtain ⟨x,hx⟩ := (q.actual i).mp i.property
    exact fun e => hx (DFunLike.congr_fun e x)
  have d : finrank F f.ker = 3 := by
    have := Dual.finrank_ker_add_one_of_ne_zero nz
    rw [vdim] at this
    omega
  have sub : g.image Subtype.val ⊆ S := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact x.property
  have lo : 18 ≤ (S \ g.image Subtype.val).card := by
    apply Advance.lower18 q.e q.n u q.hu f.ker d
    intro y j no
    by_cases hj : j ∈ S
    · have hi : j ∈ g.image Subtype.val := of_not_not fun n => no (mem_sdiff.mpr ⟨hj,n⟩)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact ((mem_filter.mp hz).2 y.val).symm.trans (LinearMap.mem_ker.mp y.property)
    exact on_actual q.actual y.val _ hj
  have size := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at size
  have := q.cs
  change g.card ≤ 5 + t
  omega
end Frame
end

-- NextFullWords
/-! Residual words on 23 + t positions. The map to the opposite
column has rank three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

abbrev residual (c : M →ₗ[F] (I → F)) (u : V) (S : Finset I) :=
  project c (rowAction u).ker S

abbrev MSG (c : M →ₗ[F] (I → F)) (u : V) (S : Finset I) :=
  (residual c u S).range

abbrev checks (a : M →ₗ[F] (I → F)) (S : Finset I) :=
  ortho ((readAt S).comp a)

abbrev spaceD (a b : M →ₗ[F] (I → F)) (u : V) (S : Finset I) :=
  Binary.allowed (ruled b u S) (checks a S)

abbrev pieceSpace (a b : M →ₗ[F] (I → F)) (u : V) (S : Finset I) :=
  pieces (ruled b u S) (checks a S)

abbrev Factors (c : M →ₗ[F] (I → F)) (u v : V) (S : Finset I) (X : (S → F) →ₗ[F] V) :=
  ∀ x, X (residual c u S x) = evaluate (rowAction u).ker v x

namespace Frame
variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem active : Active (ruled b u S) := fun i => (q.actual i).mp i.property

theorem msg_allowed : MSG c u S ≤ spaceD a b u S := by
  rintro _ ⟨x,rfl⟩ y A
  have h := (on_ruling q.e q.actual A x.val y).symm.trans (kills A u y x)
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  change a A i * (b (ruling u y) i * c x.val i) = b (ruling u y) i * a A i * c x.val i
  ac_rfl

theorem check_bound : finrank F (checks a S) ≤ 7 + t := by
  have h := ortho_le ((readAt S).comp a) (inject_left q.e q.hu q.actual)
  rw [Fintype.card_coe,q.cs,show finrank F (Mat F) = 16 by simp [Mat,finrank_pi_fintype]] at h
  unfold checks
  omega

theorem d_bound : finrank F (spaceD a b u S) ≤ finrank F (checks a S) := by
  obtain ⟨_,_,_,_,_,_,z⟩ := systematic q.active (checks a S)
  unfold spaceD
  omega

theorem broad_dim : finrank F (rowAction u).ker = 12 := by
  have ub := (rectangle (rowAction u).ker).trans
    (Nat.mul_le_mul (Eighteen.area _).1 (into_three q.hu le_rfl))
  have low : 12 ≤ finrank F (rowAction u).ker := by
    have eq := (rowAction u).finrank_range_add_finrank_ker
    rw [show finrank F (Mat F) = 16 by simp [Mat,finrank_pi_fintype]] at eq
    have := (rowAction u).range.finrank_le
    rw [vdim] at this
    omega
  exact le_antisymm ub low

theorem kernel_dim : finrank F (residual c u S).ker = finrank F (away c S) := by
  let U := (rowAction u).ker
  have eq : (residual c u S).ker.map U.subtype = away c S := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact m
    intro h
    exact ⟨⟨x,q.killed h⟩,h,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]

theorem msg_dim : finrank F (MSG c u S) + finrank F (away c S) = 12 := by
  rw [← q.kernel_dim]
  exact (residual c u S).finrank_range_add_finrank_ker.trans q.broad_dim

theorem factors : ∃ X : (S → F) →ₗ[F] V, Factors c u v S X := by
  let U := (rowAction u).ker
  let z := residual c u S
  have onto : Function.Surjective z.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  obtain ⟨j,hj⟩ := z.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr onto)
  obtain ⟨X,hX⟩ := ((evaluate U v).comp j).exists_extend
  refine ⟨X,fun x => ?_⟩
  have a : z (j (z.rangeRestrict x)) = z x :=
    congrArg Subtype.val (DFunLike.congr_fun hj (z.rangeRestrict x))
  have b : (j (z.rangeRestrict x) - x).val ∈ away c S :=
    LinearMap.mem_ker.mpr (show z (j (z.rangeRestrict x) - x) = 0 by rw [map_sub,a,sub_self])
  have c : evaluate U v (j (z.rangeRestrict x) - x) = 0 := mem_orth.mp q.kernel _ b
  rw [map_sub] at c
  exact (DFunLike.congr_fun hX (z.rangeRestrict x)).trans (sub_eq_zero.mp c)

theorem rank_three {X : (S → F) →ₗ[F] V} (hx : Factors c u v S X) :
    3 ≤ finrank F ((MSG c u S).map X) := by
  let U := (rowAction u).ker
  have no : v ∉ orth U := by
    intro m
    have hi : 0 < finrank F (orth U) := Nat.pos_of_ne_zero (fun z => q.nv
      (show v ∈ (⊥ : Submodule F V) by rwa [← Submodule.finrank_eq_zero.mp z]))
    have := dims U
    have bound := (rectangle U).trans (Nat.mul_le_mul (show width U ≤ 3 by omega)
      (into_three q.hu le_rfl))
    exact (by decide : ¬12 ≤ 3*3) (q.broad_dim.ge.trans bound)
  have sub : (evaluate U v).range ≤ (MSG c u S).map X := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,hx x⟩
  have w := slice_width no
  have cap := (rectangle (slice U v)).trans (Nat.mul_le_mul
    (show width (slice U v) ≤ 3 by have := (Eighteen.area U).1;omega)
    (into_three q.hu (slice_le U v)))
  apply le_trans _ (Submodule.finrank_mono sub)
  have r := slice_rank U v
  have d : finrank F U = 12 := q.broad_dim
  rw [d] at r
  omega

end Frame
end

-- NextFullDetect
/-! A residual word hitting the opposite column must detect every
member of the surviving opposite ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

abbrev other (a : M →ₗ[F] (I → F)) (v : V) (S : Finset I) :=
  ((readAt S).comp (a.comp (imageRuling v))).domRestrict (opp a v S)

abbrev live (a : M →ₗ[F] (I → F)) (v : V) (S : Finset I) : Finset S :=
  univ.filter fun i => ∃ y, other a v S y i ≠ 0

variable {X : (S → F) →ₗ[F] V} {w : S → F} {Q : Finset S}

omit [Fintype I] in
theorem used_sub (fit : onSet Q w) : Weak.used w ⊆ Q :=
  fun _ h => of_not_not fun no => (mem_filter.mp h).2 (fit _ no)

omit [Fintype I] in
theorem local_fit (w : S → F) : onSet (Weak.used w) w :=
  fun _ n => of_not_not fun p => n (mem_filter.mpr ⟨mem_univ _,p⟩)

theorem vanished (i : S) (n : i ∉ live a v S) (y : opp a v S) :
    other a v S y i = 0 :=
  of_not_not fun p => n (mem_filter.mpr ⟨mem_univ _,y,p⟩)

namespace Frame

variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem sees (hx : Factors c u v S X) (mw : w ∈ MSG c u S) (hit : X w ≠ 0)
    (y : opp a v S) (ny : y ≠ 0) :
    ∃ i : S, w i ≠ 0 ∧ other a v S y i ≠ 0 := by
  obtain ⟨x,rfl⟩ := mw
  rw [hx] at hit
  by_contra! no
  apply hit
  apply mv_zero (u:=y.val) (fun e => ny (Subtype.ext e))
  intro B
  rw [q.e.cycle.cycle]
  apply sum_eq_zero
  intro i _
  by_cases p : i ∈ S
  · by_cases z : c x.val i = 0
    · rw [z,zero_mul,zero_mul]
    have dead : a (ruling y.val v) i = 0 := no ⟨i,p⟩ z
    rw [dead,mul_zero,zero_mul]
  have dead : a (ruling y.val v) i = 0 := tag_iff.mp y.property i (mem_compl.mpr p)
  rw [dead,mul_zero,zero_mul]

theorem detect (hx : Factors c u v S X) (mw : w ∈ MSG c u S) (hit : X w ≠ 0)
    (sub : Weak.used w ∩ live a v S ⊆ Q) :
    Function.Injective ((readAt Q).comp (other a v S)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  by_contra ny
  obtain ⟨i,wi,yi⟩ := q.sees hx mw hit _ ny
  have iq := sub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wi⟩,mem_filter.mpr ⟨mem_univ _,y,yi⟩⟩)
  exact yi (congrFun hy ⟨i,iq⟩)

theorem count (hx : Factors c u v S X) (mw : w ∈ MSG c u S) (hit : X w ≠ 0) :
    finrank F (opp a v S) + 1 ≤ (Weak.used w ∩ live a v S).card := by
  let L := Weak.used w ∩ live a v S
  let f := (readAt L).comp (other a v S)
  have : Nontrivial (opp a v S) := Module.finrank_pos_iff.mp (show 0 < finrank F (opp a v S) by have := q.size;omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : opp a v S)
  obtain ⟨i,wi,yi⟩ := q.sees hx mw hit y ny
  have il : i ∈ L := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wi⟩,
    mem_filter.mpr ⟨mem_univ _,y,yi⟩⟩
  obtain ⟨p,hp⟩ := q.active i
  let z := ruled b u S p * w
  have nz : readAt L z ≠ 0 := fun h => mul_ne_zero hp wi (congrFun h ⟨i,il⟩)
  have ort : readAt L z ∈ ortho f := by
    intro x
    let g (j : S) := other a v S x j * z j
    change (∑ j : L, g j.val) = 0
    rw [← sum_subtype L (fun _ => Iff.rfl),sum_subset (subset_univ L)]
    · exact q.msg_allowed mw p (imageRuling v x.val)
    intro j _ n
    by_cases zero : w j = 0
    · change _ * (_ * w j) = 0
      rw [zero,mul_zero,mul_zero]
    have dead := vanished j (a:=a) (v:=v) (fun h => n (mem_inter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,zero⟩,h⟩)) x
    unfold g
    rw [dead,zero_mul]
  have pos : 0 < finrank F (ortho f) := Nat.pos_of_ne_zero fun e => nz
    (show readAt L z ∈ (⊥ : Submodule F (L → F)) by rwa [← Submodule.finrank_eq_zero.mp e])
  have lim := ortho_le f (q.detect hx mw hit le_rfl)
  rw [Fintype.card_coe] at lim
  exact (Nat.add_le_add_left pos _).trans lim

end Frame
end

-- NextFullExtend
/-! The cost of extending the disjoint space by noncontributing residual words. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

abbrev labelRank {Y J : Type} [AddCommGroup Y] [Module F Y]
    (r : Y →ₗ[F] (J → F)) (Q : Finset J) :=
  finrank F ((readAt Q).comp r).range

variable {X : (S → F) →ₗ[F] V} {w : S → F} {Q : Finset S}

theorem global_tag (a : M →ₗ[F] (I → F)) (v : V) (S : Finset I) (Q : Finset S) :
    labelRank (other a v S) Q + 4 =
      rankOn (a.comp (imageRuling v)) (Sᶜ ∪ Q.image Subtype.val) + finrank F (opp a v S) := by
  let P := opp a v S
  let z := (readAt Q).comp (other a v S)
  let U := tag (a.comp (imageRuling v)) (Sᶜ ∪ Q.image Subtype.val)
  have eq : z.ker.map P.subtype = U := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      refine tag_iff.mpr fun i h => ?_
      rcases mem_union.mp h with n|n
      · exact tag_iff.mp y.property i n
      obtain ⟨j,hj,rfl⟩ := mem_image.mp n
      exact congrFun (LinearMap.mem_ker.mp m) ⟨j,hj⟩
    intro h
    have p : x ∈ P := tag_iff.mpr fun i m => tag_iff.mp h _ (mem_union_left _ m)
    refine ⟨⟨_,p⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext j
    exact tag_iff.mp h _ (mem_union_right _ (mem_image.mpr ⟨_,j.property,rfl⟩))
  have d := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=↥P) (V₂:=↥Q → F) z
  rw [← Submodule.finrank_map_subtype_eq P z.ker,eq] at d
  have b := balance (a.comp (imageRuling v)) (Sᶜ ∪ Q.image Subtype.val)
  change _ + finrank F U = 4 at b
  change finrank F z.range + 4 = _ + finrank F P
  omega

omit [Fintype I] in
theorem local_tag (b : M →ₗ[F] (I → F)) (u : V) (S : Finset I) (Q : Finset S) :
    labelRank (ruled b u S) Q = rankOn (b.comp (ruling u)) (Q.image Subtype.val) := by
  let z := (readAt Q).comp (ruled b u S)
  have eq : z.ker = tag (b.comp (ruling u)) (Q.image Subtype.val) := by
    ext x
    rw [tag_iff,tag_iff]
    constructor
    · intro m i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact m j hj
    intro h i hi
    exact h _ (mem_image.mpr ⟨_,hi,rfl⟩)
  have d := z.finrank_range_add_finrank_ker
  rw [eq,vdim] at d
  exact Nat.add_right_cancel (d.trans (balance _ _).symm)

namespace Frame
variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem extended (hx : Factors c u v S X) (D : Submodule F (S → F))
    (msg : D ≤ MSG c u S) (off : D ≤ X.ker)
    (actual : IsSupport D.subtype Q) (nd : 1 ≤ finrank F D) :
    let k := if 2 ≤ finrank F D then 22 else 20
    k + labelRank (ruled b u S) Q + labelRank (other a v S) Q + 4 ≤
      19 - t + Q.card + finrank F (opp a v S) := by
  intro k
  let U := (rowAction u).ker
  let z := residual c u S
  let K := (D.comap z).map U.subtype
  have lt : away c S ≤ K := by
    intro x m
    exact ⟨⟨_,q.killed m⟩,Submodule.mem_comap.mpr (show z ⟨_,q.killed m⟩ ∈ D by
      rw [show z ⟨_,q.killed m⟩ = 0 from LinearMap.mem_ker.mp m]
      exact D.zero_mem),rfl⟩
  have sub : K ≤ U := U.map_subtype_le _
  have ort : v ∈ orth K := by
    apply mem_orth.mpr
    rintro _ ⟨x,m,rfl⟩
    exact (hx x).symm.trans (LinearMap.mem_ker.mp (off (Submodule.mem_comap.mp m)))
  have big : finrank F (away c S) + finrank F D ≤ finrank F K := by
    have inc := preimage_dim z le_rfl msg
    have o : finrank F U = 12 := q.broad_dim
    rw [o] at inc
    have d : finrank F z.range + finrank F (away c S) = 12 := q.msg_dim
    rw [show K = _ from (rfl : K = (D.comap z).map U.subtype),Submodule.finrank_map_subtype_eq]
    exact (show finrank F (away c S) + finrank F D ≤ finrank F (D.comap z) from by
      change 12 + finrank F D ≤ finrank F (D.comap z) + finrank F z.range at inc
      omega)
  have ht : height K = 3 := le_antisymm (into_three q.hu sub) (q.h.ge.trans (height_mono lt))
  have wk : width K = 3 := by
    have hi : 0 < finrank F (orth K) := Nat.pos_of_ne_zero fun e => q.nv
      (show v ∈ (⊥ : Submodule F V) by rwa [← Submodule.finrank_eq_zero.mp e])
    have := dims K
    have lo := q.w.ge.trans (width_mono lt)
    omega
  have go (H : Space) (big : finrank F (away c S) + finrank F D ≤ finrank F H)
      (ht : height H = 3) (wk : width H = 3) : Cost H k := by
    have := q.d
    by_cases top : 7 ≤ finrank F H
    · exact weak (Weak.all_seven sq22 H top ht.le) (by unfold k; split <;> omega)
    exact weak (NarrowGrowth.square20 H (by omega) wk ht) (by unfold k; split <;> omega)
  have cost := go K big ht wk
  have fit : Fits c K (Sᶜ ∪ Q.image Subtype.val) := by
    rintro _ ⟨x,m,rfl⟩ i n
    have si : i ∈ S := of_not_not fun no => n (mem_union_left _ (mem_compl.mpr no))
    exact on_actual actual ⟨_,Submodule.mem_comap.mp m⟩ ⟨i,si⟩
      (fun e => n (mem_union_right _ (mem_image.mpr ⟨_,e,rfl⟩)))
  have act (i) (m : i ∈ Q.image Subtype.val) : ∃ x ∈ K, c x i ≠ 0 := by
    obtain ⟨j,mj,rfl⟩ := mem_image.mp m
    obtain ⟨y,ny⟩ := (actual j).mp mj
    obtain ⟨x,ex⟩ := msg y.property
    exact ⟨x.val,⟨x,Submodule.mem_comap.mpr (ex.symm ▸ y.property),rfl⟩,
      fun n => ny ((congrFun ex.symm j).trans n)⟩
  have p := (pay_on q.e cost fit ort sub act).trans (card_union_le _ _)
  rw [card_image_of_injective _ Subtype.val_injective,← local_tag] at p
  have g := global_tag a v S Q
  have := q.bound
  omega

end Frame
end

-- NextFullPair
/-! The charges on one and two noncontributing words. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

variable {X : (S → F) →ₗ[F] V} {w y : S → F} {Q : Finset S}

omit [Fintype I] in
theorem positive {Y : Type} [AddCommGroup Y] [Module F Y]
    (r : Y →ₗ[F] (S → F)) {i : S} (m : i ∈ Q) {x : Y} (h : r x i ≠ 0) :
    1 ≤ labelRank r Q := by
  apply Nat.pos_of_ne_zero
  intro zero
  have e := LinearMap.mem_range_self ((readAt Q).comp r) x
  rw [Submodule.finrank_eq_zero.mp zero] at e
  exact h (congrFun (show ((readAt Q).comp r) x = 0 from e) ⟨i,m⟩)

omit [Fintype I] in
theorem position (nw : w ≠ 0) : ∃ i, i ∈ Weak.used w := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp nw
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩

namespace Frame
variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem lone (hx : Factors c u v S X) (mw : w ∈ MSG c u S) (nw : w ≠ 0)
    (xw : X w = 0) :
    20 + 1 + labelRank (other a v S) (Weak.used w) + 4 ≤
      19 - t + (Weak.used w).card + finrank F (opp a v S) := by
  let D := F ∙ w
  have d : finrank F D = 1 := finrank_span_singleton nw
  have act : IsSupport D.subtype (Weak.used w) := by
    intro i
    constructor
    · intro m
      exact ⟨⟨w,Submodule.mem_span_singleton_self w⟩,(mem_filter.mp m).2⟩
    rintro ⟨⟨z,m⟩,h⟩
    rcases on_line m with rfl|rfl
    · exact (h rfl).elim
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  have pay := q.extended hx D ((Submodule.span_singleton_le_iff_mem _ _).mpr mw)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr xw)) act d.ge
  obtain ⟨i,hi⟩ := position nw
  obtain ⟨p,hp⟩ := q.active i
  have := positive _ hi hp
  simp only [d,show ¬ (2 : ℕ) ≤ 1 by decide,ite_false] at pay
  omega

theorem duo (hx : Factors c u v S X) (mw : w ∈ MSG c u S) (my : y ∈ MSG c u S)
    (nw : w ≠ 0) (ny : y ≠ 0) (ne : w ≠ y) (xw : X w = 0) (xy : X y = 0) :
    let L := Weak.used w ∪ Weak.used y
    22 + labelRank (ruled b u S) L + labelRank (other a v S) L + 4 ≤
      19 - t + L.card + finrank F (opp a v S) := by
  intro L
  let D := Weak.confined (MSG c u S ⊓ X.ker) L
  have m : w ∈ D := Weak.confine_iff.mpr ⟨⟨mw,LinearMap.mem_ker.mpr xw⟩,fun i n =>
    local_fit w i (fun t => n (mem_union_left _ t))⟩
  have t : y ∈ D := Weak.confine_iff.mpr ⟨⟨my,LinearMap.mem_ker.mpr xy⟩,fun i n =>
    local_fit y i (fun p => n (mem_union_right _ p))⟩
  have d := Weak.two_members nw ny ne m t
  have act : IsSupport D.subtype L := by
    intro i
    constructor
    · intro mi
      rcases mem_union.mp mi with p|p
      · exact ⟨⟨w,m⟩,(mem_filter.mp p).2⟩
      exact ⟨⟨y,t⟩,(mem_filter.mp p).2⟩
    rintro ⟨x,nx⟩
    exact of_not_not fun no => nx ((Weak.confine_iff.mp x.property).2 i no)
  have pay := q.extended hx D (inf_le_left.trans inf_le_left)
    (inf_le_left.trans inf_le_right) act (by omega)
  simpa only [ite_eq_left d] using pay
end Frame
end

-- NextFullGroup
/-! A group in a split code cannot detect an entire opposite ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

variable {X : (S → F) →ₗ[F] V} {Q : Finset S}

omit [Fintype I] in
theorem checks_relations (a : M →ₗ[F] (I → F)) (S : Finset I) :
    checks a S = Weak.relations a S := by
  ext w
  constructor
  · intro m
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro A
    change (∑ i : S, w i * a A i) = 0
    simp_rw [mul_comm (w _)]
    exact m A
  intro m A
  change (∑ i : S, a A i * w i) = 0
  simp_rw [mul_comm (a A _)]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp m) A

theorem image_ker {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {D L : Submodule F E} {p : E →ₗ[F] V} (le : L ≤ D) (z : L ≤ p.ker) :
    finrank F (D.map p) + finrank F L ≤ finrank F D := by
  let f := p.domRestrict D
  have inc : L ≤ f.ker.map D.subtype := by
    intro x m
    exact ⟨⟨x,le m⟩,z m,rfl⟩
  have lim := Submodule.finrank_mono inc
  rw [Submodule.finrank_map_subtype_eq] at lim
  rw [← LinearMap.range_domRestrict]
  exact (Nat.add_le_add_left lim _).trans_eq (LinearMap.finrank_range_add_finrank_ker
    (K:=F) (V:=↥D) (V₂:=V) f)

theorem group_limit {t : ℕ} (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (cs : S.card = 23 + t) (hu : u ≠ 0) (act : IsSupport (b.comp (ruling u)) S)
    (h : height (away c S) = 3) (i : S)
    (lim : (group (ruled b u S) i).card ≤ 5 + t)
    (lo : ∀ u : V, u ≠ 0 → Lower (b.comp (ruling u)) 4 (23+t)) :
    finrank F (away a ((group (ruled b u S) i)ᶜ.image Subtype.val)) ≤ 3 := by
  let r := ruled b u S
  let K := away a ((group r i)ᶜ.image Subtype.val)
  let f := (LinearMap.proj i).comp r
  have nz : f ≠ 0 := by
    obtain ⟨x,hx⟩ := (act i).mp i.property
    exact fun e => hx (DFunLike.congr_fun e x)
  have dim := Dual.finrank_ker_add_one_of_ne_zero nz
  rw [vdim] at dim
  have orth : f.ker ≤ Costing.orth K := by
    intro y hy
    apply mem_orth.mpr
    intro x hx
    apply confined_kills e hu act (i:=i) _ y (LinearMap.mem_ker.mp hy)
    intro j m
    exact away_iff.mp hx _ (mem_image.mpr ⟨j,mem_compl.mpr fun h => m (mem_filter.mp h).2,rfl⟩)
  have := Submodule.finrank_mono orth
  have := dims K

  let L := (group r i)ᶜ.image Subtype.val
  have inS : L ⊆ S := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have pos : 0 < (group r i).card := card_pos.mpr
    ⟨i,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  have cl : L.card = 23 + t - (group r i).card := by
    unfold L
    rw [card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe,cs]
  have low : 18 ≤ L.card := by change (group r i).card ≤ 5 + t at lim; omega
  have bound : finrank F (away b Lᶜ) ≤ 3 := by
    by_contra! hi
    have w := (neighbour_caps e.cycle.cycle (off_fit c S)).2
    have small := width_mono (off_le b (compl_le_compl inS))
    obtain ⟨v,nv,P,d,k⟩ := row_rep (away b Lᶜ) (by omega) (by omega)
    have sz : finrank F P = 4 := le_antisymm (P.finrank_le.trans_eq vdim) (by omega)
    have bd := lo v nv P sz L (by
      intro x j m
      exact away_iff.mp (k x) j (mem_compl.mpr m))
    omega
  by_contra! hi
  change 4 ≤ finrank F K at hi
  have fit : Fits a K Lᶜ := off_fit a L
  have pay := Weak.full_off e.cycle.cycle fit (by omega) hi
  rw [card_compl] at pay
  omega

open Weak (confined)

namespace Frame
variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem local_need (lo : ∀ u : V, u ≠ 0 → Lower (b.comp (ruling u)) 4 (23+t))
    (split : checks a S ≤ pieceSpace a b u S) (i : S) :
    let Q := group (ruled b u S) i
    Q.card ≤ finrank F (confined (checks a S) Q) + 3 := by
  intro Q
  let J := checks a S
  let R := Qᶜ.image Subtype.val
  have r := Weak.group_rank a Qᶜ
  rw [← checks_relations,card_compl,Fintype.card_coe,q.cs] at r
  change finrank F (confined J Qᶜ) + finrank F ((readAt R).comp a).range ≤ _ at r
  have lim := Weak.split_group split i
  have size : 7 + t ≤ finrank F J := by
    have y := Weak.relations_low a S
    rw [← checks_relations,q.cs] at y
    unfold J; omega
  have cap : Q.card ≤ 5 + t := q.broad i
  have d : finrank F (away a R) ≤ 3 :=
    group_limit q.e q.n q.cs q.hu q.actual q.h i cap lo
  have eq := ((readAt R).comp a).finrank_range_add_finrank_ker
  rw [Weak.matrix_dim] at eq
  unfold away at d
  change finrank F J ≤ finrank F (confined J Q) + finrank F (confined J Qᶜ) at lim
  change _ ≤ finrank F (confined J Q) + 3
  omega

theorem no_group (lo : ∀ u : V, u ≠ 0 → Lower (b.comp (ruling u)) 4 (23+t))
    (all : finrank F (opp a v S) = 4)
    (split : checks a S ≤ pieceSpace a b u S) (i : S) :
    ∃ h : opp a v S, h ≠ 0 ∧ ∀ j ∈ group (ruled b u S) i, other a v S h j = 0 := by
  by_contra no
  let Q := group (ruled b u S) i
  let J := checks a S
  let f := (readAt (Q.image Subtype.val)).comp a
  have inj : Function.Injective (f.comp ((imageRuling v).domRestrict (opp a v S))) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro h eq
    by_contra nh
    exact no ⟨h,nh,fun j m => congrFun eq ⟨j.val,mem_image.mpr ⟨j,m,rfl⟩⟩⟩
  have low : 4 ≤ finrank F f.range := by
    have e := LinearMap.finrank_range_of_inj inj
    rw [all] at e
    exact e.ge.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))
  have p := Weak.group_rank a Q
  rw [← checks_relations] at p
  have t := q.local_need lo split i
  change finrank F (confined J Q) + finrank F f.range ≤ Q.card at p
  change Q.card ≤ finrank F (confined J Q) + 3 at t
  omega

end Frame
end

-- NextFullCount
/-! Counting disjoint local words in groups of at most five. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak (used piecesWords confined confine_iff)
open Weak.Fifteen (piece_size)

section
variable {J Y : Type} [Fintype J] [AddCommGroup Y] [Module F Y]
    {r : Y →ₗ[F] (J → F)} {D : Submodule F (J → F)} {x y : J → F}

theorem sum_small {T : Finset J} (cap : T.card ≤ 5)
    (px : onSet T x) (py : onSet T y) (lx : 4 ≤ (used x).card) (ly : 4 ≤ (used y).card) :
    (used (x-y)).card ≤ 2 := by
  have cx : used x ⊆ T := fun _ m => of_not_not fun no => (mem_filter.mp m).2 (px _ no)
  have cy : used y ⊆ T := fun _ m => of_not_not fun no => (mem_filter.mp m).2 (py _ no)
  have sub : used (x-y) ⊆ T \ used x ∪ (T \ used y) := by
    intro i m
    have z : x i - y i ≠ 0 := (mem_filter.mp m).2
    have mi : i ∈ T := of_not_not fun no => z (by rw [px _ no,py _ no,sub_self])
    rcases binary_scalar (x i) with x0|x1
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mi,fun h => (mem_filter.mp h).2 x0⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mi,fun h => z (by
      rw [x1,(binary_scalar (y i)).resolve_left (mem_filter.mp h).2,sub_self])⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset cx,card_sdiff_of_subset cy] at this
  omega

theorem disjoint_long (g : ∀ i, (group r i).card ≤ 5)
    (long : ∀ x ∈ piecesWords r D, 4 ≤ (used x).card) :
    (piecesWords r D).PairwiseDisjoint used := by
  intro x mx y my ne
  apply disjoint_left.mpr
  intro i ix iy
  obtain ⟨xD,xg⟩ := confine_iff.mp (Weak.same x mx i ix)
  obtain ⟨yD,yg⟩ := confine_iff.mp (Weak.same y my i iy)
  have lo := long (x-y) ⟨D.sub_mem xD yD,sub_ne_zero.mpr ne,i,fun j n => by
    rw [Pi.sub_apply,xg _ n,yg _ n,sub_self]⟩
  have := sum_small (g i) xg yg (long x mx) (long y my)
  omega

theorem count4 (g : ∀ i, (group r i).card ≤ 5)
    (long : ∀ x ∈ piecesWords r D, 4 ≤ (used x).card)
    {T : Finset J} (sub : ∀ x ∈ D, onSet T x) :
    4 * finrank F (pieces r D) ≤ T.card := by
  let W := (piecesWords r D).toFinset
  have inT : W.biUnion used ⊆ T := by
    intro i m
    obtain ⟨x,mx,hx⟩ := mem_biUnion.mp m
    exact of_not_not fun no => (mem_filter.mp hx).2 (sub x (Set.mem_toFinset.mp mx).1 i no)
  have count := card_le_card inT
  rw [card_biUnion (by simpa [W] using disjoint_long g long)] at count
  have size : finrank F (pieces r D) ≤ W.card := piece_size
  have low : W.card * 4 ≤ ∑ x ∈ W, (used x).card := by
    simpa using (sum_le_sum (fun x mx => long x (Set.mem_toFinset.mp mx)) :
      ∑ _ ∈ W, 4 ≤ ∑ x ∈ W, (used x).card)
  omega

theorem others [DecidableEq J] (split : D ≤ pieces r D) (i : J) :
    finrank F D ≤ finrank F (confined D (group r i)) +
      finrank F (pieces r (confined D (group r i)ᶜ)) := by
  let L := confined D (group r i)
  let U := pieces r (confined D (group r i)ᶜ)
  have sub : pieces r D ≤ L ⊔ U := by
    apply Submodule.span_le.mpr
    rintro w ⟨m,j,h⟩
    by_cases s : Same r i j
    · apply (le_sup_left : L ≤ L ⊔ U)
      exact confine_iff.mpr ⟨m,fun t n => h t (fun eq => n
        (mem_filter.mpr ⟨mem_univ _,fun y => (s y).trans (eq y)⟩))⟩
    apply (le_sup_right : U ≤ L ⊔ U)
    refine Submodule.subset_span ⟨confine_iff.mpr ⟨m,?_⟩,j,h⟩
    intro t n
    have k : t ∈ group r i := by simpa using n
    exact h t (fun eq => s fun y => ((mem_filter.mp k).2 y).trans (eq y).symm)
  have := Submodule.finrank_mono (split.trans sub)
  have := Submodule.finrank_sup_add_finrank_inf_eq L U
  change _ ≤ finrank F L + finrank F U
  omega
end
end

-- NextFullSplit
/-! If the entire opposite ruling lies on the same support, the seven
checks cannot split into groups. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak (used piecesWords)

variable {X : (S → F) →ₗ[F] V} {w w₀ : S → F}

omit [Fintype I] in
theorem pieces_span {J : Submodule F (S → F)} {D : Submodule F (S → F)}
    {r : V →ₗ[F] (S → F)} (split : J ≤ pieces r J)
    (every : ∀ y ∈ piecesWords r J, y ∈ D) : J ≤ D := by
  refine split.trans (Submodule.span_le.mpr ?_)
  rintro y ⟨m,i,p⟩
  by_cases z : y = 0
  · rw [z]; exact D.zero_mem
  exact every y ⟨m,z,i,fun j n => p _ fun t => n (mem_filter.mpr ⟨mem_univ _,t⟩)⟩

namespace Frame
variable {t : ℕ} (q : Frame t a b c u v S)
include q

theorem split_of_full (d : 7 + t ≤ finrank F (spaceD a b u S)) :
    spaceD a b u S = checks a S ∧ checks a S ≤ pieceSpace a b u S := by
  have lo := q.check_bound
  have hi := q.d_bound
  have sp : spaceD a b u S ≤ pieceSpace a b u S := exact_split q.active (by
    change finrank F (checks a S) = finrank F (spaceD a b u S)
    omega)
  have inc : pieceSpace a b u S ≤ checks a S := Submodule.span_le.mpr fun _ h => h.1
  have eq := Submodule.eq_of_le_of_finrank_le (sp.trans inc) (by omega)
  exact ⟨eq,eq ▸ sp⟩

end Frame
namespace Frame23
variable (q : Frame23 a b c u v S)
include q

theorem no_split (hx : Factors c u v S X)
    (all : finrank F (opp a v S) = 4)
    (d : 7 ≤ finrank F (spaceD a b u S)) : False := by
  obtain ⟨full,split⟩ := q.split_of_full d
  let J := checks a S
  let D := MSG c u S
  have dj : finrank F J = 7 := by have := q.check_bound;have := q.d_bound;unfold J;omega
  have sub : D ≤ J := q.msg_allowed.trans full.le
  have high : 3 ≤ finrank F (D.map X) := q.rank_three hx
  have eq : D = J := by
    have h := q.msg_dim
    change finrank F D + _ = 12 at h
    have := q.d
    exact Submodule.eq_of_le_of_finrank_le sub (by omega)
  have zero : J ≤ X.ker := by
    apply pieces_span split
    intro w m
    apply LinearMap.mem_ker.mpr
    by_contra n
    obtain ⟨mi,_,i,fit⟩ := m
    obtain ⟨y,ny,h⟩ := q.no_group (fun v nv => (FullSupport.full23 q.e q.n v nv).1) all split i
    obtain ⟨j,wj,yj⟩ := q.sees hx (eq.ge mi) n y ny
    exact yj (h j (of_not_not fun z => wj (fit _ z)))
  have := image_ker (le_refl D) (sub.trans zero)
  omega
end Frame23
end

-- NextFullFive
/-! In the five-dimensional case every check is a residual word,
and the surviving opposite ruling is a triple. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak (used piecesWords confined confine_iff)

structure Five (a b c : M →ₗ[F] (I → F)) (u v : V) (S : Finset I)
    (X : (S → F) →ₗ[F] V) extends Frame 0 a b c u v S where
  hx : Factors c u v S X
  three : finrank F (opp a v S) = 3
  eq : MSG c u S = checks a S
  split : checks a S ≤ pieceSpace a b u S

theorem Frame23.five {X : (S → F) →ₗ[F] V} (q : Frame23 a b c u v S)
    (hx : Factors c u v S X) :
    Five a b c u v S X := by
  have d := q.d
  have high : 7 ≤ finrank F (spaceD a b u S) := by
    have := q.msg_dim
    exact le_trans (by omega) (Submodule.finrank_mono q.msg_allowed)
  obtain ⟨full,s⟩ := q.split_of_full high
  have hi := q.check_bound
  have := q.msg_dim
  have k := balance (a.comp (imageRuling v)) Sᶜ
  have low := q.size
  change _ + finrank F (opp a v S) = 4 at k
  have miss : finrank F (opp a v S) ≠ 4 := fun h => q.no_split hx h high
  exact ⟨q,hx,by omega,Submodule.eq_of_le_of_finrank_le (q.msg_allowed.trans full.le)
    (by omega),s⟩

variable {X : (S → F) →ₗ[F] V} {w y : S → F} {Q : Finset S}

namespace Five
variable (q : Five a b c u v S X)
include q

theorem size7 : finrank F (checks a S) = 7 := by
  rw [← q.eq]
  have := q.msg_dim
  have := q.d
  omega

theorem many_live : 18 ≤ (live a v S).card := by
  have low := (Advance.triples18 q.e.cycle.cycle q.n v q.nv).2
  have sz : 18 ≤ ((live a v S).image Subtype.val).card := by
    apply low (opp a v S) q.three
    intro h i m
    by_cases p : i ∈ S
    · exact vanished ⟨i,p⟩ (fun z => m (mem_image.mpr ⟨_,z,rfl⟩)) h
    exact tag_iff.mp h.property i (mem_compl.mpr p)
  rwa [card_image_of_injective _ Subtype.val_injective] at sz

theorem live_count (mw : w ∈ checks a S) (xw : X w ≠ 0) :
    4 ≤ (used w ∩ live a v S).card := by
  have h := q.count q.hx (q.eq.ge mw) xw
  rw [q.three] at h
  exact h

theorem long (mw : w ∈ checks a S) (xw : X w ≠ 0) : 4 ≤ (used w).card :=
  (q.live_count mw xw).trans (card_le_card inter_subset_left)

theorem small (mw : w ∈ checks a S) (nw : w ≠ 0) (xw : X w = 0) :
    3 + labelRank (other a v S) (used w) ≤ (used w).card := by
  have h := q.lone q.hx (q.eq.ge mw) nw xw
  rw [q.three] at h
  omega

theorem double (mw : w ∈ checks a S) (my : y ∈ checks a S)
    (nw : w ≠ 0) (ny : y ≠ 0) (ne : w ≠ y) (xw : X w = 0) (xy : X y = 0) :
    let L := used w ∪ used y
    4 + labelRank (ruled b u S) L + labelRank (other a v S) L ≤ L.card := by
  intro L
  have h := q.duo q.hx (q.eq.ge mw) (q.eq.ge my) nw ny ne xw xy
  dsimp only at h
  rw [q.three] at h
  unfold L
  omega

theorem lit (mw : w ∈ checks a S) (nw : w ≠ 0) (sub : used w ⊆ live a v S) :
    4 ≤ (used w).card := by
  by_cases xw : X w = 0
  swap
  · exact q.long mw xw
  obtain ⟨i,mi⟩ := position nw
  obtain ⟨h,hh⟩ := (mem_filter.mp (sub mi)).2
  have := positive _ mi hh
  have := q.small mw nw xw
  omega
end Five
end

-- NextFullSingle
/-! Each group contributes at most one local dimension. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak (used piecesWords confined confine_iff)

omit [Fintype I] in
theorem two_points (D : Submodule F (S → F)) (d : 2 ≤ finrank F D) :
    ∃ x ∈ D, ∃ y ∈ D, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y := by
  obtain ⟨x,mx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=D)
    (by intro e; rw [e,finrank_bot] at d; omega)
  by_contra! no
  have sub : D ≤ F ∙ x := by
    intro y m
    by_cases n : y = 0
    · rw [n]; exact Submodule.zero_mem _
    rw [← no x mx y m nx n]
    exact Submodule.mem_span_singleton_self x
  have := Submodule.finrank_mono sub
  rw [finrank_span_singleton nx] at this
  omega

variable {X : (S → F) →ₗ[F] V} {w y : S → F} {Q : Finset S}

namespace Five
variable (q : Five a b c u v S X)
include q

theorem distinct_hits (mw : w ∈ checks a S) (my : y ∈ checks a S) (ne : w ≠ y)
    (xw : X w ≠ 0) (xy : X y ≠ 0)
    (fw : onSet Q w) (fy : onSet Q y) (cap : Q.card ≤ 5) : False := by
  have low := sum_small cap fw fy (q.long mw xw) (q.long my xy)
  have m := (checks a S).sub_mem mw my
  by_cases z : X (w-y) = 0
  · have := q.small m (sub_ne_zero.mpr ne) z
    omega
  have := q.long m z
  omega

theorem hit_alone (mw : w ∈ checks a S) (my : y ∈ checks a S)
    (ny : y ≠ 0) (ne : w ≠ y) (xw : X w ≠ 0)
    (fw : onSet Q w) (fy : onSet Q y) (cap : Q.card ≤ 5) : False := by
  by_cases xy : X y ≠ 0
  · exact q.distinct_hits mw my ne xw xy fw fy cap
  have z : X (w-y) ≠ 0 := by rwa [map_sub,not_not.mp xy,sub_zero]
  exact q.distinct_hits mw ((checks a S).sub_mem mw my) (by
    intro e
    exact ny (sub_eq_self.mp e.symm)) xw z fw
    (fun i n => by rw [Pi.sub_apply,fw _ n,fy _ n,sub_zero]) cap

theorem two_size (d : 2 ≤ finrank F (confined (checks a S) Q)) (cap : Q.card ≤ 5) :
    Q.card = 5 ∧ Qᶜ ⊆ live a v S := by
  obtain ⟨x,mx,y,my,nx,ny,ne⟩ := two_points _ d
  obtain ⟨xj,xf⟩ := confine_iff.mp mx
  obtain ⟨yj,yf⟩ := confine_iff.mp my
  have x0 : X x = 0 := of_not_not (fun h => q.hit_alone xj yj ny ne h xf yf cap)
  have y0 : X y = 0 := of_not_not (fun h => q.hit_alone yj xj nx ne.symm h yf xf cap)
  let W := used x ∪ used y
  have lim := q.double xj yj nx ny ne x0 y0
  dsimp only at lim
  have sub : W ⊆ Q := union_subset (used_sub xf) (used_sub yf)
  obtain ⟨i,mi⟩ := position nx
  obtain ⟨p,hp⟩ := q.active i
  have pos := positive (Q:=W) _ (mem_union_left _ mi) hp
  have c := card_le_card sub
  change 4 + labelRank _ W + labelRank _ W ≤ W.card at lim
  have eq := eq_of_subset_of_card_le sub (by omega)
  have live_sub : live a v S ⊆ Qᶜ := by
    intro j m
    apply mem_compl.mpr
    intro h
    obtain ⟨r,hr⟩ := (mem_filter.mp m).2
    have := positive (Q:=W) _ (eq.ge h) hr
    omega
  refine ⟨by omega,(eq_of_subset_of_card_le live_sub ?_).ge⟩
  rw [card_compl,Fintype.card_coe,q.cs]
  have := q.many_live
  omega

theorem single (i : S) : finrank F (confined (checks a S) (group (ruled b u S) i)) ≤ 1 := by
  let J := checks a S
  let Q := group (ruled b u S) i
  let D := confined J Q
  have cap : Q.card ≤ 5 := q.broad i
  by_contra! large
  obtain ⟨sz,out⟩ := q.two_size large cap
  change Q.card = 5 at sz
  have low : finrank F D ≤ 2 := by
    by_contra! big
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < Q.card)
    let f := (LinearMap.proj i).comp D.subtype
    have sub : f.ker.map D.subtype ≤ confined J (Q.erase i) := by
      rintro _ ⟨y,m,rfl⟩
      refine confine_iff.mpr ⟨y.property.1,fun j n => ?_⟩
      by_cases z : j = i
      · subst j
        exact LinearMap.mem_ker.mp m
      exact (confine_iff.mp y.property).2 _ (fun k => n (mem_erase.mpr ⟨z,k⟩))
    have h := Submodule.finrank_mono sub
    rw [Submodule.finrank_map_subtype_eq] at h
    have := scalar_cut f
    have small := card_erase_of_mem hi
    have := (q.two_size (Q:=Q.erase i) (by unfold J at h;omega) (by omega)).1
    omega
  have bound := count4 (D:=confined J Qᶜ) q.broad (T:=Qᶜ)
    (fun x m => q.lit m.1.1 m.2.1 ((used_sub (confine_iff.mp m.1).2).trans out))
    (fun x m => (confine_iff.mp m).2)
  rw [card_compl,Fintype.card_coe,q.cs] at bound
  have count := others q.split i
  rw [q.size7] at count
  change 7 ≤ finrank F D + finrank F (pieces (ruled b u S) (confined J Qᶜ)) at count
  omega
end Five
end

-- NextFullFiveEnd
/-! A final count rules out the five-dimensional disjoint space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak (used piecesWords confined confine_iff)
open Weak.Fifteen (piece_size)

section
variable {J : Type} [Fintype J] {D : Submodule F (J → F)} {r : V →ₗ[F] (J → F)}

theorem piece_image (p : (J → F) →ₗ[F] V) :
    finrank F ((pieces r D).map p) ≤
      ((piecesWords r D).toFinset.filter (fun w => p w ≠ 0)).card := by
  let W := (piecesWords r D).toFinset.filter (fun w => p w ≠ 0)
  let U := Submodule.span F (p '' (W : Set (J → F)))
  have sub : pieces r D ≤ U.comap p := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,i,g⟩
    apply Submodule.mem_comap.mpr
    by_cases z : p x = 0
    · rw [z]; exact U.zero_mem
    have nx : x ≠ 0 := fun e => z (by rw [e,map_zero])
    have mx : x ∈ piecesWords r D := ⟨m,nx,i,fun j n => g _ fun t =>
      n (mem_filter.mpr ⟨mem_univ _,t⟩)⟩
    exact Submodule.subset_span ⟨x,mem_filter.mpr ⟨Set.mem_toFinset.mpr mx,z⟩,rfl⟩
  have cap : finrank F U ≤ W.card := by
    have h := finrank_span_le_card (R:=F) (p '' (W : Set (J → F)))
    rw [Set.toFinset_image,Finset.toFinset_coe] at h
    exact h.trans card_image_le
  exact (Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr sub)).trans cap

theorem piece_count (p : (J → F) →ₗ[F] V) (dis : (piecesWords r D).PairwiseDisjoint used)
    (sp : Fintype.card J ≤ 23)
    (big : 7 ≤ finrank F (pieces r D))
    (high : 3 ≤ finrank F ((pieces r D).map p))
    (hit : ∀ w ∈ piecesWords r D, p w ≠ 0 → 4 ≤ (used w).card)
    (short : ∀ x ∈ piecesWords r D, p x = 0 → 3 ≤ (used x).card) : False := by
  let W := (piecesWords r D).toFinset
  have total := (card_le_univ (W.biUnion used)).trans sp
  rw [card_biUnion (by simpa [W] using dis)] at total
  have size : 7 ≤ W.card := big.trans piece_size
  have bound : 3 ≤ (W.filter (fun w => p w ≠ 0)).card := high.trans (piece_image p)
  have add (w) (h : w ∈ W) : 3 + (if p w ≠ 0 then 1 else 0) ≤ (used w).card := by
    split
    · exact hit _ (Set.mem_toFinset.mp h) ‹_›
    exact short _ (Set.mem_toFinset.mp h) (by simpa using ‹¬p w ≠ 0›)
  have low := sum_le_sum add
  rw [sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,sum_const,smul_eq_mul,mul_one] at low
  omega
end

variable {X : (S → F) →ₗ[F] V} {w y : S → F}

namespace Five
variable (q : Five a b c u v S X)
include q

theorem impossible : False := by
  let J := checks a S
  let P := pieceSpace a b u S
  have hi : 3 ≤ finrank F (P.map X) := (q.rank_three q.hx).trans
    (Submodule.finrank_mono (Submodule.map_mono (q.eq.le.trans q.split)))
  have big := q.size7.ge.trans (Submodule.finrank_mono q.split)
  apply piece_count X (Weak.different q.single) (by rw [Fintype.card_coe,q.cs]) big hi
    (fun w m n => q.long m.1 n)
  intro x mx x0
  have := q.small mx.1 mx.2.1 x0
  omega

end Five
end

-- NextFullTwentyFour
/-! In binary length at most forty-two every full ruling requires
at least twenty-four positions, in either orientation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

theorem row24 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) : Lower (b.comp (ruling u)) 4 24 := by
  intro P p T t
  have top : P = ⊤ := Submodule.eq_top_of_finrank_eq (p.trans vdim.symm)
  let r := b.comp (ruling u)
  let S := univ.filter fun i => ∃ x, r x i ≠ 0
  have act : IsSupport r S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (act i).mp hi
    have xp : x ∈ P := top.symm ▸ (Submodule.mem_top (x:=x))
    exact of_not_not fun f => m (t ⟨x,xp⟩ i f)
  apply le_trans _ (card_le_card sub)
  by_contra! bad
  have lo := (FullSupport.full23 e n u hu).1 P p S (fun x => on_actual act x.val)
  obtain ⟨v,q⟩ := build e n hu (show S.card = 23 by omega) act
  obtain ⟨X,h⟩ := q.factors
  exact (q.five h).impossible

theorem full24 (e : Exact a b c) (n : Fintype.card I ≤ 42) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 4 24 ∧ Lower (b.comp (imageRuling u)) 4 24 := by
  rw [← flip_row]
  exact ⟨row24 e n hu,row24 e.reverse n hu⟩
end

end Audit43.Binary.Eight.Early.NextFull
end

noncomputable section
namespace Audit43.Binary.Eight.Early.ShortFour
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Boundary

-- ShortFourFirst
/-! Ruling triples under the bound of twenty-four on full rulings. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem triple_small (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) :
    finrank F (away a S) ≤ 3 := by
  exact Early.triple_small e n (fun v nv => (NextFull.full24 e.cycle.cycle n v nv).1)
    (block_table e n).2.2 hu s dp (Advance.lower18 e n u hu P dp S (on_actual s))

theorem twenty_five (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (f : Fits b H S) (thin : width H ≤ 1) (d : 3 ≤ finrank F H) :
    25 ≤ S.card + finrank F (away c S) := by
  obtain ⟨L,le,num⟩ := take_dim H d
  obtain ⟨u,nu,P,p,sub⟩ := row_rep L ((width_mono le).trans thin) (by omega)
  let r := (b.comp (ruling u)).domRestrict P
  let T := univ.filter fun i => ∃ x : P, r x i ≠ 0
  have t : IsSupport r T := fun i => by simp [T]
  have st : T ⊆ S := by
    intro i m
    obtain ⟨x,h⟩ := (t i).mp m
    exact of_not_not fun z => h (f _ (le (sub x)) i z)
  have := triple_small e n nu (p.trans num) t
  have k := ((ruling_neighbours e nu (P:=P) (by omega) t).shorten st).2
  omega
end

-- ShortFourBounds
/-! Four dimensions remaining in a plane block require full height. A three-dimensional square needs fourteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem small_square (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (f : Fits a H S) (w : width H ≤ 2) (ht : height H ≤ 2)
    (d : 3 ≤ finrank F H) : 14 ≤ S.card := by
  obtain ⟨T,t,le⟩ := trim f
  have cov : Fits a H T := fun x hx => on_actual t ⟨x,hx⟩
  have := (rectangle H).trans (Nat.mul_le_mul_left _ ht)
  have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
  obtain ⟨pa,pb,pc⟩ := block_table e n
  have size := (pa H T cov (.inl w)).third d
  obtain ⟨v,r⟩ := neighbour_caps e cov
  have one := (pb _ _ (off_fit b T) (.inr (by omega))).eighth
  have two := (pc _ _ (off_fit c T) (.inl (by omega))).eighth
  rw [card_compl] at one two
  obtain ⟨p,hp,Fp⟩ := flipped_rate d (by omega) (by omega)
  have := actual_cost e hp t
  have := card_le_card le
  unfold Rate at Fp
  omega

theorem height_four (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (F0 : FullCase a b c u P T)
    (st : S ⊆ T) (sm : S.card ≤ 22)
    (s : IsSupport (a.domRestrict (part a S)) S)
    (d : 4 ≤ finrank F (part a S)) :
    width (part a S) = 2 ∧ height (part a S) = 4 ∧ 21 ≤ S.card ∧
    finrank F (away b S) ≤ 3 ∧ finrank F (away c S) = 0 := by
  let H := part a S
  have cov : Fits a H S := inside_fit a S
  have w : width H ≤ 2 := by
    have k := F0.estimates.small_width
    have := F0.plane
    exact (width_mono (part_le a st)).trans (show width (away a Tᶜ) ≤ 2 by omega)
  have lo := ((block_table e n).1 _ _ cov (.inl w)).fourth d
  have ht : 3 ≤ height H := by
    by_contra! bad
    exact Puncture.no_square e n hu F0 st sm cov d w (by omega)
  have wide : width H = 2 := by
    by_contra bad
    obtain ⟨x,nx,L,p,i⟩ := row_rep H (by omega) (by exact lt_of_lt_of_le (by decide) d)
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    change 4 ≤ finrank F H at d
    have := (FullSupport.full23 e.cycle.cycle n x nx).1 L (p.trans (by omega)) S
      (fun y => cov _ (i y))
    omega
  have qi : S ⊆ Tᶜᶜ := by rwa [compl_compl]
  have i := into_original e F0.plane F0.estimates qi wide.ge
  have cap := Puncture.missed18 e n hu F0.plane F0.kept F0.estimates
    (by rw [compl_compl];exact F0.low) F0.height_eq.ge qi (by omega) i
  have wc := (neighbour_caps e cov).2
  have c4 := Weak.full_off e.cycle (off_fit c S) (by omega)
  rw [card_compl] at c4
  change 4 ≤ finrank F (away c S) → 28 ≤ Fintype.card I - S.card + finrank F H at c4
  have c3 := twenty_five e.cycle n (off_fit c S) (by omega)
  rw [card_compl] at c3
  have ct := card_le_univ S
  have five := ((block_table e n).1 _ _ cov (.inl w)).fifth
  have bound := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  obtain ⟨k,price,rate⟩ := flipped_rate (H:=H) (le_trans (by decide) d) wide (by omega)
  have kk := rate.2.2.2.2.2.2.1 d ht
  have cost := actual_cost e price s
  have := (Eighteen.area H).2
  change 4 ≤ finrank F H at d
  change 3 ≤ finrank F (away c S) → 25 ≤ Fintype.card I - S.card + finrank F H at c3
  change width H = 2 ∧ height H = 4 ∧ _
  omega
end

-- ShortFourPieces
/-! At distance six, four independent local relations must concentrate on at least one group. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open Weak.Fifteen
variable {J : Submodule F (T → F)}

theorem piece_sides {X : Type} [AddCommGroup X] [Module F X] {r : X →ₗ[F] (T → F)}
     (i : T) :
    finrank F (pieces r J) ≤ finrank F (confined J (group r i)) + finrank F (confined J (group r i)ᶜ) := by
  have s : pieces r J ≤ confined J (group r i) ⊔ confined J (group r i)ᶜ := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,j,z⟩
    by_cases u : Same r i j
    · refine (le_sup_left : confined J (group r i) ≤ _)
        (confine_iff.mpr ⟨m,fun k nk => z k ?_⟩)
      exact fun t => nk (mem_filter.mpr ⟨mem_univ _,fun v => (u v).trans (t v)⟩)
    refine (le_sup_right : confined J (group r i)ᶜ ≤ _)
      (confine_iff.mpr ⟨m,fun k nk => z k ?_⟩)
    have ik : Same r i k := (mem_filter.mp (not_not.mp (mt mem_compl.mpr nk))).2
    exact fun t => u (fun v => (ik v).trans (t v).symm)
  have := Submodule.finrank_mono s
  have := Submodule.finrank_sup_add_finrank_inf_eq (confined J (group r i))
    (confined J (group r i)ᶜ)
  omega

theorem packed_six {X : Type} [AddCommGroup X] [Module F X] {r : X →ₗ[F] (I → F)}
    {L : Submodule F (I → F)}
    (w : ∀ x ∈ L, x ≠ 0 → 6 ≤ (Weak.used x).card)
    (one : ∀ i, finrank F (confined L (group r i)) ≤ 1) :
    6 * finrank F (pieces r L) ≤ Fintype.card I := by
  let U := piecesWords r L
  have dis : U.PairwiseDisjoint Weak.used := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro i a b
    have d := Weak.two_members hx.2.1 hy.2.1 ne (Weak.same x hx i a) (Weak.same y hy i b)
    have := one i
    omega
  have z := card_le_univ (U.toFinset.biUnion Weak.used)
  rw [card_biUnion (by simpa using dis)] at z
  have low : ∑ _ ∈ U.toFinset, 6 ≤ ∑ x ∈ U.toFinset, (Weak.used x).card :=
    sum_le_sum fun x hx => w x (Set.mem_toFinset.mp hx).1 (Set.mem_toFinset.mp hx).2.1
  rw [sum_const,smul_eq_mul] at low
  have := piece_size (r:=r) (J:=L)
  unfold U at *
  omega
end

-- ShortFourDefect
/-! The case of a one-dimensional defect in the orthogonal code. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {r : X →ₗ[F] (T → F)}

theorem two_six {D : Submodule F (T → F)} {U : Finset T} (d : 2 ≤ finrank F D)
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 6 ≤ s.card)
    (fit : ∀ x ∈ D, onSet U x) : 9 ≤ U.card := by
  have one : Lower D.subtype 1 6 := by
    intro P k t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have two : Lower D.subtype 2 9 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-6) at b; omega)
  obtain ⟨L,_,k⟩ := take_dim (⊤ : Submodule F D) (n:=2) (by rw [finrank_top];exact d)
  exact two L k U (fun x => fit _ x.val.property)

theorem defect_six (act : Active r) (sz : T.card ≤ 22) (full : finrank F (away c T) = 0)
    (small : ∀ i, (group r i).card ≤ 9)
    (cap : ∀ i, 9 ≤ (group r i).card → finrank F (away c ((group r i)ᶜ.image Subtype.val)) ≤ 4)
    (big : 5 ≤ finrank F (Binary.allowed r (relations c T)))
    (dist : finrank F (Binary.allowed r (relations c T)) = 5 →
      ∀ x ∈ Binary.allowed r (relations c T), x ≠ 0 → ∀ s, onSet s x → 6 ≤ s.card) :
    relations c T ≤ pieces r (relations c T) := by
  let L := relations c T
  have hi := relations_high full
  obtain ⟨_,_,_,_,_,_,z⟩ := systematic act L
  have eq : finrank F L = finrank F (Binary.allowed r L) := by
    by_contra bad
    change 16 + finrank F L ≤ T.card at hi
    change 5 ≤ finrank F (Binary.allowed r L) at big
    have dis := dist (by change finrank F (Binary.allowed r L) = 5;omega)
    have top := one_defect (J:=L) act (by omega)
    have ds (x) (m : x ∈ L) (nz : x ≠ 0) (i : T) (w : onSet (group r i) x) :=
      dis x (local_allowed m i (fun j n => w j (fun u => n (mem_filter.mp u).2))) nz
    have one (i : T) : finrank F (confined L (group r i)) ≤ 1 := by
      by_contra! two
      have nine := two_six two (fun x m nz => ds x m.1 nz i (confine_iff.mp m).2)
        (fun x m => (confine_iff.mp m).2)
      have upper := cap i nine
      have rate := Boundary.rate ((small i).trans (by decide))
        (D:=confined L (group r i)) (fun x m nz s w =>
          le_trans (by decide) (ds x m.1 nz i (confine_iff.mp m).2 s w))
        (fun x m => (confine_iff.mp m).2)
      have rest := group_rank c (group r i)ᶜ
      rw [card_compl,Fintype.card_coe] at rest
      have rank := ((readAt ((group r i)ᶜ.image Subtype.val)).comp c).finrank_range_add_finrank_ker
      rw [matrix_dim] at rank
      have split := piece_sides (J:=L) (r:=r) i
      unfold away at upper
      change finrank F (confined L (group r i)ᶜ) + _ ≤ _ at rest
      omega
    have q : pieces r L ≤ Binary.allowed r L := Fifteen.piece_allowed
    have b : pieces r L ≤ pieces r (pieces r L) := by
      apply Submodule.span_le.mpr
      rintro x ⟨m,i,u⟩
      exact Submodule.subset_span ⟨Submodule.subset_span ⟨m,i,u⟩,i,u⟩
    have k := packed_six (r:=r) (L:=pieces r L)
      (fun x m nz => dis _ (q m) nz _ (fun i hi => of_not_not fun v => hi
        (mem_filter.mpr ⟨mem_univ _,v⟩))) (fun i =>
          (Submodule.finrank_mono (inf_le_inf (show pieces r L ≤ L from
            Submodule.span_le.mpr fun _ m => m.1) le_rfl)).trans (one i))
    rw [Fintype.card_coe] at k
    have := Submodule.finrank_mono b
    omega
  have p := exact_split act eq
  have inc : pieces r L ≤ L := Submodule.span_le.mpr fun _ m => m.1
  exact (Submodule.eq_of_le_of_finrank_le (p.trans inc) eq.le).ge.trans p
end

-- ShortFourGroups
/-! Puncturing a single label leaves three dimensions. A group of nine leaves them on at most thirteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem small_groups (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (s : IsSupport (a.domRestrict H) S) (sm : S.card ≤ 22)
    (w : width H ≤ 2) (d : 4 ≤ finrank F H)
    (i : S) :
    let r := project a H S
    (group r i).card ≤ 9 ∧
      (9 ≤ (group r i).card → finrank F (away c ((group r i)ᶜ.image Subtype.val)) ≤ 4) := by
  let r := project a H S
  let R := (group r i)ᶜ.image Subtype.val
  let l := (LinearMap.proj i).comp r
  let L := l.ker.map H.subtype
  have fit : Fits a L R := by
    rintro _ ⟨y,hy,rfl⟩ j no
    by_cases m : j ∈ S
    · let k : S := ⟨j,m⟩
      have same : Same r i k := by
        by_contra miss
        exact no (mem_image.mpr ⟨k,mem_compl.mpr fun q => miss (mem_filter.mp q).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact on_actual s y j m
  have dim : 3 ≤ finrank F L := by
    unfold L
    rw [Submodule.finrank_map_subtype_eq]
    have := l.finrank_range_add_finrank_ker
    have ub : finrank F l.range ≤ 1 := l.range.finrank_le.trans_eq (Module.finrank_self _)
    have m := d.trans (l.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_right ub _))
    exact Nat.le_of_add_le_add_left (show 1 + 3 ≤ 1 + finrank F l.ker from m)
  have narrow : width L ≤ 2 := (width_mono (show L ≤ H from by
    rintro _ ⟨y,_,rfl⟩; exact y.property)).trans w
  have len : R.card + (group r i).card = S.card := by
    have := card_le_univ (group r i)
    rw [Fintype.card_coe] at this
    unfold R
    rw [card_image_of_injective _ Subtype.val_injective,
      card_compl,Fintype.card_coe]
    omega
  have low := ((block_table e n).1 _ _ fit (.inl narrow)).third dim
  refine ⟨show (group r i).card ≤ 9 by omega,?_⟩
  intro big
  change 9 ≤ (group r i).card at big
  have ht : 3 ≤ height L := by
    by_contra! bad
    have := small_square e n fit narrow (by omega) dim
    omega
  have := (neighbour_caps e fit).2
  exact (rectangle _).trans (Nat.mul_le_mul (show width (away c R) ≤ 1 by omega)
    (Eighteen.area _).2)
end

-- ShortFourProject
/-! The projected messages on the four-space multiply into the opposite relation code. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem allowed_on (e : Exact a b c) (f : FullCase a b c u P T)
    (st : S ⊆ T) :
    (project b (intoP P) S).range ≤ Binary.allowed (project a (part a S) S) (relations c S) := by
  have h : P ≤ orth (part a S) :=
    f.estimates.orthogonal.trans (orth_anti (part_le a st))
  rintro _ ⟨x,rfl⟩ y
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext; intro z
  have vanish : trABC y.val x.val z = 0 := by
    obtain ⟨v,hv⟩ := x.property
    let w (j : Fin 4) : orth (part a S) := ⟨(v j).val,h (v j).property⟩
    have eq : pack (part a S) w = x.val := hv
    rw [trace_cycle,← eq]
    exact Costing.vanish _ y w z
  let r (i : I) := a y.val i * b x.val i * c z i
  change (∑ i : S, r i) = 0
  rw [← sum_subtype S (fun _ => Iff.rfl),sum_subset (subset_univ S)]
  · exact (e _ _ _).symm.trans vanish
  intro i _ m
  simp [r,inside_fit a S y.val y.property i m]

theorem split_of_distance (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (sm : S.card ≤ 22)
    (s : IsSupport (a.domRestrict (part a S)) S)
    (d : 4 ≤ finrank F (part a S))
    (dst : S.card = 22 → finrank F (away b S) = 3 →
      ∀ x ∈ (project b (intoP P) S).range, x ≠ 0 → ∀ t, onSet t x → 6 ≤ t.card) :
    relations c S ≤ pieces (project a (part a S) S) (relations c S) := by
  obtain ⟨w,_,_,cap,zero⟩ := height_four e n hu f st sm s d
  have act : Active (project a (part a S) S) := fun i => (s i).mp i.property
  have inc := allowed_on e f st
  have dim := Submodule.finrank_mono inc
  have cnt := project_balance b (intoP P) S
  have al := Submodule.finrank_mono (inf_le_right (a:=intoP P) (b:=away b S))
  rw [intoP_dim,f.plane] at cnt
  have groups := small_groups e n s sm w.le d
  by_cases lo : S.card ≤ 21
  · have := relations_high zero
    have m := exact_split act (J:=relations c S) (by
      obtain ⟨_,_,_,_,_,_,ub⟩ := systematic act (relations c S)
      omega)
    have p : pieces (project a (part a S) S) (relations c S) ≤ relations c S :=
      Submodule.span_le.mpr fun _ x => x.1
    exact (Submodule.eq_of_le_of_finrank_le (m.trans p) (by omega)).ge.trans m
  apply defect_six act sm zero (fun i => (groups i).1) (fun i => (groups i).2) (by omega)
  intro v
  have eq := Submodule.eq_of_le_of_finrank_le inc (by omega)
  rw [←eq]
  have := relations_high zero
  obtain ⟨_,_,_,_,_,_,ub⟩ := systematic act (relations c S)
  exact dst (by omega) (by omega)
end

-- ShortFourSeventeen
/-! Any seventeen surviving positions detect at least five of the six independent messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem missed17 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 33 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (ts : T ⊆ Sᶜ) (lo : 17 ≤ T.card)
    (miss : H ≤ away b T) (inc : H ≤ intoP P) : finrank F (H) ≤ 3 := by
  have dim := project_balance b (H) Sᶜ
  have ker := zero_messages_of e hu s zh
  have sub : H ⊓ away b Sᶜ ≤ intoP P ⊓ part b S := inf_le_inf inc le_rfl
  have small := Submodule.finrank_mono sub
  rw [ker,LinearMap.finrank_range_of_inj (ruling_inj hu P),dp] at small
  let L := (project b (H) Sᶜ).range
  by_contra! bad
  have big : 2 ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L big
  have low : Lower L.subtype 2 (Sᶜ.card - 16) :=
    next_lower (Puncture.higher_project e n hu dp s h (by omega) zh inc) (by
      intro m l t
      change m ≤ 3 * (m - (Sᶜ.card - 22)) at t
      omega)
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ T
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : Sᶜ.card - 16 ≤ W.card := by
    apply cut
    intro x i hi
    obtain ⟨y,hy⟩ := x.val.property
    change x.val.val i = 0
    rw [← hy]
    exact away_iff.mp (miss y.property) i.val (of_not_not fun q => hi
      (mem_filter.mpr ⟨mem_univ _,q⟩))
  have m : W.image Subtype.val ⊆ Sᶜ \ T := by
    intro i h0
    obtain ⟨x,m,rfl⟩ := mem_image.mp h0
    exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp m).2⟩
  have bound := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset ts] at bound
  have := card_le_card ts
  omega
end

-- ShortFourSplit
/-! The opposite relation code splits over groups of equal labels on every short four-space in the full neighbour. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem split22 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (sm : S.card ≤ 22)
    (s : IsSupport (a.domRestrict (part a S)) S)
    (d : 4 ≤ finrank F (part a S)) :
    relations c S ≤ pieces (project a (part a S) S) (relations c S) := by
  apply split_of_distance e n hu f st sm s d
  intro len k x hx nx R onR
  by_contra! short
  let Q := S \ R.image Subtype.val
  have sub : Q ⊆ S := sdiff_subset
  have large : 17 ≤ Q.card := by
    have h : R.image Subtype.val ⊆ S := by
      intro i m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      exact j.property
    unfold Q
    rw [card_sdiff_of_subset h,card_image_of_injective _ Subtype.val_injective]
    omega
  have lim := missed17 e n hu f.plane f.kept f.estimates
    (by rw [compl_compl]; exact Puncture.length33 e n hu f) f.height_eq.ge
    (T:=Q) (by rw [compl_compl];exact sub.trans st) large
    (H:=away b Q ⊓ intoP P) inf_le_left inf_le_right
  have w := (height_four e n hu f st sm s d).1
  have i := into_original e f.plane f.estimates
    (show S ⊆ Tᶜᶜ by rwa [compl_compl]) w.ge
  have eq := Submodule.eq_of_le_of_finrank_le (le_inf (off_le b sub) i) (lim.trans_eq k.symm)
  obtain ⟨y,rfl⟩ := hx
  have m : y.val ∈ away b Q := by
    apply away_iff.mpr
    intro j jQ
    let l : S := ⟨j,sub jQ⟩
    exact onR l (fun z => (mem_sdiff.mp jQ).2 (mem_image.mpr ⟨l,z,rfl⟩))
  exact nx (LinearMap.mem_ker.mp (show y.val ∈ away b S from eq.ge ⟨m,y.property⟩))
end

-- ShortFourWeak
/-! Splitting the relations forces a loss of height on deletion of any active group. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem weak_labels (e : Exact a b c) (act : ∀ i, ∃ x, c x i ≠ 0)
    (s : IsSupport (a.domRestrict H) S) (h : height H = 4)
    (q : relations c S ≤ pieces (project a H S) (relations c S)) :
    ∀ i ∈ S, TwentyOne.Weak (evaluate (rev H)).range (flippedList a H) i := by
  intro j hj
  let i : S := ⟨j,hj⟩
  let r := project a H S
  let U := group r i
  let R := Uᶜ.image Subtype.val
  have pos : 0 < finrank F ((readAt (U.image Subtype.val)).comp c).range := by
    obtain ⟨x,nx⟩ := act j
    have m : i ∈ U := mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
    let y := (readAt (U.image Subtype.val)).comp c
    apply Nat.pos_of_ne_zero
    intro eq
    have bot := Submodule.finrank_eq_zero.mp eq
    have z := LinearMap.range_eq_bot.mp bot
    change y = 0 at z
    exact nx (congrFun (DFunLike.congr_fun z x) ⟨j,mem_image.mpr ⟨i,m,rfl⟩⟩)
  have off : 0 < finrank F (away c R) := by
    have l : U.card ≤ finrank F (confined (relations c S) U) + finrank F (away c R) :=
      Weak.Fifteen.Frame.split_limit q i
    have := group_rank c U
    omega
  let l := (LinearMap.proj i).comp r
  let L := l.ker.map H.subtype
  have fit : Fits a L R := by
    rintro _ ⟨y,hy,rfl⟩ k no
    by_cases m : k ∈ S
    · let t : S := ⟨k,m⟩
      have same : Same r i t := by
        by_contra miss
        exact no (mem_image.mpr ⟨t,mem_compl.mpr fun z => miss (mem_filter.mp z).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact on_actual s y k m
  apply height_drop (show L ≤ H from H.map_subtype_le _) _ (fun z eq => ⟨z,eq,rfl⟩)
  have := (neighbour_caps e fit).2
  have t := (rectangle (away c R)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega
end

-- ShortFourSides
/-! Any partition respecting the labels separates the two opposite ranks. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

omit [Fintype I] in
theorem separate {r : H →ₗ[F] (S → F)} (q : relations c S ≤ pieces r (relations c S))
    {U : Finset I} (le : U ⊆ S) (closed : ∀ i j : S, Same r i j → i.val ∈ U → j.val ∈ U) :
    16 ≤ finrank F (away c U) + finrank F (away c (S \ U)) := by
  let A := univ.filter fun i : S => i.val ∈ U
  let J := relations c S
  have sub : pieces r J ≤ confined J A ⊔ confined J Aᶜ := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,j,z⟩
    by_cases t : j.val ∈ U
    · refine (le_sup_left : confined J A ≤ _)
        (confine_iff.mpr ⟨m,fun k nk => z k ?_⟩)
      exact fun f => nk (mem_filter.mpr ⟨mem_univ _,closed j k f t⟩)
    refine (le_sup_right : confined J Aᶜ ≤ _)
      (confine_iff.mpr ⟨m,fun k nk => z k ?_⟩)
    have y := (mem_filter.mp (not_not.mp (mt mem_compl.mpr nk))).2
    exact fun f => t (closed k j (fun v => (f v).symm) y)
  have one : A.image Subtype.val = U := by
    ext i
    exact ⟨fun m => by obtain ⟨j,t,rfl⟩ := mem_image.mp m;exact (mem_filter.mp t).2,
      fun m => mem_image.mpr ⟨⟨i,le m⟩,mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩⟩
  have two : Aᶜ.image Subtype.val = S \ U := by
    ext i
    constructor
    · intro m
      obtain ⟨j,t,rfl⟩ := mem_image.mp m
      exact mem_sdiff.mpr ⟨j.property,fun y => mem_compl.mp t (mem_filter.mpr ⟨mem_univ _,y⟩)⟩
    intro m
    obtain ⟨x,y⟩ := mem_sdiff.mp m
    exact mem_image.mpr ⟨⟨i,x⟩,mem_compl.mpr fun t => y (mem_filter.mp t).2,rfl⟩
  have p := Submodule.finrank_mono (q.trans sub)
  have o := Submodule.finrank_sup_add_finrank_inf_eq (confined J A) (confined J Aᶜ)
  have z := relations_low c S
  have g := group_rank c A
  have k := group_rank c Aᶜ
  rw [one] at g
  rw [two,card_compl,Fintype.card_coe] at k
  have x := ((readAt U).comp c).finrank_range_add_finrank_ker
  have y := ((readAt (S \ U)).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at x y
  unfold away
  unfold J at p o
  omega
end

-- ShortFourPart
/-! The two sides must consume complementary dimensions of the output space. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open Block
variable {L R : Space} {U : Finset I}

omit [Fintype I] in
theorem closed_part (s : IsSupport (a.domRestrict H) S) (sub : H ≤ L ⊔ R)
    (l : L ≤ H) (left : Fits a L U) (right : Fits a R (S \ U)) :
    ∀ i j : S, Same (project a H S) i j → i.val ∈ U → j.val ∈ U := by
  intro i j same m
  by_contra no
  obtain ⟨z,hz⟩ := (s _).mp i.property
  obtain ⟨x,hx,y,hy,eq⟩ := Submodule.mem_sup.mp (sub z.property)
  have v : a x i.val = a x j.val := same ⟨x,l hx⟩
  apply hz
  change a z.val i.val = 0
  rw [← eq,map_add,Pi.add_apply,v,left x hx _ no,
    right y hy _ (fun h => (mem_sdiff.mp h).2 m),add_zero]

theorem height_part (hu : u ≠ 0) (h : height H = 4) (sub : H ≤ P.map (ruling u) ⊔ R) :
    finrank F P ≤ height (P.map (ruling u)) ∧ 4 ≤ finrank F P + height R := by
  obtain ⟨i,n⟩ := Function.ne_iff.mp hu
  have t : u i = 1 := (binary_scalar _).resolve_left n
  have le : P ≤ Out (P.map (ruling u)) := by
    intro x hx
    have z := values (P.map (ruling u)) ⟨ruling u x,⟨x,hx,rfl⟩⟩ (unit i)
    rw [mv_simple] at z
    simpa [dot,unit,t] using z
  refine ⟨(Submodule.finrank_mono le).trans_eq (out_dim _),?_⟩
  have z : height H ≤ finrank F ↥(P ⊔ Out R) := by
    apply height_le
    intro x hx v
    obtain ⟨_,⟨m,hm,rfl⟩,y,hy,rfl⟩ := Submodule.mem_sup.mp (sub hx)
    rw [show mv (ruling u m + y) v = mv (ruling u m) v + mv y v by
          ext; simp [mv,add_mul,sum_add_distrib],mv_simple]
    exact Submodule.mem_sup.mpr ⟨_,P.smul_mem _ hm,_,values R ⟨y,hy⟩ v,rfl⟩
  have q := Submodule.finrank_sup_add_finrank_inf_eq P (Out R)
  rw [out_dim] at q
  omega
end

-- ShortFourImpossible
/-! Both possible partitions of a short four-space violate an opposite support bound. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem no_part (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (s : IsSupport (a.domRestrict (part a S)) S) (h : height (part a S) = 4)
    (d : finrank F (part a S) = 4) (lo : 21 ≤ S.card) (up : S.card ≤ 22)
    (q : relations c S ≤ pieces (project a (part a S) S) (relations c S))
    {U : Finset I} (le : U ⊆ S) (hu : u ≠ 0) (p : 2 ≤ finrank F P)
    (fit : ∀ x : P, onSet U (a (ruling u x.val)))
    (sub : part a S ≤ P.map (ruling u) ⊔ (part a S ⊓ part a (S \ U))) : False := by
  let L := P.map (ruling u)
  let R := part a S ⊓ part a (S \ U)
  have left : Fits a L U := by
    rintro _ ⟨x,hx,rfl⟩
    exact fit ⟨x,hx⟩
  have right : Fits a R (S \ U) := fun x hx => inside_fit _ _ _ hx.2
  have inc : L ≤ part a S := (in_short left).trans (part_le a le)
  have l := separate q le (closed_part s sub inc left right)
  obtain ⟨m,r⟩ := height_part hu h sub
  have x := (neighbour_caps e left).2
  have y := (neighbour_caps e right).2
  have a₁ := (rectangle (away c U)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have a₂ := (rectangle (away c (S \ U))).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have c₁ := card_le_card le
  have c₂ := card_sdiff_of_subset le
  have v := card_le_univ U
  have z := card_le_univ (S \ U)
  unfold L at x
  unfold R at y
  have small : finrank F P ≤ 3 := by
    by_contra! big
    have c₃ := P.finrank_le.trans vdim.le
    have dp : finrank F P = 4 := by omega
    have := (FullSupport.full23 e.cycle.cycle n u hu).1 P dp U fit
    omega
  by_cases case₂ : finrank F P = 2
  · have pc := (block_table e n).2.2
    have t := (pc _ _ (off_fit c U) (.inl (by omega))).eighth (by omega)
    have j := (pc _ _ (off_fit c (S \ U)) (.inl (by omega))).eighth (by omega)
    rw [card_compl] at t j
    omega
  have dp : finrank F P = 3 := by omega
  have t := (triples18 e.cycle.cycle n u hu).1 P dp U fit
  have j := full_off e.cycle (off_fit c U) (by omega) (by omega)
  rw [card_compl] at j
  change 28 ≤ Fintype.card I - U.card + finrank F (part a U) at j
  have eq := Submodule.eq_of_le_of_finrank_le (part_le a le) (by omega)
  have hh := (neighbour_caps e (inside_fit a U)).2
  change height (part a U) + _ ≤ 4 at hh
  rw [eq] at hh
  omega
end

-- ShortFourDone
/-! Four dimensions in a full neighbour require at least twenty-three positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem four23 (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (d : 4 ≤ finrank F (part a S)) : 23 ≤ S.card := by
  by_contra! small
  obtain ⟨U,t,le⟩ := trim (inside_fit a S)
  have eq : part a S = part a U := le_antisymm
    (in_short (show Fits a (part a S) U from fun x hx => on_actual t ⟨x,hx⟩)) (part_le a le)
  change IsSupport (a.domRestrict (part a S)) U at t
  rw [eq] at d t
  have up : U.card ≤ 22 := (card_le_card le).trans (by omega)
  obtain ⟨w,h,lo,_⟩ := height_four e n hu f (le.trans st) up t d
  have sm := ((block_table e n).1 _ _ (inside_fit a U) (.inl w.le)).fifth
  have dim : finrank F (part a U) = 4 := by
    by_contra ne
    have m := sm (show 5 ≤ finrank F (part a U) by omega)
    omega
  have q := split22 e n hu f (le.trans st) up t d
  have z := weak_labels e act t h q
  obtain ⟨v,hv,L,p,J,l,fit,_,sub⟩ := Edge.row_bucket_of_weak e z t h w dim
  exact no_part e n t h dim lo up q l hv p fit sub

theorem at_most_three (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (sm : S.card ≤ 22) : finrank F (part a S) ≤ 3 := by
  by_contra! big
  have := four23 e n act hu f st big
  omega
end

-- ShortFourDistance
/-! Every nonzero projected word sees at least five dimensions in the full neighbour. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem remaining21 (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (j : Joint b P Tᶜ J) (ne : J.Nonempty) : (Tᶜ ∪ J)ᶜ.card ≤ 21 := by
  have h := f.estimates
  have long : 28 ≤ Tᶜᶜ.card := by rw [compl_compl]; exact (show 28 ≤ 33 by decide).trans (Puncture.length33 e n hu f)
  have bd := remaining e n hu f.plane f.kept h long f.height_eq.ge j ne
  have st : (Tᶜ ∪ J)ᶜ ⊆ T := (compl_subset_compl.mpr subset_union_left).trans_eq (compl_compl T)
  have d := at_most_three e n act hu f st bd
  rw [part,compl_compl] at d
  obtain ⟨_,hc,l,m⟩ := j.losses_of e hu f.kept h.orthogonal f.plane ne
  have z := ((block_table e n).2.2 _ _ (off_fit c (Tᶜ ∪ J)) (.inr hc)).fifth
  have := h.budget
  rw [card_compl,card_union_of_disjoint j.disjoint] at bd z ⊢
  omega

theorem higher21 (e : Exact a b c) (n : Fintype.card I ≤ 42) (act : ∀ i, ∃ x, c x i ≠ 0)
    (hu : u ≠ 0) (F0 : FullCase a b c u P T)
    {L : Space} (inc : L ≤ intoP P) :
    Lower (project b L T).range.subtype 1 (T.card - 21) := by
  intro U d W f
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun z => by rw [z,finrank_bot] at d; omega)
  obtain ⟨y,hy⟩ := x.property
  let J := univ.filter fun i => i ∈ T ∧ b y.val i ≠ 0
  have j : Joint b P Tᶜ J := Joint.single (inc y.property) (fun i => by simp [J])
  have ne : J.Nonempty := by
    by_contra empty
    apply nx
    apply Subtype.ext
    rw [← hy]
    ext i
    exact of_not_not fun q => empty ⟨i.val,mem_filter.mpr
      ⟨mem_univ _,i.property,q⟩⟩
  have sub : J ⊆ W.image Subtype.val := by
    intro i m
    obtain ⟨_,hi,nz⟩ := mem_filter.mp m
    let z : ↥(T) := ⟨i,hi⟩
    refine mem_image.mpr ⟨z,?_,rfl⟩
    have v : onSet W x.val := f ⟨x,hx⟩
    rw [← hy] at v
    exact of_not_not fun q => nz (v z q)
  have bound := remaining21 e n act hu F0 j ne
  rw [card_compl,card_union_of_disjoint j.disjoint] at bound
  rw [card_compl] at bound
  have := card_le_univ T
  have := (card_le_card sub).trans card_image_le
  omega
end

end Audit43.Binary.Eight.Early.ShortFour
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Block WideGrowth

-- EqCaps
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

structure Caps (a : M →ₗ[F] (I → F)) : Prop where
  active : ∀ i, ∃ x, a x i ≠ 0
  planes : ∀ v : V, v ≠ 0 → Lower (a.comp (ruling v)) 2 13 ∧
    Lower (a.comp (imageRuling v)) 2 13
  full : ∀ v : V, v ≠ 0 → Lower (a.comp (ruling v)) 4 24 ∧
    Lower (a.comp (imageRuling v)) 4 24

omit [Fintype I] in
theorem Caps.flip (r : Caps a) : Caps (a.comp transpose4) where
  active i := by
    obtain ⟨x,h⟩ := r.active i
    exact ⟨transpose4 x,h⟩
  planes v m := by rw [flip_row,flip_col]; exact (r.planes v m).symm
  full v m := by rw [flip_row,flip_col]; exact (r.full v m).symm

structure Setting (a b c : M →ₗ[F] (I → F)) : Prop where
  exact : Exact a b c
  n : Fintype.card I ≤ 42
  left : Caps a
  middle : Caps b
  right : Caps c

theorem Setting.cycle (r : Setting a b c) : Setting b c a :=
  ⟨r.exact.cycle,r.n,r.middle,r.right,r.left⟩

theorem Setting.reverse (r : Setting a b c) :
    Setting (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) :=
  ⟨r.exact.reverse,r.n,r.right.flip,r.middle.flip,r.left.flip⟩

theorem Setting.thin (r : Setting a b c) (fit : Fits b H S)
    (sm : width H ≤ 1 ∨ height H ≤ 1) : finrank F H ≤ 4 ∧
    (2 ≤ finrank F H → 13 ≤ S.card) ∧ (3 ≤ finrank F H → 18 ≤ S.card) ∧
    (4 ≤ finrank F H → 24 ≤ S.card) := by
  have bound {a b c : M →ₗ[F] (I → F)} {H : Space} (p : Setting a b c)
      (f : Fits b H S) (w : width H ≤ 1) : finrank F H ≤ 4 ∧
      (2 ≤ finrank F H → 13 ≤ S.card) ∧ (3 ≤ finrank F H → 18 ≤ S.card) ∧
      (4 ≤ finrank F H → 24 ≤ S.card) := by
    have use (i : ℕ) (m : ℕ) (l : ∀ v : V, v ≠ 0 → Lower (b.comp (ruling v)) i m)
        (non : 0 < i) (d : i ≤ finrank F H) : m ≤ S.card := by
      obtain ⟨L,le,ld⟩ := take_dim H d
      obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
      exact l v nv Q (dq.trans ld) S (fun z => f _ (le (inc z)))
    exact ⟨(rectangle H).trans (Nat.mul_le_mul w (Eighteen.area H).2),
      use 2 13 (fun v n => (p.middle.planes v n).1) (by decide),
      use 3 18 (fun v n => (Advance.triples18 p.exact p.n v n).1) (by decide),
      use 4 24 (fun v n => (p.middle.full v n).1) (by decide)⟩
  rcases sm with h|h
  · exact bound r fit h
  have q := bound r.reverse (fits_flip fit) h
  rwa [dim_rev] at q

theorem Setting.not_full (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (h : height H = 4) (w : width H = 2) (d : finrank F H = 4)
    (bd : S.card + 4 * width H + finrank F (away b S) ≤ 32) :
    21 ≤ S.card := by
  obtain ⟨v,nv,P,p,T,t,f,k⟩ := row_bucket r.exact r.right.active s h w d bd
  let K := H ⊓ part a (S \ T)
  have fit : Fits a K (S \ T) := fun x hx => inside_fit _ _ _ hx.2
  have sm : width K ≤ 2 := (width_mono inf_le_left).trans w.le
  have m := (block_table r.exact r.n).1 K _ fit (.inl sm)
  have u := m.first
  have l := m.second
  rw [card_sdiff_of_subset t] at u l
  have len (i z : ℕ) (b : Lower (a.comp (ruling v)) i z) (hi : i ≤ finrank F P) :
      z ≤ T.card := by
    obtain ⟨Q,o,q⟩ := take_dim P hi
    exact b Q q T (fun x => f ⟨x.val,o x.property⟩)
  have h2 := len _ _ (r.left.planes v nv).1 p
  have h3 := len _ _ (Advance.triples18 r.exact.cycle.cycle r.n v nv).1
  have h4 := len _ _ (r.left.full v nv).1
  have := card_le_card t
  change 4 ≤ finrank F P + finrank F K at k
  omega
end

-- EqFour
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Setting.four_side (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (w : width H ≤ 2) (d : 4 ≤ finrank F H) : 21 ≤ S.card := by
  have f : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  obtain ⟨pa,pb,pc⟩ := block_table r.exact r.n
  have hi := pa H S f (.inl w)
  have lo := hi.fourth d
  by_contra! m
  have nd : finrank F H = 4 := by have := hi.fifth; omega
  have w2 : width H = 2 := by
    by_contra y
    have := (r.cycle.cycle.thin f (.inl (by omega))).2.2.2 d
    omega
  have h2 : 2 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  have size := card_compl S
  have n := r.n
  obtain ⟨bw,cw⟩ := neighbour_caps r.exact f
  have b := pb _ _ (off_fit b S) (.inr (by omega))
  have b5 := b.fifth
  have b6 := b.sixth
  have c' := pc _ _ (off_fit c S) (.inl (by omega))
  have c5 := c'.fifth
  have c6 := c'.sixth
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 h2
  have y := actual_cost r.exact j s
  have c14 := k.2.2.2.2.2.1 d
  have c16 := k.2.2.2.2.2.2.1 d
  have h3 : 3 ≤ height H := by omega
  have hp := (r.cycle.thin (off_fit c S) (.inl (by omega))).2.2.2
  have h4 : height H = 4 := by omega
  have := r.not_full s h4 w2 nd (by omega)
  omega

theorem Setting.four (r : Setting a b c) (f : Fits a H S) (sm : width H ≤ 2 ∨ height H ≤ 2)
    (d : 4 ≤ finrank F H) : 21 ≤ S.card := by
  rcases sm with w|h
  · obtain ⟨T,t,m⟩ := trim f
    exact (r.four_side t w d).trans (card_le_card m)
  obtain ⟨T,t,m⟩ := trim (fits_flip f)
  exact (r.reverse.cycle.cycle.four_side t h (by rwa [dim_rev])).trans (card_le_card m)

theorem Setting.five_side (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (w : width H ≤ 2) (d : 5 ≤ finrank F H) : 24 ≤ S.card := by
  have f : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  have lo := ((block_table r.exact r.n).1 H _ f (.inl w)).fifth d
  have n := r.n
  have w2 : width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area H).2)
    omega
  have h3 : 3 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  obtain ⟨bw,cw⟩ := neighbour_caps r.exact f
  have high := r.cycle.four (off_fit b S) (.inr (by omega))
  have low := (r.cycle.thin (off_fit c S) (.inl (by omega))).2.2.2
  have size := card_compl S
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 (by omega)
  have y := actual_cost r.exact j s
  have c18 := k.2.2.2.2.2.2.2.1 d
  have c20 := k.2.2.2.2.2.2.2.2.1 d
  have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem Setting.five (r : Setting a b c) (f : Fits a H S) (sm : width H ≤ 2 ∨ height H ≤ 2)
    (d : 5 ≤ finrank F H) : 24 ≤ S.card := by
  rcases sm with w|h
  · obtain ⟨T,t,m⟩ := trim f
    exact (r.five_side t w d).trans (card_le_card m)
  obtain ⟨T,t,m⟩ := trim (fits_flip f)
  exact (r.reverse.cycle.cycle.five_side t h (by rwa [dim_rev])).trans (card_le_card m)
end

end Audit43.Binary.Eight.Early.Edge
end

-- EqSeven
noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Setting.seven (r : Setting a b c) (d : 7 ≤ finrank F H) (ht : height H ≤ 3)
    (fit : Fits c H T) : 24 ≤ T.card := by
  obtain ⟨U,s,sub⟩ := trim fit
  have f : Fits c H U := fun x m => on_actual s ⟨x,m⟩
  have n := r.n
  apply le_trans _ (card_le_card sub)
  by_contra! sm
  have h : height H = 3 := by
    by_contra p
    have := ((block_table r.exact n).2.2 _ _ f (.inr (show height H ≤ 2 by omega))).seventh d
    omega
  have dim : finrank F H = 7 := by
    by_contra p
    have := SquarePrice.eight26 r.exact n (by omega) ht f
    omega
  have wh : 3 ≤ width H := by have := rectangle H; rw [h] at this; omega
  have wide := (Eighteen.area H).1
  have cost : Cost H 22 := by
    by_cases p : width H = 4
    · exact weak (NarrowGrowth.wide23 H dim p h) (by decide)
    exact SquareGrowth.sq22 H d (by omega) h
  have k := Weak.basic_cost r.exact cost f
  have little : Uᶜ.card ≤ 20 := by rw [card_compl]; omega
  obtain ⟨z,g⟩ := neighbour_caps r.exact.cycle.cycle f
  have lb := (r.thin (off_fit b U) (.inl (by omega))).2.2.2
  by_cases w : width H = 4
  · have := (containing_cost r.exact.cycle.cycle (NarrowGrowth.wide23 H dim w h) f).2
    omega
  have la := (r.cycle.cycle.thin (off_fit a U) (.inr (by omega))).2.2.2
  have := actual_cost r.exact.cycle.cycle cost s
  omega

theorem Setting.force (r : Setting a b c) (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (lo : 18 ≤ S.card) (hi : S.card ≤ 19) : finrank F (away a S) = 3 := by
  have cap := triple_small r.exact r.n (fun v nv => (r.left.full v nv).1)
    (block_table r.exact r.n).2.2 hu s dp lo
  by_contra! bad
  have hr := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have := hr.budget
  have := r.n
  by_cases t : S.card = 19
  · have q := r.seven (H:=away c S) (by omega) hr.large_height (off_fit c S)
    rw [card_compl] at q
    omega
  have q := SquarePrice.eight26 r.exact r.n (H:=away c S) (by omega)
    hr.large_height (off_fit c S)
  rw [card_compl] at q
  omega

end Audit43.Binary.Eight.Early.Edge
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Block WideGrowth

-- EqFrame
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

structure Frame (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I)
     : Prop extends Setting a b c where
  nonzero : u ≠ 0
  dim : finrank F P = 3
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  size : 18 ≤ S.card
  small : S.card ≤ 20
  full : finrank F (away a S) = 3
  actual : IsSupport (a.domRestrict (away a S)) T

namespace Frame
theorem along (f : Frame a b c u P S T) : Along a c u P S :=
  ruling_neighbours f.exact f.nonzero (show 0 < finrank F P by rw [f.dim]; decide) f.supp

theorem width_small (f : Frame a b c u P S T) : width (away a S) ≤ 1 := by
  have := f.along.small_width
  have := f.dim
  omega

theorem subset (f : Frame a b c u P S T) : S ⊆ Tᶜ :=
  (f.along.actual f.actual).1

theorem short (f : Frame a b c u P S T) : T.card ≤ 24 := by
  have := card_le_card f.subset
  rw [card_compl] at this
  have := f.size
  have := f.n
  omega

theorem fits (f : Frame a b c u P S T) : Fits a (away a S) T :=
  fun x hx => on_actual f.actual ⟨x,hx⟩

theorem cap (f : Frame a b c u P S T) : finrank F (away a S) ≤ 3 :=
  triple_small f.exact f.n (fun v nv => (f.left.full v nv).1)
    (block_table f.exact f.n).2.2 f.nonzero f.supp f.dim f.size

theorem large (f : Frame a b c u P S T) : 25 ≤ S.card + finrank F (away c S) := by
  have := f.along.budget
  have := f.cap
  have := f.size
  omega

theorem tight (f : Frame a b c u P S T) : part a T = away a S := by
  exact le_antisymm (off_le a f.subset) (in_short f.fits)

theorem long (f : Frame a b c u P S T) : 18 ≤ T.card :=
  (f.cycle.cycle.thin f.fits (.inl f.width_small)).2.2.1 f.full.ge

theorem remains (f : Frame a b c u P S T) {K : Finset I} (m : S ⊆ K) (l : K.card ≤ 20) :
    3 ≤ height (away c K) := by
  by_contra! h
  have := grow_off c m
  have := f.large
  have := f.size
  have := f.n
  have k := card_le_card m
  have x := f.cycle.cycle.five (off_fit c K) (.inr (Nat.le_of_lt_succ h))
  have y := ((block_table f.exact f.n).2.2 _ _ (off_fit c K)
    (.inr (Nat.le_of_lt_succ h))).sixth
  rw [card_compl] at x y
  omega

theorem active (f : Frame a b c u P S T) : Active (Weak.labels a S T) :=
  fun i => (f.actual i).mp i.property

theorem all_allowed (f : Frame a b c u P S T) :
    (project b (intoP P) T).range ≤ Binary.allowed (Weak.labels a S T) (relations c T) := by
  rintro _ ⟨x,rfl⟩ y
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext; intro z
  have vanish : trABC y.val x.val z = 0 := by
    obtain ⟨v,hv⟩ := x.property
    let w (j : Fin 4) : orth (away a S) := ⟨(v j).val,f.along.orthogonal (v j).property⟩
    have eq : pack (away a S) w = x.val := hv
    rw [trace_cycle,← eq]
    exact Costing.vanish _ y w z
  let r (i : I) := a y.val i * b x.val i * c z i
  change (∑ i : T, r i) = 0
  rw [← sum_subtype T (fun _ => Iff.rfl),sum_subset (subset_univ T)]
  · exact (f.exact _ _ _).symm.trans vanish
  intro i _ m
  simp [r,f.fits y.val y.property i m]

end Frame
end

-- EqGuard
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

omit [Fintype I] in
theorem row_support {U : Space} (s : IsSupport (a.domRestrict U) T)
    (w : width U ≤ 1) (d : 0 < finrank F U) :
    ∃ v, v ≠ 0 ∧ ∃ L : Submodule F V, finrank F L = finrank F U ∧
    IsSupport ((a.comp (ruling v)).domRestrict L) T := by
  obtain ⟨v,hv,L,p,y⟩ := row_rep _ w d
  have inc : ((ruling v).domRestrict L).range ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact y x
  have eq := Submodule.eq_of_le_of_finrank_le inc (by
    rw [LinearMap.finrank_range_of_inj (ruling_inj hv L)]
    exact p.ge)
  refine ⟨v,hv,L,p,fun i => ?_⟩
  rw [s i]
  constructor
  · rintro ⟨x,m⟩
    obtain ⟨z,hz⟩ := eq.ge x.property
    exact ⟨z,by change a (((ruling v).domRestrict L) z) i ≠ 0; rw [hz]; exact m⟩
  rintro ⟨z,m⟩
  exact ⟨⟨_,y z⟩,m⟩

namespace Frame

theorem budget (f : Frame a b c u P S T) :
    28 ≤ T.card + finrank F (away b T) + finrank F (away c T) := by
  obtain ⟨v,_,L,_,s⟩ := row_support f.actual f.width_small (by rw [f.full]; decide)
  rw [add_right_comm]
  exact neighbours c a b f.exact.cycle.cycle v L T s

theorem guarded (f : Frame a b c u P S T) :
    finrank F (away c T) ≤ 3 ∧ (3 ≤ finrank F (away c T) → 22 ≤ Tᶜ.card) := by
  have h := (rectangle _).trans (Nat.mul_le_mul_right _ f.width_small)
  have q := behind f.exact f.fits (off_fit c T) (fun _ k l => mem_compl.mp l k)
  have d := f.full
  have thin : width (away c T) ≤ 1 := by omega
  have n := f.n
  have t := f.long
  have x := card_compl T
  refine ⟨?_,?_⟩
  · by_contra! big
    have r := full_off f.exact.cycle (off_fit c T) thin big
    rw [← part,f.tight,f.full] at r
    omega
  intro three
  obtain ⟨K,k,z⟩ := take_dim (away c T) three
  have fit : Fits c K Tᶜ := fun x m => off_fit c T _ (k m)
  obtain ⟨U,r,o⟩ := trim fit
  obtain ⟨v,nv,L,p,s⟩ := row_support r ((width_mono k).trans thin) (by omega)
  have low := (Advance.triples18 f.exact.cycle n v nv).1 L (p.trans z) U (on_actual s)
  have sm := triple_small f.exact.cycle n (fun v g => (f.middle.full v g).1)
    (block_table f.exact f.n).1 nv s (p.trans z) low
  have sh := ((ruling_neighbours f.exact.cycle nv (P:=L) (by omega) s).shorten o).2
  rw [← part,f.tight,d] at sh
  omega

theorem into (f : Frame a b c u P S T) : away b T ≤ intoP P := by
  have eq : P = orth (away a S) := by
    apply Submodule.eq_of_le_of_finrank_le f.along.orthogonal
    have := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    have := f.full
    have := dims (away a S)
    rw [f.dim]
    change finrank F (orth (away a S)) ≤ 3
    omega
  rw [eq]
  exact packed_off f.exact f.fits

theorem restrict_off (f : Frame a b c u P S T) :
    finrank F ↥(away b T ⊓ part b S) ≤ 3 := by
  have d := Submodule.finrank_mono (inf_le_inf f.into (le_refl (part b S)))
  rw [zero_messages f.exact f.nonzero f.supp
    (f.remains (Subset.refl S) f.small),LinearMap.finrank_range_of_inj
      (ruling_inj f.nonzero P),f.dim] at d
  exact d

end Frame
end

-- EqMiss
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}
theorem rate_three {D : Submodule F (I → F)} {U : Finset I}
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 3 ≤ s.card)
    (fit : ∀ x ∈ D, onSet U x) (n : 2 ≤ finrank F D) :
    3 + finrank F D ≤ U.card := by
  have one : Lower D.subtype 1 3 := by
    intro P d t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp
      (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have start : Lower D.subtype 2 5 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-3) at b; omega)
  have grow (k : ℕ) (d : 2 ≤ k) : Lower D.subtype k (3+k) := by
    induction k, d using Nat.le_induction with
    | base => exact start
    | succ k _ ih =>
      apply next_lower ih
      intro m a b
      by_contra! n
      rw [show m - (3+k) = 0 by omega,mul_zero] at b
      omega
  exact grow _ n ⊤ (finrank_top _ _) U (fun x => fit _ x.val.property)

namespace Frame

theorem distance (f : Frame a b c u P S T) {D : Finset I} (h : Joint b P S D)
    (ne : D.Nonempty) : 21 ≤ S.card + D.card := by
  have lo := h.height_drop f.exact f.nonzero f.supp ne
  have := grow_off c (show S ⊆ S ∪ D from subset_union_left)
  have := f.large
  have := f.n
  have := f.size
  have := card_pos.mpr ne
  have l := f.cycle.cycle.five (off_fit c (S ∪ D)) (.inr lo)
  rw [card_compl] at l
  rw [card_union_of_disjoint h.disjoint] at *
  omega

theorem code_distance (f : Frame a b c u P S T) (x : ↥(Sᶜ) → F)
    (m : x ∈ beta b P Sᶜ) (nz : x ≠ 0) (U : Finset ↥(Sᶜ)) (fit : onSet U x) : 21 ≤ S.card + U.card := by
  obtain ⟨w,rfl⟩ := m
  let D := univ.filter fun i => i ∉ S ∧ b w.val i ≠ 0
  have h : Joint b P S D := Joint.single w.property (by simp [D])
  have sub : D ⊆ U.image Subtype.val := by
    intro i mi
    obtain ⟨v,q⟩ := (mem_filter.mp mi).2
    let j : ↥(Sᶜ) := ⟨i,mem_compl.mpr v⟩
    exact mem_image.mpr ⟨j,of_not_not fun z => q (fit j z),rfl⟩
  have ne : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,mem_compl.mp i.property,hi⟩⟩
  exact (f.distance h ne).trans (Nat.add_le_add_left ((card_le_card sub).trans card_image_le) _)

theorem miss (f : Frame a b c u P S T)
    (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) :
    Tᶜ.card ≤ 19 ∧ finrank F (away c T) ≤ 2 ∧ 23 ≤ T.card := by
  let D := (project b (away b T) Sᶜ).range
  have sub : D ≤ beta b P Sᶜ := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,f.into v.property⟩,rfl⟩
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ T
  have fit (x : ↥(Sᶜ) → F) (m : x ∈ D) : onSet W x := by
    obtain ⟨v,rfl⟩ := m
    exact fun k nk => away_iff.mp v.property k.val
      (of_not_not fun n => nk (mem_filter.mpr ⟨mem_univ _,n⟩))
  have sz : W.card + S.card ≤ Tᶜ.card := by
    have t : W.image Subtype.val ⊆ Tᶜ \ S := by
      intro j m
      obtain ⟨x,mx,rfl⟩ := mem_image.mp m
      exact mem_sdiff.mpr ⟨mem_compl.mpr (mem_filter.mp mx).2,mem_compl.mp x.property⟩
    have := card_le_card t
    rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset f.subset] at this
    have h := card_le_card f.subset

    omega
  have bal : finrank F D + 3 ≥ finrank F (away b T) :=
    (project_balance b (away b T) Sᶜ).ge.trans (Nat.add_le_add_left f.restrict_off _)
  have two : S.card = 18 → 2 ≤ finrank F D → 3 + finrank F D ≤ W.card := by
    intro hi
    exact rate_three (D:=D) (fun x m e U z => by have := f.code_distance x (sub m) e U z; omega) fit
  have w : 1 ≤ finrank F D → 21 + finrank F D ≤ W.card + S.card + 1 := by
    have one : Lower D.subtype 1 (21-S.card) := by
      intro P d t live
      have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp
        (show 0 < finrank F P by omega)
      obtain ⟨x,nx⟩ := exists_ne (0 : P)
      have := f.code_distance x.val.val (sub x.val.property) (fun e => nx (Subtype.ext (Subtype.ext e))) t (live x)
      omega
    have grow (k : ℕ) (d : 1 ≤ k) : Lower D.subtype k ((20-S.card)+k) := by
      induction k, d using Nat.le_induction with
      | base => rwa [show 20-S.card+1 = 21-S.card by have := f.small; omega]
      | succ k _ ih =>
        apply next_lower ih
        intro m a b
        by_contra! n
        rw [show m - (20-S.card+k) = 0 by omega,mul_zero] at b
        omega
    intro d
    have := grow _ d ⊤ (finrank_top _ _) W (fun x => fit _ x.val.property)
    omega
  have p := f.budget
  obtain ⟨k,l⟩ := f.guarded
  have := card_compl T
  have := card_le_univ T
  have := f.n
  omega
end Frame
end

-- EqWords
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem off (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) : Tᶜ.card ≤ 19 := (f.miss test).1

theorem restricted (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) :
    finrank F ↥(intoP P ⊓ away b T) = 3 := by
  have k := kept_of_subset f.supp f.subset
  have h := f.remains f.subset ((f.off test).trans (by decide))
  have z := zero_messages_of f.exact f.nonzero k h
  rw [part,compl_compl] at z
  rw [z,LinearMap.finrank_range_of_inj (ruling_inj f.nonzero P),f.dim]

theorem nine (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) :
    9 ≤ finrank F (Binary.allowed (Weak.labels a S T) (relations c T)) := by
  apply le_trans _ (Submodule.finrank_mono f.all_allowed)
  have d := project_balance b (intoP P) T
  rw [f.restricted test,intoP_dim,f.dim] at d
  omega

theorem projected (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) :
    finrank F (project b (intoP P) T).range = 9 := by
  have d := project_balance b (intoP P) T
  rw [f.restricted test,intoP_dim,f.dim] at d
  omega

theorem relation_cap (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) :
    16 + finrank F (relations c T) ≤ T.card + 2 := by
  have h := guards_bound ((readAt T).comp c) (relations c T).subtype (fun x z =>
    congrArg (fun f : D M => f z) (LinearMap.mem_ker.mp x.property))
  rw [Submodule.range_subtype,Fintype.card_coe] at h
  have d := ((readAt T).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at d
  have l := (f.miss test).2.1
  unfold away at l
  omega

theorem large_message (f : Frame a b c u P S T)
    {x : T → F} (hx : x ∈ beta b P T) (nx : x ≠ 0) {s : Finset T} (m : onSet s x) :
    T.card + finrank F (confined (relations c T) s) ≤ s.card + 20 := by
  obtain ⟨w,rfl⟩ := hx
  let D := univ.filter fun i => i ∈ T ∧ b w.val i ≠ 0
  have h : Joint b P Tᶜ D := Joint.single w.property (by simp [D])
  have sub : D ⊆ s.image Subtype.val := by
    intro i mi
    obtain ⟨u,p⟩ := (mem_filter.mp mi).2
    exact mem_image.mpr ⟨⟨i,u⟩,of_not_not fun z => p (m ⟨i,u⟩ z),rfl⟩
  have live : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,i.property,hi⟩⟩
  let R := s.image Subtype.val
  have lo : height (away c (Tᶜ ∪ R)) ≤ 2 :=
    (height_mono (off_le c (union_subset_union (Subset.refl Tᶜ) sub))).trans
      (h.height_drop_of f.exact f.nonzero (kept_of_subset f.supp f.subset) live)
  have d : Disjoint Tᶜ R := by
    apply disjoint_left.mpr
    intro i a b
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    exact mem_compl.mp a j.property
  have n : 0 < s.card := by
    have := (card_pos.mpr live).trans_le (card_le_card sub)
    rwa [card_image_of_injective _ Subtype.val_injective] at this
  have len : (Tᶜ ∪ R)ᶜ.card = T.card - s.card := by
    rw [card_compl,card_union_of_disjoint d,card_compl]
    rw [show R.card = s.card from card_image_of_injective _ Subtype.val_injective]
    have := card_le_univ T
    omega
  have := f.large
  have := f.size
  have := grow_off c f.subset
  have := f.n
  have := card_le_univ T
  have := card_compl T
  have g : finrank F (confined (relations c T) s) +
      finrank F ((readAt R).comp c).range ≤ s.card := group_rank c s
  have := loss_le c Tᶜ R
  have := loss_eq c Tᶜ R

  have y := f.cycle.cycle.five (off_fit c (Tᶜ ∪ R)) (.inr lo)
  have z := f.cycle.cycle.four (off_fit c (Tᶜ ∪ R)) (.inr lo)
  rw [len] at y z
  have := f.short
  have := f.long
  have gpos : 1 ≤ finrank F (confined (relations c T) s) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    obtain ⟨v,hv⟩ := f.active i
    let y := Weak.labels a S T v * project b (intoP P) T w
    have live : y ∈ confined (relations c T) s :=
      confine_iff.mpr ⟨f.all_allowed ⟨w,rfl⟩ v,fun j z => mul_eq_zero_of_right _ (m j z)⟩
    have nz : y ≠ 0 := fun eq => mul_ne_zero hv
      (show project b (intoP P) T w i ≠ 0 from hi) (congrFun eq i)
    exact Nat.pos_of_ne_zero fun z => nz (show y ∈ (⊥ : Submodule F (T → F)) by
      rwa [Submodule.finrank_eq_zero.mp z] at live)
  omega

end Frame
end

end Audit43.Binary.Eight.Early.Edge
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- EqGroup
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame
theorem cut (f : Frame a b c u P S T) (i : T) :
    finrank F (part a (Weak.rest a S i)) = 2 ∧ width (part a (Weak.rest a S i)) ≤ 1 := by
  have sub : part a (Weak.rest a S i) ≤ away a S := by
    apply off_le
    intro j m
    apply mem_compl.mpr
    intro e
    obtain ⟨v,_,rfl⟩ := mem_image.mp e
    exact mem_compl.mp (f.subset m) v.property
  have lt : part a (Weak.rest a S i) < away a S := by
    refine lt_of_le_of_ne sub ?_
    obtain ⟨x,hx⟩ := f.active i
    intro eq
    apply hx
    apply inside_fit a (Weak.rest a S i) _ (show x.val ∈ part a (Weak.rest a S i) by rw [eq]; exact x.property)
    intro m
    obtain ⟨j,hj,e⟩ := mem_image.mp m
    rw [show j = i from Subtype.ext e] at hj
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩)
  let l := (LinearMap.proj i).comp (Weak.labels a S T)
  have lo : l.ker.map (away a S).subtype ≤ part a (Weak.rest a S i) := by
    apply in_short
    rintro _ ⟨y,hy,rfl⟩ j n
    by_cases m : j ∈ T
    · let k : T := ⟨j,m⟩
      have same : Same (Weak.labels a S T) i k := by
        by_contra no
        exact n (mem_image.mpr ⟨k,mem_compl.mpr fun q => no (mem_filter.mp q).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact f.fits y.val y.property j m
  refine ⟨?_,(width_mono sub).trans f.width_small⟩
  have bd := Submodule.finrank_mono lo
  rw [Submodule.finrank_map_subtype_eq] at bd
  have := Submodule.finrank_lt_finrank_of_lt lt
  have q := f.full
  have d : finrank F l.range + finrank F l.ker = 3 := l.finrank_range_add_finrank_ker.trans q
  have r : finrank F l.range ≤ 1 := l.range.finrank_le.trans_eq (Module.finrank_self _)
  have start : 2 ≤ finrank F l.ker := by omega
  have := start.trans bd
  omega

theorem activated (f : Frame a b c u P S T) (i : T) (k : I) (hk : k ∈ Weak.rest a S i) :
    ∃ z ∈ part a (Weak.rest a S i), a z k ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  have diff : ¬Same (Weak.labels a S T) i v :=
    fun h => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨x,hx,m⟩ := separate f.active diff
  refine ⟨x.val,away_iff.mpr ?_,fun z => one_ne_zero (m.symm.trans z)⟩
  intro j n
  by_cases t : j ∈ T
  · have e : Same (Weak.labels a S T) i ⟨j,t⟩ := by
      by_contra no
      exact mem_compl.mp n (mem_image.mpr ⟨⟨j,t⟩,mem_compl.mpr fun r => no (mem_filter.mp r).2,rfl⟩)
    exact (e x).symm.trans hx
  exact f.fits x.val x.property j t

theorem on_rest (f : Frame a b c u P S T) (i : T) :
    28 ≤ (Weak.rest a S i).card + finrank F (away b (Weak.rest a S i)) + finrank F (away c (Weak.rest a S i)) := by
  let R := Weak.rest a S i
  obtain ⟨d,w⟩ := f.cut i
  obtain ⟨v,hv,L,p,s⟩ := row_rep _ w (by omega)
  have inc : ((ruling v).domRestrict L).range ≤ part a R := by
    rintro _ ⟨x,rfl⟩
    exact s x
  have eq := Submodule.eq_of_le_of_finrank_le inc (by
    rw [LinearMap.finrank_range_of_inj (ruling_inj hv L)]
    exact p.ge)
  have t : IsSupport ((a.comp (ruling v)).domRestrict L) R := by
    intro k
    constructor
    · intro m
      obtain ⟨x,g,q⟩ := f.activated i k m
      obtain ⟨y,rfl⟩ := eq.ge g
      exact ⟨y,q⟩
    rintro ⟨x,n⟩
    exact of_not_not fun h => n (inside_fit a R _ (s x) k h)
  have := neighbours c a b f.exact.cycle.cycle v L R t
  rw [add_right_comm]
  exact this

theorem into_rest (f : Frame a b c u P S T) (i : T) : away b (Weak.rest a S i) ≤ intoP P := by
  let K := part a (Weak.rest a S i)
  have sub : K ≤ away a S := by
    apply off_le
    intro j m
    apply mem_compl.mpr
    intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact mem_compl.mp (f.subset m) v.property
  have eq : P = orth K := by
    apply Submodule.eq_of_le_of_finrank_le (f.along.orthogonal.trans (orth_anti sub))
    have := (rectangle K).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    have : finrank F K = 2 := (f.cut i).1
    have := dims K
    rw [f.dim]
    change finrank F (orth K) ≤ 3
    omega
  have p : away b (Weak.rest a S i) ≤ (pack K).range := packed_off f.exact (inside_fit a _)
  rw [eq]
  exact p

theorem rest_cap (f : Frame a b c u P S T) (i : T) :
    13 ≤ (Weak.rest a S i).card ∧ width (away c (Weak.rest a S i)) ≤ 2 := by
  obtain ⟨d,w⟩ := f.cut i
  have h := (rectangle _).trans (Nat.mul_le_mul_right _ w)
  have q := behind f.exact (inside_fit a (Weak.rest a S i)) (off_fit c (Weak.rest a S i))
    (fun _ k l => mem_compl.mp l k)
  exact ⟨(f.cycle.cycle.thin (inside_fit a (Weak.rest a S i)) (.inl w)).2.1 d.ge,
    by unfold part at d h; omega⟩

end Frame
end

-- EqTariff
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Setting.tariff_actual (r : Setting a b c) (s : IsSupport (a.domRestrict H) T)
    (w : width H ≤ 2) (q : finrank F (away b T) + T.card ≤ 23) (m : T.card ≤ 21)
    (d : 4 ≤ finrank F H) : False := by
  have fit : Fits a H T := fun x n => on_actual s ⟨x,n⟩
  have low := r.four fit (.inl w) d
  have wide : width H = 2 := by
    by_contra z
    have := (r.cycle.cycle.thin fit (.inl (by omega))).2.2.2 d
    omega
  have two : 2 ≤ height H := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
    omega
  obtain ⟨k,p,a⟩ := flipped_rate (H:=H) (by omega) wide two
  have f := a.2.2.2.2.2.1 d
  have y := a.2.2.2.2.2.2.1 d
  have t := (containing_cost r.exact p fit).1
  have bound := actual_cost r.exact p s
  have h := (neighbour_caps r.exact fit).2
  have u := r.cycle.cycle.five (off_fit c T) (.inl (by omega))
  have := card_compl T
  have := r.n
  omega

theorem Setting.tariff_high (r : Setting a b c) (s : IsSupport (a.domRestrict H) T)
    (w : width H ≤ 2) (d : 5 ≤ finrank F H) :
    27 ≤ finrank F (away b T) + T.card ∧
    (6 ≤ finrank F H → 27 ≤ T.card →
      30 ≤ finrank F (away b T) + T.card) := by
  have fit : Fits a H T := fun x n => on_actual s ⟨x,n⟩
  have low := r.five fit (.inl w) d
  have n := r.n
  have wide : width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have h3 : 3 ≤ height H := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
    omega
  obtain ⟨k,p,a⟩ := flipped_rate (H:=H) (by omega) wide (by omega)
  have m18 := a.2.2.2.2.2.2.2.1 d
  have m20 := a.2.2.2.2.2.2.2.2.1 d
  have q20 := a.2.2.2.2.2.2.2.2.2.1
  have m22 := a.2.2.2.2.2.2.2.2.2.2.1
  have bb := actual_cost r.exact p s
  have hc := (neighbour_caps r.exact fit).2
  obtain ⟨_,_,z3,z4⟩ := r.cycle.thin (off_fit c T) (.inl (by omega))
  have := card_compl T
  have := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega
end

-- EqSizes
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem tariff (f : Frame a b c u P S T) (i : T) :
    let R := Weak.rest a S i
    let e := finrank F (away c R)
    (4 ≤ e → 22 ≤ Rᶜ.card) ∧ (5 ≤ e → 25 ≤ Rᶜ.card) ∧
    (6 ≤ e → 28 ≤ Rᶜ.card) ∧ (7 ≤ e → 29 ≤ Rᶜ.card) ∧ e ≤ 7 := by
  intro R e
  have dim : finrank F (away a Rᶜ) = 2 := (f.cut i).1
  have w := (f.rest_cap i).2
  obtain ⟨U,s,p⟩ := trim (off_fit c R)
  have z := grow_off a p
  have t := card_le_card p
  have low := (block_table f.exact f.n).2.2 (away c R) U
    (fun x m => on_actual s ⟨x,m⟩) (.inl w)
  have l := low.sixth
  have l7 := low.seventh
  have l8 := low.eighth
  have r : 13 ≤ R.card := (f.rest_cap i).1
  have := card_compl R
  have := f.n
  change width (away c R) ≤ 2 at w
  unfold e
  refine ⟨?_,?_,?_,by omega,by omega⟩
  · intro d
    by_contra! bad
    exact f.cycle.cycle.tariff_actual s w (by omega) (by omega) d
  · intro d
    have := (f.cycle.cycle.tariff_high s w d).1
    omega
  intro d
  have := (f.cycle.cycle.tariff_high s w (by omega)).2 d (l d)
  omega

theorem local_eq (f : Frame a b c u P S T) (i : T) :
    let R := Weak.rest a S i
    let L := confined (beta b P T) (group (Weak.labels a S T) i)
    finrank F (away b R) = finrank F L + finrank F (away b T) := by
  intro R L
  have eq : (project b (away b R) T).range = L := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      refine confine_iff.mpr ⟨⟨⟨x.val,f.into_rest i x.property⟩,rfl⟩,fun j hj => ?_⟩
      exact away_iff.mp x.property _ (mem_image.mpr ⟨j,mem_compl.mpr hj,rfl⟩)
    intro y m
    obtain ⟨⟨x,rfl⟩,t⟩ := confine_iff.mp m
    have p : x.val ∈ away b R := by
      apply away_iff.mpr
      rintro j n
      obtain ⟨v,hv,rfl⟩ := mem_image.mp n
      exact t _ (mem_compl.mp hv)
    exact ⟨⟨x.val,p⟩,rfl⟩
  have rest : R ⊆ T := by
    intro j n
    obtain ⟨v,_,rfl⟩ := mem_image.mp n
    exact v.property
  have d := project_balance b (away b R) T
  rw [eq,inf_eq_right.mpr (off_le b rest)] at d
  exact d.symm

theorem local_small (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) (i : T) :
    let R := Weak.rest a S i
    let L := confined (beta b P T) (group (Weak.labels a S T) i)
    finrank F (away b R) = finrank F L + 3 := by
  have e := f.restricted test
  rw [inf_eq_right.mpr f.into] at e
  exact (f.local_eq i).trans (by rw [e])

theorem pay_local (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) (i : T) :
    let R := Weak.rest a S i
    let d := finrank F (confined (beta b P T) (group (Weak.labels a S T) i))
    25 ≤ R.card + d + finrank F (away c R) := by
  intro R d
  have e : 28 ≤ R.card + finrank F (away b R) + finrank F (away c R) := f.on_rest i
  have z : finrank F (away b R) = d + 3 := f.local_small test i
  omega

end Frame
end

-- EqLocal
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem group_rel (f : Frame a b c u P S T) (i : T) :
    confined (beta b P T) (group (Weak.labels a S T) i) ≤
      confined (relations c T) (group (Weak.labels a S T) i) := by
  intro x m
  obtain ⟨h,g⟩ := confine_iff.mp m
  refine confine_iff.mpr ⟨?_,g⟩
  obtain ⟨v,nv⟩ := f.active i
  have k := (binary_scalar _).resolve_left nv
  have q := f.all_allowed h v
  have eq : Weak.labels a S T v * x = x := by
    funext j
    rw [Pi.mul_apply]
    by_cases t : j ∈ group (Weak.labels a S T) i
    · rw [← (mem_filter.mp t).2 v,k,one_mul]
    rw [g j t,mul_zero]
  exact eq ▸ q

theorem residual (f : Frame a b c u P S T) (i : T) :
    let R := Weak.rest a S i
    let d := finrank F (confined (beta b P T) (group (Weak.labels a S T) i))
    7 + R.card + d ≤ 24 + finrank F (part c R) := by
  intro R d
  let G := group (Weak.labels a S T) i
  let D := G.image Subtype.val
  have sub : Rᶜ ⊆ Tᶜ ∪ D := by
    intro j m
    by_cases t : j ∈ T
    · have g : (⟨j,t⟩ : T) ∈ G := by
        by_contra ng
        exact mem_compl.mp m (mem_image.mpr ⟨⟨j,t⟩,mem_compl.mpr ng,rfl⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,g,rfl⟩)
    exact mem_union_left _ (mem_compl.mpr t)
  have q := Submodule.finrank_mono (off_le c sub)
  have b := loss_le c Tᶜ D
  have e := loss_eq c Tᶜ D
  have u := grow_off c f.subset
  have h : d ≤ finrank F (confined (relations c T) G) := Submodule.finrank_mono (f.group_rel i)
  have g : finrank F (confined (relations c T) G) +
      finrank F ((readAt D).comp c).range ≤ G.card := group_rank c G
  have z : R.card + G.card = T.card := rest_size _ _ _
  have := f.size
  have := f.large
  have := f.n
  have := card_compl T
  have := card_le_univ T
  unfold part
  omega

theorem not_twenty (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) (i : T) :
    let R := Weak.rest a S i
    let d := finrank F (confined (beta b P T) (group (Weak.labels a S T) i))
    R.card + d ≠ 20 := by
  intro R d eq
  have fee : 25 ≤ R.card + d + finrank F (away c R) := f.pay_local test i
  have t : 5 ≤ finrank F (away c R) → 25 ≤ Rᶜ.card := (f.tariff i).2.1
  have len := t (by omega)
  have := card_compl R
  have := f.n
  have p : 7 + R.card + d ≤ 24 + finrank F (part c R) := f.residual i
  unfold part at p
  have h : 2 ≤ height (part c R) := by
    by_contra! bad
    have := (f.cycle.thin (inside_fit c R) (.inr (Nat.le_of_lt_succ bad))).2.2.1
    omega
  have up := behind f.exact.cycle.cycle (inside_fit c R) (off_fit b R)
    (fun _ m z => mem_compl.mp z m)
  have w : width (away b R) ≤ 2 := by unfold part at h; omega
  have a : finrank F (away b R) = d + 3 := f.local_small test i
  have b' := ((block_table f.exact f.n).2.1 _ _ (off_fit b R) (.inl w)).sixth
  have s : height (away b R) ≤ 3 :=
    (height_mono (f.into_rest i)).trans ((intoP_height P).trans f.dim.le)
  have := (rectangle (away b R)).trans (Nat.mul_le_mul w s)
  omega

end Frame
end

-- EqCapacity
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame
theorem local_cap (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) (i : T) :
    let G := group (Weak.labels a S T) i
    let d := finrank F (confined (beta b P T) G)
    d ≤ 6 ∧ (d = 0 → G.card ≤ 2) ∧ (1 ≤ d → 5 ≤ d) := by
  intro G d
  let R := Weak.rest a S i
  have r : R.card + G.card = T.card := rest_size _ _ _
  have n := f.n
  have t := f.short
  have l := (f.miss test).2.2
  have low : 13 ≤ R.card := (f.rest_cap i).1
  have fee : 25 ≤ R.card + d + finrank F (away c R) := f.pay_local test i
  have a : (4 ≤ finrank F (away c R) → 22 ≤ Rᶜ.card) ∧
      (5 ≤ finrank F (away c R) → 25 ≤ Rᶜ.card) ∧
      (6 ≤ finrank F (away c R) → 28 ≤ Rᶜ.card) ∧
      (7 ≤ finrank F (away c R) → 29 ≤ Rᶜ.card) ∧ finrank F (away c R) ≤ 7 := f.tariff i
  obtain ⟨a4,a5,a6,a7,last⟩ := a
  have sz := card_compl R
  by_cases z : d = 0
  · refine ⟨by omega,?_,by omega⟩
    intro _
    omega
  have live : confined (beta b P T) G ≠ ⊥ := fun h => z (Submodule.finrank_eq_zero.mpr h)
  obtain ⟨x,m,h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot live
  obtain ⟨b,t⟩ := confine_iff.mp m
  have lim := f.large_message b h t
  have y : d ≤ finrank F (confined (relations c T) G) := Submodule.finrank_mono (f.group_rel i)
  have q : R.card + d ≠ 20 := f.not_twenty test i
  omega
end Frame
end

-- EqPiece
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {X I : Type} [AddCommGroup X] [Module F X] [Fintype I]
    {r : X →ₗ[F] (I → F)} {B J : Submodule F (I → F)}

theorem one_large (n : finrank F B = 9)
    (cap : ∀ i, let G := group r i
                let d := finrank F (confined B G)
                d ≤ 6 ∧ (d = 0 → G.card ≤ 2) ∧ (1 ≤ d → 5 ≤ d)) :
    ∃ s, finrank F (confined B s) ≤ 6 ∧
      ∀ i, group r i ⊆ s ∨ (group r i).card ≤ 2 := by
  by_cases h : ∀ i, (group r i).card ≤ 2
  · refine ⟨∅,?_,fun i => .inr (h i)⟩
    have z : confined B ∅ = ⊥ := by
      apply bot_unique
      intro x m
      exact funext (fun i => (confine_iff.mp m).2 i (notMem_empty _))
    rw [z,finrank_bot]
    decide
  push Not at h
  obtain ⟨i,m⟩ := h
  refine ⟨group r i,(cap i).1,fun j => ?_⟩
  by_cases p : (group r j).card ≤ 2
  · exact .inr p
  left
  by_contra q
  have d : Disjoint (group r i) (group r j) := by
    apply disjoint_left.mpr
    intro k l v
    have ik : Same r i k := (mem_filter.mp l).2
    have jk : Same r j k := (mem_filter.mp v).2
    apply q
    intro t y
    have jt : Same r j t := (mem_filter.mp y).2
    exact mem_filter.mpr ⟨mem_univ _,fun z => (ik z).trans ((jk z).symm.trans (jt z))⟩
  have z := (union_size (J:=B) d).trans
    (Submodule.finrank_mono (show confined B (group r i ∪ group r j) ≤ B from inf_le_left))
  obtain ⟨_,a,b⟩ := cap i
  obtain ⟨_,c,g⟩ := cap j
  omega

theorem pieces_upper (s : Finset I) (small : finrank F (confined B s) ≤ 6)
    (n : finrank F B = 9) (inc : B ≤ Binary.allowed r J)
    (gr : ∀ i, group r i ⊆ s ∨ (group r i).card ≤ 2)
    (one : ∀ x ∈ piecesWords r J, ∀ y ∈ piecesWords r J,
      (used x).card ≤ 2 → (used y).card ≤ 2 → x = y) :
    finrank F (pieces r J) + 2 ≤ finrank F (Binary.allowed r J) := by
  let L := confined (pieces r J) s
  let W := {x | x ∈ piecesWords r J ∧ (used x).card ≤ 2}
  have lim : W.toFinset.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := Set.mem_toFinset.mp hx
    obtain ⟨c,d⟩ := Set.mem_toFinset.mp hy
    exact one x a y c b d
  have up : pieces r J ≤ L ⊔ Submodule.span F W := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,i,b⟩
    by_cases z : x = 0
    · rw [z]; exact Submodule.zero_mem _
    have hx : x ∈ piecesWords r J := ⟨a,z,i,fun j n =>
      b j (fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
    rcases gr i with t|t
    · exact (show L ≤ L ⊔ Submodule.span F W from le_sup_left)
        (confine_iff.mpr ⟨piece_mem hx,fun j n => b j (fun q =>
          n (t (mem_filter.mpr ⟨mem_univ _,q⟩)))⟩)
    have q : used x ⊆ group r i := fun j m =>
      of_not_not fun u => (mem_filter.mp m).2 (b j (fun v =>
        u (mem_filter.mpr ⟨mem_univ _,v⟩)))
    exact (show Submodule.span F W ≤ L ⊔ Submodule.span F W from le_sup_right)
      (Submodule.subset_span (show x ∈ W from ⟨hx,(card_le_card q).trans t⟩))
  have c : B ⊓ L ≤ confined B s := inf_le_inf le_rfl inf_le_right
  have b := (Submodule.finrank_mono c).trans small
  have d := Submodule.finrank_mono (sup_le inc
    (show L ≤ Binary.allowed r J from inf_le_left.trans piece_allowed))
  have x := Submodule.finrank_sup_add_finrank_inf_eq B L
  have y := Submodule.finrank_sup_add_finrank_inf_eq L (Submodule.span F W)
  have p := Submodule.finrank_mono up
  have k := (finrank_span_le_card (R:=F) W).trans lim
  omega
end

-- EqNineteen
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem only_one (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2)
    (x : T → F) (hx : x ∈ piecesWords (Weak.labels a S T) (relations c T))
    (y : T → F) (hy : y ∈ piecesWords (Weak.labels a S T) (relations c T))
    (sx : (used x).card ≤ 2) (sy : (used y).card ≤ 2) : x = y := by
  by_contra ne
  let L := pieces (Weak.labels a S T) (relations c T)
  let R := used x ∪ used y
  have dim : 2 ≤ finrank F (confined L R) := Weak.two_members hx.2.1 hy.2.1 ne
    (confine_iff.mpr ⟨piece_mem hx,fun i t => of_not_not fun z => t
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z⟩))⟩)
    (confine_iff.mpr ⟨piece_mem hy,fun i t => of_not_not fun z => t
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z⟩))⟩)
  have sub : L ≤ relations c T := Submodule.span_le.mpr fun _ e => e.1
  have inc := Submodule.finrank_mono (sup_le f.all_allowed
    (show confined L R ≤ _ from inf_le_left.trans piece_allowed))
  obtain ⟨_,_,_,_,_,_,z⟩ := systematic f.active (relations c T)
  have t := f.short
  have cap := f.relation_cap test
  have p : beta b P T ⊓ confined L R ≠ ⊥ := by
    intro h
    have d := Submodule.finrank_sup_add_finrank_inf_eq (beta b P T) (confined L R)
    rw [h,finrank_bot] at d
    unfold beta at d
    rw [(f.projected test)] at d
    omega
  obtain ⟨w,⟨m,n⟩,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot p
  have := f.large_message m nw (confine_iff.mp n).2
  have l := (f.miss test).2.2
  have hi : R.card ≤ 4 := (card_union_le _ _).trans (Nat.add_le_add sx sy)
  have := dim.trans (Submodule.finrank_mono (show confined L R ≤ confined (relations c T) R
    from inf_le_inf sub le_rfl))
  omega

theorem impossible (f : Frame a b c u P S T) (test : S.card = 18 ∨ finrank F (away c T) ≤ 2) : False := by
  obtain ⟨s,t,z⟩ := one_large (f.projected test) (f.local_cap test)
  have q := pieces_upper s t (f.projected test) f.all_allowed z (f.only_one test)
  have p := f.relation_cap test
  have := f.short
  have := f.nine test
  have := one_defect f.active (J:=relations c T) (by omega)
  omega

end Frame

theorem Setting.lower19 (r : Setting a b c) (v : V) (hv : v ≠ 0) :
    Lower (b.comp (ruling v)) 3 19 := by
  intro P p Q q
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ Q := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (q x i f)
  have low := (Advance.triples18 r.exact r.n v hv).1 P p S (on_actual s)
  apply le_trans _ (card_le_card sub)
  by_contra! sm
  let T := univ.filter fun i => ∃ x : away a S, a x.val i ≠ 0
  have t : IsSupport (a.domRestrict (away a S)) T := fun i => by simp [T]
  exact (Frame.mk r hv p s (by omega) (by omega) (r.force hv p s low (by omega)) t).impossible (.inl (by omega))

theorem Setting.triples19 (r : Setting a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 3 19 ∧ Lower (b.comp (imageRuling u)) 3 19 := by
  rw [←flip_row]
  exact ⟨r.lower19 u hu,r.reverse.lower19 u hu⟩
end

-- EqSquare
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Setting.no_square (r : Setting a b c) (fit : Fits b H S)
    (w : width H ≤ 2) (h : height H ≤ 2) (d : 4 ≤ finrank F H) : 23 ≤ S.card := by
  obtain ⟨U,s,p⟩ := trim fit
  have f : Fits b H U := fun x m => on_actual s ⟨x,m⟩
  have l := r.cycle.four f (.inl w) d
  obtain ⟨y,z⟩ := neighbour_caps r.exact.cycle f
  have b : width H = 2 ∧ height H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
    have := (rectangle H).trans (Nat.mul_le_mul_left _ h)
    omega
  have q := r.four (off_fit a U) (.inl (by omega))
  have t := r.cycle.cycle.four (off_fit c U) (.inr (by omega))
  have lo := r.five (off_fit a U) (.inl (by omega))
  have hi := r.cycle.cycle.five (off_fit c U) (.inr (by omega))
  have m := actual_cost r.exact.cycle (price_four (H:=H) (by have := (rectangle H).trans (Nat.mul_le_mul w h); omega)) s
  have := r.n
  have := card_compl U
  have := card_le_card p
  omega

/-- With a ruling triple in five dimensions, width two contains a
full two-by-two subspace. -/
theorem Setting.width_three (r : Setting a b c) (fit : Fits b H S)
    (sm : S.card ≤ 22) (d : 5 ≤ finrank F H)
    (into : H ≤ intoP P) (hu : u ≠ 0) (dp : finrank F P = 3)
    (cover : ∀ y ∈ P, ruling u y ∈ H) : 3 ≤ width H := by
  by_contra! bad
  obtain ⟨j,mj⟩ := Function.ne_iff.mp hu
  have one := (binary_scalar _).resolve_left mj
  let h := (Rect.atCol (unit j)).domRestrict H
  let L := h.ker.map H.subtype
  have le : L ≤ H := H.map_subtype_le _
  have dim : 2 ≤ finrank F L := by
    have k := h.finrank_range_add_finrank_ker
    have m : h.range ≤ P := by
      rintro _ ⟨x,rfl⟩
      obtain ⟨v,hv⟩ := into x.property
      change mv x.val (unit j) ∈ P
      rw [entry,← hv]
      exact (v j).property
    have := Submodule.finrank_mono m
    unfold L
    rw [Submodule.finrank_map_subtype_eq]
    omega
  have blind : unit j ∈ orth L := by
    apply mem_orth.mpr
    rintro _ ⟨x,m,rfl⟩
    exact LinearMap.mem_ker.mp m
  have strict : orth H < orth L := by
    refine lt_of_le_of_ne (orth_anti le) ?_
    intro eq
    rw [← eq] at blind
    obtain ⟨y,l,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p:=P) (fun z => by rw [z,finrank_bot] at dp; omega)
    have e := mem_orth.mp blind _ (cover y l)
    rw [mv_simple,show dot u (unit j) = 1 by simp [dot,unit,one],one_smul] at e
    exact n e
  have a := Submodule.finrank_lt_finrank_of_lt strict
  have := dims H
  have := dims L
  obtain ⟨M',m,p⟩ := take_dim L dim
  obtain ⟨v,hv,Y,z,y⟩ := row_rep M' ((width_mono m).trans (by omega)) (by omega)
  have yp : Y ≤ P := by
    intro x mx
    obtain ⟨k,nk⟩ := Function.ne_iff.mp hv
    obtain ⟨w,ew⟩ := into (le (m (y ⟨x,mx⟩)))
    have o : (w k).val = x := by
      ext l
      have q : (w k).val l = x l * v k := congrFun (congrFun ew l) k
      rwa [(binary_scalar _).resolve_left nk,mul_one] at q
    rw [← o]
    exact (w k).property
  let A := ((ruling u).domRestrict Y).range
  let B := ((ruling v).domRestrict Y).range
  have sub : A ⊔ B ≤ H := by
    apply sup_le
    · rintro _ ⟨x,rfl⟩; exact cover _ (yp x.property)
    rintro _ ⟨x,rfl⟩; exact le (m (y x))
  have he : height (A ⊔ B) ≤ 2 := by
    apply le_trans _ (z.trans p).le
    apply height_le
    rintro _ h t
    obtain ⟨_,⟨x,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp h
    change mv (ruling u x.val + ruling v b.val) t ∈ Y
    rw [mv_sum,mv_simple,mv_simple]
    exact Y.add_mem (Y.smul_mem _ x.property) (Y.smul_mem _ b.property)
  have sep : A ⊓ B = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨x,rfl⟩,⟨k,e⟩⟩
    have q := mem_orth.mp blind _ (m (y k))
    rw [← show ruling u x.val = ruling v k.val from e.symm,mv_simple,
        show dot u (unit j) = 1 by simp [dot,unit,one],one_smul] at q
    change ruling u x.val = 0
    rw [q,map_zero]
  apply (show S.card < 23 by omega).not_ge
  apply r.no_square (fun x hx => fit _ (sub hx)) ((width_mono sub).trans (by omega)) he
  have li := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [sep,finrank_bot] at li
  have aa : finrank F A = 2 := (LinearMap.finrank_range_of_inj (ruling_inj hu Y)).trans (z.trans p)
  have bb : finrank F B = 2 := (LinearMap.finrank_range_of_inj (ruling_inj hv Y)).trans (z.trans p)
  rw [aa,bb,add_zero] at li
  exact li.ge
end

-- EqOrbit
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem endcaps (f : Frame a b c u P S T) :
    19 ≤ T.card ∧ T.card ≤ 20 ∧ 22 ≤ Tᶜ.card ∧
    T.card + finrank F (away b T) = 25 ∧ finrank F (away c T) = 3 := by
  have q : finrank F (away c T) = 3 := le_antisymm f.guarded.1
    (by by_contra! low; exact f.impossible (.inr (by omega)))
  have t := f.guarded.2 q.ge
  have n := f.n
  have s := card_compl T
  have g := f.budget
  obtain ⟨v,nv,L,z,act⟩ := row_support f.actual f.width_small (by rw [f.full]; decide)
  have l := (f.cycle.cycle.triples19 v nv).1 L (z.trans f.full) _ (on_actual act)
  obtain ⟨K,p,r,d⟩ := exists_subsuperset_card_eq f.subset f.small (show 20 ≤ Tᶜ.card by omega)
  have h := f.remains p d.le
  have z := zero_messages_of f.exact f.nonzero (kept_of_subset f.supp p) h
  have sb : part b K ≤ away b T := by
    simpa [part] using part_le b r
  rw [inf_eq_right.mpr (sb.trans f.into)] at z
  have r' : T ⊆ Kᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (r z) m
  have d' := grow_off b r'
  rw [← part] at d'
  rw [z,LinearMap.finrank_range_of_inj (ruling_inj f.nonzero P),f.dim] at d'
  rw [card_compl] at d'
  omega

theorem split (f : Frame a b c u P S T) :
    beta b P T ≤ pieces (Weak.labels a S T) (relations c T) ∧
    beta b P T = relations c T := by
  obtain ⟨_,_,_,d,q⟩ := f.endcaps
  have h := guards_bound ((readAt T).comp c) (relations c T).subtype (fun x z =>
    congrArg (fun f : D M => f z) (LinearMap.mem_ker.mp x.property))
  rw [Submodule.range_subtype,Fintype.card_coe] at h
  have y := ((readAt T).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at y
  unfold away at q
  have u := project_balance b (intoP P) T
  rw [inf_eq_right.mpr f.into,intoP_dim,f.dim] at u
  have v := Submodule.finrank_mono f.all_allowed
  obtain ⟨_,_,_,_,_,_,k⟩ := systematic f.active (relations c T)
  have o := exact_split f.active (J:=relations c T) (by omega)
  have a : beta b P T ≤ pieces (Weak.labels a S T) (relations c T) := f.all_allowed.trans o
  refine ⟨a,Submodule.eq_of_le_of_finrank_le (a.trans ?_) ?_⟩
  · exact Submodule.span_le.mpr fun _ e => e.1
  unfold beta
  omega

theorem rises (f : Frame a b c u P S T) {R : Finset I} (l : T ⊆ R)
    (h : R ⊆ Sᶜ) (m : R.card = 20) :
    3 ≤ finrank F (part c R) ∧ height (part c R) ≤ 1 := by
  have n := f.n
  have hi := card_compl R
  have d := grow_off b l
  have e := f.endcaps.2.2.2.1
  have k : away b R ≤ intoP P := (off_le b l).trans f.into
  have x : 3 ≤ width (away b R) := by
    apply f.toSetting.width_three (off_fit b R) (by omega) (by omega) k f.nonzero f.dim
    intro y my
    exact away_iff.mpr (fun j hj => on_actual f.supp ⟨y,my⟩ j (mem_compl.mp (h hj)))
  have b := (neighbour_caps f.exact.cycle.cycle (inside_fit c R)).2
  have h' : S ⊆ Rᶜ := fun j hj => mem_compl.mpr fun v => mem_compl.mp (h v) hj
  have := grow_off c h'
  have := f.large
  unfold part
  omega

end Frame
end

-- EqLine
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem line_join {L : Space} (i : L ≤ H) (j : L ≤ K)
    (n : 0 < finrank F L) (h : height H ≤ 1) (k : height K ≤ 1) : height (H ⊔ K) ≤ 1 := by
  obtain ⟨x,mx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=L) (fun z => by rw [z,finrank_bot] at n; omega)
  obtain ⟨r,nr⟩ := Function.ne_iff.mp nx
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nr
  have live : mv x (unit t) ≠ 0 := fun y => nt (by
    rw [entry] at y
    exact congrFun y r)
  have eq (U : Space) (s : L ≤ U) (d : height U ≤ 1) : F ∙ (mv x (unit t)) = Out U := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (values U ⟨x,s mx⟩ _)
    rwa [out_dim,finrank_span_singleton live]
  have a : Out K = Out H := (eq K j k).symm.trans (eq H i h)
  apply le_trans _ ((out_dim H).le.trans h)
  apply height_le
  intro y m v
  obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp m
  rw [mv_sum]
  exact Submodule.add_mem _ (values H ⟨p,hp⟩ _) (a ▸ values K ⟨q,hq⟩ v)

namespace Frame

theorem main_line (f : Frame a b c u P S T) :
    3 ≤ finrank F (part c T) ∧ height (part c T) ≤ 1 := by
  obtain ⟨lo,hi,off,_,_⟩ := f.endcaps
  have sub : T ⊆ Sᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (f.subset z) m
  by_cases t : T.card = 20
  · exact f.rises (Subset.refl _) sub t
  have n := f.n
  have sz := f.small
  have := card_compl T
  have := card_le_univ T
  have ctr := card_compl S
  have suf : 1 < (Sᶜ \ T).card := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨i,mi,j,mj,ne⟩ := one_lt_card.mp suf
  obtain ⟨ai,zi⟩ := mem_sdiff.mp mi
  obtain ⟨aj,zj⟩ := mem_sdiff.mp mj
  have pi := subset_insert i T
  have pj := subset_insert j T
  obtain ⟨di,hi⟩ := f.rises pi (insert_subset ai sub) (by rw [card_insert_of_notMem zi]; omega)
  obtain ⟨dj,hj⟩ := f.rises pj (insert_subset aj sub) (by rw [card_insert_of_notMem zj]; omega)
  refine ⟨?_,(height_mono (part_le c pi)).trans hi⟩
  by_contra! bad
  have big : 2 ≤ finrank F (part c T) := by
    have u := grow_off c f.subset
    have := f.large
    unfold part
    omega
  let A := part c (insert i T)
  let B := part c (insert j T)
  have eq : A ⊓ B ≤ part c T := by
    apply in_short
    rintro x ⟨a,b⟩ k m
    by_cases ki : k = i
    · exact inside_fit c _ x b k (fun z => (mem_insert.mp z).elim (fun p => ne (ki.symm.trans p)) m)
    exact inside_fit c _ x a k (fun z => (mem_insert.mp z).elim ki m)
  have z := (Submodule.finrank_mono eq).trans (Nat.le_of_lt_succ bad)
  have d : 4 ≤ finrank F ↥(A ⊔ B) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A B
    change 3 ≤ finrank F A at di
    change 3 ≤ finrank F B at dj
    omega
  have w : height (A ⊔ B) ≤ 1 :=
    line_join (part_le c pi) (part_le c pj) (by omega) hi hj
  have fit : Fits c (A ⊔ B) (insert i (insert j T)) := by
    have a : A ≤ part c (insert i (insert j T)) := part_le c (insert_subset
      (mem_insert_self _ _) (subset_insert j T |>.trans (subset_insert _ _)))
    have b : B ≤ part c (insert i (insert j T)) := part_le c (subset_insert _ _)
    exact fun x m => inside_fit _ _ x ((sup_le a b) m)
  have pay := (f.cycle.thin fit (.inr w)).2.2.2 d
  have := card_insert_le i (insert j T)
  have := card_insert_le j T
  omega

end Frame
end

-- EqGrid
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem small_plane (f : Frame a b c u P S T) (i : T) :
    finrank F (away c (Weak.rest a S i)) ≤ 6 := by
  let R := Weak.rest a S i
  have w : width (away c R) ≤ 2 := (f.rest_cap i).2
  have l : 13 ≤ R.card := (f.rest_cap i).1
  have n := f.n
  have t := card_compl R
  have d : finrank F (away a Rᶜ) = 2 := (f.cut i).1
  change finrank F (away c R) ≤ 6
  by_contra! high
  have y := (rectangle (away c R)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have z := (rectangle (away c R)).trans (Nat.mul_le_mul_right _ w)
  obtain ⟨k,p,a⟩ := flipped_rate (H:=away c R) (by omega) (by omega) (by omega)
  have fee := a.2.2.2.2.2.2.2.2.2.2.2.1 high
  have cost := (containing_cost f.exact.cycle.cycle p (off_fit c R)).1
  omega

theorem rank_cap (f : Frame a b c u P S T) (i : T) :
    let G := group (Weak.labels a S T) i
    let d := finrank F (confined (beta b P T) G)
    G.card ≤ d + 3 ∧ (G.card = d + 3 → 2 ≤ d) ∧
      d + finrank F ((readAt (G.image Subtype.val)).comp c).range ≤ G.card := by
  intro G d
  let R := Weak.rest a S i
  have e : finrank F (away b R) = d + finrank F (away b T) := f.local_eq i
  have z : R.card + G.card = T.card := rest_size _ _ _
  have k := f.endcaps.2.2.2.1
  have lo : 28 ≤ R.card + finrank F (away b R) + finrank F (away c R) := f.on_rest i
  have hi : finrank F (away c R) ≤ 6 := f.small_plane i
  have t : 6 ≤ finrank F (away c R) → 28 ≤ Rᶜ.card := (f.tariff i).2.2.1
  have l := f.endcaps.1
  have := f.n
  have := card_compl R
  refine ⟨by omega,?_,?_⟩
  · intro y
    omega
  unfold d
  rw [f.split.2]
  exact group_rank c G

end Frame
end

-- EqSignal
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

def signal (a c : M →ₗ[F] (I → F)) (T : Finset I) (x z : M) : (T → F) →ₗ[F] F where
  toFun y := tri y (readAt T (a x)) (readAt T (c z))
  map_add' := by intros; simp [tri,add_mul,sum_add_distrib]
  map_smul' := by intros; simp [tri,mul_assoc,mul_sum]

theorem sample (e : Exact a b c) (x : M) (y : intoP P) (z : part c T) :
    signal a c T x z.val (project b (intoP P) T y) = trABC z.val x y.val := by
  let v (i : I) := c z.val i * a x i * b y.val i
  rw [e.cycle.cycle]
  calc
    _ = ∑ i : T, v i := by
      apply sum_congr rfl
      intro i _
      change b y.val i * a x i * c z.val i = c z.val i * a x i * b y.val i
      ac_rfl
    _ = ∑ i ∈ T, v i := (sum_subtype T (fun _ => Iff.rfl) _).symm
    _ = ∑ i, v i := by
      apply sum_subset (subset_univ T)
      intro i _ m
      simp [v,inside_fit c T z.val z.property i m]

theorem row_kills {z y : M} (hz : z ∈ H) (nz : z ≠ 0) (h : height H ≤ 1)
    (kill : ∀ x, trABC z x y = 0) : ∀ u ∈ Out H, mv y u = 0 := by
  obtain ⟨r,nr⟩ := Function.ne_iff.mp nz
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nr
  have live : mv z (unit t) ≠ 0 := fun e => nt (by rw [entry] at e; exact congrFun e r)
  have eq : F ∙ (mv z (unit t)) = Out H := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (values H ⟨z,hz⟩ _)
    rwa [out_dim,finrank_span_singleton live]
  intro q m
  rw [← eq,Submodule.mem_span_singleton] at m
  obtain ⟨l,rfl⟩ := m
  have w : mv y (mv z (unit t)) = 0 := by
    ext k
    rw [entry,← probe]
    exact kill _
  rcases binary_scalar l with rfl|rfl
  · rw [zero_smul]
    ext
    simp [mv]
  rwa [one_smul]

theorem null_signal {y : M} (kill : ∀ u ∈ Out H, mv y u = 0) (x : M) (z : H) :
    trABC z.val x y = 0 := by
  rw [trace_cycle]
  have eq (i j) : ∑ k, y j k * z.val k i = 0 := by
    have := kill _ (values H z (unit i))
    rw [entry] at this
    exact congrFun this j
  unfold trABC
  simp [eq]
end

-- EqVisible
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

def visible (a c : M →ₗ[F] (I → F)) (T : Finset I) (x : T → F) :=
  ∃ (A : M) (z : part c T), signal a c T A z.val x ≠ 0

def localMap (c : M →ₗ[F] (I → F)) (T : Finset I) (G : Finset T) :=
  (readAt (G.image Subtype.val)).comp (c.domRestrict (part c T))

namespace Frame

theorem inject (f : Frame a b c u P S T) {x : T → F} (m : x ∈ beta b P T)
    (v : visible a c T x) {D : Finset T} (hit : onSet D x) :
    Function.Injective (localMap c T D) := by
  obtain ⟨y,rfl⟩ := m
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro z h
  by_contra live
  have kill (A : M) : trABC z.val A y.val = 0 := by
    rw [← sample f.exact A y z]
    apply sum_eq_zero
    intro i _
    change project b (intoP P) T y i * a A i * c z.val i = 0
    by_cases t : i ∈ D
    · have e : c z.val i = 0 := congrFun h ⟨i.val,mem_image.mpr ⟨i,t,rfl⟩⟩
      rw [e,mul_zero]
    rw [hit i t,zero_mul,zero_mul]
  have q := row_kills z.property (fun e => live (Subtype.ext e)) f.main_line.2 kill
  obtain ⟨A,w,n⟩ := v
  exact n ((sample f.exact A y w).trans (null_signal q A w))

theorem cost_visible (f : Frame a b c u P S T) {x : T → F} (m : x ∈ beta b P T)
    (v : visible a c T x) {D : Finset T} (hit : onSet D x) : 4 ≤ D.card := by
  have y := f.inject m v hit
  have r : (localMap c T D).range ≤ ((readAt (D.image Subtype.val)).comp c).range := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩
  have e := Submodule.finrank_mono r
  rw [LinearMap.finrank_range_of_inj y] at e
  have n : x ≠ 0 := by
    intro z
    obtain ⟨A,w,h⟩ := v
    rw [z,map_zero] at h
    exact h rfl
  have j : 0 < finrank F (confined (relations c T) D) := by
    apply Nat.pos_of_ne_zero
    intro q
    exact n ((Submodule.finrank_eq_zero.mp q).le
      (confine_iff.mpr ⟨f.split.2.le m,hit⟩))
  have g := group_rank c D
  have d := f.main_line.1
  omega

theorem has_visible (f : Frame a b c u P S T) :
    ∃ (i : T) (x : T → F), x ∈ confined (beta b P T) (group (Weak.labels a S T) i) ∧
      visible a c T x := by
  by_contra! no
  have vanish (A : M) (z : part c T) :
      beta b P T ≤ (signal a c T A z.val).ker := by
    apply f.split.1.trans
    apply Submodule.span_le.mpr
    rintro x ⟨m,i,u⟩
    apply LinearMap.mem_ker.mpr
    exact of_not_not fun n => no i x
      (confine_iff.mpr ⟨f.split.2.ge m,fun j h => u _ (fun t =>
        h (mem_filter.mpr ⟨mem_univ _,t⟩))⟩) ⟨A,z,n⟩
  obtain ⟨z,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=part c T) (fun e => by have := f.main_line.1; rw [e,finrank_bot] at this; omega)
  obtain ⟨r,nr⟩ := Function.ne_iff.mp n
  obtain ⟨t,nt⟩ := Function.ne_iff.mp nr
  have live : mv z (unit t) ≠ 0 := fun e => nt (by rw [entry] at e; exact congrFun e r)
  have h : mv z (unit t) ∈ orth (intoP P) := by
    apply mem_orth.mpr
    intro y hy
    ext i
    rw [entry,← probe]
    rw [← sample f.exact _ (P:=P) ⟨y,hy⟩ ⟨z,m⟩]
    exact LinearMap.mem_ker.mp (vanish _ _ ⟨_,rfl⟩)
  have q := (rectangle (intoP P)).trans (Nat.mul_le_mul_left _ (intoP_height P))
  rw [intoP_dim,f.dim] at q
  have := dims (intoP P)
  have l : orth (intoP P) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact live (l.le h)

end Frame
end

-- EqTwenty
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Frame

theorem local_uniform (ind : IndependentPairs a c)
    {D : Finset T} (cov : ((readAt (D.image Subtype.val)).comp c).range ≤ (localMap c T D).range)
    {x : T → F} (hit : onSet D x) (n : x ≠ 0) : visible a c T x := by
  by_contra not_seen
  apply n
  apply ind.read T
  intro A z
  obtain ⟨w,h⟩ := cov (LinearMap.mem_range_self _ z)
  have q : signal a c T A w.val x = 0 := of_not_not fun m => not_seen ⟨A,w,m⟩
  refine Eq.trans ?_ q
  apply sum_congr rfl
  intro i _
  change x i * a A i * c z i = x i * a A i * c w.val i
  by_cases r : i ∈ D
  · have y : c w.val i = c z i := congrFun h ⟨i.val,mem_image.mpr ⟨i,r,rfl⟩⟩
    rw [y]
  rw [hit i r,zero_mul,zero_mul,zero_mul]

theorem no_pair (f : Frame a b c u P S T) (ind : IndependentPairs a c) : False := by
  obtain ⟨i,x,h,v⟩ := f.has_visible
  obtain ⟨m,p⟩ := confine_iff.mp h
  let D := group (Weak.labels a S T) i
  let J := confined (beta b P T) D
  have y := f.inject m v p
  have r : (localMap c T D).range ≤ ((readAt (D.image Subtype.val)).comp c).range := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val,rfl⟩
  have e := f.main_line.1.trans (LinearMap.finrank_range_of_inj y).ge
  have g : D.card ≤ finrank F J + 3 ∧ (D.card = finrank F J + 3 → 2 ≤ finrank F J) ∧
      finrank F J + finrank F ((readAt (D.image Subtype.val)).comp c).range ≤ D.card :=
    f.rank_cap i
  change 3 ≤ finrank F (localMap c T D).range at e
  have q := Submodule.finrank_mono r
  obtain ⟨a,b,t⟩ := g
  have eq := Submodule.eq_of_le_of_finrank_le r (by omega)
  have l := b (by omega)
  have price (x) (m : x ∈ J) (nx : x ≠ 0) (G) (u : onSet G x) : 4 ≤ G.card :=
    f.cost_visible (confine_iff.mp m).1 (local_uniform ind eq.ge (confine_iff.mp m).2 nx) u
  have z : 4 + finrank F J ≤ D.card := Weak.Seventeen.rate_four price
    (fun _ h => (confine_iff.mp h).2) l
  omega
end Frame

theorem Setting.small_twenty (r : Setting a b c) (ind : IndependentPairs a c)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (size : S.card ≤ 20) : finrank F (away a S) ≤ 2 := by
  have lo := (Advance.triples18 r.exact r.n u hu).1 P dp S (on_actual s)
  have cap := triple_small r.exact r.n (fun v nv => (r.left.full v nv).1)
    (block_table r.exact r.n).2.2 hu s dp lo
  by_contra! h
  let T := univ.filter fun i => ∃ x : away a S, a x.val i ≠ 0
  have t : IsSupport (a.domRestrict (away a S)) T := fun i => by simp [T]
  exact (Frame.mk r hu dp s lo size (by omega) t).no_pair ind

theorem Setting.lower20 (r : Setting a b c) (ind : IndependentPairs a c)
    (v : V) (hv : v ≠ 0) : Lower (b.comp (ruling v)) 3 20 := by
  intro P p Q q
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ Q := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (q x i f)
  have low := (Advance.triples18 r.exact r.n v hv).1 P p S (on_actual s)
  apply le_trans _ (card_le_card sub)
  by_contra! sm
  have := r.force hv p s low (by omega)
  have := r.small_twenty ind hv p s (by omega)
  omega

theorem Setting.twenty (r : Setting a b c) (ind : IndependentPairs a c)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (size : S.card = 20) :
    finrank F (away a S) = 2 ∧ finrank F (away c S) = 6 := by
  have cap := r.small_twenty ind hu dp s size.le
  have g := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have d := g.budget
  have q := r.seven (H:=away c S) (ht:=g.large_height) (fit:=off_fit c S)
  rw [card_compl] at q
  have := r.n
  omega
end

end Audit43.Binary.Eight.Early.Edge
end

noncomputable section
namespace Audit43.Binary.Eight.Early.TableProof
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- TableRows
/-! Projecting two independent rows onto the positions off a ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : H} {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

omit [Fintype I] in
private theorem value (x : H) (u p y : V) (j : Fin 4) :
    trABC (ruling (unit j) p) (ruling u y) x.val =
       y j * dot p (rowAction u x.val) := by
  rw [trace_ruling,mv_simple]
  have t : dot (unit j) y = y j := by
    change ∑ i, unit j i * y i = _
    simp [unit]
  rw [t]
  change (∑ i, y j * p i * rowAction u x.val i) = y j * ∑ i, p i * rowAction u x.val i
  rw [mul_sum]
  simp only [mul_assoc]

theorem double (rep : Formula H h a b) (u : V) (x y : H)
    (nx : rowAction u x.val ≠ 0) (ny : rowAction u y.val ≠ 0)
    (ne : rowAction u x.val ≠ rowAction u y.val) (s : Finset I) :
    2 * finrank F (ruled b u s).ker ≤ sᶜ.card := by
  let K := (ruled b u s).ker
  let L : H → K →ₗ[F] (↥sᶜ → F) := fun z => LinearMap.pi fun i =>
    h z i • (LinearMap.proj i.val).comp ((b.comp (ruling u)).domRestrict K)
  have inj : Function.Injective ((L x).coprod (L y)) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨m,n⟩ e
    have z (i : I) : h x i * b (ruling u m.val) i + h y i * b (ruling u n.val) i = 0 := by
      by_cases hi : i ∈ s
      · have hm : b (ruling u m.val) i = 0 := congrFun (LinearMap.mem_ker.mp m.property) ⟨i,hi⟩
        have hn : b (ruling u n.val) i = 0 := congrFun (LinearMap.mem_ker.mp n.property) ⟨i,hi⟩
        rw [hm,hn,mul_zero,mul_zero,zero_add]
      exact congrFun e ⟨i,mem_compl.mpr hi⟩
    have out (p : V) (j : Fin 4) :
        m.val j * dot p (rowAction u x.val) + n.val j * dot p (rowAction u y.val) = 0 := by
      rw [← value x,← value y,rep,rep,tri,tri,← sum_add_distrib]
      apply sum_eq_zero
      intro i _
      rw [mul_right_comm,mul_right_comm (h y i),← add_mul,z,zero_mul]
    obtain ⟨p,f,g⟩ := RowEnd.dual_vec nx ne
    obtain ⟨q,d,r⟩ := RowEnd.dual_vec ny ne.symm
    exact Prod.ext (Subtype.ext (funext fun j => by simpa [f,g] using out p j))
      (Subtype.ext (funext fun j => by simpa [d,r] using out q j))
  have size := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at size
  unfold K at size
  omega
end

-- TableRepeated
/-! A repeated image direction forced by the four-row argument. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : H} {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

theorem repeated (rep : Formula H h a b) (cap : Fintype.card I ≤ 18)
    (d : finrank F H = 4) (w : width H = 4) (ht : height H ≤ 2) :
    ∃ L : Space, L ≤ H ∧ height L ≤ 1 ∧ 2 ≤ finrank F L := by
  obtain ⟨p,rp,fix⟩ := projection H
  let E := (evaluate H).range
  let T := post V (post H p)
  let g := fun i => T (generator h b i)
  have cov : Covers E g := by
    intro f
    have eq : T (E.subtype.comp f) = E.subtype.comp f :=
      LinearMap.ext fun y => fix _ (f y).property
    rw [← eq]
    have le : Submodule.span F (Set.range (generator h b)) ≤
        (Submodule.span F (Set.range g)).comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    exact le (covers_trace rep f)
  have small (x : H) (i) : finrank F (Eighteen.value x (g i)).range ≤ 2 := by
    have le : (Eighteen.value x (g i)).range ≤ images H := by
      rintro _ ⟨y,rfl⟩
      exact rp ⟨generator h b i y x,rfl⟩
    exact (Submodule.finrank_mono le).trans ((images_dim H).trans ht)
  have sim (i) : Simple (g i) := by
    obtain ⟨l,hl⟩ := simple_gen h b i
    refine ⟨l,fun y x hx => ?_⟩
    change p (generator h b i y x) = 0
    rw [hl _ _ hx,map_zero]
  obtain ⟨J,inst,c,q,grid,sp⟩ := simple_grid cov (separate_eval H) sim d w vdim cap small
  let v := fun j => q j (c j)
  have live (j) : v j ∈ images H := by
    have m : q j ∈ Submodule.span F (Set.range q) := Submodule.subset_span ⟨j,rfl⟩
    rw [sp] at m
    obtain ⟨t,e⟩ := m
    rw [show v j = mv (c j).val t from DFunLike.congr_fun e.symm (c j)]
    exact annihilates (c j).property t
  let f : J → images H := fun j => ⟨_, live j⟩
  have bad : ¬Function.Injective f := by
    intro inj
    obtain ⟨inst,card⟩ := binary_size (images H)
    have bound := (images_dim H).trans ht
    have cc : Fintype.card J = 4 := (finrank_eq_card_basis c).symm.trans d
    have eq : Fintype.card J = Fintype.card (images H) := by
      refine le_antisymm (Fintype.card_le_of_injective f inj) ?_
      rw [card,cc]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) bound
    obtain ⟨j,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2 0
    exact grid.live j (congrArg Subtype.val e)
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨i,j,eq,diff⟩ := bad
  let L := H ⊓ (imageRuling (v i)).range
  refine ⟨L,inf_le_left,?_,?_⟩
  · have n : v i ≠ 0 := grid.live i
    rw [← finrank_span_singleton (K:=F) n]
    apply height_le
    rintro _ ⟨_,y,rfl⟩ z
    rw [show imageRuling _ y = ruling y (v i) from rfl,mv_simple]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have hit (j : J) : (c j).val ∈ (imageRuling (v j)).range :=
    ⟨rowBits (c j),(outer_bits (c.ne_zero j) (grid.thin j)).2.2.symm⟩
  have q : v i = v j := congrArg Subtype.val eq
  exact Square.two_points L (e:=(c i).val) (f:=(c j).val)
    ⟨(c i).property,hit _⟩ ⟨(c j).property,by rw [q]; exact hit _⟩
    (fun e => c.ne_zero i (Subtype.ext e)) (fun e => c.ne_zero j (Subtype.ext e))
    (fun e => diff (c.injective (Subtype.ext e)))
end

-- TableNineteen
/-! Four dimensions of width four on at most twenty-four initial positions
need nineteen terms after any elimination retaining the labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : H} {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

theorem nineteen {t : Finset s} {l r : M →ₗ[F] (t → F)}
    (pc : Planes c) (actual : IsSupport (c.domRestrict H) s) (size : s.card ≤ 24)
    (d : finrank F H = 4) (w : width H = 4) (ht : height H = 2)
    (rep : Formula H (surviving c H s t) l r) : 19 ≤ t.card := by
  by_contra! low
  obtain ⟨K,sub,small,big⟩ := repeated rep (by rw [Fintype.card_coe]; omega) d w ht.le
  have inH : Fits c H s := fun _ m => on_actual actual ⟨_,m⟩
  obtain ⟨v,m,x,nx⟩ := choose_missing_row sub (by omega)
  have live : v ∉ orth (rev H) := fun h => nx
    ((see_row v x.val).symm.trans (mem_orth.mp h _ (rev_mem x.property)))
  let L := slice (rev H) v
  have le : width L ≤ 1 := by
    have t := slice_width live
    change width (rev H) = 2 at ht
    unfold L
    omega
  have f : Fits (c.comp transpose4) L s :=
    fun _ hy => fits_flip inH _ (slice_le _ _ hy)
  have dim : 2 ≤ finrank F (evaluate (rev H) v).range := by
    have a := slice_rank (rev H) v
    rw [dim_rev,d] at a
    have b := thin_three pc.flip f le
    unfold L at b
    omega
  obtain ⟨D,inc,dimD⟩ := take_dim _ dim
  obtain ⟨p,q,mp,mq,np,nq,ne⟩ := RowEnd.two_members D dimD
  obtain ⟨⟨_,y,hy,rfl⟩,rfl⟩ := inc mp
  obtain ⟨⟨_,z,hz,rfl⟩,rfl⟩ := inc mq
  let Y : H := ⟨y,hy⟩
  let Z : H := ⟨z,hz⟩
  change mv (transpose4 y) v ≠ 0 at np
  change mv (transpose4 z) v ≠ 0 at nq
  change mv (transpose4 y) v ≠ mv (transpose4 z) v at ne
  rw [see_row] at np nq ne
  rw [see_row] at ne
  let k := (surviving c H s t).comp (Submodule.inclusion sub)
  let T := univ.filter fun i => ∃ y, k y i ≠ 0
  have sup : IsSupport k T := fun i => by simp [T]
  have cost := local_pays rep sub sup (flat K)
  rw [w,Fintype.card_coe] at cost
  have cut : (ruled r v T).range ≤ ((readAt T).comp (Costing.gap K r)).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨fun j => x j • (⟨v,m⟩ : orth (rev K)),rfl⟩
  have g := Submodule.finrank_mono cut
  have lim := (ruled r v T).finrank_range_add_finrank_ker
  rw [vdim] at lim
  let _ : DecidableEq t := Classical.typeDecidableEq _
  have val := double rep v Y Z np nq ne T
  rw [card_compl,Fintype.card_coe] at val
  obtain ⟨S,fit,cap⟩ := lost_positions actual sub T (hits sub rfl sup)
  have h := thin_two pc.flip (fits_flip fit) small (by rw [dim_rev]; exact big)
  omega
end

-- TableData
/-! A layer tracks subspaces in either orientation of a plane block. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t S : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {x y : Level}

structure Data (x : Level) (a : M →ₗ[F] (I → F)) : Prop where
  plane : Planes a
  full : FullRulings a
  layer : Layer x a

omit [Fintype I] in
theorem Data.flip (h : Data x a) : Data x (a.comp transpose4) := by
  refine ⟨h.plane.flip,?_,Weak.flip_layer _ h.layer⟩
  intro v m
  rw [flip_row,flip_col]
  exact (h.full v m).symm

theorem Data.thin {ξ : Level} (p : Data ξ a) (fit : Fits a H S) (sm : width H ≤ 1 ∨ height H ≤ 1) :
    finrank F H ≤ 4 ∧ (3 ≤ finrank F H → 25 ≤ S.card) ∧ (4 ≤ finrank F H → 28 ≤ S.card) := by
  have bound {a : M →ₗ[F] (I → F)} {H : Space} (r : Data ξ a)
      (f : Fits a H S) (w : width H ≤ 1) :
      finrank F H ≤ 4 ∧ (3 ≤ finrank F H → 25 ≤ S.card) ∧ (4 ≤ finrank F H → 28 ≤ S.card) := by
    have use (i : ℕ) (m : ℕ) (l : ∀ v : V, v ≠ 0 → Lower (a.comp (ruling v)) i m)
        (non : 0 < i) (d : i ≤ finrank F H) : m ≤ S.card := by
      obtain ⟨L,le,ld⟩ := take_dim H d
      obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
      exact l v nv Q (dq.trans ld) S (fun z => f _ (le (inc z)))
    exact ⟨(rectangle H).trans (Nat.mul_le_mul w (Eighteen.area H).2),
      use 3 25 (fun v n => triples (r.plane v n).1) (by decide),
      use 4 28 (fun v n => (r.full v n).1) (by decide)⟩
  rcases sm with h|h
  · exact bound p fit h
  have q := bound p.flip (fits_flip fit) h
  rwa [dim_rev] at q

theorem remaining (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p) :
    ∃ (t : Finset p) (f g : M →ₗ[F] (t → F)),
      Formula H (surviving a H p t) f g ∧
      t.card + 32 = p.card + (4*width H + finrank F (away b p)) +
        (4*height H + finrank F (away c p)) := by
  let h := (readAt p).comp (a.domRestrict H)
  let u := (readAt p).comp b
  let v := (readAt p).comp c
  let xx := (readAt p).comp (b.comp (pack H))
  let yy := (readAt p).comp (Costing.gap H c)
  have act : ∀ i : p, ∃ z, h z i ≠ 0 := fun i => (sup i).mp i.property
  have sh : Formula H h u v := restricted_identity e.cycle H p sup
  have zero (z x y) : tri (h z) (xx x) (v y) = 0 :=
    (sh z _ y).symm.trans (vanish H z x y)
  have other (z x y) : tri (h z) (u x) (yy y) = 0 := by
    change tri (h z) (u x) (v (transpose4 (pack (rev H) y))) = 0
    rw [← sh,trace_reverse,trace_cycle]
    exact vanish (rev H) ((turn H).symm z) y (transpose4 x)
  obtain ⟨t,f,g,size,del⟩ := two_sided_elimination h u v xx yy act zero other
    (fun z x y => zero z x (transpose4 (pack (rev H) y)))
  refine ⟨t,(readAt t).comp f,(readAt t).comp g,?_,?_⟩
  · intro z x y
    rw [sh,del]
    exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => h z i * f x i * g y i)
  have fit : Fits a H p := fun x hx => on_actual sup ⟨x,hx⟩
  have one := exact_charge e fit
  have two := exact_charge_right e fit
  rw [Fintype.card_coe] at size
  change t.card + charge b H p + charge (c.comp transpose4) (rev H) p = p.card at size
  unfold height at *
  omega
end

-- TableFour
/-! The fourth entry is at least twenty-four. Once the third reaches nineteen,
the same argument pushes the fourth to twenty-five. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space}  {s p q t : Finset I}

variable {h : H →ₗ[F] (I → F)}

variable {ξ : Level}

theorem fourth (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Data ξ a) (pb : Data ξ b) (pc : Data ξ c)
    (d : finrank F H = 4) (ht : height H ≤ 2)
    (sup : IsSupport (a.domRestrict H) s)
    (short : s.card ≤ 23 ∨ (s.card ≤ 24 ∧ 19 ≤ ξ.three)) : False := by
  have f : Fits a H s := fun _ m => on_actual sup ⟨_,m⟩
  have bound := inputs_of e n pa.plane pb.plane pc.plane
  have low : 23 ≤ s.card := by
    by_contra! bad
    have := bound.four H s f (by omega) d.ge
    omega
  have size : sᶜ.card + s.card ≤ 42 := by
    have := card_le_univ s
    rw [card_compl]
    omega
  have h : height H = 2 := by
    by_contra! sm
    have := pa.thin f (by omega)
    omega
  obtain ⟨p,q⟩ := neighbour_caps e f
  have small {l : M →ₗ[F] (I → F)} (e' : ∃ x y, Exact l x y ∧ Planes x ∧ Planes y)
      (pl : Data ξ l) (m : width (away l s) ≤ 2 ∨ height (away l s) ≤ 2) :
      finrank F (away l s) + s.card ≤ 26 := by
    have t := pl.layer _ _ (off_fit l s) m
    obtain ⟨x,y,eq,px,py⟩ := e'
    have lim := three_small (inputs_of eq n pl.plane px py) (off_fit l s) (by omega) m.symm
    unfold Level.allows at t
    omega
  have dc := small ⟨_,_,e.cycle.cycle,pa.plane,pb.plane⟩ pc (by omega)
  have wt := (Eighteen.area H).1
  have rect := rectangle H
  rw [h,d] at rect
  by_cases w : width H = 4
  · obtain ⟨t,l,r,rep,pay⟩ := remaining e sup
    have hi := nineteen pa.plane sup (by omega) d w h rep
    have z := (rectangle (away b s)).trans
      (Nat.mul_le_mul (Eighteen.area _).1 (show height (away b s) ≤ 0 by omega))
    omega
  have db := small ⟨_,_,e.cycle,pc.plane,pa.plane⟩ pb (by omega)
  by_cases w3 : width H = 3
  · have lc : 2 ≤ finrank F (away b s) → 21 ≤ sᶜ.card := fun k =>
      thin_two pb.plane.flip (fits_flip (off_fit b s)) (show height (away b s) ≤ 1 by omega) (by rw [dim_rev]; exact k)
    have lim := actual_cost e (width_three d.ge w3.ge) sup
    omega
  have lim := actual_cost e (fourteen d (by omega) h) sup
  omega

theorem floor (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Data ξ a) (pb : Data ξ b) (pc : Data ξ c)
    (f : Fits a H s) (sm : width H ≤ 2 ∨ height H ≤ 2) (d : 4 ≤ finrank F H) :
    24 ≤ s.card ∧ (19 ≤ ξ.three → 25 ≤ s.card) := by
  obtain ⟨K,sub,dk⟩ := take_dim H d
  have fit : Fits a K s := fun _ m => f _ (sub m)
  by_contra! bad
  have short : ∀ p : Finset I, p ⊆ s → p.card ≤ 23 ∨ (p.card ≤ 24 ∧ 19 ≤ ξ.three) := by
    intro p m
    have := card_le_card m
    omega
  rcases sm with w|ht
  · obtain ⟨p,h,m⟩ := trim (fits_flip fit)
    exact fourth e.reverse.cycle.cycle n pa.flip pc.flip pb.flip ((dim_rev _).trans dk)
      (by rw [height,rev_rev]; exact (width_mono sub).trans w) h (short _ m)
  obtain ⟨p,h,m⟩ := trim fit
  exact fourth e n pa pb pc dk ((height_mono sub).trans ht) h (short _ m)
end

end Audit43.Binary.Eight.Early.TableProof
end
