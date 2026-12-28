import BinaryMM.C24SquareGrowth

/-!
# 25. Initial bounds for blocks and ruling triples
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Fifteen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary

-- FtFrame
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

structure Frame (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I) : Prop where
  exact : Exact a b c
  n : Fintype.card I ≤ 42
  nonzero : u ≠ 0
  dim : finrank F P = 3
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  size : S.card = 15
  full : finrank F (away a S) = 4
  actual : IsSupport (a.domRestrict (away a S)) T
  plane : Layer done c

namespace Frame

theorem along (f : Frame a b c u P S T) : Along a c u P S :=
  ruling_neighbours f.exact f.nonzero (show 0 < finrank F P by rw [f.dim]; decide) f.supp

theorem width_small (f : Frame a b c u P S T) : width (away a S) ≤ 1 := by
  have := f.along.small_width
  have := f.dim
  omega

theorem subset (f : Frame a b c u P S T) : S ⊆ Tᶜ :=
  (f.along.actual f.actual).1

theorem short (f : Frame a b c u P S T) : T.card ≤ 27 := by
  have := card_le_card f.subset
  rw [card_compl,f.size] at this
  have := f.n
  omega

theorem fits (f : Frame a b c u P S T) : Fits a (away a S) T :=
  fun x hx => on_actual f.actual ⟨x,hx⟩

theorem large (f : Frame a b c u P S T) : 9 ≤ finrank F (away c S) := by
  have := f.along.budget
  rw [f.size,f.full] at this
  omega

theorem remains (f : Frame a b c u P S T) {K : Finset I} (m : S ⊆ K) (l : K.card ≤ 18) :
    3 ≤ height (away c K) := by
  by_contra! h
  have := grow_off c m
  have := f.large
  have := f.size
  have := f.n
  obtain ⟨_,_,_,_,_,_,_,b,d⟩ :=
    f.plane _ _ (off_fit c K) (.inr (Nat.le_of_lt_succ h))
  change 7 ≤ finrank F (away c K) → 29 ≤ Kᶜ.card at b
  change 8 ≤ finrank F (away c K) → 32 ≤ Kᶜ.card at d
  have w : 6 ≤ finrank F (away c K) → 26 ≤ Kᶜ.card :=
    (f.plane _ _ (off_fit c K) (.inr (Nat.le_of_lt_succ h))).2.2.2.2.2.2.1
  rw [card_compl] at b d w
  omega

theorem off (f : Frame a b c u P S T) : Tᶜ.card ≤ 17 := by
  by_contra! h
  obtain ⟨K,m,k,l⟩ := exists_subsuperset_card_eq f.subset (by rw [f.size]; decide) h
  have lo := full_off f.exact.cycle.cycle f.fits f.width_small f.full.ge
  have st : T ⊆ Kᶜ := by
    intro i hi
    exact mem_compl.mpr fun r => mem_compl.mp (k r) hi
  have := grow_off b st
  have := f.n
  have := behind f.exact.cycle (off_fit b Kᶜ) f.fits (fun _ hk ht => mem_compl.mp hk (st ht))
  have w := behind f.exact.cycle.cycle (off_fit c K) (inside_fit b K)
    (fun _ hk => mem_compl.mp hk)
  have := f.remains m l.le
  have := (rectangle (away b Kᶜ)).trans
    (Nat.mul_le_mul_right _ (show width (away b Kᶜ) ≤ 1 by omega))
  have a := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (area _).2)
  have := f.full
  have := card_compl K
  omega

theorem unguarded (f : Frame a b c u P S T) : finrank F (away c T) = 0 := by
  have := behind f.exact f.fits (off_fit c T) (fun _ ht m => mem_compl.mp m ht)
  have := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ f.width_small)
  have := f.full
  have := (rectangle (away c T)).trans (Nat.mul_le_mul (show width (away c T) ≤ 0 by omega)
    (area _).2)
  omega

end Frame
end

-- FtCuts
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}
namespace Frame
theorem active (f : Frame a b c u P S T) : Active (labels a S T) :=
  fun i => (f.actual i).mp i.property

theorem cut (f : Frame a b c u P S T) (i : T) :
    finrank F (part a (rest a S i)) = 3 ∧ width (part a (rest a S i)) ≤ 1 := by
  have sub : part a (rest a S i) ≤ away a S := by
    apply off_le
    intro j m
    apply mem_compl.mpr
    intro e
    obtain ⟨v,_,rfl⟩ := mem_image.mp e
    exact mem_compl.mp (f.subset m) v.property
  have lt : part a (rest a S i) < away a S := by
    refine lt_of_le_of_ne sub ?_
    obtain ⟨x,hx⟩ := f.active i
    intro eq
    apply hx
    apply inside_fit a (rest a S i) _ (show x.val ∈ part a (rest a S i) by rw [eq]; exact x.property)
    intro m
    obtain ⟨j,hj,e⟩ := mem_image.mp m
    rw [show j = i from Subtype.ext e] at hj
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩)
  let l := (LinearMap.proj i).comp (labels a S T)
  have lo : l.ker.map (away a S).subtype ≤ part a (rest a S i) := by
    apply in_short
    rintro _ ⟨y,hy,rfl⟩ j n
    by_cases m : j ∈ T
    · let k : T := ⟨j,m⟩
      have same : Same (labels a S T) i k := by
        by_contra no
        exact n (mem_image.mpr ⟨k,mem_compl.mpr fun q => no (mem_filter.mp q).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact f.fits y.val y.property j m
  refine ⟨?_,(width_mono sub).trans f.width_small⟩
  have bd := Submodule.finrank_mono lo
  rw [Submodule.finrank_map_subtype_eq] at bd
  have := Submodule.finrank_lt_finrank_of_lt lt
  have q := f.full
  have d : finrank F l.range + finrank F l.ker = 4 := l.finrank_range_add_finrank_ker.trans q
  have r : finrank F l.range ≤ 1 := l.range.finrank_le.trans_eq (Module.finrank_self _)
  have start : 3 ≤ finrank F l.ker := by omega
  have := start.trans bd
  omega

theorem ruling_caps (f : Frame a b c u P S T) (i : T) :
    let m := (group (labels a S T) i).card
    let l := finrank F (away c (rest a S i))
    l ≤ 4 ∧ (3 ≤ l → T.card ≤ m+21) ∧ (4 ≤ l → T.card ≤ m+17) := by
  obtain ⟨d,w⟩ := f.cut i
  have h := (rectangle _).trans (Nat.mul_le_mul_right _ w)
  have q := behind f.exact (inside_fit a (rest a S i)) (off_fit c (rest a S i))
    (fun _ k l => mem_compl.mp l k)
  have thin : width (away c (rest a S i)) ≤ 1 := by
    unfold part at d h; omega
  refine ⟨(rectangle _).trans (Nat.mul_le_mul thin (area _).2),?_,?_⟩
  · intro high
    obtain ⟨v,nv,L,dim,inc⟩ := row_rep _ thin (show 0 < _ from Nat.lt_of_lt_of_le (by decide) high)
    let g := (c.comp (ruling v)).domRestrict L
    let U := univ.filter fun j => ∃ x, g x j ≠ 0
    have u : IsSupport g U := fun _ => by simp [U]
    have sub : U ⊆ (rest a S i)ᶜ := by
      intro j m
      obtain ⟨x,z⟩ := (u j).mp m
      exact mem_compl.mpr (fun p => z (away_iff.mp (inc x) j p))
    have e := ruling_neighbours f.exact.cycle nv (P:=L) (by rw [dim]; omega) u
    have b := (e.shorten sub).2
    rw [← part,card_compl,d] at b
    have r := e.small_dim
    rw [dim] at r
    have := f.n
    have := card_le_univ T
    have := rest_size a S i
    omega
  intro high
  have r := full_off f.exact.cycle (off_fit c (rest a S i)) thin high
  rw [← part,card_compl,d] at r
  have := f.n
  have := card_le_univ T
  have := rest_size a S i
  omega

end Frame
end

-- FtWords
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

namespace Frame

theorem all_allowed (f : Frame a b c u P S T) :
    (project b (intoP P) T).range ≤ Binary.allowed (labels a S T) (relations c T) := by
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

theorem restricted (f : Frame a b c u P S T) :
    finrank F ↥(intoP P ⊓ away b T) = 3 := by
  have k := kept_of_subset f.supp f.subset
  have h := f.remains f.subset (f.off.trans (by decide))
  have z := zero_messages_of f.exact f.nonzero k h
  rw [part,compl_compl] at z
  rw [z,LinearMap.finrank_range_of_inj (ruling_inj f.nonzero P),f.dim]

theorem nine (f : Frame a b c u P S T) :
    9 ≤ finrank F (Binary.allowed (labels a S T) (relations c T)) := by
  apply le_trans _ (Submodule.finrank_mono f.all_allowed)
  have d := project_balance b (intoP P) T
  rw [f.restricted,intoP_dim,f.dim] at d
  omega

theorem projected (f : Frame a b c u P S T) :
    finrank F (project b (intoP P) T).range = 9 := by
  have d := project_balance b (intoP P) T
  rw [f.restricted,intoP_dim,f.dim] at d
  omega

theorem long (f : Frame a b c u P S T) : 25 ≤ T.card := by
  have := relations_high f.unguarded
  have := f.nine
  obtain ⟨_,_,_,_,_,_,z⟩ := systematic f.active (relations c T)
  omega

end Frame
end

-- FtDistance
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

abbrev beta (b : M →ₗ[F] (I → F)) (P : Submodule F V) (T : Finset I) :=
  (project b (intoP P) T).range

namespace Frame

theorem large_message (f : Frame a b c u P S T)
    {x : T → F} (hx : x ∈ beta b P T) (nx : x ≠ 0) {s : Finset T} (m : onSet s x) :
    T.card + finrank F (confined (relations c T) s) ≤ s.card + 22 := by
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
  obtain ⟨_,_,_,_,_,q,r,t,_⟩ := f.plane _ _ (off_fit c (Tᶜ ∪ R)) (.inr lo)
  change 5 ≤ finrank F (away c (Tᶜ ∪ R)) → 23 ≤ (Tᶜ ∪ R)ᶜ.card at q
  change 6 ≤ finrank F (away c (Tᶜ ∪ R)) → 26 ≤ (Tᶜ ∪ R)ᶜ.card at r
  change 7 ≤ finrank F (away c (Tᶜ ∪ R)) → 29 ≤ (Tᶜ ∪ R)ᶜ.card at t
  have := f.short
  have := f.long
  have gpos : 1 ≤ finrank F (confined (relations c T) s) := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    obtain ⟨v,hv⟩ := f.active i
    let y := labels a S T v * project b (intoP P) T w
    have live : y ∈ confined (relations c T) s :=
      confine_iff.mpr ⟨f.all_allowed ⟨w,rfl⟩ v,fun j z => mul_eq_zero_of_right _ (m j z)⟩
    have nz : y ≠ 0 := fun eq => mul_ne_zero hv
      (show project b (intoP P) T w i ≠ 0 from hi) (congrFun eq i)
    exact Nat.pos_of_ne_zero fun z => nz (show y ∈ (⊥ : Submodule F (T → F)) by
      rwa [Submodule.finrank_eq_zero.mp z] at live)
  omega

theorem growing (f : Frame a b c u P S T) (s : Finset T)
    (v : finrank F (Binary.allowed (labels a S T) (relations c T)) <
      9 + finrank F (confined (relations c T) s))
    (support : confined (relations c T) s ≤ Binary.allowed (labels a S T) (relations c T)) :
    T.card + finrank F (confined (relations c T) s) ≤ s.card + 22 := by
  let D := confined (relations c T) s
  have lim := Submodule.finrank_mono (sup_le f.all_allowed support)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (beta b P T) D
  have z : beta b P T ⊓ D ≠ ⊥ := by
    intro n
    rw [n,finrank_bot] at d
    unfold beta D at d
    rw [f.projected] at d
    omega
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  exact f.large_message m.1 n (confine_iff.mp m.2).2

end Frame
end

-- FtSix
/-! Projected messages before puncturing have distance at least six. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

namespace Frame

theorem distance (f : Frame a b c u P S T) {D : Finset I} (h : Joint b P S D)
    (ne : D.Nonempty) : 6 ≤ D.card := by
  have q : loss a S D = 0 → D.card ≤ 2 := by
    intro z
    have vanish : (project a (away a S) D).range = ⊥ := Submodule.finrank_eq_zero.mp z
    have l : S ∪ D ⊆ Tᶜ := by
      intro i m
      rcases mem_union.mp m with l|l
      · exact f.subset l
      apply mem_compl.mpr
      intro t
      obtain ⟨x,nx⟩ := (f.actual i).mp t
      have eq : project a (away a S) D x = 0 :=
        (LinearMap.range_eq_bot.mp vanish) ▸ (show (0 : away a S →ₗ[F] (D → F)) x = 0 from rfl)
      exact nx (congrFun eq ⟨i,l⟩)
    have w := (card_le_card l).trans f.off
    rw [card_union_of_disjoint h.disjoint,f.size] at w
    omega
  have lo := h.height_drop f.exact f.nonzero f.supp ne
  have := (Nat.add_le_add_left (loss_le c S D) _).trans (h.rank_bound f.exact f.along.orthogonal)
  have := loss_eq c S D
  have := f.large
  have := f.n
  have := card_pos.mpr ne
  have l : (S ∪ D)ᶜ.card ≤ 27 - D.card := by
    rw [card_compl,card_union_of_disjoint h.disjoint,f.size]
    omega
  obtain ⟨_,_,_,_,_,x,y,z,_⟩ := f.plane _ _ (off_fit c (S ∪ D)) (.inr lo)
  change 5 ≤ finrank F (away c (S ∪ D)) → 23 ≤ (S ∪ D)ᶜ.card at x
  change 6 ≤ finrank F (away c (S ∪ D)) → 26 ≤ (S ∪ D)ᶜ.card at y
  change 7 ≤ finrank F (away c (S ∪ D)) → 29 ≤ (S ∪ D)ᶜ.card at z
  omega

theorem code_distance (f : Frame a b c u P S T) (x : ↥(Sᶜ) → F)
    (m : x ∈ beta b P Sᶜ) (nz : x ≠ 0) (U : Finset ↥(Sᶜ)) (fit : onSet U x) : 6 ≤ U.card := by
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
  exact (f.distance h ne).trans ((card_le_card sub).trans card_image_le)

end Frame

theorem rate_six {D : Submodule F (I → F)} {U : Finset I}
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 6 ≤ s.card)
    (fit : ∀ x ∈ D, onSet U x) (n : 2 ≤ finrank F D) :
    7 + finrank F D ≤ U.card := by
  have one : Lower D.subtype 1 6 := by
    intro P d t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp
      (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have start : Lower D.subtype 2 9 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-6) at b; omega)
  have grow (k : ℕ) (d : 2 ≤ k) : Lower D.subtype k (7+k) := by
    induction k, d using Nat.le_induction with
    | base => exact start
    | succ k _ ih =>
      apply next_lower ih
      intro m a b
      by_contra! n
      rw [show m - (7+k) = 0 by omega,mul_zero] at b
      omega
  exact grow _ n ⊤ (finrank_top _ _) U (fun x => fit _ x.val.property)
end

-- FtRest
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

namespace Frame

theorem activated (f : Frame a b c u P S T) (i : T) (k : I) (hk : k ∈ rest a S i) :
    ∃ z ∈ part a (rest a S i), a z k ≠ 0 := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  have diff : ¬Same (labels a S T) i v :=
    fun h => mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨x,hx,m⟩ := separate f.active diff
  refine ⟨x.val,away_iff.mpr ?_,fun z => one_ne_zero (m.symm.trans z)⟩
  intro j n
  by_cases t : j ∈ T
  · have e : Same (labels a S T) i ⟨j,t⟩ := by
      by_contra no
      exact mem_compl.mp n (mem_image.mpr ⟨⟨j,t⟩,mem_compl.mpr fun r => no (mem_filter.mp r).2,rfl⟩)
    exact (e x).symm.trans hx
  exact f.fits x.val x.property j t

theorem on_rest (f : Frame a b c u P S T) (i : T) :
    28 ≤ (rest a S i).card + finrank F (away b (rest a S i)) + finrank F (away c (rest a S i)) := by
  let R := rest a S i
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

theorem into (f : Frame a b c u P S T) (i : T) : away b (rest a S i) ≤ intoP P := by
  let K := part a (rest a S i)
  have sub : K ≤ away a S := by
    apply off_le
    intro j m
    apply mem_compl.mpr
    intro h
    obtain ⟨v,_,rfl⟩ := mem_image.mp h
    exact mem_compl.mp (f.subset m) v.property
  have eq : P = orth K := by
    apply Submodule.eq_of_le_of_finrank_le (f.along.orthogonal.trans (orth_anti sub))
    have := (rectangle K).trans (Nat.mul_le_mul_left _ (area _).2)
    have : finrank F K = 3 := (f.cut i).1
    have := dims K
    rw [f.dim]
    change finrank F (orth K) ≤ 3
    omega
  have p : away b (rest a S i) ≤ (pack K).range := packed_off f.exact (inside_fit a _)
  rw [eq]
  exact p

theorem loss_at (f : Frame a b c u P S T) (i : T) :
    let m := (group (labels a S T) i).card
    let r := finrank F (away c (rest a S i))
    25+m ≤ T.card+r ∨ (27+m = T.card+6 ∧ r = 3) := by
  let R := rest a S i
  let D := (project b (away b R) Sᶜ).range
  have sub : D ≤ beta b P Sᶜ := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨x.val,f.into i x.property⟩,rfl⟩
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ R
  have fit (x : ↥(Sᶜ) → F) (m : x ∈ D) : onSet W x := by
    obtain ⟨v,rfl⟩ := m
    exact fun k nk => away_iff.mp v.property k.val
      (of_not_not fun n => nk (mem_filter.mpr ⟨mem_univ _,n⟩))
  have sz : W.card + R.card ≤ 27 := by
    have t : W.image Subtype.val ⊆ Sᶜ \ R := by
      intro j m
      obtain ⟨x,mx,rfl⟩ := mem_image.mp m
      exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp mx).2⟩
    have l : R ⊆ Sᶜ := by
      intro j m
      obtain ⟨v,_,rfl⟩ := mem_image.mp m
      exact mem_compl.mpr (fun h => mem_compl.mp (f.subset h) v.property)
    have := card_le_card t
    rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset l,
      card_compl,f.size] at this
    have := f.n
    have := card_le_card l
    rw [card_compl,f.size] at this
    omega
  have bal : finrank F D + 3 ≥ finrank F (away b R) := by
    have x : away b R ⊓ part b S ≤ intoP P ⊓ part b S := inf_le_inf (f.into i) le_rfl
    have d := Submodule.finrank_mono x
    have h := f.remains (Subset.refl S) (by rw [f.size]; decide)
    rw [zero_messages f.exact f.nonzero f.supp h,LinearMap.finrank_range_of_inj
      (ruling_inj f.nonzero P),f.dim] at d
    exact (project_balance b (away b R) Sᶜ).ge.trans (Nat.add_le_add_left d _)
  have p := f.on_rest i
  have h := rest_size a S i
  obtain ⟨q,w,k⟩ := f.ruling_caps i
  have d : finrank F D ≤ 1 := by
    by_contra! gt
    have := rate_six (D:=D) (fun x m => f.code_distance x (sub m)) fit gt
    unfold R at bal sz
    omega
  unfold R at bal sz
  have high : 1 ≤ finrank F D → 6 ≤ W.card := by
    intro t
    obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p:=D) (fun z => by rw [z,finrank_bot] at t; omega)
    exact f.code_distance x (sub m) n W (fit x m)
  omega

end Frame
end

end Audit43.Binary.Eight.Early.Weak.Fifteen
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Fifteen
open Module Finset Boundary
open scoped Classical

-- FtPieces
section
variable {X I : Type} [AddCommGroup X] [Module F X] [Fintype I]
    {r : X →ₗ[F] (I → F)} {J : Submodule F (I → F)}

theorem piece_size : finrank F (pieces r J) ≤ (piecesWords r J).toFinset.card := by
  let W := piecesWords r J
  have sub : pieces r J ≤ Submodule.span F W := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,i,b⟩
    by_cases z : x = 0
    · exact z.symm ▸ Submodule.zero_mem _
    exact Submodule.subset_span ⟨a,z,i,fun j n =>
      b j (fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  exact (Submodule.finrank_mono sub).trans (finrank_span_le_card W)

theorem piece_mem {x : I → F} (m : x ∈ piecesWords r J) : x ∈ pieces r J := by
  obtain ⟨h,_,i,u⟩ := m
  exact Submodule.subset_span ⟨h,i,fun j n => u j (fun v => n (mem_filter.mp v).2)⟩

theorem piece_on {x : I → F} (m : x ∈ piecesWords r J) :
    x ∈ confined (pieces r J) (used x) :=
  confine_iff.mpr ⟨piece_mem m,fun _ n => of_not_not fun v =>
    n (mem_filter.mpr ⟨mem_univ _,v⟩)⟩

omit [Fintype I] in
theorem piece_allowed : pieces r J ≤ Binary.allowed r J := by
  apply Submodule.span_le.mpr
  rintro x ⟨m,i,l⟩
  exact local_allowed m i l

theorem group_sub (i : I) : confined J (group r i) ≤ pieces r J := by
  intro x hx
  obtain ⟨u,v⟩ := confine_iff.mp hx
  exact Submodule.subset_span ⟨u,i,fun j n => v j (fun t => n (mem_filter.mp t).2)⟩

theorem union_size {s t : Finset I} (d : Disjoint s t) :
    finrank F (confined J s) + finrank F (confined J t) ≤
    finrank F (confined J (s ∪ t)) := by
  have lift {a b : Finset I} (h : a ⊆ b) : confined J a ≤ confined J b := by
    intro x m
    obtain ⟨p,q⟩ := confine_iff.mp m
    exact confine_iff.mpr ⟨p,fun i n => q _ (fun v => n (h v))⟩
  have z : confined J s ⊓ confined J t = ⊥ := by
    apply bot_unique
    rintro x ⟨a,b⟩
    apply funext
    intro i
    by_cases h : i ∈ s
    · exact (confine_iff.mp b).2 i (disjoint_left.mp d h)
    exact (confine_iff.mp a).2 i h
  have lim := Submodule.finrank_mono
    (sup_le (lift (show s ⊆ s ∪ t from subset_union_left)) (lift subset_union_right))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (confined J s) (confined J t)
  rw [z,finrank_bot] at h
  omega

theorem support_add {s : Finset I} {x : I → F} (m : x ∈ J) (n : ¬onSet s x) :
    finrank F (confined J s) < finrank F (confined J (s ∪ used x)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_not_ge
  · intro y z
    obtain ⟨a,b⟩ := confine_iff.mp z
    exact confine_iff.mpr ⟨a,fun j f => b j (fun u => f (mem_union_left _ u))⟩
  intro e
  apply n
  exact (confine_iff.mp (e <| confine_iff.mpr ⟨m,fun j f => of_not_not fun v =>
    f (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v⟩))⟩)).2

theorem outside_group (q : J ≤ pieces r J) {s : Finset I} (d : finrank F (confined J s) < finrank F J) :
    ∃ x ∈ piecesWords r J, ¬onSet s x := by
  by_contra! no
  have p : pieces r J ≤ confined J s := by
    apply Submodule.span_le.mpr
    rintro x ⟨u,i,z⟩
    by_cases n : x = 0
    · exact n.symm ▸ Submodule.zero_mem _
    exact confine_iff.mpr ⟨u,no x ⟨u,n,i,fun j m =>
      z j (fun y => m (mem_filter.mpr ⟨mem_univ _,y⟩))⟩⟩
  exact d.not_ge (Submodule.finrank_mono (q.trans p))
end

-- FtCrowd
section
variable {X I : Type} [AddCommGroup X] [Module F X] [Fintype I]
    {r : X →ₗ[F] (I → F)} {J : Submodule F (I → F)}

theorem small_distinct {W : Set (I → F)} (size : 11 ≤ W.toFinset.card)
    (n : Fintype.card I ≤ 27) (dis : W.PairwiseDisjoint used)
    (bound : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 5 ≤ (used x ∪ used y).card) : False := by
  have count := card_le_univ (W.toFinset.biUnion used)
  rw [card_biUnion (by simpa using dis)] at count
  have aux (q : Finset (I → F)) (l : ∀ x ∈ q, 3 ≤ (used x).card) :
      q.card * 3 ≤ ∑ x ∈ q, (used x).card := by
    simpa using (sum_le_sum l : ∑ _ ∈ q, 3 ≤ ∑ x ∈ q, (used x).card)
  by_cases h : ∀ x ∈ W.toFinset, 3 ≤ (used x).card
  · have := aux _ h
    omega
  push Not at h
  obtain ⟨x,hx,p⟩ := h
  have d := aux (W.toFinset.erase x) (by
    intro y hy
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    have := (bound y (Set.mem_toFinset.mp my) x (Set.mem_toFinset.mp hx) ne).trans
      (card_union_le _ _)
    omega)
  rw [card_erase_of_mem hx] at d
  have := sum_erase_add _ (fun i => (used i).card) hx
  omega

theorem all_single (split : J ≤ pieces r J) (size : 11 ≤ finrank F J)
    (large : ∀ s, 3 ≤ finrank F (confined J s) →
      finrank F (confined J s)+5 ≤ s.card)
    (m : ∀ i, let k := finrank F (confined J (group r i))
              k ≤ 2 ∧ (group r i).card ≤ k+2)
    (i : I) : finrank F (confined J (group r i)) ≤ 1 := by
  by_contra! bad
  obtain ⟨p,q⟩ := m i
  obtain ⟨x,⟨a,b,j,u⟩,out⟩ := outside_group split
    (show finrank F (confined J (group r i)) < finrank F J by omega)
  have d : Disjoint (group r i) (group r j) := by
    apply disjoint_left.mpr
    intro k l v
    have ik : Same r i k := (mem_filter.mp l).2
    have jk : Same r j k := (mem_filter.mp v).2
    apply out
    intro t n
    apply u
    intro y
    have jt : Same r j t := (mem_filter.mp y).2
    exact n (mem_filter.mpr ⟨mem_univ _,fun z =>
      (ik z).trans ((jk z).symm.trans (jt z))⟩)
  have r' : 0 < finrank F (confined J (group r j)) := Nat.pos_of_ne_zero fun h => b
    (show x ∈ (⊥ : Submodule F (I → F)) by rw [← Submodule.finrank_eq_zero.mp h]
                                           exact confine_iff.mpr ⟨a,u⟩)
  have := (m j).2
  have := union_size (J:=J) d
  have := card_union_le (group r i) (group r j)
  have := large (group r i ∪ group r j)
  omega

theorem split_bad (split : J ≤ pieces r J) (size : 11 ≤ finrank F J)
    (n : Fintype.card I ≤ 27)
    (large : ∀ s, 3 ≤ finrank F (confined J s) →
      finrank F (confined J s)+5 ≤ s.card)
    (m : ∀ i, let k := finrank F (confined J (group r i))
              k ≤ 2 ∧ (group r i).card ≤ k+2) : False := by
  have one := all_single split size large m
  have many := (size.trans (Submodule.finrank_mono split)).trans piece_size
  apply small_distinct many n (different one)
  intro x hx y hy ne
  let s := used x ∪ used y
  have dim : 2 ≤ finrank F (confined J s) := two_members hx.2.1 hy.2.1 ne
    (confine_iff.mpr ⟨hx.1,fun i t => of_not_not fun z => t
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z⟩))⟩)
    (confine_iff.mpr ⟨hy.1,fun i t => of_not_not fun z => t
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z⟩))⟩)
  by_contra! bad
  change s.card < 5 at bad
  have d := large s
  obtain ⟨z,⟨a,_,i,u⟩,out⟩ := outside_group split
    (show finrank F (confined J s) < finrank F J by omega)
  have sub : used z ⊆ group r i := fun j h =>
    of_not_not fun l => (mem_filter.mp h).2 (u j l)
  have := card_le_card sub
  have := one i
  have := (m i).2
  have := support_add a out
  have := card_union_le s (used z)
  have := large (s ∪ used z)
  omega
end

-- FtDefect
section
variable {X I : Type} [AddCommGroup X] [Module F X] [Fintype I]
    {r : X →ₗ[F] (I → F)} {J : Submodule F (I → F)}

theorem single_short (act : Active r) (low : 25 ≤ Fintype.card I)
    (n : Fintype.card I ≤ 27) (cap : 16 + finrank F J ≤ Fintype.card I)
    (nine : finrank F (Binary.allowed r J) = 9)
    (g : ∀ i, finrank F (confined J (group r i)) ≤ 1)
    (len : ∀ x ∈ piecesWords r J, Fintype.card I ≤ (used x).card + 21) : False := by
  let W := (piecesWords r J).toFinset
  have count := card_le_univ (W.biUnion used)
  rw [card_biUnion (by simpa [W] using different g)] at count
  have lower (d : ℕ) (h : d + 21 ≤ Fintype.card I) :
      W.card * d ≤ ∑ x ∈ W, (used x).card := by
    have p (x) (m : x ∈ W) : d ≤ (used x).card := by
      have := len x (Set.mem_toFinset.mp m)
      omega
    simpa using (sum_le_sum p : ∑ _ ∈ W, d ≤ ∑ x ∈ W, (used x).card)
  have bound : finrank F (pieces r J) ≤ W.card := piece_size
  by_cases e : 27 ≤ Fintype.card I
  · have := lower 6 e
    have := near_split (J:=J) act (by omega)
    omega
  have := lower 4 low
  have := one_defect (J:=J) act (by omega)
  omega

theorem pair_short (act : Active r) (n : Fintype.card I ≤ 27)
    (cap : 16 + finrank F J ≤ Fintype.card I)
    (ten : finrank F (Binary.allowed r J) = 10)
    (g : ∀ i, finrank F (confined J (group r i)) ≤ 1)
    (len : ∀ x ∈ piecesWords r J, ∀ y ∈ piecesWords r J, x ≠ y →
       Fintype.card I ≤ (used x ∪ used y).card + 20) : False := by
  let W := (piecesWords r J).toFinset
  have low := one_defect (J:=J) act (by omega)
  have lim : finrank F (pieces r J) ≤ W.card := piece_size
  have dis := different g
  obtain ⟨_,_,_,_,_,_,d⟩ := systematic act J
  have size : 9 ≤ W.card := by omega
  have bound (x) (hx : x ∈ piecesWords r J) (y) (hy : y ∈ piecesWords r J) (ne : x ≠ y) :
      6 ≤ (used x ∪ used y).card := by have := len x hx y hy ne; omega
  by_cases enough : Fintype.card I ≤ 26
  · exact many_groups size enough used dis bound
  have count := card_le_univ (W.biUnion used)
  rw [card_biUnion (by simpa [W] using dis)] at count
  have aux (q : Finset (I → F)) (l : ∀ x ∈ q, 4 ≤ (used x).card) :
      q.card * 4 ≤ ∑ x ∈ q, (used x).card := by
    simpa using (sum_le_sum l : ∑ _ ∈ q, 4 ≤ ∑ x ∈ q, (used x).card)
  by_cases h : ∀ x ∈ W, 4 ≤ (used x).card
  · have := aux _ h
    omega
  push Not at h
  obtain ⟨x,hx,p⟩ := h
  have b := aux (W.erase x) (by
    intro y hy
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    have := len y (Set.mem_toFinset.mp my) x (Set.mem_toFinset.mp hx) ne
    have := card_union_le (used y) (used x)
    omega)
  rw [card_erase_of_mem hx] at b
  have := sum_erase_add _ (fun i => (used i).card) hx
  omega
end

end Audit43.Binary.Eight.Early.Weak.Fifteen
end

-- FtFinal
noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Fifteen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

abbrev room (a c : M →ₗ[F] (I → F)) (S T : Finset I) :=
  finrank F (Binary.allowed (labels a S T) (relations c T))

namespace Frame

theorem local_rank (f : Frame a b c u P S T) (i : T) :
    let j := finrank F (confined (relations c T) (group (labels a S T) i))
    2 ≤ j → j+9 ≤ room a c S T := by
  set s := group (labels a S T) i
  intro j d
  by_contra! z
  have hi := f.growing s (by rw [add_comm]; exact z) ((group_sub i).trans piece_allowed)
  have r := f.loss_at i
  obtain ⟨q,_,_⟩ := f.ruling_caps i
  change 2 ≤ finrank F (confined (relations c T) s) at d
  unfold s at hi d
  omega

omit [Fintype I] in
theorem split_limit {X : Type} [AddCommGroup X] [Module F X]
    {r : X →ₗ[F] (T → F)} (q : relations c T ≤ pieces r (relations c T)) (i : T) :
    (group r i).card ≤ finrank F (confined (relations c T) (group r i)) +
      finrank F (away c ((group r i)ᶜ.image Subtype.val)) := by
  have l := split_group q i
  have p := relations_low c T
  have g := group_rank c (group r i)ᶜ
  rw [card_compl,Fintype.card_coe] at g
  have h := card_le_univ (group r i)
  rw [Fintype.card_coe] at h
  have y := ((readAt ((group r i)ᶜ.image Subtype.val)).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at y
  unfold away
  omega

theorem split_case (f : Frame a b c u P S T) (hi : 11 ≤ room a c S T) : False := by
  have cap := relations_high f.unguarded
  have n := f.short
  unfold room at hi
  obtain ⟨_,_,_,_,_,_,d⟩ := systematic f.active (relations c T)
  have q := exact_split f.active (J:=relations c T) (by omega)
  have inc : pieces (labels a S T) (relations c T) ≤ relations c T :=
    Submodule.span_le.mpr fun _ e => e.1
  have eq := Submodule.eq_of_le_of_finrank_le (q.trans inc) (by omega)
  rw [eq] at q
  apply split_bad q (by omega) (by rw [Fintype.card_coe]; exact n)
  · intro s h
    have t := f.growing s (by omega) (inf_le_left.trans eq.ge)
    omega
  intro i
  have small := f.local_rank i
  unfold room at small
  have c₀ : 3 ≤ finrank F (away c (rest a S i)) →
      T.card ≤ (group (labels a S T) i).card + 21 := (f.ruling_caps i).2.1
  have c₁ : 4 ≤ finrank F (away c (rest a S i)) →
      T.card ≤ (group (labels a S T) i).card + 17 := (f.ruling_caps i).2.2
  have L : (group (labels a S T) i).card ≤ finrank F (confined (relations c T) (group (labels a S T) i)) +
      finrank F (away c (rest a S i)) := split_limit q i
  have z : finrank F (confined (relations c T) (group (labels a S T) i)) ≤ 2 := by omega
  have high := (f.ruling_caps i).1
  exact ⟨z,by omega⟩

theorem local_growth (f : Frame a b c u P S T) (s : Finset T) (k : ℕ)
    (D : Submodule F (T → F)) (l : D ≤ Binary.allowed (labels a S T) (relations c T))
    (r : D ≤ confined (relations c T) s) (d : k ≤ finrank F D)
    (h : room a c S T < 9 + k) : T.card + k ≤ s.card + 22 := by
  have lim := Submodule.finrank_mono (sup_le f.all_allowed l)
  have p := Submodule.finrank_sup_add_finrank_inf_eq (beta b P T) D
  have z : beta b P T ⊓ D ≠ ⊥ := by
    intro n
    rw [n,finrank_bot] at p
    unfold beta at p
    rw [f.projected] at p
    unfold room at h
    omega
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot z
  have t := f.large_message m.1 n (confine_iff.mp (r m.2)).2
  have := Submodule.finrank_mono r
  omega

theorem impossible (f : Frame a b c u P S T) : False := by
  by_cases hi : 11 ≤ room a c S T
  · exact f.split_case hi
  have g (i) : finrank F (confined (relations c T) (group (labels a S T) i)) ≤ 1 := by
    have := f.local_rank i
    omega
  have n : Fintype.card T ≤ 27 := by rw [Fintype.card_coe]; exact f.short
  have cap : 16 + finrank F (relations c T) ≤ Fintype.card T := by
    rw [Fintype.card_coe]; exact relations_high f.unguarded
  let d := pieces (labels a S T) (relations c T)
  have inc : d ≤ relations c T := Submodule.span_le.mpr fun _ e => e.1
  have b : 9 ≤ room a c S T := f.nine
  by_cases nine : room a c S T = 9
  · apply single_short f.active (by rw [Fintype.card_coe]; exact f.long) n cap nine g
    intro x m
    have t := f.local_growth (used x) 1 (confined d (used x)) (inf_le_left.trans piece_allowed)
      (inf_le_inf inc le_rfl) (by
        apply Nat.pos_of_ne_zero
        intro z
        have l : x ∈ confined d (used x) := piece_on m
        rw [Submodule.finrank_eq_zero.mp z] at l
        exact m.2.1 l) (by omega)
    rw [Fintype.card_coe]
    omega
  apply pair_short f.active n cap (show room a c S T = 10 by omega) g
  intro x hx y hy ne
  let s := used x ∪ used y
  have dim : 2 ≤ finrank F (confined d s) := two_members hx.2.1 hy.2.1 ne
    (confine_iff.mpr ⟨piece_mem hx,fun i t => of_not_not fun z => t
      (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,z⟩))⟩)
    (confine_iff.mpr ⟨piece_mem hy,fun i t => of_not_not fun z => t
      (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z⟩))⟩)
  have l := f.local_growth s 2 (confined d s) (inf_le_left.trans piece_allowed)
    (inf_le_inf inc le_rfl) dim (by omega)
  have dis : Disjoint (used x) (used y) := different g hx hy ne
  have target : Fintype.card T ≤ (used x).card + (used y).card + 20 := by
    have sc := card_union_le (used x) (used y)
    change s.card ≤ _ at sc
    rw [Fintype.card_coe]
    omega
  exact (le_trans target (Nat.add_le_add_right
    (@card_union_of_disjoint _ _ _ (Classical.typeDecidableEq _) dis).symm.le _))

end Frame

end Audit43.Binary.Eight.Early.Weak.Fifteen
end

-- FtTriple
noncomputable section
namespace Audit43.Binary.Eight.Early.Weak
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S : Finset I}
    {P : Submodule F V} {u : V}

/-- No cost hypothesis beyond the plane block support table is needed
at fifteen when the small neighbour is full. -/
theorem no_fifteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (size : S.card = 15)
    (g : finrank F (away a S) = 4) (plane : Layer done c) : False := by
  let T := univ.filter fun i => ∃ x : away a S, a x.val i ≠ 0
  have t : IsSupport (a.domRestrict (away a S)) T := fun i => by simp [T]
  exact (Fifteen.Frame.mk e n hu dp s size g t plane).impossible

theorem ten_out (wide : Wide27) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (dp : finrank F P = 3) (h : Along a c u P S) (small : S.card ≤ 15)
    (plane : Layer done b) : finrank F (away c S) ≤ 9 := by
  by_contra! z
  have g := h.small_dim
  have d := h.budget
  have t := h.large_height
  have cap := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ t)
  have cap' := (rectangle (away c S)).trans (Nat.mul_le_mul_right _ (area _).1)
  have := (area (away c S)).1
  have cost := all_wide wide (away c S) (by omega) (by omega) t
  have fit := off_fit c S
  have w := (neighbour_caps e.cycle.cycle fit).2
  have q : 4 ≤ finrank F (away b Sᶜ) → 19 ≤ S.card :=
    (plane _ _ (inside_fit b S) (.inl (by omega))).2.2.2.2.1
  have x := (containing_cost e.cycle.cycle cost fit).2
  rw [card_compl] at x
  omega

theorem at_least_sixteen (sq : Square22) (wide : Wide27) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) : 16 ≤ S.card := by
  by_contra! sm
  have h := ruling_neighbours e hu (P:=P) (by omega) s
  obtain ⟨_,l,r⟩ := supports sq e n
  have z := ten_out wide e n dp h (by omega) l
  have := h.small_dim
  have := h.budget
  exact no_fifteen e n hu dp s (by omega) (by omega) r

theorem lower16 (sq : Square22) (wide : Wide27) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (v : V) (hv : v ≠ 0) : Lower (b.comp (ruling v)) 3 16 := by
  intro P p T t
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (t x i f)
  exact (at_least_sixteen sq wide e n hv (P:=P) p s).trans (card_le_card sub)

theorem lower17 (sq : Square22) (wide : Wide27) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (v : V) (hv : v ≠ 0) : Lower (b.comp (ruling v)) 3 17 := by
  intro P p T t
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (t x i f)
  have d : finrank F P = 3 := p
  have low := at_least_sixteen sq wide e n hv d s
  have r := ruling_neighbours e hv (P:=P) (by rw [d]; decide) s
  apply le_trans _ (card_le_card sub)
  by_contra! sm
  have z : finrank F (away c S) ≤ 8 := by
    by_contra! big
    have m := nine27 sq wide e n big r.large_height (off_fit c S)
    rw [card_compl] at m
    omega
  have := r.budget
  have lim := r.small_dim
  rw [d] at lim
  exact no_sixteen e n hv d s (by omega) (by omega) (lower16 sq wide e.cycle.cycle n)
    (supports sq e n).2.2

theorem start_rules (sq : Square22) (wide : Wide27) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) : Early.RulingStart b := by
  intro v nv
  obtain ⟨u,w⟩ := full22 sq e n v nv
  refine ⟨⟨lower17 sq wide e n v nv,u⟩,?_,w⟩
  rw [← flip_row]
  exact lower17 sq wide e.reverse n v nv

theorem plane_supports (sq : Square22) (wide : Wide27) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) : PlaneSupports a ∧ PlaneSupports b ∧ PlaneSupports c :=
  Early.support_iteration e n (start_rules sq wide e.cycle.cycle n)
    (start_rules sq wide e n) (start_rules sq wide e.cycle n)

end Audit43.Binary.Eight.Early.Weak
end

-- EarlyTriples
/-! Unconditional first bounds on the support of rulings and of two-row spaces. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

variable {c : M →ₗ[F] (I → F)}

theorem rules (e : Exact a b c) (n : Fintype.card I ≤ 42) : Early.RulingStart b :=
  Weak.start_rules sq22 wide27 e n

theorem block_table (e : Exact a b c) (n : Fintype.card I ≤ 42) :
    PlaneSupports a ∧ PlaneSupports b ∧ PlaneSupports c :=
  Weak.plane_supports sq22 wide27 e n

end Audit43.Binary.Eight.Early.WideGrowth
end

noncomputable section
namespace Audit43.Growth
open Module

-- GrowthLast
/-! If the last image contributes one dimension and both earlier mixed
increments are tight, the first two gains in the pure bound cannot both
be maximal. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W L H : Submodule K E} {a b c : E →ₗ[K] E}

omit [FiniteDimensional K E] in
private theorem backward (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b)
    (inc : V ≤ V₁) (inc' : V₁ ≤ V₂) (inc'' : V₂ ≤ W) (cv : V.map c ≤ W)
    (ta : W ⊓ W.comap a = V)
    (lb : L = V ⊓ V₁.comap b) (cl : L.map c ≤ V₁) :
    L.map b ≤ V ⊔ (V ⊓ V₂.comap c : Submodule K E).map a ∧
    L.map c ≤ V ⊔ (V ⊓ (V₁ ⊔ V.map c : Submodule K E).comap b : Submodule K E).map a := by
  have sub (x) (mx : x ∈ L) :
      b x ∈ V ⊔ (V ⊓ V₂.comap c : Submodule K E).map a ∧
      c x ∈ V ⊔ (V ⊓ (V₁ ⊔ V.map c : Submodule K E).comap b : Submodule K E).map a := by
    have bx : b x ∈ V₁ := (show x ∈ V ⊓ V₁.comap b from lb ▸ mx).2
    have cx : c x ∈ V₁ := cl ⟨x,mx,rfl⟩
    rw [av] at bx cx
    obtain ⟨u,hu,_,⟨y,hy,rfl⟩,ey⟩ := Submodule.mem_sup.mp bx
    obtain ⟨v,hv,_,⟨z,hz,rfl⟩,ez⟩ := Submodule.mem_sup.mp cx
    have bsmall : V.map b ≤ V₂ := by rw [bv]; exact le_sup_right
    have by' : b z ∈ V₂ := bsmall ⟨z,hz,rfl⟩
    have dz : b z - c y ∈ V := by
      have q : b z - c y ∈ W := W.sub_mem (inc'' by') (cv ⟨y,hy,rfl⟩)
      have r : a (b z - c y) = c u - b v := by
        rw [map_sub,swap ab,swap ac,show a z = c x - v from eq_sub_of_add_eq'
          (by exact ez),show a y = b x - u from eq_sub_of_add_eq' (by exact ey),
          map_sub,map_sub,swap bc]
        abel
      have p : a (b z - c y) ∈ W := by
        rw [r]
        exact W.sub_mem (cv ⟨u,hu,rfl⟩) (inc'' (bsmall ⟨v,hv,rfl⟩))
      rw [← ta]
      exact ⟨q,p⟩
    have cy : c y ∈ V₂ := by
      have := V₂.sub_mem by' (inc' (inc dz))
      rwa [sub_sub_cancel] at this
    have bz : b z ∈ V₁ ⊔ V.map c :=
      Submodule.mem_sup.mpr ⟨_,inc dz,_,⟨y,hy,rfl⟩,sub_add_cancel ..⟩
    exact ⟨Submodule.mem_sup.mpr ⟨u,hu,_,⟨y,⟨hy,cy⟩,rfl⟩,ey⟩,
      Submodule.mem_sup.mpr ⟨v,hv,_,⟨z,⟨hz,bz⟩,rfl⟩,ez⟩⟩
  constructor
  · rintro _ ⟨x,m,rfl⟩
    exact (sub x m).1
  rintro _ ⟨x,m,rfl⟩
  exact (sub x m).2

private theorem forward (ab : Commute a b) (av : V₁ = V ⊔ V.map a)
    (aW : V.map a ≤ W) (bW : V.map b ≤ W)
    (M : Submodule K E) (wm : W ⊔ (V.map a).map a ≤ M)
    (l : L ≤ V) (bh : L.map b ≤ V ⊔ H.map a)
    (small : L.map b ≤ V₁) (lh : L ≤ H) :
    finrank K (M ⊔ (V.map b).map b : Submodule K E) + 2*finrank K L ≤
      finrank K M + finrank K V + finrank K H := by
  have s : L.map (a.comp b) ≤ M := by
    rw [av] at small
    rintro _ ⟨x,m,rfl⟩
    apply wm
    obtain ⟨y,my,z,mz,eq⟩ := Submodule.mem_sup.mp (small ⟨x,m,rfl⟩)
    change a (b x) ∈ _
    rw [← eq,map_add]
    exact Submodule.mem_sup.mpr ⟨_,aW ⟨y,my,rfl⟩,_,⟨z,mz,rfl⟩,rfl⟩
  have p := bound lh s
  have t : L.map (b.comp b) ≤ M ⊔ H.map (a.comp b) := by
    rw [sq_image]
    apply le_trans (Submodule.map_mono bh)
    rw [Submodule.map_sup]
    refine sup_le (bW.trans ((le_sup_left.trans wm).trans le_sup_left)) ?_
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact le_sup_right (a:=M) (b:=H.map (a.comp b)) ⟨x,hx,swap ab x⟩
  have k := bound l t
  rw [sq_image] at k
  have := Submodule.finrank_mono (sup_le_sup (le_sup_left (a:=M) (b:=H.map (a.comp b))) (le_refl ((V.map b).map b)))
  omega

theorem last_gain (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (cb : finrank K (V₁ ⊔ V.map c : Submodule K E) ≤ finrank K V₂)
    (d₃ : finrank K W = finrank K V₂ + 1)
    (ta : W ⊓ W.comap a = V)
    (tb : W ⊓ (W ⊔ W.map a : Submodule K E).comap b = V₁) :
    finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c : Submodule K E)
      + 3 * finrank K V₁ + finrank K V + 2 ≤ finrank K W + 4 * finrank K V₂ := by
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bW : V.map b ≤ W := by
    apply le_trans _ inc''
    rw [bv]; exact le_sup_right
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  let L := V ⊓ V₁.comap b
  have l : L ≤ V := inf_le_left
  have bl : L.map b ≤ V₁ := Submodule.map_le_iff_le_comap.mpr inf_le_right
  have cl : L.map c ≤ V₁ := by
    have s : V₁.map c ≤ W ⊔ W.map a := by
      rw [av,Submodule.map_sup]
      exact sup_le (cW.trans le_sup_left) ((commute_map ac cW).trans le_sup_right)
    rintro _ ⟨x,m,rfl⟩
    rw [← tb]
    refine ⟨cW ⟨x,m.1,rfl⟩,Submodule.mem_comap.mpr ?_⟩
    rw [swap bc]
    exact s ⟨b x,m.2,rfl⟩
  obtain ⟨p,q⟩ := backward ab ac bc av bv inc inc' inc'' cW ta rfl cl
  have h := square_bound aW
  rw [← av] at h
  have z := forward ab av aW bW _ le_rfl l p bl
    (le_inf l (Submodule.map_le_iff_le_comap.mp (cl.trans inc')))
  have z' := forward ac av aW cW _ (le_sup_left (b:=(V.map b).map b)) l q cl
    (le_inf l (Submodule.map_le_iff_le_comap.mp (bl.trans le_sup_left)))
  have dl := increment V₁ V b
  rw [← bv] at dl
  have k := increment V₂ V c
  rw [← cv] at k
  have e := increment (V₁ ⊔ V.map c) V b
  rw [sup_right_comm,← bv,← cv] at e
  unfold L at z z'
  omega
end

-- GrowthLimits
/-! Bounds for three, six and seven extra dimensions. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W L : Submodule K E} {a b c : E →ₗ[K] E}

private def bad (v w p k : ℕ) : Prop :=
  (w ≤ v+3 ∧ w+5 ≤ p ∧ k=1) ∨ (w ≤ v+6 ∧ w+9 ≤ p ∧ k=3) ∨
    (w ≤ v+7 ∧ w+11 ≤ p ∧ k=3)

set_option maxHeartbeats 800000 in
private theorem ordered_limit {k : ℕ} (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (cb : finrank K (V₁ ⊔ V.map c : Submodule K E) ≤ finrank K V₂)
    (risk : bad (finrank K V) (finrank K W)
      (finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c : Submodule K E)) k) :
    finrank K V₁ ≤ finrank K V + k := by
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bW : V.map b ≤ W := by
    apply le_trans _ inc''
    rw [bv]; exact le_sup_right
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  have decr : finrank K W + finrank K V₁ ≤ finrank K V₂ + finrank K V₂ := by
    have z := Submodule.finrank_sup_add_finrank_inf_eq V₂ (V₁ ⊔ V.map c)
    rw [← sup_assoc,sup_eq_left.mpr inc',← cv] at z
    have l := Submodule.finrank_mono
      (le_inf inc' (le_sup_left (b:=V.map c)))
    omega
  have s : V₁.map b ≤ W ⊔ W.map a := by
    rw [av,Submodule.map_sup]
    exact sup_le (bW.trans le_sup_left) ((commute_map ab bW).trans le_sup_right)
  have t : V₂.map c ≤ W ⊔ W.map a ⊔ W.map b := by
    rw [bv,av,Submodule.map_sup,Submodule.map_sup]
    exact sup_le ((sup_le (cW.trans le_sup_left) ((commute_map ac cW).trans le_sup_right)).trans
      le_sup_left) ((commute_map bc cW).trans le_sup_right)
  have m := bound i aW
  have n := bound (inc'.trans inc'') s
  have o := bound inc'' t
  have r := Submodule.finrank_mono (sup_le_sup
    (sup_le_sup (sup_le_sup (le_refl W) (Submodule.map_mono (f:=a) aW))
      (Submodule.map_mono (f:=b) bW)) (Submodule.map_mono (f:=c) cW))
  unfold bad at risk
  by_contra! high
  have d₃ : finrank K W = finrank K V₂ + 1 := by omega
  have ta := tight i aW (by omega)
  have tb := tight (inc'.trans inc'') s (by omega)
  have := last_gain ab ac bc av bv cv cb d₃ ta tb
  omega

private theorem limit {k : ℕ} (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (risk : bad (finrank K V) (finrank K (step V a b c)) (finrank K (pure V a b c)) k) :
    finrank K (V ⊔ V.map a : Submodule K E) ≤ finrank K V + k := by
  rcases le_total (finrank K (V ⊔ V.map a ⊔ V.map c : Submodule K E))
    (finrank K (V ⊔ V.map a ⊔ V.map b : Submodule K E)) with e|e
  · exact ordered_limit ab ac bc rfl rfl rfl e risk
  have s : step V a b c = step V a c b := sup_right_comm _ _ _
  have u : pure V a b c = pure V a c b := by rw [pure,pure,s]; exact sup_right_comm _ _ _
  rw [u,s] at risk
  exact ordered_limit ac ab bc.symm rfl rfl rfl e risk

private theorem limits {k : ℕ} (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (risk : bad (finrank K V) (finrank K (step V a b c)) (finrank K (pure V a b c)) k) :
    finrank K (V ⊔ V.map a : Submodule K E) ≤ finrank K V + k ∧
    finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K V + k ∧
    finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K V + k := by
  refine ⟨limit ab ac bc risk,?_,?_⟩
  · have s : step V a b c = step V b a c := by unfold step; rw [sup_right_comm V]
    have u : pure V a b c = pure V b a c := by
      rw [pure,pure,s,sup_right_comm (step V b a c)]
    rw [u,s] at risk
    exact limit ab.symm bc ac risk
  have s : step V a b c = step V c a b := by
    unfold step
    rw [sup_right_comm (V ⊔ V.map a : Submodule K E),sup_right_comm V]
  have u : pure V a b c = pure V c a b := by
    rw [pure,pure,s,sup_right_comm (step V c a b ⊔ (V.map a).map a : Submodule K E),
      sup_right_comm (step V c a b)]
  rw [u,s] at risk
  exact limit ac.symm bc.symm ab risk

omit [FiniteDimensional K E] in
theorem step_maps (V : Submodule K E) (a b c : E →ₗ[K] E) :
    V.map a ≤ step V a b c ∧ V.map b ≤ step V a b c ∧ V.map c ≤ step V a b c :=
  ⟨(le_sup_right.trans le_sup_left).trans le_sup_left, le_sup_right.trans le_sup_left,
    le_sup_right⟩

private theorem final_limit {k : ℕ} (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (risk : bad (finrank K V) (finrank K (step V a b c)) (finrank K (pure V a b c)) k) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 3*k := by
  obtain ⟨ha,hb,hc⟩ := limits ab ac bc risk
  obtain ⟨sa,sb,sc⟩ := step_maps V a b c
  have pa := square_bound sa
  have pb := square_bound (sb.trans (le_sup_left (b:=(V.map a).map a)))
  have pc := square_bound (sc.trans
      ((le_sup_left (b:=(V.map a).map a)).trans (le_sup_left (b:=(V.map b).map b))))
  unfold pure
  omega

theorem growth3 (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (h : finrank K (step V a b c) ≤ finrank K V + 3) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 4 := by
  by_contra! high
  have := final_limit (V:=V) (k:=1) ab ac bc (Or.inl ⟨h,by omega,rfl⟩)
  omega

theorem growth6 (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (h : finrank K (step V a b c) ≤ finrank K V + 6) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 9 := by
  by_contra! high
  have := final_limit (V:=V) (k:=3) ab ac bc (Or.inr (Or.inl ⟨h,by omega,rfl⟩))
  omega

theorem growth7 (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (h : finrank K (step V a b c) ≤ finrank K V + 7) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 10 := by
  by_contra! high
  have := final_limit (V:=V) (k:=3) ab ac bc (Or.inr (Or.inr ⟨h,by omega,rfl⟩))
  omega
end

end Audit43.Growth
end
