import BinaryMM.C38Shortening

/-!
# 39. Excluding a ten-position ruling plane
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Boundary ShortFour FullThirtyThree

-- TenSplit
/-! Every mixed test through sixteen splits into disjoint rank-one words. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
variable {x y : M}
include z

theorem split (m : x ∈ part a T) (h : 2 ≤ rk x) (len : weight a x ≤ 16) :
    ∃ y z : M, y ∈ part a T ∧ z ∈ part a T ∧ rk y = 1 ∧ rk z = 1 ∧
      y + z = x ∧ weight a y + weight a z = weight a x := by
  have dim : finrank F (part a (supp a x)) = 2 := by
    rcases z.prelim m h with e|e
    · exact e.2.2.2
    exact (e.2 (by omega)).2 (by omega)
  have hi := z.min_mixed m h
  have lt : lineOf x < part a (supp a x) := by
    refine lt_of_le_of_ne (in_short (fits a x)) ?_
    intro eq
    have nx : x ≠ 0 := by
      intro y
      rw [y] at hi
      simp [weight,supp,ones] at hi
    rw [← eq] at dim
    rw [lineOf,finrank_span_singleton nx] at dim
    omega
  obtain ⟨y,hy,out⟩ := exists_mem_notMem_of_lt lt
  have ny : y ≠ 0 := fun u => out (u.symm ▸ (lineOf x).zero_mem)
  have nd : x-y ≠ 0 := fun e => out ((sub_eq_zero.mp e) ▸ mem_line x)
  have sub := within hy
  have cover : supp a (x-y) = supp a x \ supp a y := by
    ext i
    have b : a y i = 1 → a x i = 1 := fun q =>
      (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,q⟩))).2
    simp only [supp,ones,mem_sdiff,mem_filter,mem_univ,true_and,map_sub,Pi.sub_apply]
    rcases binary_scalar (a x i) with e|e <;>
      rcases binary_scalar (a y i) with f|f <;> simp [e,f] at b ⊢
  have both : weight a y + weight a (x-y) = weight a x := by
    unfold weight at len ⊢
    rw [cover,card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have i : y ∈ part a T := part_le a (within m) hy
  have j := (part a T).sub_mem m i
  have u := (test_budget z.exact.cycle y).1
  have v := (test_budget z.exact.cycle (x-y)).1
  have l := z.min_mixed i
  have r := z.min_mixed j
  have := positive ny
  have := positive nd
  exact ⟨y,x-y,i,j,by omega,by omega,add_sub_cancel _ _,both⟩

theorem light (m : x ∈ part a T) (n : x ≠ 0) (w : weight a x ≤ 13) : rk x = 1 := by
  have := z.min_mixed m
  have := positive n
  omega

omit z in
theorem weights (a : M →ₗ[F] (I → F)) (x : M) : weight a x = mass (a x) := by
  simp only [mass,TwentyThree.one,sum_boole,Nat.cast_id]
  rfl

omit z in
theorem pair_count (a : M →ₗ[F] (I → F)) (x y : M) :
    weight a x + weight a y + weight a (x+y) = 2 * (supp a x ∪ supp a y).card := by
  rw [weights,weights,weights]
  exact count_pair _ _ _

omit z in
theorem four (r : Ready a b c) (n : x ≠ 0) : 4 ≤ weight a x := by
  have := (test_budget r.exact.cycle x).1
  have := positive n
  omega

end TenCase
end

-- TenReserve
/-! Dimensions left by a nonzero projected message on the 32 positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable (z : TenCase a b c u P T)
include z

theorem exactly : Fintype.card (Tickets b P T) = 63 := by
  have k := z.toSevenCase.zero
  rw [compl_compl] at k
  have d := project_balance b (intoP P) T
  rw [intoP_dim,z.plane,k] at d
  have e : finrank F (DCode b P T) = 6 := by unfold DCode; omega
  have cnt := pts_count (X:=DCode b P T)
  rw [e] at cnt
  unfold Tickets
  rw [Fintype.card_coe]
  omega

theorem ticket (st : S ⊆ T) (w : 2 ≤ width (part a S))
    (d : 3 ≤ finrank F (away b S)) : ∃ t : Tickets b P T, S ⊆ reserve t := by
  have i := z.confined st w
  have j := z.projected_kernel i
  obtain ⟨Y,m,n⟩ := exists_mem_notMem_of_lt
    (show away b S ⊓ away b T < away b S from lt_of_le_of_ne inf_le_left
      (by intro h; rw [h] at j; omega))
  let y : intoP P := ⟨Y,i m⟩
  let p : DCode b P T := ⟨project b (intoP P) T y,⟨y,rfl⟩⟩
  have np : p ≠ 0 := fun e => n ⟨m,LinearMap.mem_ker.mpr (congrArg Subtype.val e)⟩
  let t : Tickets b P T := ⟨p,mem_pts.mpr np⟩
  refine ⟨t,fun k mk => mem_compl.mpr ?_⟩
  intro a
  rcases mem_union.mp a with g|g
  · exact mem_compl.mp g (st mk)
  exact ((hit_eq t y rfl _).mp g).2 (away_iff.mp m _ mk)

theorem reserve_cap (j : Joint b P Tᶜ J) (lo : 11 ≤ J.card) :
    let N := (Tᶜ ∪ J)ᶜ
    N.card + J.card = 32 ∧ finrank F (part a N) ≤ 3 ∧
      (2 ≤ width (part a N) → N.card ≤ 20) ∧
      (N.card = 20 → finrank F (part a N) = 3) := by
  intro N
  have st : N ⊆ T := (compl_subset_compl.mpr subset_union_left).trans_eq (compl_compl T)
  have size : N.card + J.card = 32 := by
    unfold N
    rw [card_compl,card_union_of_disjoint j.disjoint,card_compl]
    have upper := card_le_univ (Tᶜ ∪ J)
    rw [card_union_of_disjoint j.disjoint,card_compl] at upper
    have := card_le_univ T
    have := z.size
    omega
  have ub : finrank F (part a N) ≤ 3 := by
    have := z.toSevenCase.tight (by rwa [compl_compl] : N ⊆ Tᶜᶜ) (by omega)
    omega
  refine ⟨size,ub,?_,?_⟩
  · intro high
    by_contra! bad
    have h : width (part a N) ≤ 1 := (z.joint_cap j (by omega)).2
    omega
  intro sm
  have zc := z.large
  rw [compl_compl,z.size] at zc
  have za := z.seven
  obtain ⟨_,hc,l,m⟩ := j.losses_of z.exact z.hu z.kept z.estimates.orthogonal
      z.plane (card_pos.mp (by omega))
  unfold N at sm ub size ⊢
  rw [part,compl_compl] at ub ⊢
  have := z.cycle.cycle.four (off_fit c (Tᶜ ∪ J)) (.inr hc)
  omega

theorem tickets (t : Tickets b P T) :
    finrank F (part a (reserve t)) ≤ 3 ∧
    (2 ≤ width (part a (reserve t)) → (reserve t).card ≤ 20) ∧
    ((reserve t).card = 20 → finrank F (part a (reserve t)) = 3) := by
  obtain ⟨y,hy⟩ := t.val.property
  obtain ⟨j,ne⟩ := active_ticket t
  have low := z.eleven (J:=touched t) y.property (fun i => by simpa using hit_eq t y hy i) ne
  exact (z.reserve_cap j low).2

end TenCase
end

-- TenSixes
/-! The three residual sixes at a mixed word of weight fourteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {R : Finset I}
omit [Fintype I] in
theorem mark_sum_pair (x y : T → F) :
    marks T x ∪ marks T (x+y) = marks T x ∪ marks T y := by
  ext i
  by_cases h : i ∈ T
  · let j : T := ⟨i,h⟩
    change j.val ∈ _ ↔ j.val ∈ _
    simp only [mem_union,marks_iff,Pi.add_apply]
    exact (show ∀ a b : F, a ≠ 0 ∨ a+b ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 by decide) _ _
  have v (u : T → F) : i ∉ marks T u := by
    rintro m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact h j.property
  simp [v]

omit [Fintype I] in
theorem mark_parts (x y : T → F) (d : R.card = 18)
    (hx : marks T x ⊆ R) (hy : marks T y ⊆ R)
    (sx : 12 ≤ (marks T x).card) (sy : 12 ≤ (marks T y).card)
    (sz : 12 ≤ (marks T (x+y)).card) :
    (marks T x).card = 12 ∧ (marks T y).card = 12 ∧ (marks T (x+y)).card = 12 ∧
    Disjoint (R \ marks T x) (R \ marks T y) ∧
    Disjoint (R \ marks T x) (R \ marks T (x+y)) ∧
    Disjoint (R \ marks T y) (R \ marks T (x+y)) := by
  have u := union_subset hx hy
  have := card_le_card u
  have := marks_add x y
  have eq := eq_of_subset_of_card_le u (by omega)
  have left := (mark_sum_pair x y).trans eq
  have right := (mark_sum_pair y x).trans ((union_comm _ _).trans eq)
  rw [add_comm y x] at right
  have dj (A B : Finset I) (e : A ∪ B = R) : Disjoint (R \ A) (R \ B) := by
    apply disjoint_left.mpr
    intro i p q
    obtain ⟨m,n⟩ := mem_sdiff.mp p
    rw [← e,mem_union] at m
    exact (mem_sdiff.mp q).2 (m.resolve_left n)
  exact ⟨by omega,by omega,by omega,dj _ _ eq,dj _ _ left,dj _ _ right⟩

variable (z : TenCase a b c u P T)
include z

theorem reserve_msg (st : S ⊆ T) (w : 2 ≤ width (part a S))
    (x : T → F) (m : x ∈ (project b (away b S) T).range) (nx : x ≠ 0) :
    marks T x ⊆ T \ S ∧ 12 ≤ (marks T x).card ∧
      ((marks T x).card = 12 → finrank F (part a (S ∪ ((T \ S) \ marks T x))) = 3) := by
  obtain ⟨y,rfl⟩ := m
  let J := marks T (project b (away b S) T y)
  have inc := z.confined st w y.property
  have j : Joint b P Tᶜ J := Joint.single inc (fun i => by
    simpa using marks_project (b:=b) (T:=T) y i)
  have l : J ⊆ T \ S := by
    intro i mi
    obtain ⟨p,q⟩ := (marks_project y i).mp mi
    exact mem_sdiff.mpr ⟨p,fun g => q (away_iff.mp y.property i g)⟩
  have e : S ∪ ((T \ S) \ J) = (Tᶜ ∪ J)ᶜ := by
    ext i
    by_cases hi : i ∈ S
    · have n : i ∉ J := fun m => (mem_sdiff.mp (l m)).2 hi
      simp [hi,st hi,n]
    simp [hi]
  have m := z.eleven inc (J:=J) (marks_project y) (marks_ne nx)
  obtain ⟨r,_,p,q⟩ := z.reserve_cap j m
  have sub : S ⊆ (Tᶜ ∪ J)ᶜ := by rw [← e]; exact subset_union_left
  have lim := p (w.trans (width_mono (part_le _ sub)))
  change J ⊆ _ ∧ 12 ≤ J.card ∧ (J.card = 12 → finrank F (part a (S ∪ ((T \ S) \ J))) = 3)
  rw [e]
  exact ⟨l,by omega,fun h => q (by omega)⟩

omit z in
theorem two_words {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (H : Submodule F X) (d : 2 ≤ finrank F H) :
    ∃ x ∈ H, ∃ y ∈ H, x ≠ 0 ∧ y ≠ 0 ∧ x+y ≠ 0 := by
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=H)
    (by intro e; rw [e,finrank_bot] at d; omega)
  have lt : Submodule.span F {x} < H := lt_of_le_of_ne
    ((Submodule.span_singleton_le_iff_mem _ _).mpr m) (by
      intro e
      rw [← e,finrank_span_singleton n] at d
      omega)
  obtain ⟨y,k,w⟩ := exists_mem_notMem_of_lt lt
  exact ⟨x,m,y,k,n,fun e => w (e.symm ▸ Submodule.zero_mem _),
    fun e => w (((Square.add_zero_iff _ _).mp e) ▸ Submodule.subset_span (Set.mem_singleton x))⟩

end TenCase
end

-- TenThree
/-! Each residual six gives one additional independent test. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

def Six (a : M →ₗ[F] (I → F)) (T S J : Finset I) :=
  J ⊆ T \ S ∧ J.card = 6 ∧ finrank F (part a (S ∪ J)) = 3

variable (z : TenCase a b c u P T)
include z

theorem sixes {x : M} (m : x ∈ part a T) (h : 2 ≤ rk x) (l : weight a x = 14) :
    ∃ E J K : Finset I, Six a T (supp a x) E ∧ Six a T (supp a x) J ∧ Six a T (supp a x) K ∧
      Disjoint E J ∧ Disjoint E K ∧ Disjoint J K := by
  let S := supp a x
  have st : S ⊆ T := within m
  have size : S.card = 14 := l
  have w : 2 ≤ width (part a S) := h.trans (width_mono (in_short (fits a x)))
  have d : finrank F (away b S) = 4 := by
    unfold S
    rcases z.prelim m h with p|p
    · exact p.2.1
    omega
  have R : (T \ S).card = 18 := by rw [card_sdiff_of_subset st,size,z.size]
  let D := (project b (away b S) T).range
  have k : 2 ≤ finrank F D := by
    have := project_balance b (away b S) T
    have := z.projected_kernel (z.confined st w)
    unfold D; omega
  obtain ⟨f,u,g,v,p,q,t⟩ := two_words D k
  obtain ⟨l1,e1,w1⟩ := z.reserve_msg st w f u p
  obtain ⟨l2,e2,w2⟩ := z.reserve_msg st w g v q
  obtain ⟨l3,e3,w3⟩ := z.reserve_msg st w (f+g) (D.add_mem u v) t
  obtain ⟨n1,n2,n3,c1,c2,c3⟩ := mark_parts f g R l1 l2 e1 e2 e3
  exact ⟨_,_,_,⟨sdiff_subset,by rw [card_sdiff_of_subset l1,n1,R],w1 n1⟩,
    ⟨sdiff_subset,by rw [card_sdiff_of_subset l2,n2,R],w2 n2⟩,
    ⟨sdiff_subset,by rw [card_sdiff_of_subset l3,n3,R],w3 n3⟩,c1,c2,c3⟩

omit z in
theorem Six.le (r : Six a T S J) (st : S ⊆ T) : S ∪ J ⊆ T :=
  union_subset st (r.1.trans sdiff_subset)

omit z in
theorem Six.disjoint (r : Six a T S J) : Disjoint S J :=
  disjoint_left.mpr fun _ m n => (mem_sdiff.mp (r.1 n)).2 m

end TenCase
end

-- TenColors
/-! The three rows and their available directions inside the seven-space. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y : M}

def Color (G : Space) (p : V) := p ∈ Out (rev G) ∧ p ≠ 0

def row (G : Space) (p : V) : Space := G ⊓ (ruling p).range

theorem row_low (m : x ∈ row G p) : rk x ≤ 1 := by
  obtain ⟨t,e⟩ := m.2
  rw [← e]
  have n : (Costing.unit 0) ≠ 0 := fun h =>
    one_ne_zero (by simpa [Costing.unit] using congrFun h 0 : (1:F)=0)
  by_cases a : t = 0
  · rw [a,map_zero,show (0 : M) = ruling 0 (Costing.unit 0) by ext; simp [ruling]]
    exact simple_bound n
  exact simple_bound a

theorem color_of (m : ruling p q ∈ G) (np : p ≠ 0) (nq : q ≠ 0) : Color G p := by
  obtain ⟨i,t⟩ := Function.ne_iff.mp nq
  have y := (binary_scalar (q i)).resolve_left t
  have h : transpose4 (ruling p q) ∈ rev G := rev_mem m
  have v : mv (transpose4 (ruling p q)) (Costing.unit i) ∈ Out (rev G) :=
    values _ ⟨_,h⟩ _
  rw [Costing.entry] at v
  refine ⟨?_,np⟩
  convert v using 1
  ext j
  change p j = q i * p j
  rw [y,one_mul]

theorem pure (m : x ∈ G) (n : rk x = 1) : ∃ p, Color G p ∧ x ∈ row G p := by
  obtain ⟨p,q,np,nq,rfl⟩ := factor_one n
  exact ⟨p,color_of m np nq,m,q,rfl⟩

theorem color_add (r : Color G p) (s : Color G q) (d : p ≠ q) : Color G (p+q) :=
  ⟨Submodule.add_mem _ r.1 s.1,nzsum d⟩

theorem row_sep (r : Color G p) (s : Color G q) (d : p ≠ q)
    (m : x ∈ row G p) (n : x ∈ row G q) : x = 0 := by
  obtain ⟨v,e⟩ := m.2
  obtain ⟨w,f⟩ := n.2
  have ax : Axes p q := ⟨r.2,s.2,d⟩
  have h : (v,0) = ((0 : V),w) := ax.inj (by simp [mix_apply,e,f])
  rw [← e,(Prod.mk.inj h).1,map_zero]

theorem row_upp (r : Color G p) : finrank F (row G p) ≤ 4 :=
  (Submodule.finrank_mono (show row G p ≤ _ from inf_le_right)).trans_eq
    ((LinearMap.finrank_range_of_inj (Global.inj_rule r.2)).trans vdim)

theorem row_plane (G : Space) : G ≤ rev (intoP (Out (rev G))) := by
  intro x h
  have e : transpose4 x ∈ intoP (Out (rev G)) := by
    have col (j : Fin 4) : (fun i => transpose4 x i j) ∈ Out (rev G) := by
      have m : mv (transpose4 x) (Costing.unit j) ∈ Out (rev G) :=
        values _ ⟨_,rev_mem h⟩ _
      simpa [Costing.entry] using m
    exact ⟨fun j => ⟨_,col j⟩,rfl⟩
  exact rev_mem e

theorem row_lo (r : Color G p) (d : finrank F G = 7) (w : width G = 2) :
    3 ≤ finrank F (row G p) := by
  have sub : G ⊔ (ruling p).range ≤ rev (intoP (Out (rev G))) := by
    refine sup_le (row_plane _) ?_
    rintro _ ⟨x,rfl⟩
    have m : transpose4 (ruling p x) ∈ intoP (Out (rev G)) :=
      ⟨fun j => ⟨x j • p,Submodule.smul_mem _ _ r.1⟩,rfl⟩
    exact rev_mem m
  have h := Submodule.finrank_mono sub
  rw [dim_rev,intoP_dim,out_dim,height,rev_rev,w] at h
  have v := Submodule.finrank_sup_add_finrank_inf_eq G (ruling p).range
  rw [LinearMap.finrank_range_of_inj (Global.inj_rule r.2),vdim] at v
  unfold row
  omega

end TenCase
end

-- TenPalette
/-! Different rows meet only at zero. Their pure sums occur in common columns. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q t : V} {x y : M}

theorem four_set {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    {L : Submodule F X} (d : finrank F L = 2) {r s k : X}
    (mr : r ∈ L) (ms : s ∈ L) (nr : r ≠ 0) (ns : s ≠ 0)
    (ne : r ≠ s) (m : k ∈ L) : k = 0 ∨ k = r ∨ k = s ∨ k = r+s := by
  obtain ⟨inst,cnt⟩ := binary_size L
  let S : Finset X := {0,r,s,r+s}
  have n : r+s ≠ 0 := mt (Square.add_zero_iff r s).mp ne
  have a : r+s ≠ r := fun h => ns (add_left_cancel (h.trans (add_zero _).symm))
  have b : r+s ≠ s := fun h => nr (add_right_cancel (h.trans (zero_add _).symm))
  have sz : S.card = 4 := by
    simp [S,card_insert_of_notMem,n.symm,a.symm,b.symm,nr.symm,ns.symm,ne]
  let J := (@univ L inst).image Subtype.val
  have h : S ⊆ J := by
    intro x m
    have k : x ∈ L := by
      simp [S] at m
      rcases m with rfl|rfl|rfl|rfl
      · exact L.zero_mem
      · exact mr
      · exact ms
      exact L.add_mem mr ms
    exact mem_image.mpr ⟨⟨_,k⟩,mem_univ _,rfl⟩
  have eq : S = J := eq_of_subset_of_card_le h (by
    unfold J
    rw [card_image_of_injective _ Subtype.val_injective,card_univ,cnt,d,sz]; decide)
  have u : k ∈ J := mem_image.mpr ⟨⟨_,m⟩,mem_univ _,rfl⟩
  rwa [← eq,show S = {0,r,s,r+s} by rfl,mem_insert,mem_insert,mem_insert,mem_singleton] at u

theorem color_three (w : width G = 2) (r : Color G p) (s : Color G q) (ne : p ≠ q)
    (k : Color G t) : t = p ∨ t = q ∨ t = p+q :=
  (four_set (show finrank F (Out (rev G)) = 2 by rw [out_dim,height,rev_rev,w])
    r.1 s.1 r.2 s.2 ne k.1).resolve_left k.2

theorem row_join (r : Color G p) (s : Color G q) (d : p ≠ q)
    (m : x ∈ row G p) (n : y ∈ row G q) (nx : x ≠ 0) (ny : y ≠ 0)
    (k : rk (x+y) ≤ 1) : ∃ v, v ≠ 0 ∧ x = ruling p v ∧ y = ruling q v := by
  obtain ⟨v,e⟩ := m.2
  obtain ⟨w,f⟩ := n.2
  have ax : Axes p q := ⟨r.2,s.2,d⟩
  have u : v ≠ 0 := fun h => nx (by rw [← e,h,map_zero])
  have h : w ≠ 0 := fun h => ny (by rw [← f,h,map_zero])
  refine ⟨v,u,e.symm,?_⟩
  by_cases y : v = w
  · rw [y,f]
  rw [← e,← f] at k
  exact False.elim (Nat.not_succ_le_self 1 ((ax.high u h y).trans k))

theorem row_diff (r : Color G p) (s : Color G q) (d : p ≠ q)
    (m : x ∈ row G p) (n : y ∈ row G q) (nx : x ≠ 0) (ny : y ≠ 0)
    (k : rk (x+y) ≤ 1) : x+y ∈ row G (p+q) := by
  obtain ⟨v,_,e,f⟩ := row_join r s d m n nx ny k
  exact ⟨G.add_mem m.1 n.1,v,by rw [e,f,sum_rule]⟩

theorem column_pair (z : TenCase a b c u P T) (r : Color (part a T) p) (s : Color (part a T) q)
    (d : p ≠ q) (m : x ∈ row (part a T) p) (n : y ∈ row (part a T) q)
    (nx : x ≠ 0) (ny : y ≠ 0) (k : rk (x+y) ≤ 1) :
    18 ≤ (supp a x ∪ supp a y).card := by
  obtain ⟨v,nv,rfl,rfl⟩ := row_join r s d m n nx ny k
  have ax : Axes p q := ⟨r.2,s.2,d⟩
  exact (z.column (union_subset (within m.1) (within n.1)) (pair_active a _ _)
    (widened ax nv) (axis_pair ax nv) (axis_height nv _ _)).1

theorem row_weight (z : TenCase a b c u P T) (r : Color (part a T) p)
    (s : Color (part a T) q) (d : p ≠ q) (m : x ∈ row (part a T) p)
    (n : y ∈ row (part a T) q) (nx : x ≠ 0) (ny : y ≠ 0) :
    14 ≤ weight a x + weight a y := by
  have t := card_union_le (supp a x) (supp a y)
  change _ ≤ weight a x + weight a y at t
  by_cases h : 2 ≤ rk (x+y)
  · have := z.min_mixed ((part a T).add_mem m.1 n.1) h
    have := pair_count a x y
    omega
  exact (by decide : 14 ≤ 18).trans ((column_pair z r s d m n nx ny (by omega)).trans t)

end TenCase
end

-- TenLocalPair
/-! An ordered disjoint splitting of a fourteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y e : M}

structure Couple (a : M →ₗ[F] (I → F)) (T : Finset I) (p q : V) (x y : M) : Prop where
  cp : Color (part a T) p
  cq : Color (part a T) q
  neq : p ≠ q
  xp : x ∈ row (part a T) p
  yq : y ∈ row (part a T) q
  nx : x ≠ 0
  ny : y ≠ 0
  big : 2 ≤ rk (x+y)
  wt : weight a x + weight a y = 14
  len : weight a (x+y) = 14

omit [Fintype I] in
theorem zero_rank : rk 0 ≤ 1 := row_low ((row ⊤ 0).zero_mem)

theorem inclusive (a : M →ₗ[F] (I → F)) (x y : M)
    (h : weight a x + weight a y = weight a (x+y)) : supp a (x+y) = supp a x ∪ supp a y := by
  apply eq_of_subset_of_card_le
  · intro i hi
    have t := (mem_filter.mp hi).2
    by_contra n
    rw [mem_union,not_or] at n
    rw [map_add,Pi.add_apply,fits a x _ (mem_line x) i n.1,
      fits a y _ (mem_line y) i n.2,zero_add] at t
    exact zero_ne_one t
  exact (card_union_le _ _).trans h.le

theorem mk_couple (z : TenCase a b c u P T)
    (m : e ∈ part a T) (h : 2 ≤ rk e) (l : weight a e = 14) :
    ∃ p q x y, Couple a T p q x y ∧ e = x+y := by
  obtain ⟨x,y,i,j,r,s,rfl,w⟩ := z.split m h (by omega)
  obtain ⟨p,cp,xp⟩ := pure i r
  obtain ⟨q,cq,yq⟩ := pure j s
  have d : p ≠ q := by
    rintro rfl
    exact Nat.not_succ_le_self 1 (h.trans (row_low ((row _ _).add_mem xp yq)))
  exact ⟨p,q,x,y,⟨cp,cq,d,xp,yq,nz_of_one r,nz_of_one s,h,w.trans l,l⟩,rfl⟩

namespace Couple

variable (k : Couple a T p q x y)
include k

theorem swap : Couple a T q p y x :=
  ⟨k.cq,k.cp,k.neq.symm,k.yq,k.xp,k.ny,k.nx,by rw [add_comm]; exact k.big,
    by rw [add_comm]; exact k.wt,by rw [add_comm]; exact k.len⟩

theorem sub : supp a (x+y) ⊆ T := within ((part a T).add_mem k.xp.1 k.yq.1)

theorem pair : supp a (x+y) = supp a x ∪ supp a y :=
  inclusive a x y (k.wt.trans k.len.symm)

theorem dim (z : TenCase a b c u P T) : finrank F (part a (supp a (x+y))) = 2 := by
  have t := k.len
  rcases z.prelim ((part a T).add_mem k.xp.1 k.yq.1) k.big with e|e
  · exact e.2.2.2
  omega

theorem distinct : x ≠ y := by
  intro e
  exact k.nx (row_sep k.cp k.cq k.neq k.xp (e.symm ▸ k.yq))

theorem first : x ∈ part a (supp a (x+y)) := by
  rw [k.pair]
  exact part_le a subset_union_left ((in_short (fits a x)) (mem_line x))

theorem second : y ∈ part a (supp a (x+y)) := by
  rw [add_comm]
  exact k.swap.first

theorem cases (z : TenCase a b c u P T) (m : e ∈ part a (supp a (x+y))) :
    e = 0 ∨ e = x ∨ e = y ∨ e = x+y :=
  four_set (k.dim z) k.first k.second k.nx k.ny k.distinct m

theorem total (z : TenCase a b c u P T) : weight a x ≤ 10 := by
  have := four z.toReady k.ny
  have := k.wt
  omega

end Couple

omit [Fintype I] in
theorem plus_out {G : Space} (ny : y ∉ G) (m : x ∈ G) : y+x ∉ G :=
  fun h => ny ((cancel_r y x) ▸ G.add_mem h m)

end TenCase
end

-- TenExtendRow
/-! A mixed fourteen extends in one of its two row directions on each residual six. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y e : M}

def Added (a : M →ₗ[F] (I → F)) (x y : M) (J : Finset I) (e : M) :=
  e ∈ part a (supp a (x+y) ∪ J) ∧ e ∉ part a (supp a (x+y))

omit [Fintype I] in
theorem cancel_mix (e x y : M) : e+x+(x+y) = e+y := by rw [add_assoc,cancel_l]

omit [Fintype I] in
theorem exchange (e x y : M) : e+x+y = e+y+x := by rw [add_assoc,add_comm x,add_assoc]

namespace Couple
variable (k : Couple a T p q x y)
include k

theorem add_left (v : Added a x y J e) : Added a x y J (e+x) :=
  ⟨(part _ _).add_mem v.1 (part_le a subset_union_left k.first),plus_out v.2 k.first⟩

theorem add_right (v : Added a x y J e) : Added a x y J (e+y) :=
  ⟨(part _ _).add_mem v.1 (part_le a subset_union_left k.second),plus_out v.2 k.second⟩

theorem add_both (v : Added a x y J e) : Added a x y J (e+(x+y)) := by
  rw [← add_assoc]
  exact k.add_right (k.add_left v)

theorem add_live (r : Six a T (supp a (x+y)) J) (v : Added a x y J e) : e ∈ part a T :=
  part_le a (r.le k.sub) v.1

omit k in
theorem add_nz (v : Added a x y J e) : e ≠ 0 :=
  fun h => v.2 (h.symm ▸ (part _ _).zero_mem)

theorem opposing (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J)
    (v : Added a x y J e) : rk e = 1 ∨ rk (e+(x+y)) = 1 := by
  have card := r.2.1
  have size : (supp a (x+y) ∪ J).card = 20 := by
    rw [card_union_of_disjoint r.disjoint,card]
    exact congrArg (·+6) k.len
  have w := pair_count a e (x+y)
  have lim : supp a e ∪ supp a (x+y) ⊆ supp a (x+y) ∪ J :=
    union_subset (within v.1) subset_union_left
  have := card_le_card lim
  have := k.len
  by_cases h : weight a e ≤ 13
  · exact .inl (z.light (k.add_live r v) (add_nz v) h)
  exact .inr (z.light (k.add_live r (k.add_both v)) (add_nz (k.add_both v)) (by omega))

theorem extend (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J) :
    ∃ e, Added a x y J e ∧
      (e ∈ row (part a T) p ∨ e ∈ row (part a T) q) := by
  have lt : part a (supp a (x+y)) < part a (supp a (x+y) ∪ J) :=
    lt_of_le_of_ne (part_le a subset_union_left) (by
      intro h
      have u := k.dim z
      rw [h,r.2.2] at u
      omega)
  obtain ⟨t,m,n⟩ := exists_mem_notMem_of_lt lt
  have e : ∃ v, Added a x y J v ∧ rk v = 1 := by
    have v : Added a x y J t := ⟨m,n⟩
    exact (k.opposing z r v).elim (fun d => ⟨t,v,d⟩) (fun d => ⟨_,k.add_both v,d⟩)
  obtain ⟨v,h,lo⟩ := e
  have either : ∀ e, Added a x y J e → rk e = 1 →
      (e ∈ row (part a T) p ∨ e ∈ row (part a T) q) ∨ e ∈ row (part a T) (p+q) := by
    intro e m d
    obtain ⟨t,ct,g⟩ := pure (k.add_live r m) d
    have w : width (part a T) = 2 := z.inside.2
    rcases color_three w k.cp k.cq k.neq ct with rfl|rfl|rfl
    · exact .inl (.inl g)
    · exact .inl (.inr g)
    exact .inr g
  rcases either v h lo with a'|hi
  · exact ⟨v,h,a'⟩
  have c := color_add k.cp k.cq k.neq
  rcases k.opposing z r (k.add_left h) with g|g
  · refine ⟨_,k.add_left h,(either _ (k.add_left h) g).resolve_right ?_⟩
    intro vx
    have mem := (row _ _).add_mem hi vx
    rw [cancel_l] at mem
    exact k.nx (row_sep k.cp c (Ne.symm (left_sum k.cq.2)) k.xp mem)
  rw [cancel_mix] at g
  refine ⟨_,k.add_right h,(either _ (k.add_right h) g).resolve_right ?_⟩
  intro vy
  have mem := (row _ _).add_mem hi vy
  rw [cancel_l] at mem
  exact k.ny (row_sep k.cq c (Ne.symm (right_sum k.cp.2)) k.yq mem)

end Couple

end TenCase
end

-- TenLocalSplit
/-! Splittings in a residual triple must use an original summand. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y e : M}

omit [Fintype I] in
theorem index_two {G L : Space} (sub : L ≤ G) (d : finrank F G ≤ finrank F L + 1)
    (m : x ∈ G) (n : y ∈ G) (no : x ∉ L) (out : y ∉ L) : x+y ∈ L := by
  have lt : L < L ⊔ lineOf x := lt_of_le_not_ge le_sup_left (fun h =>
    no (h ((le_sup_right : lineOf x ≤ L ⊔ lineOf x) (mem_line x))))
  have eq : L ⊔ lineOf x = G := Submodule.eq_of_le_of_finrank_le
    (sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr m))
    (d.trans (Submodule.finrank_lt_finrank_of_lt lt))
  rw [← eq] at n
  obtain ⟨u,ku,v,h,rfl⟩ := Submodule.mem_sup.mp n
  rcases on_line h with rfl|rfl
  · exact False.elim (out (by simpa using ku))
  rw [add_comm u,cancel_l]
  exact ku

omit [Fintype I] in
theorem sub_add {G : Space} (m : x ∈ G) (n : x+y ∈ G) : y ∈ G := by
  have := G.add_mem m n
  rwa [cancel_l] at this

theorem disjoint_of_add (h : weight a x + weight a y = weight a (x+y)) :
    Disjoint (supp a x) (supp a y) := by
  have c := card_union_add_card_inter (supp a x) (supp a y)
  rw [← inclusive a x y h] at c
  unfold weight at h
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))

namespace Couple
variable (k : Couple a T p q x y)
include k

theorem local_split (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J)
    (v : Added a x y J e) (hi : 2 ≤ rk e) (l : weight a e ≤ 16) :
    (rk (e+x) = 1 ∧ weight a (e+x) + weight a x = weight a e) ∨
    (rk (e+y) = 1 ∧ weight a (e+y) + weight a y = weight a e) := by
  obtain ⟨A,B,_,_,a1,b1,rfl,w⟩ := z.split (k.add_live r v) hi l
  let L := part a (supp a (x+y))
  have s := within v.1
  rw [inclusive a A B w] at s
  have ma := part_le a (subset_union_left.trans s) ((in_short (fits a A)) (mem_line A))
  have mb := part_le a (subset_union_right.trans s) ((in_short (fits a B)) (mem_line B))
  have atLeast : A ∈ L ∨ B ∈ L := by
    by_contra! h
    exact v.2 (index_two (part_le a subset_union_left)
      (by rw [k.dim z,r.2.2]) ma mb h.1 h.2)
  have a0 := nz_of_one a1
  have b0 := nz_of_one b1
  have bad : rk (x+y) ≠ 1 := by have := k.big; omega
  rcases atLeast with h|h
  · rcases k.cases z h with h|h|h|h
    · exact False.elim (a0 h)
    · subst A
      exact .inl (by rw [add_comm x,cancel_r,add_comm (weight a B)]; exact ⟨b1,by rwa [add_comm B]⟩)
    · subst A
      exact .inr (by rw [add_comm y,cancel_r,add_comm (weight a B)]; exact ⟨b1,by rwa [add_comm B]⟩)
    exact False.elim (bad (h ▸ a1))
  rcases k.cases z h with h|h|h|h
  · exact False.elim (b0 h)
  · subst B
    exact .inl (by rw [cancel_r]; exact ⟨a1,w⟩)
  · subst B
    exact .inr (by rw [cancel_r]; exact ⟨a1,w⟩)
  exact False.elim (bad (h ▸ b1))

theorem paired_weight (r : Six a T (supp a (x+y)) J)
    {A B : M} (m : Added a x y J A) (n : Added a x y J B) :
    weight a A + weight a B + weight a (A+B) ≤ 40 := by
  have s := card_le_card (union_subset (within m.1) (within n.1))
  rw [card_union_of_disjoint r.disjoint,r.2.1] at s
  have d : (supp a (x+y)).card = 14 := k.len
  rw [pair_count]
  omega

end Couple

end TenCase
end

-- TenQuartet
/-! A row extension is disjoint from the other summand. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y e : M}

theorem plane_count (z : TenCase a b c u P T) (m : x ∈ part a T) (n : y ∈ part a T)
    (nx : x ≠ 0) (ny : y ≠ 0) (d : x ≠ y) :
    26 ≤ weight a x + weight a y + weight a (x+y) := by
  have k := z.any_plane (union_subset (within m) (within n))
    (fun _ m => on_actual (pair_active _ x y) ⟨_,m⟩) (pair_big nx ny d)
  rw [pair_count]
  omega

namespace Couple
variable (k : Couple a T p q x y)
include k

theorem one_pure (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J)
    (v : Added a x y J e) (b : e ∈ row (part a T) p) (lo : rk (e+y) ≤ 1) :
    weight a (e+x) + weight a y = weight a (e+x+y) := by
  have b' := (row _ _).add_mem b k.xp
  have hi : 2 ≤ rk (e+x+y) := by
    by_contra! bad
    obtain ⟨s,_,m,n⟩ := row_join k.cp k.cq k.neq b k.yq (add_nz v) k.ny lo
    obtain ⟨t,_,u,w⟩ := row_join k.cp k.cq k.neq b' k.yq (add_nz (k.add_left v))
      k.ny (by omega)
    have eq : s = t := Global.inj_rule k.cq.2 (n.symm.trans w)
    rw [← eq,← m] at u
    exact k.nx (add_left_cancel (u.trans (add_zero _).symm))
  have col := column_pair z k.cp k.cq k.neq b k.yq (add_nz v) k.ny lo
  have col' := pair_count a e y
  have plane := plane_count z b.1 k.xp.1 (add_nz v) k.nx
    (fun h => v.2 (h.symm ▸ k.first))
  have cap1 := k.paired_weight r v (k.add_right (k.add_left v))
  have cap2 := k.paired_weight r (k.add_left v) (k.add_right v)
  rw [add_assoc e x y,cancel_l,← add_assoc] at cap1
  rw [add_add_add_comm,twice,zero_add] at cap2
  have := k.wt
  have := k.len
  have := k.swap.total z
  rcases k.local_split z r (k.add_right (k.add_left v)) hi (by omega) with h|h
  · rw [exchange e x,cancel_r,← exchange e x] at h
    omega
  · rw [cancel_r] at h
    exact h.2

theorem one_disjoint (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J)
    (v : Added a x y J e) (b : e ∈ row (part a T) p) :
    weight a e + weight a y = weight a (e+y) ∨
      weight a (e+x) + weight a y = weight a (e+x+y) := by
  have b' := (row _ _).add_mem b k.xp
  by_cases h : 2 ≤ rk (e+y)
  · by_cases h' : 2 ≤ rk (e+x+y)
    · have cap1 := k.paired_weight r v (k.add_right (k.add_left v))
      have cap2 := k.paired_weight r (k.add_left v) (k.add_right v)
      have cap3 := k.paired_weight r (k.add_right v) (k.add_right (k.add_left v))
      rw [add_assoc e x y,cancel_l,← add_assoc] at cap1
      rw [add_add_add_comm,twice,zero_add] at cap2
      rw [exchange e x,cancel_l,← exchange e x] at cap3
      have plane := plane_count z b.1 k.xp.1 (add_nz v) k.nx
        (fun h => v.2 (h.symm ▸ k.first))
      have := k.len
      by_cases sm : weight a (e+y) ≤ 16
      · rcases k.local_split z r (k.add_right v) h sm with l|l
        · rw [exchange e y] at l
          omega
        rw [cancel_r] at l
        exact .inl l.2
      rcases k.local_split z r (k.add_right (k.add_left v)) h' (by omega) with l|l
      · rw [exchange e x,cancel_r] at l
        omega
      rw [cancel_r] at l
      exact .inr l.2
    have := k.one_pure z r (k.add_left v) b' (by omega)
    left
    rwa [cancel_r] at this
  exact .inr (k.one_pure z r v b (by omega))

end Couple

end TenCase
end

-- TenBranch
/-! Each six enlarges a row of weight at least seven. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {p q : V} {x y e : M}

structure Branch (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V)
    (x : M) (J : Finset I) (e : M) : Prop where
  mem : e ∈ row (part a T) p
  low : 7 ≤ weight a x
  sub : supp a e ⊆ supp a x ∪ J
  hit : (J ∩ supp a e).Nonempty
  fill : weight a x = 7 → J ⊆ supp a e

namespace Couple
variable (k : Couple a T p q x y)
include k

theorem sides : Disjoint (supp a x) (supp a y) :=
  disjoint_of_add (k.wt.trans k.len.symm)

theorem branch (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J)
    (v : Added a x y J e) (b : e ∈ row (part a T) p)
    (d : weight a e + weight a y = weight a (e+y)) : Branch a T p x J e := by
  have u : supp a e ⊆ supp a x ∪ J := by
    intro i m
    have h := within v.1 m
    rw [k.pair,mem_union,mem_union] at h
    apply mem_union.mpr
    exact h.imp_left (fun t => t.resolve_right (disjoint_left.mp (disjoint_of_add d) m))
  have n : (J ∩ supp a e).Nonempty := by
    by_contra bad
    have cap : supp a e ⊆ supp a (x+y) := by
      intro i m
      exact (mem_union.mp (within v.1 m)).resolve_right (fun l => bad ⟨i,mem_inter.mpr ⟨l,m⟩⟩)
    exact v.2 (part_le a cap ((in_short (fits a e)) (mem_line _)))
  have f : supp a e ∪ supp a x ⊆ supp a x ∪ (J ∩ supp a e) := by
    intro i m
    rcases mem_union.mp m with h|h
    · rcases mem_union.mp (u h) with l|l
      · exact mem_union_left _ l
      exact mem_union_right _ (mem_inter.mpr ⟨l,h⟩)
    exact mem_union_left _ h
  have pay := plane_count z b.1 k.xp.1 (add_nz v) k.nx (fun h => v.2 (h.symm ▸ k.first))
  rw [pair_count] at pay
  have lim := (card_le_card f).trans (card_union_le _ _)
  have l := r.2.1
  have g := card_le_card (inter_subset_left (s₁:=J) (s₂:=supp a e))
  refine ⟨b,by unfold weight; omega,u,n,?_⟩
  intro h
  unfold weight at h
  have eq := eq_of_subset_of_card_le (show J ∩ supp a e ⊆ J from inter_subset_left) (by omega)
  exact eq ▸ (show J ∩ supp a e ⊆ supp a e from inter_subset_right)

theorem branch_left (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J)
    (v : Added a x y J e) (b : e ∈ row (part a T) p) : ∃ e, Branch a T p x J e := by
  rcases k.one_disjoint z r v b with h|h
  · exact ⟨_,k.branch z r v b h⟩
  exact ⟨_,k.branch z r (k.add_left v) ((row _ _).add_mem b k.xp) h⟩

theorem either (z : TenCase a b c u P T) (r : Six a T (supp a (x+y)) J) :
    (∃ e, Branch a T p x J e) ∨ (∃ e, Branch a T q y J e) := by
  obtain ⟨e,v,h⟩ := k.extend z r
  rcases h with l|l
  · exact .inl (k.branch_left z r v l)
  right
  apply k.swap.branch_left z _ _ l
  · rwa [add_comm]
  · unfold Added
    rw [add_comm y]
    exact v

end Couple

end TenCase
end

-- TenCore
/-! Supports and dimensions of the rows in the seven-space. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G K : Space} {p q : V} {x y : M}

def seen (a : M →ₗ[F] (I → F)) (G : Space) :=
  univ.filter fun i => ∃ x ∈ G, a x i ≠ 0

theorem on_seen (a : M →ₗ[F] (I → F)) (G : Space) :
    Fits a G (seen a G) := fun x m _i n =>
  of_not_not fun k => n (mem_filter.mpr ⟨mem_univ _,x,m,k⟩)

theorem seen_min (m : G ≤ part a S) : seen a G ⊆ S := by
  intro i h
  obtain ⟨_,x,v,n⟩ := mem_filter.mp h
  exact of_not_not fun k => n (inside_fit a S x (m v) i k)

theorem in_seen (a : M →ₗ[F] (I → F)) (m : x ∈ G) : supp a x ⊆ seen a G :=
  within ((in_short (on_seen a G)) m)

theorem seen_le (a : M →ₗ[F] (I → F)) (m : G ≤ K) : seen a G ⊆ seen a K :=
  seen_min (m.trans (in_short (on_seen a K)))

theorem on_part (s : supp a x ⊆ S) : x ∈ part a S :=
  part_le a s ((in_short (fits a x)) (mem_line x))

theorem row_width (r : Color G p) : width (row G p) ≤ 1 := by
  rw [← rev_rev (row G p)]
  change height (rev (row G p)) ≤ 1
  rw [← finrank_span_singleton (K:=F) r.2]
  apply height_le
  rintro _ ⟨x,m,rfl⟩ v
  obtain ⟨t,e⟩ := m.2
  rw [← e,show transpose4 (ruling p t) = ruling t p by ext; exact mul_comm _ _,mv_simple]
  exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩

theorem row_dj (r : Color G p) (s : Color G q) (d : p ≠ q) :
    Disjoint (row G p) (row G q) :=
  disjoint_iff.mpr (le_bot_iff.mp (fun _ h => row_sep r s d h.1 h.2))

theorem row_bound (r : Color G p) (s : Color G q) (d : p ≠ q) :
    finrank F (row G p) + finrank F (row G q) ≤ finrank F G := by
  have k := Submodule.finrank_sup_add_finrank_inf_eq (row G p) (row G q)
  rw [(row_dj r s d).eq_bot,finrank_bot,add_zero] at k
  exact k.ge.trans (Submodule.finrank_mono (sup_le inf_le_left inf_le_left))

variable (z : TenCase a b c u P T)
include z

theorem dim : finrank F (part a T) = 7 := z.seven

theorem wid : width (part a T) = 2 := z.inside.2

theorem row_dim (r : Color (part a T) p) :
    3 ≤ finrank F (row (part a T) p) :=
  row_lo r z.dim z.wid

theorem row_len (r : Color (part a T) p) :
    18 ≤ (seen a (row (part a T) p)).card :=
  triple z.toReady (row_width r) (z.row_dim r) (on_seen _ _)

theorem row_all (r : Color (part a T) p) (d : finrank F (row (part a T) p) = 4) :
    24 ≤ (seen a (row (part a T) p)).card :=
  z.cycle.cycle.thin (on_seen _ _) (row_width r) d.ge

theorem other (r : Color (part a T) p) :
    ∃ q, Color (part a T) q ∧ p ≠ q := by
  let W := Out (rev (part a T))
  have d : finrank F W = 2 := by unfold W; rw [out_dim,height,rev_rev,z.wid]
  have lt : Submodule.span F {p} < W := lt_of_le_of_ne
    ((Submodule.span_singleton_le_iff_mem _ _).mpr r.1)
    (fun e => by rw [← e,finrank_span_singleton r.2] at d; omega)
  obtain ⟨q,m,n⟩ := exists_mem_notMem_of_lt lt
  exact ⟨q,⟨m, fun h => n (h.symm ▸ Submodule.zero_mem _)⟩,
    fun h => n (h ▸ Submodule.subset_span (Set.mem_singleton p))⟩

end TenCase
end

-- TenAscending
/-! Enlarging the shortened row by the three residual groups. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G K : Space} {p q : V} {x y : M} {E J L : Finset I}

def sliceRow (a : M →ₗ[F] (I → F)) (G : Space) (S : Finset I) := G ⊓ part a S

theorem plus_one (m : x ∈ G) (s : supp a x ⊆ J)
    (sub : S ⊆ J) (n : ¬ supp a x ⊆ S) :
    finrank F (sliceRow a G S) + 1 ≤ finrank F (sliceRow a G J) :=
  Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (inf_le_inf le_rfl (part_le _ sub))
    (fun k => n (within (show x ∈ sliceRow a G S from k ⟨m,on_part s⟩).2)))

theorem at_start (m : x ∈ G) (n : x ≠ 0) :
    1 ≤ finrank F (sliceRow a G (supp a x)) := by
  apply Submodule.one_le_finrank_iff.mpr
  intro h
  have k : x ∈ sliceRow a G (supp a x) := ⟨m,on_part le_rfl⟩
  rw [h,Submodule.mem_bot] at k
  exact n k

theorem branch_add {e : M} (b : Branch a T p x J e) (sub : supp a x ⊆ S)
    (dj : Disjoint S J) :
    finrank F (sliceRow a (row (part a T) p) S) + 1 ≤
      finrank F (sliceRow a (row (part a T) p) (S ∪ J)) := by
  apply plus_one b.mem (b.sub.trans (union_subset_union sub le_rfl)) subset_union_left
  intro h
  obtain ⟨i,m⟩ := b.hit
  exact disjoint_left.mp dj (h (mem_inter.mp m).2) (mem_inter.mp m).1

namespace Couple
variable (k : Couple a T p q x y)
include k

theorem branch_two {e f : M} (b : Branch a T p x E e) (c : Branch a T p x J f)
    (i : Six a T (supp a (x+y)) E) (j : Six a T (supp a (x+y)) J)
    (h : Disjoint E J) :
    3 ≤ finrank F (sliceRow a (row (part a T) p) (supp a x ∪ E ∪ J)) := by
  have dx : supp a x ⊆ supp a (x+y) := within k.first
  have l := at_start (a:=a) k.xp k.nx
  have m := branch_add b le_rfl (Disjoint.mono_left dx i.disjoint)
  have n := branch_add c subset_union_left
    (disjoint_union_left.mpr ⟨Disjoint.mono_left dx j.disjoint,h⟩)
  omega

theorem branch_all {e f g : M} (b : Branch a T p x E e)
    (c : Branch a T p x J f) (d : Branch a T p x L g)
    (i : Six a T (supp a (x+y)) E) (j : Six a T (supp a (x+y)) J)
    (l : Six a T (supp a (x+y)) L)
    (h : Disjoint E J) (m : Disjoint E L) (n : Disjoint J L) :
    finrank F (row (part a T) p) = 4 ∧ Disjoint (seen a (row (part a T) p)) (supp a y) := by
  have dx : supp a x ⊆ supp a (x+y) := within k.first
  have dy : supp a y ⊆ supp a (x+y) := within k.second
  have v := k.branch_two b c i j h
  have step := branch_add d (subset_union_left.trans subset_union_left)
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨Disjoint.mono_left dx l.disjoint,m⟩,n⟩)
  let G := row (part a T) p
  let S := supp a x ∪ E ∪ J ∪ L
  have low : 4 ≤ finrank F (sliceRow a G S) := by unfold G S; omega
  have hi := row_upp k.cp
  have le : sliceRow a G S ≤ G := inf_le_left
  have eq := Submodule.eq_of_le_of_finrank_le le ((show finrank F G ≤ 4 from hi).trans low)
  rw [eq] at low
  have u : seen a G ⊆ S := seen_min ((show G ≤ sliceRow a G S from eq.ge).trans inf_le_right)
  refine ⟨le_antisymm hi low, Disjoint.mono_left u ?_⟩
  exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨k.sides,(Disjoint.mono_left dy i.disjoint).symm⟩,
      (Disjoint.mono_left dy j.disjoint).symm⟩,(Disjoint.mono_left dy l.disjoint).symm⟩

end Couple

end TenCase
end

-- TenArrangement
/-! When both rows extend, a nineteen-position three-space is disjoint from a seven and its six-position extension. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G K : Space} {p q : V} {x y : M} {E J L : Finset I}

structure Half (a : M →ₗ[F] (I → F)) (T : Finset I) (p q : V) (x y : M)
    (G : Space) (L : Finset I) (g : M) : Prop where
  pair : Couple a T p q x y
  first : weight a x = 7
  second : weight a y = 7
  sub : G ≤ row (part a T) p
  mem : x ∈ G
  dim : finrank F G = 3
  size : (seen a G).card = 19
  left : Disjoint (seen a G) (supp a y)
  rest : T \ seen a G = supp a y ∪ L
  right : Disjoint (supp a y) L
  six : L.card = 6
  added : g ∈ row (part a T) q
  cover : L ⊆ supp a g

namespace Couple
variable (k : Couple a T p q x y)
include k

theorem both {e f g : M} (z : TenCase a b c u P T) (b : Branch a T p x E e)
    (c : Branch a T p x J f) (d : Branch a T q y L g)
    (i : Six a T (supp a (x+y)) E) (j : Six a T (supp a (x+y)) J)
    (l : Six a T (supp a (x+y)) L)
    (h : Disjoint E J) (m : Disjoint E L) (n : Disjoint J L) :
    ∃ G, Half a T p q x y G L g := by
  have lx : weight a x = 7 := by have := b.low; have := d.low; have := k.wt; omega
  have ly : weight a y = 7 := by have := k.wt; omega
  have dx : supp a x ⊆ supp a (x+y) := within k.first
  have dy : supp a y ⊆ supp a (x+y) := within k.second
  let S := supp a x ∪ E ∪ J
  let G := sliceRow a (row (part a T) p) S
  have le : G ≤ row (part a T) p := inf_le_left
  have mx : x ∈ G := ⟨k.xp,on_part (subset_union_left.trans subset_union_left)⟩
  have me : e ∈ G := ⟨b.mem,on_part (b.sub.trans subset_union_left)⟩
  have mf : f ∈ G := ⟨c.mem,on_part (c.sub.trans (union_subset_union subset_union_left le_rfl))⟩
  have eq : seen a G = S := by
    apply le_antisymm (seen_min (show G ≤ part a S from inf_le_right))
    exact union_subset (union_subset (in_seen _ mx) ((b.fill lx).trans (in_seen _ me)))
      ((c.fill lx).trans (in_seen _ mf))
  have size : S.card = 19 := by
    unfold S
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨Disjoint.mono_left dx j.disjoint,h⟩),
      card_union_of_disjoint (Disjoint.mono_left dx i.disjoint),i.2.1,j.2.1]
    exact congrArg (fun n : ℕ => n+6+6) lx
  have dj : Disjoint S (supp a y) := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨k.sides,(Disjoint.mono_left dy i.disjoint).symm⟩,
      (Disjoint.mono_left dy j.disjoint).symm⟩
  have dr : Disjoint S L := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨Disjoint.mono_left dx l.disjoint,m⟩,n⟩
  have d' := Disjoint.mono_left dy l.disjoint
  have dl : finrank F G = 3 := by
    have low : 3 ≤ finrank F G := k.branch_two b c i j h
    have := z.toReady.four (on_seen a G) (.inl ((width_mono le).trans ((row_width k.cp).trans (by decide))))
    rw [eq,size] at this
    omega
  refine ⟨G,k,lx,ly,le,mx,dl,?_,?_,?_,d',l.2.1,d.mem,d.fill ly⟩
  · rw [eq,size]
  · rwa [eq]
  rw [eq]
  symm
  have st : S ⊆ T := by rw [←eq]; exact seen_min (le.trans inf_le_left)
  apply eq_of_subset_of_card_le
  · exact subset_sdiff.mpr ⟨union_subset (within k.yq.1) (l.1.trans sdiff_subset),
      (disjoint_union_right.mpr ⟨dj,dr⟩).symm⟩
  rw [card_sdiff_of_subset st,z.size,size,card_union_of_disjoint d',l.2.1]
  exact (congrArg (·+6) ly).ge

end Couple

end TenCase
end

-- TenDichotomy
/-! A mixed fourteen forces one of two configurations of rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase
variable {G K : Space} {p q : V} {x y : M} {E J L : Finset I}

structure Full (a : M →ₗ[F] (I → F)) (T : Finset I) (p q : V) (x y : M) : Prop where
  pair : Couple a T p q x y
  low : 7 ≤ weight a x
  full : finrank F (row (part a T) p) = 4
  dj : Disjoint (seen a (row (part a T) p)) (supp a y)

def Obstruction (a : M →ₗ[F] (I → F)) (T : Finset I) : Prop :=
  (∃ p q x y, Full a T p q x y) ∨ (∃ p q x y G L g, Half a T p q x y G L g)

omit [Fintype I] in
theorem third_opp (a : I → Prop) (b : I → Prop) (i j k : I)
    (x : a i ∨ b i) (y : a j ∨ b j) (z : a k ∨ b k) :
    (a i ∧ a j ∧ a k) ∨ (b i ∧ b j ∧ b k) ∨
    (a i ∧ a j ∧ b k) ∨ (a i ∧ a k ∧ b j) ∨ (a j ∧ a k ∧ b i) ∨
    (b i ∧ b j ∧ a k) ∨ (b i ∧ b k ∧ a j) ∨ (b j ∧ b k ∧ a i) := by tauto

theorem obstruction (z : TenCase a b c u P T) (m : x ∈ part a T)
    (b : 2 ≤ rk x) (l : weight a x = 14) : Obstruction a T := by
  obtain ⟨p,q,X,Y,k,rfl⟩ := mk_couple z m b l
  obtain ⟨E,J,L,i,j,u,h,r,s⟩ := z.sixes m b l
  have i' : Six a T (supp a (Y+X)) E := by rwa [add_comm Y]
  have j' : Six a T (supp a (Y+X)) J := by rwa [add_comm Y]
  have u' : Six a T (supp a (Y+X)) L := by rwa [add_comm Y]
  have v := third_opp (fun K => ∃ e, Branch a T p X K e)
    (fun K => ∃ e, Branch a T q Y K e) E J L (k.either z i) (k.either z j) (k.either z u)
  rcases v with ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩|
    ⟨⟨e,be⟩,⟨f,bf⟩,⟨g,bg⟩⟩
  · obtain ⟨lm,d⟩ := k.branch_all be bf bg i j u h r s
    exact .inl ⟨_,_,_,_,k,be.low,lm,d⟩
  · obtain ⟨lm,d⟩ := k.swap.branch_all be bf bg i' j' u' h r s
    exact .inl ⟨_,_,_,_,k.swap,be.low,lm,d⟩
  · obtain ⟨G,q⟩ := k.both z be bf bg i j u h r s
    exact .inr ⟨_,_,_,_,_,_,_,q⟩
  · obtain ⟨G,q⟩ := k.both z be bf bg i u j r h s.symm
    exact .inr ⟨_,_,_,_,_,_,_,q⟩
  · obtain ⟨G,q⟩ := k.both z be bf bg j u i s h.symm r.symm
    exact .inr ⟨_,_,_,_,_,_,_,q⟩
  · obtain ⟨G,q⟩ := k.swap.both z be bf bg i' j' u' h r s
    exact .inr ⟨_,_,_,_,_,_,_,q⟩
  · obtain ⟨G,q⟩ := k.swap.both z be bf bg i' u' j' r h s.symm
    exact .inr ⟨_,_,_,_,_,_,_,q⟩
  · obtain ⟨G,q⟩ := k.swap.both z be bf bg j' u' i' s h.symm r.symm
    exact .inr ⟨_,_,_,_,_,_,_,q⟩

end TenCase
end

-- TenCosets
/-! Finite cosets and the positions off a subspace. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G K : Space} {x y : M} {E J L : Finset I}

def sheet (G : Space) (y : M) : Finset M :=
  (univ : Finset G).image fun x => x.val + y

theorem in_sheet : x ∈ sheet G y ↔ x+y ∈ G := by
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    rw [cancel_r]
    exact z.property
  intro h
  exact mem_image.mpr ⟨⟨_,h⟩,mem_univ _,cancel_r _ _⟩

theorem self_sheet (G : Space) (y : M) : y ∈ sheet G y :=
  in_sheet.mpr (by rw [twice]; exact G.zero_mem)

theorem sheet_sub (sub : G ≤ K) (m : y ∈ K) {x : M} (h : x ∈ sheet G y) : x ∈ K :=
  (cancel_r x y) ▸ K.add_mem (sub (in_sheet.mp h)) m

theorem sheet_out (n : y ∉ G) {x : M} (h : x ∈ sheet G y) : x ∉ G :=
  fun q => n (sub_add q (in_sheet.mp h))

theorem sheet_size (G : Space) (y : M) :
    (sheet G y).card = 2^finrank F G := by
  unfold sheet
  rw [card_image_of_injective _ (fun _ _ e => Subtype.ext (add_right_cancel e)),card_univ,cardF]

theorem sheet_sum (G : Space) (y : M) (f : M → ℕ) :
    (∑ x ∈ sheet G y, f x) = ∑ x : G, f (x.val + y) := by
  exact sum_image (fun _ _ _ _ e => Subtype.ext (add_right_cancel e))

def hits (a : M →ₗ[F] (I → F)) (J : Finset I) (x : M) :=
  (J ∩ supp a x).card

def off (a : M →ₗ[F] (I → F)) (T : Finset I) (G : Space) (x : M) :=
  hits a (T \ seen a G) x

theorem hits_eq (a : M →ₗ[F] (I → F)) (J : Finset I) (x : M) :
    hits a J x = ∑ i ∈ J, TwentyThree.one (a x i) := by
  simp only [hits,TwentyThree.one,sum_boole,Nat.cast_id]
  congr 1
  ext i
  simp [supp,ones]

theorem hits_add (a : M →ₗ[F] (I → F)) (x y : M) :
    weight a (x+y) + 2*hits a (supp a y) x = weight a x + weight a y := by
  have h := pair_count a x y
  have k := card_union_add_card_inter (supp a x) (supp a y)
  unfold weight at h ⊢
  rw [hits,inter_comm]
  omega

theorem hits_member (a : M →ₗ[F] (I → F)) (h : x ∈ sheet G y) (u : J ⊆ (seen a G)ᶜ) :
    hits a J x = hits a J y := by
  rw [hits_eq,hits_eq]
  apply sum_congr rfl
  intro i m
  have e := on_seen a G _ (in_sheet.mp h) i (mem_compl.mp (u m))
  rw [map_add,Pi.add_apply] at e
  rw [(Square.add_zero_iff _ _).mp e]

theorem off_member (a : M →ₗ[F] (I → F)) (T : Finset I) (h : x ∈ sheet G y) :
    off a T G x = off a T G y :=
  hits_member a h (fun _ m => mem_compl.mpr (mem_sdiff.mp m).2)

theorem hits_compl (a : M →ₗ[F] (I → F)) (x y : M) (m : J ⊆ supp a y) :
    hits a J x + hits a J (x+y) = J.card := by
  rw [hits_eq,hits_eq,← sum_add_distrib]
  have t : ∀ i ∈ J, TwentyThree.one (a x i) + TwentyThree.one (a (x+y) i) = 1 := by
    intro i hi
    rw [map_add,Pi.add_apply,(mem_filter.mp (m hi)).2]
    exact (show ∀ t : F, TwentyThree.one t + TwentyThree.one (t+1) = 1 by decide) _
  rw [sum_congr rfl t,sum_const,smul_eq_mul,mul_one]

theorem hits_fix (a : M →ₗ[F] (I → F)) (x y : M) (m : Disjoint J (supp a y)) :
    hits a J (x+y) = hits a J x := by
  rw [hits_eq,hits_eq]
  exact sum_congr rfl fun i h => by
    rw [map_add,Pi.add_apply,fits a y _ (mem_line y) i (disjoint_left.mp m h),add_zero]

end TenCase
end

-- TenMass
/-! The first moment on a binary coset and on its residual positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G K : Space} {x y : M} {E J L : Finset I}

def total (a : M →ₗ[F] (I → F)) (s : Finset M) := ∑ x ∈ s, weight a x

def odd (a : M →ₗ[F] (I → F)) (s : Finset M) := ∑ x ∈ s, weight a x % 2

theorem affine_bit (G : Space) (l : G →ₗ[F] F) (b : F) :
    2 * (∑ x : G, TwentyThree.one (l x+b)) =
      if l = 0 then 2 * 2^finrank F G * TwentyThree.one b else 2^finrank F G := by
  by_cases h : l = 0
  · simp [h,cardF,mul_assoc]
  rw [ite_eq_right h]
  have t := RowEnd.card_active univ (fun x => l x+b)
  simp only [sign_add,← sum_mul,lin_sum,ite_eq_right h,zero_mul,card_univ,cardF] at t
  simp only [RowEnd.active] at t
  simp only [TwentyThree.one,sum_boole,Nat.cast_id]
  omega

theorem sheet_bit (a : M →ₗ[F] (I → F)) (G : Space) (y : M) (i : I) :
    2 * (∑ x ∈ sheet G y, TwentyThree.one (a x i)) =
      if i ∈ seen a G then 2^finrank F G else
         2 * 2^finrank F G * TwentyThree.one (a y i) := by
  rw [sheet_sum]
  simp only [map_add,Pi.add_apply]
  let l : G →ₗ[F] F := (LinearMap.proj i).comp (a.domRestrict G)
  have h : l = 0 ↔ i ∉ seen a G := by
    constructor
    · intro e m
      obtain ⟨_,x,v,nz⟩ := mem_filter.mp m
      exact nz (LinearMap.congr_fun e ⟨x,v⟩)
    intro n
    exact LinearMap.ext fun x => on_seen a _ _ x.property i n
  have v := affine_bit G l (a y i)
  by_cases m : i ∈ seen a G <;> simp only [h,m,not_true,not_false_eq_true,ite_true,ite_false] at v ⊢ <;> exact v

theorem total_sheet (sub : G ≤ part a T) (m : y ∈ part a T) :
    2 * total a (sheet G y) =
      (2^finrank F G) * ((seen a G).card + 2 * off a T G y) := by
  have h (x : M) (hx : x ∈ sheet G y) : weight a x = ∑ i ∈ T, TwentyThree.one (a x i) := by
    have s := within (sheet_sub sub m hx)
    rw [← hits_eq,hits,inter_eq_right.mpr s]
  have e := seen_min sub
  unfold total
  rw [sum_congr rfl h,sum_comm,mul_sum]
  rw [← sum_sdiff e]
  have r : (∑ i ∈ T \ seen a G, 2 * ∑ x ∈ sheet G y, TwentyThree.one (a x i)) =
      2*2^finrank F G*off a T G y := by
    rw [off,hits_eq,mul_sum]
    exact sum_congr rfl fun i n => (sheet_bit a G y i).trans (ite_eq_right (mem_sdiff.mp n).2)
  have l : (∑ i ∈ seen a G, 2 * ∑ x ∈ sheet G y, TwentyThree.one (a x i)) =
      (seen a G).card * 2^finrank F G := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_congr rfl fun i n => (sheet_bit a G y i).trans (ite_eq_left n)
  rw [r,l]
  ring

theorem residual_bound (a : M →ₗ[F] (I → F)) (K G : Space) (sub : G ≤ part a T) :
    2 * (∑ x ∈ sheet K 0, off a T G x) ≤ (T.card - (seen a G).card) * 2^finrank F K := by
    simp_rw [off,hits_eq]
    rw [sum_comm,mul_sum,← card_sdiff_of_subset (seen_min sub),←smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro i _
    rw [sheet_bit]
    split
    · exact le_rfl
    simp [TwentyThree.one]

end TenCase
end

-- TenParity
/-! Parity on cosets, including shortened rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G K : Space} {x y : M} {E J L : Finset I}

def phase (a : M →ₗ[F] (I → F)) (J : Finset I) : M →ₗ[F] F where
  toFun x := ∑ i ∈ J, a x i
  map_add' := by intros; simp [sum_add_distrib]
  map_smul' := by intros; simp [mul_sum]

theorem phase_eq (a : M →ₗ[F] (I → F)) (J : Finset I) (x : M) :
    TwentyThree.one (phase a J x) = hits a J x % 2 := by
  have h : phase a J x = (hits a J x : F) := by
    rw [hits_eq]
    change (∑ i ∈ J, a x i) = _
    rw [Nat.cast_sum]
    exact sum_congr rfl fun i _ => (show ∀ t : F, t = (TwentyThree.one t : F) by decide) _
  rw [h,show ∀ t : F, TwentyThree.one t = t.val by decide,ZMod.val_natCast]

theorem odd_bit (a : M →ₗ[F] (I → F)) (x : M) :
    TwentyThree.one (phase a univ x) = weight a x % 2 := by
  rw [phase_eq,hits,univ_inter]

def EvenOn (a : M →ₗ[F] (I → F)) (G : Space) :=
  ∀ x ∈ G, weight a x % 2 = 0

theorem odd_total (a : M →ₗ[F] (I → F)) (G : Space) (y : M) :
    2 * odd a (sheet G y) =
      if EvenOn a G then 2 * 2^finrank F G * (weight a y % 2) else 2^finrank F G := by
  have h : (phase a univ).domRestrict G = 0 ↔ EvenOn a G := by
    constructor
    · intro eq x m
      have e : phase a univ x = 0 := LinearMap.congr_fun eq ⟨x,m⟩
      rw [← odd_bit,e]; decide
    intro v
    apply LinearMap.ext
    intro x
    have u := v x x.property
    rw [← odd_bit] at u
    exact (show ∀ t : F, TwentyThree.one t = 0 → t = 0 by decide) _ u
  have l := affine_bit G ((phase a univ).domRestrict G) (phase a univ y)
  rw [h,odd_bit] at l
  unfold odd
  rw [sheet_sum]
  simp_rw [← odd_bit a (_ + y),map_add]
  exact l

theorem odd_global (a : M →ₗ[F] (I → F)) (G : Space) (J : Finset I) :
    2 * (∑ x ∈ sheet G 0, hits a J x % 2) ≤ 2^finrank F G := by
  rw [sheet_sum]
  simp_rw [add_zero,← phase_eq]
  have l := affine_bit G ((phase a J).domRestrict G) 0
  simp only [add_zero,show TwentyThree.one 0 = 0 by decide,mul_zero] at l
  split at l
  · exact l.le.trans (Nat.zero_le _)
  exact l.le

theorem parity_sum (a : M →ₗ[F] (I → F)) (x y : M) :
    weight a (x+y) % 2 = (weight a x % 2 + weight a y % 2) % 2 := by
  have := hits_add a x y
  omega

end TenCase
end

-- TenTaxes
/-! Weight and parity budgets on sets of nonzero tests. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {s : Finset M} {x : M}

def singles (s : Finset M) := s.filter fun x => rk x = 1
def mixed (s : Finset M) := s \ singles s

theorem mixed_iff (nz : 0 ∉ s) : x ∈ mixed s ↔ x ∈ s ∧ 2 ≤ rk x := by
  simp only [mixed,singles,mem_sdiff,mem_filter]
  have h (m : x ∈ s) := positive (show x ≠ 0 from fun e => nz (e ▸ m))
  constructor
  · rintro ⟨m,n⟩
    exact ⟨m,by have e : rk x ≠ 1 := fun t => n ⟨m,t⟩; have := h m; omega⟩
  rintro ⟨m,n⟩
  exact ⟨m,fun e => by have := e.2; omega⟩

theorem odd_le (a : M →ₗ[F] (I → F)) (s : Finset M) : odd a s ≤ s.card := by
  have r := sum_le_sum (s:=s) (f:=fun x => weight a x % 2) (g:=fun _ => 1) fun _ _ => by omega
  simpa [odd] using r

theorem taxes (a : M →ₗ[F] (I → F)) (s : Finset M) :
    total a (mixed s) + total a (singles s) = total a s ∧
    odd a (mixed s) + odd a (singles s) = odd a s ∧
    (mixed s).card + (singles s).card = s.card := by
  have sub : singles s ⊆ s := filter_subset _ _
  exact ⟨sum_sdiff sub,sum_sdiff sub,card_sdiff_add_card_eq_card sub⟩

theorem paid {m : ℕ} (pay : ∀ x ∈ mixed s, m + weight a x % 2 ≤ weight a x) :
    m * (mixed s).card + odd a s + total a (singles s) ≤ total a s + odd a (singles s) := by
  obtain ⟨t,j,_⟩ := taxes a s
  have h : m * (mixed s).card + odd a (mixed s) ≤ total a (mixed s) := by
    rw [mul_comm,←smul_eq_mul,←sum_const,odd,←sum_add_distrib]
    exact sum_le_sum pay
  omega

theorem fixed_charge {m : ℕ} (pay : ∀ x ∈ mixed s, m ≤ weight a x) :
    m * (mixed s).card + total a (singles s) ≤ total a s := by
  have h : m * (mixed s).card ≤ total a (mixed s) := by
    rw [mul_comm,←smul_eq_mul,←sum_const]
    exact sum_le_sum pay
  have := (taxes a s).1
  omega

theorem no_zero {G : Space} (n : x ∉ G) : 0 ∉ sheet G x :=
  fun m => sheet_out n m G.zero_mem

end TenCase
end

-- TenSheet
/-! Pure tests in a row coset are unique in each other row. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G U : Space} {p q : V} {x y v : M}

theorem sheet_diff (m : x ∈ sheet U v) (n : y ∈ sheet U v) : x+y ∈ U := by
  have t := U.add_mem (in_sheet.mp m) (in_sheet.mp n)
  rwa [add_add_add_comm,twice,add_zero] at t

theorem out_of_sheet (out : v ∉ G) (le : U ≤ G) (n : x ∈ sheet U v) : x ∉ G :=
  sheet_out out (in_sheet.mpr (le (in_sheet.mp n)))

theorem same_row (r : Color G p) (s : Color G q) (d : p ≠ q)
    (le : U ≤ row G p) (m : x ∈ sheet U v) (n : y ∈ sheet U v)
    (i : x ∈ row G q) (j : y ∈ row G q) : x = y :=
  (Square.add_zero_iff _ _).mp (row_sep r s d (le (sheet_diff m n)) ((row _ _).add_mem i j))

theorem np_sum (r : Color G p) : q ≠ p+q :=
  fun h => r.2 (add_right_cancel (h.symm.trans (zero_add _).symm))

theorem nq_sum (s : Color G q) : p ≠ p+q :=
  fun h => s.2 (add_left_cancel (h.symm.trans (add_zero _).symm))

theorem in_other (d : width G = 2) (r : Color G p) (s : Color G q) (ne : p ≠ q)
    (le : U ≤ row G p) (m : v ∈ G) (out : v ∉ row G p)
    (t : x ∈ singles (sheet U v)) : x ∈ row G q ∨ x ∈ row G (p+q) := by
  obtain ⟨h,n⟩ := mem_filter.mp t
  obtain ⟨z,c,b⟩ := pure (sheet_sub (le.trans inf_le_left) m h) n
  rcases color_three d r s ne c with rfl|rfl|rfl
  · exact False.elim (out_of_sheet out le h b)
  · exact .inl b
  exact .inr b

theorem pure_cases (d : width G = 2) (r : Color G p) (s : Color G q) (ne : p ≠ q)
    (le : U ≤ row G p) (m : v ∈ G) (out : v ∉ row G p) :
    singles (sheet U v) = ∅ ∨
    (∃ x, singles (sheet U v) = {x}) ∨
    (∃ x y, x ∈ row G q ∧ y ∈ row G (p+q) ∧ x ≠ y ∧ singles (sheet U v) = {x,y}) := by
  have c := color_add r s ne
  let S := singles (sheet U v)
  have b : ∀ {x}, x ∈ S → x ∈ row G q ∨ x ∈ row G (p+q) := fun h =>
    in_other d r s ne le m out h
  have f : ∀ {x y}, x ∈ S → y ∈ S → x ∈ row G q → y ∈ row G q → x = y :=
    fun hx hy => same_row r s ne le (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have g : ∀ {x y}, x ∈ S → y ∈ S → x ∈ row G (p+q) → y ∈ row G (p+q) → x = y :=
    fun hx hy => same_row r c (nq_sum s) le (mem_filter.mp hx).1 (mem_filter.mp hy).1
  by_cases i : ∃ x ∈ S, x ∈ row G q
  · obtain ⟨x,hx,vx⟩ := i
    by_cases j : ∃ y ∈ S, y ∈ row G (p+q)
    · obtain ⟨y,hy,vy⟩ := j
      have e : x ≠ y := fun h => nz_of_one (mem_filter.mp hx).2
        (row_sep s c (np_sum r) vx (h.symm ▸ vy))
      refine .inr (.inr ⟨x,y,vx,vy,e,?_⟩)
      ext z
      rw [mem_insert,mem_singleton]
      constructor
      · exact fun h => (b h).imp (f h hx · vx) (g h hy · vy)
      rintro (rfl|rfl) <;> assumption
    exact .inr (.inl ⟨x,eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun z h => f h hx ((b h).resolve_right (fun u => j ⟨z,h,u⟩)) vx⟩⟩)
  by_cases j : ∃ y ∈ S, y ∈ row G (p+q)
  · obtain ⟨y,hy,vy⟩ := j
    exact .inr (.inl ⟨y,eq_singleton_iff_unique_mem.mpr
      ⟨hy,fun z h => g h hy ((b h).resolve_left (fun u => i ⟨z,h,u⟩)) vy⟩⟩)
  exact .inl (eq_empty_iff_forall_notMem.mpr fun z h =>
    (b h).elim (fun u => i ⟨z,h,u⟩) (fun u => j ⟨z,h,u⟩))

end TenCase
end

-- TenCross
/-! Shared residual positions strengthen both the row and column inequalities. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G U : Space} {p q : V} {x y v : M}

theorem hit_weight (a : M →ₗ[F] (I → F)) (x y : M) :
    (supp a x ∪ supp a y).card + hits a (supp a y) x = weight a x + weight a y := by
  rw [hits,inter_comm]; exact card_union_add_card_inter _ _

theorem plane_hit (z : TenCase a b c u P T) (m : x ∈ part a T) (n : y ∈ part a T)
    (nx : x ≠ 0) (ny : y ≠ 0) (d : x ≠ y) :
    13 + hits a (supp a y) x ≤ weight a x + weight a y := by
  have := plane_count z m n nx ny d
  have := hits_add a x y
  omega

theorem cross_hit (z : TenCase a b c u P T) (r : Color (part a T) p)
    (s : Color (part a T) q) (d : p ≠ q) (m : x ∈ row (part a T) p)
    (n : y ∈ row (part a T) q) (nx : x ≠ 0) (ny : y ≠ 0) :
    14 + 2 * hits a (supp a y) x ≤ weight a x + weight a y ∨
    18 + hits a (supp a y) x ≤ weight a x + weight a y := by
  by_cases h : 2 ≤ rk (x+y)
  · have := z.min_mixed ((part a T).add_mem m.1 n.1) h
    have := hits_add a x y
    exact .inl (by omega)
  have := z.column_pair r s d m n nx ny (by omega)
  have := hit_weight a x y
  exact .inr (by omega)

theorem shared_hit (a : M →ₗ[F] (I → F)) (T : Finset I) (m : x ∈ sheet U v)
    (n : y ∈ sheet U v) : off a T U v ≤ hits a (supp a y) x := by
  rw [←off_member a T m,off,hits,hits]
  apply card_le_card
  intro i h
  obtain ⟨d,s⟩ := mem_inter.mp h
  refine mem_inter.mpr ⟨?_,s⟩
  have t := on_seen a U _ (sheet_diff m n) i (mem_sdiff.mp d).2
  rw [map_add,Pi.add_apply] at t
  exact mem_filter.mpr ⟨mem_univ _,((Square.add_zero_iff _ _).mp t).symm.trans (mem_filter.mp s).2⟩

theorem pair_sum (z : TenCase a b c u P T) (r : Color (part a T) p)
    (s : Color (part a T) q) (d : p ≠ q) (le : U ≤ row (part a T) p)
    (i : x ∈ row (part a T) q) (j : y ∈ row (part a T) (p+q))
    (eq : singles (sheet U v) = {x,y}) :
    18 + off a T U v ≤ weight a x + weight a y := by
  obtain ⟨m,h⟩ := mem_filter.mp (show x ∈ singles (sheet U v) by simp [eq])
  obtain ⟨n,k⟩ := mem_filter.mp (show y ∈ singles (sheet U v) by simp [eq])
  have := z.column_pair s (color_add r s d) (np_sum r) i j (nz_of_one h)
    (nz_of_one k) (row_low (le (sheet_diff m n)))
  have := shared_hit a T m n
  have := hit_weight a x y
  omega

theorem two_total (a : M →ₗ[F] (I → F)) (ne : x ≠ y) :
    total a {x,y} = weight a x + weight a y := by simp [total,ne]

end TenCase
end

-- TenSeven
/-! Every mixed fourteen meets a specified seven in zero, one or seven places. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem hit_union {K : Finset I} {e f : M} (d : Disjoint (supp a e) (supp a f))
    (u : supp a (e+f) = supp a e ∪ supp a f) :
    hits a K (e+f) = hits a K e + hits a K f := by
  rw [hits,u,inter_union_distrib_left,card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right)]
  rfl

open ThirtyFour
variable {p q : V} {x y g v e f : M} {U : Space} {L : Finset I}

namespace Half
variable (k : Half a T p q x y U L g)
include k

theorem seven_low (z : TenCase a b c u P T) (m : v ∈ part a T) (nv : v ≠ 0) :
    7 ≤ weight a v := by
  by_cases h : weight a v ≤ 6
  · obtain ⟨r,s,i⟩ := pure m (z.light m nv (by omega))
    by_cases e : r = p
    · subst r
      have := z.row_weight s k.pair.cq k.pair.neq i k.pair.yq nv k.pair.ny
      have := k.second
      omega
    have := z.row_weight s k.pair.cp e i k.pair.xp nv k.pair.nx
    have := k.first
    omega
  omega

theorem seven_miss (z : TenCase a b c u P T) {r : V} (s : Color (part a T) r)
    (i : v ∈ row (part a T) r) (nv : v ≠ 0) (w : weight a v = 7) (d : r ≠ q) :
    hits a (supp a y) v = 0 := by
  have := k.second
  rcases z.cross_hit s k.pair.cq d i k.pair.yq nv k.pair.ny with t|t <;> omega

theorem seven_hit (z : TenCase a b c u P T) (m : v ∈ part a T) (nv : v ≠ 0)
    (w : weight a v = 7) : hits a (supp a y) v ≤ 1 ∨ hits a (supp a y) v = 7 := by
  by_cases h : v = y
  · subst v
    exact .inr (by rw [hits,inter_self]; exact k.second)
  have := k.second
  have := z.plane_hit m k.pair.yq.1 nv k.pair.ny h
  omega

theorem fourteen_hit (z : TenCase a b c u P T) (m : v ∈ part a T) (h : 2 ≤ rk v)
    (w : weight a v = 14) : hits a (supp a y) v ≤ 1 ∨ hits a (supp a y) v = 7 := by
  obtain ⟨r,s,e,f,t,rfl⟩ := z.mk_couple m h w
  have we := k.seven_low z t.xp.1 t.nx
  have wf := k.seven_low z t.yq.1 t.ny
  have := t.wt
  rw [hit_union t.sides t.pair]
  by_cases d : r = q
  · subst r
    rw [k.seven_miss z t.cq t.yq t.ny (by omega) t.neq.symm,add_zero]
    exact k.seven_hit z t.xp.1 t.nx (by omega)
  rw [k.seven_miss z t.cp t.xp t.nx (by omega) d,zero_add]
  exact k.seven_hit z t.yq.1 t.ny (by omega)

end Half

end TenCase
end

-- TenMinimum
/-! Weight budgets on the eight entries of a coset outside the extended row. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem levy {s : Finset M} (pay : ∀ x ∈ mixed s, 14 + 3 * (weight a x % 2) ≤ weight a x) :
    14 * (mixed s).card + 3 * odd a s + total a (singles s) ≤ total a s + 3 * odd a (singles s) := by
  obtain ⟨t,j,_⟩ := taxes a s
  have h : 14 * (mixed s).card + 3 * odd a (mixed s) ≤ total a (mixed s) := by
    rw [mul_comm,←smul_eq_mul,←sum_const,odd,mul_sum,←sum_add_distrib]
    exact sum_le_sum pay
  omega

theorem charge14 (z : TenCase a b c u P T) {U : Space} {v : M}
    (le : U ≤ part a T) (m : v ∈ part a T) (n : v ∉ U) :
    14 * (mixed (sheet U v)).card + 3 * odd a (sheet U v) +
    total a (singles (sheet U v)) ≤ total a (sheet U v) + 3 * (singles (sheet U v)).card := by
  apply le_trans (levy _)
  · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (odd_le _ _)) _
  intro x h
  obtain ⟨j,k⟩ := (mixed_iff (no_zero n)).mp h
  rcases z.prelim (sheet_sub le m j) k with r|r <;> omega

def Strong (a : M →ₗ[F] (I → F)) (s : Finset M) :=
  ∀ x ∈ mixed s, 16 ≤ weight a x

theorem charge16 {s : Finset M} (p : Strong a s) :
    16 * (mixed s).card + odd a s + total a (singles s) ≤ total a s + (singles s).card := by
  apply le_trans (paid _)
  · exact Nat.add_le_add_left (odd_le _ _) _
  intro x h
  have := p x h
  omega

open ThirtyFour
variable {p q : V} {x y g v e f : M} {U : Space} {L : Finset I}

namespace Half
variable (k : Half a T p q x y U L g)
include k

theorem estimates (z : TenCase a b c u P T) (m : v ∈ part a T)
    (out : v ∉ row (part a T) p) :
    5 ≤ off a T U v ∧
    (Strong a (sheet U v) → 6 ≤ off a T U v ∧
     (off a T U v = 6 → ∃ w ∈ singles (sheet U v), w ∈ row (part a T) q ∨ weight a w ≤ 9)) := by
  have le : U ≤ part a T := k.sub.trans inf_le_left
  have n : v ∉ U := fun h => out (k.sub h)
  have d := total_sheet le m
  have w := odd_total a U v
  have e : ¬EvenOn a U := fun h => by have := h _ k.mem; have := k.first; omega
  rw [ite_eq_right e,k.dim] at w
  rw [k.dim,k.size] at d
  have f := z.charge14 le m n
  have g := charge16 (a:=a) (s:=sheet U v)
  have c := (taxes a (sheet U v)).2.2
  rw [sheet_size,k.dim] at c
  rcases pure_cases z.wid k.pair.cp k.pair.cq k.pair.neq k.sub m out with h|⟨i,h⟩|⟨i,j,b,t,r,h⟩
  · simp only [h,card_empty,show total a ∅ = 0 by simp [total]] at f g c
    exact ⟨by omega, fun u => by have := g u; omega⟩
  · obtain ⟨l,o⟩ := mem_filter.mp (show i ∈ singles (sheet U v) by simp [h])
    have := k.seven_low z (sheet_sub le m l) (nz_of_one o)
    simp only [h,card_singleton,show total a {i} = weight a i by simp [total]] at f g c
    refine ⟨by omega,fun u => ?_⟩
    have := g u
    exact ⟨by omega,fun _ => ⟨i,by simp [h],.inr (by omega)⟩⟩
  have := z.pair_sum k.pair.cp k.pair.cq k.pair.neq k.sub b t h
  simp only [h,card_insert_of_notMem (show i ∉ ({j} : Finset M) by simp [r]),
    card_singleton,two_total a r] at f g c
  exact ⟨by omega,fun u => ⟨by have := g u; omega,fun _ => ⟨i,by simp [h],.inl b⟩⟩⟩

end Half

end TenCase
end

-- TenBounds
/-! A coset with few hits on the last six positions must meet the second row. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y g v e f : M} {U : Space} {L : Finset I}

namespace Half
variable (k : Half a T p q x y U L g)
include k

theorem side : supp a y ⊆ (seen a U)ᶜ := by
  intro i h
  exact mem_compl.mpr (disjoint_left.mp k.left.symm h)

theorem add_hits (v : M) : off a T U v = hits a (supp a y) v + hits a L v := by
  unfold off hits
  rw [k.rest,union_inter_distrib_right,card_union_of_disjoint
    (k.right.mono inter_subset_left inter_subset_left)]

theorem strong (z : TenCase a b c u P T) (m : v ∈ part a T) (out : v ∉ row (part a T) p)
    (i : 2 ≤ hits a (supp a y) v) (j : hits a (supp a y) v ≤ 5) :
    Strong a (sheet U v) := by
  intro w e
  have n : v ∉ U := fun h => out (k.sub h)
  obtain ⟨l,r⟩ := (mixed_iff (no_zero n)).mp e
  have d := sheet_sub (k.sub.trans inf_le_left) m l
  rcases z.prelim d r with b|b
  · have := k.fourteen_hit z d r b.1
    rw [hits_member a l k.side] at this
    omega
  exact b.1

theorem contains (z : TenCase a b c u P T) (m : v ∈ part a T) (out : v ∉ row (part a T) p)
    (i : hits a (supp a y) v = 3) (d : off a T U v = 6) :
    v ∈ U ⊔ row (part a T) q := by
  obtain ⟨w,h,t⟩ := ((k.estimates z m out).2 (k.strong z m out (by omega) (by omega))).2 d
  obtain ⟨l,r⟩ := mem_filter.mp h
  have p : w ∈ row (part a T) q := by
    rcases in_other z.wid k.pair.cp k.pair.cq k.pair.neq k.sub m out h with f|f
    · exact f
    rcases t with a|a
    · exact a
    have e := z.cross_hit (color_add k.pair.cp k.pair.cq k.pair.neq) k.pair.cq
      (np_sum k.pair.cp).symm f k.pair.yq (nz_of_one r) k.pair.ny
    rw [hits_member _ l k.side,k.second,i] at e
    omega
  exact sub_add (Submodule.mem_sup_right p) (Submodule.mem_sup_left (in_sheet.mp l))

theorem paired (z : TenCase a b c u P T) (m : v ∈ part a T) (out : v ∉ row (part a T) p)
    (out' : v+y ∉ row (part a T) p) (lo : hits a L v ≤ 3) :
    hits a L v = 3 ∧ v ∈ U ⊔ row (part a T) q := by
  have m' := (part a T).add_mem m k.pair.yq.1
  obtain ⟨i,s⟩ := k.estimates z m out
  obtain ⟨j,t⟩ := k.estimates z m' out'
  have e : hits a (supp a y) v + hits a (supp a y) (v+y) = 7 :=
    (hits_compl a v y le_rfl).trans k.second
  have l := k.add_hits v
  have r := k.add_hits (v+y)
  rw [hits_fix _ _ _ k.right.symm] at r
  have u := (s (k.strong z m out (by omega) (by omega))).1
  have u' := (t (k.strong z m' out' (by omega) (by omega))).1
  refine ⟨by omega,?_⟩
  by_cases h : off a T U v = 6
  · exact k.contains z m out (by omega) h
  have q := k.contains z m' out' (by omega) (by omega)
  exact (cancel_r v y) ▸ Submodule.add_mem _ q (Submodule.mem_sup_right k.pair.yq)

end Half

end TenCase
end

-- TenBypass
/-! A binary linear functional cannot be odd outside a subspace of codimension at least two. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G E B : Space}

theorem span_outside (dim : finrank F E < finrank F G)
    (h : ∀ x ∈ G, x ∉ E → x ∈ B) : G ≤ B := by
  obtain ⟨v,m,n⟩ : ∃ v ∈ G, v ∉ E := by
    by_contra! p
    exact dim.not_ge (Submodule.finrank_mono (show G ≤ E from fun _ w => p _ w))
  intro x i
  by_cases e : x ∈ E
  · exact sub_add (h _ m n) (h _ (G.add_mem m i) (plus_out n e))
  exact h _ i e

theorem odd_outside (a : M →ₗ[F] (I → F)) (J : Finset I)
    (d : finrank F G = 7) (h : ∀ x ∈ G, x ∉ E → hits a J x % 2 = 1) :
    6 ≤ finrank F E := by
  by_contra! s
  have k := odd_global a G J
  have t : (sheet G 0 \ sheet E 0).card ≤ ∑ x ∈ sheet G 0, hits a J x % 2 := by
    calc
      _ = ∑ _x ∈ sheet G 0 \ sheet E 0, 1 := by simp
      _ = ∑ x ∈ sheet G 0 \ sheet E 0, hits a J x % 2 := by
        apply sum_congr rfl
        intro i m
        simp only [mem_sdiff,in_sheet,add_zero] at m
        exact (h i m.1 m.2).symm
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have c := le_card_sdiff (s := sheet E 0) (t := sheet G 0)
  rw [sheet_size,sheet_size,d] at c
  rw [d] at k
  have l : 2^finrank F E ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem up_one (G : Space) (x : M) : finrank F (G ⊔ lineOf x : Space) ≤ finrank F G + 1 := by
  by_cases e : x = 0
  · subst x; rw [lineOf,Submodule.span_zero_singleton,sup_bot_eq]; omega
  have f := Submodule.finrank_sup_add_finrank_inf_eq G (lineOf x)
  rw [show finrank F (lineOf x) = 1 from finrank_span_singleton e] at f
  omega

end TenCase
end

-- TenHalfClosed
/-! Both row directions cannot be extended at a mixed fourteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y g v e f : M} {U : Space} {L : Finset I}

namespace Half
variable (k : Half a T p q x y U L g)
include k

theorem impossible (z : TenCase a b c u P T) : False := by
  let A := row (part a T) p
  let E := A ⊔ lineOf y ⊔ lineOf g
  let B := U ⊔ row (part a T) q
  have j : A ≤ E := le_sup_left.trans le_sup_left
  have t : y ∈ E := Submodule.mem_sup_left (Submodule.mem_sup_right (mem_line y))
  have h : g ∈ E := Submodule.mem_sup_right (mem_line g)
  have r (w : M) (m : w ∈ part a T) (n : w ∉ E) (lo : hits a L w ≤ 3) :
      hits a L w = 3 ∧ w ∈ B :=
    k.paired z m (fun v => n (j v)) (fun v => plus_out n t (j v)) lo
  have e (w : M) (m : w ∈ part a T) (n : w ∉ E) : hits a L w = 3 := by
    by_cases l : hits a L w ≤ 3
    · exact (r w m n l).1
    have c := hits_compl a w g k.cover
    rw [k.six] at c
    have := (r _ ((part a T).add_mem m k.added.1) (plus_out n h) (by omega)).1
    omega
  have lo : 6 ≤ finrank F E :=
    odd_outside a L z.dim (fun w m n => by rw [e w m n])
  have hi : finrank F E ≤ finrank F A + 2 :=
    (up_one (A ⊔ lineOf y) g).trans (Nat.add_le_add_right (up_one A y) 1)
  have au : finrank F A ≤ 4 := row_upp k.pair.cp
  have sz := z.dim
  have le : part a T ≤ B :=
    span_outside (E:=E) (by omega) (fun w m n => (r _ m n (e _ m n).le).2)
  have l : finrank F A + finrank F (row (part a T) q) ≤ finrank F (part a T) :=
    row_bound k.pair.cp k.pair.cq k.pair.neq
  have u := Submodule.finrank_mono le
  have c := Submodule.finrank_sup_add_finrank_inf_eq U (row (part a T) q)
  change finrank F B + _ = _ at c
  have := k.dim
  omega

end Half

end TenCase
end

-- TenBlocks
/-! Coordinates for a full row and its two complementary three-spaces. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y : M}

def activeRow (G : Space) (p : V) := (sheet (row G p) 0).erase 0

theorem in_active : x ∈ activeRow G p ↔ x ≠ 0 ∧ x ∈ row G p := by
  simp only [activeRow,mem_erase,in_sheet,add_zero]

theorem active_size (G : Space) (p : V) :
    (activeRow G p).card = 2^finrank F (row G p)-1 := by
  rw [activeRow,card_erase_of_mem (self_sheet _ _),sheet_size]

structure Rows (G : Space) (p q : V) : Prop where
  cp : Color G p
  cq : Color G q
  ne : p ≠ q
  dims : finrank F G = 7
  wid : width G = 2
  full : finrank F (row G p) = 4

namespace Rows
variable (k : Rows G p q)
include k

theorem trunc : finrank F (row G q) = 3 := by
  have := row_lo k.cq k.dims k.wid
  have := row_bound k.cp k.cq k.ne
  have := k.full
  have := k.dims
  omega

theorem span : row G p ⊔ row G q = G := by
  apply Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (row G p) (row G q)
  rw [(row_dj k.cp k.cq k.ne).eq_bot,k.full,k.trunc,finrank_bot] at h
  rw [k.dims]
  omega

theorem other : Rows G p (p+q) :=
  ⟨k.cp,color_add k.cp k.cq k.ne,nq_sum k.cq,k.dims,k.wid,k.full⟩

theorem leaves (m : x ∈ activeRow G q) : x ∉ row G p :=
  fun h => (in_active.mp m).1 (row_sep k.cp k.cq k.ne h (in_active.mp m).2)

theorem seven : (activeRow G q).card = 7 := by rw [active_size,k.trunc]; decide

theorem meet {x : M} (mx : x ∈ G) : ∃ y ∈ row G q, y ∈ sheet (row G p) x := by
  rw [← k.span,Submodule.mem_sup] at mx
  obtain ⟨b,i,c,j,rfl⟩ := mx
  exact ⟨c,j,in_sheet.mpr (by rw [add_comm,cancel_r]; exact i)⟩

theorem match_row (m : x ∈ activeRow G q) :
    ∃ y ∈ activeRow G (p+q), x ≠ y ∧ singles (sheet (row G p) x) = {x,y} := by
  obtain ⟨nx,i⟩ := in_active.mp m
  obtain ⟨y,j,h⟩ := k.other.meet i.1
  have ny : y ≠ 0 := fun e => no_zero (k.leaves m) (e ▸ h)
  refine ⟨y,in_active.mpr ⟨ny,j⟩,fun e => nx (row_sep k.cq k.other.cq
    (np_sum k.cp) i (e.symm ▸ j)),?_⟩
  ext z
  rw [mem_insert,mem_singleton]
  constructor
  · intro l
    have sz := (mem_filter.mp l).1
    exact (in_other k.wid k.cp k.cq k.ne le_rfl i.1 (k.leaves m) l).imp
      (fun t => same_row k.cp k.cq k.ne le_rfl sz (self_sheet _ _) t i)
      (fun t => same_row k.cp k.other.cq k.other.ne le_rfl sz h t j)
  rintro (rfl|rfl)
  · exact mem_filter.mpr ⟨self_sheet _ _,le_antisymm (row_low i) (positive nx)⟩
  exact mem_filter.mpr ⟨h,le_antisymm (row_low j) (positive ny)⟩

end Rows

end TenCase
end

-- TenBalance
/-! The six or seven residual entries and the total budget of each sixteen-element coset. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

def spare (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) :=
  (T \ seen a (row (part a T) p)).card

abbrev entry (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) (v : M) :=
  off a T (row (part a T) p) v

abbrev group (G : Space) (p : V) (v : M) := sheet (row G p) v

theorem duple {x y : M} (n : x ≠ y) : ({x,y} : Finset M).card = 2 :=
  by simp [n]

theorem sub_row (G : Space) (p : V) : row G p ≤ G := inf_le_left

theorem erase_sum_le {X : Type} [DecidableEq X] (s : Finset X) (x : X) (f : X → ℕ) :
    (∑ i ∈ s.erase x, f i) ≤ ∑ i ∈ s, f i := sum_le_sum_of_subset (erase_subset _ _)

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Rows
variable (k : Rows (part a T) p q)
include k

omit k in
theorem length_total (p : V) (z : TenCase a b c u P T) :
    spare a T p + (seen a (row (part a T) p)).card = 32 := by
  rw [spare,card_sdiff_add_card_eq_card (seen_min (sub_row _ _)),z.size]

theorem spare_le (z : TenCase a b c u P T) : spare a T p ≤ 8 := by
  have := z.row_all k.cp k.full
  have := length_total p z
  omega

theorem all_entries : (∑ v ∈ activeRow (part a T) q, entry a T p v) ≤ 4 * spare a T p := by
  have c := residual_bound a (row (part a T) q) _ (sub_row (part a T) p)
  rw [k.trunc,← card_sdiff_of_subset (seen_min (sub_row (part a T) p))] at c
  apply le_trans (erase_sum_le _ 0 _)
  unfold spare entry
  omega

theorem law (z : TenCase a b c u P T) (m : v ∈ activeRow (part a T) q) :
    total a (group (part a T) p v) + 8 * spare a T p = 256 + 16 * entry a T p v := by
  have t := total_sheet (sub_row (part a T) p) (in_active.mp m).2.1
  rw [k.full] at t
  have := length_total p z
  unfold group entry
  omega

theorem statement (m : v ∈ activeRow (part a T) q) :
    (singles (group (part a T) p v)).card = 2 ∧
    (mixed (group (part a T) p v)).card = 14 := by
  obtain ⟨w,_,n,h⟩ := k.match_row m
  have l := (taxes a (group (part a T) p v)).2.2
  unfold group at l ⊢
  rw [h,duple n,sheet_size,k.full] at l
  rw [h,duple n]
  omega

theorem basis (z : TenCase a b c u P T) (m : v ∈ activeRow (part a T) q) :
    18 + entry a T p v ≤ total a (singles (group (part a T) p v)) := by
  obtain ⟨w,j,n,h⟩ := k.match_row m
  unfold group
  rw [h,two_total a n]
  exact z.pair_sum k.cp k.cq k.ne le_rfl (in_active.mp m).2 (in_active.mp j).2 h

end Rows

end TenCase
end

-- TenSix
/-! The residual budget on the six non-special cosets of a full row. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

def others (G : Space) (q : V) (y : M) := (activeRow G q).erase y

theorem in_others {G : Space} {q : V} {v y : M} :
    v ∈ others G q y ↔ v ≠ y ∧ v ∈ activeRow G q := mem_erase

theorem through (a : M →ₗ[F] (I → F)) (J K : Finset I) (m : J ⊆ K) (v : M) :
    hits a K v + J.card ≤ hits a J v + K.card := by
  have sub : (K ∩ supp a v) ∪ J ⊆ K := union_subset inter_subset_left m
  have h := card_union_add_card_inter (K ∩ supp a v) J
  rw [inter_right_comm,inter_eq_right.mpr m] at h
  have := card_le_card sub
  unfold hits
  omega

theorem hit_sub {v : M} (s : supp a v ⊆ J) : hits a J v = weight a v := by
  rw [hits,inter_eq_right.mpr s]

open ThirtyFour
variable {p q : V} {x y v w : M} {m : ℕ}

namespace Full
variable (k : Full a T p q x y)
include k

theorem rows (z : TenCase a b c u P T) : Rows (part a T) p q :=
  ⟨k.pair.cp,k.pair.cq,k.pair.neq,z.dim,z.wid,k.full⟩

theorem my : y ∈ activeRow (part a T) q := in_active.mpr ⟨k.pair.ny,k.pair.yq⟩

theorem six (z : TenCase a b c u P T) : (others (part a T) q y).card = 6 := by
  rw [others,card_erase_of_mem k.my,(k.rows z).seven]

theorem trans (m : v ∈ others (part a T) q y) : v+y ∈ others (part a T) q y := by
  obtain ⟨n,r⟩ := in_others.mp m
  obtain ⟨nv,b⟩ := in_active.mp r
  exact in_others.mpr ⟨fun e => nv (add_right_cancel (e.trans (zero_add _).symm)),
    in_active.mpr ⟨mt (Square.add_zero_iff _ _).mp n,(row _ _).add_mem b k.pair.yq⟩⟩

theorem sub : supp a y ⊆ T \ seen a (row (part a T) p) :=
  subset_sdiff.mpr ⟨within k.pair.yq.1,k.dj.symm⟩

theorem range (z : TenCase a b c u P T) :
    4 ≤ weight a y ∧ weight a y ≤ 7 ∧ weight a y ≤ spare a T p ∧ spare a T p ≤ 8 :=
  ⟨four z.toReady k.pair.ny,by have := k.low; have := k.pair.wt; omega,
    card_le_card k.sub,(k.rows z).spare_le z⟩

theorem side (v : M) : entry a T p v + weight a y ≤ hits a (supp a y) v + spare a T p :=
  through a _ _ k.sub v

theorem side_eq (h : v ∈ group (part a T) p w) :
    hits a (supp a y) v = hits a (supp a y) w :=
  hits_member a h (fun _ i => mem_compl.mpr (disjoint_left.mp k.dj.symm i))

theorem budget (z : TenCase a b c u P T) :
    (∑ v ∈ others (part a T) q y, entry a T p v) + weight a y ≤ 4 * spare a T p := by
  have r := (k.rows z).all_entries
  have c := sum_erase_add (activeRow (part a T) q) (entry a T p) k.my
  rw [show entry a T p y = weight a y from hit_sub k.sub] at c
  exact c.le.trans r

end Full

end TenCase
end

-- TenPrices
/-! A single inexpensive row bounds disjoint splittings avoiding the exceptional test. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

def Tariff (a : M →ₗ[F] (I → F)) (T : Finset I) (y : M) (r : V) (l : ℕ) :=
  ∀ w ∈ part a T, rk w = 1 → w ≠ y →
    l ≤ weight a w + weight a y ∧ (weight a w + weight a y = l → w ∈ row (part a T) r)

open ThirtyFour
variable {p q : V} {x y v w : M} {m : ℕ}

namespace Full
variable (k : Full a T p q x y)
include k

theorem threshold_hit (z : TenCase a b c u P T) {l : ℕ} {r : V} (h : Tariff a T y r l)
    (i : v ∈ activeRow (part a T) q) (d : hits a (supp a y) v ≠ weight a y)
    (j : w ∈ mixed (group (part a T) p v)) :
    2*l + 1 ≤ weight a w + 2 * weight a y ∨ 17 ≤ weight a w := by
  by_cases d17 : 17 ≤ weight a w
  · exact .inr d17
  obtain ⟨t,g⟩ := (mixed_iff (no_zero ((k.rows z).leaves i))).mp j
  have n : ¬ supp a y ⊆ supp a w := by
    intro s
    apply d
    rw [←k.side_eq t,hits,inter_eq_left.mpr s]
  have e := sheet_sub (sub_row _ _) (in_active.mp i).2.1 t
  obtain ⟨b,c,pb,pc,rb,rc,rfl,u⟩ := z.split e g (by omega)
  rw [inclusive _ _ _ u] at n
  obtain ⟨l1,h1⟩ := h b pb rb (by rintro rfl; exact n subset_union_left)
  obtain ⟨l2,h2⟩ := h c pc rc (by rintro rfl; exact n subset_union_right)
  by_contra! r
  have t := row_low (Submodule.add_mem _ (h1 (by omega)) (h2 (by omega)))
  omega

theorem before (z : TenCase a b c u P T) : Tariff a T y q 13 := by
  intro w m h n
  have l := z.plane_hit m k.pair.yq.1 (nz_of_one h) k.pair.ny n
  refine ⟨by omega,?_⟩
  intro eq
  obtain ⟨r,c,v⟩ := pure m h
  by_cases e : r = q
  · rwa [← e]
  have := z.row_weight c k.pair.cq e v k.pair.yq (nz_of_one h) k.pair.ny
  omega

theorem after (z : TenCase a b c u P T)
    (h : ∀ v ∈ others (part a T) q y, 2 ≤ hits a (supp a y) v) : Tariff a T y p 14 := by
  intro w m rk n
  obtain ⟨r,c,v⟩ := pure m rk
  have nw := nz_of_one rk
  by_cases e : r = p
  · subst r
    exact ⟨z.row_weight c k.pair.cq k.pair.neq v k.pair.yq nw k.pair.ny,fun _ => v⟩
  obtain ⟨i,j,t⟩ := (k.rows z).meet m
  have ni : i ≠ 0 := by
    rintro rfl
    have u := in_sheet.mp t
    rw [zero_add] at u
    exact nw (row_sep c k.pair.cp e v u)
  have hi : 2 ≤ hits a (supp a y) i := by
    by_cases a : i = y
    · subst i
      rw [hit_sub le_rfl]
      have := (k.range z).1
      omega
    exact h i (in_others.mpr ⟨a,in_active.mpr ⟨ni,j⟩⟩)
  rw [k.side_eq t] at hi
  have := z.plane_hit m k.pair.yq.1 nw k.pair.ny n
  exact ⟨by omega,fun _ => by omega⟩

end Full

end TenCase
end

-- TenTariff
/-! Integer inequalities for cosets with fourteen mixed entries. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Rows
variable (k : Rows (part a T) p q)
include k

theorem with14 (z : TenCase a b c u P T) (m : v ∈ activeRow (part a T) q) :
    8 * spare a T p + 3 * odd a (group (part a T) p v) ≤ 15 * entry a T p v + 48 := by
  have d := z.charge14 (sub_row _ _) (in_active.mp m).2.1 (k.leaves m)
  have := k.basis z m
  have := k.law z m
  obtain ⟨_,_⟩ := k.statement m
  unfold group at *
  omega

theorem with16 (z : TenCase a b c u P T) (m : v ∈ activeRow (part a T) q)
    (h : Strong a (group (part a T) p v)) :
    8 * spare a T p + odd a (group (part a T) p v) ≤ 15 * entry a T p v + 16 := by
  have := charge16 h
  have := k.basis z m
  have := k.law z m
  obtain ⟨_,_⟩ := k.statement m
  omega

theorem with16_weak (z : TenCase a b c u P T) (m : v ∈ activeRow (part a T) q)
    (h : Strong a (group (part a T) p v)) :
    8 * spare a T p ≤ 15 * entry a T p v + 14 := by
  have := fixed_charge h
  have := k.basis z m
  have := k.law z m
  have := (k.statement m).2
  omega

theorem with17 (z : TenCase a b c u P T) (m : v ∈ activeRow (part a T) q)
    (h : ∀ w ∈ mixed (group (part a T) p v), 17 ≤ weight a w) :
    8 * spare a T p ≤ 15 * entry a T p v := by
  have := fixed_charge h
  have := k.basis z m
  have := k.law z m
  have := (k.statement m).2
  omega

theorem balanced (v : M) (h : ¬EvenOn a (row (part a T) p)) :
    odd a (group (part a T) p v) = 8 := by
  have w := odd_total a (row (part a T) p) v
  rw [ite_eq_right h,k.full] at w
  unfold group
  omega

end Rows

end TenCase
end

-- TenRaised
/-! Every non-special index hits the special test. At weight six or seven it hits at least twice. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {p q : V} {x y v w : M} {m : ℕ}

namespace Full
variable (k : Full a T p q x y)
include k

theorem parity (z : TenCase a b c u P T) (v : M) (seven : weight a y = 7) :
    odd a (group (part a T) p v) = 8 := by
  apply (k.rows z).balanced
  intro h
  have := h x k.pair.xp
  have := k.pair.wt
  omega

theorem raised (z : TenCase a b c u P T) (m : v ∈ others (part a T) q y) :
    1 ≤ hits a (supp a y) v ∧ (6 ≤ weight a y → 2 ≤ hits a (supp a y) v) := by
  have i := (in_others.mp m).2
  obtain ⟨_,_,_,_⟩ := k.range z
  have := k.side v
  by_cases s : weight a y = 7
  · have := k.parity z v s
    have := (k.rows z).with14 z i
    omega
  by_contra! t
  have n : hits a (supp a y) v ≠ weight a y := by omega
  by_cases r : weight a y = 6
  · have h : Strong a (group (part a T) p v) := by
      intro w j
      have b := k.threshold_hit z (k.before z) i n j
      have u := (mixed_iff (no_zero ((k.rows z).leaves i))).mp j
      rcases z.prelim (sheet_sub (sub_row _ _) (in_active.mp i).2.1 u.1) u.2 with l|l <;> omega
    have := (k.rows z).with16_weak z i h
    omega
  have h : ∀ w ∈ mixed (group (part a T) p v), 17 ≤ weight a w := by
    intro w j
    have := k.threshold_hit z (k.before z) i n j
    omega
  have := (k.rows z).with17 z i h
  omega

theorem below (z : TenCase a b c u P T) (m : v ∈ others (part a T) q y) :
    hits a (supp a y) v ≠ weight a y := by
  have := (k.raised z (k.trans m)).1
  have q := hits_compl a v y (J:=supp a y) le_rfl
  change _ = weight a y at q
  omega

theorem limit (z : TenCase a b c u P T) (m : v ∈ others (part a T) q y)
    (j : w ∈ mixed (group (part a T) p v)) :
    17 ≤ weight a w ∨ (weight a y = 7 ∧ 16 ≤ weight a w) := by
  have i := (in_others.mp m).2
  by_cases b : 6 ≤ weight a y
  · have l := (k.range z).2.1
    have u := k.threshold_hit z (k.after z (fun _ t => (k.raised z t).2 b)) i (k.below z m) j
    have v := (mixed_iff (no_zero ((k.rows z).leaves i))).mp j
    have t := sheet_sub (sub_row _ _) (in_active.mp i).2.1 v.1
    rcases z.prelim t v.2 with r|r <;> omega
  have := k.threshold_hit z (k.before z) i (k.below z m) j
  omega

end Full

end TenCase
end

-- TenResidual
/-! The exceptional weight seven is incompatible with the remaining residual coordinate. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem many_odd {G : Space} (a : M →ₗ[F] (I → F)) (J : Finset I)
    {s : Finset M} (m : s ⊆ sheet G 0) (h : ∀ v ∈ s, hits a J v % 2 = 1) :
    2 * s.card ≤ 2^finrank F G := by
  have k : s.card = ∑ v ∈ s, hits a J v % 2 := by
    rw [sum_congr rfl h]; simp
  rw [k]
  exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset m)).trans (odd_global a G J)

open ThirtyFour
variable {p q : V} {x y v w : M} {m : ℕ}

namespace Full
variable (k : Full a T p q x y)
include k

theorem not_odd (z : TenCase a b c u P T) (J : Finset I)
    (h : ∀ v ∈ others (part a T) q y, hits a J v % 2 = 1) : False := by
  have c := many_odd a J (s:=others (part a T) q y) (G:=row (part a T) q)
    (fun _ n => mem_of_mem_erase (mem_of_mem_erase n)) h
  rw [k.six z,(k.rows z).trunc] at c
  omega

theorem not_seven (z : TenCase a b c u P T) : weight a y ≠ 7 := by
  intro seven
  let J := (T \ seen a (row (part a T) p)) \ supp a y
  have dj : Disjoint J (supp a y) := sdiff_disjoint
  have eq (v : M) : entry a T p v = hits a J v + hits a (supp a y) v := by
    have t := sum_sdiff (f:=fun i => TwentyThree.one (a v i)) k.sub
    rw [entry,off,hits_eq,hits_eq,hits_eq]
    exact t.symm
  have d (v : M) (m : v ∈ others (part a T) q y) : 4 ≤ entry a T p v := by
    have h : Strong a (group (part a T) p v) := fun _ j => by have := k.limit z m j; omega
    have u := (k.rows z).with16 z (in_others.mp m).2 h
    have := k.parity z v seven
    have := (k.range z).2.2.1
    omega
  apply k.not_odd z J
  intro v m
  have l := d v m
  have r := d _ (k.trans m)
  rw [eq] at l
  rw [eq,hits_fix _ _ _ dj] at r
  have h := hits_compl a v y (J:=supp a y) le_rfl
  change _ = weight a y at h
  have s : J.card = spare a T p - weight a y := card_sdiff_of_subset k.sub
  have t : hits a J v ≤ J.card := card_le_card inter_subset_left
  have := (k.rows z).spare_le z
  omega

end Full

end TenCase
end

-- TenEqual
/-! The six residual weights are forced to equal four, and the exceptional test has weight four. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem floor_sum {s : Finset M} {f : M → ℕ} {l : ℕ} (h : ∀ v ∈ s, l ≤ f v) :
    s.card * l ≤ ∑ v ∈ s, f v := by
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

theorem floor_equality {s : Finset M} {f : M → ℕ} {l : ℕ} (h : ∀ v ∈ s, l ≤ f v)
    (e : (∑ v ∈ s, f v) ≤ s.card * l) : ∀ v ∈ s, f v = l := by
  have r := le_antisymm e (floor_sum h)
  have p := (sum_eq_sum_iff_of_le h).mp (by rw [sum_const,smul_eq_mul,r])
  exact fun v m => (p v m).symm

open ThirtyFour
variable {p q : V} {x y v w : M} {m : ℕ}

namespace Full
variable (k : Full a T p q x y)
include k

theorem flat (z : TenCase a b c u P T) (m : v ∈ others (part a T) q y)
    (j : w ∈ mixed (group (part a T) p v)) : 17 ≤ weight a w := by
  have := k.limit z m j
  have := k.not_seven z
  omega

theorem forcing (z : TenCase a b c u P T) :
    spare a T p = 7 ∧ weight a y = 4 ∧
    ∀ v ∈ others (part a T) q y, entry a T p v = 4 := by
  have l (v : M) (m : v ∈ others (part a T) q y) :
      (8 * spare a T p + 14)/15 ≤ entry a T p v := by
    have := (k.rows z).with17 z (in_others.mp m).2 (fun _ j => k.flat z m j)
    omega
  have h := floor_sum l
  rw [k.six z] at h
  obtain ⟨_,_,_,_⟩ := k.range z
  have := k.budget z
  have r : spare a T p = 7 ∧ weight a y = 4 := by
    have t : spare a T p = 4 ∨ spare a T p = 5 ∨ spare a T p = 6 ∨ spare a T p = 7 ∨
        spare a T p = 8 := by omega
    rcases t with h|h|h|h|h <;> omega
  exact ⟨r.1,r.2,floor_equality (fun v m => by have := l v m; omega)
    (by rw [k.six z]; omega)⟩

theorem exactly_two (z : TenCase a b c u P T) (m : v ∈ others (part a T) q y) :
    hits a (supp a y) v = 2 := by
  let J := (T \ seen a (row (part a T) p)) \ supp a y
  have dj : Disjoint J (supp a y) := sdiff_disjoint
  have eq (v : M) : entry a T p v = hits a J v + hits a (supp a y) v := by
    rw [entry,off,hits_eq,hits_eq,hits_eq]
    exact (sum_sdiff k.sub).symm
  obtain ⟨_,s,h⟩ := k.forcing z
  have l := h v m
  have r := h _ (k.trans m)
  rw [eq] at l
  rw [eq,hits_fix _ _ _ dj] at r
  have t := hits_compl a v y (J:=supp a y) le_rfl
  change _ = weight a y at t
  omega

end Full

end TenCase
end

-- TenNoFourteen
/-! Mixed tests on the thirty-two residual positions weigh at least sixteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem pay17 {s : Finset M} (h : ∀ w ∈ mixed s, 17 ≤ weight a w) :
    18 * (mixed s).card + total a (singles s) ≤ total a s + odd a s := by
  have v : 18 * (mixed s).card ≤ total a (mixed s) + odd a (mixed s) := by
    rw [mul_comm,← smul_eq_mul,← sum_const,total,odd,← sum_add_distrib]
    exact sum_le_sum fun w j => by have := h w j; omega
  obtain ⟨_,_,_⟩ := taxes a s
  omega

open ThirtyFour
variable {p q : V} {x y v w : M} {m : ℕ}

namespace Full
variable (k : Full a T p q x y)
include k

theorem impossible (z : TenCase a b c u P T) : False := by
  apply k.not_odd z univ
  intro v m
  rw [hits,univ_inter]
  change weight a v % 2 = 1
  by_contra l
  have e : weight a v % 2 = 0 := by omega
  obtain ⟨s,f,h⟩ := k.forcing z
  have b := (k.rows z)
  obtain ⟨nv,i⟩ := in_others.mp m
  obtain ⟨w,j,n,t⟩ := b.match_row i
  have d : w ≠ y := fun e => k.pair.ny
    (row_sep b.cq b.other.cq (np_sum b.cp) k.pair.yq (e ▸ (in_active.mp j).2))
  have hw : w ∈ group (part a T) p v :=
    (mem_filter.mp (show w ∈ singles (group (part a T) p v) by simp [group,t])).1
  have r := k.exactly_two z m
  have u := z.plane_hit (in_active.mp j).2.1 k.pair.yq.1 (in_active.mp j).1 k.pair.ny d
  rw [k.side_eq hw,r,f] at u
  have t' := z.plane_hit (in_active.mp i).2.1 k.pair.yq.1 (in_active.mp i).1 k.pair.ny nv
  rw [r,f] at t'
  have cost := pay17 (a:=a) (s:=group (part a T) p v) (fun _ j => k.flat z m j)
  rw [(b.statement i).2,show singles (group (part a T) p v) = {v,w} from t,two_total a n] at cost
  have law := b.law z i
  rw [h v m,s] at law
  have g := odd_total a (row (part a T) p) v
  rw [k.full,e] at g
  unfold group at law cost
  split at g <;> omega

end Full

def Long (a : M →ₗ[F] (I → F)) (T : Finset I) :=
  ∀ ⦃x⦄, x ∈ part a T → 2 ≤ rk x → 16 ≤ weight a x

theorem long (z : TenCase a b c u P T) : Long a T := by
  intro x m h
  rcases z.prelim m h with k|k
  · rcases z.obstruction m h k.1 with ⟨_,_,_,_,w⟩|⟨_,_,_,_,_,_,_,w⟩ <;>
      exact (w.impossible z).elim
  exact k.1

end TenCase
end

-- TenTriad
/-! Partition of the nonzero rank-one tests into three rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

def live (G : Space) := (sheet G 0).erase 0

theorem live_mem : x ∈ live G ↔ x ≠ 0 ∧ x ∈ G := by simp [live,in_sheet]

theorem live_size (G : Space) : (live G).card = 2^finrank F G - 1 := by
  rw [live,card_erase_of_mem (self_sheet _ _),sheet_size]

theorem live_nz (G : Space) : 0 ∉ live G := notMem_erase _ _

theorem in_mixed : x ∈ mixed (live G) ↔ x ∈ G ∧ 2 ≤ rk x := by
  rw [mixed_iff (live_nz G),live_mem]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun t => by
    have := h.2; rw [t] at this; have := zero_rank; omega,h.1⟩,h.2⟩⟩

theorem in_single : x ∈ singles (live G) ↔ x ∈ G ∧ rk x = 1 := by
  rw [singles,mem_filter,live_mem]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨nz_of_one h.2,h.1⟩,h.2⟩⟩

theorem active_in (G : Space) (p : V) : activeRow G p ⊆ singles (live G) := by
  intro x m
  obtain ⟨n,i⟩ := in_active.mp m
  exact in_single.mpr ⟨i.1,le_antisymm (row_low i) (positive n)⟩

theorem separated (r : Color G p) (s : Color G q) (d : p ≠ q) :
    Disjoint (activeRow G p) (activeRow G q) :=
  disjoint_left.mpr fun _x h j => (in_active.mp h).1
    (row_sep r s d (in_active.mp h).2 (in_active.mp j).2)

structure Triad (G : Space) (p q : V) : Prop where
  cp : Color G p
  cq : Color G q
  ne : p ≠ q
  wid : width G = 2

theorem Rows.triad (h : Rows G p q) : Triad G p q := ⟨h.cp,h.cq,h.ne,h.wid⟩

namespace Triad
variable (h : Triad G p q)
include h

theorem cr : Color G (p+q) := color_add h.cp h.cq h.ne

theorem union :
    singles (live G) = activeRow G p ∪ (activeRow G q ∪ activeRow G (p+q)) := by
  apply le_antisymm _ (union_subset (active_in _ _) (union_subset (active_in _ _) (active_in _ _)))
  intro x m
  obtain ⟨i,b⟩ := in_single.mp m
  obtain ⟨r,t,j⟩ := pure i b
  have m := in_active.mpr ⟨nz_of_one b,j⟩
  rw [mem_union,mem_union]
  rcases color_three h.wid h.cp h.cq h.ne t with rfl|rfl|rfl
  · exact .inl m
  · exact .inr (.inl m)
  exact .inr (.inr m)

theorem sum_eq (f : M → ℕ) :
    (∑ x ∈ singles (live G), f x) =
    (∑ x ∈ activeRow G p, f x) + (∑ x ∈ activeRow G q, f x) +
    (∑ x ∈ activeRow G (p+q), f x) := by
  rw [h.union,sum_union (disjoint_union_right.mpr ⟨separated h.cp h.cq h.ne,
    separated h.cp h.cr (nq_sum h.cq)⟩),sum_union (separated h.cq h.cr (np_sum h.cp)),add_assoc]

theorem count :
    (singles (live G)).card = (activeRow G p).card + (activeRow G q).card +
    (activeRow G (p+q)).card := by simpa using h.sum_eq (fun _ => 1)

theorem total_eq (a : M →ₗ[F] (I → F)) :
    total a (singles (live G)) = total a (activeRow G p) + total a (activeRow G q) +
    total a (activeRow G (p+q)) := h.sum_eq (weight a)

theorem odd_eq (a : M →ₗ[F] (I → F)) :
    odd a (singles (live G)) = odd a (activeRow G p) + odd a (activeRow G q) +
    odd a (activeRow G (p+q)) := h.sum_eq (fun x => weight a x % 2)

end Triad

end TenCase
end

-- TenMoments
/-! First moments and numbers of odd tests on whole rows and the seven-space. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

theorem erase_zero (G : Space) (f : M → ℕ) (h : f 0 = 0) :
    ∑ x ∈ live G, f x = ∑ x ∈ sheet G 0, f x := by
  rw [live,← sum_erase_add _ _ (self_sheet G 0),h,add_zero]

theorem zero_wt (a : M →ₗ[F] (I → F)) : weight a 0 = 0 := by simp [weight,supp,ones]

theorem live_total (a : M →ₗ[F] (I → F)) (G : Space) :
    2 * total a (live G) = 2^finrank F G * (seen a G).card := by
  have h := total_sheet (in_short (on_seen a G)) (part a (seen a G)).zero_mem
  rw [total,erase_zero _ _ (zero_wt a)]
  simpa [total,off,hits] using h

theorem live_odd (a : M →ₗ[F] (I → F)) (G : Space) :
    2 * odd a (live G) = if EvenOn a G then 0 else 2^finrank F G := by
  have h := odd_total a G 0
  rw [odd,erase_zero _ _ (by simp [zero_wt])]
  simpa [odd,zero_wt] using h

theorem odd_bound (a : M →ₗ[F] (I → F)) (G : Space) :
    2 * odd a (live G) ≤ 2^finrank F G := by rw [live_odd]; split <;> simp

theorem total_bound (z : TenCase a b c u P T) :
    total a (live (part a T)) ≤ 2048 := by
  have t := live_total a (part a T)
  have d := card_le_card (seen_min (show part a T ≤ part a T from le_rfl))
  rw [z.size] at d
  rw [z.dim] at t
  omega

theorem active_total (a : M →ₗ[F] (I → F)) (G : Space) (p : V) :
    2 * total a (activeRow G p) = 2^finrank F (row G p) * (seen a (row G p)).card :=
  live_total _ _

theorem active_odd (a : M →ₗ[F] (I → F)) (G : Space) (p : V) :
    2 * odd a (activeRow G p) ≤ 2^finrank F (row G p) := odd_bound _ _

theorem three_sum (z : TenCase a b c u P T) (r : Color (part a T) p)
    (d : finrank F (row (part a T) p) = 3) :
    72 ≤ total a (activeRow (part a T) p) := by
  have t := active_total a (part a T) p
  rw [d] at t
  have := z.row_len r
  omega

theorem four_sum (z : TenCase a b c u P T) (r : Color (part a T) p)
    (d : finrank F (row (part a T) p) = 4) :
    192 ≤ total a (activeRow (part a T) p) := by
  have t := active_total a (part a T) p
  rw [d] at t
  have := z.row_all r d
  omega

end TenCase
end

-- TenDiscount
/-! Two forms of the weight budget after mixed fourteens are excluded. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {s : Finset M} {G : Space} {p q : V} {v w : M}

def sixteens (a : M →ₗ[F] (I → F)) (s : Finset M) :=
  (mixed s).filter fun w => weight a w = 16

theorem rebates (h : Strong a s) :
    17 * (mixed s).card + total a (singles s) ≤ total a s + (sixteens a s).card ∧
    18 * (mixed s).card + total a (singles s) ≤ total a s + odd a s + 2 * (sixteens a s).card := by
  have eq : (sixteens a s).card = ∑ w ∈ mixed s, if weight a w = 16 then 1 else 0 := by
    simp [sixteens,sum_boole]
  have t : 17 * (mixed s).card ≤ total a (mixed s) + (sixteens a s).card := by
    rw [mul_comm,← smul_eq_mul,← sum_const,total,eq,← sum_add_distrib]
    apply sum_le_sum
    intro w j
    have := h w j
    split <;> omega
  have d : 18 * (mixed s).card ≤ total a (mixed s) + odd a (mixed s) +
      2 * (sixteens a s).card := by
    rw [mul_comm,← smul_eq_mul,← sum_const,total,odd,eq,mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    apply sum_le_sum
    intro w j
    have := h w j
    split <;> omega
  obtain ⟨_,_,_⟩ := taxes a s
  omega

theorem strong_live (z : TenCase a b c u P T) : Strong a (live (part a T)) :=
  fun _ m => z.long (in_mixed.mp m).1 (in_mixed.mp m).2

theorem Rows.strong (h : Rows (part a T) p q) (z : TenCase a b c u P T)
    (i : v ∈ activeRow (part a T) q) : Strong a (group (part a T) p v) := by
  intro w m
  obtain ⟨d,r⟩ := (mixed_iff (no_zero (h.leaves i))).mp m
  exact z.long (sheet_sub (sub_row _ _) (in_active.mp i).2.1 d) r

theorem high_pair (z : TenCase a b c u P T) (r : Color (part a T) p)
    (s : Color (part a T) q) (d : p ≠ q) (m : v ∈ row (part a T) p)
    (n : w ∈ row (part a T) q) (nv : v ≠ 0) (nw : w ≠ 0) :
    16 + 2 * hits a (supp a w) v ≤ weight a v + weight a w ∨
    18 + hits a (supp a w) v ≤ weight a v + weight a w := by
  by_cases h : 2 ≤ rk (v+w)
  · have := z.long ((part a T).add_mem m.1 n.1) h
    have := hits_add a v w
    exact .inl (by omega)
  have := z.column_pair r s d m n nv nw (by omega)
  have := hit_weight a v w
  exact .inr (by omega)

end TenCase
end

-- TenSeed
/-! Translation by a four sends mixed sixteens to rank-one twelves in other rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem shift_bound {s j : Finset M} (x : M) (h : ∀ w ∈ s, w+x ∈ j) :
    s.card ≤ j.card := by
  let f := fun w : M => w+x
  have e : Function.Injective f := fun _ _ t => add_right_cancel t
  rw [←card_image_of_injective s e]
  exact card_le_card (image_subset_iff.mpr h)

structure Seed (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) (x : M) : Prop where
  cp : Color (part a T) p
  mem : x ∈ row (part a T) p
  nz : x ≠ 0
  wt : weight a x = 4

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Seed
variable (k : Seed a T p x)
include k

theorem low (z : TenCase a b c u P T) (m : v ∈ part a T) (nv : v ≠ 0) (d : v ≠ x) :
    9 ≤ weight a v := by
  have := z.plane_hit m k.mem.1 nv k.nz d
  have := k.wt
  omega

theorem high (z : TenCase a b c u P T) (r : Color (part a T) q) (d : p ≠ q)
    (m : v ∈ activeRow (part a T) q) :
    12 ≤ weight a v ∧ (weight a v = 12 → Disjoint (supp a x) (supp a v)) := by
  obtain ⟨n,i⟩ := in_active.mp m
  have := z.high_pair r k.cp d.symm i k.mem n k.nz
  have := k.wt
  refine ⟨by omega,fun h => ?_⟩
  have e : hits a (supp a x) v = 0 := by omega
  exact disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp e)

theorem shift (z : TenCase a b c u P T) (m : w ∈ part a T) (h : 2 ≤ rk w)
    (l : weight a w = 16) :
    w+x ∈ singles (live (part a T)) ∧ w+x ∉ row (part a T) p ∧ weight a (w+x) = 12 := by
  have out : w+x ∉ row (part a T) p := by
    intro e
    have := row_low (show w ∈ row (part a T) p from
      (cancel_r w x) ▸ (row _ _).add_mem e k.mem)
    omega
  obtain ⟨r,s,i,j,b,c,rfl,d⟩ := z.split m h (by omega)
  have f : r = x ∨ s = x := by
    by_contra! e
    have := k.low z i (nz_of_one b) e.1
    have := k.low z j (nz_of_one c) e.2
    omega
  refine ⟨?_,out,?_⟩
  · rcases f with rfl|rfl
    · rw [add_comm r s,cancel_r]
      exact in_single.mpr ⟨j,c⟩
    rw [cancel_r]
    exact in_single.mpr ⟨i,b⟩
  have := k.wt
  rcases f with rfl|rfl
  · rw [add_comm r s,cancel_r]; omega
  rw [cancel_r]; omega

theorem count (z : TenCase a b c u P T) :
    (sixteens a (live (part a T))).card + (activeRow (part a T) p).card ≤
    (singles (live (part a T))).card := by
  have h : (sixteens a (live (part a T))).card ≤
      (singles (live (part a T)) \ activeRow (part a T) p).card := by
    apply shift_bound x
    intro w l
    obtain ⟨i,j⟩ := mem_filter.mp l
    obtain ⟨i,h⟩ := in_mixed.mp i
    obtain ⟨f,n,_⟩ := k.shift z i h j
    exact mem_sdiff.mpr ⟨f,fun u => n (in_active.mp u).2⟩
  exact (Nat.add_le_add_right h _).trans_eq (card_sdiff_add_card_eq_card (active_in _ _))

end Seed

end TenCase
end

-- TenFlat
/-! A four is impossible when all three rows have dimension three. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G : Space} {p q : V} {x : M}

structure Flat (G : Space) (p q : V) : Prop extends Triad G p q where
  fp : finrank F (row G p) = 3
  fq : finrank F (row G q) = 3
  fr : finrank F (row G (p+q)) = 3

theorem choose_rows (z : TenCase a b c u P T) (r : Color (part a T) p) :
    ∃ q, Rows (part a T) p q ∨ Rows (part a T) q p ∨ Flat (part a T) p q := by
  obtain ⟨q,s,d⟩ := z.other r
  have t := color_add r s d
  have e (u : V) (v : Color (part a T) u) :
      finrank F (row (part a T) u) = 3 ∨ finrank F (row (part a T) u) = 4 := by
    have := z.row_dim v
    have := row_upp v
    omega
  rcases e p r with a|a
  · rcases e q s with b|b
    · rcases e _ t with c|c
      · exact ⟨q,.inr (.inr ⟨⟨r,s,d,z.wid⟩,a,b,c⟩)⟩
      exact ⟨p+q,.inr (.inl ⟨t,r,(nq_sum s).symm,z.dim,z.wid,c⟩)⟩
    exact ⟨q,.inr (.inl ⟨s,r,d.symm,z.dim,z.wid,b⟩)⟩
  exact ⟨q,.inl ⟨r,s,d,z.dim,z.wid,a⟩⟩

theorem Flat.counts (k : Flat G p q) (d : finrank F G = 7) :
    (singles (live G)).card = 21 ∧ (mixed (live G)).card = 106 := by
  have t := k.toTriad.count
  rw [active_size,active_size,active_size,k.fp,k.fq,k.fr] at t
  have u := card_sdiff_add_card_eq_card (active_in G p)
  have v : (mixed (live G)).card + (singles (live G)).card = (live G).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [live_size,d] at v
  omega

theorem Seed.flat (k : Seed a T p x) (z : TenCase a b c u P T) (r : Flat (part a T) p q) :
    False := by
  have d (v : V) (t : Color (part a T) v) (s : p ≠ v) (j : finrank F (row (part a T) v) = 3) :
      84 ≤ total a (activeRow (part a T) v) := by
    have h := floor_sum (s:=activeRow (part a T) v) (fun _ i => (k.high z t s i).1)
    rw [active_size,j] at h
    exact h
  have t := d q r.cq r.ne r.fq
  have v := d _ r.cr (nq_sum r.cq) r.fr
  have u := z.three_sum r.cp r.fp
  have f := k.count z
  rw [active_size,r.fp] at f
  have cost := (rebates z.strong_live).2
  rw [r.total_eq] at cost
  obtain ⟨_,_⟩ := r.counts z.dim
  have := z.total_bound
  have h := odd_bound a (part a T)
  rw [z.dim] at h
  omega

end TenCase
end

-- TenSeedFull
/-! A four in the full row saturates all seven cosets. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Seed
variable (k : Seed a T p x)
include k

theorem full_bills (z : TenCase a b c u P T) (r : Rows (part a T) p q)
    (m : v ∈ activeRow (part a T) q) :
    24 ≤ total a (singles (group (part a T) p v)) ∧
    (sixteens a (group (part a T) p v)).card ≤ 2 := by
  constructor
  · obtain ⟨w,j,n,t⟩ := r.match_row m
    rw [group,t,two_total a n]
    have := (k.high z r.cq r.ne m).1
    have := (k.high z r.other.cq r.other.ne j).1
    omega
  rw [← (r.statement m).1]
  apply shift_bound x
  intro w l
  obtain ⟨i,j⟩ := mem_filter.mp l
  obtain ⟨i,h⟩ := (mixed_iff (no_zero (r.leaves m))).mp i
  have a1 := sheet_sub (sub_row _ _) (in_active.mp m).2.1 i
  have t := (in_single.mp (k.shift z a1 h j).1).2
  exact mem_filter.mpr ⟨in_sheet.mpr (by
    rw [add_right_comm]
    exact Submodule.add_mem _ (in_sheet.mp i) k.mem),t⟩

theorem full_tight (z : TenCase a b c u P T) (r : Rows (part a T) p q) :
    spare a T p = 7 ∧ ∀ v ∈ activeRow (part a T) q,
      total a (group (part a T) p v) = 264 := by
  have h (v : M) (m : v ∈ activeRow (part a T) q) :
      spare a T p / 2 + 1 ≤ entry a T p v := by
    obtain ⟨_,_⟩ := k.full_bills z r m
    have := (rebates (r.strong z m)).1
    have := (r.statement m).2
    have := r.law z m
    omega
  have e := floor_sum h
  rw [r.seven] at e
  have := r.all_entries
  have := r.spare_le z
  have m : spare a T p = 7 := by omega
  have d := floor_equality h (by rw [r.seven]; omega)
  exact ⟨m,fun v j => by have := d v j; have := r.law z j; omega⟩

theorem full_bound (z : TenCase a b c u P T) (r : Rows (part a T) p q)
    (m : v ∈ activeRow (part a T) q) :
    8 ≤ odd a (group (part a T) p v) ∧
    total a (singles (group (part a T) p v)) ≤ 16 + odd a (group (part a T) p v) := by
  obtain ⟨_,_⟩ := k.full_bills z r m
  have := (rebates (r.strong z m)).2
  have := (r.statement m).2
  have := (k.full_tight z r).2 v m
  omega

theorem full_odd (z : TenCase a b c u P T) (r : Rows (part a T) p q) :
    ¬EvenOn a (row (part a T) p) := by
  intro h
  have t (v : M) (m : v ∈ activeRow (part a T) q) : hits a univ v % 2 = 1 := by
    rw [hits,univ_inter]
    change weight a v % 2 = 1
    have a1 := (k.full_bound z r m).1
    unfold group at a1
    have b1 := odd_total a (row (part a T) p) v
    rw [ite_eq_left h,r.full] at b1
    omega
  have e := many_odd a univ (G:=row (part a T) q) (s:=activeRow (part a T) q)
    (erase_subset _ _) t
  rw [r.seven,r.trunc] at e
  omega

theorem twelves (z : TenCase a b c u P T) (r : Rows (part a T) p q)
    (m : v ∈ activeRow (part a T) q) : weight a v = 12 := by
  obtain ⟨w,j,n,t⟩ := r.match_row m
  have f := (k.full_bound z r m).2
  rw [r.balanced v (k.full_odd z r),group,t,two_total a n] at f
  have := (k.high z r.cq r.ne m).1
  have := (k.high z r.other.cq r.other.ne j).1
  omega

end Seed

end TenCase
end

-- TenSeedFullEnd
/-! If the full row contained a four, all three rows would have even parity. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem even_sup {G K : Space} (i : EvenOn a G) (j : EvenOn a K) : EvenOn a (G ⊔ K) := by
  intro x m
  obtain ⟨v,n,w,t,rfl⟩ := Submodule.mem_sup.mp m
  rw [parity_sum,i _ n,j _ t]

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Seed
variable (k : Seed a T p x)
include k

theorem missing_even (z : TenCase a b c u P T) (r : Rows (part a T) p q) :
    EvenOn a (row (part a T) q) ∧ row (part a T) q ≤ away a (supp a x) := by
  constructor
  · intro w j
    by_cases e : w = 0
    · rw [e,zero_wt]
    rw [k.twelves z r (in_active.mpr ⟨e,j⟩)]
  intro w j
  apply away_iff.mpr
  intro i m
  by_cases e : w = 0
  · simp [e]
  have v := in_active.mpr ⟨e,j⟩
  exact fits _ _ _ (mem_line w) i
    (disjoint_left.mp ((k.high z r.cq r.ne v).2 (k.twelves z r v)) m)

theorem full_end (z : TenCase a b c u P T) (r : Rows (part a T) p q) : False := by
  obtain ⟨i,u⟩ := k.missing_even z r
  obtain ⟨j,v⟩ := k.missing_even z r.other
  let E := row (part a T) q ⊔ row (part a T) (p+q)
  have eq : finrank F E = 6 := by
    have t := Submodule.finrank_sup_add_finrank_inf_eq (row (part a T) q) (row (part a T) (p+q))
    rw [(row_dj r.cq r.other.cq (np_sum r.cp)).eq_bot,r.trunc,r.other.trunc,finrank_bot] at t
    unfold E
    omega
  have out : x ∉ E := by
    intro m
    have eq : (supp a x).card = 4 := k.wt
    obtain ⟨s,n⟩ := card_pos.mp (show 0 < (supp a x).card by omega)
    exact zero_ne_one ((away_iff.mp ((sup_le u v) m) s n).symm.trans (mem_filter.mp n).2)
  have d : Disjoint E (lineOf x) := by
    apply Submodule.disjoint_def.mpr
    intro y h m
    rcases on_line m with t|t
    · exact t
    exact (out (t ▸ h)).elim
  have le : E ≤ part a T := sup_le (sub_row _ _) (sub_row _ _)
  have t : E ⊔ lineOf x = part a T := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le le ((Submodule.span_singleton_le_iff_mem _ _).mpr k.mem.1))
    have c := Submodule.finrank_sup_add_finrank_inf_eq E (lineOf x)
    rw [d.eq_bot,finrank_bot,eq,show finrank F (lineOf x) = 1 from finrank_span_singleton k.nz] at c
    rw [z.dim]
    change 7 ≤ finrank F (E ⊔ lineOf x : Space)
    omega
  have e : EvenOn a (lineOf x) := by
    intro w h
    rcases on_line h with rfl|rfl
    · rw [zero_wt]
    rw [k.wt]
  have h : EvenOn a (part a T) := t ▸ (show EvenOn a (E ⊔ lineOf x) from even_sup (even_sup i j) e)
  exact k.full_odd z r (fun w n => h _ (sub_row _ _ n))

end Seed

end TenCase
end

-- TenSeedTrunc
/-! At most one mixed sixteen occurs at a non-special index of a truncated four. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem entry_add {v x : M} {p : V}
    (h : weight a x + weight a v = weight a (x+v)) :
    entry a T p (x+v) = entry a T p x + entry a T p v := by
  have w := inclusive _ _ _ h
  have t := hit_weight a v x
  rw [union_comm,←w] at t
  have i : hits a (supp a x) v = 0 := by
    change weight a (x+v) + _ = _ at t
    omega
  exact hit_union (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp i)) w

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Seed
variable (k : Seed a T p x)
include k

theorem here : x ∈ activeRow (part a T) p := in_active.mpr ⟨k.nz,k.mem⟩

theorem flip (m : v ∈ others (part a T) p x) : v+x ∈ others (part a T) p x := by
  obtain ⟨n,r⟩ := in_others.mp m
  obtain ⟨nv,b⟩ := in_active.mp r
  exact in_others.mpr ⟨fun e => nv (add_right_cancel (e.trans (zero_add _).symm)),
    in_active.mpr ⟨mt (Square.add_zero_iff _ _).mp n,(row _ _).add_mem b k.mem⟩⟩

theorem at_sixteen (z : TenCase a b c u P T) (r : Rows (part a T) q p)
    (m : v ∈ others (part a T) p x)
    (t : w ∈ sixteens a (group (part a T) q v)) :
    w+x ∈ row (part a T) (q+p) ∧ w+x ∈ group (part a T) q (v+x) ∧
    entry a T q v = entry a T q x + entry a T q (v+x) := by
  have l := (in_others.mp m).2
  have h := (in_others.mp (k.flip m)).2
  obtain ⟨i,j⟩ := mem_filter.mp t
  obtain ⟨i,f⟩ := (mixed_iff (no_zero (r.leaves l))).mp i
  have a1 := sheet_sub (sub_row _ _) (in_active.mp l).2.1 i
  obtain ⟨s,n,b⟩ := k.shift z a1 f j
  have g : w+x ∈ group (part a T) q (v+x) := in_sheet.mpr (by
    rw [add_add_add_comm,twice,add_zero]; exact in_sheet.mp i)
  refine ⟨?_,g,?_⟩
  · exact (in_other r.wid r.cp r.cq r.ne le_rfl (in_active.mp h).2.1 (r.leaves h)
      (mem_filter.mpr ⟨g,(in_single.mp s).2⟩)).resolve_left n
  have l : weight a x + weight a (w+x) = weight a (x+(w+x)) := by
    rw [add_comm x (w+x),cancel_r,k.wt,b,j]
  have t := entry_add (T:=T) (p:=q) l
  rw [add_comm x (w+x),cancel_r] at t
  unfold entry at *
  rw [←off_member a T i,←off_member a T g,t]

theorem at_most (z : TenCase a b c u P T) (r : Rows (part a T) q p)
    (m : v ∈ others (part a T) p x) :
    (sixteens a (group (part a T) q v)).card ≤ 1 := by
  apply card_le_one.mpr
  intro w i y j
  obtain ⟨f,g,_⟩ := k.at_sixteen z r m i
  obtain ⟨h,b,_⟩ := k.at_sixteen z r m j
  exact add_right_cancel (same_row r.cp r.other.cq r.other.ne le_rfl g b f h)

end Seed

end TenCase
end

-- TenSeedRates
/-! The residual weight rate depends on whether the full row has even parity. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Seed
variable (k : Seed a T p x)
include k

theorem six_cost (z : TenCase a b c u P T) (r : Rows (part a T) q p)
    (m : v ∈ others (part a T) p x) :
    8 * spare a T q ≤ 15 * entry a T q v + 1 ∧
    8 * spare a T q + 14 ≤ 15 * entry a T q v + odd a (group (part a T) q v) +
      2 * (sixteens a (group (part a T) q v)).card := by
  have i := (in_others.mp m).2
  have f := k.at_most z r m
  obtain ⟨_,_⟩ := rebates (r.strong z i)
  have := r.basis z i
  have := r.law z i
  have := (r.statement i).2
  omega

theorem six_total (r : Rows (part a T) q p) :
    (others (part a T) p x).card = 6 ∧
    (∑ v ∈ others (part a T) p x, entry a T q v) + entry a T q x ≤ 4 * spare a T q := by
  refine ⟨by rw [others,card_erase_of_mem k.here,r.seven],?_⟩
  rw [others,sum_erase_add _ _ k.here]
  exact r.all_entries

theorem six_even (z : TenCase a b c u P T) (r : Rows (part a T) q p)
    (e : EvenOn a (row (part a T) q)) : False := by
  have l (v : M) (j : v ∈ others (part a T) p x) :
      (8 * spare a T q + 13) / 15 ≤ entry a T q v ∧
      (8 * spare a T q + 26) / 15 ≤ entry a T q v + weight a v % 2 := by
    obtain ⟨u,b⟩ := k.six_cost z r j
    have := k.at_most z r j
    have h := odd_total a (row (part a T) q) v
    rw [ite_eq_left e,r.full] at h
    unfold group at b this
    by_cases v : weight a v % 2 = 0 <;> omega
  obtain ⟨f,g⟩ := k.six_total r
  have a1 := floor_sum (s:=others (part a T) p x) (fun v j => (l v j).1)
  have a2 := floor_sum (s:=others (part a T) p x) (fun v j => (l v j).2)
  rw [sum_add_distrib,f] at a2
  rw [f] at a1
  have a3 := active_odd a (part a T) p
  rw [r.trunc,odd] at a3
  have v := erase_sum_le (activeRow (part a T) p) x (fun w => weight a w % 2)
  have d := r.with16_weak z k.here (r.strong z k.here)
  have b := r.spare_le z
  unfold others at g a1 a2
  have h : spare a T q = 0 ∨ spare a T q = 1 ∨ spare a T q = 2 ∨ spare a T q = 3 ∨
      spare a T q = 4 ∨ spare a T q = 5 ∨ spare a T q = 6 ∨ spare a T q = 7 ∨ spare a T q = 8 := by omega
  rcases h with h|h|h|h|h|h|h|h|h <;> omega

end Seed

end TenCase
end

-- TenNoFour
/-! All nonzero tests in the seven-space weigh at least five. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Seed
variable (k : Seed a T p x)
include k

theorem trunc_end (z : TenCase a b c u P T) (r : Rows (part a T) q p) : False := by
  have e := k.six_even z r
  have l (v : M) (j : v ∈ others (part a T) p x) :
      (8 * spare a T q + 18) / 15 ≤ entry a T q v := by
    have h := (k.six_cost z r j).2
    rw [r.balanced v e] at h
    have := k.at_most z r j
    omega
  obtain ⟨f,g⟩ := k.six_total r
  have a1 := floor_sum l
  rw [f] at a1
  have d := r.with16 z k.here (r.strong z k.here)
  rw [r.balanced x e] at d
  have b := r.spare_le z
  have m : spare a T q = 7 := by
    have h : spare a T q = 0 ∨ spare a T q = 1 ∨ spare a T q = 2 ∨ spare a T q = 3 ∨
        spare a T q = 4 ∨ spare a T q = 5 ∨ spare a T q = 6 ∨ spare a T q = 7 ∨ spare a T q = 8 := by omega
    rcases h with h|h|h|h|h|h|h|h|h <;> omega
  have eq : ∀ v ∈ others (part a T) p x, entry a T q v = 4 :=
    floor_equality (fun v j => by have := l v j; omega) (by rw [f]; omega)
  obtain ⟨v,j⟩ := card_pos.mp (show 0 < (others (part a T) p x).card by omega)
  have h := (k.six_cost z r j).2
  rw [r.balanced v e,eq v j] at h
  obtain ⟨w,u⟩ := card_pos.mp (show 0 < (sixteens a (group (part a T) q v)).card by omega)
  have t := (k.at_sixteen z r j u).2.2
  rw [eq v j,eq _ (k.flip j)] at t
  omega

theorem impossible (z : TenCase a b c u P T) : False := by
  obtain ⟨q,r|r|r⟩ := z.choose_rows k.cp
  · exact k.full_end z r
  · exact k.trunc_end z r
  exact k.flat z r

end Seed

theorem five (z : TenCase a b c u P T) (m : x ∈ part a T) (n : x ≠ 0) :
    5 ≤ weight a x := by
  have := four z.toReady n
  by_contra! l
  obtain ⟨p,c,i⟩ := pure m (z.light m n (by omega))
  exact Seed.impossible ⟨c,i,n,by omega⟩ z

end TenCase
end

-- TenSmall
/-! A three-space on twenty positions would contain at least four pure tests. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G : Space} {p q : V} {x y : M}

theorem floor_six (z : TenCase a b c u P T) (s : Finset M) (h : ∀ x ∈ s, x ∈ part a T)
    (nz : 0 ∉ s) : 6 * s.card ≤ total a s + 1 := by
  have n (v : M) (i : v ∈ s) : v ≠ 0 := fun e => nz (e ▸ i)
  by_cases u : ∃ v ∈ s, weight a v ≤ 5
  · obtain ⟨v,i,w⟩ := u
    have l := z.five (h _ i) (n _ i)
    have b : ∀ y ∈ s.erase v, 6 ≤ weight a y := by
      intro y j
      obtain ⟨t,c⟩ := mem_erase.mp j
      by_contra! g
      exact t (z.tiny_unique (h y c) (h _ i) (n y c) (n _ i) (by omega))
    have f := floor_sum b
    rw [card_erase_of_mem i] at f
    have r := sum_erase_add s (weight a) i
    unfold total
    omega
  push Not at u
  have v := floor_sum (s:=s) (l:=6) (f:=weight a) (fun y m => u y m)
  rw [mul_comm]
  exact v.trans (Nat.le_add_right _ _)

theorem small_pure (z : TenCase a b c u P T) (le : G ≤ part a T)
    (d : finrank F G = 3) (sm : (seen a G).card ≤ 20) :
    4 ≤ (singles (live G)).card := by
  have t := live_total a G
  rw [d] at t
  have u := z.floor_six (singles (live G)) (fun _ m => le (in_single.mp m).1)
    (fun h => live_nz G (mem_filter.mp h).1)
  have f : ∀ w ∈ mixed (live G), 16 ≤ weight a w :=
    fun _ m => z.long (le (in_mixed.mp m).1) (in_mixed.mp m).2
  have g := fixed_charge f
  have c := (taxes a (live G)).2.2
  rw [live_size,d] at c
  omega

theorem small_row (z : TenCase a b c u P T) (le : G ≤ part a T)
    (d : finrank F G = 3) (sm : (seen a G).card ≤ 20) (m : x ∈ G) (b : 2 ≤ rk x) :
    ∃ p, Color (part a T) p ∧ finrank F (row G p) = 2 := by
  have l := z.small_pure le d sm
  obtain ⟨v,i⟩ := card_pos.mp (show 0 < (singles (live G)).card by omega)
  obtain ⟨p,r,_⟩ := pure (le (in_single.mp i).1) (in_single.mp i).2
  obtain ⟨q,s,e⟩ := z.other r
  by_contra! no
  have u (t : V) (c : Color (part a T) t) : (activeRow G t).card ≤ 1 := by
    have lt : row G t < G := lt_of_le_of_ne (sub_row _ _) (fun y => by
      have := row_low (show x ∈ row G t from y.symm ▸ m); omega)
    have v := Submodule.finrank_lt_finrank_of_lt lt
    have := no t c
    have w : (2:ℕ)^finrank F (row G t) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [active_size]; omega
  have sub : singles (live G) ⊆ activeRow G p ∪ (activeRow G q ∪ activeRow G (p+q)) := by
    intro w j
    obtain ⟨n,b⟩ := in_single.mp j
    obtain ⟨t,c,h⟩ := pure (le n) b
    have h' : w ∈ activeRow G t := in_active.mpr ⟨nz_of_one b,n,h.2⟩
    rw [mem_union,mem_union]
    rcases color_three z.wid r s e c with rfl|rfl|rfl <;> tauto
  have := (card_le_card sub).trans (card_union_le _ _)
  have := card_union_le (activeRow G q) (activeRow G (p+q))
  have := u p r
  have := u q s
  have := u _ (color_add r s e)
  omega

end TenCase
end

-- TenSmallPair
/-! The other coset of a short row plane cannot contain just one pure test. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

variable {G U : Space} {p q : V} {x y : M}

theorem off_seen (a : M →ₗ[F] (I → F)) (T : Finset I) (le : U ≤ G) (m : x ∈ G) :
    off a T U x + (seen a U).card ≤ (seen a G).card := by
  have sub : (T \ seen a U) ∩ supp a x ⊆ seen a G \ seen a U := by
    intro i h
    obtain ⟨j,v⟩ := mem_inter.mp h
    exact mem_sdiff.mpr ⟨in_seen a m v,(mem_sdiff.mp j).2⟩
  exact (Nat.add_le_add_right (card_le_card sub) _).trans_eq
    (card_sdiff_add_card_eq_card (seen_le a le))

theorem plane_small (z : TenCase a b c u P T) (r : Color (part a T) p)
    (s : Color (part a T) q) (d : p ≠ q) (le : U ≤ row (part a T) p)
    (dim : finrank F U = 2) (j : y ∈ row (part a T) q) (n : y ≠ 0)
    (w : weight a y ≤ 6) : 15 ≤ (seen a U).card := by
  have l (v : M) (m : v ∈ live U) : 10 ≤ weight a v := by
    obtain ⟨nz,i⟩ := live_mem.mp m
    have := z.high_pair r s d (le i) j nz n
    omega
  have u := floor_sum l
  rw [live_size,dim] at u
  have f := live_total a U
  rw [dim,total] at f
  omega

theorem no_three (z : TenCase a b c u P T) (le : G ≤ part a T)
    (d : finrank F G = 3) (sm : (seen a G).card ≤ 20) (m : x ∈ G) (b : 2 ≤ rk x) : False := by
  obtain ⟨p,r,dim⟩ := z.small_row le d sm m b
  obtain ⟨q,s,ne⟩ := z.other r
  let U := row G p
  have sub : U ≤ row (part a T) p := inf_le_inf le le_rfl
  have out : x ∉ row (part a T) p := fun h => (by have := row_low h; omega)
  have n : x ∉ U := fun h => out (sub h)
  have u : U ≤ part a T := sub.trans (sub_row _ _)
  have w := z.any_plane (seen_min u) (on_seen a U) dim.ge
  have l := total_sheet u (le m)
  change finrank F U = 2 at dim
  rw [dim] at l
  have f := off_seen a T (show U ≤ G from sub_row _ _) m
  have a1 : Strong a (sheet U x) := by
    intro y i
    obtain ⟨h,j⟩ := (mixed_iff (no_zero n)).mp i
    exact z.long (sheet_sub u (le m) h) j
  have cost := fixed_charge a1
  have sz := (taxes a (sheet U x)).2.2
  rw [sheet_size,dim] at sz
  rcases pure_cases z.wid r s ne sub (le m) out with h|⟨y,h⟩|⟨v,y,i,j,t,h⟩
  · rw [h,card_empty] at sz
    omega
  · have t : y ∈ singles (sheet U x) := by simp [h]
    obtain ⟨i,j⟩ := mem_filter.mp t
    have ny := nz_of_one j
    have := z.five (sheet_sub u (le m) i) ny
    rw [h,card_singleton] at sz
    rw [h,show total a {y} = weight a y by simp [total]] at cost
    have l : 15 ≤ (seen a U).card := by
      rcases in_other z.wid r s ne sub (le m) out t with d|d
      · exact z.plane_small r s ne sub dim d ny (by omega)
      exact z.plane_small r (color_add r s ne) (nq_sum s) sub dim d ny (by omega)
    omega
  have := z.pair_sum r s ne sub i j h
  rw [h,duple t] at sz
  rw [h,two_total _ t] at cost
  omega

end TenCase
end

-- TenShorts
/-! Distinct short mixed tests require distinct nonzero messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {x y v w : M} {t : Tickets b P T}

def shortsA (a : M →ₗ[F] (I → F)) (T : Finset I) :=
  (mixed (live (part a T))).filter fun x => weight a x ≤ 17

theorem short_iff : x ∈ shortsA a T ↔ (x ∈ part a T ∧ 2 ≤ rk x) ∧ weight a x ≤ 17 := by
  rw [shortsA,mem_filter,in_mixed]

theorem req_mixed (z : TenCase a b c u P T) (m : x ∈ shortsA a T) :
    ∃ t : Tickets b P T, x ∈ part a (reserve t) := by
  obtain ⟨⟨i,h⟩,l⟩ := short_iff.mp m
  have n := z.long i h
  rcases z.prelim i h with j|j
  · omega
  obtain ⟨t,s⟩ := z.ticket (within i) (h.trans (width_mono (in_short (fits a x)))) (j.2 l).1.ge
  exact ⟨t,on_part s⟩

theorem small_ticket (z : TenCase a b c u P T) (m : x ∈ part a (reserve t)) (b : 2 ≤ rk x) :
    finrank F (part a (reserve t)) ≤ 2 ∧ (reserve t).card ≤ 19 := by
  obtain ⟨d,v,w⟩ := z.tickets t
  have h := v (b.trans ((width_mono (in_short (fits a x))).trans (width_mono (part_le a (within m)))))
  have s := (card_le_card (seen_min (show part a (reserve t) ≤ part a (reserve t) from le_rfl))).trans h
  have := z.no_three (part_le _ (reserve_sub t)) (x:=x)
  have q : finrank F (part a (reserve t)) ≠ 3 := fun j => this j s m b
  omega

theorem simple_pair (d : finrank F G ≤ 2) (m : v ∈ G) (n : w ∈ G)
    (nv : v ≠ 0) (nw : w ≠ 0) (e : v ≠ w) (i : rk v ≤ 1) (j : rk w ≤ 1)
    (l : x ∈ G) (h : 2 ≤ rk x) : x = v+w := by
  have b := (pair_big nv nw e).trans (Submodule.finrank_mono
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      ((Submodule.span_singleton_le_iff_mem _ _).mpr n)))
  rcases four_set (le_antisymm d b) m n nv nw e l with rfl|rfl|rfl|t
  · have := zero_rank; omega
  · omega
  · omega
  exact t

theorem ticket16 (z : TenCase a b c u P T) (m : x ∈ part a (reserve t)) (h : 2 ≤ rk x)
    (l : weight a x = 16) (n : y ∈ part a (reserve t)) (j : 2 ≤ rk y) : y = x := by
  have f := (z.small_ticket m h).1
  obtain ⟨v,w,i,g,r,s,rfl,e⟩ := z.split (part_le _ (reserve_sub t) m) h l.le
  have a1 := within m
  rw [inclusive _ _ _ e] at a1
  have ne : v ≠ w := by rintro rfl; rw [twice] at h; have := zero_rank; omega
  exact simple_pair f (on_part (subset_union_left.trans a1)) (on_part (subset_union_right.trans a1))
    (nz_of_one r) (nz_of_one s) ne r.le s.le n j

theorem unique_mixed (z : TenCase a b c u P T) (i : x ∈ shortsA a T) (j : y ∈ shortsA a T)
    (m : x ∈ part a (reserve t)) (n : y ∈ part a (reserve t)) : x = y := by
  obtain ⟨⟨s,r⟩,l⟩ := short_iff.mp i
  obtain ⟨⟨s',r'⟩,l'⟩ := short_iff.mp j
  by_cases h : weight a x = 16
  · exact (z.ticket16 m r h n r').symm
  by_cases k : weight a y = 16
  · exact z.ticket16 n r' k m r
  by_contra u
  have := z.five ((part a T).add_mem s s') (mt (Square.add_zero_iff x y).mp u)
  have := z.long s r
  have := z.long s' r'
  have := (card_le_card (union_subset (within m) (within n))).trans (z.small_ticket m r).2
  have := pair_count a x y
  omega

end TenCase
end

-- TenCheap
/-! A short column requires a message with no mixed test, uniquely determining its index. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M} {t : Tickets b P T}

def cheap (a : M →ₗ[F] (I → F)) (T : Finset I) (p q : V) :=
  (activeRow (part a T) q).filter fun v =>
    total a (singles (group (part a T) p v)) < 20 + entry a T p v

def booked (a : M →ₗ[F] (I → F)) (p q : V) (v : M) (t : Tickets b P T) :=
  v ∈ activeRow (part a T) q ∧ v ∈ part a (reserve t) ∧
  ∃ w ∈ activeRow (part a T) (p+q), w ∈ part a (reserve t) ∧ w ∈ group (part a T) p v

theorem req_column (z : TenCase a b c u P T) (r : Rows (part a T) p q)
    (m : v ∈ cheap a T p q) : ∃ t : Tickets b P T, booked a p q v t := by
  obtain ⟨i,l⟩ := mem_filter.mp m
  obtain ⟨w,j,n,h⟩ := r.match_row i
  obtain ⟨nv,mv⟩ := in_active.mp i
  obtain ⟨nw,mw⟩ := in_active.mp j
  have g := (mem_filter.mp (show w ∈ singles (group (part a T) p v) by simp [group,h])).1
  rw [group,h,two_total _ n] at l
  have s : (supp a v ∪ supp a w).card ≤ 19 := by
    have := shared_hit a T (self_sheet _ _) g
    have := hit_weight a v w
    unfold entry at l
    omega
  have low := row_low (in_sheet.mp g)
  have f : rk (v+w) ≤ 1 := by rw [add_comm]; exact low
  obtain ⟨y,ny,rfl,rfl⟩ := row_join r.cq r.other.cq (np_sum r.cp) mv mw nv nw f
  have ax : Axes q (p+q) := ⟨r.cq.2,r.other.cq.2,np_sum r.cp⟩
  have st := union_subset (within mv.1) (within mw.1)
  have d := (z.column st (pair_active a _ _) (widened ax ny) (axis_pair ax ny) (axis_height ny _ _)).2 s
  obtain ⟨t,e⟩ := z.ticket st (widened ax ny) d
  exact ⟨t,i,on_part (subset_union_left.trans e),_,j,on_part (subset_union_right.trans e),g⟩

theorem booked.low (k : booked a p q v t) (z : TenCase a b c u P T) (r : Rows (part a T) p q) (i : x ∈ part a (reserve t)) :
    rk x ≤ 1 := by
  by_contra! h
  obtain ⟨m,n,w,b,d,g⟩ := k
  have nz := (in_active.mp m).1
  have nw := (in_active.mp b).1
  have l := row_low (in_sheet.mp g)
  have r : v ≠ w := fun e => nz (row_sep r.cq r.other.cq (np_sum r.cp) (in_active.mp m).2
    (e.symm ▸ (in_active.mp b).2))
  have e := simple_pair (z.small_ticket i h).1 n d nz nw r
    (row_low (in_active.mp m).2) (row_low (in_active.mp b).2) i h
  rw [e,add_comm] at h
  omega

theorem booked.unique (k : booked a p q v t) (l : booked a p q y t)
    (z : TenCase a b c u P T) (r : Rows (part a T) p q) : v = y := by
  obtain ⟨m,n,w,b,d,g⟩ := k
  have u := l.low z r ((part _ _).add_mem d l.2.1)
  have f := row_diff r.other.cq r.cq (np_sum r.cp).symm (in_active.mp b).2 (in_active.mp l.1).2
    (in_active.mp b).1 (in_active.mp l.1).1 u
  rw [cancel_r] at f
  exact same_row r.cp r.cq r.ne le_rfl
    (in_sheet.mpr (by rw [add_comm]; exact in_sheet.mp g))
    (in_sheet.mpr (by rw [add_comm]; exact f)) (in_active.mp m).2 (in_active.mp l.1).2

end TenCase
end

-- TenCharging
/-! Charge every small column and every short mixed test to distinct members of the same set of 63 messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M} {t : Tickets b P T}

theorem requests (z : TenCase a b c u P T) : (shortsA a T).card ≤ 63 := by
  let X := ↥(shortsA a T)
  have d (x : X) := z.req_mixed x.property
  choose f h using d
  have i : Function.Injective f := fun x y e => Subtype.ext
    (z.unique_mixed x.property y.property (h x) (e.symm ▸ h y))
  have t := Fintype.card_le_of_injective _ i
  simpa only [X,Fintype.card_coe,z.exactly] using t

theorem charged (z : TenCase a b c u P T) (r : Rows (part a T) p q) :
    (shortsA a T).card + (cheap a T p q).card ≤ 63 := by
  let X := ↥(shortsA a T)
  let Y := ↥(cheap a T p q)
  have d (x : X) := z.req_mixed x.property
  have c (y : Y) := z.req_column r y.property
  choose f h using d
  choose g w using c
  have cross (x : X) (y : Y) (e : f x = g y) : False := by
    have := (w y).low z r (e ▸ h x)
    have := (short_iff.mp x.property).1.2
    omega
  have j : Function.Injective (Sum.elim f g : X ⊕ Y → Tickets b P T) := by
    rintro (x|v) (y|w') e
    · change f x = f y at e
      exact congrArg Sum.inl (Subtype.ext
        (z.unique_mixed x.property y.property (h x) (e.symm ▸ h y)))
    · exact (cross x w' e).elim
    · exact (cross y v e.symm).elim
    change g v = g w' at e
    exact congrArg Sum.inr (Subtype.ext ((w v).unique (e.symm ▸ w w') z r))
  have t := Fintype.card_le_of_injective _ j
  rw [Fintype.card_sum,z.exactly] at t
  simpa only [X,Y,Fintype.card_coe] using t

theorem budget_short (z : TenCase a b c u P T) :
    18 * (mixed (live (part a T))).card + total a (singles (live (part a T))) +
    odd a (live (part a T)) ≤ total a (live (part a T)) + 2 * (shortsA a T).card +
    odd a (singles (live (part a T))) := by
  let s := mixed (live (part a T))
  have f : (shortsA a T).card = ∑ x ∈ s, if weight a x ≤ 17 then 1 else 0 := by
    simp [s,shortsA,sum_boole]
  have t : 18 * s.card + odd a s ≤ total a s + 2 * (shortsA a T).card := by
    rw [mul_comm,← smul_eq_mul,← sum_const,total,odd,f,mul_sum,←sum_add_distrib,
      ←sum_add_distrib]
    apply sum_le_sum
    intro x m
    have := z.strong_live x m
    split <;> omega
  unfold s at t
  obtain ⟨_,_,_⟩ := taxes a (live (part a T))
  omega

end TenCase
end

-- TenPartition
/-! Sum a function over the full row and the seven disjoint cosets off it. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Rows
variable (r : Rows G p q)
include r

theorem disjoint_groups :
    (↑(activeRow G q) : Set M).PairwiseDisjoint (group G p) := by
  intro v i w j n
  exact disjoint_left.mpr (fun x m t => n
    (same_row r.cp r.cq r.ne le_rfl
      (in_sheet.mpr (by rw [add_comm]; exact in_sheet.mp m))
      (in_sheet.mpr (by rw [add_comm]; exact in_sheet.mp t)) (in_active.mp i).2 (in_active.mp j).2))

theorem disjoint_first :
    Disjoint (activeRow G p) ((activeRow G q).biUnion (group G p)) := by
  apply disjoint_left.mpr
  intro x m n
  obtain ⟨v,i,j⟩ := mem_biUnion.mp n
  exact sheet_out (r.leaves i) j (in_active.mp m).2

theorem partition : live G = activeRow G p ∪ (activeRow G q).biUnion (group G p) := by
  ext x
  rw [live_mem,mem_union,mem_biUnion,in_active]
  constructor
  · rintro ⟨n,i⟩
    obtain ⟨v,m,h⟩ := r.meet i
    by_cases t : v = 0
    · subst v
      exact .inl ⟨n,by simpa [in_sheet] using h⟩
    exact .inr ⟨v,in_active.mpr ⟨t,m⟩,in_sheet.mpr (by rw [add_comm]; exact in_sheet.mp h)⟩
  rintro (⟨n,i⟩|⟨v,m,h⟩)
  · exact ⟨n,i.1⟩
  exact ⟨fun e => no_zero (r.leaves m) (e ▸ h),sheet_sub (sub_row _ _) (in_active.mp m).2.1 h⟩

theorem sum_eq (f : M → ℕ) :
    (∑ x ∈ live G, f x) = (∑ x ∈ activeRow G p, f x) +
    ∑ v ∈ activeRow G q, ∑ x ∈ group G p v, f x := by
  rw [r.partition,sum_union r.disjoint_first,sum_biUnion r.disjoint_groups]

theorem pure_eq (a : M →ₗ[F] (I → F)) :
    total a (singles (live G)) = total a (activeRow G p) +
    ∑ v ∈ activeRow G q, total a (singles (group G p v)) := by
  have e : singles (activeRow G p) = activeRow G p := filter_true_of_mem fun _ m =>
    (in_single.mp (active_in G p m)).2
  have f := r.sum_eq fun x => if rk x = 1 then weight a x else 0
  simp_rw [← sum_filter] at f
  unfold singles at e
  rw [e] at f
  exact f

end Rows

end TenCase
end

-- TenFullMoment
/-! Column prices over the seven active indices force a lower bound on the pure contribution. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

namespace Rows
variable (k : Rows (part a T) p q)
include k

theorem all_sum (z : TenCase a b c u P T) :
    total a (live (part a T)) + 56 * spare a T p =
    total a (activeRow (part a T) p) + 1792 + 16 * ∑ v ∈ activeRow (part a T) q, entry a T p v := by
  have h := sum_congr (show activeRow (part a T) q = _ from rfl) (fun _ m => k.law z m)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,k.seven,smul_eq_mul,smul_eq_mul,
    ←mul_sum] at h
  have t := k.sum_eq (weight a)
  unfold total at *
  omega

theorem column_sum (z : TenCase a b c u P T) :
    140 + (∑ v ∈ activeRow (part a T) q, entry a T p v) ≤
      (∑ v ∈ activeRow (part a T) q, total a (singles (group (part a T) p v))) +
      2 * (cheap a T p q).card := by
  let f (v : M) := total a (singles (group (part a T) p v))
  let E (v : M) := f v < 20 + entry a T p v
  have h (v : M) (m : v ∈ activeRow (part a T) q) :
      20 + entry a T p v ≤ f v + 2 * (if E v then 1 else 0) := by
    have := k.basis z m
    unfold E f
    split <;> omega
  have e := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,sum_const,k.seven,smul_eq_mul,←mul_sum,sum_boole] at e
  exact e

theorem support_bill (z : TenCase a b c u P T) :
    3776 + total a (live (part a T)) ≤
    16 * total a (singles (live (part a T))) + 32 * (cheap a T p q).card := by
  have d := k.all_sum z
  have s := k.column_sum z
  have e := Rows.length_total p z
  have t := active_total a (part a T) p
  rw [k.full] at t
  have := z.row_all k.cp k.full
  rw [k.pure_eq]
  omega

end Rows

end TenCase
end

-- TenEven
/-! Parity must vanish on the seven-space, and at least twenty-six mixed tests weigh sixteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

theorem orientation (z : TenCase a b c u P T) :
    ∃ p q, Rows (part a T) p q ∨ Flat (part a T) p q := by
  have h : finrank F (Out (rev (part a T))) = 2 := by rw [out_dim,height,rev_rev,z.wid]
  obtain ⟨p,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=Out (rev (part a T))) (by
    intro e; rw [e,finrank_bot] at h; omega)
  obtain ⟨q,s|s|s⟩ := z.choose_rows (p:=p) ⟨m,n⟩
  · exact ⟨p,q,.inl s⟩
  · exact ⟨q,p,.inl s⟩
  exact ⟨p,q,.inr s⟩

theorem gone (z : TenCase a b c u P T) (v : odd a (live (part a T)) < 64) :
    EvenOn a (part a T) := by
  by_contra n
  have h := live_odd a (part a T)
  rw [ite_eq_right n,z.dim] at h
  omega

theorem Flat.even (r : Flat (part a T) p q) (z : TenCase a b c u P T) :
    EvenOn a (part a T) ∧ 26 ≤ (shortsA a T).card := by
  have t : 216 ≤ total a (singles (live (part a T))) := by
    rw [r.total_eq]
    have := z.three_sum r.cp r.fp
    have := z.three_sum r.cq r.fq
    have := z.three_sum r.cr r.fr
    omega
  have u : odd a (singles (live (part a T))) ≤ 12 := by
    rw [r.odd_eq]
    have i := active_odd a (part a T) p
    have j := active_odd a (part a T) q
    have h := active_odd a (part a T) (p+q)
    rw [r.fp] at i
    rw [r.fq] at j
    rw [r.fr] at h
    omega
  have := (r.counts z.dim).2
  have := z.total_bound
  have := z.budget_short
  have := z.requests
  exact ⟨z.gone (by omega),by omega⟩

theorem Rows.counts (r : Rows G p q) :
    (singles (live G)).card = 29 ∧ (mixed (live G)).card = 98 := by
  have t := r.triad.count
  rw [active_size,active_size,active_size,r.full,r.trunc,r.other.trunc] at t
  have v : (mixed (live G)).card + (singles (live G)).card = (live G).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [live_size,r.dims] at v
  omega

theorem Rows.even (r : Rows (part a T) p q) (z : TenCase a b c u P T) :
    EvenOn a (part a T) ∧ 26 ≤ (shortsA a T).card := by
  have t : 336 ≤ total a (singles (live (part a T))) := by
    rw [r.triad.total_eq]
    have := z.four_sum r.cp r.full
    have := z.three_sum r.cq r.trunc
    have := z.three_sum r.other.cq r.other.trunc
    omega
  have u : odd a (singles (live (part a T))) ≤ 16 := by
    rw [r.triad.odd_eq]
    have i := active_odd a (part a T) p
    have j := active_odd a (part a T) q
    have h := active_odd a (part a T) (p+q)
    rw [r.full] at i
    rw [r.trunc] at j
    rw [r.other.trunc] at h
    omega
  have := r.counts.2
  have := z.total_bound
  have := z.budget_short
  have := z.charged r
  have := r.support_bill z
  have := (taxes a (live (part a T))).2.1
  exact ⟨z.gone (by omega),by omega⟩

theorem even (z : TenCase a b c u P T) :
    EvenOn a (part a T) ∧ 26 ≤ (shortsA a T).card := by
  obtain ⟨p,q,h|h⟩ := z.orientation <;> exact h.even z

end TenCase
end

-- TenNoSix
/-! A six would have to occur in every disjoint splitting, leaving at most twenty-two partners. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M} {t : Tickets b P T}

theorem short16 (z : TenCase a b c u P T) (m : v ∈ shortsA a T) :
    v ∈ part a T ∧ 2 ≤ rk v ∧ weight a v = 16 := by
  obtain ⟨⟨i,h⟩,l⟩ := short_iff.mp m
  have := z.even.1 v i
  have := z.long i h
  exact ⟨i,h,by omega⟩

theorem low_six (z : TenCase a b c u P T) (m : x ∈ part a T) (n : x ≠ 0) :
    6 ≤ weight a x := by have := z.five m n; have := z.even.1 x m; omega

theorem six_shift (z : TenCase a b c u P T) (r : Color (part a T) p)
    (i : x ∈ activeRow (part a T) p) (e : weight a x = 6)
    (m : v ∈ shortsA a T) :
    v+x ∈ singles (live (part a T)) \ activeRow (part a T) p := by
  obtain ⟨n,j⟩ := in_active.mp i
  obtain ⟨l,h,t⟩ := z.short16 m
  have out : v+x ∉ activeRow (part a T) p := by
    intro u
    have a1 := row_low ((row _ _).add_mem (in_active.mp u).2 j)
    rw [cancel_r] at a1
    omega
  have f (w : M) (k : w ∈ part a T) (s : rk w = 1) (b : w ≠ x) :
      8 ≤ weight a w ∧ (weight a w ≤ 8 → w ∈ row (part a T) p) := by
    have l := z.plane_hit k j.1 (nz_of_one s) n b
    have := z.even.1 w k
    refine ⟨by omega,fun a1 => ?_⟩
    obtain ⟨q,c,d⟩ := pure k s
    by_cases neq : q = p
    · rwa [← neq]
    have := z.high_pair c r neq d j (nz_of_one s) n
    omega
  obtain ⟨w,y,aw,ay,sw,sy,rfl,b⟩ := z.split l h t.le
  refine mem_sdiff.mpr ⟨?_,out⟩
  by_cases c : w = x
  · rw [c,add_comm x y,cancel_r]; exact in_single.mpr ⟨ay,sy⟩
  by_cases d : y = x
  · rw [d,cancel_r]; exact in_single.mpr ⟨aw,sw⟩
  obtain ⟨_,g⟩ := f w aw sw c
  obtain ⟨_,q⟩ := f y ay sy d
  have := row_low ((row _ _).add_mem (g (by omega)) (q (by omega)))
  omega

theorem eight (z : TenCase a b c u P T) (m : x ∈ part a T) (n : x ≠ 0) :
    8 ≤ weight a x := by
  by_contra! b
  have e : weight a x = 6 := by have := z.low_six m n; have := z.even.1 x m; omega
  obtain ⟨p,r,h⟩ := pure m (z.light m n (by omega))
  have t := shift_bound (s:=shortsA a T) x (fun _ l => z.six_shift r (in_active.mpr ⟨n,h⟩) e l)
  rw [card_sdiff_of_subset (active_in _ _),active_size] at t
  have d : 2^3 ≤ (2:ℕ)^finrank F (row (part a T) p) := Nat.pow_le_pow_right (by decide) (z.row_dim r)
  have := z.even.2
  obtain ⟨_,_,g|g⟩ := z.orientation
  · have := g.counts.1; omega
  have := (g.counts z.dim).1; omega

end TenCase
end

-- TenEights
/-! The positions occupied by the eights of one row. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

def eightSet (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) :=
  (activeRow (part a T) p).filter fun v => weight a v = 8

def usedEight (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) :=
  (eightSet a T p).biUnion (supp a)

def eightSpace (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) :=
  row (part a T) p ⊓ part a (usedEight a T p)

theorem used_sub (a : M →ₗ[F] (I → F)) (T : Finset I) (p : V) :
    usedEight a T p ⊆ T := by
  intro i h
  obtain ⟨v,u,m⟩ := mem_biUnion.mp h
  exact within (in_active.mp (mem_filter.mp u).1).2.1 m

theorem used_in (m : v ∈ eightSet a T p) : supp a v ⊆ usedEight a T p :=
  fun _ h => mem_biUnion.mpr ⟨v,m,h⟩

theorem eight_mem (m : v ∈ eightSet a T p) : v ∈ eightSpace a T p :=
  ⟨(in_active.mp (mem_filter.mp m).1).2,on_part (used_in m)⟩

theorem used_dj (z : TenCase a b c u P T) (r : Color (part a T) p)
    (s : Color (part a T) q) (d : p ≠ q) : Disjoint (usedEight a T p) (usedEight a T q) := by
  apply disjoint_left.mpr
  intro i m n
  obtain ⟨v,t,m⟩ := mem_biUnion.mp m
  obtain ⟨w,h,n⟩ := mem_biUnion.mp n
  obtain ⟨l,ev⟩ := mem_filter.mp t
  obtain ⟨j,ew⟩ := mem_filter.mp h
  obtain ⟨nv,a1⟩ := in_active.mp l
  obtain ⟨nw,a2⟩ := in_active.mp j
  have := z.high_pair r s d a1 a2 nv nw
  have k : 0 < hits a (supp a w) v := card_pos.mpr ⟨i,mem_inter.mpr ⟨n,m⟩⟩
  omega

theorem eight_pack (z : TenCase a b c u P T) (p : V) :
    2 * (eightSet a T p).card ≤ 2^finrank F (eightSpace a T p) := by
  let X := eightSet a T p
  by_cases s : X.Nonempty
  · obtain ⟨x,i⟩ := s
    let f := fun y : M => y+x
    have d : Disjoint X (X.image f) := by
      apply disjoint_left.mpr
      intro v m n
      obtain ⟨y,j,rfl⟩ := mem_image.mp n
      obtain ⟨h,t⟩ := mem_filter.mp m
      obtain ⟨l,g⟩ := mem_filter.mp i
      obtain ⟨q,k⟩ := mem_filter.mp j
      have ne : y ≠ x := fun h' => (in_active.mp h).1 ((Square.add_zero_iff y x).mpr h')
      obtain ⟨nx,bx⟩ := in_active.mp l
      obtain ⟨ny,by'⟩ := in_active.mp q
      have := z.plane_count by'.1 bx.1 ny nx ne
      unfold f at t
      omega
    have sub : X ∪ X.image f ⊆ sheet (eightSpace a T p) 0 := by
      intro w h
      rw [in_sheet,add_zero]
      rcases mem_union.mp h with h|h
      · exact eight_mem h
      obtain ⟨v,m,rfl⟩ := mem_image.mp h
      exact Submodule.add_mem _ (eight_mem m) (eight_mem i)
    have q := card_le_card sub
    rw [card_union_of_disjoint d,card_image_of_injective _ (show Function.Injective f from
      fun _ _ e => add_right_cancel e),sheet_size,←two_mul] at q
    exact q
  change 2 * X.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp s,card_empty,mul_zero]
  exact Nat.zero_le _

end TenCase
end

-- TenEightsCap
/-! The three disjoint supports permit at most twelve pairs of eights from distinct rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

def places (n : ℕ) :=
  if 5 ≤ n then 24 else if 3 ≤ n then 18 else if 2 ≤ n then 13 else if 1 ≤ n then 8 else 0

theorem eight_cap (z : TenCase a b c u P T) (r : Color (part a T) p) :
    (eightSet a T p).card ≤ 8 ∧ places (eightSet a T p).card ≤ (usedEight a T p).card := by
  let K := eightSpace a T p
  have w : width K ≤ 1 := (width_mono (show K ≤ row (part a T) p from inf_le_left)).trans (row_width r)
  have d : finrank F K ≤ 4 :=
    (Submodule.finrank_mono (show K ≤ row (part a T) p from inf_le_left)).trans (row_upp r)
  have f : Fits a K (usedEight a T p) := fun v m => inside_fit _ _ _ m.2
  have h (n : ℕ) (i : finrank F K ≤ n) : 2 * (eightSet a T p).card ≤ 2^n :=
    (z.eight_pack p).trans (Nat.pow_le_pow_right (by decide) i)
  refine ⟨by have := h 4 d; omega,?_⟩
  unfold places
  split
  · exact z.cycle.cycle.thin f w (by by_contra! l; have := h 3 (by omega); omega)
  split
  · exact triple z.toReady w (by by_contra! l; have := h 2 (by omega); omega) f
  split
  · exact z.any_plane (used_sub _ _ _) f (by by_contra! l; have := h 1 (by omega); omega)
  split
  · next s =>
    obtain ⟨v,m⟩ := card_pos.mp s
    exact (mem_filter.mp m).2.ge.trans (card_le_card (used_in m))
  exact Nat.zero_le _

theorem max_eights (z : TenCase a b c u P T) (r : Triad (part a T) p q) :
    (eightSet a T p).card * (eightSet a T q).card +
    (eightSet a T p).card * (eightSet a T (p+q)).card +
    (eightSet a T q).card * (eightSet a T (p+q)).card ≤ 12 := by
  have h : (usedEight a T p).card + (usedEight a T q).card + (usedEight a T (p+q)).card ≤ 32 := by
    rw [← card_union_of_disjoint (z.used_dj r.cp r.cq r.ne),
      ← card_union_of_disjoint (disjoint_union_left.mpr ⟨z.used_dj r.cp r.cr (nq_sum r.cq),
        z.used_dj r.cq r.cr (np_sum r.cp)⟩)]
    exact (card_le_card (union_subset (union_subset (used_sub _ _ _) (used_sub _ _ _))
      (used_sub _ _ _))).trans_eq z.size
  have check : ∀ i j k : Fin 9, places i.val + places j.val + places k.val ≤ 32 →
      i.val*j.val + i.val*k.val + j.val*k.val ≤ 12 := by decide +kernel
  obtain ⟨i,l⟩ := z.eight_cap r.cp
  obtain ⟨j,m⟩ := z.eight_cap r.cq
  obtain ⟨k,n⟩ := z.eight_cap r.cr
  exact check ⟨_,Nat.lt_succ_of_le i⟩ ⟨_,Nat.lt_succ_of_le j⟩ ⟨_,Nat.lt_succ_of_le k⟩
    ((Nat.add_le_add (Nat.add_le_add l m) n).trans h)

end TenCase
end

-- TenClosed
/-! The twelve available pairs cannot account for twenty-six distinct mixed tests. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

open ThirtyFour
variable {G : Space} {p q : V} {x y v w : M}

def joins (a : M →ₗ[F] (I → F)) (T : Finset I) (p q : V) :=
  ((eightSet a T p) ×ˢ (eightSet a T q)).image (fun xy => xy.1 + xy.2)

theorem joins_bound (a : M →ₗ[F] (I → F)) (T : Finset I) (p q : V) :
    (joins a T p q).card ≤ (eightSet a T p).card * (eightSet a T q).card :=
  card_image_le.trans_eq (card_product _ _)

theorem two_eights (z : TenCase a b c u P T) (m : v ∈ shortsA a T) :
    ∃ p q, Color (part a T) p ∧ Color (part a T) q ∧ p ≠ q ∧
    v ∈ joins a T p q ∧ v ∈ joins a T q p := by
  obtain ⟨i,h,l⟩ := z.short16 m
  obtain ⟨x,y,s,t,k,j,rfl,d⟩ := z.split i h l.le
  obtain ⟨p,r,mx⟩ := pure s k
  obtain ⟨q,w,my⟩ := pure t j
  have ne : p ≠ q := by
    rintro rfl
    have := row_low (Submodule.add_mem _ mx my)
    omega
  have := z.eight s (nz_of_one k)
  have := z.eight t (nz_of_one j)
  have u : x ∈ eightSet a T p := mem_filter.mpr ⟨in_active.mpr ⟨nz_of_one k,mx⟩,by omega⟩
  have v : y ∈ eightSet a T q := mem_filter.mpr ⟨in_active.mpr ⟨nz_of_one j,my⟩,by omega⟩
  exact ⟨p,q,r,w,ne,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨u,v⟩,rfl⟩,
    mem_image.mpr ⟨(y,x),mem_product.mpr ⟨v,u⟩,add_comm _ _⟩⟩

theorem covered (z : TenCase a b c u P T) (r : Triad (part a T) p q) :
    shortsA a T ⊆ joins a T p q ∪ joins a T p (p+q) ∪ joins a T q (p+q) := by
  intro v i
  obtain ⟨u,w,s,t,d,g,h⟩ := z.two_eights i
  have l := color_three z.wid r.cp r.cq r.ne s
  have j := color_three z.wid r.cp r.cq r.ne t
  rw [mem_union,mem_union]
  rcases l with e|e|e <;> rcases j with f|f|f <;> subst u <;> subst w
  · exact (d rfl).elim
  · exact .inl (.inl g)
  · exact .inl (.inr g)
  · exact .inl (.inl h)
  · exact (d rfl).elim
  · exact .inr g
  · exact .inl (.inr h)
  · exact .inr h
  exact (d rfl).elim

theorem impossible (z : TenCase a b c u P T) : False := by
  obtain ⟨p,q,h⟩ := z.orientation
  have r := h.elim Rows.triad Flat.toTriad
  have v := (card_le_card (z.covered r)).trans (card_union_le _ _)
  have t := card_union_le (joins a T p q) (joins a T p (p+q))
  have := joins_bound a T p q
  have := joins_bound a T p (p+q)
  have := joins_bound a T q (p+q)
  have := z.max_eights r
  have := z.even.2
  omega

end TenCase
end

-- TenExit
/-! The two ruling-plane bounds on eleven positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem Ready.plane11 (r : Ready a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 2 11 := by
  intro P d S f
  let T := univ.filter fun i => ∃ x : P, b (ruling u x.val) i ≠ 0
  have t : IsSupport ((b.comp (ruling u)).domRestrict P) T := fun i => by simp [T]
  have le : T ⊆ S := by
    intro i hi
    obtain ⟨x,nx⟩ := (t i).mp hi
    exact by_contra fun m => nx (f x i m)
  apply le_trans _ (card_le_card le)
  by_contra! sm
  obtain ⟨z,h,_⟩ := r.seven hu d t (by omega)
  have := r.plane10 u hu P d T (on_actual t)
  have v : TenCase a b c u P Tᶜ := ⟨by rwa [compl_compl],by omega⟩
  exact v.impossible
end

end Audit43.Binary.Eight.Early.PlaneRise
end
