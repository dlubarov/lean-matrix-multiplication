import BinaryMM.C40Twelve

/-!
# 41. Bounds at fifteen, sixteen and seventeen
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.Sixteen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open NextFull
open NextFull (checks)
open Edge Geo RowEnd Boundary Finset SquareGrowth WideGrowth

-- LineRetained
/-! The input charge and the triple size both survive the pivot choice. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

variable {D : Finset S}

theorem retained (r : Strong a b c) (s : IsSupport (c.domRestrict Z) S) (small : S.card ≤ 22)
    (priv : ∀ i : D, ∃ w : S → F, (∀ j : D, w j = if j = i then 1 else 0) ∧
        ∀ (z : Z) x, tri (readAt S (c z.val)) (readAt S (a x)) w = 0)
    (len : 17 ≤ Dᶜ.card) :
    Retained (surviving c Z S Dᶜ) ((readAt Dᶜ).comp ((readAt S).comp a)) := by
  intro K l ht d q u
  let T := univ.filter fun i => ∃ x : K, c x.val i ≠ 0
  have t : IsSupport (c.domRestrict K) T := fun i => by simp [T]
  have fit : Fits c K T := fun x m => on_actual t ⟨x,m⟩
  have live := hits l rfl u
  have k := keep_inputs s l t priv live
  have low := (line_rate r fit ht d).1
  refine ⟨low.trans (Nat.add_le_add_left k _),fun m => ?_⟩
  obtain ⟨U,z,x⟩ := lost_positions s l q live
  have := (line_rate r z ht d).2 m
  omega
end

-- LinePivots
/-! A full-width four-space on at most 22 positions needs at least eighteen products after pivots. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

theorem charge18 (r : Strong a b c) (s : IsSupport (c.domRestrict Z) S) (sz : S.card ≤ 22)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z = 2)
    (lo : 17 ≤ S.card) : 18 + charge (b.comp transpose4) (rev Z) S ≤ S.card := by
  by_contra! bad
  have five : S.card - 17 ≤ charge (b.comp transpose4) (rev Z) S := by omega
  let h := (readAt S).comp (c.domRestrict Z)
  let f := (readAt S).comp a
  let g := (readAt S).comp b
  let y := (readAt S).comp (Costing.gap Z b)
  have rep (z : Z) (x v : M) : tri (h z) (f x) (g v) = trABC x v z.val :=
    (restricted_identity r.exact Z S s z x v).symm
  obtain ⟨U,l,dim⟩ := take_dim y.range five
  have ort (z : Z) x (q : U) : tri (h z) (f x) q.val = 0 := by
    obtain ⟨v,eq⟩ := l q.property
    rw [←eq]
    change tri (h z) (f x) (g (transpose4 (pack (rev Z) v))) = 0
    rw [rep,trace_reverse,trace_cycle]
    exact vanish (rev Z) ((turn Z).symm z) v (transpose4 x)
  obtain ⟨D,-,size,bij⟩ := information U.subtype _ (all_detect U.injective_subtype)
  have len : Dᶜ.card = 17 := by rw [card_compl,Fintype.card_coe,size,dim]; omega
  have keep : Retained (surviving c Z S Dᶜ) ((readAt Dᶜ).comp f) := by
    apply retained r s sz _ len.ge
    intro i
    obtain ⟨v,e⟩ := bij.2 (fun j => if j = i then 1 else 0)
    exact ⟨v.val,fun j => congrFun e j,fun z x => ort z x v⟩
  obtain ⟨k,hk⟩ := solve_on g U.subtype D bij
  let g' := g - U.subtype.comp k
  apply no17 (b:=(readAt Dᶜ).comp g') _ (by rw [Fintype.card_coe,len]) d w ht keep
  intro z x v
  have p : tri (h z) (f x) (g' v) = tri (h z) (f x) (g v) := by
    have t := ort z x (k v)
    change tri (h z) (f x) (g v - (k v).val) = _
    unfold tri at *
    simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,t,sub_zero]
  rw [←rep,←p]
  let m := fun i => h z i * f x i * g' v i
  change ∑ i, m i = ∑ i : ↥(Dᶜ), m i.val
  rw [← sum_subtype Dᶜ (fun _ => Iff.rfl) m]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  have eq : g' v i = 0 := sub_eq_zero.mpr (hk v i (by simpa using hi))
  simp [m,eq]
end

-- Line23
/-! Every shortening of dimension at least four and width at most two needs 23 positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

theorem support23 (r : Strong a b c) (w : width (part a S) ≤ 2)
    (d : 4 ≤ finrank F (part a S)) : 23 ≤ S.card := by
  obtain ⟨T,t,le⟩ := trim (inside_fit a S)
  have eq : part a S = part a T := le_antisymm
    (in_short (show Fits a (part a S) T from fun x hx => on_actual t ⟨x,hx⟩)) (part_le a le)
  change IsSupport (a.domRestrict (part a S)) T at t
  rw [eq] at w d t
  apply le_trans _ (card_le_card le)
  by_contra! bad
  let L := part a T
  have f : Fits a L T := inside_fit _ _
  have n := r.n
  have lo := r.four f (.inl w) d
  have k := r.five25 f (.inl w)
  have u : width L = 2 := by
    by_contra ne
    change width L ≤ 2 at w
    have := (r.cycle.cycle.thin f (.inl (by omega))).2.2.2 d
    omega
  change 4 ≤ finrank F L at d
  have h : 3 ≤ height L := by
    by_contra! small
    have := r.cycle.cycle.no_square f w (by omega) d
    omega
  have dim : finrank F L = 4 := by omega
  obtain ⟨bb,cc⟩ := neighbour_caps r.exact f
  have b4 := r.cycle.four (off_fit b T) (.inr (by omega))
  have b5 := r.cycle.five25 (off_fit b T) (.inr (by omega))
  rw [card_compl] at b4 b5
  have bnd : T.card + finrank F (away b T) ≤ 25 := by omega
  have high : height L = 4 := by
    have q := r.next.five21 (off_fit c T) (by omega)
    have t' := q (size:=show Tᶜ.card ≤ 21 by rw [card_compl]; omega)
    change 3 ≤ finrank F (away c T) → 5 ≤ finrank F L at t'
    obtain ⟨m,price,z⟩ := flipped_rate (H:=L) (by omega) u (by omega)
    have cost := actual_cost r.exact price t
    have use := z.2.2.2.2.2.2.1 d h
    have := (Eighteen.area L).2
    change m + 32 ≤ T.card + (4 * width L + _) + (4 * height L + _) at cost
    omega
  have ss : IsSupport ((a.comp transpose4).domRestrict (rev L)) T := by
    intro i
    constructor
    · intro hi
      obtain ⟨x,hx⟩ := (t i).mp hi
      exact ⟨⟨_,rev_mem x.property⟩,hx⟩
    rintro ⟨⟨_,x,hx,rfl⟩,hy⟩
    exact (t i).mpr ⟨⟨x,hx⟩,hy⟩
  have y := charge18 r.back ss (by omega) ((dim_rev L).trans dim) high
    (by rwa [height,rev_rev]) (by omega)
  have fee := exact_charge_right r.back.exact.cycle.cycle (H:=rev L) (p:=T)
    (fun x m => on_actual ss ⟨x,m⟩)
  rw [flip_dim,height,rev_rev] at fee
  rw [rev_rev] at y
  omega
end

-- SixteenPlane
/-! A ruling plane on sixteen positions has neighbours of dimensions five and seven. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

structure Plane (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S : Finset I)
    : Prop extends Strong a b c where
  nonzero : u ≠ 0
  dim : finrank F P = 2
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  sixteen : S.card = 16

namespace Plane
variable (f : Plane a b c u P S)
include f

theorem along : Along a c u P S :=
  ruling_neighbours f.exact f.nonzero (show 0 < finrank F P by rw [f.dim]; decide) f.supp

theorem caps : finrank F (away a S) = 5 ∧ finrank F (away c S) = 7 ∧
    width (away a S) = 2 ∧ height (away c S) = 3 ∧
    finrank F (part b S) = 2 ∧ Sᶜ.card ≤ 26 := by
  have g := f.along
  have n := f.n
  have l := g.budget
  have sz := f.sixteen
  have w := g.small_width
  have dp := f.dim
  have s' := card_compl S
  have k := (block_table f.exact n).1 _ _ (off_fit a S) (.inl (show width (away a S) ≤ 2 by omega))
  have y := k.sixth
  have z : 7 ≤ finrank F (away c S) := by omega
  have h : height (away c S) = 3 := by
    by_contra bad
    have := g.large_height
    have := ((block_table f.exact n).2.2 _ _ (off_fit c S) (.inr (by omega))).sixth (by omega)
    omega
  have cap := (neighbour_caps f.exact.cycle.cycle (off_fit c S)).2
  have small := f.thin19 (off_fit b Sᶜ) (.inl (by omega))
  rw [compl_compl] at small
  have sub : ((ruling u).domRestrict P).range ≤ part b S := by
    apply in_away
    rw [compl_compl]
    rintro _ ⟨x,rfl⟩
    exact on_actual f.supp x
  have db := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (ruling_inj f.nonzero P),f.dim] at db
  have part2 : finrank F (part b S) = 2 := le_antisymm
    (show finrank F (away b Sᶜ) ≤ 2 by omega) db
  have less : finrank F (away c S) ≤ 7 := by
    by_contra! high
    obtain ⟨low,q,_,_⟩ := f.eight_high (off_fit c S) (by omega) high h.le
    omega
  have aw : width (away a S) = 2 := by
    have := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  exact ⟨by omega,by omega,aw,h,part2,by omega⟩

theorem five : finrank F (away a S) = 5 := f.caps.1
theorem seven_dim : finrank F (away c S) = 7 := f.caps.2.1
theorem two : width (away a S) = 2 := f.caps.2.2.1
theorem few : finrank F (part b S) = 2 := f.caps.2.2.2.2.1
theorem size : Sᶜ.card ≤ 26 := f.caps.2.2.2.2.2

end Plane
end

-- SixteenJoint
/-! Each nonzero projected message has weight at least four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

namespace Plane
variable (f : Plane a b c u P S)
include f

theorem minimum (m : x ∈ intoP P) (go : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0)
    (ne : J.Nonempty) : 4 ≤ J.card := by
  let j := Joint.single m go
  obtain ⟨w,h,la,lc⟩ := j.losses f.exact f.nonzero f.supp f.dim ne
  have n := f.n
  have y := f.five
  have x := f.seven_dim
  have g := f.sixteen
  have l := card_union_of_disjoint j.disjoint
  have z := card_compl (S ∪ J)
  have ac := f.five25 (off_fit a (S ∪ J)) (.inl w)
  have cc := f.cycle.cycle.five25 (off_fit c (S ∪ J)) (.inr h)
  have ab := ((block_table f.exact n).1 _ _ (off_fit a (S ∪ J)) (.inl w)).sixth
  have cb := ((block_table f.exact n).2.2 _ _ (off_fit c (S ∪ J)) (.inr h)).sixth
  have many := card_pos.mpr ne
  omega

end Plane

theorem Plane.packed (f : Plane a b c u P S) {H : Space} (sub : H ≤ away a S) (w : width H = 2) :
    (pack H).range = intoP P := by
  have q : P = orth H := by
    refine Submodule.eq_of_le_of_finrank_le (f.along.orthogonal.trans (orth_anti sub)) ?_
    have e := Costing.dims H
    rw [w] at e
    rw [f.dim]
    exact Nat.le_of_add_le_add_left (a:=2) e.le
  rw [q]
  rfl

namespace Plane
variable (f : Plane a b c u P S)
include f

theorem secure (T) (sub : T ⊆ Sᶜ) (size : 23 ≤ T.card)
    (x : M) (p : x ∈ (pack (away a S)).range) (y : x ∈ away b T) : x ∈ part b S := by
  rw [f.packed le_rfl f.two] at p
  apply away_iff.mpr
  intro i mi
  by_contra h
  let J := univ.filter fun j => j ∉ S ∧ b x j ≠ 0
  have go (i) : i ∈ J ↔ i ∉ S ∧ b x i ≠ 0 := by simp [J]
  have lo := f.minimum p go ⟨i,(go i).mpr ⟨mem_compl.mp mi,h⟩⟩
  have sub' : J ⊆ Sᶜ \ T := by
    intro j hj
    obtain ⟨a,b⟩ := (go j).mp hj
    exact mem_sdiff.mpr ⟨mem_compl.mpr a,fun z => b (away_iff.mp y j z)⟩
  have z := card_le_card sub'
  rw [card_sdiff_of_subset sub] at z
  have := f.size
  omega

end Plane
end

-- SixteenStart
/-! The message distance and the 23-position bound exclude a first gain of one. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

open FullFive TableProof.Board

theorem start_bound (r : Strong a b c) (w₂ : width (away a S) = 2)
    (d : finrank F (away a S) = 5)
    (secure : ∀ R ⊆ Sᶜ, 23 ≤ R.card → ∀ x ∈ (pack (away a S)).range,
      x ∈ away b R → x ∈ part b S) (p : T ⊆ Sᶜ) (l : Local a b c (away a S) T) :
    Change.LowerStep (Change.start (front a (away a S) T)) (echoes b (away a S) T) ∅ 2 := by
  intro e _ y my nz
  let H := away a S
  let W := Change.hit ∅ (e.f y)
  let U := T \ original a H T W
  have n : y ≠ 0 := fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl)
  have on : onSet W (e.f y) := fun i mi => of_not_not fun h =>
    mi (Change.has.mpr ⟨notMem_empty _,h⟩)
  obtain ⟨v,rfl⟩ := my
  have q : pack H v ∈ away b U := by
    apply away_iff.mpr
    intro i mi
    obtain ⟨a',b'⟩ := mem_sdiff.mp mi
    by_contra ne
    obtain ⟨k,z,t⟩ := e.left (((readAt T).comp (b.comp (pack H))) v) ⟨i,a'⟩ ne
    have mk : k ∈ W := of_not_not fun no => t (on _ no)
    exact b' (mem_image.mpr ⟨⟨i,a'⟩,mem_biUnion.mpr
      ⟨k,mk,mem_filter.mpr ⟨mem_univ _,fun u => (z u).symm⟩⟩,rfl⟩)
  have small : U.card ≤ 22 := by
    by_contra! big
    have u := secure U (sdiff_subset.trans p) big _ (LinearMap.mem_range_self _ v) q
    exact n (LinearMap.mem_ker.mp (off_le b p u))
  have w := (width_mono (part_le a (sdiff_subset.trans p : U ⊆ Sᶜ))).trans
    (show width (part a Sᶜ) ≤ 2 by rw [part,compl_compl]; exact w₂.le)
  have hi := support23 (S:=U) r w
  have v := Change.tail_size (front a H T) W
  have k : finrank F (Change.tail (front a H T) W) ≤ finrank F (part a U) :=
    Submodule.finrank_mono (in_short (l.tail_fit W))
  have u : Change.readRank (front a H T) W ≤ W.card := by
    have m := ((readAt W).comp (front a H T)).range.finrank_le
    rwa [finrank_pi,Fintype.card_coe] at m
  change finrank F H = 5 at d
  change 2 ≤ W.card
  omega
end

-- SixteenTop
/-! One flag excludes length 26 at both fifteen and sixteen. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

open FullFive TableProof.Board

theorem no26 (r : Strong a b c) (w : width (away a S) = 2)
    (d : finrank F (away a S) = 5) (few : finrank F (part b S) = 2)
    (secure : ∀ R ⊆ Sᶜ, 23 ≤ R.card → ∀ x ∈ (pack (away a S)).range,
      x ∈ away b R → x ∈ part b S)
    (p : T ⊆ Sᶜ) (s : IsSupport (a.domRestrict (away a S)) T) :
    27 ≤ T.card := by
  by_contra! short
  let H := away a S
  have g : Local a b c H T := ⟨r.exact,r.n,w,s⟩
  have lo := r.five25 g.fits (.inl w.le) d.ge
  have b' : finrank F (away b T) = 2 := by
    suffices away b T = part b S from this ▸ few
    exact le_antisymm (fun _ y => secure _ p (by omega) _ (packed_off r.exact g.fits y) y)
      (off_le b p)
  change finrank F H = 5 at d
  change width H = 2 at w
  have high : 3 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w.le); omega
  have cc : finrank F (away c T) ≤ 2 := by
    have m := (neighbour_caps r.exact g.fits).2
    have u := r.cycle.thin19 (off_fit c T) (.inl (by omega))
    rw [card_compl] at u
    have := r.n
    omega
  have small : finrank F (part a T) ≤ 5 := by
    have m := Submodule.finrank_mono (part_le a p)
    rw [part,part,compl_compl] at m
    exact m.trans d.le
  obtain ⟨k,cost,e⟩ := flipped_rate (H:=H) (by omega) w (by omega)
  have l := actual_cost r.exact cost g.actual
  have upper := e.2.2.2.2.2.2.2.1 d.ge
  have bigger := e.2.2.2.2.2.2.2.2.1 d.ge
  have := (Eighteen.area H).2
  have := (neighbour_caps r.exact g.fits).2
  have := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have len : T.card = 26 := by omega
  have := r.little_c g.fits high (by omega)
  have h4 : height H = 4 := by have := (Eighteen.area H).2; omega
  have c' := (neighbour_caps r.exact g.fits).2
  have z := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have q := g.run (t:=Local.high26) (Costing.weak cost (bigger h4.ge)) len
    (by rw [b']; rfl) (by change _ + 16 ≤ 16; omega)
    (by change _ ≤ 20+6+16+0; omega)
    (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ v => Bool.false_ne_true v)
  exact q.refined (start_bound r w d secure p g) Local.check_high

theorem Plane.impossible (f : Plane a b c u P S) : False := by
  obtain ⟨T,s,p⟩ := trim (off_fit a S)
  have := no26 f.toStrong f.two f.five f.few f.secure p s
  have := (card_le_card p).trans f.size
  omega

theorem no_sixteen (r : Strong a b c) (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) : S.card ≠ 16 :=
  fun eq => (Plane.mk r hu dp s eq).impossible
end

end Audit43.Binary.Eight.Early.Sixteen
end

-- SeventeenStart
/-! Raising the plane estimate from thirteen to seventeen in both orientations. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

variable {c : M →ₗ[F] (I → F)} {S : Finset I}

theorem Strong.lower17 (r : Strong a b c) (v : V) (hv : v ≠ 0) :
    Lower (b.comp (ruling v)) 2 17 := by
  intro P p Q q
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ Q := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (q x i f)
  apply le_trans _ (card_le_card sub)
  have lo := r.lower16 v hv P p S (on_actual s)
  by_contra! sm
  exact Sixteen.no_sixteen r hv p s (by omega)

end Audit43.Binary.Eight.Early.Edge
end
