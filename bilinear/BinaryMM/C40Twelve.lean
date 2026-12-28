import BinaryMM.C39TenCases

/-!
# 40. At least twelve positions and the first estimates at equality
-/

set_option autoImplicit false

-- TwelveReady
/-! A uniform bound of twelve for every ruling plane in a shortest formula of length at most 42. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

theorem Ready.plane12 (r : Ready a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 2 12 := r.twelve_of_eleven hu (r.plane11 u hu)

theorem Ready.planes12 (r : Ready a b c) : Twelve b := by
  intro u hu
  rw [← flip_row]
  exact ⟨r.plane12 u hu,r.reverse.plane12 u hu⟩

theorem Ready.base12 (r : Ready a b c) : Base a b c :=
  ⟨r,r.cycle.cycle.planes12,r.planes12,r.cycle.planes12⟩

theorem Ready.at_twelve (r : Ready a b c) (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (sz : S.card = 12) :
    TwelveCase a b c u P S := ⟨r.base12,hu,dp,s,sz⟩

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- CapSharp
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem confined (st : T ⊆ Sᶜ) (w : 2 ≤ width (part a T)) : away b T ≤ intoP P :=
  into_original f.exact f.dim f.along st w

theorem joint_cap (j : Joint b P S J) (d : J.card = 9) :
    finrank F (part a (S ∪ J)ᶜ) = 3 ∧ width (part a (S ∪ J)ᶜ) ≤ 1 := by
  have st : (S ∪ J)ᶜ ⊆ Sᶜ := compl_subset_compl.mpr subset_union_left
  have size : (S ∪ J)ᶜ.card = 21 := by
    rw [card_compl,card_union_of_disjoint j.disjoint]
    have l := f.thirty
    rw [card_compl] at l
    omega
  have ub : finrank F (part a (S ∪ J)ᶜ) ≤ 3 := by
    have := f.need22 st
    omega
  have zc := f.ten
  have za := f.six
  obtain ⟨_,hc,l,m⟩ := j.losses_of f.exact f.nz (on_actual f.supp) f.along.orthogonal
      f.dim (card_pos.mp (by omega))
  rw [part,compl_compl] at ub
  have lim := f.toReady.cycle.cycle.five (off_fit c (S ∪ J)) (.inr hc)
  have low : 4 ≤ finrank F (away c (S ∪ J)) := by omega
  have cap := f.toReady.edge_right (off_fit c (S ∪ J)) hc low size.le
  constructor
  · rw [part,compl_compl]; omega
  by_contra! bad
  have := f.scarce st (by omega) (f.confined st bad)
  omega

theorem need27 (sub : T ⊆ Sᶜ) (d : 5 ≤ finrank F (part a T)) : 27 ≤ T.card := by
  have := f.need26 sub d
  by_contra! bad
  exact FiveCase.impossible ⟨f,sub,by omega,d⟩

theorem high_distance (st : T ⊆ Sᶜ) (w : 2 ≤ width (part a T)) :
    Lower (project b (away b T) Sᶜ).range.subtype 1 10 := by
  intro U d W l
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun z => by rw [z,finrank_bot] at d; omega)
  obtain ⟨y,hy⟩ := x.property
  let J := univ.filter fun i => i ∉ S ∧ b y.val i ≠ 0
  have inc := f.confined st w y.property
  have j : Joint b P S J := Joint.single inc (fun i => by simp [J])
  have ne : J.Nonempty := by
    by_contra empty
    apply nx
    apply Subtype.ext
    rw [← hy]
    ext i
    exact of_not_not fun q => empty ⟨i.val,mem_filter.mpr
      ⟨mem_univ _,mem_compl.mp i.property,q⟩⟩
  have sub : J ⊆ W.image Subtype.val := by
    intro i m
    obtain ⟨_,hi,nz⟩ := mem_filter.mp m
    let z : ↥(Sᶜ) := ⟨i,mem_compl.mpr hi⟩
    refine mem_image.mpr ⟨z,?_,rfl⟩
    have v : onSet W x.val := l ⟨x,hx⟩
    rw [← hy] at v
    exact of_not_not fun q => nz (v z q)
  have := (card_le_card sub).trans card_image_le
  have := f.distance inc (fun i => by simp [J]) ne
  by_contra! bad
  have sub : T ⊆ (S ∪ J)ᶜ := by
    intro i h
    simp [J,mem_compl.mp (st h),away_iff.mp y.property i h]
  have := w.trans (width_mono (part_le a sub))
  have := (f.joint_cap j (by omega)).2
  omega

end TwelveCase
end

-- CapRanks
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}
namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem cost {d l : ℕ} (st : T ⊆ Sᶜ) (inc : H ≤ intoP P) (sub : H ≤ away b T)
    (low : Lower (project b H Sᶜ).range.subtype d l) (big : 2+d ≤ finrank F H) :
    T.card + l ≤ 30 := by
  have dim := project_balance b H Sᶜ
  have k := zero_messages_of f.exact f.nz (on_actual f.supp) f.three.ge
  have k : finrank F ↥(intoP P ⊓ away b Sᶜ) = 2 := by
    change finrank F ↥(intoP P ⊓ part b S) = 2
    rw [k,LinearMap.finrank_range_of_inj (ruling_inj f.nz P),f.dim]
  have zero := (Submodule.finrank_mono (inf_le_inf inc (le_refl (away b Sᶜ)))).trans k.le
  let L := (project b H Sᶜ).range
  have dl : d ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L dl
  let W := univ.filter fun i : ↥Sᶜ => i.val ∉ T
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : l ≤ W.card := by
    apply cut
    intro x i hi
    obtain ⟨y,hy⟩ := x.val.property
    change x.val.val i = 0
    rw [← hy]
    exact away_iff.mp (sub y.property) i.val (of_not_not fun q => hi
      (mem_filter.mpr ⟨mem_univ _,q⟩))
  have m : W.image Subtype.val ⊆ Sᶜ \ T := by
    intro i h0
    obtain ⟨x,m,rfl⟩ := mem_image.mp h0
    exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp m).2⟩
  have bound := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset st,f.thirty] at bound
  have := (card_le_card st).trans f.thirty.le
  omega

theorem sharp (st : T ⊆ Sᶜ) (w : 2 ≤ width (part a T)) :
    (3 ≤ finrank F (away b T) → T.card ≤ 20) ∧
    (4 ≤ finrank F (away b T) → T.card ≤ 15) ∧
    (5 ≤ finrank F (away b T) → T.card ≤ 12) ∧
    (6 ≤ finrank F (away b T) → T.card ≤ 10) ∧
    (7 ≤ finrank F (away b T) → T.card ≤ 9) ∧
    (8 ≤ finrank F (away b T) → T.card ≤ 8) := by
  let L := (project b (away b T) Sᶜ).range
  have inc := f.confined st w
  have one := f.high_distance st w
  have two : Lower L.subtype 2 15 := next_lower one (by intro m a b; change m ≤ 3*(m-10) at b; omega)
  have three : Lower L.subtype 3 18 := next_lower two (by intro m a b; change m ≤ 7*(m-15) at b; omega)
  have four : Lower L.subtype 4 20 := next_lower three (by intro m a b; change m ≤ 15*(m-18) at b; omega)
  have five : Lower L.subtype 5 21 := next_lower four (by intro m a b; change m ≤ 31*(m-20) at b; omega)
  have six : Lower L.subtype 6 22 := next_lower five (by intro m a b; change m ≤ 63*(m-21) at b; omega)
  exact ⟨fun y => by have := f.cost st inc le_rfl one y; omega,
    fun y => by have := f.cost st inc le_rfl two y; omega,
    fun y => by have := f.cost st inc le_rfl three y; omega,
    fun y => by have := f.cost st inc le_rfl four y; omega,
    fun y => by have := f.cost st inc le_rfl five y; omega,
    fun y => by have := f.cost st inc le_rfl six y; omega⟩

theorem need23 (sub : T ⊆ Sᶜ) (d : 4 ≤ finrank F (part a T)) : 23 ≤ T.card := by
  have := f.need22 sub d
  by_contra! bad
  obtain ⟨_,w,_⟩ := f.basis22 sub (by omega) d
  have := (f.basis23 sub (by omega) d).1
  have := (f.sharp sub w.ge).1
  omega

end TwelveCase
end

-- CapSquare
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem square (st : T ⊆ Sᶜ) (l : T.card = 15) (w : width (away c T) ≤ 3)
    (d : 9 ≤ finrank F (away c T)) : False := by
  have n := f.n
  have h : height (rev (away c T)) ≤ 3 := by rwa [height,rev_rev]
  have he := (Eighteen.area (away c T)).2
  have r := (rectangle (part a T)).trans (Nat.mul_le_mul_right _ (f.narrow st))
  change finrank F (away a Tᶜ) ≤ 2 * height (away a Tᶜ) at r
  have y := (neighbour_caps f.exact.cycle.cycle (off_fit c T)).1
  have z := card_compl T
  obtain ⟨U,s,p⟩ := trim (off_fit c T)
  have l' := supports27 f.exact.reverse.cycle n
    (by rwa [dim_rev] : 9 ≤ finrank F (rev (away c T))) h
    (fits_flip (show Fits c (away c T) U from fun _ m => on_actual s ⟨_,m⟩))
  have := eq_of_subset_of_card_le p (by omega)
  subst U
  have h3 : height (away c T) ≤ 3 := by
    by_contra! bad
    have pay := cost_rev (Weak.all_wide wide27 _ (by rwa [dim_rev])
      (by change height (away c T) = 4; omega) h)
    rw [dim_rev] at pay
    have := (containing_cost f.exact.cycle.cycle pay (off_fit c T)).1
    omega
  have t := (rectangle (away c T)).trans (Nat.mul_le_mul w h3)
  have m := (rectangle (away c T)).trans (Nat.mul_le_mul_right _ w)
  have wt := (neighbour_caps f.exact.cycle.cycle (off_fit c T)).2
  have ht : width (away b Tᶜ) ≤ 1 := by omega
  have k := (f.toReady.neighbours21 ht (off_fit b Tᶜ)).2
  rw [compl_compl] at k
  have q := actual_cost f.exact.cycle.cycle
    (Weak.all_seven SquareGrowth.sq22 _ (by omega) h3) s
  omega

end TwelveCase
end

-- CapColumn
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}
namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem two_spare (st : T ⊆ Sᶜ) (h : width (away c T) ≤ 3)
    {p : ℕ} (co : Cost (away c T) p) : p + T.card ≤ 40 := by
  have pay := (containing_cost f.exact.cycle.cycle co (off_fit c T)).1
  have x := (neighbour_caps f.exact.cycle.cycle (off_fit c T)).1
  have l := (rectangle (part a T)).trans (Nat.mul_le_mul_right _ (f.narrow st))
  change finrank F (away a Tᶜ) ≤ 2 * height (away a Tᶜ) at l
  rw [card_compl] at pay
  have := card_le_univ T
  have := f.n
  omega

theorem column (st : T ⊆ Sᶜ) (s : IsSupport (a.domRestrict H) T)
    (w : 2 ≤ width (part a T)) (d : 2 ≤ finrank F H) (h : height H ≤ 1) :
    18 ≤ T.card ∧ (T.card ≤ 19 → 3 ≤ finrank F (away b T)) := by
  have fit : Fits a H T := fun _ m => on_actual s ⟨_,m⟩
  have lo := ((block_table f.exact f.n).1 _ _ fit (.inr (by omega))).second d
  have lo : 12 ≤ T.card := by
    obtain ⟨L,sub,g⟩ := take_dim H d
    have h' := (height_mono sub).trans h
    change width (rev L) ≤ 1 at h'
    obtain ⟨v,nv,Q,q,r⟩ := row_rep (rev L) h' (by rw [dim_rev,g];decide)
    rw [dim_rev,g] at q
    exact (f.toBase.reverse.cycle.twelveB v nv).1 Q q T (fun x =>
      fits_flip fit _ ((rev_mono sub) (r x)))
  have hr : 1 ≤ height H := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
    omega
  have y := column_budget f.exact s h
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := f.sharp st w
  have tb := Submodule.finrank_mono (f.confined st w)
  rw [intoP_dim,f.dim] at tb
  have ht : height (rev (away c T)) ≤ 3 := by
    have := (neighbour_caps f.exact fit).2
    rw [height,rev_rev]
    omega
  have fit' := fits_flip (off_fit c T)
  have l := card_compl T
  have n := f.n
  have u8 := fun (k : 8 ≤ finrank F (away c T)) =>
    SquarePrice.eight26 f.exact.reverse.cycle n (by rwa [dim_rev] : 8 ≤ finrank F (rev (away c T))) ht fit'
  have high (k : 9 ≤ finrank F (away c T)) : (10 ≤ finrank F (away c T) → 18 + finrank F (away c T) + T.card ≤ 40) ∧ 27 ≤ Tᶜ.card := by
    refine ⟨?_,supports27 f.exact.reverse.cycle n (by rwa [dim_rev] : 9 ≤ finrank F (rev (away c T))) ht fit'⟩
    intro nz
    have w4 : width (rev (away c T)) = 4 := by
      have y := (rectangle _).trans (Nat.mul_le_mul_left _ ht)
      rw [dim_rev] at y
      have := (Eighteen.area (rev (away c T))).1
      omega
    have cost := cost_rev (Weak.all_wide wide27 _ (by rwa [dim_rev]) w4 ht)
    rw [dim_rev] at cost
    exact f.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
  have seven (k : 7 ≤ finrank F (away c T)) : 22 + T.card ≤ 40 := by
    have cost := cost_rev (Weak.all_seven SquareGrowth.sq22 _ (by rwa [dim_rev]) ht)
    rw [dim_rev] at cost
    have := f.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
    omega
  have twelve (k : 12 ≤ finrank F (away c T)) : 32 + T.card ≤ 40 := by
    have cost := cost_rev (BroadGrowth.broad32 _ (by rwa [dim_rev]) ht)
    exact f.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
  have max := (rectangle (rev (away c T))).trans (Nat.mul_le_mul (Eighteen.area _).1 ht)
  rw [dim_rev] at max
  obtain ⟨ten,nine⟩ := show (10 ≤ finrank F (away c T) → 18 + finrank F (away c T) + T.card ≤ 40) ∧
      (9 ≤ finrank F (away c T) → 27 ≤ Tᶜ.card) from ⟨fun d => (high (by omega)).1 d,fun d => (high d).2⟩
  have cut : T.card = 15 → finrank F (away c T) ≤ 8 := by
    intro eq
    by_contra! bad
    exact f.square st eq (by rw [height,rev_rev] at ht;exact ht) bad
  omega

end TwelveCase
end

-- CapHit
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks

variable {G : Space} {h : H →ₗ[F] (I → F)} {g : G →ₗ[F] (I → F)}

theorem witness (d : 5 ≤ finrank F H) (w : width H ≤ 2)
    (r : FormulaOn h a g) (i : Function.Injective g)
    {v : V} (hv : v ∉ orth H) :
    ∃ (x u : V) (X : H), x ≠ 0 ∧ mv X.val v = 0 ∧ mv X.val u = x ∧
      (∀ z, mv X.val z ∈ Submodule.span F {x}) ∧
      finrank F (evaluate G x).range < 2^(Fintype.card I - finrank F G) := by
  let K := Costing.slice H v
  have k : 0 < finrank F K := by
    have := Costing.slice_dim H v
    have := (Eighteen.area H).2
    unfold K
    omega
  obtain ⟨u,hu⟩ := Costing.active k
  have lt : width K < width H := Costing.slice_width hv
  have z : finrank F (Costing.slice K u) = 0 := by
    have b := Costing.slice_width hu
    have l := rectangle (Costing.slice K u)
    rw [show width (Costing.slice K u) = 0 by omega,zero_mul] at l
    exact Nat.eq_zero_of_le_zero l
  let R := (evaluate H v).range
  let S := (evaluate K u).range
  let U := R ⊓ S
  have sub : R ⊔ S ≤ images H := by
    apply sup_le
    · rintro _ ⟨x,rfl⟩
      exact annihilates x.property v
    rintro _ ⟨x,rfl⟩
    exact annihilates (Costing.slice_le H v x.property) u
  have pos : 0 < finrank F U := by
    have up := (Submodule.finrank_mono sub).trans (images_dim H)
    have a : finrank F R + finrank F K = finrank F H := Costing.slice_rank H v
    have b : finrank F S + finrank F (Costing.slice K u) = finrank F K := Costing.slice_rank K u
    have := Submodule.finrank_sup_add_finrank_inf_eq R S
    have := (Eighteen.area H).2
    unfold U
    omega
  have first (t : U) : ∃ y : H, mv y.val v = t.val := t.property.1
  have last (t : U) : ∃ x : K, mv x.val u = t.val := t.property.2
  choose y hy using first
  choose x hx using last
  let p : Pair H U := ⟨v,u,fun t => ⟨_,Costing.slice_le H v (x t).property⟩,y,
    fun t => (Costing.mem_slice.mp (x t).property).2,hx,hy⟩
  obtain ⟨t,mt,nt⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun f => by rw [f,finrank_bot] at pos;omega)
  let l : U := ⟨t,mt⟩
  refine ⟨t,u,p.x l,nt,p.kill l,p.hit l,?_,?_⟩
  · have line : lineOf (p.x l).val ≤ K :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (x l).property
    have sub : Submodule.span F {t} ≤ images (lineOf (p.x l).val) := by
      apply (Submodule.span_singleton_le_iff_mem _ _).mpr
      change l.val ∈ _
      rw [← p.hit l]
      exact annihilates (mem_line _) u
    have eq := Submodule.eq_of_le_of_finrank_le sub (by
      have dim := images_dim (lineOf (p.x l).val)
      rw [height_line] at dim
      have wd : rk (p.x l).val ≤ width K := width_mono line
      rw [finrank_span_singleton nt]
      exact dim.trans (wd.trans (by omega)))
    rw [eq]
    exact annihilates (mem_line _)
  have out := pair_bound p r i
  let j : A U →ₗ[F] V := LinearMap.proj l
  have le : (evaluate G t).range ≤ (readOn U G).range.map j := by
    rintro w ⟨s,rfl⟩
    exact ⟨_,LinearMap.mem_range_self _ s,rfl⟩
  exact (Submodule.finrank_mono le).trans_lt ((Submodule.finrank_map_le _ _).trans_lt out)

end Checks
end

-- CapDirection
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {G : Space} {h : H →ₗ[F] (I → F)} {g : G →ₗ[F] (I → F)}

theorem sum_bounds (G : Space) (x y : V)
    (nx : x ≠ 0) (ny : y ≠ 0) (n : x ≠ y) :
    finrank F G ≤ 8 + finrank F (evaluate G x).range + finrank F (evaluate G y).range := by
  let R := Costing.slice G x
  let Q := Costing.slice R y
  have cap : Submodule.span F {x} < orth Q := by
    refine lt_of_le_not_ge ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_orth.mpr ?_)) ?_
    · exact fun z m => (Costing.mem_slice.mp (Costing.slice_le R y m)).2
    intro rev
    have hy : y ∈ orth Q := mem_orth.mpr fun z m => (Costing.mem_slice.mp m).2
    exact (on_line (rev hy)).elim ny (Ne.symm n)
  have u := Submodule.finrank_lt_finrank_of_lt cap
  rw [finrank_span_singleton nx] at u
  have l : 1 < finrank F (orth Q) := u
  have q := dims Q
  have t := (rectangle Q).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have le : (evaluate R y).range ≤ (evaluate G y).range := by
    rintro w ⟨z,rfl⟩
    exact ⟨⟨_,Costing.slice_le _ _ z.property⟩,rfl⟩
  have := Submodule.finrank_mono le
  have a : finrank F (evaluate R y).range + finrank F Q = finrank F R := Costing.slice_rank R y
  have b : finrank F (evaluate G x).range + finrank F R = finrank F G := Costing.slice_rank G x
  omega

theorem direction (d : 5 ≤ finrank F H) (w : width H ≤ 2)
    (r : FormulaOn h a g) (i : Function.Injective g)
    (large : 8 + 2 * (2^(Fintype.card I - finrank F G) - 1) < finrank F G) :
    ∃ (K : Space) (x : V), x ≠ 0 ∧ K ≤ H ∧ 2 ≤ finrank F K ∧
      height K ≤ 1 ∧ (∀ z ∈ K, ∀ y, mv z y ∈ Submodule.span F {x}) ∧
      finrank F (evaluate G x).range < 2^(Fintype.card I - finrank F G) := by
  obtain ⟨v,hv⟩ := Costing.active (H:=H) (by omega)
  obtain ⟨x,u,X,nx,kill,hit,im,bx⟩ := witness d w r i hv
  have hu : u ∉ orth H := fun m => nx (hit.symm.trans (mem_orth.mp m _ X.property))
  obtain ⟨y,t,Y,ny,kill',hit',im',by'⟩ := witness d w r i hu
  have eq : x = y := by
    by_contra nm
    have := sum_bounds G x y nx ny nm
    omega
  rw [← eq] at hit' im'
  let K := lineOf X.val ⊔ lineOf Y.val
  have low : lineOf X.val < K := by
    apply lt_of_le_not_ge le_sup_left
    intro sub
    rcases on_line (sub (Submodule.mem_sup_right (mem_line _))) with q|q
    · exact nx (hit'.symm.trans (by rw [q];ext; simp [mv]))
    rw [q] at kill'
    exact nx (hit.symm.trans kill')
  have dir : ∀ z ∈ K, ∀ v, mv z v ∈ Submodule.span F {x} := by
    intro z m v
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp m
    have eq : mv (p+q) v = mv p v + mv q v := by ext; simp [mv,add_mul,sum_add_distrib]
    rw [eq]
    apply Submodule.add_mem
    · rcases on_line hp with rfl|rfl
      · rw [show mv 0 v = 0 by ext;simp [mv]]; exact Submodule.zero_mem _
      exact im _
    rcases on_line hq with rfl|rfl
    · rw [show mv 0 v = 0 by ext;simp [mv]]; exact Submodule.zero_mem _
    exact im' _
  refine ⟨K,x,nx,sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr X.property)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr Y.property),?_,
    (height_le dir).trans_eq (finrank_span_singleton nx),dir,bx⟩
  have := Submodule.finrank_lt_finrank_of_lt low
  have n : X.val ≠ 0 := fun z => nx (hit.symm.trans (by rw [z];ext;simp [mv]))
  rw [lineOf,finrank_span_singleton n] at this
  exact this

end Checks
end

-- CapQ
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {G : Space} {h : H →ₗ[F] (I → F)} {g : G →ₗ[F] (I → F)} {x₀ : V}

theorem q_pair (inj : Function.Injective g) (p : Fintype.card I ≤ finrank F G + 1)
    {i j : I} (a : Pi.single i (1:F) ∉ g.range) (b : Pi.single j (1:F) ∉ g.range) :
    Pi.single i (1:F) + Pi.single j (1:F) ∈ g.range := by
  let Q := (I → F) ⧸ g.range
  have q := g.range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj inj,finrank_pi] at q
  have size : finrank F Q ≤ 1 := by unfold Q;omega
  let u : Q := g.range.mkQ (Pi.single i 1)
  let v : Q := g.range.mkQ (Pi.single j 1)
  have nz : u ≠ 0 := fun t => a (by rw [← g.range.ker_mkQ]; exact LinearMap.mem_ker.mpr t)
  have nz' : v ≠ 0 := fun t => b (by rw [← g.range.ker_mkQ]; exact LinearMap.mem_ker.mpr t)
  have eq : Submodule.span F {u} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _)
      (size.trans_eq (finrank_span_singleton nz).symm))
  have m : v ∈ Submodule.span F {u} := by rw [eq];trivial
  rw [← g.range.ker_mkQ]
  apply LinearMap.mem_ker.mpr
  rw [map_add]
  change u + v = 0
  rw [(on_line m).resolve_left nz',twice]

theorem high_image (high : height H = 4) {y : M} {P : Submodule F V}
    (hit : ∀ z : H, ∀ v, mv y (mv z.val v) ∈ P) : ∀ v, mv y v ∈ P := by
  let f : V →ₗ[F] V := ⟨⟨mv y,by intro x z;ext;simp [mv,mul_add,sum_add_distrib]⟩,
    by intro s x;ext;simp [mv,mul_left_comm,mul_sum]⟩
  have l : height H ≤ finrank F (P.comap f) := height_le fun z m v => hit ⟨z,m⟩ v
  have eq := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (vdim.le.trans (high.ge.trans l)))
  intro v
  exact show v ∈ P.comap f from by rw [eq]; trivial

omit [Fintype I] in
theorem cross (d : 2 ≤ finrank F K) (p : K ≤ H)
    (dir : ∀ z ∈ K, ∀ y, mv z y ∈ Submodule.span F {x₀}) (h : H →ₗ[F] (I → F)) (i : I) :
    ∃ (z : H) (v : V), z.val ∈ K ∧ mv z.val v = x₀ ∧ h z i = 0 := by
  let a := ((LinearMap.proj i).comp h).comp (Submodule.inclusion p)
  have := scalar_cut a
  obtain ⟨z,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show a.ker ≠ ⊥ from fun f => by rw [f,finrank_bot] at this;omega)
  have q : ∃ v, mv z.val v ≠ 0 := by
    by_contra! bad
    apply n
    apply Subtype.ext
    ext j k
    have e := bad (unit k)
    rw [entry] at e
    exact congrFun e j
  obtain ⟨v,t⟩ := q
  exact ⟨⟨_,p z.property⟩,v,z.property,(on_line (dir _ z.property v)).resolve_left t,
    LinearMap.mem_ker.mp m⟩

end Checks
end

-- CapFlank
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {G : Space} {h : H →ₗ[F] (I → F)} {g : G →ₗ[F] (I → F)} {x₀ : V}

theorem unit_silent (p : K ≤ H) (d : 2 ≤ finrank F K)
    (dir : ∀ z ∈ K, ∀ y, mv z y ∈ Submodule.span F {x₀})
    (r : FormulaOn h a g) {j : I} (s : Pi.single j (1:F) ∈ g.range)
    (z : H) (m : z.val ∈ K) (v : V) : h z j • col a v j = 0 := by
  obtain ⟨y,e⟩ := s
  have eq (x : H) (u : V) : h x j • col a u j = mv y.val (mv x.val u) := by
    rw [← output r,e]; simp [Pi.single_apply,ite_smul]
  obtain ⟨x,u,_,l,t⟩ := cross d p dir h j
  have b := eq x u
  rw [t,zero_smul,l] at b
  rw [eq]
  rcases on_line (dir _ m v) with q|q
  · rw [q];ext;simp [mv]
  rwa [q,eq_comm]

theorem active_column (p : K ≤ H) (d : 2 ≤ finrank F K)
    (dir : ∀ z ∈ K, ∀ y, mv z y ∈ Submodule.span F {x₀})
    (r : FormulaOn h a g) (inj : Function.Injective g)
    (thin : Fintype.card I ≤ finrank F G + 1)
    (vis : finrank F G < Fintype.card I → ∃ y : G, mv y.val x₀ ≠ 0)
    {i : I} (z : H) (m : z.val ∈ K) (act : h z i ≠ 0)
    (v : V) : col a v i ∈ (evaluate G x₀).range := by
  have h1 : h z i = 1 := (binary_scalar _).resolve_left act
  by_cases unit : Pi.single i (1:F) ∈ g.range
  · have a0 := unit_silent p d dir r unit z m v
    rw [h1,one_smul] at a0
    exact a0.symm ▸ Submodule.zero_mem _
  obtain ⟨y,ny⟩ := vis (by
    by_contra! ge
    have eq := Submodule.eq_top_of_finrank_eq (le_antisymm g.range.finrank_le (by
      rw [LinearMap.finrank_range_of_inj inj,finrank_pi];exact ge))
    exact unit (by rw [eq];trivial))
  obtain ⟨x,u,mx,l,t⟩ := cross d p dir h i
  obtain ⟨j,n⟩ : ∃ j, h x j • col a u j ≠ 0 := by
    by_contra! bad
    apply ny
    rw [← l,← output r]
    simp [bad]
  have nj : Pi.single j (1:F) ∉ g.range := fun w => n (unit_silent p d dir r w x mx u)
  obtain ⟨w,b⟩ := q_pair inj thin unit nj
  have pay (z' : H) (m' : z'.val ∈ K) :
      h z' i • col a v i + h z' j • col a v j ∈ (evaluate G x₀).range := by
    have eq := output r z' w v
    rw [b] at eq
    simp only [Pi.add_apply,add_smul,sum_add_distrib] at eq
    simp [Pi.single_apply,ite_smul] at eq
    rw [eq]
    rcases on_line (dir _ m' v) with q|q
    · rw [q,show mv _ 0 = 0 by ext;simp [mv]]
      exact Submodule.zero_mem _
    rw [q]
    exact LinearMap.mem_range_self _ _
  have a1 := pay z m
  have a2 := pay x mx
  have hj : h x j = 1 := (binary_scalar _).resolve_left (by intro e;apply n; rw [e,zero_smul])
  rw [t,hj,zero_smul,zero_add,one_smul] at a2
  rw [h1,one_smul] at a1
  simpa using (evaluate G x₀).range.sub_mem a1 ((evaluate G x₀).range.smul_mem (h z j) a2)

end Checks
end

-- CapShade
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {G : Space} {h : H →ₗ[F] (I → F)} {g : G →ₗ[F] (I → F)} {x₀ : V}

def shade (h : H →ₗ[F] (I → F)) (K : Space) : Finset I :=
   univ.filter fun i => ∀ z : H, z.val ∈ K → h z i = 0

theorem shade_bound (high : height H = 4) (p : K ≤ H) (d : 2 ≤ finrank F K)
    (dir : ∀ z ∈ K, ∀ y, mv z y ∈ Submodule.span F {x₀})
    (r : FormulaOn h a g) (inj : Function.Injective g)
    (thin : Fintype.card I ≤ finrank F G + 1)
    (vis : finrank F G < Fintype.card I → ∃ y : G, mv y.val x₀ ≠ 0) :
    finrank F G ≤ (shade h K).card + 4 * finrank F (evaluate G x₀).range := by
  let T := shade h K
  let f := (readAt T).comp g
  let L := f.ker.map G.subtype
  have hgt : height L ≤ finrank F (evaluate G x₀).range := by
    apply height_le
    rintro _ ⟨y,m,rfl⟩
    apply high_image high
    intro z v
    change mv y.val _ ∈ _
    rw [← output r]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i ∈ T
    · have zero : g y i = 0 := congrFun (LinearMap.mem_ker.mp m) ⟨i,hi⟩
      rw [zero,zero_smul]
      exact Submodule.zero_mem _
    have q : ¬ ∀ z : H, z.val ∈ K → h z i = 0 :=
      fun u => hi (mem_filter.mpr ⟨mem_univ _,u⟩)
    obtain ⟨w,k,t⟩ := not_forall.mp q |>.imp fun _ e => not_imp.mp e
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (active_column p d dir r inj thin vis w k t v))
  have width := (rectangle L).trans (Nat.mul_le_mul (Eighteen.area _).1 hgt)
  unfold L at width
  rw [Submodule.finrank_map_subtype_eq] at width
  have m := f.range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at m
  have e := f.finrank_range_add_finrank_ker
  change finrank F G ≤ T.card + _
  omega

theorem shades (high : height H = 4) (d : 5 ≤ finrank F H) (w : width H ≤ 2)
    (r : FormulaOn h a g) (i : Function.Injective g)
    (strategy : (Fintype.card I ≤ finrank F G ∧ 9 ≤ finrank F G) ∨
      (Fintype.card I ≤ finrank F G + 1 ∧ 13 ≤ finrank F G)) :
    ∃ K : Space, K ≤ H ∧ 2 ≤ finrank F K ∧ height K ≤ 1 ∧ 9 ≤ (shade h K).card := by
  have bound : 2^(Fintype.card I - finrank F G) ≤ 2 := by
    exact Nat.pow_le_pow_right (by decide) (show Fintype.card I - finrank F G ≤ 1 by omega)
  have zero (l : Fintype.card I ≤ finrank F G) : 2^(Fintype.card I - finrank F G) = 1 := by
    rw [Nat.sub_eq_zero_of_le l,pow_zero]
  obtain ⟨K,x,nx,sub,n,k,dir,high'⟩ := direction d w r i (by
    rcases strategy with ⟨l,u⟩|⟨l,u⟩
    · have := zero l;omega
    omega)
  have vis : finrank F G < Fintype.card I → ∃ y : G, mv y.val x ≠ 0 := by
    intro l
    by_contra! bad
    have q := (rectangle G).trans (Nat.mul_le_mul_left _ (Eighteen.area G).2)
    have lt := Twenty.narrow (H:=G) nx (fun z m => bad ⟨z,m⟩)
    omega
  have s := shade_bound high sub n dir r i (by omega) vis
  refine ⟨K,sub,n,k,?_⟩
  rcases strategy with ⟨l,u⟩|⟨l,u⟩
  · have := zero l;omega
  omega

end Checks
end

-- CapShadow
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

open Checks

theorem cut_cap (sub : T ⊆ Sᶜ) (size : T.card = 27)
    (g : FullFive.Local a b c H T)
    (e : Change (front a H T)) (W : Finset T)
    (free : ∀ y ∈ echoes b H T, onSet Wᶜ (e.f y))
    (k : K ≤ H) (d : 2 ≤ finrank F K) (m : height K ≤ 1) :
    (shade ((readAt W).comp (front a H T)) K).card ≤ 8 := by
  let D := shade ((readAt W).comp (front a H T)) K
  let Y := (D.image Subtype.val).image Subtype.val
  have sy : Y ⊆ T := by
    intro y m
    obtain ⟨v,_,rfl⟩ := mem_image.mp m
    exact v.property
  have fy : Fits a K (T \ Y) := by
    intro x hx i hi
    by_cases s : i ∈ T
    · have mi : i ∈ Y := of_not_not fun ni => hi (mem_sdiff.mpr ⟨s,ni⟩)
      obtain ⟨t,n,rfl⟩ := mem_image.mp mi
      obtain ⟨v,r,rfl⟩ := mem_image.mp n
      exact (mem_filter.mp r).2 ⟨x,k hx⟩ hx
    exact g.fits _ (k hx) _ s
  have y : Y.card = D.card := by
    simp only [Y,card_image_of_injective _ Subtype.val_injective]
  obtain ⟨A,u,s⟩ := trim fy
  have fa : Fits a K A := fun z mz => on_actual u ⟨_,mz⟩
  have sa : A ⊆ Sᶜ := (s.trans sdiff_subset).trans sub
  have w : 2 ≤ width (part a A) := by
    have := (rectangle K).trans (Nat.mul_le_mul_left _ m)
    exact le_trans (by omega) (width_mono (in_short fa))
  obtain ⟨l,n⟩ := f.column sa u w d m
  by_contra! small
  change 8 < D.card at small
  have b1 := card_le_card s
  rw [card_sdiff_of_subset sy] at b1
  have eq := eq_of_subset_of_card_le s (by rw [card_sdiff_of_subset sy];omega)
  subst A
  have eq : away b (T \ Y) ≤ away b T := by
    intro x hx
    have inc : H ≤ away a S := by
      have sub' := in_short g.fits
      exact sub'.trans ((part_le a sub).trans (by rw [part,compl_compl]))
    have z := f.confined sa w hx
    rw [← f.packed inc g.width] at z
    obtain ⟨v,rfl⟩ := z
    let t := readAt T (b (pack H v))
    have mem : t ∈ echoes b H T := ⟨v,rfl⟩
    have z' : e.f t = 0 := by
      ext i
      by_cases h : i.val ∈ Y
      · obtain ⟨j,r,hj⟩ := mem_image.mp h
        have e' : j = i := Subtype.ext hj
        subst j
        obtain ⟨q,_,rfl⟩ := mem_image.mp r
        exact free t mem _ (fun ns => mem_compl.mp ns q.property)
      apply vanishing_group e i _ i (fun _ => rfl)
      intro j same
      apply away_iff.mp hx j.val
      refine mem_sdiff.mpr ⟨j.property,?_⟩
      intro yes
      obtain ⟨o,p,v⟩ := mem_image.mp yes
      have l : o = j := Subtype.ext v
      subst o
      obtain ⟨o,m',rfl⟩ := mem_image.mp p
      obtain ⟨z,nz⟩ := (u _).mp (mem_sdiff.mpr ⟨i.property,h⟩)
      exact nz ((same ⟨z.val,k z.property⟩).trans
        ((mem_filter.mp m').2 ⟨z.val,k z.property⟩ z.property))
    have z : t = 0 := e.f.injective (z'.trans (map_zero e.f).symm)
    exact away_iff.mpr fun j m => congrFun z ⟨j,m⟩
  have p := Submodule.finrank_mono eq
  have lo := n (by omega)
  have q : 2 ≤ width (part a T) := w.trans (width_mono (part_le a sdiff_subset))
  have := (f.sharp sub q).1
  omega

end TwelveCase
end

-- CapGuard
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

open Checks

theorem end_cut (sub : T ⊆ Sᶜ) (size : T.card = 27)
    (g : FullFive.Local a b c H T) (tall : height H = 4) (d : 5 ≤ finrank F H)
    (e : Change (front a H T)) (D : Finset T)
    (free : ∀ y ∈ echoes b H T, onSet D (e.f y))
    (bad : (D.card ≤ 18 ∧ 11 ≤ e.spent ((readAt T).comp c) D) ∨
      (D.card ≤ 13 ∧ 10 ≤ e.spent ((readAt T).comp c) D)) : False := by
  let B := e.back ((readAt T).comp c)
  let G := away B D
  have zero : finrank F (away c T) = 0 := by
    have := (neighbour_caps f.exact g.fits).2
    have := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have i : Function.Injective B := by
    have k : ((readAt T).comp c).ker = ⊥ := Submodule.finrank_eq_zero.mp zero
    exact e.g.injective.comp (LinearMap.ker_eq_bot.mp k)
  have r : Formula H (front a H T) (e.f.toLinearMap.comp ((readAt T).comp b)) B :=
    fun z x y => (g.form z x y).trans (e.keep z (readAt T (b x)) (readAt T (c y))).symm
  have sz : finrank F G + D.card = 16 + e.spent ((readAt T).comp c) D := away_rank e D
  have off : Fits B G Dᶜ := fun _ m j nj => away_iff.mp m j (by simpa using nj)
  have j : Function.Injective (project B G Dᶜ) := by
    intro x y eq
    apply Subtype.ext
    apply i
    ext k
    by_cases t : k ∈ Dᶜ
    · exact congrFun eq ⟨k,t⟩
    rw [off _ x.property _ t,off _ y.property _ t]
  obtain ⟨K,sub',u,h,l⟩ := shades tall d g.width.le (on_support r off) j (by
    rw [Fintype.card_coe,card_compl,Fintype.card_coe]
    omega)
  have := f.cut_cap sub size g e Dᶜ (by rw [compl_compl];exact free) sub' u h
  omega

end TwelveCase
end

-- CapFive
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}
structure Dawn (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I)
    : Prop where
  env : TwelveCase a b c u P S
  sub : T ⊆ Sᶜ
  size : T.card = 27
  dim : 5 ≤ finrank F (part a T)

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem five : finrank F (part a T) = 5 := by
  have := g.env.need29 g.sub
  have := g.dim
  have := g.size
  omega

theorem support : IsSupport (a.domRestrict (part a T)) T := by
  obtain ⟨U,s,p⟩ := trim (inside_fit a T)
  have eq : part a T = part a U := le_antisymm
    (in_short (show Fits a (part a T) U from fun _ m => on_actual s ⟨_,m⟩)) (part_le a p)
  have n := g.dim
  rw [eq] at n
  have := eq_of_subset_of_card_le p (g.size.le.trans (g.env.need27 (p.trans g.sub) n))
  subst U
  exact s

theorem two : width (part a T) = 2 := by
  have := g.dim
  have := (rectangle (part a T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := g.env.narrow g.sub
  omega

theorem board : FullFive.Local a b c (part a T) T :=
  ⟨g.env.exact,g.env.n,g.two,g.support⟩

theorem axes : (pack (part a T)).range = intoP P := by
  refine g.env.packed ?_ g.two
  exact (part_le a g.sub).trans (by rw [part,compl_compl])

theorem cls_dim (i : T) : 4 ≤ finrank F (part a (T \ cls a T i)) := by
  have t := Change.tail_size (front a (part a T) T) {i}
  have q := Submodule.finrank_mono (in_short (g.board.tail_fit {i}))
  have v := ((readAt {i}).comp (front a (part a T) T)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_singleton] at v
  rw [cls_eq]
  unfold Change.readRank at t
  have := g.five
  unfold part at *
  omega

theorem cls_four (i : T) : (cls a T i).card ≤ 4 := by
  have t := g.env.need23 (sdiff_subset.trans g.sub) (g.cls_dim i)
  rw [card_sdiff_of_subset (cls_sub _ _ _)] at t
  have := g.size
  omega

theorem missing : (Sᶜ \ T).card = 3 := by
  rw [card_sdiff_of_subset g.sub,g.env.thirty,g.size]

theorem minimum {y : M} (m : y ∈ intoP P)
    (nz : ∃ j ∈ T, b y j ≠ 0) (cover : ∀ j ∈ T, b y j ≠ 0 → j ∈ U) :
    6 ≤ U.card := by
  let J := Sᶜ.filter fun j => b y j ≠ 0
  have jt : Joint b P S J := Joint.single m (by simp [J])
  obtain ⟨i,p,v⟩ := nz
  have d := g.env.distance m (J:=J) (by simp [J]) ⟨i,mem_filter.mpr ⟨g.sub p,v⟩⟩
  have sub : J ⊆ U ∪ (Sᶜ \ T) := by
    intro j r
    obtain ⟨q,y⟩ := mem_filter.mp r
    by_cases t : j ∈ T
    · exact mem_union_left _ (cover _ t y)
    exact mem_union_right _ (mem_sdiff.mpr ⟨q,t⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := g.missing
  omega
theorem cost : finrank F (away b T) = 2 ∧
    ((height (part a T) = 4 ∧ finrank F (away c T) = 0 ∧ Cost (part a T) 20) ∨
     (height (part a T) = 3 ∧ finrank F (away c T) = 1 ∧ Cost (part a T) 18)) := by
  have w := g.two
  have n := g.env.n
  have t := g.size
  have d := g.five
  have h := (rectangle (part a T)).trans (Nat.mul_le_mul_right _ w.le)
  have b' := g.env.secure g.sub (by omega) g.two
  have y := (neighbour_caps g.env.exact g.board.fits).2
  have k := g.env.toBase.cycle.large22 (H:=away c T) (by omega) (off_fit c T)
  have dt : finrank F (away a Tᶜ) = 5 := d
  rw [card_compl] at k
  obtain ⟨p,m,z⟩ := flipped_rate (H:=part a T) (by omega) w (by omega)
  have lo := z.2.2.2.2.2.2.2.1 d.ge
  have hi := z.2.2.2.2.2.2.2.2.1 d.ge
  have := actual_cost g.env.exact m g.support
  have := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := (Eighteen.area (part a T)).2
  have h2 : 2 ≤ finrank F (away b T) := by
    have aux : intoP P ⊓ part b S ≤ away b T := inf_le_right.trans (off_le _ g.sub)
    have := Submodule.finrank_mono aux
    rwa [zero_messages_of g.env.exact g.env.nz (on_actual g.env.supp) g.env.three.ge,
      LinearMap.finrank_range_of_inj (ruling_inj g.env.nz P),g.env.dim] at this
  refine ⟨by omega,?_⟩
  by_cases h4 : height (part a T) = 4
  · exact .inl ⟨h4,by omega,weak m (by omega)⟩
  exact .inr ⟨by omega,by omega,weak m (by omega)⟩
end Dawn
end

-- CapClear
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

def Bare (h : H →ₗ[F] (I → F)) (D : Submodule F (I → F)) : Prop :=
    ∀ (e : Change h) (i : I) (d : I → F), d ∈ D →
      (∀ j, e.f d j ≠ 0 → Same h i j) → d = 0

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem bare : Bare (front a (part a T) T) (echoes b (part a T) T) := by
  intro e i d m p
  obtain ⟨w,rfl⟩ := m
  by_contra bad
  have y : pack (part a T) w ∈ intoP P := by
    rw [← g.axes]
    exact LinearMap.mem_range_self _ _
  obtain ⟨j,hj⟩ := Function.ne_iff.mp bad
  have l := g.minimum (U:=cls a T i) y ⟨j.val,j.property,hj⟩ (by
    intro k mk nz
    obtain ⟨o,s,n⟩ := e.left (readAt T (b (pack (part a T) w))) ⟨k,mk⟩ nz
    exact mem_image.mpr ⟨⟨k,mk⟩,mem_filter.mpr ⟨mem_univ _,fun x =>
      (p _ n x).trans (s x).symm⟩,rfl⟩)
  have := g.cls_four i
  omega

end Dawn

namespace Clear
open Change
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e : Change h}
    {d : I → F} {i j : I}

theorem first (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (clear : Bare h D) (all : TableProof.rules h c ≤ D) : LowerStep e D ∅ 3 := by
  intro e _ d m n
  let U := hit ∅ (e.f d)
  obtain ⟨i,mi⟩ := card_pos.mp (grows.mpr n)
  have x : ∀ j, mark h j ≠ 0 := by
    intro j eq
    obtain ⟨z,hz⟩ := act j
    exact hz (DFunLike.congr_fun eq z)
  have b : 2 ≤ readRank h U := by
    by_contra! bad
    have eq := clear e i d m (by
      intro j t z
      exact DFunLike.congr_fun (one_mark h x (by omega : readRank h U ≤ 1) mi
        (has.mpr ⟨notMem_empty _,t⟩)) z)
    apply n
    simp [eq,onSet]
  have cost := patch ort e m ∅
  dsimp only at cost
  rw [empty_union] at cost
  have r := e.budget c U
  suffices l : 0 < readRank (e.back c) U by unfold U at *; omega
  by_contra! bad
  have eq : mark (e.back c) i = 0 := by
    have mem : mark (e.back c) i ∈ marks (e.back c) U := marked mi
    rw [Submodule.finrank_eq_zero.mp
      ((marks_rank _ _).trans (Nat.eq_zero_of_le_zero bad))] at mem
    exact mem
  let t : I → F := fun j => if j = i then 1 else 0
  let y := e.f.symm t
  have z : e.f y = t := e.f.apply_symm_apply _
  have mem : y ∈ D := by
    apply all
    intro v q
    have p : e.back c q i = 0 := DFunLike.congr_fun eq q
    rw [← e.keep,z]
    change tri (h v) t (e.back c q) = 0
    simp [tri,t,p]
  have l := clear e i y mem (by
    rw [z]
    intro j m
    have : j = i := by by_contra bad;simp [t,bad] at m
    rw [this]
    exact fun _ => rfl)
  rw [l,map_zero] at z
  simpa [t] using congrFun z i
end Clear
end

-- CapThird
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Clear
open Change
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e : Change h}
    {d : I → F} {i j : I}

theorem bound (clear : Bare h D) (all : TableProof.rules h c ≤ D)
    (e : Change h) (d : I → F) (m : ∀ z y, tri (h z) d (e.back c y) = 0)
    (i : I) (loc : ∀ j, d j ≠ 0 → Same h i j) :
    d = 0 := by
  let r := e.f.symm d
  have eq : e.f r = d := e.f.apply_symm_apply _
  have mem : r ∈ D := by
    apply all
    intro z y
    rw [← e.keep,eq]
    exact m z y
  have m := clear e i _ mem (by rw [eq];exact loc)
  rw [← eq,m,map_zero]

theorem three (clear : Bare h D) (all : TableProof.rules h c ≤ D)
    (sep : Separate h (e.back c)) (small : readRank (e.back c) S ≤ 2)
    (i j k : I) (a : i ∈ S) (b : j ∈ S) (m : k ∈ S)
    (s : Same h i j) (t : Same h i k) (x : i ≠ j) (y : i ≠ k) : j = k := by
  by_contra n
  have p := three_forms (c:=e.back c) (marked a) (marked b) (sep.live i)
    (sep.live j) (fun q => x (sep.unique _ _ s q)) small m (sep.live k)
  rcases p with v|v|v
  · exact y (sep.unique _ _ t v.symm)
  · exact n (sep.unique _ _ (fun z => (s z).symm.trans (t z)) v.symm)
  let d : I → F := fun l => (if l = i then 1 else 0) + (if l = j then 1 else 0) +
    (if l = k then 1 else 0)
  have z : d = 0 := by
    apply bound clear all e d _ i
    · intro o mo
      by_cases s1 : o = i
      · exact s1 ▸ fun _ => rfl
      by_cases s2 : o = j
      · rwa [s2]
      by_cases s3 : o = k
      · rwa [s3]
      simp [d,s1,s2,s3] at mo
    intro q r
    have mk : e.back c r k = e.back c r i + e.back c r j := DFunLike.congr_fun v r
    simp [tri,d,mul_add,add_mul,sum_add_distrib,← s q,← t q,mk,twice]
  simpa [d,x,y] using congrFun z i

end Clear
end

-- CapEleven
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}
namespace Clear
open Change
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e : Change h}
    {s t : Finset I} {i j : I}
omit [Fintype I] in
theorem rest_fresh {B : Finset I} {y z : M} (sep : Separate h c) (cap : ∀ i j k, i ∈ s → j ∈ s → k ∈ s → Same h i j → Same h i k → i ≠ j → i ≠ k → j = k) (incl : t ⊆ s)
    (keep : ∀ i ∈ B, ∃ j ∈ t, Same h i j)
    (byy : ∀ i ∈ s, c y i = 1 ↔ i ∈ B)
    (bzz : ∀ i ∈ s, i ∉ B → c z i = 1)
    (both : ∀ i ∈ s, ∀ j ∈ s, c y i = c y j → c z i = c z j → mark c i = mark c j) :
    Fresh h (s \ t) := by
  intro i j mi mj eq
  obtain ⟨si,ni⟩ := mem_sdiff.mp mi
  obtain ⟨sj,nj⟩ := mem_sdiff.mp mj
  by_contra ne
  by_cases a : i ∈ B
  · obtain ⟨k,m,p⟩ := keep _ a
    exact nj ((cap _ _ _ si sj (incl m) eq p ne (fun n => ni (n ▸ m))).symm ▸ m)
  by_cases b : j ∈ B
  · obtain ⟨k,m,p⟩ := keep _ b
    exact ni ((cap _ _ _ sj si (incl m) (fun x => (eq x).symm) p (Ne.symm ne) (fun n => nj (n ▸ m))).symm ▸ m)
  exact ne (sep.unique i j eq (both i si j sj
    (((binary_scalar _).resolve_right (mt (byy i si).mp a)).trans
      ((binary_scalar _).resolve_right (mt (byy j sj).mp b)).symm)
    ((bzz _ si a).trans (bzz _ sj b).symm)))

theorem yields (a : Picked e D s)
    (act : Active h)
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    {B : Finset I} {y : M} (sub : B ⊆ s) (n : B.Nonempty)
    (eval : ∀ i ∈ s, e.back c y i = 1 ↔ i ∈ B) :
    ∃ i ∈ B, ∃ j ∈ B, ¬ Same h i j := by
  by_contra! same
  obtain ⟨i,mi⟩ := n
  obtain ⟨d,md,unit⟩ := a i (fun k => if k=i then 1 else 0)
  obtain ⟨x,nx⟩ := act i
  let g (k : I) := h x k * e.f d k * e.back c y k
  have total : ∑ k, g k = 0 := (e.keep _ _ _).trans (ort x ⟨d,(inside_iff.mp md).1⟩ y)
  rw [Finset.sum_eq_single_of_mem i (mem_univ _)] at total
  · simp [g,(binary_scalar _).resolve_left nx,
      (eval _ (sub mi)).mpr mi,unit _ (sub mi) (fun _ => rfl)] at total
  intro k _ ne
  by_cases m : k ∈ s
  · by_cases v : k ∈ B
    · simp [g,unit k m (same i mi k v),ne]
    simp [g,(binary_scalar _).resolve_right (mt (eval k m).mp v)]
  simp [g,(inside_iff.mp md).2 _ m]

theorem eleven_spent (act : Active h) (sep : Separate h (e.back c))
    (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (sz : s.card = 11) (rk : finrank F (e.inside D s) = 6)
    (clear : Bare h D) (all : TableProof.rules h c ≤ D) (reach : Picked e D s)
    (bound : 2 * e.spent c s ≤ 18) :
    e.spent c s ≤ 8 := by
  by_contra! high
  have t := e.budget c s
  have r : readRank (e.back c) s = 2 := by omega
  obtain ⟨B,y,z,sub,n,small,byy,bzz,both⟩ := color_split sep.live sz r
  obtain ⟨R,incl,one,keep⟩ := reps h B
  have g := yields reach act ort sub n byy
  have k : 2 ≤ R.card := by
    obtain ⟨i,mi,j,mj,ne⟩ := g
    obtain ⟨a,ma,p⟩ := keep i mi
    obtain ⟨b,mb,q⟩ := keep j mj
    by_contra! x
    have e := card_le_one.mp (show R.card ≤ 1 by omega) a ma b mb
    subst b
    exact ne fun u => (p u).trans (q u).symm
  have fresh := rest_fresh sep (three clear all sep r.le) (incl.trans sub) keep byy bzz both
  have x := rest_bound sep sub incl keep byy bzz both
  have p := mixed_size e s ort y z
  have a := fresh.count act
  have b := one.count act
  have size := card_sdiff_of_subset (incl.trans sub)
  have lim := card_le_card incl
  have hr : 2 ≤ readRank h R := by
    by_contra! lo
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show readRank h R ≤ 1 by omega)
    omega
  have hs : 3 ≤ readRank h (s \ R) := by
    by_contra! lo
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show readRank h (s \ R) ≤ 2 by omega)
    omega
  rw [show readRank h R = 2 by omega] at b
  rw [show readRank h (s \ R) = 3 by omega] at a
  omega
end Clear
end

-- CapTest
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Clear
open Change
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e : Change h}
    {d : I → F} {i j : I}

def test : Test := ⟨27,6,16,1,fun _ _ => 0, fun q r =>
    decide (q ≤ 18 ∧ 11 ≤ r ∨ q ≤ 13 ∧ 10 ≤ r)⟩
def guard : Test.Guard := fun k q r _ _ =>
  decide (k = 1 ∧ q = 8 ∧ 7 ≤ r ∨ k = 0 ∧ q = 11 ∧ 9 ≤ r)

set_option maxHeartbeats 2200000 in
theorem valid : test.late guard 6 0 0 0 0 3 0 = true := by decide +kernel

theorem end_run (f : Run test h c D) (clear : Bare h D) (all : TableProof.rules h c ≤ D) :
    False := by
  have m (g : Change h) := first (e:=g) f.act f.ort clear all
  have sharp : ∀ (e : Change h), Separate h (e.back c) := by
    intro e
    apply separated
    intro T n
    by_contra! high
    obtain ⟨y,r,s⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show e.inside (TableProof.rules h c) T ≠ ⊥ from fun g => by rw [g,finrank_bot] at high; contradiction)
    have l := m e e (Fix.refl _ _) y (all (inside_iff.mp r).1) (by
      intro g
      exact s (e.f.injective (by rw [map_zero]; exact funext fun i => g _ (notMem_empty _))))
    have a : hit ∅ (e.f y) ⊆ T := by
      intro i mi
      exact of_not_not fun h => (has.mp mi).2 ((inside_iff.mp r).2 i h)
    have := card_le_card a
    omega
  have t : Lamp.Blocked test h c D guard := by
    intro e S k r u p n pay re bad
    change finrank F _ + k = 6 at n
    rcases of_decide_eq_true bad with ⟨rfl,sz,hi⟩|⟨rfl,sz,hi⟩
    · have := eight_spent f.act (sharp e) f.ort sz (by omega);omega
    have lim := f.bound e S
    change _ ≤ _ + 1 at lim
    have := eleven_spent f.act (sharp e) f.ort sz (by omega) clear all re (by omega)
    omega
  apply Lamp.walk f t 6 (Change.start h) ∅ 0 0 0 3 0 _ (Nat.zero_le _)
    (fun m => by omega) (fun _ _ _ _ _ => Nat.zero_le _) (m _)
    (fun _ _ => ⟨0,Submodule.zero_mem _,fun _ m => (notMem_empty _ m).elim⟩)
    (by rw [card_empty]; exact valid)
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x q
    exact show x = 0 from funext fun i => (inside_iff.mp q).2 i (notMem_empty _)
  rw [bot,finrank_bot,zero_add,f.rk]
  rfl

end Clear
end

-- CapGate
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem fees {k : ℕ} (p : Cost (part a T) k) :
    k + finrank F (TableProof.rules (front a (part a T) T) ((readAt T).comp c)) + 16 ≤
      T.card + finrank F (away c T) + 4*height (part a T) := by
  let L := TableProof.rules (front a (part a T) T) ((readAt T).comp c)
  let m := transpose4.comp (pack (rev (part a T)))
  have miss (z : part a T) (x y) : trABC x (m y) z.val = 0 := by
    rw [trace_reverse,trace_cycle]
    exact vanish (rev (part a T)) ((turn _).symm z) y (transpose4 x)
  have t := cost_on g.board.form p g.board.act L.subtype
    (fun z d y => d.property z y) m miss
  rw [Submodule.range_subtype,Fintype.card_coe] at t
  have eq := exact_charge_right g.env.exact g.board.fits
  change finrank F (away c T) + finrank F (((readAt T).comp c).comp m).range +
    4*height (part a T) = 16 at eq
  unfold L at t
  omega

theorem echo : echoes b (part a T) T ≤
    TableProof.rules (front a (part a T) T) ((readAt T).comp c) :=
  fun d m z y => g.board.ort z ⟨d,m⟩ y

theorem low_pay (tall : height (part a T) = 3) (cc : finrank F (away c T) = 1)
    (e : Change (front a (part a T) T)) (D : Finset T)
    (pay : 12 ≤ e.spent ((readAt T).comp c) D) : 19 ≤ D.card := by
  let B := e.back ((readAt T).comp c)
  let K := away B D
  have eq : B.ker = away c T := by
    ext x
    change e.g (readAt T (c x)) = 0 ↔ readAt T (c x) = 0
    exact map_eq_zero_iff e.g e.g.injective
  obtain ⟨L,cl⟩ := B.ker.exists_isCompl
  let G := K ⊓ L
  have rk := Submodule.finrank_add_eq_of_isCompl cl
  rw [Weak.matrix_dim,eq] at rk
  have l := Submodule.finrank_sup_add_finrank_inf_eq K L
  have b' := Submodule.finrank_le (K ⊔ L)
  rw [Weak.matrix_dim] at b'
  have sz : finrank F K + D.card = 16 + e.spent ((readAt T).comp c) D := away_rank e D
  have r : Formula (part a T) (front a (part a T) T) (e.f.toLinearMap.comp ((readAt T).comp b)) B :=
    fun z x y => (g.board.form z x y).trans (e.keep z (readAt T (b x)) (readAt T (c y))).symm
  have off : Fits B G Dᶜ := fun _ m j nj => away_iff.mp m.1 j (by simpa using nj)
  have j : Function.Injective (project B G Dᶜ) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x m
    have z : x.val ∈ B.ker := by
      apply LinearMap.mem_ker.mpr
      ext i
      by_cases p : i ∈ Dᶜ
      · exact congrFun (LinearMap.mem_ker.mp m) ⟨i,p⟩
      exact off _ x.property i p
    exact show x = 0 from Subtype.ext (Submodule.disjoint_def.mp cl.disjoint _ z x.property.2)
  have l' := Checks.redundancy g.five.ge g.two.le (Checks.on_support r off) j
  rw [g.five,tall,Fintype.card_coe,card_compl,Fintype.card_coe,g.size] at l'
  have zero : 27 - D.card - finrank F G = 0 := by unfold G;omega
  rw [zero,pow_zero] at l'
  unfold G at l'
  omega

end Dawn
end

-- CapSeven
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

def dawn_test : Test := ⟨27,6,15,0,fun _ _ => 0, fun q r => decide (q ≤ 18 ∧ 12 ≤ r)⟩

theorem dawn_valid : dawn_test.run 6 0 0 0 0 3 0 = true := by decide +kernel

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem visible : height (part a T) = 4 ∧ finrank F (away c T) = 0 ∧
    Cost (part a T) 20 ∧
    finrank F (TableProof.rules (front a (part a T) T) ((readAt T).comp c)) = 7 := by
  obtain ⟨cb,h⟩ := g.cost
  have n := g.size
  have m := g.board.dim
  rcases h with ⟨high,zero,price⟩|⟨low,one,price⟩
  · have cap := g.fees price
    refine ⟨high,zero,price,?_⟩
    by_contra neq
    have l : TableProof.rules (front a (part a T) T) ((readAt T).comp c) ≤
        echoes b (part a T) T :=
      (Submodule.eq_of_le_of_finrank_le g.echo (by omega)).ge
    have r := g.board.run (t:=Clear.test) price n (by rw [cb];rfl)
      (by rw [zero];decide) (by rw [n,zero,high];decide)
      (fun _ _ => Nat.zero_le _) (by
        intro e D q p inside out
        change finrank F _ = 6 at inside
        have sub : e.inside (echoes b (part a T) T) D ≤ echoes b (part a T) T :=
          fun _ t => (Change.inside_iff.mp t).1
        have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
        refine g.env.end_cut g.sub n g.board high g.five.ge e D
          (fun y m => (Change.inside_iff.mp (eq.ge m)).2) ?_
        have := of_decide_eq_true out
        omega)
    exact Clear.end_run r g.bare l
  have cap := g.fees price
  have l : TableProof.rules (front a (part a T) T) ((readAt T).comp c) ≤ echoes b (part a T) T :=
      (Submodule.eq_of_le_of_finrank_le g.echo (by omega)).ge
  have r := g.board.run (t:=dawn_test) price n (by rw [cb];rfl)
    (by rw [one];decide) (by rw [n,one,low];decide)
    (fun _ _ => Nat.zero_le _) (by
      intro e D q p inside out
      obtain ⟨u,t⟩ := of_decide_eq_true out
      have := g.low_pay low one e D (by omega)
      omega)
  exact (r.refined (Clear.first g.board.act g.board.ort g.bare l) dawn_valid).elim

end Dawn
end

-- CapStart
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

def bright_test : Test := ⟨27,7,16,0,fun _ _ => 0,fun q r =>
  decide (q ≤ 18 ∧ 11 ≤ r ∨ q ≤ 13 ∧ 10 ≤ r)⟩

def bright_guard : Test.Guard := fun k q _ _ _ => decide (k = 2 ∧ q = 5)

set_option maxHeartbeats 2500000 in
theorem bright_valid : bright_test.late bright_guard 7 0 0 0 0 1 0 = true := by decide +kernel

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem ascent :
    ∃ (e : Change (front a (part a T) T)) (D : Finset T), D.card = 5 ∧
      finrank F (e.inside (TableProof.rules (front a (part a T) T) ((readAt T).comp c)) D) = 5 := by
  obtain ⟨high,z,cost,dim⟩ := g.visible
  let M := part a T
  let R := TableProof.rules (front a M T) ((readAt T).comp c)
  have run : Run bright_test (front a M T) ((readAt T).comp c) R := by
    have o (x : M) (p : R) (y : _) :
        tri (front a M T x) p.val ((readAt T).comp c y) = 0 := p.property x y
    have l := TableProof.Board.rank (s:=T) (c:=c)
    refine ⟨g.board.act,o,(Fintype.card_coe _).trans g.size,dim,
      (show 16 ≤ _ by omega),?_,fun _ _ => Nat.zero_le _,?_⟩
    · intro e D
      let u := transpose4.comp (pack (rev M))
      have miss (z : M) (x y) : trABC x (u y) z.val = 0 := by
        rw [trace_reverse,trace_cycle]
        exact vanish (rev M) ((turn M).symm z) y (transpose4 x)
      have h := e.reprice g.two g.board.form cost g.board.act o u miss D
      rw [Fintype.card_coe,g.size] at h
      change _ ≤ _ + 0
      change finrank F R = 7 at dim
      omega
    intro e D q p inside out
    change finrank F _ = 7 at inside
    have sub : e.inside R D ≤ R := fun _ t => (Change.inside_iff.mp t).1
    have eq := Submodule.eq_of_le_of_finrank_le sub (inside.trans dim.symm).ge
    refine g.env.end_cut g.sub g.size g.board high g.five.ge e D
      (fun y m => (Change.inside_iff.mp (eq.ge (g.echo m))).2) ?_
    have := of_decide_eq_true out
    omega
  by_contra! no
  refine Lamp.run run ?_ bright_valid
  intro e D k r u p count _ _ bad
  obtain ⟨t,v⟩ := of_decide_eq_true bad
  change finrank F _ + k = 7 at count
  have w : finrank F (e.inside R D) = 5 := by omega
  exact no e D v w
end Dawn
end

-- CapWedge
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

theorem narrow_sum (d : 3 ≤ finrank F H) (w : width H ≤ 1)
    (d' : 3 ≤ finrank F K) (w' : width K ≤ 1)
    (u : finrank F (H ⊔ K : Space) ≤ 5) : width (H ⊔ K) ≤ 1 := by
  have dim := Submodule.finrank_sup_add_finrank_inf_eq H K
  have l := (rectangle (H ⊓ K)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have a : orth H = orth (H ⊓ K) := Submodule.eq_of_le_of_finrank_le
    (orth_anti inf_le_left) (by have := dims H;have := dims (H ⊓ K);omega)
  have b : orth K = orth (H ⊓ K) := Submodule.eq_of_le_of_finrank_le
    (orth_anti inf_le_right) (by have := dims K;have := dims (H ⊓ K);omega)
  have sub : orth H ≤ orth (H ⊔ K) := by
    intro v hv
    apply mem_orth.mpr
    intro x m
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp m
    have x := mem_orth.mp hv _ hy
    rw [a,← b] at hv
    have t := mem_orth.mp hv _ hz
    rw [show mv (y + z) v = mv y v + mv z v by ext;simp [mv,add_mul,sum_add_distrib],
      x,t,add_zero]
  have := Submodule.finrank_mono sub
  have := dims H
  have := dims (H ⊔ K)
  omega

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem tripod {i j k : T} (ij : ¬ Same (front a (part a T) T) i j)
    (ik : ¬ Same (front a (part a T) T) i k)
    (jk : ¬ Same (front a (part a T) T) j k)
    (li : (cls a T i).card = 4) (lj : (cls a T j).card = 4) (lk : (cls a T k).card = 4)
    (width1 : width (part a (T \ (cls a T i ∪ cls a T j))) ≤ 1)
    (width2 : width (part a (T \ (cls a T i ∪ cls a T k))) ≤ 1) : False := by
  have q (j : T) : 3 ≤ finrank F (part a (T \ (cls a T i ∪ cls a T j))) := by
    have t := Change.tail_size (front a (part a T) T) {i,j}
    have q := Submodule.finrank_mono (in_short (g.board.tail_fit {i,j}))
    have v := ((readAt {i,j}).comp (front a (part a T) T)).range.finrank_le
    rw [finrank_pi,Fintype.card_coe] at v
    have eq : original a (part a T) T {i,j} = cls a T i ∪ cls a T j := by
      simp [cls,original,clusters,biUnion_insert,image_union]
    rw [eq] at q
    have l : ({i,j} : Finset T).card ≤ 2 := by
      have := card_insert_le i {j}
      rwa [card_singleton] at this
    unfold Change.readRank at t
    have := g.five
    exact le_trans (by omega) q
  let A := part a (T \ (cls a T i ∪ cls a T j))
  let B := part a (T \ (cls a T i ∪ cls a T k))
  have sub : A ⊔ B ≤ part a (T \ cls a T i) :=
    sup_le (part_le _ (sdiff_subset_sdiff (Subset.refl _) subset_union_left))
      (part_le _ (sdiff_subset_sdiff (Subset.refl _) subset_union_left))
  have u : finrank F (A ⊔ B : Space) ≤ 5 :=
    (Submodule.finrank_mono (sub.trans (part_le _ sdiff_subset))).trans g.five.le
  have w := narrow_sum (q j) width1 (q k) width2 u
  have l := g.env.toReady.cycle.cycle.thin
    (show Fits a (A ⊔ B) (T \ cls a T i) from fun x m => inside_fit _ _ _ (sub m)) w
  rw [card_sdiff_of_subset (cls_sub _ _ _),g.size,li] at l
  have dim : 3 ≤ finrank F (A ⊓ B : Space) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A B
    have dj : 3 ≤ finrank F A := q j
    have dk : 3 ≤ finrank F B := q k
    omega
  obtain ⟨L,v,d⟩ := take_dim (A ⊓ B : Space) dim
  obtain ⟨x,nx,Q,e,p⟩ := row_rep L ((width_mono (v.trans inf_le_left)).trans width1) (by omega)
  have bound := (triples18 g.env.exact.cycle.cycle g.env.n x nx).1 _ (e.trans d)
    (T \ (cls a T i ∪ cls a T j ∪ cls a T k)) (by
      intro y z nz
      have m := v (p y)
      by_cases h : z ∈ T \ (cls a T i ∪ cls a T j)
      · exact inside_fit a _ _ m.2 z (by
          intro t
          exact nz (mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun q =>
            (mem_union.mp q).elim (mem_sdiff.mp h).2
              (fun p => (mem_sdiff.mp t).2 (mem_union_right _ p))⟩))
      exact inside_fit a _ _ m.1 z h)
  rw [card_sdiff_of_subset (union_subset (union_subset (cls_sub _ _ _) (cls_sub _ _ _))
      (cls_sub _ _ _)),card_union_of_disjoint (disjoint_union_left.mpr ⟨cls_dis ik,cls_dis jk⟩),
      card_union_of_disjoint (cls_dis ij)] at bound
  have := g.size
  omega

end Dawn
end

-- CapCube
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

theorem cube_five {A B : Type} [Fintype A] [Fintype B] (na : Fintype.card A = 5)
    (nb : Fintype.card B = 3) (w : A → B → F) (inj : Function.Injective w)
    (no : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ u v,
      w i + w j = Pi.single u 1 → w i + w k = Pi.single v 1 → False) : False := by
  have pair (u : B) : ∃ i j, w i + w j = Pi.single u 1 := by
    let L := univ.image w
    let R := univ.image (fun i => w i + Pi.single u 1)
    have l : L.card = 5 := by unfold L; rw [card_image_of_injective _ inj,card_univ,na]
    have r : R.card = 5 := by
      unfold R
      rw [card_image_of_injective _ (fun i j n => inj (add_right_cancel n)),card_univ,na]
    have t := card_le_univ (L ∪ R)
    rw [Fintype.card_fun,nb,show Fintype.card F = 2 by decide] at t
    have := card_union_add_card_inter L R
    obtain ⟨x,h⟩ := card_pos.mp (show 0 < (L ∩ R).card by omega)
    obtain ⟨a,b⟩ := mem_inter.mp h
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,e⟩ := mem_image.mp b
    exact ⟨j,i,by rw [← e,← add_assoc,twice,zero_add]⟩
  choose i j h using pair
  let x (t : B × Bool) := if t.2 then i t.1 else j t.1
  let y (t : B × Bool) := if t.2 then j t.1 else i t.1
  have adj (t : B × Bool) : w (x t) + w (y t) = Pi.single t.1 1 := by
    unfold x y
    split
    · exact h _
    rw [add_comm];exact h _
  have diff (t : B × Bool) : x t ≠ y t := by
    intro eq
    have p := adj t
    rw [eq,twice] at p
    simpa using congrFun p t.1
  have co : Function.Injective x := by
    intro a b e
    have ab : y a = y b := by
      by_contra n
      exact no _ _ _ (diff a) (by rw [e];exact diff b) n _ _ (adj a) (by rw [e]; exact adj b)
    have t := adj a
    rw [e,ab,adj] at t
    have o : a.1 = b.1 := by
      by_contra n
      simpa [Pi.single_apply,n] using congrFun t a.1
    obtain ⟨a,p⟩ := a
    obtain ⟨b,q⟩ := b
    change a = b at o
    subst b
    have v : i a ≠ j a := diff ⟨a,true⟩
    cases p <;> cases q
    · rfl
    · exact (v e.symm).elim
    · exact (v e).elim
    rfl
  have := Fintype.card_le_of_injective x co
  rw [Fintype.card_prod,nb,na,Fintype.card_bool] at this
  omega
end

-- CapVertex
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

theorem all_units [DecidableEq I] {h : H →ₗ[F] (I → F)} {e : Change h} {D : Submodule F (I → F)}
    (d : finrank F (e.inside D S) = S.card) (i : S) :
    ∃ y ∈ D, e.f y = Pi.single i.val (1:F) := by
  let L := e.inside D S
  let m := (readAt S).comp (e.f.toLinearMap.comp L.subtype)
  have inj : Function.Injective m := by
    intro x y eq
    apply Subtype.ext
    apply e.f.injective
    ext j
    by_cases l : j ∈ S
    · exact congrFun eq ⟨j,l⟩
    exact ((Change.inside_iff.mp x.property).2 j l).trans
      ((Change.inside_iff.mp y.property).2 j l).symm
  have sur : Function.Surjective m := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (by
      rw [LinearMap.finrank_range_of_inj inj,finrank_pi,Fintype.card_coe]; exact d))
  obtain ⟨x,t⟩ := sur (readAt S (Pi.single i.val (1:F)))
  refine ⟨x.val,(Change.inside_iff.mp x.property).1,?_⟩
  ext j
  by_cases l : j ∈ S
  · exact congrFun t ⟨j,l⟩
  have n : j ≠ i.val := fun m => l (m.symm ▸ i.property)
  rw [(Change.inside_iff.mp x.property).2 j l,Pi.single_apply,ite_eq_right n]

theorem added_one {D L : Submodule F X} (p : D ≤ L)
    (l : finrank F L ≤ finrank F D + 1)
    {x y : X} (m : x ∈ L) (n : y ∈ L) (a : x ∉ D) (b : y ∉ D) : x+y ∈ D := by
  have sub : D ⊔ Submodule.span F {x} ≤ L :=
    sup_le p ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
  have k : D < D ⊔ Submodule.span F {x} := lt_of_le_not_ge le_sup_left
    (fun t => a (t (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x)))))
  have := Submodule.finrank_lt_finrank_of_lt k
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  obtain ⟨u,o,v,q,rfl⟩ := Submodule.mem_sup.mp (eq.ge n)
  rcases on_line q with rfl|rfl
  · exact (b (by rwa [add_zero])).elim
  rwa [add_comm u,← add_assoc,twice,zero_add]

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem vertices (e : Change (front a (part a T) T)) (D : Finset T) (size : D.card = 5)
    (dim : finrank F (e.inside (TableProof.rules (front a (part a T) T) ((readAt T).comp c)) D) = 5) :
    ∃ v : D → M, (∀ i, v i ∈ intoP P) ∧ ∀ i j, e.f (readAt T (b (v i + v j))) =
      Pi.single i.val 1 + Pi.single j.val 1 := by
  let L := TableProof.rules (front a (part a T) T) ((readAt T).comp c)
  let R := echoes b (part a T) T
  choose y p w using all_units (dim.trans size.symm)
  have bad (i : D) : y i ∉ R := by
    intro m
    have t := g.bare e i.val _ m (by
      rw [w]
      intro j mj
      have h : j = i.val := by by_contra n; simp [n] at mj
      rw [h];exact fun _ => rfl)
    have u := w i
    rw [t,map_zero] at u
    simpa using congrFun u i.val
  obtain ⟨i₀,m₀⟩ := card_pos.mp (show 0 < D.card by omega)
  let z : D := ⟨i₀,m₀⟩
  have r : finrank F L ≤ finrank F R + 1 := by
    have hi := g.visible.2.2.2
    have l := g.board.dim
    have d := g.cost.1
    unfold L R
    omega
  have mem (i : D) : y i + y z ∈ R := added_one g.echo r (p i) (p z) (bad i) (bad z)
  choose t u using fun i => LinearMap.mem_range.mp (mem i)
  refine ⟨fun i => pack (part a T) (t i),fun i => by rw [← g.axes];exact LinearMap.mem_range_self _ _,?_⟩
  intro i j
  change ∀ i, readAt T (b (pack (part a T) (t i))) = y i + y z at u
  simp only [map_add,u,w]
  rw [add_add_add_comm,twice,add_zero]

end Dawn
end

-- CapChord
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem chord {i j : T} (m : x ∈ intoP P)
    (e : Change (front a (part a T) T)) (ne : i ≠ j)
    (act : e.f (readAt T (b x)) = Pi.single i 1 + Pi.single j 1) :
    ¬ Same (front a (part a T) T) i j ∧
    readAt (Sᶜ \ T) (b x) ≠ 0 ∧
    ∀ o : ↥(Sᶜ \ T), (∀ z, readAt (Sᶜ \ T) (b x) z = if z=o then 1 else 0) →
      (cls a T i).card = 4 ∧ (cls a T j).card = 4 ∧
       width (part a (T \ (cls a T i ∪ cls a T j))) ≤ 1 := by
  have h (t : I) (s : t ∈ T) (v : b x t ≠ 0) : t ∈ cls a T i ∪ cls a T j := by
    obtain ⟨k,r,w⟩ := e.left (readAt T (b x)) ⟨t,s⟩ v
    rw [act] at w
    by_cases eq : k = i
    · subst k
      exact mem_union_left _ (mem_image.mpr ⟨⟨t,s⟩,mem_filter.mpr ⟨mem_univ _,fun z =>
        (r z).symm⟩,rfl⟩)
    have eq' : k = j := by by_contra n;simp [eq,n] at w
    subst k
    exact mem_union_right _ (mem_image.mpr ⟨⟨t,s⟩,mem_filter.mpr ⟨mem_univ _,fun z =>
      (r z).symm⟩,rfl⟩)
  have nz : ∃ t ∈ T, b x t ≠ 0 := by
    by_contra! z
    have n : readAt T (b x) = 0 := funext fun t => z _ t.property
    rw [n,map_zero] at act
    simpa [ne] using congrFun act i
  have l := g.minimum m nz h
  have u := g.cls_four i
  have v := g.cls_four j
  have q := card_union_le (cls a T i) (cls a T j)
  have ds : ¬ Same (front a (part a T) T) i j := by
    intro y
    have sub : cls a T j ⊆ cls a T i := by
      intro z p
      obtain ⟨r,k⟩ := (cls_iff _ _).mp p
      exact (cls_iff _ _).mpr ⟨r,fun t n => (y ⟨t,n⟩).trans (k t n)⟩
    rw [union_eq_left.mpr sub] at l
    omega
  let J := Sᶜ.filter fun z => b x z ≠ 0
  obtain ⟨k,mk,w⟩ := nz
  have on : ∀ z, z ∈ J ↔ z ∉ S ∧ b x z ≠ 0 := by simp [J]
  have p := g.env.distance m on ⟨k,mem_filter.mpr ⟨g.sub mk,w⟩⟩
  refine ⟨ds,?_,?_⟩
  · intro y
    have inc : J ⊆ cls a T i ∪ cls a T j := by
      intro z l
      obtain ⟨a,t⟩ := mem_filter.mp l
      exact h z (of_not_not fun r => t (congrFun y ⟨z,mem_sdiff.mpr ⟨a,r⟩⟩)) t
    have := card_le_card inc
    omega
  intro o y
  have inc : J ⊆ insert o.val (cls a T i ∪ cls a T j) := by
    intro z l
    obtain ⟨a,t⟩ := mem_filter.mp l
    by_cases r : z ∈ T
    · exact mem_insert_of_mem (h _ r t)
    let k' : ↥(Sᶜ \ T) := ⟨z,mem_sdiff.mpr ⟨a,r⟩⟩
    have yo : k' = o := by
      by_contra n
      exact t ((y k').trans (ite_eq_right n))
    exact mem_insert.mpr (.inl (congrArg Subtype.val yo))
  have := (card_le_card inc).trans (card_insert_le _ _)
  refine ⟨by omega,by omega,?_⟩
  apply le_trans _ (g.env.joint_cap (Joint.single m on) (by omega)).2
  apply width_mono
  apply part_le
  intro z l
  obtain ⟨r,s⟩ := mem_sdiff.mp l
  apply mem_compl.mpr
  intro t
  exact (mem_union.mp t).elim (mem_compl.mp (g.sub r)) (fun u => s (h _ r (mem_filter.mp u).2))

end Dawn
end

-- CapTwentyEight
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Dawn
variable (g : Dawn a b c u P S T)
include g

theorem impossible : False := by
  obtain ⟨e,D,n,r⟩ := g.ascent
  obtain ⟨v,p,eq⟩ := g.vertices e D n r
  let w := fun i => readAt (Sᶜ \ T) (b (v i))
  have eqw (i j : D) : readAt (Sᶜ \ T) (b (v i + v j)) = w i + w j := by
    rw [map_add,map_add]
  have h (i j : D) (ne : i ≠ j) :=
    g.chord ((intoP P).add_mem (p i) (p j)) e (i:=i.val) (j:=j.val)
      (fun t => ne (Subtype.ext t)) (eq i j)
  refine cube_five ((Fintype.card_coe _).trans n) ((Fintype.card_coe _).trans g.missing) w ?_ ?_
  · intro i j z
    by_contra t
    apply (h i j t).2.1
    rw [eqw,z,twice]
  intro i j k nij nik njk l m u v
  obtain ⟨s,t,k'⟩ := (h i j nij).2.2 l (by
    intro z
    rw [eqw,u]
    rw [@Pi.single_apply _ (fun a b => Classical.propDecidable (a=b))];split_ifs <;> rfl)
  obtain ⟨_,q,l'⟩ := (h i k nik).2.2 m (by
    intro z
    rw [eqw,v]
    rw [@Pi.single_apply _ (fun a b => Classical.propDecidable (a=b))];split_ifs <;> rfl)
  exact g.tripod (h i j nij).1 (h i k nik).1 (h j k njk).1 s t q k' l'

end Dawn

theorem TwelveCase.need28 (f : TwelveCase a b c u P S) (sub : T ⊆ Sᶜ)
    (n : 5 ≤ finrank F (part a T)) : 28 ≤ T.card := by
  have := f.need27 sub n
  by_contra! bad
  exact Dawn.impossible ⟨f,sub,by omega,n⟩
end

end Audit43.Binary.Eight.Early.PlaneRise
end

-- EightPlusReady
/-! A binary pair with projection ranks four and three stays free after scalar extension. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.EightPlus
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth
open Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

private theorem active_cut (J : Space) (u : V)
    (lt : finrank F (slice J u) < finrank F J) : width (slice J u) < width J := by
  apply slice_width
  intro z
  have sub : J ≤ slice J u := fun x hx => mem_slice.mpr ⟨hx,mem_orth.mp z x hx⟩
  exact lt.not_ge (Submodule.finrank_mono sub)

private theorem complete_pair (d : finrank F H = 8) (ht : height H = 3)
    (f g : V) (df : finrank F (slice (rev H) f) = 4)
    (dg : finrank F (slice (slice (rev H) f) g) ≤ 1) :
    ∃ p : Frame H, p.f = f ∧ p.g = g := by
  let T := slice (slice (rev H) f) g
  have a := active_cut (rev H) f (by rw [dim_rev,d,df]; decide)
  have b := active_cut (slice (rev H) f) g (by omega)
  have wc : width T ≤ 1 := by
    change width (rev H) = 3 at ht
    unfold T
    omega
  obtain ⟨l,z⟩ : ∃ l, slice T l = ⊥ := by
    by_cases pos : 0 < finrank F T
    · obtain ⟨l,hl⟩ := active pos
      have := slice_width hl
      have cap := rectangle (slice T l)
      rw [show width (slice T l) = 0 by omega,zero_mul] at cap
      exact ⟨l,Submodule.finrank_eq_zero.mp (le_antisymm cap (Nat.zero_le _))⟩
    refine ⟨0,Submodule.finrank_eq_zero.mp ?_⟩
    have := Submodule.finrank_mono (slice_le T 0)
    omega
  refine ⟨⟨f,g,l,?_⟩,rfl,rfl⟩
  intro x p q t
  rw [← flip_eval] at p q t
  have m : ((turn H).symm x).val ∈ slice T l :=
    mem_slice.mpr ⟨mem_slice.mpr ⟨mem_slice.mpr ⟨((turn H).symm x).property,p⟩,q⟩,t⟩
  rw [z] at m
  apply (turn H).symm.injective
  rw [map_zero]
  exact Subtype.ext m

private def input (h : H →ₗ[F] (I → F)) (x : rev H) : E R h :=
  ⟨embed R (h (turn H x)),Submodule.subset_span ⟨_,⟨_,rfl⟩,rfl⟩⟩

private theorem at_input (rep : Formula H h a b) (x : rev H) (v : V) :
    (row R rep v (input h x)).val = embed R (evaluate (rev H) v x) := by
  change probe R a b v (embed R (h (turn H x))) = _
  rw [probe_binary rep,← flip_eval,LinearEquiv.symm_apply_apply]
  rfl

private theorem first (rep : Formula H h a b) (d : finrank F H = 8)
    (f : V) (df : finrank F (slice (rev H) f) = 4) :
    Function.Surjective (row R rep f) := by
  have full : Function.Surjective (evaluate (rev H) f) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have r := slice_rank (rev H) f
    rw [dim_rev,d,df] at r
    rw [vdim]
    omega
  have all : Function.Surjective (((SquareGrowth.D R H).subtype).comp (row R rep f)) := by
    apply single_surjective
    intro j
    obtain ⟨x,hx⟩ := full (Pi.single j 1)
    refine ⟨input h x,?_⟩
    change (row R rep f (input h x)).val = _
    rw [at_input,hx]
    ext k
    simp [embed,Pi.single_apply,apply_ite (algebraMap F R)]
  intro z
  obtain ⟨x,hx⟩ := all z.val
  exact ⟨x,Subtype.ext hx⟩

private theorem second (rep : Formula H h a b)
    (f g : V) (df : finrank F (slice (rev H) f) = 4)
    (dg : finrank F (slice (slice (rev H) f) g) ≤ 1) :
    ∃ π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R),
      Function.Surjective ((π.comp (row R rep g)).domRestrict (row R rep f).ker) := by
  let J := slice (rev H) f
  let U := (evaluate J g).range
  have big : 3 ≤ finrank F U := by
    have t := slice_rank (slice (rev H) f) g
    unfold U J
    omega
  obtain ⟨q,y,hy⟩ := picks (R := U.subtype) U.injective_subtype big
  let π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R) :=
    LinearMap.pi fun i => (LinearMap.proj (q i)).comp (SquareGrowth.D R H).subtype
  refine ⟨π,?_⟩
  refine single_surjective (K := R) (J := Fin 3) (E := ↥(row R rep f).ker) ((π.comp (row R rep g)).domRestrict (row R rep f).ker) ?_
  intro j
  obtain ⟨x,hx⟩ := (y j).property
  let w : rev H := ⟨x.val,slice_le (rev H) f x.property⟩
  have wz : evaluate (rev H) f w = 0 := (mem_slice.mp x.property).2
  have wh : input h w ∈ (row R rep f).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [at_input,wz]
    ext i
    simp [embed]
  refine ⟨⟨_,wh⟩,?_⟩
  ext i
  change (row R rep g (input h w)).val (q i) = _
  rw [at_input]
  have id : (y j).val (q i) = _ := hy j i
  change algebraMap F R ((evaluate J g x) (q i)) = _
  rw [hx,id]
  simp [Pi.single_apply,apply_ite (algebraMap F R)]

def Free (H : Space) : Prop :=
  ∃ f g, finrank F (slice (rev H) f) = 4 ∧ finrank F (slice (slice (rev H) f) g) ≤ 1

theorem ready (rep : Formula H h a b) (d : finrank F H = 8)
    (ht : height H = 3) (pair : Free H) :
    ∃ (p : Frame H) (π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R)),
      Function.Surjective ((row R rep p.f).prod (π.comp (row R rep p.g))) := by
  obtain ⟨f,g,df,dg⟩ := pair
  obtain ⟨p,pf,pg⟩ := complete_pair d ht f g df dg
  obtain ⟨π,sur⟩ := second rep f g df dg
  refine ⟨p,π,?_⟩
  rw [pf,pg]
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := first rep d f df x
  let B := π.comp (row R rep g)
  obtain ⟨v,hv⟩ := sur (y - B u)
  refine ⟨v.val + u,Prod.ext ?_ ?_⟩
  · change row R rep f (v.val + u) = x
    rw [map_add,LinearMap.mem_ker.mp v.property,zero_add,hu]
  change B (v.val + u) = y
  change B v.val = y - B u at hv
  rw [map_add,hv,sub_add_cancel]

end Audit43.Binary.Eight.Early.EightPlus
end

noncomputable section
namespace Audit43.Binary.Eight.Early.EightPlus
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

-- EightPlusGain
/-! Three input rows expose twelve visible outputs. One hidden
direction supplies four independent products as well. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

theorem output_count {L : Submodule R (I → R)} {T : Submodule R (Fin 4 → R)}
    (A B : L →ₗ[R] T) (π : T →ₗ[R] (Fin 3 → R))
    (C : Fin 4 → I → R) (Q : (I → R) →ₗ[R] Out16 R)
    (ev : ∀ y : L, ∀ k l, readRow R l (Q (C k * y.val)) =
      if l = k then (B y).val else 0)
    (li : ∀ x : L, x ≠ 0 → LinearIndependent R (fun i => C i * x.val))
    (d : finrank R L = 8) (sz : finrank R T = 4)
    (sur : Function.Surjective (A.prod (π.comp B)))
    (Z : Submodule R (I → R))
    (all : ∀ x : L, A x = 0 → ∀ i, C i * x.val ∈ Z) :
    16 ≤ finrank R Z := by
  have pos : 1 ≤ finrank R (A.prod (π.comp B)).ker := by
    have eq := (A.prod (π.comp B)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,sz,finrank_pi,
      Fintype.card_fin,d] at eq
    omega
  obtain ⟨U,hU⟩ := π.exists_extend
  let P : (I → R) →ₗ[R] (Fin 4 × Fin 3 → R) :=
    LinearMap.pi fun i => (LinearMap.proj i.2).comp
      (U.comp ((readRow R i.1).comp Q))
  have val (y : L) (k l : Fin 4) (j : Fin 3) :
      P (C k * y.val) (l,j) = if l = k then π (B y) j else 0 := by
    change U (readRow R l (Q (C k * y.val))) j = _
    have eq : U (B y).val = π (B y) := DFunLike.congr_fun hU (B y)
    rw [ev]
    split <;> simp [eq]
  have full : Function.Surjective (P.domRestrict Z) := by
    apply single_surjective
    rintro ⟨k,j⟩
    obtain ⟨y,hy⟩ := sur (0,Pi.single j 1)
    have e : π (B y) = Pi.single j 1 := congrArg Prod.snd hy
    refine ⟨⟨_,all y (congrArg Prod.fst hy) k⟩,?_⟩
    ext ⟨l,i⟩
    change P (C k * y.val) (l,i) = _
    rw [val,e]
    simp [Pi.single_apply,ite_and]
  have inc (x : L) (hx : x ∈ (A.prod (π.comp B)).ker) (k) :
      C k * x.val ∈ (Z ⊓ P.ker : Submodule R (I → R)) := by
    have x0 : A x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have x1 : π (B x) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    refine ⟨all _ x0 k,LinearMap.mem_ker.mpr ?_⟩
    ext ⟨l,i⟩
    rw [val,x1]
    simp
  have low := WideGrowth.hidden_gain C _ li _ inc 0 pos
  have count := room_for_output P Z full
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at count
  omega

theorem wide_pure (rep : Formula H h a b) (p : Frame H) {v w : R} (ok : Bits v w)
    (d : finrank F H = 8) (wh : width H = 4)
    (π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R))
    (sur : Function.Surjective ((U rep p v w).prod (π.comp (U rep p (v^2) (w^2)))))
    {u : I → R} {α β γ : R} (cv : Cover (Y b p v w) u)
    (pu : u = pivot (Y b p v w) α β γ) :
    16 ≤ finrank R (normalPure (SquareGrowth.start (X:=↥(U rep p v w).ker) u (vec rep p v w)) (Y b p v w) u) := by
  apply le_trans _ (Submodule.finrank_map_le (times u) _)
  apply output_count (U rep p v w) (U rep p (v^2) (w^2)) π (Y b p (v^2) (w^2))
    (proj16 a) (fun y k l => read_mix rep p _ _ y k l) (sees rep p ok.square)
    ((frame_size rep p).trans d) (WideGrowth.width_dim wh) sur
  intro x hx k
  rw [← y_square]
  have chk := pure_mem (X:=↥(U rep p v w).ker) (vec rep p v w) cv pu ⟨x,LinearMap.mem_ker.mpr hx⟩ k
  exact chk
end

-- EightPlusFree
/-! The four-dimensional hidden space forces ten relations by
polarization if the two rows together expose seven dimensions. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

theorem big_projection {L : Type} [AddCommGroup L] [Module R L] [FiniteDimensional R L]
    {T : Submodule R (Fin 4 → R)} (A B : L →ₗ[R] T) (π : T →ₗ[R] (Fin 3 → R))
    (d : finrank R A.ker = 4) (sur : Function.Surjective (A.prod (π.comp B)))
    (x : Fin 4 → A.ker) (li : LinearIndependent R x) :
    3 ≤ finrank R (Submodule.span R (Set.range (fun j => (B (x j).val).val))) := by
  let G := fun j => (B (x j).val).val
  let U := Submodule.span R (Set.range G)
  have top : Submodule.span R (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card li,Fintype.card_fin,d])
  obtain ⟨P,hP⟩ := π.exists_extend
  have all : U.map P = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z,e⟩ := sur (0,y)
    let u : A.ker := ⟨z,LinearMap.mem_ker.mpr (congrArg Prod.fst e)⟩
    let D := T.subtype.comp (B.comp A.ker.subtype)
    have eq : P (D u) = y := (DFunLike.congr_fun hP (B z)).trans (congrArg Prod.snd e)
    refine ⟨_,?_,eq⟩
    obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show u ∈ Submodule.span R (Set.range x) by rw [top]; exact Submodule.mem_top)
    rw [← hr,map_sum]
    exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨r,by simp only [map_smul]; rfl⟩
  have lim := Submodule.finrank_map_le P U
  rwa [all,finrank_top,finrank_pi,Fintype.card_fin] at lim

theorem polarized (rep : Formula H h a b) (p : Frame H) {v s : R} (dv : diff v = 1)
    {u : I → R} (cv : Cover (Y b p v (s^2)) u)
    (π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R))
    (sz : finrank R (U rep p v (s^2)).ker = 4)
    (sur : Function.Surjective ((U rep p v (s^2)).prod (π.comp (row R rep p.g))))
    (l : I → R) (x : Fin 4 → (U rep p v (s^2)).ker) (li : LinearIndependent R x)
    (eq : ∀ j i, u i ≠ 0 → vec rep p v (s^2) (x j) i = l i * Y b p v (s^2) j i)
    (diag : LinearIndependent R (fun i => l * (Y b p v (s^2) i ^ 2))) :
    10 ≤ finrank R (traceMap R a).ker := by
  let C := Y b p v (s^2)
  let B := SquareGrowth.col R b p.g
  let G (j) := (row R rep p.g (x j).val).val
  have inc (i j) : l * (C i * C j) ∈ (traceMap R a).ker := by
    rw [← cancel_common (u:=u) (v:=C i) (fun k z => cv k z i) (eq j)]
    exact blank rep p _ _ _ _
  have big := big_projection _ _ _ sz sur x li
  apply polar_ten C l G (logMap a l) _ inc diag big
  intro i j k
  have van (i : Fin 4) (m : I) (z : u m = 0) : B i m = 0 := by
    have f := congrArg diff (cv m z i)
    rw [WideGrowth.diff_row b p v s dv,diff_zero] at f
    exact f
  have aux (i j) : B i * (l * C j) = SquareGrowth.col R b p.g i * (x j).val.val := by
    rw [mul_left_comm]
    exact (cancel_common (van i) (eq j)).symm
  rw [polar C B (WideGrowth.diff_row b p v s dv) l i j (LinearMap.mem_ker.mp (inc i j)),
    map_add,aux,aux,read_col rep,read_col rep]

theorem free_lower (rep : Formula H h a b) (d : finrank F H = 8)
    (ht : height H = 3) (wh : width H = 4) (pair : Free H) : 26 ≤ Fintype.card I := by
  obtain ⟨p,π,fr⟩ := ready rep d ht pair
  obtain ⟨v,s,dv,ok,sur,paid⟩ :=
    WideGrowth.parameters (row R rep p.f) (row R rep p.g) (row R rep p.l) π fr
  let C := Y b p v (s^2)
  obtain ⟨α,β,γ,cv⟩ := get_cover C
  let u := pivot C α β γ
  have pu : u = pivot C α β γ := rfl
  have sz : finrank R (U rep p v (s^2)).ker = 4 := by
    have full : Function.Surjective (U rep p v (s^2)) := by
      intro y
      obtain ⟨x,hx⟩ := sur (y,0)
      exact ⟨x,congrArg Prod.fst hx⟩
    have q := (U rep p v (s^2)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr full,finrank_top,frame_size rep p,d,WideGrowth.width_dim wh] at q
    omega
  have li (x : (U rep p v (s^2)).ker) (nx : x ≠ 0) :
      LinearIndependent R (fun i => C i * vec rep p v (s^2) x) :=
    sees rep p ok x.val (fun q => nx (Subtype.ext q))
  have li' (x : (U rep p v (s^2)).ker) (nx : x ≠ 0) :
      LinearIndependent R (fun i => C i ^ 2 * vec rep p v (s^2) x) := by
    simp only [C,y_square]
    exact sees rep p ok.square x.val (fun q => nx (Subtype.ext q))
  have high := wide_pure rep p ok d wh π paid cv pu
  let N := (traceMap R a).ker
  have lim : finrank R N + 4 * width H ≤ Fintype.card I := room (K:=R) rep N (le_refl N)
  rw [wh] at lim
  have gain : 10 ≤ finrank R N := by
    apply forced_ten (X:=↥(U rep p v (s^2)).ker) (vec rep p v (s^2)) C N cv pu
    · exact sz
    · exact li
    · exact li'
    · exact blank rep p _ _
    · exact high
    exact polarized rep p dv cv π sz sur
  omega
end

-- EightPlusBinary
/-! In the absence of seven independent values on two rows,
every surjective evaluation has a full two-by-two kernel.
The image planes of intersecting kernels coincide. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

variable {J L : Space} {f g : V}

def Few (J : Space) : Prop :=
  ∀ f, finrank F (slice J f) = 4 → ∀ g, finrank F (evaluate (slice J f) g).range ≤ 2

theorem rigid (d : finrank F J = 8) (w : width J = 3) (small : Few J)
    (q : finrank F (slice J f) = 4) :
    height (slice J f) = 2 ∧ width (slice J f) = 2 := by
  have n : f ∉ orth J := by
    intro z
    have r : J ≤ slice J f := fun x hx => mem_slice.mpr ⟨hx,mem_orth.mp z x hx⟩
    have := Submodule.finrank_mono r
    omega
  have e := slice_width n
  have h := eval_rigid (slice J f) 0 2 (by omega) (small _ q) (by omega) (by decide)
  have r := rectangle (slice J f)
  constructor
  · by_contra! u
    have := r.trans (Nat.mul_le_mul (by omega : width (slice J f) ≤ 2)
      (by omega : height (slice J f) ≤ 1))
    omega
  by_contra! u
  have := r.trans (Nat.mul_le_mul (by omega : width (slice J f) ≤ 1) h)
  omega

theorem maps_full (v : V) (act : v ∉ orth L) (size : finrank F L = 4)
    (w : width L = 2) (h : height L = 2) :
    (evaluate L v).range = Out L := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨x,rfl⟩
    exact values L x v
  rw [out_dim]
  have := slice_width act
  have t := (rectangle (slice L v)).trans
    (Nat.mul_le_mul (by omega : width (slice L v) ≤ 1) (height_mono (slice_le _ _)))
  have := slice_rank L v
  omega

theorem common_out (d : finrank F J = 8) (w : width J = 3) (small : Few J)
    (q : finrank F (slice J f) = 4) (v : V) (act : v ∉ orth (slice J f))
    (full : finrank F (slice J v) = 4) :
    Out (slice J f) = Out (slice J v) := by
  let U := slice (slice J f) v
  have u1 : U ≤ slice J f := slice_le _ _
  have u2 : U ≤ slice J v := by
    intro x mx
    exact mem_slice.mpr ⟨slice_le _ _ (u1 mx),(mem_slice.mp mx).2⟩
  obtain ⟨h,w'⟩ := rigid d w small q
  have sz : 2 ≤ finrank F U := by
    have := small f q v
    have := slice_rank (slice J f) v
    unfold U
    omega
  have cw : width U ≤ 1 := by have := slice_width act;unfold U;omega
  obtain ⟨y,ny⟩ := active (H:=U) (by omega)
  have s : 2 ≤ finrank F (evaluate U y).range := by
    have := slice_width ny
    have k := rectangle (slice U y)
    rw [show width (slice U y) = 0 by omega,zero_mul] at k
    have := slice_rank U y
    omega
  have eq (P : Space) (sub : U ≤ P) (n : height P = 2) : (evaluate U y).range = Out P := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact values P ⟨_,sub x.property⟩ _
    rw [out_dim,n]
    exact s
  exact (eq _ u1 h).symm.trans (eq _ u2 (rigid d w small full).1)
end

-- EightPlusPlane
/-! Each preimage of the square image plane under one evaluation
lies in the preimage under all evaluations. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

variable {J : Space} {f : V}

theorem in_plane (d : finrank F J = 8) (w : width J = 3) (small : Few J)
    (q : finrank F (slice J f) = 4)
    (x : J) (m : evaluate J f x ∈ Out (slice J f)) (v : V) :
    evaluate J v x ∈ Out (slice J f) := by
  let U := Out (slice J f)
  obtain ⟨h,w'⟩ := rigid d w small q
  have sub (z : V) (nz : z ∉ orth (slice J f)) :
      U ≤ (evaluate J z).range := by
    unfold U
    rw [← maps_full z nz q w' h]
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,slice_le _ _ y.property⟩,rfl⟩
  have hi (z : V) (nz : z ∉ orth (slice J f)) (bad : evaluate J z x ∉ U) :
      finrank F (evaluate J z).range ≤ 3 := by
    by_contra! full
    have e : finrank F (slice J z) = 4 := by
      have := slice_rank J z
      have := (evaluate J z).range.finrank_le
      rw [vdim] at this
      omega
    have n : f ∉ orth (slice J z) := by
      intro a
      have inc : slice J z ≤ slice J f := fun t b =>
        mem_slice.mpr ⟨slice_le _ _ b,mem_orth.mp a _ b⟩
      have k := Submodule.eq_of_le_of_finrank_le inc (by omega)
      exact nz (k ▸ in_slice_orth J z)
    have t : evaluate J f x ∈ (evaluate (slice J z) f).range := by
      rw [maps_full f n e (rigid d w small e).2 (rigid d w small e).1,
        ←common_out d w small q z nz e]
      exact m
    obtain ⟨y,hy⟩ := t
    let y' : J := ⟨_,slice_le _ _ y.property⟩
    have r : (x-y').val ∈ slice J f := by
      refine mem_slice.mpr ⟨(x-y').property,?_⟩
      change evaluate J f (x-y') = 0
      rw [map_sub,sub_eq_zero]
      exact hy.symm
    have a : evaluate J z (x-y') ∈ U := values _ ⟨_,r⟩ _
    rw [map_sub,show evaluate J z y' = 0 from (mem_slice.mp y.property).2,sub_zero] at a
    exact bad a
  have step (z : V) (nz : z ∉ orth (slice J f)) : evaluate J z x ∈ U := by
    by_contra bad
    have a : z+f ∉ orth (slice J f) := fun y =>
      nz (((orth (slice J f)).add_mem_iff_left (in_slice_orth J f)).mp y)
    have t : evaluate J (z+f) x ∉ U := by
      rw [map_add,LinearMap.add_apply,U.add_mem_iff_left m]
      exact bad
    let A := (evaluate J z).range
    let B := (evaluate J (z+f)).range
    have span : (evaluate J f).range ≤ A ⊔ B := by
      rintro _ ⟨y,rfl⟩
      have p : evaluate J z y + evaluate J f y ∈ B :=
        ⟨y,by rw [map_add,LinearMap.add_apply]⟩
      exact ((A ⊔ B : Submodule F V).add_mem_iff_right
        ((show A ≤ A ⊔ B from le_sup_left) (LinearMap.mem_range_self (evaluate J z) y))).mp
        ((show B ≤ A ⊔ B from le_sup_right) p)
    have eq : U = A ⊓ B := by
      apply Submodule.eq_of_le_of_finrank_le (le_inf (sub z nz) (sub _ a))
      change finrank F (A ⊓ B : Submodule F V) ≤ finrank F U
      have m := Submodule.finrank_sup_add_finrank_inf_eq A B
      apply Nat.le_of_add_le_add_left (a:=finrank F (A ⊔ B : Submodule F V))
      rw [m]
      have rank : 4 ≤ finrank F (evaluate J f).range := by have := slice_rank J f; omega
      have u : 4 ≤ finrank F (A ⊔ B : Submodule F V) :=
        le_trans rank (Submodule.finrank_mono span)
      have z1 : finrank F A ≤ 3 := hi _ nz bad
      have z2 : finrank F B ≤ 3 := hi _ a t
      have z3 : finrank F U = 2 := (out_dim _).trans h
      exact (Nat.add_le_add z1 z2).trans (show 3+3 ≤ _ from by
        rw [z3];exact Nat.add_le_add_right u 2)
    have p : evaluate J z x + evaluate J f x ∈ B := ⟨x,by rw [map_add,LinearMap.add_apply]⟩
    exact bad (eq.ge ⟨LinearMap.mem_range_self _ _,(B.add_mem_iff_left (sub _ a m)).mp p⟩)
  by_cases a : v ∈ orth (slice J f)
  · obtain ⟨y,ny⟩ := active (H:=slice J f) (by omega)
    have t := step (v+y) (fun z => ny (((orth (slice J f)).add_mem_iff_right a).mp z))
    rw [map_add,LinearMap.add_apply] at t
    exact (U.add_mem_iff_left (step y ny)).mp t
  exact step v a
end

-- EightPlusCost
/-! A full three-by-two block costs twenty, with eight more
pivots available inside a full-width space. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

theorem six_plane (J : Space) (d : finrank F J = 8) (w : width J = 3)
    (ht : height J = 4) (small : Few J) :
    ∃ L ≤ J, 6 ≤ finrank F L ∧ height L ≤ 2 := by
  obtain ⟨f,q⟩ := FourGrowth.onto_column J w ht d
  let U := Out (slice J f)
  have u : finrank F U = 2 := (out_dim _).trans (rigid d w small q).1
  let p := U.mkQ.comp (evaluate J f)
  let L := p.ker.map J.subtype
  refine ⟨L,J.map_subtype_le _,?_,?_⟩
  · unfold L
    rw [Submodule.finrank_map_subtype_eq]
    have eq := p.finrank_range_add_finrank_ker
    have s := p.range.finrank_le
    have g := U.finrank_quotient_add_finrank
    rw [vdim] at g
    have s' : finrank F p.range ≤ 2 := s.trans (by omega)
    rw [d] at eq
    exact (show 6 ≤ finrank F p.ker by omega)
  refine le_trans (height_le (P:=U) ?_) u.le
  rintro _ ⟨x,m,rfl⟩ v
  exact in_plane d w small q x (by
    rw [←Submodule.ker_mkQ (Out (slice J f))]
    exact m) v

theorem alternative (d : finrank F H = 8) (wh : width H = 4) (ht : height H = 3) :
    Free H ∨ ∃ L ≤ H, 6 ≤ finrank F L ∧ width L ≤ 2 := by
  apply or_iff_not_imp_left.mpr
  intro bad
  let J := rev H
  have d' : finrank F J = 8 := (dim_rev _).trans d
  have ht' : height J = 4 := by rw [height,show J = rev H from rfl,rev_rev,wh]
  have small : Few J := by
    intro f df g
    have w : 1 < finrank F (slice (slice J f) g) :=
      lt_of_not_ge fun t => bad ⟨f,g,df,t⟩
    have := slice_rank (slice J f) g
    omega
  obtain ⟨K,k,t,y⟩ := six_plane J d' ht ht' small
  have sub := rev_mono k
  rw [show J = rev H from rfl,rev_rev] at sub
  exact ⟨rev K,sub,(dim_rev K).symm ▸ t,y⟩

theorem has_six (rep : Formula H h a b) (wh : width H = 4) (ht : height H = 3)
    {L : Space} (sub : L ≤ H) (big : 6 ≤ finrank F L) (thin : width L ≤ 2) :
    28 ≤ Fintype.card I := by
  have wh' := width_mono sub
  have ht' := (height_mono sub).trans ht.le
  have w : width L = 2 := by
    by_contra! bad
    have := (rectangle L).trans (Nat.mul_le_mul (by omega : width L ≤ 1) ht')
    omega
  have hh : 2 ≤ height L := by
    have := (rectangle L).trans (Nat.mul_le_mul_right _ thin)
    omega
  obtain ⟨k,cost,rate⟩ := flipped_rate (by omega : 3 ≤ finrank F L) w hh
  have charge := rate.2.2.2.2.2.2.2.2.2.1 big
  obtain ⟨s,f,form,del⟩ := Costing.shorten sub rep
  have q := cost _ _ _ _ form
  rw [Fintype.card_coe] at q
  omega

theorem wide26 (H : Space) (d : finrank F H = 8) (wh : width H = 4) (ht : height H = 3) :
    Cost H 26 := by
  intro I inst h a b rep
  rcases alternative d wh ht with pair | ⟨L,p,q,r⟩
  · exact free_lower rep d ht wh pair
  exact le_trans (by decide : 26 ≤ 28) (has_six rep wh ht p q r)
end

end Audit43.Binary.Eight.Early.EightPlus
end

-- DualSixPivots
/-! A plane on fifteen is impossible by pricing its larger neighbour.
No case analysis of the projected messages is needed. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal
open WideGrowth Weak Weak.Fifteen Boundary

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

variable {c : M →ₗ[F] (I → F)} {S : Finset I}

private theorem short_side (r : Strong a b c) (size : S.card = 15 ∨ S.card = 17)
    (w : width (away a S) ≤ 2) (bh : finrank F (away b Sᶜ) ≤ 2) :
    S.card + 2 * finrank F (away a S) ≤ 25 := by
  by_contra! big
  obtain ⟨T,t,sub⟩ := trim (off_fit a S)
  have f : Fits a (away a S) T := fun x m => on_actual t ⟨x,m⟩
  have lo := r.five25 f (.inl w) (by omega)
  have d6 := ((block_table r.exact r.n).1 _ _ f (.inl w)).sixth
  have n := r.n
  have q := card_compl S
  have eq : T = Sᶜ := Finset.eq_of_subset_of_card_le sub (by omega)
  subst T
  have w2 : width (away a S) = 2 := by
    have := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have h3 : 3 ≤ height (away a S) := by
    have := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ w)
    omega
  have ccap := (neighbour_caps r.exact f).2
  have thin := r.cycle.thin19 (off_fit c Sᶜ) (.inl (by omega))
  rw [compl_compl] at thin
  obtain ⟨k,price,rate⟩ := flipped_rate (H:=away a S) (by omega) w2 (by omega)
  unfold Rate at rate
  have charge := actual_cost r.exact price t
  have := (rectangle (away c Sᶜ)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem Strong.six_pivots (r : Strong a b c) {u : V} {P : Submodule F V}
    (size : S.card = 15 ∨ S.card = 17) (dp : finrank F P = 2) (g : Along a c u P S) :
    31 ≤ S.card + 2 * finrank F (away c S) ∧ height (away c S) = 3 := by
  have n := r.n
  have l := g.budget
  have w : width (away a S) ≤ 2 := by have := g.small_width; omega
  have card := card_compl S
  have k := (block_table r.exact n).1 _ _ (off_fit a S) (.inl w)
  have y := k.sixth
  have x := k.seventh
  have h : height (away c S) = 3 := by
    by_contra bad
    have := g.large_height
    have e := (block_table r.exact n).2.2 _ _ (off_fit c S) (.inr (by omega))
    have := e.sixth
    have := e.seventh
    omega
  have cap := (neighbour_caps r.exact.cycle.cycle (off_fit c S)).2
  have small := r.thin19 (off_fit b Sᶜ) (.inl (by omega))
  rw [compl_compl] at small
  have := short_side r size w (by omega)
  exact ⟨by omega,h⟩

theorem Setting.eight28 (r : Setting a b c) (fit : Fits c H S)
    (d : 8 ≤ finrank F H) (h : height H ≤ 3) : 28 ≤ S.card := by
  by_contra! bad
  obtain ⟨lo,high,narrow,ht⟩ := r.eight_high fit (by omega) d h
  have w : width H = 4 := by have := (Eighteen.area H).1;omega
  have k : finrank F H = 8 := by omega
  have p := (containing_cost r.exact.cycle.cycle (EightPlus.wide26 H k w ht) fit).2
  have up := (neighbour_caps r.exact.cycle.cycle fit).2
  have q := r.thin19 (off_fit b S) (.inl (by omega))
  rw [card_compl] at q
  have := r.n
  omega

theorem Strong.lower16 (r : Strong a b c) (v : V) (hv : v ≠ 0) :
    Lower (b.comp (ruling v)) 2 16 := by
  intro P p Q q
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ Q := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (q x i f)
  apply le_trans _ (card_le_card sub)
  have lo := r.lower15 v hv P p S (on_actual s)
  by_contra! sm
  have g := ruling_neighbours r.exact hv (P:=P) (by rw [p]; decide) s
  obtain ⟨z,high⟩ := r.six_pivots (.inl (by omega)) p g
  have := r.eight28 (off_fit c S) (by omega) high.le
  rw [card_compl] at this
  have := r.n
  omega

theorem Strong.planes16 (r : Strong a b c) (v : V) (hv : v ≠ 0) :
    Lower (b.comp (ruling v)) 2 16 ∧ Lower (b.comp (imageRuling v)) 2 16 := by
  rw [← flip_row]
  exact ⟨r.lower16 v hv,r.back.lower16 v hv⟩

end Audit43.Binary.Eight.Early.Edge
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Sixteen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open NextFull
open NextFull (checks)
open Edge Geo RowEnd Boundary Finset SquareGrowth WideGrowth

-- LineFive
/-! An image line of dimension two leaves at most five opposite dimensions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

theorem row_five (r : Strong a b c) (f : Fits b K S) (w : width K ≤ 1)
    (d : 2 ≤ finrank F K) : finrank F (away a S) ≤ 5 := by
  obtain ⟨L,l,t⟩ := take_dim K d
  obtain ⟨v,nv,Q,p,i⟩ := row_rep L ((width_mono l).trans w) (by omega)
  let h := (b.comp (ruling v)).domRestrict Q
  let T := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h T := fun i => by simp [T]
  have sub : T ⊆ S := by
    intro j m
    obtain ⟨x,y⟩ := (s j).mp m
    exact of_not_not fun z => y (f _ (l (i x)) j z)
  apply (Submodule.finrank_mono (off_le a sub)).trans
  have lo := r.lower16 v nv Q (p.trans t) T (on_actual s)
  have q := (ruling_neighbours r.exact nv (P:=Q) (by omega) s).small_width
  have n := r.n
  have u := ((block_table r.exact n).1 _ _ (off_fit a T) (.inl (by omega))).sixth
  rw [card_compl] at u
  omega

theorem line_rate (r : Strong a b c) (f : Fits c K S) (w : height K ≤ 1)
    (d : 2 ≤ finrank F K) :
    11 ≤ 4 * width K + charge a K S ∧ (3 ≤ finrank F K → 20 ≤ S.card) := by
  have t := r.back.next.next
  have g := fits_flip f
  have y : 2 ≤ finrank F (rev K) := by rwa [dim_rev]
  have z := row_five t g w y
  rw [flip_dim] at z
  have := exact_charge r.exact.cycle.cycle f
  refine ⟨by omega,fun m => ?_⟩
  obtain ⟨L,l,k⟩ := take_dim (rev K) (show 3 ≤ finrank F (rev K) by rwa [dim_rev])
  obtain ⟨v,nv,Q,p,i⟩ := row_rep L ((width_mono l).trans w) (by omega)
  exact t.lower20 t.ac v nv Q (p.trans k) S (fun x => g _ (l (i x)))
end

-- LinePrice
/-! Both charges on an image line in a restricted formula. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

variable {h : Z →ₗ[F] (I → F)}

def Retained (h : Z →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ K : Space, ∀ l : K ≤ Z, height K ≤ 1 → 2 ≤ finrank F K →
    ∀ s, IsSupport (h.comp (Submodule.inclusion l)) s →
      11 ≤ 4 * width K + charge a K s ∧ (3 ≤ finrank F K → 15 ≤ s.card)

theorem support_pay (rep : Formula Z h a b) (le : K ≤ Z)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) S)
    {n : ℕ} (price : Cost K n) :
    n + charge a K S + finrank F ((readAt S).comp (Costing.gap K b)).range ≤
      S.card := by
  let k := h.comp (Submodule.inclusion le)
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  let g := (readAt S).comp k
  let f := (readAt S).comp a
  let j := (readAt S).comp b
  let xx := (readAt S).comp (a.comp (pack K))
  let yy := (readAt S).comp (Costing.gap K b)
  have act : ∀ i : S, ∃ z, g z i ≠ 0 := fun i => (sup i).mp i.property
  have sh := short_identity rk sup
  have zero (z x y) : tri (g z) (xx x) (j y) = 0 :=
    (sh z _ y).symm.trans (vanish K z x y)
  have other (z x y) : tri (g z) (f x) (yy y) = 0 := by
    change tri (g z) (f x) (j (transpose4 (pack (rev K) y))) = 0
    rw [← show trABC _ _ _ = tri (g z) (f x) (j _) from sh z x _,trace_reverse,trace_cycle]
    exact vanish (rev K) ((turn K).symm z) y (transpose4 x)
  obtain ⟨t,f',j',size,del⟩ := two_sided_elimination g f j xx yy act zero other
    (fun z p q => zero z p (transpose4 (pack (rev K) q)))
  have bound := price t ((readAt t).comp g) ((readAt t).comp f') ((readAt t).comp j')
    (fun z v w => by
      rw [show trABC _ _ _ = tri (g z) (f v) (j w) from sh z v w,del]
      exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => g z i * f' v i * j' w i))
  rw [Fintype.card_coe] at size bound
  unfold xx yy at size
  unfold charge
  omega
end

-- LineProjection
/-! Counting the projection on a repeated image direction at charge one. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

variable {h : Z →ₗ[F] (I → F)}

theorem image_gap17 (rep : Formula Z h a b) (cap : Fintype.card I ≤ 17)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z = 2)
    (hold : Retained h a) (le : K ≤ Z) (one : height K = 1)
    (dk : 2 ≤ finrank F K) : False := by
  obtain ⟨u,hu,nu⟩ : ∃ u ∈ orth (rev K), u ∉ orth (rev Z) := by
    by_contra! no
    have l : orth (rev K) ≤ orth (rev Z) := fun u h => no u h
    have f := Submodule.finrank_mono l
    have e := dims (rev K)
    have g := dims (rev Z)
    unfold height at *
    omega
  let R := (evaluate (rev Z) u).range
  let L := rev (slice (rev Z) u)
  have span : L ≤ Z := by simpa only [rev_rev] using rev_mono (slice_le (rev Z) u)
  have mem : u ∈ orth (rev L) := by rw [show rev L = slice (rev Z) u from rev_rev _]; exact in_slice_orth _ _
  have lht : height L ≤ 1 := by
    have := slice_width nu
    change width (rev Z) = 2 at ht
    unfold L height
    rw [rev_rev]
    omega
  have sub : rev K ≤ slice (rev Z) u :=
    fun _ m => mem_slice.mpr ⟨rev_mono le m,mem_orth.mp hu _ m⟩
  have low : 2 ≤ finrank F L := by
    unfold L
    rw [dim_rev]
    exact le_trans (by rwa [dim_rev]) (Submodule.finrank_mono sub)
  have count : finrank F R + finrank F L = 4 := by
    unfold R L
    rw [dim_rev,slice_rank,dim_rev,d]
  have high : 1 ≤ finrank F R := by
    by_contra! bad
    exact nu (LinearMap.mem_ker.mpr (LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (show finrank F R = 0 by omega))))
  have re (r : R) : ∃ z : Z, rowAction u z.val = r.val := by
    obtain ⟨x,e⟩ := r.property
    refine ⟨turn Z x,?_⟩
    rw [← e]
    ext j
    change ∑ k, u k * x.val j k = ∑ k, x.val j k * u k
    simp only [mul_comm]
  let k := h.comp (Submodule.inclusion span)
  let s := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have sup : IsSupport k s := fun i => by simp [s,k]
  obtain ⟨big,more⟩ := hold L span lht low s sup
  have price := local_pays rep span sup (flat L)
  have both := support_pay rep span sup (flat L)
  let f := (readAt s).comp (b.comp (ruling u))
  have sub : f.range ≤ ((readAt s).comp (Costing.gap L b)).range := by
    rintro _ ⟨v,rfl⟩
    let q := fun j => v j • (⟨u,mem⟩ : orth (rev L))
    have eq : ruling u v = transpose4 (pack (rev L) q) := by ext; rfl
    exact ⟨q,by change _ = readAt s (b (ruling u v)); rw [eq]; rfl⟩
  have rk := Submodule.finrank_mono sub
  have eq := f.finrank_range_add_finrank_ker
  rw [vdim] at eq
  have yy : 3 ≤ finrank F f.ker := by omega
  have dead (y : f.ker) (i) (hi : i ∈ s) : b (ruling u y.val) i = 0 :=
    congrFun (LinearMap.mem_ker.mp y.property) ⟨i,hi⟩
  have use := rectangle_misses rep R re f.ker dead
  have aux {m : ℕ} (z : m ≤ finrank F f.ker * finrank F R) : m + s.card ≤ Fintype.card I :=
    (Nat.add_le_add_right z s.card).trans use
  by_cases sz : 3 ≤ finrank F L
  · have q := aux (Nat.mul_le_mul yy high)
    have := more sz
    omega
  have t : 2 ≤ finrank F R := by omega
  have q := aux (Nat.mul_le_mul yy t)
  have plus : 4 ≤ finrank F f.ker → 8 + s.card ≤ Fintype.card I :=
    fun e => aux (Nat.mul_le_mul e t)
  omega
end

-- LineEnd
/-! Seventeen products are insufficient when the original line charges survive. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

variable {h : Z →ₗ[F] (I → F)}

theorem no17 (rep : Formula Z h a b) (cap : Fintype.card I ≤ 17)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z = 2)
    (hold : Retained h a) : False := by
  apply contains_plane rep cap d w ht.le
  intro K le pl
  have op := ruling_dims pl
  have bound := cut le (n:=20) op.2
  obtain ⟨v,P,nv,dp,e|e⟩ := pl
  · have wk := (ruling_size nv dp e).1
    have := bound (by omega) I _ _ _ rep
    omega
  have rt : rev K = ((ruling v).domRestrict P).range := by
    rw [e]
    ext x
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,by ext; exact mul_comm _ _⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,by ext; exact mul_comm _ _⟩
  have hk : height K = 1 := (ruling_size nv dp rt).1
  have inj : Function.Injective ((ruling v).domRestrict P) := by
    obtain ⟨j,nj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! no; exact nv (funext no)
    intro x y hx
    ext i
    exact mul_right_cancel₀ nj (congrFun (congrFun hx i) j)
  apply image_gap17 rep cap d w ht hold le hk
  rw [← dim_rev K,rt,LinearMap.finrank_range_of_inj inj,dp]
end

-- LineKeep
/-! A single choice of pivots preserves the first charge on every subspace. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {Z K : Space}

open Weak Weak.Fifteen TableProof ShortFour
variable {P : Submodule F V} {J : Finset I} {H : Space} {x : M}

variable {D : Finset S}

omit [Fintype I] in
theorem keep_inputs (s : IsSupport (c.domRestrict Z) S) (l : K ≤ Z)
    (t : IsSupport (c.domRestrict K) T)
    (priv : ∀ i : D, ∃ w : S → F, (∀ j : D, w j = if j = i then 1 else 0) ∧
        ∀ (z : Z) x, tri (readAt S (c z.val)) (readAt S (a x)) w = 0)
    {q : Finset ↥(Dᶜ)}
    (onQ : ∀ z : Z, z.val ∈ K → onSet q (surviving c Z S Dᶜ z)) :
    charge a K T ≤ charge ((readAt Dᶜ).comp ((readAt S).comp a)) K q := by
  let f := (readAt T).comp (a.comp (pack K))
  let g := (readAt q).comp (((readAt Dᶜ).comp ((readAt S).comp a)).comp (pack K))
  have ker : g.ker ≤ f.ker := by
    intro v mv
    apply LinearMap.mem_ker.mpr
    funext i
    obtain ⟨y,ny⟩ := (t i).mp i.property
    let z : Z := ⟨y.val,l y.property⟩
    let j : S := ⟨i.val,(s i.val).mpr ⟨z,ny⟩⟩
    have off (k : S) (nk : k ∉ D) (u : c z.val k ≠ 0) : a (pack K v) k = 0 := by
      let a' : ↥(Dᶜ) := ⟨k,mem_compl.mpr nk⟩
      have m : a' ∈ q := of_not_not fun t => u (onQ z y.property a' t)
      exact congrFun (LinearMap.mem_ker.mp mv) ⟨a',m⟩
    change a (pack K v) j = 0
    by_cases h : j ∈ D
    · obtain ⟨w,e,p⟩ := priv ⟨j,h⟩
      have a' := p z (pack K v)
      unfold tri at a'
      rw [sum_eq_single_of_mem j (mem_univ _)] at a'
      · have v' : w j = 1 := (e ⟨j,h⟩).trans (ite_eq_left rfl)
        rw [v',mul_one] at a'
        exact (mul_eq_zero.mp a').resolve_left ny
      intro k _ ne
      by_cases m : k ∈ D
      · have wk : w k = 0 := (e ⟨k,m⟩).trans (ite_eq_right fun e => ne (congrArg Subtype.val e))
        rw [wk,mul_zero]
      change c z.val k * a (pack K v) k * _ = 0
      by_cases a' : c z.val k = 0
      · rw [a',zero_mul,zero_mul]
      rw [off _ m a',mul_zero,zero_mul]
    exact off _ h ny
  have := Submodule.finrank_mono ker
  have := f.finrank_range_add_finrank_ker
  have := g.finrank_range_add_finrank_ker
  change finrank F f.range ≤ finrank F g.range
  omega
end

end Audit43.Binary.Eight.Early.Sixteen
end
