import BinaryMM.C37TenSupport

/-!
# 38. Small spaces and the remaining messages
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- LowPins
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Ready
variable (r : Ready a b c)
include r

theorem pins (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (long : 28 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (sub : U ⊆ Sᶜ) (len : 23 ≤ U.card) :
    finrank F ↥(intoP P ⊓ away b U) ≤ 2 := by
  have h := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have cap : intoP P ⊓ away b U ≤ intoP P ⊓ part b S := by
    intro x hx
    refine ⟨hx.1,away_iff.mpr ?_⟩
    intro i mi
    by_contra nz
    let J := Sᶜ.filter fun i => b x i ≠ 0
    have j : Joint b P S J := Joint.single hx.1 (by simp [J])
    have ne : J.Nonempty := ⟨i,mem_filter.mpr ⟨mi,nz⟩⟩
    have sm := card_le_card (show U ⊆ (S ∪ J)ᶜ from by
      intro t m
      rw [mem_compl,mem_union]
      exact fun y => y.elim (mem_compl.mp (sub m)) fun n => (mem_filter.mp n).2
        (away_iff.mp hx.2 t m))
    have := remaining r.exact r.n hu dp (on_actual s) h long zh j ne
    omega
  rw [zero_messages_of r.exact hu (on_actual s) zh] at cap
  exact (Submodule.finrank_mono cap).trans_eq
    ((LinearMap.finrank_range_of_inj (ruling_inj hu P)).trans dp)

theorem below_seven (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (lo : 12 ≤ S.card) : finrank F (away a S) ≤ 6 := by
  have h := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have k := r.below_eight hu dp s
  by_contra! g
  have a1 := h.budget
  obtain ⟨q,w⟩ := r.inner hu dp (on_actual s) (by omega)
  have a2 := ((block_table r.exact r.n).1 _ _ (off_fit a S) (.inl w.le)).seventh g
  have n := r.n
  have l := card_compl S
  have zh : 3 ≤ height (away c S) := by
    by_contra! small
    have := ((block_table r.exact r.n).2.2 _ _ (off_fit c S) (.inr (show height (away c S) ≤ 2 by omega))).eighth
    omega
  apply r.min_seven (T:=Sᶜ) (by omega) (by rw [part,compl_compl]; omega) (by rwa [part,compl_compl])
  intro U sub len
  rw [part,compl_compl]
  change finrank F ↥(intoP (orth (away a S)) ⊓ away b U) ≤ 2
  rw [← q]
  exact r.pins hu dp s (by omega) zh sub (by omega)

end Ready
end

-- LowTerms
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

def Twelve (a : M →ₗ[F] (I → F)) :=
  ∀ u, u ≠ 0 → Lower (a.comp (ruling u)) 2 12 ∧ Lower (a.comp (imageRuling u)) 2 12

structure Base (a b c : M →ₗ[F] (I → F)) : Prop extends Ready a b c where
  twelveA : Twelve a
  twelveB : Twelve b
  twelveC : Twelve c

namespace Base

theorem cycle (r : Base a b c) : Base b c a :=
  ⟨r.toReady.cycle,r.twelveB,r.twelveC,r.twelveA⟩

theorem reverse (r : Base a b c) :
    Base (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) := by
  have aux {y : M →ₗ[F] (I → F)} (l : Twelve y) : Twelve (y.comp transpose4) := by
    intro v nv
    rw [flip_row,flip_col]
    exact (l v nv).symm
  exact ⟨r.toReady.reverse,aux r.twelveC,aux r.twelveB,aux r.twelveA⟩

theorem large22 (r : Base a b c) (w : width H ≤ 1) (fit : Fits b H S)
    (d : 2 ≤ finrank F H) : 22 ≤ S.card + finrank F (away c S) := by
  obtain ⟨L,sub,m⟩ := take_dim H d
  obtain ⟨v,nv,Q,q,h⟩ := row_rep L ((width_mono sub).trans w) (by omega)
  let y := (b.comp (ruling v)).domRestrict Q
  let T := univ.filter fun i => ∃ x, y x i ≠ 0
  have p : IsSupport y T := fun i => by simp [T]
  have t : T ⊆ S := by
    intro i mi
    obtain ⟨x,hx⟩ := (p i).mp mi
    exact of_not_not fun z => hx (fit _ (sub (h x)) _ z)
  have := ((ruling_neighbours r.exact nv (P:=Q) (by omega) p).shorten t).2
  have := r.below_seven nv (q.trans m) p ((r.twelveB v nv).1 Q (q.trans m) T (on_actual p))
  omega

end Base

structure TwelveCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S : Finset I)
    : Prop extends Base a b c where
  nz : u ≠ 0
  dim : finrank F P = 2
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  size : S.card = 12

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem along : Along a c u P S :=
  ruling_neighbours f.exact f.nz (show 0 < finrank F P by rw [f.dim]; decide) f.supp

theorem sizes : finrank F (away a S) = 6 ∧ finrank F (away c S) = 10 ∧
    width (away a S) = 2 ∧ height (away c S) = 3 ∧ Sᶜ.card = 30 ∧
    finrank F (messages b P S).range = 6 := by
  have n := f.n
  have size := f.size
  have x := f.below_seven f.nz f.dim f.supp (by omega)
  have y := f.along.budget
  have h := f.along.large_height
  have z := (rectangle (away c S)).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  have w := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ h)
  have wide : width (away c S) = 4 := by have := (Eighteen.area (away c S)).1; omega
  have t := (neighbour_caps f.exact.cycle.cycle (off_fit c S)).2
  have lo := f.toReady.neighbours21 (H:=away b Sᶜ) (by omega) (off_fit b Sᶜ)
  rw [compl_compl] at lo
  have l := card_compl S
  have e := (containing_cost f.exact.cycle.cycle
      (Weak.all_wide wide27 _ (by omega) wide h) (off_fit c S)).2
  have a1 := f.along.small_width
  have a2 := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have dp := f.dim
  have rank := messages_dim f.exact f.nz f.supp (by omega)
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
end TwelveCase
end

-- LowDistance
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem thirty : Sᶜ.card = 30 := f.sizes.2.2.2.2.1

theorem three : height (away c S) = 3 := f.sizes.2.2.2.1

theorem two : width (away a S) = 2 := f.sizes.2.2.1

theorem six : finrank F (away a S) = 6 := f.sizes.1

theorem ten : finrank F (away c S) = 10 := f.sizes.2.1

theorem narrow (sub : T ⊆ Sᶜ) : width (part a T) ≤ 2 := by
  apply (width_mono (part_le a sub)).trans
  rw [part,compl_compl,f.two]

theorem secure (sub : T ⊆ Sᶜ) (lo : 23 ≤ T.card) (w : width (part a T) = 2) :
    finrank F (away b T) ≤ 2 := by
  have h := f.pins f.nz f.dim f.supp (by rw [f.thirty]; decide) f.three.ge sub lo
  rwa [inf_eq_right.mpr (into_original f.exact f.dim f.along sub w.ge)] at h

theorem project_low {L : Space} (inc : L ≤ intoP P) :
    Lower (project b L Sᶜ).range.subtype 1 8 := by
  intro U d W l
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun z => by rw [z,finrank_bot] at d; omega)
  obtain ⟨y,hy⟩ := x.property
  let J := univ.filter fun i => i ∉ S ∧ b y.val i ≠ 0
  have j : Joint b P S J := Joint.single (inc y.property) (fun i => by simp [J])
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
  have hi := remaining f.exact f.n f.nz f.dim (on_actual f.supp) f.along
    (by rw [f.thirty];decide) f.three.ge j ne
  rw [card_compl,card_union_of_disjoint j.disjoint] at hi
  have size := f.thirty
  rw [card_compl] at size
  have := (card_le_card sub).trans card_image_le
  omega

theorem scarce (ts : T ⊆ Sᶜ) (lo : 19 ≤ T.card)
    (inc : away b T ≤ intoP P) : finrank F (away b T) ≤ 3 := by
  have dim := project_balance b (away b T) Sᶜ
  have ker := zero_messages_of f.exact f.nz (on_actual f.supp) f.three.ge
  have sub : away b T ⊓ away b Sᶜ ≤ intoP P ⊓ part b S := inf_le_inf inc le_rfl
  have small := Submodule.finrank_mono sub
  rw [ker,LinearMap.finrank_range_of_inj (ruling_inj f.nz P),f.dim] at small
  let L := (project b (away b T) Sᶜ).range
  by_contra! bad
  have big : 2 ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L big
  have low : Lower L.subtype 2 12 :=
    next_lower (f.project_low inc) (by intro m l t; change m ≤ 3 * (m - 8) at t; omega)
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ T
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : 12 ≤ W.card := by
    apply cut
    intro x i hi
    obtain ⟨y,hy⟩ := x.val.property
    change x.val.val i = 0
    rw [← hy]
    exact away_iff.mp y.property i.val (of_not_not fun h => hi
      (mem_filter.mpr ⟨mem_univ _,h⟩))
  have m : W.image Subtype.val ⊆ Sᶜ \ T := by
    intro i h0
    obtain ⟨x,m,rfl⟩ := mem_image.mp h0
    exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp m).2⟩
  have bound := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset ts,f.thirty] at bound
  omega

end TwelveCase
end

-- LowFar
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem need22 (sub : T ⊆ Sᶜ) (d : 4 ≤ finrank F (part a T)) : 22 ≤ T.card := by
  have w := f.narrow sub
  have q : Fits a (part a T) T := inside_fit a _
  have lo := f.four q (.inl w) d
  by_contra! low
  have wide : 2 ≤ width (part a T) := by
    by_contra! no
    have := f.toReady.cycle.cycle.thin q (by omega) d
    omega
  have := f.edge q w d (by omega)
  have := f.scarce sub (by omega) (into_original f.exact f.dim f.along sub wide)
  omega

theorem need26 (sub : T ⊆ Sᶜ) (d : 5 ≤ finrank F (part a T)) : 26 ≤ T.card := by
  have l := f.thirty
  exact f.pin_iff Sᶜ (f.narrow (Subset.refl _)) (by omega) (fun _ p _ => f.secure p (by omega))
    sub (f.narrow sub) d

theorem need29 (sub : T ⊆ Sᶜ) (d : 6 ≤ finrank F (part a T)) : 29 ≤ T.card := by
  have w := f.narrow sub
  have q := (block_table f.exact f.n).1 _ _ (inside_fit a T) (.inl w)
  by_contra! small
  have w' : width (part a T) = 2 := by
    have := (rectangle (part a T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have six := q.sixth d
  have sev : 7 ≤ finrank F (part a T) → 29 ≤ T.card := q.seventh
  exact f.min_six (by omega) (by omega) w' (fun _ p _ => f.secure (p.trans sub) (by omega))

theorem four_pair {J : Finset I} (j : Joint b P S J) (e : J.card = 8) :
    finrank F (away a (S ∪ J)) = 4 ∧ finrank F (away c (S ∪ J)) = 4 ∧
    loss a S J = 2 := by
  obtain ⟨wa,hc,y,z⟩ := j.losses_of f.exact f.nz (on_actual f.supp) f.along.orthogonal f.dim
    (card_pos.mp (by omega))
  have d := f.five (off_fit a (S ∪ J)) (.inl wa)
  have k := f.toReady.cycle.cycle.five (off_fit c (S ∪ J)) (.inr hc)
  have n : (S ∪ J)ᶜ.card = 22 := by
    have h := f.thirty
    rw [card_compl] at h
    rw [card_compl,card_union_of_disjoint j.disjoint]
    omega
  have := f.ten
  have := f.six
  omega

end TwelveCase
end

-- LowGap
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary
theorem Ready.no_square (r : Ready a b c) (fit : Fits b H S)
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
end

-- LowNarrow
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem basis22 (sub : T ⊆ Sᶜ) (len : T.card = 22) (d : 4 ≤ finrank F (part a T)) :
    IsSupport (a.domRestrict (part a T)) T ∧ width (part a T) = 2 ∧
    finrank F (part a T) = 4 ∧ finrank F (away b T) ≤ 3 := by
  let H := part a T
  have w := f.narrow sub
  have w' : width H = 2 := by
    have h := f.toReady.cycle.cycle.thin (H:=H) (inside_fit a T)
    change width (part a T) = 2
    unfold H at h
    omega
  have v := f.need26 sub
  have b' := f.scarce sub (by omega) (into_original f.exact f.dim f.along sub w'.ge)
  refine ⟨?_,w',by omega,b'⟩
  obtain ⟨W,s,p⟩ := trim (inside_fit a T)
  have eq : part a T = part a W := le_antisymm
    (in_short (show Fits a (part a T) W from fun x hx => on_actual s ⟨x,hx⟩)) (part_le a p)
  have y := f.need22 (p.trans sub) (eq ▸ d)
  have := eq_of_subset_of_card_le p (by omega)
  subst W
  exact s

theorem height22 (sub : T ⊆ Sᶜ) (len : T.card = 22) (d : 4 ≤ finrank F (part a T)) :
    height (part a T) = 4 := by
  obtain ⟨s,w,_,few⟩ := f.basis22 sub len d
  have fit : Fits a (part a T) T := inside_fit a _
  have n := f.n
  have h : 3 ≤ height (part a T) := by
    by_contra! sm
    have := f.toReady.cycle.cycle.no_square fit w.le (by omega) d
    omega
  have cw := (neighbour_caps f.exact fit).2
  have dim : finrank F (away a Tᶜ) = 4 := (f.basis22 sub len d).2.2.1
  have q := (f.toReady.cycle.neighbours21 (H:=away c T) (by omega) (off_fit c T)).2
  rw [card_compl] at q
  obtain ⟨k,price,r⟩ := flipped_rate (H:=part a T) (by omega) w (by omega)
  have cost := actual_cost f.exact price s
  have use := r.2.2.2.2.2.2.1 d h
  have := (Eighteen.area (part a T)).2
  omega

theorem basis23 (sub : T ⊆ Sᶜ) (len : T.card = 22) (d : 4 ≤ finrank F (part a T)) :
    finrank F (away b T) = 3 ∧
    echoes b (part a T) T = Binary.allowed (front a (part a T) T) (relations c T) := by
  obtain ⟨s,w,dim,few⟩ := f.basis22 sub len d
  have hh := f.height22 sub len d
  obtain ⟨v,u⟩ := f.gap s hh w dim len.le
  have k : FullFive.Local a b c (part a T) T := ⟨f.exact,f.n,w,s⟩
  have := k.dim
  exact ⟨by omega,Submodule.eq_of_le_of_finrank_le (Edge.echo_allowed k) (by omega)⟩
end TwelveCase
end

-- LowEight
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

theorem packed {H : Space} (sub : H ≤ away a S) (w : width H = 2) :
    (pack H).range = intoP P := by
  have q : P = orth H := by
    refine Submodule.eq_of_le_of_finrank_le (f.along.orthogonal.trans (orth_anti sub)) ?_
    have e := Costing.dims H
    rw [w] at e
    rw [f.dim]
    exact Nat.le_of_add_le_add_left (a:=2) e.le
  rw [q]
  rfl

theorem minimum (j : Joint b P S J) (ne : J.Nonempty) : 8 ≤ J.card := by
  have h := remaining f.exact f.n f.nz f.dim (on_actual f.supp) f.along
    (by rw [f.thirty];decide) f.three.ge j ne
  have t := f.thirty
  rw [card_compl] at t
  rw [card_compl,card_union_of_disjoint j.disjoint] at h
  omega

theorem next_word (m : x ∈ intoP P) (on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0)
    (j : J.card = 8) :
    ∃ y ∈ intoP P, ∃ i ∈ Edge.tail S J, b y i ≠ 0 ∧
      ((Edge.tail S J).filter fun i => b y i ≠ 0).card ≤ 4 := by
  have pair := Joint.single m on
  let T := Edge.tail S J
  have sub : T ⊆ Sᶜ := compl_subset_compl.mpr subset_union_left
  have len : T.card = 22 := by
    have t := f.thirty
    rw [card_compl] at t
    rw [show T = (S ∪ J)ᶜ from rfl,card_compl,card_union_of_disjoint pair.disjoint]
    omega
  have d : finrank F (part a T) = 4 := by
    rw [part,show (Tᶜ) = S ∪ J from compl_compl _]
    exact (f.four_pair pair j).1
  obtain ⟨s,w,_,_⟩ := f.basis22 sub len d.ge
  obtain ⟨v,eq⟩ := f.basis23 sub len d.ge
  have k : FullFive.Local a b c (part a T) T := ⟨f.exact,f.n,w,s⟩
  have count := k.dim
  rw [eq] at count
  by_contra! bad
  apply f.forbid s len.le w.le d (f.height22 sub len d.ge) (by omega)
  intro y u n U t
  rw [← eq] at u
  obtain ⟨p,rfl⟩ := u
  let z := pack (part a T) p
  have q : z ∈ intoP P := by
    rw [← f.packed Edge.Core.sub_alt w]
    exact LinearMap.mem_range_self _ _
  obtain ⟨i,m'⟩ := Function.ne_iff.mp n
  have h := bad z q i.val i.property m'
  apply (Nat.succ_le_of_lt h).trans
  apply (card_le_card ?_).trans (card_image_le (f:=Subtype.val))
  intro i hi
  obtain ⟨m,q⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨⟨i,m⟩,of_not_not fun r => q (t _ r),rfl⟩

end TwelveCase
end

-- LowLift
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

theorem decompose (m : x ∈ intoP P) (on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0)
    (j : J.card = 8) (n : y ∈ intoP P) (non : ∃ i ∈ Edge.tail S J, b y i ≠ 0) :
    let U := (Edge.tail S J).filter fun i => b y i ≠ 0
    let W := J.filter fun i => b y i ≠ 0
    4 ≤ U.card ∧ (U.card ≤ 4 → W.card = 4) ∧
    Joint b P S (U ∪ W) ∧ Joint b P S (U ∪ (J \ W)) ∧ Disjoint U J := by
  intro U W
  have ne : U.Nonempty := by
    obtain ⟨i,mi,bi⟩ := non
    exact ⟨i,mem_filter.mpr ⟨mi,bi⟩⟩
  have dis : Disjoint U J := by
    apply disjoint_left.mpr
    intro i mi ni
    exact mem_compl.mp (mem_filter.mp mi).1 (mem_union_right _ ni)
  have t1 (i : I) : i ∈ U ∪ W ↔ i ∉ S ∧ b y i ≠ 0 := by
    by_cases v : i ∈ J
    · simp [W,v,U,Edge.tail,(on i).mp v |>.1]
    simp [U,W,Edge.tail,v]
  have t2 (i : I) : i ∈ U ∪ (J \ W) ↔ i ∉ S ∧ b (x+y) i ≠ 0 := by
    by_cases v : i ∈ J
    · obtain ⟨a,b'⟩ := (on i).mp v
      rcases binary_scalar (b y i) with e|e <;>
        simp [U,W,Edge.tail,v,a,e,(binary_scalar _).resolve_left b',show (1:F) + 1 = 0 by decide]
    by_cases l : i ∈ S
    · simp [U,W,Edge.tail,v,l]
    have z : b x i = 0 := of_not_not fun q => v ((on i).mpr ⟨l,q⟩)
    simp [U,W,Edge.tail,v,l,z]
  have sub : W ⊆ J := filter_subset _ _
  have l := Joint.single n t1
  have r := Joint.single ((intoP P).add_mem m n) t2
  have lo := f.minimum l (ne.mono subset_union_left)
  have hi := f.minimum r (ne.mono subset_union_left)
  rw [card_union_of_disjoint (dis.mono_right sub)] at lo
  rw [card_union_of_disjoint (dis.mono_right sdiff_subset),
      card_sdiff_of_subset sub] at hi
  exact ⟨by omega,by omega,l,r,dis⟩

theorem neighbouring (j : Joint b P S J) (e : J.card = 8)
    (q : W ⊆ J) (k : Joint b P S (U ∪ W)) (w : W.card = 4)
    (t : U.card = 4) (dis : Disjoint U J) :
    5 ≤ finrank F (away a (S ∪ W)) := by
  let A := away a (S ∪ J)
  let B := away a (S ∪ (U ∪ W))
  have h : finrank F A = 4 := (f.four_pair j e).1
  have l : finrank F B = 4 :=
    (f.four_pair k (by rw [card_union_of_disjoint (dis.mono_right q),t,w])).1
  have sub : A ⊔ B ≤ away a (S ∪ W) :=
    sup_le (off_le a (union_subset_union (Subset.refl _) q))
      (off_le a (union_subset_union (Subset.refl _) subset_union_right))
  have cap : finrank F (A ⊓ B : Space) ≤ 3 := by
    by_contra! high
    have le : A ⊓ B ≤ part a ((S ∪ (U ∪ J))ᶜ) := by
      rw [part,compl_compl]
      intro z mz
      apply away_iff.mpr
      intro i mi
      rcases mem_union.mp mi with p|p
      · exact away_iff.mp mz.1 _ (mem_union_left _ p)
      rcases mem_union.mp p with p|p
      · exact away_iff.mp mz.2 _ (mem_union_right _ (mem_union_left _ p))
      exact away_iff.mp mz.1 _ (mem_union_right _ p)
    have b1 := f.need22 (T:=(S ∪ (U ∪ J))ᶜ) (compl_subset_compl.mpr subset_union_left)
       ((Nat.succ_le_of_lt high).trans (Submodule.finrank_mono le))
    have b2 : Disjoint S (U ∪ J) := disjoint_union_right.mpr
      ⟨k.disjoint.mono_right subset_union_left,j.disjoint⟩
    have m := f.thirty
    rw [card_compl] at m
    rw [card_compl,card_union_of_disjoint b2,card_union_of_disjoint dis] at b1
    omega
  have := Submodule.finrank_mono sub
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

end TwelveCase
end

-- LowList
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

structure FiveCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I)
    : Prop where
  env : TwelveCase a b c u P S
  sub : T ⊆ Sᶜ
  size : T.card = 26
  dim : 5 ≤ finrank F (part a T)

theorem TwelveCase.list_of_eight (f : TwelveCase a b c u P S)
    (m : x ∈ intoP P) (on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0) (j : J.card = 8) :
    ∃ T, FiveCase a b c u P S T := by
  obtain ⟨y,n,i,k,r,hi⟩ := f.next_word m on j
  obtain ⟨t,l,v,_,d⟩ := f.decompose m on j n ⟨i,k,r⟩
  let W := J.filter fun i => b y i ≠ 0
  have sub : W ⊆ J := filter_subset _ _
  have e := Joint.single m on
  refine ⟨(S ∪ W)ᶜ,f,compl_subset_compl.mpr subset_union_left,?_,?_⟩
  · rw [card_compl,card_union_of_disjoint (e.disjoint.mono_right sub)]
    have z := f.thirty
    rw [card_compl] at z
    have w : W.card = 4 := l hi
    omega
  rw [part,compl_compl]
  exact f.neighbouring e j sub v (l hi) (le_antisymm hi t) d

namespace FiveCase
variable (g : FiveCase a b c u P S T)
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
  have := eq_of_subset_of_card_le p (g.size.le.trans (g.env.need26 (p.trans g.sub) n))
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

theorem full : height (part a T) = 4 ∧ finrank F (away b T) = 2 ∧
    finrank F (away c T) = 0 ∧ Cost (part a T) 20 := by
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
  exact ⟨by omega, by omega, by omega, weak m (by omega)⟩

end FiveCase
end

-- LowGroups
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

def cls (a : M →ₗ[F] (I → F)) (T : Finset I) (i : T) : Finset I :=
  (group (front a (part a T) T) i).image Subtype.val

theorem cls_sub (a : M →ₗ[F] (I → F)) (T : Finset I) (i : T) : cls a T i ⊆ T := by
  intro j m
  obtain ⟨y,_,rfl⟩ := mem_image.mp m
  exact y.property

theorem cls_eq (a : M →ₗ[F] (I → F)) (T : Finset I) (i : T) :
    cls a T i = original a (part a T) T {i} := by simp [cls,original,clusters]

theorem cls_self (a : M →ₗ[F] (I → F)) (T : Finset I) (i : T) : i.val ∈ cls a T i :=
  mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩,rfl⟩

theorem cls_cut (a : M →ₗ[F] (I → F)) (T : Finset I) (i : T)
    {z : M} (m : z ∈ part a T) (q : a z i.val = 0) : z ∈ part a (T \ cls a T i) := by
  apply away_iff.mpr
  intro j no
  by_cases h : j ∈ T
  · obtain ⟨y,r,rfl⟩ := mem_image.mp (show j ∈ cls a T i from
      of_not_not (fun t => mem_compl.mp no (mem_sdiff.mpr ⟨h,t⟩)))
    exact ((mem_filter.mp r).2 ⟨z,m⟩).symm.trans q
  exact away_iff.mp m _ (mem_compl.mpr h)

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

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
  have t := g.env.need22 (sdiff_subset.trans g.sub) (g.cls_dim i)
  rw [card_sdiff_of_subset (cls_sub _ _ _)] at t
  have := g.size
  omega

theorem missing : (Sᶜ \ T).card = 4 := by
  rw [card_sdiff_of_subset g.sub,g.env.thirty,g.size]

theorem minimum {y : M} (m : y ∈ intoP P)
    (nz : ∃ j ∈ T, b y j ≠ 0) (cover : ∀ j ∈ T, b y j ≠ 0 → j ∈ U) :
    4 ≤ U.card := by
  let J := Sᶜ.filter fun j => b y j ≠ 0
  have jt : Joint b P S J := Joint.single m (by simp [J])
  obtain ⟨i,p,v⟩ := nz
  have d := g.env.minimum jt ⟨i,mem_filter.mpr ⟨g.sub p,v⟩⟩
  have sub : J ⊆ U ∪ (Sᶜ \ T) := by
    intro j r
    obtain ⟨q,y⟩ := mem_filter.mp r
    by_cases t : j ∈ T
    · exact mem_union_left _ (cover _ t y)
    exact mem_union_right _ (mem_sdiff.mpr ⟨q,t⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  have := g.missing
  omega

end FiveCase
end

-- LowBlock
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

structure FourPatch (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I)
    (i : T) (x : M) : Prop where
  f : FiveCase a b c u P S T
  m : x ∈ intoP P
  hit : ∃ j ∈ T, b x j ≠ 0
  only : ∀ j ∈ T, b x j ≠ 0 → j ∈ cls a T i

namespace FourPatch
variable {i : T} (p : FourPatch a b c u P S T i x)
include p

theorem len : (cls a T i).card = 4 :=
  le_antisymm (p.f.cls_four i) (p.f.minimum p.m p.hit p.only)

theorem residual : (T \ cls a T i).card = 22 := by
  rw [card_sdiff_of_subset (cls_sub _ _ _),p.f.size,p.len]

theorem all : ∀ j, j ∈ (Sᶜ \ T) ∪ cls a T i ↔ j ∉ S ∧ b x j ≠ 0 := by
  let J := Sᶜ.filter fun j => b x j ≠ 0
  have jt : Joint b P S J := Joint.single p.m (by simp [J])
  obtain ⟨j,n,q⟩ := p.hit
  have d := p.f.env.minimum jt ⟨j,mem_filter.mpr ⟨p.f.sub n,q⟩⟩
  have sub : J ⊆ (Sᶜ \ T) ∪ cls a T i := by
    intro k r
    obtain ⟨l,t⟩ := mem_filter.mp r
    by_cases m : k ∈ T
    · exact mem_union_right _ (p.only _ m t)
    exact mem_union_left _ (mem_sdiff.mpr ⟨l,m⟩)
  have u := card_union_le (Sᶜ \ T) (cls a T i)
  rw [p.len,p.f.missing] at u
  rw [← eq_of_subset_of_card_le sub (u.trans d)]
  simp [J]

theorem size : ((Sᶜ \ T) ∪ cls a T i).card = 8 := by
  have d : Disjoint (Sᶜ \ T) (cls a T i) := by
    exact disjoint_left.mpr fun _ m e => (mem_sdiff.mp m).2 (cls_sub _ _ _ e)
  rw [card_union_of_disjoint d,p.len,p.f.missing]

omit p in
theorem tail_eq (s : T ⊆ Sᶜ) (i : T) :
    Edge.tail S ((Sᶜ \ T) ∪ cls a T i) = T \ cls a T i := by
  ext j
  have := @s j
  simp only [Edge.tail,mem_compl,mem_sdiff,mem_union] at *
  tauto

theorem tall : height (part a (T \ cls a T i)) = 4 :=
  p.f.env.height22 (sdiff_subset.trans p.f.sub) p.residual (p.f.cls_dim i)

end FourPatch
end

-- LowSingle
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

omit [Fintype I] in
theorem hyper_eq (m : K ≤ H) (d : finrank F H ≤ finrank F K + 1)
    (i : I) (act : ∃ z ∈ H, a z i ≠ 0) (p : ∀ z ∈ K, a z i = 0)
    {x : M} (n : x ∈ H) (q : a x i = 0) : x ∈ K := by
  let L := H ⊓ away a {i}
  have sub : K ≤ L := le_inf m (fun z k => away_iff.mpr (by simpa using p z k))
  have n' : L < H := by
    apply lt_of_le_not_ge inf_le_left
    intro s
    obtain ⟨z,h,t⟩ := act
    exact t (away_iff.mp (s h).2 i (mem_singleton_self _))
  have l := Submodule.finrank_lt_finrank_of_lt n'
  rw [Submodule.eq_of_le_of_finrank_le sub (by omega)]
  exact ⟨n,away_iff.mpr (by simpa using q)⟩

omit [Fintype I] in
theorem hyper_same (m : K ≤ H) (d : finrank F H ≤ finrank F K + 1)
    (i j : I) (a1 : ∃ z ∈ H, a z i ≠ 0) (a2 : ∃ z ∈ H, a z j ≠ 0)
    (p : ∀ z ∈ K, a z i = 0) (p' : ∀ z ∈ K, a z j = 0)
    {x : M} (n : x ∈ H) : a x i = a x j := by
  by_cases t : a x i = 0
  · exact t.trans (p' x (hyper_eq m d i a1 p n t)).symm
  have l : a x j ≠ 0 := fun z => t (p x (hyper_eq m d j a2 p' n z))
  exact ((binary_scalar _).resolve_left t).trans ((binary_scalar _).resolve_left l).symm

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

theorem visible : ∃ i ∈ Sᶜ \ T, ∃ z ∈ away a S, a z i ≠ 0 := by
  by_contra! h
  have l : away a S ≤ part a T := by
    intro z hz
    apply away_iff.mpr
    intro i m
    by_cases k : i ∈ S
    · exact away_iff.mp hz _ k
    exact h i (mem_sdiff.mpr ⟨mem_compl.mpr k,mem_compl.mp m⟩) z hz
  have := Submodule.finrank_mono l
  have := g.env.six
  have := g.five
  omega

end FiveCase
end

-- LowSmall
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i : T} (p : FourPatch a b c u P S T i x)
include p

theorem equal_cls (j : Joint b P S J) (e : J.card = 8)
    {v : I} (w : v ∈ Sᶜ \ T) (act : ∃ z ∈ away a S, a z v ≠ 0) (vj : v ∈ J)
    (u : U ⊆ T) (uj : U ⊆ J) (h : U.card = 4) :
    ∀ k : T, k.val ∈ U → U = cls a T k := by
  let L := away a (S ∪ J)
  have dim : finrank F L = 4 := (p.f.env.four_pair j e).1
  have d : part a T ≤ away a S := (part_le a p.f.sub).trans (by rw [part,compl_compl])
  have inc : L ≤ part a T := by
    intro z m
    apply hyper_eq d (by rw [p.f.five,p.f.env.six]) v act
    · exact fun q l => away_iff.mp l _ (mem_compl.mpr (mem_sdiff.mp w).2)
    · exact off_le a subset_union_left m
    exact away_iff.mp m _ (mem_union_right _ vj)
  have active (k : T) : ∃ z ∈ part a T, a z k.val ≠ 0 := by
    obtain ⟨z,n⟩ := p.f.board.act k
    exact ⟨z,z.property,n⟩
  intro k hk
  have sub : U ⊆ cls a T k := by
    intro l ll
    let y : T := ⟨l,u ll⟩
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    intro z
    refine hyper_same inc (by rw [dim,p.f.five]) k.val l (active k) (active y) ?_ ?_ z.property
    · intro t m; exact away_iff.mp m _ (mem_union_right _ (uj hk))
    intro t m; exact away_iff.mp m _ (mem_union_right _ (uj ll))
  exact eq_of_subset_of_card_le sub ((p.f.cls_four k).trans h.ge)

theorem small_word (n : y ∈ intoP P)
    (non : ∃ j ∈ T \ cls a T i, b y j ≠ 0) :
    let U := (T \ cls a T i).filter fun i => b y i ≠ 0
    4 ≤ U.card ∧ (U.card ≤ 4 → ∀ k : T, k.val ∈ U → U = cls a T k) := by
  intro U
  let J := (Sᶜ \ T) ∪ cls a T i
  let W := J.filter fun i => b y i ≠ 0
  have l := p.f.env.decompose p.m p.all p.size n (by rwa [tail_eq p.f.sub i])
  rw [tail_eq p.f.sub i] at l
  obtain ⟨hi,w,t,q,d⟩ := l
  refine ⟨hi,fun sm => ?_⟩
  have ud : U.card = 4 := le_antisymm sm hi
  have wd : W.card = 4 := w sm
  have ut : U ⊆ T := (filter_subset _ _).trans sdiff_subset
  have sub : W ⊆ J := filter_subset _ _
  obtain ⟨v,m,z⟩ := p.f.visible
  by_cases h : v ∈ W
  · have e : (U ∪ W).card = 8 := by rw [card_union_of_disjoint (d.mono_right sub),ud,wd]
    exact p.equal_cls t e m z (mem_union_right _ h) ut subset_union_left ud
  have n : v ∈ J \ W := mem_sdiff.mpr ⟨mem_union_left _ m,h⟩
  have e : (U ∪ (J \ W)).card = 8 := by
    rw [card_union_of_disjoint (d.mono_right sdiff_subset),ud,card_sdiff_of_subset sub,wd]
    have a : J.card = 8 := p.size
    omega
  exact p.equal_cls q e m z (mem_union_right _ n) ut subset_union_left ud

end FourPatch
end

-- LowPair
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

theorem outside_seven {D : Submodule F (I → F)} (d : 2 ≤ finrank F D)
    (lo : ∀ x ∈ D, x ≠ 0 → 4 ≤ (used x).card)
    (sep : ∀ x ∈ D, ∀ y ∈ D, x ≠ 0 → y ≠ 0 → (used x).card ≤ 4 → (used y).card ≤ 4 →
      ∀ i ∈ used x, i ∈ used y → used x = used y)
    (fit : ∀ x ∈ D, onSet S x) : 7 ≤ S.card := by
  obtain ⟨inst,_⟩ := binary_size D
  obtain ⟨x,m,y,n,ne⟩ := one_lt_card.mp (show 1 < (pts (X:=D)).card from by
    have := pts_count (X:=D)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) d
    omega)
  have nx : x.val ≠ 0 := fun w => mem_pts.mp m (Subtype.ext w)
  have ny : y.val ≠ 0 := fun w => mem_pts.mp n (Subtype.ext w)
  have nz : x.val + y.val ≠ 0 := by
    intro z
    apply ne
    exact Subtype.ext ((add_left_cancel (show x.val + x.val = x.val + y.val by
      rw [twice,z])))
  have a := lo _ x.property nx
  have b := lo _ y.property ny
  have c := lo _ (D.add_mem x.property y.property) nz
  have u : used x.val ∪ used y.val ⊆ S := by
    intro i mi
    rcases mem_union.mp mi with k|k
    · exact of_not_not fun s => (mem_filter.mp k).2 (fit _ x.property i s)
    exact of_not_not fun s => (mem_filter.mp k).2 (fit _ y.property i s)
  have h : used (x.val+y.val) ⊆ (used x.val ∪ used y.val) \ (used x.val ∩ used y.val) := by
    intro i mi
    have v : x.val i + y.val i ≠ 0 := (mem_filter.mp mi).2
    rcases binary_scalar (x.val i) with q|q <;> rcases binary_scalar (y.val i) with r|r <;>
      simp [used,q,r,show (1:F)+1=0 by decide] at v ⊢
  have t := card_le_card h
  rw [card_sdiff_of_subset (inter_subset_left.trans subset_union_left)] at t
  have p := card_le_card u
  have := card_union_add_card_inter (used x.val) (used y.val)
  by_contra! bad
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (used x.val ∩ used y.val).card by omega)
  have eq := sep _ x.property _ y.property nx ny (by omega) (by omega) _ (mem_inter.mp hi).1
    (mem_inter.mp hi).2
  apply ne
  apply Subtype.ext
  ext i
  have m : i ∈ used x.val ↔ i ∈ used y.val := by rw [eq]
  rcases binary_scalar (x.val i) with q|q <;> rcases binary_scalar (y.val i) with r|r <;>
    simp [used,q,r] at m ⊢
end

-- LowFloor
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i : T} (p : FourPatch a b c u P S T i x)
include p

theorem floor {R : Finset I} (e : R = T \ cls a T i)
    {L : Submodule F (R → F)}
    (sub : L ≤ Binary.allowed (front a (part a R) R) (relations c R)) {V : Finset R}
    (fit : ∀ x ∈ L, onSet V x) (d : 2 ≤ finrank F L) : 7 ≤ V.card := by
  subst R
  let R := T \ cls a T i
  have m : R ⊆ Sᶜ := sdiff_subset.trans p.f.sub
  obtain ⟨_,w,_,_⟩ := p.f.env.basis22 m p.residual (p.f.cls_dim i)
  obtain ⟨_,eq⟩ := p.f.env.basis23 m p.residual (p.f.cls_dim i)
  have inc : part a R ≤ away a S := (part_le a m).trans (by rw [part,compl_compl])
  rw [← eq] at sub
  have all (y : R → F) (l : y ∈ L) (nz : y ≠ 0) :
      4 ≤ (used y).card ∧
      ((used y).card ≤ 4 → ∀ j ∈ used y,
         (used y).image Subtype.val = cls a T ⟨j.val,sdiff_subset j.property⟩) := by
    obtain ⟨v,rfl⟩ := sub l
    let z := pack (part a R) v
    have pz : z ∈ intoP P := by
      rw [← p.f.env.packed inc w]
      exact LinearMap.mem_range_self _ _
    have h := p.small_word pz (by
      obtain ⟨j,n⟩ := Function.ne_iff.mp nz
      exact ⟨j.val,j.property,n⟩)
    let b' := (((readAt R).comp (b.comp (pack (part a R)))) v)
    have r : (used b').image Subtype.val = R.filter fun j => b z j ≠ 0 := by
      ext j
      constructor
      · intro k
        obtain ⟨z',l,rfl⟩ := mem_image.mp k
        exact mem_filter.mpr ⟨z'.property,(mem_filter.mp l).2⟩
      intro k
      obtain ⟨k,l⟩ := mem_filter.mp k
      exact mem_image.mpr ⟨⟨j,k⟩,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩
    have identity : (used b').card = (R.filter fun j => b z j ≠ 0).card :=
      (card_image_of_injective _ Subtype.val_injective).symm.trans (congrArg Finset.card r)
    refine ⟨h.1.trans identity.ge,?_⟩
    intro sm j mj
    exact r.trans (h.2 (identity.ge.trans sm) _ (r ▸ mem_image.mpr ⟨j,mj,rfl⟩))
  apply outside_seven d (fun x a n => (all x a n).1) _ fit
  intro x m y n nx ny u v j l k
  have eq := ((all x m nx).2 u _ l).trans ((all y n ny).2 v _ k).symm
  exact image_injective Subtype.val_injective eq

end FourPatch
end

-- LowLimit
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i : T} (p : FourPatch a b c u P S T i x)
include p

theorem limit {R : Finset I} (e : R = T \ cls a T i) (j : R) :
    let h := front a (part a R) R
    let L := relations c R
    let D := confined L (group h j)
    (group h j).card ≤ 7 ∧ finrank F D ≤ 2 ∧
      (2 ≤ finrank F D → 7 ≤ (group h j).card) := by
  intro h L D
  have m : R ⊆ Sᶜ := e.symm ▸ sdiff_subset.trans p.f.sub
  have l : R.card = 22 := e.symm ▸ p.residual
  have d : 4 ≤ finrank F (part a R) := e.symm ▸ p.f.cls_dim i
  obtain ⟨s,w,_,_⟩ := p.f.env.basis22 m l d
  obtain ⟨z,eq⟩ := p.f.env.basis23 m l d
  have full : FullFive.Local a b c (part a R) R := ⟨p.f.env.exact,p.f.env.n,w,s⟩
  have h4 := p.f.env.height22 m l d
  have cw := (neighbour_caps p.f.env.exact full.fits).2
  have hi := (rectangle (away c R)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have g : finrank F (away c R) = 0 := by omega
  have few : finrank F L ≤ 6 := by have := relations_high g; unfold L; omega
  have many : 5 ≤ finrank F (Binary.allowed h L) := by
    have t := full.dim
    rw [eq] at t
    unfold h L
    omega
  let U := group h j
  have fit (x) (m : x ∈ D) : onSet U x := (confine_iff.mp m).2
  have sub : D ≤ Binary.allowed h L := by
    intro x t
    exact local_allowed t.1 j (fun k n => fit x t k (fun m => n (mem_filter.mp m).2))
  have lower : Lower D.subtype 2 7 := by
    intro P t V s
    let Q := P.map D.subtype
    apply p.floor (L:=Q) e ((D.map_subtype_le P).trans sub)
    · rintro _ ⟨x,m,rfl⟩
      exact s ⟨x,m⟩
    rw [Submodule.finrank_map_subtype_eq,t]
  have three : Lower D.subtype 3 9 :=
    next_lower lower (by intro m v u; change m ≤ 7 * (m-7) at u; omega)
  have four : Lower D.subtype 4 10 :=
    next_lower three (by intro m v u; change m ≤ 15 * (m-9) at u; omega)
  have step {n r} (a : Lower D.subtype n r) (b : n ≤ finrank F D) : r ≤ U.card := by
    obtain ⟨Q,_,t⟩ := take_dim (⊤ : Submodule F D) (n:=n) (by rw [finrank_top]; exact b)
    exact a Q t U (fun x => fit _ x.val.property)
  have cap : U.card ≤ 9 := (small_groups p.f.env.exact p.f.env.n s l.le w.le d j).1
  have y := step three
  have z' := step four
  suffices U.card ≤ 7 by exact ⟨this,by omega,step lower⟩
  by_contra! bad
  have upper : finrank F (away c (Uᶜ.image Subtype.val)) ≤ 4 :=
    p.f.env.group_cap s l.le w.le d j bad
  have rest := group_rank c Uᶜ
  rw [card_compl,Fintype.card_coe] at rest
  have rank := ((readAt (Uᶜ.image Subtype.val)).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at rank
  have act : Active h := full.act
  have split := Edge.full_sides (L:=L) act (one_defect act (by omega)) j
  unfold away at upper
  change finrank F (confined L Uᶜ) + _ ≤ _ at rest
  change finrank F (Binary.allowed h L) ≤ finrank F D + finrank F (confined L Uᶜ) at split
  omega

end FourPatch
end

-- LowBound
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

omit [FiniteDimensional F X] in
theorem slice {h : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}
    (act : Active h) (slack : finrank F L ≤ finrank F (Binary.allowed h L) + 1)
    (i : I) :
    finrank F ((readAt (group h i)).domRestrict (Binary.allowed h L)).range ≤
      finrank F (confined L (group h i)) + 1 := by
  let A := Binary.allowed h L
  let B := pieces h L
  let C := confined L (group h i)
  let f : (I → F) →ₗ[F] (group h i → F) := readAt (group h i)
  have b : B ≤ A := fun x m => piece_allowed m
  have g : B.map f ≤ C.map f := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro x ⟨m,j,z⟩
    by_cases t : Same h i j
    · exact ⟨x,confine_iff.mpr ⟨m,fun k n => z k fun u =>
        n (mem_filter.mpr ⟨mem_univ _,fun v => (t v).trans (u v)⟩)⟩,rfl⟩
    refine Submodule.mem_comap.mpr (show f x ∈ _ from ?_)
    have hx : f x = 0 := by
      ext k
      apply z
      exact fun u => t (fun v => ((mem_filter.mp k.property).2 v).trans (u v).symm)
    rw [hx]
    exact Submodule.zero_mem _
  have m := (Submodule.finrank_mono g).trans (Submodule.finrank_map_le _ _)
  have dim (P : Submodule F (I → F)) : finrank F (P.map f) + finrank F (P ⊓ f.ker : Submodule F (I → F)) = finrank F P := by
    have z := (f.domRestrict P).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,
      ← Submodule.finrank_map_subtype_eq P,Submodule.map_comap_subtype] at z
    exact z
  have a := dim A
  have j := dim B
  have q := Submodule.finrank_mono (inf_le_inf b (le_refl f.ker))
  have step : finrank F A ≤ finrank F B + 1 := one_defect act slack
  rw [LinearMap.range_domRestrict]
  change finrank F (A.map f) ≤ finrank F C + 1
  omega
end

-- LowPicked
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Change

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {e f : Change h} {d : I → F}

def Picked (e : Change h) (D : Submodule F (I → F)) (S : Finset I) : Prop :=
  ∀ i (v : I → F), ∃ d ∈ e.inside D S, ∀ j ∈ S, Same h i j → e.f d j = v j

theorem Picked.next (p : Picked e D S) (fix : Change.Fix e S f)
    (md : d ∈ D) (low : f.LowerStep D S (hit S (f.f d)).card) :
    Picked f D (S ∪ hit S (f.f d)) := by
  intro i v
  obtain ⟨c,new⟩ : ∃ c : F, ∀ k ∈ hit S (f.f d), Same h i k → c * f.f d k = v k := by
    by_cases z : ∃ k ∈ hit S (f.f d), Same h i k
    · obtain ⟨j,m,t⟩ := z
      refine ⟨v j,?_⟩
      intro k n b
      have eq := Change.distinct md low m n (fun x => (t x).symm.trans (b x))
      subst k
      rw [(binary_scalar _).resolve_left (has.mp m).2,mul_one]
    push Not at z
    exact ⟨0,fun k m e => (z k m e).elim⟩
  obtain ⟨x,a,y⟩ := p i (v - c • f.f d)
  obtain ⟨w,k⟩ := inside_iff.mp a
  have prior := fix.all k
  refine ⟨x + c • d,inside_iff.mpr ⟨D.add_mem w (D.smul_mem c md),?_⟩,?_⟩
  · intro j m
    obtain ⟨u,r⟩ := not_or.mp (mt mem_union.mpr m)
    have g : f.f d j = 0 := of_not_not fun q => r (has.mpr ⟨u,q⟩)
    simp [prior,k j u,g]
  intro j l z
  rcases mem_union.mp l with m|m
  · rw [map_add,Pi.add_apply,prior,y j m z,map_smul]
    simp
  rw [map_add,Pi.add_apply,prior,k j (has.mp m).1,zero_add,map_smul]
  exact new j m z

theorem vanishing_group (e : Change h) (i : I) (z : ∀ j, Same h i j → d j = 0) :
    ∀ j, Same h i j → e.f d j = 0 := by
  let L := (readAt (group h i) : (I → F) →ₗ[F] _).ker
  have map : L.map e.f.symm.toLinearMap ≤ L := by
    rintro _ ⟨x,m,rfl⟩
    apply LinearMap.mem_ker.mpr
    ext j
    by_contra ne
    obtain ⟨k,t,l⟩ := e.left (e.f.symm x) j.val ne
    rw [LinearEquiv.apply_symm_apply] at l
    have u : k ∈ group h i := mem_filter.mpr ⟨mem_univ _,fun q =>
      ((mem_filter.mp j.property).2 q).trans (t q)⟩
    exact l (congrFun (LinearMap.mem_ker.mp m) ⟨k,u⟩)
  have eq := Submodule.eq_of_le_of_finrank_le map (e.f.symm.finrank_map_eq L).ge
  have m : d ∈ L := LinearMap.mem_ker.mpr (funext fun j => z _ (mem_filter.mp j.property).2)
  rw [← eq] at m
  obtain ⟨w,l,rfl⟩ := m
  intro j t
  rw [LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  exact congrFun (LinearMap.mem_ker.mp l) ⟨j,mem_filter.mpr ⟨mem_univ _,t⟩⟩
end

-- LowChosen
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

theorem chosen (j : T) {e : Change (front a (part a T) T)} {D : Finset T}
    (p : Picked e (echoes b (part a T) T) D)
    {R : Finset I} (s : cls a T j ⊆ R) :
    (group (front a (part a T) T) j ∩ D).card ≤ finrank F (project b (intoP P) R).range := by
  let h := front a (part a T) T
  let W := group h j ∩ D
  let see := (readAt W).comp (e.f.toLinearMap.comp (project b (intoP P) T))
  have sub : (project b (intoP P) R).ker ≤ see.ker := by
    intro x m
    apply LinearMap.mem_ker.mpr
    ext k
    refine vanishing_group (d:=project b (intoP P) T x) e j ?_ k.val
      (mem_filter.mp (mem_inter.mp k.property).1).2
    intro y q
    have v : y.val ∈ R := s (mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,q⟩,rfl⟩)
    exact congrFun (LinearMap.mem_ker.mp m) ⟨_,v⟩
  have sur : Function.Surjective see := by
    intro y
    let v (k : T) := if m : k ∈ W then y ⟨k,m⟩ else 0
    obtain ⟨x,m,l⟩ := p j v
    obtain ⟨z,eq⟩ := (Change.inside_iff.mp m).1
    have inc : pack (part a T) z ∈ intoP P := by
      rw [← g.axes]
      exact LinearMap.mem_range_self _ _
    refine ⟨⟨_,inc⟩,?_⟩
    ext k
    change e.f ((((readAt T).comp (b.comp (pack (part a T)))) z)) k.val = _
    obtain ⟨t,d⟩ := mem_inter.mp k.property
    rw [eq,l _ d (mem_filter.mp t).2]
    simp [v,k.property]
  have cnt := see.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_coe] at cnt
  have := Submodule.finrank_mono sub
  have := (project b (intoP P) R).finrank_range_add_finrank_ker
  change W.card ≤ _
  omega

end FiveCase
end

-- LowProjection
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i : T} (p : FourPatch a b c u P S T i x)
include p

theorem projection {R : Finset I} (e : R = T \ cls a T i) (j : R) :
    finrank F (project b (intoP P) (cls a R j)).range ≤ 3 ∧
    (3 ≤ finrank F (project b (intoP P) (cls a R j)).range → 7 ≤ (cls a R j).card) := by
  let h := front a (part a R) R
  let L := relations c R
  let D := Binary.allowed h L
  have m : R ⊆ Sᶜ := e.symm ▸ sdiff_subset.trans p.f.sub
  have l : R.card = 22 := e.symm ▸ p.residual
  have d : 4 ≤ finrank F (part a R) := e.symm ▸ p.f.cls_dim i
  obtain ⟨s,w,_,_⟩ := p.f.env.basis22 m l d
  obtain ⟨z,eq⟩ := p.f.env.basis23 m l d
  have full : FullFive.Local a b c (part a R) R := ⟨p.f.env.exact,p.f.env.n,w,s⟩
  have h4 := p.f.env.height22 m l d
  have cw := (neighbour_caps p.f.env.exact full.fits).2
  have hi := (rectangle (away c R)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have g : finrank F (away c R) = 0 := by omega
  have few : finrank F L ≤ 6 := by have := relations_high g; unfold L; omega
  have many : 5 ≤ finrank F D := by
    have t := full.dim
    rw [eq] at t
    unfold D h L
    omega
  let U := group h j
  have sub : part a R ≤ away a S := (part_le a m).trans (by rw [part,compl_compl])
  have inc : (project b (intoP P) R).range ≤ D := by
    rw [← p.f.env.packed sub w]
    change _ ≤ Binary.allowed (front a (part a R) R) (relations c R)
    rw [← eq]
    rintro _ ⟨⟨_,⟨v,rfl⟩⟩,rfl⟩
    exact LinearMap.mem_range_self _ v
  let φ := (readAt U).comp (project b (intoP P) R)
  have ker : φ.ker ≤ (project b (intoP P) (cls a R j)).ker := by
    intro z m
    apply LinearMap.mem_ker.mpr
    ext k
    obtain ⟨l,ml,eq⟩ := mem_image.mp k.property
    change b (z.val) k.val = 0
    rw [← eq]
    exact congrFun (LinearMap.mem_ker.mp m) ⟨l,ml⟩
  have hi := Submodule.finrank_mono (show φ.range ≤ ((readAt U).domRestrict D).range from by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨_,inc (LinearMap.mem_range_self _ v)⟩,rfl⟩)
  have q : finrank F φ.range ≤ finrank F (confined L U) + 1 :=
    hi.trans (slice (h:=h) (L:=L) full.act (by change _ ≤ finrank F D + 1;omega) j)
  have := Submodule.finrank_mono ker
  have := φ.finrank_range_add_finrank_ker
  have := (project b (intoP P) (cls a R j)).finrank_range_add_finrank_ker
  have k : (cls a R j).card = U.card := card_image_of_injective _ Subtype.val_injective
  obtain ⟨_,lo,up⟩ := p.limit e j
  change finrank F (confined L U) ≤ 2 at lo
  change 2 ≤ finrank F (confined L U) → 7 ≤ U.card at up
  omega

end FourPatch
end

-- LowMerge
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

variable {i j k : T}

theorem cls_iff (a : M →ₗ[F] (I → F)) (i : T) {t : I} :
    t ∈ cls a T i ↔ t ∈ T ∧ ∀ z ∈ part a T, a z i.val = a z t := by
  constructor
  · intro m
    obtain ⟨y,n,rfl⟩ := mem_image.mp m
    exact ⟨y.property,fun z l => (mem_filter.mp n).2 ⟨z,l⟩⟩
  rintro ⟨m,y⟩
  exact mem_image.mpr ⟨⟨t,m⟩,mem_filter.mpr ⟨mem_univ _,fun z => y z.val z.property⟩,rfl⟩

theorem cls_dis (n : ¬Same (front a (part a T) T) i j) :
    Disjoint (cls a T i) (cls a T j) := by
  apply disjoint_left.mpr
  intro t m l
  exact n fun z => (((cls_iff _ _).mp m).2 _ z.property).trans
    (((cls_iff _ _).mp l).2 _ z.property).symm

def merged (a : M →ₗ[F] (I → F)) (T : Finset I) (i j : T) :=
  T.filter fun t => ∀ z ∈ part a T, a z i.val = 0 → a z j.val = 0 → a z t = 0

theorem merge_sub : cls a T i ⊆ merged a T i j := by
  intro t m
  obtain ⟨l,f⟩ := (cls_iff _ _).mp m
  exact mem_filter.mpr ⟨l,fun z n s _ => (f z n).symm.trans s⟩

theorem merge_sym : merged a T i j = merged a T j i := by
  ext t
  simp only [merged,mem_filter]
  exact and_congr_right (fun _ => ⟨fun m z n s v => m z n v s,fun m z n s v => m z n v s⟩)

theorem as_residual (si : IsSupport (a.domRestrict (part a (T \ cls a T i))) (T \ cls a T i))
    {j' : ↥(T \ cls a T i)} (eq : j'.val = j.val) :
    merged a T i j = cls a T i ∪ cls a (T \ cls a T i) j' := by
  let R := T \ cls a T i
  have sub : part a R ≤ part a T := part_le a sdiff_subset
  let L := part a R ⊓ away a {j.val}
  have dim : finrank F (part a R) ≤ finrank F L + 1 := by
    let y := (LinearMap.proj j.val).comp (a.domRestrict (part a R))
    have h := y.finrank_range_add_finrank_ker
    have l := y.range.finrank_le.trans_eq (Module.finrank_self _)
    have q : y.ker.map (part a R).subtype ≤ L := by
      rintro _ ⟨z,m,rfl⟩
      exact ⟨z.property,away_iff.mpr fun p q => by
        rw [mem_singleton.mp q];exact LinearMap.mem_ker.mp m⟩
    have p := Submodule.finrank_mono q
    rw [Submodule.finrank_map_subtype_eq] at p
    omega
  have act (t) (n : t ∈ R) : ∃ z ∈ part a R, a z t ≠ 0 := by
    obtain ⟨z,k⟩ := (si t).mp n
    exact ⟨z,z.property,k⟩
  apply le_antisymm
  · intro t m
    obtain ⟨u,h⟩ := mem_filter.mp m
    by_cases x : t ∈ cls a T i
    · exact mem_union_left _ x
    have l : t ∈ R := mem_sdiff.mpr ⟨u,x⟩
    apply mem_union_right
    apply (cls_iff _ _).mpr
    refine ⟨l,fun z n => ?_⟩
    rw [eq]
    refine hyper_same (K:=L) inf_le_left dim _ _ (act _ (eq ▸ j'.property)) (act _ l)
      (fun _ d => away_iff.mp d.2 _ (mem_singleton_self _)) ?_ n
    intro z d
    apply h z (sub d.1) _ (away_iff.mp d.2 _ (mem_singleton_self _))
    exact away_iff.mp d.1 _ (mem_compl.mpr fun w => (mem_sdiff.mp w).2 (cls_self _ _ _))
  apply union_subset merge_sub
  intro t m
  obtain ⟨l,h⟩ := (cls_iff _ _).mp m
  exact mem_filter.mpr ⟨sdiff_subset l, fun z n r k =>
    (h _ (cls_cut _ _ _ n r)).symm.trans (eq.symm ▸ k)⟩
end

-- LowMergeSize
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i j k : T} (p : FourPatch a b c u P S T i x)
include p

theorem merged_card (n : ¬Same (front a (part a T) T) i j) :
    (merged a T i j).card ≤ 11 ∧
    finrank F (project b (intoP P) (merged a T i j \ cls a T i)).range ≤ 3 ∧
    (3 ≤ finrank F (project b (intoP P) (merged a T i j \ cls a T i)).range →
      11 ≤ (merged a T i j).card) := by
  let R := T \ cls a T i
  have m : R ⊆ Sᶜ := sdiff_subset.trans p.f.sub
  have s := (p.f.env.basis22 m p.residual (p.f.cls_dim i)).1
  let v : R := ⟨j.val,mem_sdiff.mpr ⟨j.property,fun q => n (fun z =>
    ((cls_iff _ _).mp q).2 _ z.property)⟩⟩
  have eq := as_residual (j:=j) (j':=v) s rfl
  have dis : Disjoint (cls a T i) (cls a R v) :=
    disjoint_left.mpr fun _ m q => (mem_sdiff.mp (cls_sub _ _ _ q)).2 m
  have rest : merged a T i j \ cls a T i = cls a R v := by
    rw [eq]
    ext t
    simp only [mem_sdiff,mem_union]
    exact ⟨fun m => m.1.resolve_left m.2,fun m => ⟨Or.inr m,fun h => disjoint_left.mp dis h m⟩⟩
  have low : (cls a R v).card ≤ 7 := by
    unfold cls
    rw [card_image_of_injective _ Subtype.val_injective]
    exact (p.limit (R:=R) rfl v).1
  have k := p.projection (R:=R) rfl v
  rw [rest,eq,card_union_of_disjoint dis,p.len]
  omega

theorem spill {e : Change (front a (part a T) T)} {D : Finset T}
    (n : ¬Same (front a (part a T) T) i j)
    (r : Picked e (echoes b (part a T) T) D) :
    (group (front a (part a T) T) j ∩ D).card ≤ 3 ∧
    (3 ≤ (group (front a (part a T) T) j ∩ D).card → 11 ≤ (merged a T i j).card) := by
  obtain ⟨m,h⟩ := (p.merged_card n).2
  have w : cls a T j ⊆ merged a T i j \ cls a T i := by
    rw [merge_sym]
    exact fun _ t => mem_sdiff.mpr ⟨merge_sub t,fun q => disjoint_left.mp (cls_dis n) q t⟩
  have l := p.f.chosen j r w
  exact ⟨l.trans m,fun z => h (z.trans l)⟩

end FourPatch
end

-- LowTriple
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i j k : T} {z : M} (p : FourPatch a b c u P S T i x)
include p

theorem overlap (q : FourPatch a b c u P S T j y) (r : FourPatch a b c u P S T k z)
    (ij : ¬Same (front a (part a T) T) i j)
    (ik : ¬Same (front a (part a T) T) i k)
    (jk : ¬Same (front a (part a T) T) j k) :
    (merged a T i j ∩ merged a T i k).card ≤ 4 := by
  let R := T \ cls a T i
  have sub : R ⊆ Sᶜ := sdiff_subset.trans p.f.sub
  have s := (p.f.env.basis22 sub p.residual (p.f.cls_dim i)).1
  let v : R := ⟨j.val,mem_sdiff.mpr ⟨j.property,fun h => ij (fun z =>
    ((cls_iff _ _).mp h).2 _ z.property)⟩⟩
  let w : R := ⟨k.val,mem_sdiff.mpr ⟨k.property,fun h => ik (fun z =>
    ((cls_iff _ _).mp h).2 _ z.property)⟩⟩
  apply (card_le_card ?_).trans p.len.le
  intro t m
  by_contra n
  obtain ⟨a1,a2⟩ := mem_inter.mp m
  rw [as_residual (j:=j) (j':=v) s rfl] at a1
  rw [as_residual (j:=k) (j':=w) s rfl] at a2
  have h (d : M) (hd : d ∈ part a R) : a d j.val = a d k.val :=
    (((cls_iff _ _).mp ((mem_union.mp a1).resolve_left n)).2 d hd).trans
      (((cls_iff _ _).mp ((mem_union.mp a2).resolve_left n)).2 d hd).symm
  have inc : cls a T i ∪ cls a T j ∪ cls a T k ⊆ merged a T i j := by
    apply union_subset (union_subset merge_sub (show cls a T j ⊆ merged a T i j by rw [merge_sym];exact merge_sub))
    intro l m
    obtain ⟨l',b⟩ := (cls_iff _ _).mp m
    exact mem_filter.mpr ⟨l',fun d r u v =>
      (b _ r).symm.trans ((h d (cls_cut _ _ _ r u)).symm.trans v)⟩
  have b := (card_le_card inc).trans (p.merged_card ij).1
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨cls_dis ik,cls_dis jk⟩),
    card_union_of_disjoint (cls_dis ij),p.len,q.len,r.len] at b
  omega

theorem cover :
    (merged a T i j ∪ merged a T i k ∪ merged a T j k).card ≤ 18 := by
  let h := front a (part a T) T
  let W : Finset T := {i,j,k}
  let A := Change.tail h W
  let U := merged a T i j ∪ merged a T i k ∪ merged a T j k
  have wt : W.card ≤ 3 := by
    have := card_insert_le i ({j,k} : Finset T)
    have := card_insert_le j ({k} : Finset T)
    rw [card_singleton] at this
    unfold W
    omega
  have d : 2 ≤ finrank F A := by
    have r := ((readAt W).comp h).range.finrank_le
    rw [finrank_pi,Fintype.card_coe] at r
    have b := Change.tail_size h W
    unfold Change.readRank at b
    have := p.f.five
    unfold A
    omega
  have f : Fits a A (T \ U) := by
    intro x m l n
    have g := Change.tail_le h W m
    have seen {v : T} (m' : v ∈ W) : a x v.val = 0 :=
      p.f.board.tail_fit W x m _ fun s => (mem_sdiff.mp s).2 (mem_image.mpr
        ⟨v,mem_biUnion.mpr ⟨v,m',mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩,rfl⟩)
    by_cases b : l ∈ T
    · have y : l ∈ U := of_not_not fun z => n (mem_sdiff.mpr ⟨b,z⟩)
      rcases mem_union.mp y with m|m
      · rcases mem_union.mp m with m|m
        · exact (mem_filter.mp m).2 x g (seen (by simp [W])) (seen (by simp [W]))
        exact (mem_filter.mp m).2 x g (seen (by simp [W])) (seen (by simp [W]))
      exact (mem_filter.mp m).2 x g (seen (by simp [W])) (seen (by simp [W]))
    exact inside_fit _ _ _ g l b
  have w := (width_mono (Change.tail_le h W)).trans p.f.two.le
  have sm := ((block_table p.f.env.exact p.f.env.n).1 _ _ f (.inl w)).second d
  have u : U ⊆ T := union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  rw [card_sdiff_of_subset u,p.f.size] at sm
  change U.card ≤ 18
  omega

end FourPatch
end

-- LowToll
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch
variable {i j k : T} {z : M} (p : FourPatch a b c u P S T i x)
include p

theorem paid {e : Change (front a (part a T) T)} (D : Finset T) :
    e.spent ((readAt T).comp c) D ≤
      6 + (group (front a (part a T) T) i ∩ D).card := by
  let h := front a (part a T) T
  let W := group h i \ D
  let B := e.back ((readAt T).comp c)
  have high : 4 ≤ height (Change.tail h W) := by
    apply p.tall.ge.trans
    apply height_mono
    intro z m
    have sub : part a (T \ cls a T i) ≤ part a T := part_le a sdiff_subset
    refine ⟨⟨z,sub m⟩,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext k
    exact away_iff.mp m _ (mem_compl.mpr fun t => (mem_sdiff.mp t).2
      (mem_image.mpr ⟨k.val,(mem_sdiff.mp k.property).1,rfl⟩))
  have d : finrank F (away B D) + D.card = 16 + e.spent ((readAt T).comp c) D := away_rank e D
  have dis : D ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => (mem_sdiff.mp z).2 m
  have le := grow_off B dis
  rw [card_compl,Fintype.card_coe,p.f.size] at le
  have y := behind p.f.env.exact (p.f.board.tail_fit W) (fit_back e W) (by
    intro j mj nj
    obtain ⟨inside,out⟩ := mem_sdiff.mp mj
    exact (mem_union.mp nj).elim (fun u => mem_compl.mp u inside) out)
  have l := (rectangle (away B Wᶜ)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have q : (group h i).card = 4 := (card_image_of_injective _ Subtype.val_injective).symm.trans p.len
  have count : W.card + (group h i ∩ D).card = (group h i).card := card_sdiff_add_card_inter _ _
  change height (Change.tail h W) + width (away B Wᶜ) ≤ 4 at y
  change e.spent ((readAt T).comp c) D ≤ 6 + (group h i ∩ D).card
  omega

theorem less_ten (q : FourPatch a b c u P S T j y)
    (ij : ¬Same (front a (part a T) T) i j)
    {e : Change (front a (part a T) T)} {D : Finset T}
    (r : Picked e (echoes b (part a T) T) D) :
    e.spent ((readAt T).comp c) D ≤ 9 := by
  have a := q.paid (e:=e) D
  have b := (p.spill ij r).1
  omega

theorem less_nine (q : FourPatch a b c u P S T j y)
    (r : FourPatch a b c u P S T k z)
    (ij : ¬Same (front a (part a T) T) i j)
    (ik : ¬Same (front a (part a T) T) i k)
    (jk : ¬Same (front a (part a T) T) j k)
    {e : Change (front a (part a T) T)} {D : Finset T}
    (h : Picked e (echoes b (part a T) T) D) :
    e.spent ((readAt T).comp c) D ≤ 8 := by
  by_contra! bad
  have j3 := q.paid (e:=e) D
  have k3 := r.paid (e:=e) D
  have big1 := (p.spill ij h).2 (by omega)
  have b := (p.spill ik h).2 (by omega)
  have c' := (q.spill jk h).2 (by omega)
  have u := p.overlap q r ij ik jk
  have v := q.overlap p r (fun m => ij fun z => (m z).symm) jk ik
  have w := r.overlap p q (fun m => ik fun z => (m z).symm)
    (fun m => jk fun z => (m z).symm) ij
  rw [merge_sym (i:=j) (j:=i)] at v
  rw [merge_sym (i:=k) (j:=i),merge_sym (i:=k) (j:=j)] at w
  have union := card_union_add_card_inter (merged a T i j) (merged a T i k)
  have union' := card_union_add_card_inter (merged a T i j ∪ merged a T i k) (merged a T j k)
  rw [union_inter_distrib_right] at union'
  have := card_union_le (merged a T i j ∩ merged a T j k) (merged a T i k ∩ merged a T j k)
  have := p.cover (j:=j) (k:=k)
  omega

end FourPatch
end

-- LowNormalize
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

theorem unit_column {j : Fin 4} (v : u j = 1)
    (m : x ∈ intoP P) :
    ∃ z : M, z ∈ intoP P ∧ mv z (unit j) = 0 ∧ ∀ i ∉ S, b z i = b x i := by
  obtain ⟨q,rfl⟩ := m
  refine ⟨byColumns P q + ruling u (q j).val,
    (intoP P).add_mem (LinearMap.mem_range_self _ _)
      (ruling_intoP u P (LinearMap.mem_range_self _ (q j))),?_,?_⟩
  · rw [entry]
    ext i
    change (q j).val i + (q j).val i * u j = 0
    rw [v,mul_one,twice]
  intro i n
  rw [map_add,Pi.add_apply,show b (ruling u (q j).val) i = 0 from on_actual f.supp (q j) i n,
      add_zero]

theorem unit_rank {j : Fin 4} (v : u j = 1)
    (m : x ∈ intoP P) (z : mv x (unit j) = 0)
    (on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0) (l : J.card = 8) : rk x ≤ 1 := by
  have q := Joint.single m on
  have d := (f.four_pair q l).2.1
  have n : (S ∪ J)ᶜ.card = 22 := by
    have := f.thirty
    rw [card_compl] at this
    rw [card_compl,card_union_of_disjoint q.disjoint]
    omega
  have high : 2 ≤ height (away c (S ∪ J)) := by
    by_contra! low
    have r := f.toReady.cycle.reverse
    have t := r.thin (fits_flip (off_fit c (S ∪ J)))
      (show width (rev (away c (S ∪ J))) ≤ 1 by
        change height (away c (S ∪ J)) ≤ 1;omega)
      (by rw [dim_rev,d])
    omega
  let B := part b (S ∪ J)
  have w := (neighbour_caps f.exact.cycle.cycle (off_fit c (S ∪ J))).2
  change height (away c (S ∪ J)) + width B ≤ 4 at w
  have xB : x ∈ B := away_iff.mpr fun i r => of_not_not fun y =>
    mem_compl.mp r (mem_union_right _ ((on i).mpr
      ⟨fun a => mem_compl.mp r (mem_union_left _ a),y⟩))
  have le : lineOf x ≤ B := (Submodule.span_singleton_le_iff_mem _ _).mpr xB
  have mem : unit j ∈ orth (lineOf x) := mem_orth.mpr fun _ t => by
    rcases on_line t with rfl|rfl
    · ext l; simp [mv]
    exact z
  have lt : orth B < orth (lineOf x) := by
    refine lt_of_le_of_ne (orth_anti le) ?_
    intro eq
    rw [← eq] at mem
    obtain ⟨y,r,s⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show P ≠ ⊥ from fun e => by have := f.dim; rw [e,finrank_bot] at this; omega)
    have k : ruling u y ∈ B := by
      apply away_iff.mpr
      intro i t
      exact on_actual f.supp ⟨y,r⟩ i (fun z => mem_compl.mp t (mem_union_left _ z))
    have out := mem_orth.mp mem _ k
    rw [mv_simple,show dot u (unit j) = 1 by simp [dot,unit,v],one_smul] at out
    exact s out
  have := Submodule.finrank_lt_finrank_of_lt lt
  have := dims B
  have := dims (lineOf x)
  change width (lineOf x) ≤ 1
  omega

end TwelveCase
end

-- LowMatrix
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

omit [Fintype I] in
theorem family_rank {α : Type} (z : α → M)
    (d : ∀ t, rk (z t) = 1) (l : ∀ s t, s ≠ t → rk (z s + z t) ≤ 1)
    (m : ∀ t, z t ∈ intoP P) (dp : finrank F P = 2)
    {j : Fin 4} (col : ∀ t, mv (z t) (unit j) = 0) :
    ∃ L : V →ₗ[F] M, ∃ W : Submodule F V, finrank F W ≤ 3 ∧ ∀ t, z t ∈ (L.domRestrict W).range := by
  choose p q a b e using fun t => factor_one (d t)
  have h (s t : α) (m : p s ≠ p t) : q s = q t := by
    by_contra u
    have x := Axes.high ⟨a s,a t,m⟩ (b s) (b t) u
    rw [mix_apply,← e,← e] at x
    have := l s t (fun eq => m (congrArg _ eq))
    omega
  by_cases r : ∃ t u, p t ≠ p u
  · obtain ⟨t,u,m⟩ := r
    have equal (s) : q s = q t := by
      by_cases sm : p s = p t
      · exact (h s u (sm ▸ m)).trans (h t u m).symm
      exact h s t sm
    let L := (LinearMap.proj j : V →ₗ[F] F)
    have d : finrank F L.ker ≤ 3 := by
      have strict : L.ker < ⊤ := by
        refine lt_top_iff_ne_top.mpr fun eq => ?_
        have : unit j ∈ L.ker := eq.symm ▸ Submodule.mem_top
        exact (one_ne_zero : (1:F) ≠ 0) (by simpa [L,unit] using LinearMap.mem_ker.mp this)
      have r := Submodule.finrank_lt_finrank_of_lt strict
      rw [finrank_top,vdim] at r
      omega
    refine ⟨imageRuling (q t),L.ker,d,fun s => ⟨⟨p s,?_⟩,?_⟩⟩
    swap
    · rw [e,equal s];rfl
    apply LinearMap.mem_ker.mpr
    have y := col s
    rw [e,mv_simple] at y
    have := (smul_eq_zero.mp y).resolve_right (b s)
    simpa [dot,unit,L] using this
  push Not at r
  by_cases n : Nonempty α
  · obtain ⟨t⟩ := n
    refine ⟨ruling (p t),P,by omega,fun s => ⟨⟨q s,?_⟩,?_⟩⟩
    swap
    · rw [e,r t s];rfl
    obtain ⟨v,n⟩ := m s
    obtain ⟨k,l⟩ := Function.ne_iff.mp (a s)
    have eq : (v k).val = q s := by
      ext i
      have g : (v k).val i = q s i * p s k := congrFun (congrFun (n.trans (e s)) i) k
      rwa [(binary_scalar _).resolve_left l,mul_one] at g
    rw [← eq]
    exact (v k).property
  exact ⟨0,P,by omega,fun t => (n ⟨t⟩).elim⟩

theorem single_full {B : Type} [AddCommGroup B] [Module F B]
    (L : B →ₗ[F] (I → F)) (t : Finset I)
    (h : ∀ i ∈ t, (Pi.single i (1:F) : I → F) ∈ L.range) :
    t.card ≤ finrank F L.range := by
  have sur : Function.Surjective ((readAt t).comp L) := by
    intro y
    choose z hx using fun i : t => h i i.property
    refine ⟨∑ i, y i • z i,?_⟩
    rw [LinearMap.comp_apply,map_sum]
    simp_rw [map_smul,hx]
    ext i
    change (∑ j : t, y j • (Pi.single j.val (1:F) : I → F)) i.val = y i
    simp [Finset.sum_apply,Pi.single_apply]
  have k := Submodule.finrank_map_le (readAt t) L.range
  rw [← LinearMap.range_comp,LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_coe] at k
  exact k
end

-- LowSlots
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

abbrev slot (b : M →ₗ[F] (I → F)) {h : H →ₗ[F] (T → F)}
    (e : Change h) : M →ₗ[F] (T → F) := e.f.toLinearMap.comp ((readAt T).comp b)

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

theorem patch {e : Change (front a (part a T) T)} {i : T}
    (m : x ∈ intoP P) (hit : slot b e x = Pi.single i 1) :
    FourPatch a b c u P S T i x := by
  refine ⟨g,m,?_,?_⟩
  · by_contra! no
    have zero : ((readAt T).comp b) x = 0 := funext fun i => no _ i.property
    have eq := congrFun hit i
    change e.f (((readAt T).comp b) x) i = _ at eq
    simp [zero] at eq
  intro j n v
  obtain ⟨k,z,l⟩ := e.left (((readAt T).comp b) x) ⟨j,n⟩ v
  have h : k = i := by
    by_contra bad
    apply l
    exact (congrFun hit k).trans (Pi.single_eq_of_ne bad _)
  subst k
  exact mem_image.mpr ⟨⟨j,n⟩,mem_filter.mpr ⟨mem_univ _,fun x => (z x).symm⟩,rfl⟩

end FiveCase

namespace FourPatch

theorem distinct {e : Change (front a (part a T) T)} {i j : T}
    (p : FourPatch a b c u P S T i x) (q : FourPatch a b c u P S T j y)
    (xi : slot b e x = Pi.single i 1) (yj : slot b e y = Pi.single j 1)
    (ne : i ≠ j) : ¬ Same (front a (part a T) T) i j := by
  intro eq
  have l : cls a T i = cls a T j := by
    ext k
    rw [cls_iff,cls_iff]
    exact and_congr_right (fun _ => forall_congr' fun z => forall_congr' fun m => by
      rw [show a z i.val = a z j.val from eq ⟨z,m⟩])
  have h : ((readAt T).comp b) x = ((readAt T).comp b) y := by
    ext k
    have ns := mem_compl.mp (p.f.sub k.property)
    have u := p.all k.val
    rw [l,q.all] at u
    change b x k.val = b y k.val
    rcases binary_scalar (b x k.val) with a|a <;> rcases binary_scalar (b y k.val) with t|t <;>
      simp [a,t,ns] at u ⊢
  have g := congrFun (xi.symm.trans ((congrArg e.f h).trans yj)) i
  simp [ne] at g

end FourPatch
end

-- LowAxes
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FourPatch

theorem pair {i j : T}
    (p : FourPatch a b c u P S T i x) (q : FourPatch a b c u P S T j y)
    (ne : ¬ Same (front a (part a T) T) i j) :
    ∀ k, k ∈ cls a T i ∪ cls a T j ↔ k ∉ S ∧ b (x+y) k ≠ 0 := by
  intro k
  have l := p.all k
  have r := q.all k
  have d := disjoint_left.mp (cls_dis ne)
  rw [map_add,Pi.add_apply]
  by_cases t : k ∈ T
  · have ns := mem_compl.mp (p.f.sub t)
    simp only [mem_sdiff,t,not_true_eq_false,and_false,mem_union,false_or,ns] at l r
    have h : ¬(k ∈ cls a T i ∧ k ∈ cls a T j) := fun m => d m.1 m.2
    rw [l,r] at h
    rw [mem_union,l,r]
    rcases binary_scalar (b x k) with a|a <;> rcases binary_scalar (b y k) with b'|b' <;>
      simp [a,b',ns] at h ⊢
  have z : k ∉ cls a T i := fun u => t (cls_sub _ _ _ u)
  have z' : k ∉ cls a T j := fun u => t (cls_sub _ _ _ u)
  by_cases m : k ∈ S
  · simp [m,z,z']
  simp only [mem_sdiff,t,m,mem_compl,mem_union,not_false_eq_true,true_and,true_or,true_iff] at l r
  simp [z,z',(binary_scalar _).resolve_left l,(binary_scalar _).resolve_left r,
    show (1:F)+1=0 by decide]

end FourPatch

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

theorem sparse {e : Change (front a (part a T) T)} {W : Finset T}
    (units : ∀ i ∈ W, ∃ z ∈ intoP P, slot b e z = Pi.single i 1) :
    W.card ≤ 3 := by
  obtain ⟨j,n⟩ := Function.ne_iff.mp g.env.nz
  have v := (binary_scalar _).resolve_left n
  have norm (i : W) : ∃ z ∈ intoP P, mv z (unit j) = 0 ∧ slot b e z = Pi.single i.val 1 := by
    obtain ⟨x,m,t⟩ := units i i.property
    obtain ⟨z,l,h,k⟩ := g.env.unit_column v m
    have q : ((readAt T).comp b) z = ((readAt T).comp b) x :=
      funext fun i => k i (mem_compl.mp (g.sub i.property))
    exact ⟨z,l,h,(congrArg e.f q).trans t⟩
  choose z m h key using norm
  have p (i : W) := g.patch (m i) (key i)
  have low (i : W) : rk (z i) = 1 := by
    have := g.env.unit_rank v (m i) (h i) (p i).all (p i).size
    have nz : z i ≠ 0 := by
      intro eq
      have := congrFun (key i) i.val
      simp [eq] at this
    have := positive nz
    omega
  have pair (i k : W) (ne : i ≠ k) : rk (z i + z k) ≤ 1 := by
    have t := (p i).distinct (p k) (key i) (key k) (fun e => ne (Subtype.ext e))
    apply g.env.unit_rank v ((intoP P).add_mem (m i) (m k)) _ ((p i).pair (p k) t)
    · rw [card_union_of_disjoint (cls_dis t),(p i).len,(p k).len]
    rw [mv_sum,h,h,zero_add]
  obtain ⟨L,U,du,l⟩ := family_rank z low pair m g.env.dim h
  have d := single_full ((slot b e).comp (L.domRestrict U)) W (by
    intro i mi
    let t : W := ⟨i,mi⟩
    obtain ⟨v,r⟩ := l t
    refine ⟨v,((congrArg (slot b e) r).trans (key t)).trans ?_⟩
    ext j; simp [Pi.single_apply,t])
  exact d.trans (((slot b e).comp (L.domRestrict U)).finrank_range_le.trans du)

end FiveCase
end

-- LowWalk
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

def pressure26 : Test := ⟨26,6,16,0,fun _ _ => 0,fun _ _ => false⟩

def end26 (n : ℕ) : Test.Guard :=
  fun k q r _ _ => decide ((k+q=6 ∧ n<q) ∨ k=0 ∧ ((2 ≤ n ∧ 10 ≤ r) ∨ (3 ≤ n ∧ 9 ≤ r)))

set_option maxHeartbeats 1800000 in
theorem valid26 : ∀ n : Fin 4, pressure26.late (end26 n.val) 6 0 0 0 0 1 0 = true := by decide +kernel

namespace Lamp
open Change
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)} {s : Finset I}
    {t : Test} {stop : Test.Guard}

def Blocked (t : Test) (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F))
    (D : Submodule F (I → F)) (stop : Test.Guard) : Prop :=
  ∀ (e : Change h) (s : Finset I) (k r u p : ℕ),
    finrank F (e.inside D s) + k = t.relations →
    r ≤ e.spent b s → Picked e D s → stop k s.card r u p ≠ true

theorem walk (f : Run t h b D) (guard : Blocked t h b D stop)
    (k : ℕ) (e : Change h) (s : Finset I) (r u p m n : ℕ)
    (count : finrank F (e.inside D s) + k = finrank F D) (pay : r ≤ e.spent b s)
    (prev : History e D b s u p) (need : Need e D s n) (req : LowerStep e D s m)
    (re : Picked e D s)
    (ck : t.late stop k s.card r u p m n = true) : False := by
  induction k generalizing e s r u p m n with
  | zero =>
    have val := f.valid count pay
    have len := need.done count
    have ng := guard _ _ _ _ u p (count.trans f.rk) pay re
    rw [Test.late,val,Bool.not_true,Bool.false_or,Bool.eq_false_iff.mpr ng,Bool.false_or,
      decide_eq_false (not_lt.mpr len),Bool.false_or] at ck
    exact f.done e s r pay (count.trans f.rk) ck
  | succ k ih =>
    obtain ⟨g,hg,d,md,nz,low⟩ := pick (e:=e) (s:=s) (D:=D) (by omega)
    have cnt : finrank F (g.inside D s) + (k+1) = finrank F D := by rwa [hg.inside]
    have amount : r ≤ g.spent b s := by rwa [hg.cost]
    let T := hit s (g.f d)
    have next : finrank F (g.inside D (s ∪ T)) + k = finrank F D := by
      have eq := increase md nz low
      unfold T
      omega
    have charge := f.late_pay k md low nz amount (prev.move hg)
    have eq : (s ∪ T).card = s.card + T.card := card_union_of_disjoint (hit_disjoint _ _)
    have high := card_le_univ (s ∪ T)
    rw [f.len,eq] at high
    refine ih g (s ∪ T) _ T.card r ((T.card+1)/2) (required k s.card T.card n)
      next charge (fun _ => ⟨s,d,md,low,rfl,rfl,amount⟩)
      (need.next hg low cnt subset_union_left) (Change.residual md low) (re.next hg md low) ?_
    rw [eq]
    exact Test.late_step ck (f.valid count pay)
      (guard _ _ _ _ u p (count.trans f.rk) pay re) T.card (req _ hg _ md nz) high

theorem run (f : Run t h b D) (guard : Blocked t h b D stop)
    (checked : t.late stop t.relations 0 0 0 0 1 0 = true) : False := by
  have start : LowerStep (Change.start h) D ∅ 1 := by
    intro e _ d _ n
    exact Nat.succ_le_of_lt (card_pos.mpr (by
      obtain ⟨i,t⟩ := not_forall.mp n
      obtain ⟨m,k⟩ := not_imp.mp t
      exact ⟨i,has.mpr ⟨m,k⟩⟩))
  apply walk f guard t.relations (Change.start h) ∅ 0 0 0 1 0 _ (Nat.zero_le _)
    (fun m => by omega) (fun _ _ _ _ _ => Nat.zero_le _) start
    (fun _ _ => ⟨0,Submodule.zero_mem _,fun _ m => (notMem_empty _ m).elim⟩)
    (by rw [card_empty]; exact checked)
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  rw [bot,finrank_bot,zero_add,f.rk]

end Lamp
end

-- LowCells
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

def cells (b : M →ₗ[F] (I → F)) {h : H →ₗ[F] (T → F)}
    (e : Change h) (P : Submodule F V) (W : Finset T) :=
  ∀ i ∈ W, ∃ z ∈ intoP P, slot b e z = Pi.single i 1

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

theorem filled {e : Change (front a (part a T) T)} {W : Finset T}
    (hi : finrank F (e.inside (echoes b (part a T) T) W) = W.card) :
    cells b e P W := by
  let X := e.inside (echoes b (part a T) T) W
  let L := ((readAt W).comp e.f.toLinearMap).domRestrict X
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).2
    intro d m
    apply Subtype.ext
    apply e.f.injective
    rw [ZeroMemClass.coe_zero,map_zero]
    ext i
    by_cases k : i ∈ W
    · exact congrFun m ⟨i,k⟩
    exact (Change.inside_iff.mp d.property).2 _ k
  have sur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [hi,finrank_pi,Fintype.card_coe])).mp inj
  intro i m
  obtain ⟨d,k⟩ := sur (readAt W (Pi.single i 1))
  obtain ⟨v,y⟩ := (Change.inside_iff.mp d.property).1
  have l : pack (part a T) v ∈ intoP P := by rw [← g.axes];exact LinearMap.mem_range_self _ _
  refine ⟨_,l,?_⟩
  change e.f ((((readAt T).comp (b.comp (pack (part a T)))) v)) = _
  rw [y]
  ext j
  by_cases h : j ∈ W
  · exact congrFun k ⟨j,h⟩
  rw [(Change.inside_iff.mp d.property).2 _ h,Pi.single_eq_of_ne (show j ≠ i from fun e => h (e.symm ▸ m))]

theorem max_units :
    ∃ (e : Change (front a (part a T) T)) (W : Finset T), cells b e P W ∧ W.card ≤ 3 ∧
      ∀ (f : Change (front a (part a T) T)) (U : Finset T), cells b f P U → U.card ≤ W.card := by
  let A := univ.filter fun W : Finset T => ∃ e : Change (front a (part a T) T), cells b e P W
  have n : A.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,Change.start _,fun _ m => (notMem_empty _ m).elim⟩⟩
  obtain ⟨W,t,l⟩ := exists_max_image A Finset.card n
  obtain ⟨e,u⟩ := (mem_filter.mp t).2
  exact ⟨e,W,u,g.sparse u,fun f U h => l U (mem_filter.mpr ⟨mem_univ _,f,h⟩)⟩

end FiveCase
end

-- LowClose
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace FiveCase
variable (g : FiveCase a b c u P S T)
include g

theorem stop (e : Change (front a (part a T) T)) (W : Finset T) (cap : cells b e P W)
    (high : ∀ (f : Change (front a (part a T) T)) (U : Finset T), cells b f P U → U.card ≤ W.card) :
    Lamp.Blocked pressure26 (front a (part a T) T) ((readAt T).comp c)
      (echoes b (part a T) T) (end26 W.card) := by
  intro f U k r u p cnt pay got done
  change finrank F _ + k = 6 at cnt
  rcases of_decide_eq_true done with h|⟨_,h⟩
  · exact not_lt.mpr (high f U (g.filled (by omega))) h.2
  have two : 1 < W.card := by omega
  obtain ⟨i,a,j,b',ne⟩ := one_lt_card.mp two
  obtain ⟨x,m,z⟩ := cap _ a
  obtain ⟨y,n,v⟩ := cap _ b'
  have left := g.patch m z
  have right := g.patch n v
  have sep := left.distinct right z v ne
  rcases h with h|h
  · have := left.less_ten right sep got
    omega
  have q := card_erase_of_mem (show j ∈ W.erase i from mem_erase.mpr ⟨ne.symm,b'⟩)
  rw [card_erase_of_mem a] at q
  obtain ⟨l,t⟩ := card_pos.mp (show 0 < ((W.erase i).erase j).card by omega)
  obtain ⟨lj,t⟩ := mem_erase.mp t
  obtain ⟨li,t⟩ := mem_erase.mp t
  obtain ⟨w,o,s⟩ := cap _ t
  have last := g.patch o s
  have := left.less_nine right last sep (left.distinct last z s li.symm)
    (right.distinct last v s lj.symm) got
  omega

theorem impossible : False := by
  obtain ⟨e,W,h,m,q⟩ := g.max_units
  obtain ⟨height4,cb,cc,cost⟩ := g.full
  have z := g.board.run (t:=pressure26) cost g.size (by rw [cb];rfl)
    (by rw [cc];decide) (by rw [height4,cc,g.size];decide)
    (fun _ _ => Nat.zero_le _) (by intro _ _ _ _ _ t; contradiction)
  exact Lamp.run z (g.stop e W h q) (valid26 ⟨W.card,by omega⟩)

end FiveCase

theorem TwelveCase.distance (g : TwelveCase a b c u P S)
    (m : x ∈ intoP P) (on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0) (ne : J.Nonempty) :
    9 ≤ J.card := by
  have := g.minimum (Joint.single m on) ne
  by_contra! low
  obtain ⟨T,f⟩ := g.list_of_eight m on (by omega)
  exact f.impossible
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

-- ElevenCut
/-! A word of weight ten in the 31-list can only miss matrices of width one. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

structure ElevenCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (T : Finset I)
    : Prop extends SevenCase a b c u P Tᶜ where
  size : T.card = 31

namespace ElevenCase
variable (z : ElevenCase a b c u P T)
include z

theorem narrow (st : S ⊆ T) : width (part a S) ≤ 2 := by
  have := z.estimates.small_width
  have := z.plane
  exact (width_mono (part_le a st)).trans (show width (away a Tᶜ) ≤ 2 by omega)

theorem confined (st : S ⊆ T) (w : 2 ≤ width (part a S)) : away b S ≤ intoP P :=
  into_original z.exact z.plane z.estimates (by rwa [compl_compl]) w

theorem joint_cap (j : Joint b P Tᶜ J) (d : J.card = 10) :
    finrank F (part a (Tᶜ ∪ J)ᶜ) = 3 ∧ width (part a (Tᶜ ∪ J)ᶜ) ≤ 1 := by
  have st : (Tᶜ ∪ J)ᶜ ⊆ T := (compl_subset_compl.mpr subset_union_left).trans_eq (compl_compl T)
  have size : (Tᶜ ∪ J)ᶜ.card = 21 := by
    rw [card_compl,card_union_of_disjoint j.disjoint,card_compl]
    have := card_le_univ T
    have := z.size
    omega
  have ub : finrank F (part a (Tᶜ ∪ J)ᶜ) ≤ 3 := by
    have := z.toSevenCase.tight (by rwa [compl_compl] : (Tᶜ ∪ J)ᶜ ⊆ Tᶜᶜ) (by omega)
    omega
  have zc := z.large
  rw [compl_compl,z.size] at zc
  have za := z.seven
  obtain ⟨_,hc,l,m⟩ := j.losses_of z.exact z.hu z.kept z.estimates.orthogonal
      z.plane (card_pos.mp (by omega))
  rw [part,compl_compl] at ub
  have lim := z.cycle.cycle.five (off_fit c (Tᶜ ∪ J)) (.inr hc)
  have low : 4 ≤ finrank F (away c (Tᶜ ∪ J)) := by omega
  have cap := z.toReady.edge_right (off_fit c (Tᶜ ∪ J)) hc low size.le
  constructor
  · rw [part,compl_compl]; omega
  by_contra! bad
  have := z.toSevenCase.few (by rwa [compl_compl] : (Tᶜ ∪ J)ᶜ ⊆ Tᶜᶜ) size.ge (z.confined st bad)
  omega

theorem high_distance (st : S ⊆ T) (w : 2 ≤ width (part a S)) :
    Lower (project b (away b S) T).range.subtype 1 11 := by
  apply TenCase.from_messages
  intro x J m on ne
  have k := z.toSevenCase.distance (z.confined st w m) (J:=J) (fun i => by simpa using on i) ne
  rw [compl_compl,z.size] at k
  by_contra! bad
  have j : Joint b P Tᶜ J := Joint.single (z.confined st w m) (fun i => by simpa using on i)
  have sub : S ⊆ (Tᶜ ∪ J)ᶜ := by
    intro i h
    simp only [mem_compl,mem_union,on,st h,away_iff.mp m i h]
    simp
  have := w.trans (width_mono (part_le a sub))
  have := (z.joint_cap j (by omega)).2
  omega

end ElevenCase
end

-- ElevenWidth
/-! Support bounds for messages vanishing on width-two sets. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace ElevenCase
variable (z : ElevenCase a b c u P T)
include z

theorem cost {d l : ℕ} (st : S ⊆ T) (inc : H ≤ intoP P) (sub : H ≤ away b S)
    (low : Lower (project b H T).range.subtype d l) (big : 2+d ≤ finrank F H) :
    S.card + l ≤ 31 := by
  have dim := project_balance b H T
  have k := z.toSevenCase.zero
  rw [compl_compl] at k
  have zero := (Submodule.finrank_mono (inf_le_inf inc (le_refl (away b T)))).trans k.le
  let L := (project b H T).range
  have dl : d ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L dl
  let W := univ.filter fun i : ↥T => i.val ∉ S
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
  have m : W.image Subtype.val ⊆ T \ S := by
    intro i h0
    obtain ⟨x,m,rfl⟩ := mem_image.mp h0
    exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp m).2⟩
  have bound := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset st,z.size] at bound
  have := (card_le_card st).trans z.size.le
  omega

theorem sharp (st : S ⊆ T) (w : 2 ≤ width (part a S)) :
    (3 ≤ finrank F (away b S) → S.card ≤ 20) ∧
    (4 ≤ finrank F (away b S) → S.card ≤ 14) ∧
    (5 ≤ finrank F (away b S) → S.card ≤ 11) ∧
    (6 ≤ finrank F (away b S) → S.card ≤ 9) ∧
    (7 ≤ finrank F (away b S) → S.card ≤ 8) ∧
    (8 ≤ finrank F (away b S) → S.card ≤ 7) := by
  let L := (project b (away b S) T).range
  have inc := z.confined st w
  have one := z.high_distance st w
  have two : Lower L.subtype 2 17 := next_lower one (by intro m a b; change m ≤ 3*(m-11) at b; omega)
  have three : Lower L.subtype 3 20 := next_lower two (by intro m a b; change m ≤ 7*(m-17) at b; omega)
  have four : Lower L.subtype 4 22 := next_lower three (by intro m a b; change m ≤ 15*(m-20) at b; omega)
  have five : Lower L.subtype 5 23 := next_lower four (by intro m a b; change m ≤ 31*(m-22) at b; omega)
  have six : Lower L.subtype 6 24 := next_lower five (by intro m a b; change m ≤ 63*(m-23) at b; omega)
  exact ⟨fun y => by have := z.cost st inc le_rfl one y; omega,
    fun y => by have := z.cost st inc le_rfl two y; omega,
    fun y => by have := z.cost st inc le_rfl three y; omega,
    fun y => by have := z.cost st inc le_rfl four y; omega,
    fun y => by have := z.cost st inc le_rfl five y; omega,
    fun y => by have := z.cost st inc le_rfl six y; omega⟩

end ElevenCase
end

-- ElevenColumn
/-! A column in the seven-space on 31 positions needs at least eighteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace ElevenCase
variable (z : ElevenCase a b c u P T)
include z

theorem two_spare (st : S ⊆ T) (h : width (away c S) ≤ 3)
    {p : ℕ} (co : Cost (away c S) p) : p + S.card ≤ 40 := by
  have pay := (containing_cost z.exact.cycle.cycle co (off_fit c S)).1
  have x := (neighbour_caps z.exact.cycle.cycle (off_fit c S)).1
  have l := (rectangle (part a S)).trans (Nat.mul_le_mul_right _ (z.narrow st))
  change finrank F (away a Sᶜ) ≤ 2 * height (away a Sᶜ) at l
  rw [card_compl] at pay
  have := card_le_univ S
  have := z.n
  omega

theorem column (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (w : 2 ≤ width (part a S)) (d : 2 ≤ finrank F H) (h : height H ≤ 1) :
    18 ≤ S.card ∧ (S.card ≤ 19 → 3 ≤ finrank F (away b S)) := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  have lo := ((block_table z.exact z.n).1 _ _ fit (.inr (by omega))).second d
  have hr : 1 ≤ height H := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
    omega
  have y := column_budget z.exact s h
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := z.sharp st w
  have tb := Submodule.finrank_mono (z.confined st w)
  rw [intoP_dim,z.plane] at tb
  have ht : height (rev (away c S)) ≤ 3 := by
    have := (neighbour_caps z.exact fit).2
    rw [height,rev_rev]
    omega
  have fit' := fits_flip (off_fit c S)
  have l := card_compl S
  have n := z.n
  have u8 := fun (k : 8 ≤ finrank F (away c S)) =>
    SquarePrice.eight26 z.exact.reverse.cycle n (by rwa [dim_rev] : 8 ≤ finrank F (rev (away c S))) ht fit'
  have high (k : 9 ≤ finrank F (away c S)) : (10 ≤ finrank F (away c S) → 18 + finrank F (away c S) + S.card ≤ 40) ∧ 27 ≤ Sᶜ.card := by
    refine ⟨?_,supports27 z.exact.reverse.cycle n (by rwa [dim_rev] : 9 ≤ finrank F (rev (away c S))) ht fit'⟩
    intro nz
    have w4 : width (rev (away c S)) = 4 := by
      have y := (rectangle _).trans (Nat.mul_le_mul_left _ ht)
      rw [dim_rev] at y
      have := (Eighteen.area (rev (away c S))).1
      omega
    have cost := cost_rev (Weak.all_wide wide27 _ (by rwa [dim_rev]) w4 ht)
    rw [dim_rev] at cost
    exact z.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
  have seven (k : 7 ≤ finrank F (away c S)) : 22 + S.card ≤ 40 := by
    have cost := cost_rev (Weak.all_seven SquareGrowth.sq22 _ (by rwa [dim_rev]) ht)
    rw [dim_rev] at cost
    have := z.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
    omega
  have twelve (k : 12 ≤ finrank F (away c S)) : 32 + S.card ≤ 40 := by
    have cost := cost_rev (BroadGrowth.broad32 _ (by rwa [dim_rev]) ht)
    exact z.two_spare st (by rw [height,rev_rev] at ht; exact ht) cost
  have max := (rectangle (rev (away c S))).trans (Nat.mul_le_mul (Eighteen.area _).1 ht)
  rw [dim_rev] at max
  obtain ⟨ten,nine⟩ := show (10 ≤ finrank F (away c S) → 18 + finrank F (away c S) + S.card ≤ 40) ∧
      (9 ≤ finrank F (away c S) → 27 ≤ Sᶜ.card) from ⟨fun d => (high (by omega)).1 d,fun d => (high d).2⟩
  omega

end ElevenCase
end

-- DoubleTest
/-! A length test on all six messages is needed only if the first gain reaches five. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace Double
open Change

def test : Test := ⟨29,6,16,1,fun _ _ => 0,fun q r =>
  decide (q ≤ 25 ∧ 13 ≤ r ∨ q ≤ 19 ∧ 12 ≤ r ∨ q ≤ 15 ∧ 11 ≤ r)⟩
def stop : Test.Guard := fun k _ _ u p => decide (k = 0 ∧ 13 ≤ u ∧ 9 ≤ p)

set_option maxHeartbeats 5000000 in
theorem check : test.late stop 5 4 3 4 0 2 0 = true ∧
    test.late stop 6 0 0 0 0 5 14 = true := by decide +kernel

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

theorem enough {e : Change h} (init : LowerStep e D ∅ 5)
    (d : finrank F D = 6) : Need e D ∅ 14 := by
  intro g fix T sub all
  have low : LowerStep g D ∅ 5 := fun e k => init e (fix.trans k)
  have bot : g.inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    apply g.f.injective
    rw [map_zero]
    exact funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  obtain ⟨K,dim,dist⟩ := segment g low sub
  rw [bot,finrank_bot] at dim
  by_contra! small
  exact Forbidden.impossible Forbidden.thirteen (R:=K.subtype) (by omega)
    (by rw [Fintype.card_coe,card_sdiff_of_subset sub,card_empty];omega) dist

theorem flag (run : Run test h c D)
    (block : Run.Blocked test h c D stop)
    (low : LowerStep (Change.start h) D ∅ 4) : False := by
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  have num : finrank F D = 6 := run.rk
  obtain ⟨g,hg,d,md,nz,first⟩ := pick (e:=Change.start h) (s:=∅) (D:=D)
    (by rw [bot,finrank_bot,num];decide)
  let W := hit ∅ (g.f d)
  have x := low _ hg _ md nz
  change 4 ≤ W.card at x
  have z : finrank F (g.inside D ∅) = 0 := by rw [hg.inside,bot,finrank_bot]
  have prior : History g D c ∅ 0 0 := fun m => by omega
  have ready : Reached g D ∅ := fun i m => (notMem_empty _ m).elim
  by_cases big : 5 ≤ W.card
  · have init : LowerStep g D ∅ 5 := fun a b y l n => big.trans (first a b y l n)
    exact run.late_walk block 6 g ∅ 0 0 0 5 14 (by omega) (Nat.zero_le _)
      prior (enough init num) init ready (by rw [card_empty];exact check.2)
  have size : W.card = 4 := by omega
  have n := increase md nz first
  change finrank F (g.inside D (∅ ∪ W)) = _ at n
  have pay := run.late_pay 5 md first nz (Nat.zero_le _) prior
  have val : test.lateCost 5 0 0 0 W.card = 3 := by rw [size];decide
  rw [val] at pay
  have rest := Change.residual md first
  change LowerStep g D (∅ ∪ W) ((W.card+1)/2) at rest
  rw [size] at rest
  exact run.late_walk block 5 g (∅ ∪ W) 3 4 0 2 0 (by omega) pay
    (fun _ => ⟨∅,d,md,(by rw [←size];exact first),size,rfl,Nat.zero_le _⟩)
    (fun _ _ _ _ _ => Nat.zero_le _) rest (ready.next (Fix.refl _ _) md first)
    (by rw [empty_union,size];exact check.1)

end Double
end

-- DoubleSetup
/-! A six-dimensional shortening at either possible height on 29 positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace Double

structure Six (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V)
    (T : Finset I) (H : Space) (S : Finset I) (loss : ℕ) : Prop extends Local a b c H S where
  z : ElevenCase a b c u P T
  sub : S ⊆ T
  len : S.card = 29
  dimH : finrank F H = 6
  entire : H = part a S
  tall : height H = 4 - loss
  cb : finrank F (away b S) = 2
  cc : finrank F (away c S) = loss
  cost : Cost H (22 - 2*loss)

theorem setup (z : ElevenCase a b c u P T) (st : S ⊆ T) (sz : S.card = 29)
    (d : 6 ≤ finrank F (part a S)) (loss : ℕ) (one : loss ≤ 1)
    (h : height (part a S) = 4 - loss) :
    Six a b c u P T (part a S) S loss := by
  have sub : S ⊆ Tᶜᶜ := by rwa [compl_compl]
  have w := z.toSevenCase.narrow_eq sub (by omega)
  have ss : IsSupport (a.domRestrict (part a S)) S := by
    obtain ⟨U,t,p⟩ := trim (inside_fit a S)
    have le := in_short (show Fits a (part a S) U from fun _ m => on_actual t ⟨_,m⟩)
    have lo := z.toSevenCase.six29 (p.trans sub) (d.trans (Submodule.finrank_mono le))
    have eq := eq_of_subset_of_card_le p (sz.le.trans lo)
    rwa [eq] at t
  have f : Local a b c (part a S) S := ⟨z.exact,z.n,w,ss⟩
  have bound := z.toSevenCase.seven31 sub
  have two := z.toSevenCase.small sub (by omega) w
  have lo := z.toSevenCase.zero
  have inc : intoP P ⊓ away b Tᶜᶜ ≤ away b S := inf_le_right.trans (off_le _ sub)
  have := Submodule.finrank_mono inc
  have cw := (neighbour_caps z.exact f.fits).2
  have cap := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  obtain ⟨k,price,r⟩ := flipped_rate (H:=part a S) (by omega) w (by omega)
  have p := actual_cost z.exact price ss
  have lim := (z.near_seven w.le f.fits (by omega)).1
  have k3 := r.2.2.2.2.2.2.2.2.2.1 d
  have k4 := r.2.2.2.2.2.2.2.2.2.2.1 d
  exact ⟨f,z,st,sz,by omega,rfl,h,by omega,by omega,weak price (by omega)⟩

variable {loss : ℕ} (g : Six a b c u P T H S loss)
include g

theorem mult : Multiplicity a H S 2 := by
  intro i
  have sub : original a H S {i} ⊆ S := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have d := Change.tail_size (front a H S) {i}
  have rk := ((readAt ({i} : Finset S)).comp (front a H S)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_singleton] at rk
  change Change.readRank (front a H S) {i} ≤ 1 at rk
  have lo := g.dimH
  have k := g.z.toSevenCase.five27
    (show S \ original a H S {i} ⊆ Tᶜᶜ from by rw [compl_compl];exact sdiff_subset.trans g.sub)
    ((show 5 ≤ finrank F (Change.tail (front a H S) {i}) by omega).trans
      (Submodule.finrank_mono (in_short (g.tail_fit _))))
  rw [card_sdiff_of_subset sub,g.len,original,card_image_of_injective _ Subtype.val_injective] at k
  simp [clusters] at k
  omega

theorem begin29 : Change.LowerStep (Change.start (front a H S)) (echoes b H S) ∅ 4 := by
  apply g.z.toSevenCase.begin_step (by rw [compl_compl];exact g.sub) g.toLocal g.cb
  intro W lt
  have := (original_size W (mult g)).2
  have := le_card_sdiff (original a H S W) S
  have := g.len
  omega

end Double
end

-- DoubleSpan
/-! Disjoint supports after choosing the remaining coordinates. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace Double

variable {loss : ℕ} (g : Six a b c u P T H S loss)
include g

theorem cost_left (e : Change (front a H S)) (D W : Finset S) (p : W ⊆ Dᶜ) :
    let L := Change.tail (front a H S) W
    let C := away (e.back ((readAt S).comp c)) Wᶜ
    16 + e.spent ((readAt S).comp c) D + W.card ≤ S.card + finrank F C ∧
    height L + width C ≤ 4 ∧ finrank F C ≤ width C * 4 := by
  let B := e.back ((readAt S).comp c)
  have d : finrank F (away B D) + D.card = 16 + e.spent ((readAt S).comp c) D := away_rank e D
  have dis : D ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (p z) m
  have le := grow_off B dis
  have size := card_le_univ W
  rw [Fintype.card_coe] at size
  rw [card_compl,Fintype.card_coe] at le
  refine ⟨?_,?_,(rectangle _).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)⟩
  · unfold B at *
    omega
  exact behind g.eq (g.tail_fit W) (fit_back e W) (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)

theorem no_column {H' : Space} (fit : Fits a H' J) (j : J ⊆ T) (h : height H' ≤ 1)
    (d : 2 ≤ finrank F H') : 18 ≤ J.card := by
  obtain ⟨U,s,p⟩ := trim fit
  have le := in_short (show Fits a H' U from fun _ m => on_actual s ⟨_,m⟩)
  have x := (rectangle H').trans (Nat.mul_le_mul_left _ h)
  have w : 2 ≤ width (part a U) := le_trans (by omega) (width_mono le)
  exact (g.z.column (p.trans j) s w d h).1.trans (card_le_card p)

end Double

namespace Double
variable (g : Six a b c u P T H S 0)
include g

theorem squeeze (e : Change (front a H S)) (D : Finset S) (δ : ℕ)
    (pay : S.card ≤ 16 + e.spent ((readAt S).comp c) D + δ) :
    let W := Dᶜ
    let L := Change.tail (front a H S) W
    (Change.readRank (front a H S) W + height L ≤ 4 + δ) ∧
    finrank F L ≤ 2 * height L ∧ (S \ original a H S W).card ≤ D.card := by
  have loss : ∀ W ⊆ Dᶜ, W.card = δ + 1 → height (Change.tail (front a H S) W) < height H := by
    intro W sub len
    obtain ⟨h,u,l⟩ := cost_left g e D W sub
    rw [g.tall]
    omega
  have lo := Change.compressed _ _ _ loss
  rw [g.tall] at lo
  have w := (width_mono (Change.tail_le (front a H S) Dᶜ)).trans g.width.le
  refine ⟨lo,(rectangle _).trans (Nat.mul_le_mul_right _ w),?_⟩
  have big := (original_size Dᶜ (mult g)).1
  have sub : original a H S Dᶜ ⊆ S := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  rw [card_compl,Fintype.card_coe] at big
  rw [card_sdiff_of_subset sub]
  omega

theorem one_check (e : Change (front a H S)) (D : Finset S)
    (pay : 12 ≤ e.spent ((readAt S).comp c) D) : 20 ≤ D.card := by
  by_contra! bad
  have len := g.len
  have w : 10 ≤ Dᶜ.card := by rw [card_compl,Fintype.card_coe]; omega
  have cut := (Checks.tail g.toLocal g.dimH.ge g.cc e D 1 (by omega)).2 w
  obtain ⟨l,d,_⟩ := squeeze g e D 1 (by omega)
  have k := Change.tail_size (front a H S) Dᶜ
  have x := g.dimH
  obtain ⟨r,s,t⟩ := cost_left g e D Dᶜ (Subset.refl _)
  have := no_column g (g.tail_fit Dᶜ) (sdiff_subset.trans g.sub) (by omega) (by omega)
  omega

end Double
end

-- DoubleFresh
/-! Two remaining positions in one group would give a disjoint ruling plane in the next slot. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace Double

variable (g : Six a b c u P T H S 0)
include g

theorem fresh (e : Change (front a H S)) (D : Finset S)
    (pay : 13 ≤ e.spent ((readAt S).comp c) D) : Change.Fresh (front a H S) Dᶜ := by
  intro i j mi mj same
  by_contra ne
  let W : Finset S := {i,j}
  have size : W.card = 2 := card_eq_two.mpr ⟨i,j,ne,rfl⟩
  have sub : W ⊆ Dᶜ := insert_subset mi (singleton_subset_iff.mpr mj)
  let Q := original a H S W
  have q : Q ⊆ S := by
    intro k m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact i.property
  have len := g.len
  have eq : Boundary.group (front a H S) i = Boundary.group (front a H S) j := by
    ext t
    simp only [Boundary.group,mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun m v => (same v).symm.trans (m v),fun m v => (same v).trans (m v)⟩
  have val : Q = original a H S {i} := by simp [Q,W,original,clusters,eq]
  have n : (S \ Q).card = 27 := by
    have lo : W.card ≤ Q.card := (original_size W (mult g)).1
    have hi : Q.card ≤ 2 := by simpa [val] using (original_size {i} (mult g)).2
    rw [card_sdiff_of_subset q]
    omega
  have low : 5 ≤ finrank F (part a (S \ Q)) := by
    rw [val]
    apply le_trans _ (Submodule.finrank_mono (in_short (g.tail_fit {i})))
    have r := Change.tail_size (front a H S) {i}
    have v := ((readAt {i}).comp (front a H S)).range.finrank_le
    rw [finrank_pi,Fintype.card_coe,card_singleton] at v
    change Change.readRank (front a H S) {i} ≤ 1 at v
    have := g.dimH
    omega
  have st : S \ Q ⊆ T := sdiff_subset.trans g.sub
  have hi := g.z.toSevenCase.six29 (by rw [compl_compl];exact st : S \ Q ⊆ Tᶜᶜ)
  have f : Fits a (part a (S \ Q)) (S \ Q) := inside_fit a _
  have l := (g.z.near_seven (g.z.narrow st) f low).1
  have m := (cost_left g e D W sub).1
  have k : away (e.back ((readAt S).comp c)) Wᶜ ≤ away c (S \ Q) := by
    apply in_away
    intro x hx i hi
    apply fit_back e W x hx
    simpa [Q] using hi
  have := Submodule.finrank_mono k
  omega

theorem done (e : Change (front a H S)) (D : Finset S) (r : ℕ)
    (pay : r ≤ e.spent ((readAt S).comp c) D)
    (_ : finrank F (e.inside (echoes b H S) D) = 6) : test.exit D.card r ≠ true := by
  intro out
  change decide (D.card ≤ 25 ∧ 13 ≤ r ∨ D.card ≤ 19 ∧ 12 ≤ r ∨ D.card ≤ 15 ∧ 11 ≤ r) = true at out
  have len := g.len
  have c := card_compl D
  rw [Fintype.card_coe] at c
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
  · obtain ⟨k,u,_⟩ := squeeze g e D 0 (by omega)
    have t := Change.tail_size (front a H S) Dᶜ
    have d := g.dimH
    have h : Change.readRank (front a H S) Dᶜ ≤ 2 := by omega
    have v := (fresh g e D (by omega)).count g.act
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · have := one_check g e D (by omega)
    omega
  have := (Checks.tail g.toLocal g.dimH.ge g.cc e D 2 (by omega)).1
  omega

end Double
end

-- DoubleEnd
/-! A large last gain with at least nine previous charges leaves a column on at most sixteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace Double

variable (g : Six a b c u P T H S 0)
include g

theorem last (run : Run test (front a H S) ((readAt S).comp c) (echoes b H S)) :
    Run.Blocked test (front a H S) ((readAt S).comp c) (echoes b H S) stop := by
  intro e D k r u p _ _ prev _ out
  obtain ⟨_,large,many⟩ := of_decide_eq_true out
  obtain ⟨A,x,mx,_,size,eq,prior⟩ := prev (by omega)
  let W := Change.hit A (e.f x)
  have t : W.card = u := size
  have y := Change.patch g.ort e mx A
  dsimp only at y
  rw [eq] at y
  change _ + Change.readRank (front a H S) W ≤ e.spent ((readAt S).comp c) D at y
  have w := e.spent_room ((readAt S).comp c) D
  rw [Fintype.card_coe] at w
  have n : 16 ≤ finrank F ((readAt S).comp c).range := run.cnt
  have z := Change.tail_size (front a H S) W
  have sub : W ⊆ Aᶜ := fun i mi => mem_compl.mpr (Change.has.mp mi).1
  obtain ⟨left,wt,cn⟩ := cost_left g e A W sub
  have len := g.len
  have dim := g.dimH
  have u := no_column g (g.tail_fit W) (sdiff_subset.trans g.sub) (by omega) (by omega)
  have l : original a H S W ⊆ S := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  rw [card_sdiff_of_subset l] at u
  have := (original_size W (mult g)).1
  omega

theorem impossible : False := by
  have run := g.run (t:=test) g.cost g.len (by rw [g.cb];rfl)
    (by rw [g.cc];decide) (by rw [g.cc,g.tall,g.len];decide)
    (fun _ _ => Nat.zero_le _) (done g)
  exact flag run (last g run) (begin29 g)

end Double

theorem ElevenCase.six (z : ElevenCase a b c u P T) (st : S ⊆ T)
    (size : S.card ≤ 29) (d : 6 ≤ finrank F (part a S)) : height (part a S) = 3 := by
  have lo := z.toSevenCase.six29 (by rwa [compl_compl]) d
  have high := (Eighteen.area (part a S)).2
  have l := (rectangle (part a S)).trans (Nat.mul_le_mul_right _ (z.narrow st))
  by_contra bad
  exact Double.impossible (Double.setup z st (by omega) d 0 (by decide) (by omega))
end

-- CheckLoss
/-! The count with an arbitrary kernel on the restricted list. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem visible_rank [Fintype W] [FiniteDimensional F X] (t : I → Term W)
    (g : X →ₗ[F] (I → F)) (m : X →ₗ[F] A W)
    (zero : ∀ x, readChecks t (g x) = 0) (out : ∀ x, readLast t (g x) = m x) :
    finrank F m.range < 2 ^ (Fintype.card I - finrank F g.range) := by
  let p := readChecks t
  let q := readLast t
  have a : g.range ≤ p.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (zero x)
  have r := Submodule.finrank_mono a
  have d := p.finrank_range_add_finrank_ker
  rw [finrank_pi] at d
  have l : m.range ≤ (q.domRestrict p.ker).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨g x,LinearMap.mem_ker.mpr (zero x)⟩,out x⟩
  have e : finrank F p.range ≤ Fintype.card I - finrank F g.range := by omega
  exact ((Submodule.finrank_mono l).trans_lt (rank_bound t)).trans_le
    (Nat.pow_le_pow_right (by decide) e)

variable {U : Submodule F V} {G : Space} {h : H →ₗ[F] (I → F)}
    {g : G →ₗ[F] (I → F)}
theorem pair_range (p : Pair H U) (r : FormulaOn h a g) :
    finrank F (readOn U G).range < 2 ^ (Fintype.card I - finrank F g.range) := by
  apply visible_rank (columns p h a) g _
  · intro y
    apply Prod.ext
    · funext t
      simp only [readChecks,Fintype.linearCombination_apply,Prod.fst_sum,Prod.smul_fst,
        Finset.sum_apply,Pi.smul_apply,Term.check,Term.left,columns]
      rw [output r,p.kill]
      ext k
      simp [mv]
    funext t
    simp only [readChecks,Fintype.linearCombination_apply,Prod.snd_sum,Prod.smul_snd,
      Finset.sum_apply,Pi.smul_apply,Term.check,Term.right,columns,Pi.sub_apply,
      smul_sub,sum_sub_distrib]
    rw [output r,output r,p.hit,p.other,sub_self]
    rfl
  intro y
  funext t
  simp only [readLast,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
    Term.right,columns]
  rw [output r,p.hit]
  rfl

theorem dim_range (d : 5 ≤ finrank F H) (w : width H ≤ 2) (r : FormulaOn h a g)
    :
    finrank F G + 4 * finrank F H <
      16 + 4 * height H + 2 ^ (Fintype.card I - finrank F g.range) := by
  obtain ⟨U,low,⟨p⟩⟩ := common d w
  have l := pair_range p r
  have := invisible U G
  omega

end Checks
end

-- CheckPrice
/-! Every deficit bounds the length of the unselected list, at any height. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem price (f : Local a b c H S) (d : 5 ≤ finrank F H)
    (e : Change (front a H S)) (D : Finset S) (δ : ℕ)
    (pay : S.card + finrank F (away c S) ≤ 16 + e.spent ((readAt S).comp c) D + δ) :
    S.card + finrank F (away c S) + 4 * finrank F H <
      D.card + 16 + 4 * height H + δ + 2^δ := by
  let B := e.back ((readAt S).comp c)
  let G := away B D
  have r : Formula H (front a H S) (e.f.toLinearMap.comp ((readAt S).comp b)) B :=
    fun z x y => (f.form z x y).trans (e.keep z (readAt S (b x)) (readAt S (c y))).symm
  have sz : finrank F G + D.card = 16 + e.spent ((readAt S).comp c) D := away_rank e D
  have off : Fits B G Dᶜ := fun _ m i ni => away_iff.mp m i (by simpa using ni)
  have m := dim_range d f.width.le (on_support r off)
  rw [Fintype.card_coe] at m
  have eq : G ⊓ away B Dᶜ = away c S := by
    ext x
    constructor
    · intro hx
      apply LinearMap.mem_ker.mpr
      apply e.g.injective
      rw [map_zero]
      funext i
      by_cases k : i ∈ D
      · exact away_iff.mp hx.1 i k
      exact away_iff.mp hx.2 i (mem_compl.mpr k)
    intro hx
    have z : B x = 0 := (congrArg e.g (LinearMap.mem_ker.mp hx)).trans (map_zero _)
    exact ⟨away_iff.mpr fun i _ => congrFun z i,away_iff.mpr fun i _ => congrFun z i⟩
  have k := project_balance B G Dᶜ
  rw [eq] at k
  have s := card_compl D
  rw [Fintype.card_coe] at s
  have t : Dᶜ.card - finrank F (project B G Dᶜ).range ≤ δ := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) t
  omega

end Checks
end

-- ShortTest
/-! The changed C list has rank fifteen. Its fourteen relations leave no unused coordinate. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace ShortImage

def test : Test := ⟨29,6,15,0,fun _ _ => 0,fun q r =>
  decide (q ≤ 28 ∧ 14 ≤ r ∨ q ≤ 23 ∧ 13 ≤ r ∨ q ≤ 20 ∧ 12 ≤ r ∨ q ≤ 15 ∧ 11 ≤ r)⟩
def stop : Test.Guard := fun k _ _ u p => decide (k = 0 ∧ 13 ≤ u ∧ 10 ≤ p)

set_option maxHeartbeats 5000000 in
theorem check : test.late stop 6 0 0 0 0 4 0 = true := by decide +kernel

open Double
variable (g : Double.Six a b c u P T H S 1)
include g

theorem full (e : Change (front a H S)) (D : Finset S)
    (pay : 14 ≤ e.spent ((readAt S).comp c) D) : 29 ≤ D.card := by
  have len := g.len
  by_contra! small
  have pos : 0 < Dᶜ.card := by rw [card_compl,Fintype.card_coe];omega
  obtain ⟨i,mi⟩ := card_pos.mp pos
  let W := ({i} : Finset S)
  have sub : W ⊆ Dᶜ := singleton_subset_iff.mpr mi
  have size : W.card = 1 := card_singleton _
  let Q := original a H S W
  have q : Q ⊆ S := by
    intro k m
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    exact i.property
  obtain ⟨l,h⟩ := original_size W (mult g)
  have n : 27 ≤ (S \ Q).card ∧ (S \ Q).card ≤ 28 := by
    rw [card_sdiff_of_subset q]
    unfold Q
    omega
  have low : 5 ≤ finrank F (part a (S \ Q)) := by
    apply le_trans _ (Submodule.finrank_mono (in_short (g.tail_fit W)))
    have r := Change.tail_size (front a H S) W
    have v := ((readAt W).comp (front a H S)).range.finrank_le
    rw [finrank_pi,Fintype.card_coe] at v
    change Change.readRank (front a H S) W ≤ W.card at v
    have := g.dimH
    omega
  have st : S \ Q ⊆ T := sdiff_subset.trans g.sub
  have hi := g.z.toSevenCase.six29 (by rw [compl_compl];exact st : S \ Q ⊆ Tᶜᶜ)
  have f : Fits a (part a (S \ Q)) (S \ Q) := inside_fit a _
  have l := (g.z.near_seven (g.z.narrow st) f low).1
  have m := (cost_left g e D W sub).1
  have k : away (e.back ((readAt S).comp c)) Wᶜ ≤ away c (S \ Q) := by
    apply in_away
    intro x hx i hi
    apply fit_back e W x hx
    simpa [Q] using hi
  have := Submodule.finrank_mono k
  omega

end ShortImage
end

-- ShortEnd
/-! No six dimensions fit on 29 positions. The 31 labels must all be distinct. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace ShortImage

open Double
variable (g : Double.Six a b c u P T H S 1)
include g

theorem done (e : Change (front a H S)) (D : Finset S) (r : ℕ)
    (pay : r ≤ e.spent ((readAt S).comp c) D)
    (_ : finrank F (e.inside (echoes b H S) D) = 6) : test.exit D.card r ≠ true := by
  intro out
  have len := g.len
  have h := g.tall
  have l := g.cc
  have d := g.dimH
  have bound := Checks.price g.toLocal (by omega) e D
  change decide (D.card ≤ 28 ∧ 14 ≤ r ∨ D.card ≤ 23 ∧ 13 ≤ r ∨
    D.card ≤ 20 ∧ 12 ≤ r ∨ D.card ≤ 15 ∧ 11 ≤ r) = true at out
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
  · have := full g e D (by omega)
    omega
  · have := bound 1 (by omega)
    omega
  · have := bound 2 (by omega)
    omega
  have := bound 3 (by omega)
  omega

theorem last (run : Run test (front a H S) ((readAt S).comp c) (echoes b H S)) :
    Run.Blocked test (front a H S) ((readAt S).comp c) (echoes b H S) stop := by
  intro e D k r u p _ _ prev _ out
  obtain ⟨_,large,many⟩ := of_decide_eq_true out
  obtain ⟨A,x,mx,_,size,eq,prior⟩ := prev (by omega)
  let W := Change.hit A (e.f x)
  have t : W.card = u := size
  have y := Change.patch g.ort e mx A
  dsimp only at y
  rw [eq] at y
  change _ + Change.readRank (front a H S) W ≤ e.spent ((readAt S).comp c) D at y
  have w := e.spent_room ((readAt S).comp c) D
  rw [Fintype.card_coe] at w
  have n : 15 ≤ finrank F ((readAt S).comp c).range := run.cnt
  have z := Change.tail_size (front a H S) W
  have sub : W ⊆ Aᶜ := fun i mi => mem_compl.mpr (Change.has.mp mi).1
  obtain ⟨left,wt,cn⟩ := cost_left g e A W sub
  have len := g.len
  have dim := g.dimH
  have u := no_column g (g.tail_fit W) (sdiff_subset.trans g.sub) (by omega) (by omega)
  have l : original a H S W ⊆ S := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  rw [card_sdiff_of_subset l] at u
  have := (original_size W (mult g)).1
  omega

theorem impossible : False := by
  have run := g.run (t:=test) g.cost g.len (by rw [g.cb];rfl)
    (by rw [g.cc];decide) (by rw [g.cc,g.tall,g.len];decide)
    (fun _ _ => Nat.zero_le _) (done g)
  exact run.late (last g run) (begin29 g) check

end ShortImage

theorem ElevenCase.six30 (z : ElevenCase a b c u P T)
    (st : S ⊆ T) (d : 6 ≤ finrank F (part a S)) : 30 ≤ S.card := by
  have lo := z.toSevenCase.six29 (by rwa [compl_compl]) d
  by_contra! bad
  exact ShortImage.impossible (Double.setup z st (by omega) d 1 le_rfl (z.six st (by omega) d))
end

-- ElevenPlane
/-! Planes in the seven-space on 31 positions require ten positions even without a ruling. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace ElevenCase
variable (z : ElevenCase a b c u P T)
include z

theorem pair' (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S) :
    24 ≤ S.card + finrank F ↥(intoP P ⊓ away b S) + finrank F (away c S) := by
  have l : P ≤ orth H := by
    have i : H ≤ part a S := in_short (fun _ m => on_actual s ⟨_,m⟩)
    exact z.estimates.orthogonal.trans (orth_anti (i.trans (part_le a st)))
  have act : Active (project a H S) := fun i => (s i).mp i.property
  let g := (readAt S).comp c
  have rep : Formula H (project a H S) ((readAt S).comp b) g := restricted_identity z.exact.cycle H S s
  have pay := rank_pair (project a H S) (project b (intoP P) S) g act (by
    intro x y v
    obtain ⟨p,hp⟩ := y.property
    let w (j : Fin 4) : orth H := ⟨(p j).val,l (p j).property⟩
    have eq : pack H w = y.val := hp
    exact (rep x y.val v).symm.trans (by rw [← eq]; exact Costing.vanish H x w v))
  rw [Fintype.card_coe] at pay
  have d := project_balance b (intoP P) S
  rw [intoP_dim,z.plane] at d
  have dk : finrank F g.range + finrank F (away c S) = 16 :=
    g.finrank_range_add_finrank_ker.trans Weak.matrix_dim
  omega

theorem plane10 (st : S ⊆ T) (d : 2 ≤ finrank F (part a S)) : 10 ≤ S.card := by
  obtain ⟨E,h,le⟩ := trim (inside_fit a S)
  apply le_trans _ (card_le_card le)
  let K := part a S
  have f : Fits a K E := fun _ m => on_actual h ⟨_,m⟩
  have eq : K = part a E := le_antisymm (in_short f) (part_le a le)
  by_cases w : width K ≤ 1
  · obtain ⟨L,p,l⟩ := take_dim K d
    obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono p).trans w) (by omega)
    exact (z.cycle.cycle.plane10 v nv) Q (dq.trans l) E (fun x => f _ (p (inc x)))
  have wk : 2 ≤ width (part a E) := by rw [← eq];omega
  have sub := le.trans st
  by_cases col : height K ≤ 1
  · exact le_trans (by decide : 10 ≤ 18) (z.column sub h wk d col).1
  have min := Weak.basic_cost z.exact.cycle (cost_rev (flat (rev K))) f
  change 4 * height K ≤ E.card at min
  have y := z.pair' sub h
  have w2 := (neighbour_caps z.exact f).2
  have max := (rectangle (away c E)).trans
    (Nat.mul_le_mul (show width (away c E) ≤ 2 by omega) (Eighteen.area _).2)
  have k := Submodule.finrank_mono (inf_le_right (a := intoP P) (b := away b E))
  obtain ⟨_,_,_,_,b7,b8⟩ := z.sharp sub wk
  have ub := Submodule.finrank_mono (z.confined sub wk)
  rw [intoP_dim,z.plane] at ub
  unfold K at min col
  omega

end ElevenCase
end

-- ElevenWhole
/-! The entire seven-space has distinct nonzero labels, rank sixteen on C, and six projected messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

structure Whole (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V)
    (T : Finset I) (H : Space) : Prop extends Local a b c H T where
  z : ElevenCase a b c u P T
  dimH : finrank F H = 7
  entire : H = part a T
  tall : height H = 4
  cb : finrank F (away b T) = 2
  cc : finrank F (away c T) = 0
  cost : Cost H 24

theorem setup (z : ElevenCase a b c u P T) : Whole a b c u P T (part a T) := by
  have s := z.toSevenCase.active31 (by rw [compl_compl];exact z.size)
  rw [compl_compl] at s
  have d : finrank F (part a T) = 7 := z.seven
  have w : width (part a T) = 2 := z.inside.2
  have f : Local a b c (part a T) T := ⟨z.exact,z.n,w,s⟩
  have b0 := z.toSevenCase.zero
  rw [compl_compl,inf_eq_right.mpr (z.confined (Subset.refl _) w.ge)] at b0
  have h : height (part a T) = 4 := by
    have := (rectangle _).trans (Nat.mul_le_mul_right _ w.le)
    have := (Eighteen.area (part a T)).2
    omega
  have cw := (neighbour_caps z.exact f.fits).2
  have cap := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  obtain ⟨k,price,r⟩ := flipped_rate (H:=part a T) (by omega) w (by omega)
  have m := r.2.2.2.2.2.2.2.2.2.2.2.1 d.ge
  exact ⟨f,z,d,rfl,h,b0,by omega,weak price m⟩

variable (g : Whole a b c u P T H)
include g

theorem single : Multiplicity a H T 1 := by
  intro i
  have sub : original a H T {i} ⊆ T := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have d := Change.tail_size (front a H T) {i}
  have rk := ((readAt ({i} : Finset T)).comp (front a H T)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_singleton] at rk
  change Change.readRank (front a H T) {i} ≤ 1 at rk
  have lo := g.dimH
  have k := g.z.six30 (show T \ original a H T {i} ⊆ T from sdiff_subset)
    ((show 6 ≤ finrank F (Change.tail (front a H T) {i}) by omega).trans
      (Submodule.finrank_mono (in_short (g.tail_fit _))))
  rw [card_sdiff_of_subset sub,g.z.size,original,card_image_of_injective _ Subtype.val_injective] at k
  simp [clusters] at k
  omega

theorem start10 : Change.LowerStep (Change.start (front a H T)) (echoes b H T) ∅ 10 := by
  apply g.z.toSevenCase.begin_step (by rw [compl_compl]) g.toLocal g.cb
  intro W lt
  have := (original_size W (single g)).2
  have := le_card_sdiff (original a H T W) T
  have := g.z.size
  omega

end LastList
end

-- ElevenOff
/-! The last list has at most one unused position at full charge, at most four one below it. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

def test : Test := ⟨31,6,16,1,fun _ _ => 0,fun q r =>
  decide (q ≤ 29 ∧ 15 ≤ r ∨ q ≤ 26 ∧ 14 ≤ r)⟩

variable (g : Whole a b c u P T H)
include g

theorem cost_left (e : Change (front a H T)) (D W : Finset T) (p : W ⊆ Dᶜ) :
    let L := Change.tail (front a H T) W
    let C := away (e.back ((readAt T).comp c)) Wᶜ
    16 + e.spent ((readAt T).comp c) D + W.card ≤ T.card + finrank F C ∧
    height L + width C ≤ 4 ∧ finrank F C ≤ width C * 4 := by
  let B := e.back ((readAt T).comp c)
  have d : finrank F (away B D) + D.card = 16 + e.spent ((readAt T).comp c) D := away_rank e D
  have dis : D ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (p z) m
  have le := grow_off B dis
  have size := card_le_univ W
  rw [Fintype.card_coe] at size
  rw [card_compl,Fintype.card_coe] at le
  refine ⟨?_,?_,(rectangle _).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)⟩
  · unfold B at *
    omega
  exact behind g.eq (g.tail_fit W) (fit_back e W) (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)

theorem squeeze (e : Change (front a H T)) (D : Finset T) (δ : ℕ)
    (pay : T.card ≤ 16 + e.spent ((readAt T).comp c) D + δ) :
    let W := Dᶜ
    let L := Change.tail (front a H T) W
    (Change.readRank (front a H T) W + height L ≤ 4 + δ) ∧
    finrank F L ≤ 2 * height L ∧ (T \ original a H T W).card ≤ D.card := by
  have loss : ∀ W ⊆ Dᶜ, W.card = δ + 1 → height (Change.tail (front a H T) W) < height H := by
    intro W sub len
    obtain ⟨h,u,l⟩ := cost_left g e D W sub
    rw [g.tall]
    omega
  have lo := Change.compressed _ _ _ loss
  rw [g.tall] at lo
  have w := (width_mono (Change.tail_le (front a H T) Dᶜ)).trans g.width.le
  refine ⟨lo,(rectangle _).trans (Nat.mul_le_mul_right _ w),?_⟩
  have big := (original_size Dᶜ (single g)).1
  have sub : original a H T Dᶜ ⊆ T := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  rw [card_compl,Fintype.card_coe] at big
  rw [card_sdiff_of_subset sub]
  omega

theorem off_four (e : Change (front a H T)) (D : Finset T)
    (pay : 14 ≤ e.spent ((readAt T).comp c) D) : 27 ≤ D.card := by
  have size := g.z.size
  have tail := Change.tail_size (front a H T) Dᶜ
  have dim := g.dimH
  obtain ⟨l,k,_⟩ := squeeze g e D 1 (by omega)
  obtain ⟨q,w,_⟩ := cost_left g e D Dᶜ (Subset.refl _)
  have fit := fit_back (c:=c) e Dᶜ
  have low := g.z.cycle.cycle.four fit (.inl (by omega))
  have s := card_compl D
  rw [Fintype.card_coe] at s
  have b := (Gate.fresh (single g) Dᶜ).count g.act
  have v : Change.readRank (front a H T) Dᶜ ≤ 3 := by omega
  have := Nat.pow_le_pow_right (by decide : 0 < 2) v
  have le := card_union_le Tᶜ (original a H T Dᶜ)
  rw [card_compl] at le
  have := (original_size Dᶜ (single g)).2
  have := g.n
  omega

theorem run : Run test (front a H T) ((readAt T).comp c) (echoes b H T) := by
  have size := g.z.size
  apply g.run g.cost size (by rw [g.cb];rfl) (by rw [g.cc];decide)
    (by rw [g.cc,g.tall,size];decide) (fun _ _ => Nat.zero_le _)
  intro e D r pay _ out
  change decide (D.card ≤ 29 ∧ 15 ≤ r ∨ D.card ≤ 26 ∧ 14 ≤ r) = true at out
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩
  · have dim := g.dimH
    have tail := Change.tail_size (front a H T) Dᶜ
    obtain ⟨u,k,_⟩ := squeeze g e D 0 (by omega)
    have v : Change.readRank (front a H T) Dᶜ ≤ 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) v
    have b := (Gate.fresh (single g) Dᶜ).count g.act
    rw [card_compl,Fintype.card_coe] at b
    omega
  have := off_four g e D (by omega)
  omega

end LastList
end

-- ElevenFinish
/-! Only two small ranges of the first two gains need a stronger count. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
open Change

def price (d v : ℕ) : ℕ :=
  let r := (d.log2 + 1) + (v.log2 + 1)
  if 12 ≤ d ∧ d ≤ 14 ∧ v = 7 then max r 8
  else if 14 ≤ d ∧ d ≤ 15 ∧ v = 8 then max r 9
  else r

def finish (d v : ℕ) : Bool :=
  test.late (fun _ _ _ _ _ => false) 4 (d+v) (price d v) v (d.log2+1)
    ((v+1)/2) (required 4 d v 0)

set_option maxHeartbeats 4500000 in
theorem solved : ∀ d v : Fin 32, 10 ≤ d.val → d.val ≤ 2*v.val → d.val+v.val ≤ 31 →
    finish d.val v.val = true := by decide +kernel

theorem endgame (run : Run test h c D) (e : Change h) (s : Finset I) (d v : ℕ)
    (a : 10 ≤ d) (b : d ≤ 2*v) (size : s.card = d+v)
    (count : finrank F (e.inside D s) + 4 = finrank F D)
    (pay : price d v ≤ e.spent c s) (prev : History e D c s v (d.log2+1))
    (need : Need e D s (required 4 d v 0)) (req : LowerStep e D s ((v+1)/2))
    (re : Reached e D s) : False := by
  have hi := card_le_univ s
  rw [run.len,size] at hi
  change d+v ≤ 31 at hi
  have r := solved ⟨d,by omega⟩ ⟨v,by omega⟩ a b hi
  exact run.late_walk (stop := fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ _ _ _ _ _ => Bool.false_ne_true) 4 e s _ _ _ _ _
    count pay prev need req re (by rw [size];exact r)

end LastList
end

-- ElevenUnion
/-! Two rank-three lists spanning at most four dimensions share a plane. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
open Change

variable {p q r : Finset I}

omit [Fintype I] in
theorem small_union (l : Fresh h (p ∪ q)) (act : Active h)
    (a : readRank h p = 3) (b : readRank h q = 3) (c : readRank h (p ∪ q) ≤ 4) :
    (p ∪ q).card ≤ 11 := by
  let M := marks h p
  let N := marks h q
  obtain ⟨inst,_⟩ := binary_size (Geo.D H)
  let L (R : Submodule F (Geo.D H)) := (pts (Geo.D H)).filter (fun x => x ∈ R)
  have sub : (p ∪ q).image (mark h) ⊆ L M ∪ L N := by
    intro x mx
    obtain ⟨i,mi,rfl⟩ := mem_image.mp mx
    have ne : mark h i ≠ 0 := by
      obtain ⟨u,n⟩ := act i
      exact fun e => n (DFunLike.congr_fun e u)
    apply mem_union.mpr
    rcases mem_union.mp mi with m|m
    · exact .inl (mem_filter.mpr ⟨mem_pts.mpr ne,marked m⟩)
    exact .inr (mem_filter.mpr ⟨mem_pts.mpr ne,marked m⟩)
  have ci := card_le_card sub
  rw [card_image_of_injOn (by
    intro i mi j mj e
    exact l mi mj (fun y => DFunLike.congr_fun e y))] at ci
  have me : L M ∩ L N = L (M ⊓ N) := by ext; simp [L]; tauto
  have h1 : finrank F M = 3 := (marks_rank h p).trans a
  have h2 : finrank F N = 3 := (marks_rank h q).trans b
  have h3 : finrank F ↥(M ⊔ N) ≤ 4 := by rw [← marks_union,marks_rank];exact c
  have cap := Submodule.finrank_sup_add_finrank_inf_eq M N
  have count (R) : (L R).card + 1 = 2 ^ finrank F R := card_in R
  have v := card_union_add_card_inter (L M) (L N)
  rw [me] at v
  have o := count M
  have n := count N
  rw [h1] at o
  rw [h2] at n
  have w := (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 2 ≤ finrank F ↥(M ⊓ N) by omega)).trans_eq (count (M ⊓ N)).symm
  omega

end LastList
end

-- ElevenTypes
/-! Partition the union of the first two supports into the three nonzero column types. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
open Change

variable {e : Change h} {s p q r : Finset I} {d v : I → F}
variable {m : ℕ}

structure Types (h : H →ₗ[F] (I → F)) (e : Change h) (D : Submodule F (I → F))
    (s : Finset I) (m : ℕ) (p q r : Finset I) : Prop where
  all : s = ∅ ∪ (p ∪ q ∪ r)
  ab : Disjoint p q
  ac : Disjoint p r
  bc : Disjoint q r
  pq : m ≤ p.card + q.card
  qr : m ≤ q.card + r.card
  rp : m ≤ r.card + p.card
  x : ∃ x ∈ D, hit ∅ (e.f x) = p ∪ q
  y : ∃ y ∈ D, hit ∅ (e.f y) = q ∪ r
  z : ∃ z ∈ D, hit ∅ (e.f z) = p ∪ r

theorem types (md : d ∈ D) (mv : v ∈ D) (low : LowerStep e D ∅ m)
    (l : (hit ∅ (e.f d)).card = m) (pos : 0 < (hit (∅ ∪ hit ∅ (e.f d)) (e.f v)).card) :
    ∃ p q u, Types h e D ((∅ ∪ hit ∅ (e.f d)) ∪ hit (∅ ∪ hit ∅ (e.f d)) (e.f v))
      m p q u ∧ p.card + q.card = m ∧ u = hit (∅ ∪ hit ∅ (e.f d)) (e.f v) := by
  let S := hit ∅ (e.f d)
  let T := hit ∅ (e.f v)
  let U := hit (∅ ∪ S) (e.f v)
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
  have u : hit ∅ (e.f (d+v)) = p ∪ U := by
    rw [su]
    ext i
    simp only [p,S,T,mem_union,mem_sdiff,has,map_add,Pi.add_apply]
    rcases binary_scalar (e.f d i) with h|h <;> rcases binary_scalar (e.f v i) with g|g <;>
      simp [h,g,twice]
  have large {d} {p : Finset I} (md : d ∈ D) (val : hit ∅ (e.f d) = p ∪ U)
      (ds : Disjoint p U) : m ≤ p.card + U.card := by
    have len : (hit ∅ (e.f d)).card = p.card + U.card := by rw [val,card_union_of_disjoint ds]
    change 0 < U.card at pos
    exact (low _ (Fix.refl _ _) _ md (grows.mp (by omega))).trans_eq len
  have eq : p.card + q.card = m := (card_union_of_disjoint a).symm.trans
    ((congrArg card x.symm).trans l)
  refine ⟨p,q,U,⟨?_,a,b,c,eq.ge,large mv y c,
    (large (D.add_mem md mv) u b).trans_eq (Nat.add_comm _ _),
    ⟨d,md,x⟩,⟨v,mv,y⟩,⟨_,D.add_mem md mv,u⟩⟩,eq,rfl⟩
  change ∅ ∪ S ∪ U = _
  rw [← x,union_assoc]

end LastList
end

-- ElevenPrice
/-! Each order charges the rank on one pair and the rank on its complement. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
open Change

variable {e : Change h} {s p q r : Finset I} {m : ℕ}

namespace Types
variable (B : Types h e D s m p q r)
include B

theorem rotate : Types h e D s m q r p :=
  ⟨by rw [B.all]; ac_rfl,B.bc,B.ab.symm,B.ac.symm,B.qr,B.rp,B.pq,B.y,
    by rw [union_comm r p]; exact B.z,by rw [union_comm q p]; exact B.x⟩

theorem joined : p ∪ q ∪ r = s := by rw [B.all,empty_union]

theorem price (ort : ∀ z (d : D) y, tri (h z) d.val (b y) = 0) :
    readRank h (p ∪ q) + readRank h r ≤ e.spent b s := by
  obtain ⟨x,mx,sx⟩ := B.x
  obtain ⟨y,my,sy⟩ := B.y
  have er : hit (∅ ∪ (p ∪ q)) (e.f y) = r := by
    have un : hit (∅ ∪ (p ∪ q)) (e.f y) = hit ∅ (e.f y) \ (p ∪ q) := by
      ext i; simp only [has,mem_sdiff,mem_union]; tauto
    rw [un,sy]
    ext i
    rw [mem_sdiff,mem_union,mem_union]
    exact ⟨fun h => h.1.resolve_left fun m => h.2 (.inr m),
      fun m => ⟨.inr m,fun k => k.elim (fun i => disjoint_left.mp B.ac i m)
        (fun i => disjoint_left.mp B.bc i m)⟩⟩
  have a := patch ort e mx ∅
  have b' := patch ort e my (∅ ∪ (p ∪ q))
  simp only [sx,er] at a b'
  rw [B.all,← union_assoc]
  omega

theorem sizes (act : Active h) (f : Fresh h s) (ml : 10 ≤ m) :
    p.card < 2 ^ readRank h p ∧ 4 ≤ readRank h (p ∪ q) := by
  rw [← B.joined] at f
  have w := f.sub (show p ∪ q ⊆ p ∪ q ∪ r from subset_union_left)
  have k := w.count act
  rw [card_union_of_disjoint B.ab] at k
  have := B.pq
  exact ⟨(w.sub subset_union_left).count act,(Nat.log2_lt (by decide : 10 ≠ 0)).mpr (by omega)⟩

end Types

end LastList
end

-- ElevenExtra
/-! Seven new positions charge eight in the first two steps. Eight new positions charge nine. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
open Change

variable {e : Change h} {s p q r : Finset I} {m : ℕ}

namespace Types
variable (B : Types h e D s m p q r)
include B

theorem seven (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (f : Fresh h s) (big : 12 ≤ m) (n : r.card = 7) :
    8 ≤ e.spent c s := by
  obtain ⟨x,a⟩ := B.sizes act f (by omega)
  obtain ⟨y,b⟩ := B.rotate.sizes act f (by omega)
  obtain ⟨z,k⟩ := B.rotate.rotate.sizes act f (by omega)
  have u := B.price ort
  have v := B.rotate.price ort
  have w := B.rotate.rotate.price ort
  have := B.rp
  have := B.qr
  have i : 3 ≤ readRank h p := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by omega)
  have j : 3 ≤ readRank h q := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by omega)
  have l : 3 ≤ readRank h r := (Nat.log2_lt (by decide : 5 ≠ 0)).mpr (by omega)
  by_contra! small
  have fr := f.sub (show p ∪ q ⊆ s by rw [← B.joined]; exact subset_union_left)
  have bound := small_union fr act (by omega) (by omega) (by omega)
  rw [card_union_of_disjoint B.ab] at bound
  have := B.pq
  omega

theorem eight (act : Active h) (ort : ∀ z (d : D) y, tri (h z) d.val (c y) = 0)
    (f : Fresh h s) (big : 14 ≤ m) (n : r.card = 8)
    (dim : 6 ≤ readRank h s) : 9 ≤ e.spent c s := by
  obtain ⟨x,a⟩ := B.sizes act f (by omega)
  obtain ⟨y,b⟩ := B.rotate.sizes act f (by omega)
  obtain ⟨z,k⟩ := B.rotate.rotate.sizes act f (by omega)
  have u := B.price ort
  have v := B.rotate.price ort
  have w := B.rotate.rotate.price ort
  have := B.rp
  have := B.qr
  have i : 3 ≤ readRank h p := (Nat.log2_lt (by decide : 6 ≠ 0)).mpr (by omega)
  have j : 3 ≤ readRank h q := (Nat.log2_lt (by decide : 6 ≠ 0)).mpr (by omega)
  have l : 4 ≤ readRank h r := (Nat.log2_lt (by decide : 8 ≠ 0)).mpr (by omega)
  have r0 := rank_union h p q r
  rw [B.joined,union_comm p r] at r0
  by_contra! small
  have fr := f.sub (show p ∪ q ⊆ s by rw [← B.joined]; exact subset_union_left)
  have bound := small_union fr act (by omega) (by omega) (by omega)
  rw [card_union_of_disjoint B.ab] at bound
  have := B.pq
  omega

end Types

end LastList
end

-- ElevenEarned
/-! At size 22 the common kernel cannot contain a plane. Apply both counts to the chosen gains. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

variable (g : Whole a b c u P T H)
include g

open Change

theorem large_rank (A : Finset T) (l : 22 ≤ A.card) : 6 ≤ readRank (front a H T) A := by
  have t := Change.tail_size (front a H T) A
  have d := g.dimH
  have sub : original a H T A ⊆ T := by
    intro i mi
    obtain ⟨j,_,rfl⟩ := mem_image.mp mi
    exact j.property
  by_contra! small
  have u := g.z.plane10 (show T \ original a H T A ⊆ T from sdiff_subset)
    ((show 2 ≤ finrank F (Change.tail (front a H T) A) by omega).trans
      (Submodule.finrank_mono (in_short (g.tail_fit _))))
  rw [card_sdiff_of_subset sub,g.z.size] at u
  have := (original_size A (single g)).1
  omega

omit g
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
    (ff : Run test h c D) (fresh : ∀ W, Fresh h W)
    (bigRank : ∀ W : Finset I, 22 ≤ W.card → 6 ≤ readRank h W)
include ff fresh bigRank

theorem earned (e : Change h) {A V : Finset I} {x y : I → F}
    (mx : x ∈ D) (my : y ∈ D)
    (first : A = ∅ ∪ hit ∅ (e.f x)) (snd : V = hit A (e.f y))
    (lo : LowerStep e (D) ∅ A.card)
    (big : 10 ≤ A.card) (pos : 0 < V.card) :
    A.card.log2+1 ≤ e.spent c A ∧
    price A.card V.card ≤ e.spent c (A ∪ V) := by
  have fx : hit ∅ (e.f x) = A := by simpa using first.symm
  have a := (Nat.log2_lt (show A.card ≠ 0 by omega)).mpr ((fresh A).count ff.act)
  have b' := (Nat.log2_lt pos.ne').mpr ((fresh V).count ff.act)
  have u := patch ff.ort e mx ∅
  have v := patch ff.ort e my A
  simp only [fx,empty_union] at u
  rw [← snd] at v
  refine ⟨by omega,?_⟩
  have q : 0 < (hit (∅ ∪ hit ∅ (e.f x)) (e.f y)).card := by rwa [← first,← snd]
  obtain ⟨p,t,r,B,_,hr⟩ := types mx my lo (by rw [fx]) q
  rw [← first,← snd] at B hr
  have eq : (A ∪ V).card = A.card + V.card := card_union_of_disjoint
    (by rw [snd]; exact hit_disjoint _ _)
  unfold price
  dsimp only
  split
  · rename_i k
    exact max_le (by omega) (B.seven ff.act ff.ort (fresh _) k.1 (by rw [hr,k.2.2]))
  split
  · rename_i k
    exact max_le (by omega) (B.eight ff.act ff.ort (fresh _) k.1
      (by rw [hr,k.2.2]) (bigRank _ (by omega)))
  omega

end LastList
end

-- ElevenEnd
/-! Charge the first two steps in their best order and let the remaining four follow the recurrence. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

namespace LastList

open Change
variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}
    (ff : Run test h c D) (fresh : ∀ W, Fresh h W)
    (bigRank : ∀ W : Finset I, 22 ≤ W.card → 6 ≤ readRank h W)
include ff fresh bigRank

theorem contradiction (start : LowerStep (Change.start h) D ∅ 10) : False := by
  have bot : (Change.start h).inside D ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x m
    exact show x = 0 from funext fun i => (inside_iff.mp m).2 i (notMem_empty _)
  have num : finrank F D = 6 := ff.rk
  obtain ⟨e,l,x,mx,nx,first⟩ := pick (e:=Change.start h) (s:=∅) (D:=D)
    (by rw [bot,finrank_bot,num];decide)
  let A := ∅ ∪ hit ∅ (e.f x)
  have sz : (hit ∅ (e.f x)).card = A.card := by simp [A]
  have big := (start _ l _ mx nx).trans_eq sz
  have a : finrank F (e.inside D A) = 1 := by
    unfold A
    rw [increase mx nx first,l.inside,bot,finrank_bot]
  obtain ⟨j,fj,y,my,ny,second⟩ := pick (e:=e) (s:=A) (D:=D) (by omega)
  let V := hit A (j.f y)
  have eq : A = ∅ ∪ hit ∅ (j.f x) := by rw [fj.all (covered _ _)]
  have lo : LowerStep j D ∅ A.card := by
    rw [← sz]
    exact fun g fix => first g ((fj.smaller (empty_subset _)).trans fix)
  have pos : 0 < V.card := grows.mpr ny
  obtain ⟨p,r⟩ := earned ff fresh bigRank j mx my eq (show V = _ by rfl) lo big pos
  have len : (A ∪ V).card = A.card + V.card := card_union_of_disjoint (hit_disjoint _ _)
  have cnt : finrank F (j.inside D A) = 1 := by rwa [fj.inside]
  have total : finrank F (j.inside D (A ∪ V)) + 4 = finrank F D := by
    unfold V
    rw [increase my ny second,cnt,num]
  have u := (Change.residual mx first) _ fj _ my ny
  rw [sz] at u
  change (A.card + 1)/2 ≤ V.card at u
  have need : Need j D A 0 := fun _ _ _ _ _ => Nat.zero_le _
  have ready : Reached (Change.start h) D ∅ := fun i m => (notMem_empty _ m).elim
  have re := (ready.next l mx first).next fj my second
  exact endgame ff j (A ∪ V) A.card V.card big (by omega) len total r
    (fun _ => ⟨A,y,my,second,rfl,rfl,p⟩)
    (need.next (Fix.refl _ _) second (k:=4) (by omega) subset_union_left)
    (Change.residual my second) re

end LastList

theorem ElevenCase.impossible (z : ElevenCase a b c u P T) : False := by
  have g := LastList.setup z
  exact LastList.contradiction (LastList.run g) (Gate.fresh (LastList.single g))
    (LastList.large_rank g) (LastList.start10 g)
end

-- Eleven
/-! No actual ruling plane can use exactly eleven positions, even if a smaller plane exists. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

theorem Ready.no_eleven (r : Ready a b c) (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) : S.card ≠ 11 := by
  intro eq
  obtain ⟨z,n,_⟩ := r.seven hu dp s eq.le
  have t : SevenCase a b c u P Sᶜᶜ := by rwa [compl_compl]
  exact ElevenCase.impossible (T:=Sᶜ) ⟨t,by omega⟩

theorem Ready.twelve_of_eleven (r : Ready a b c) (hu : u ≠ 0)
    (h : Lower (b.comp (ruling u)) 2 11) : Lower (b.comp (ruling u)) 2 12 := by
  intro Q d U f
  let T := univ.filter fun i => ∃ x : Q, b (ruling u x.val) i ≠ 0
  have t : IsSupport ((b.comp (ruling u)).domRestrict Q) T := fun i => by simp [T]
  have le : T ⊆ U := by
    intro i hi
    obtain ⟨x,nx⟩ := (t i).mp hi
    exact by_contra fun m => nx (f x i m)
  have := h Q d T (on_actual t)
  have := r.no_eleven hu d t
  exact le_trans (by omega) (card_le_card le)
end

end Audit43.Binary.Eight.Early.PlaneRise
end
