import BinaryMM.C36Cuts

/-!
# 37. Dimensions on a ten-position support
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- GateSqueeze
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Gate
variable (g : Gate a b c H S)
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
  exact behind g.r.exact (g.tail_fit W) (fit_back e W) (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)

theorem squeeze (e : Change (front a H S)) (D : Finset S) (δ : ℕ)
    (pay : S.card ≤ 16 + e.spent ((readAt S).comp c) D + δ) :
    let W := Dᶜ
    let L := Change.tail (front a H S) W
    (Change.readRank (front a H S) W + height L ≤ 4 + δ) ∧
    finrank F L ≤ 2 * height L ∧ (S \ original a H S W).card ≤ D.card := by
  have loss : ∀ W ⊆ Dᶜ, W.card = δ + 1 → height (Change.tail (front a H S) W) < height H := by
    intro W sub len
    obtain ⟨h,u,l⟩ := g.cost_left e D W sub
    rw [g.tall]
    omega
  have lo := Change.compressed _ _ _ loss
  rw [g.tall] at lo
  have w := (width_mono (Change.tail_le (front a H S) Dᶜ)).trans g.width.le
  refine ⟨lo,(rectangle _).trans (Nat.mul_le_mul_right _ w),?_⟩
  obtain ⟨big,sub,_⟩ := g.side Dᶜ
  rw [card_compl,Fintype.card_coe] at big
  rw [card_sdiff_of_subset sub]
  omega

end Gate

theorem Ready.min_six (r : Ready a b c) (s : T.card = 27 ∨ T.card = 28)
    (d : finrank F (part a T) = 6) (w : width (part a T) = 2)
    (p : ∀ U ⊆ T, 25 ≤ U.card → width (part a U) = 2 → finrank F (away b U) ≤ 2) :
    False := by
  obtain ⟨g,u,_⟩ := r.gate (.inl ⟨by omega,d⟩) w p
  have l := u d
  have z := g.run (t:=z28) g.cost l (by rw [g.cb];rfl)
    (by rw [g.cc];decide) (by rw [g.tall,g.cc,l];decide)
    (fun _ _ => Nat.zero_le _) (by
      intro e D x y _ hi
      change decide (D.card ≤ 18 ∧ 12 ≤ x) = true at hi
      obtain ⟨sm,big⟩ := of_decide_eq_true hi
      obtain ⟨m,n,k⟩ := g.squeeze e D 0 (by omega)
      have q := Change.tail_size (front a (part a T) T) Dᶜ
      have wt := (width_mono (Change.tail_le (front a (part a T) T) Dᶜ)).trans w.le
      have := r.four (g.tail_fit Dᶜ) (.inl wt) (by omega)
      omega)
  exact z.refined (g.start_six l d) check_z28
end

-- GateSeven
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Gate
variable (g : Gate a b c H S)
include g

theorem one (len : S.card = 30) (d : finrank F H = 7) :
    Multiplicity a H S 1 := by
  intro i
  let Q := original a H S {i}
  have sub : S \ Q ⊆ S := sdiff_subset
  obtain ⟨lo,inc,rank⟩ := g.side {i}
  have n : finrank F (part a (S \ Q)) = 6 ∨ 7 ≤ finrank F (part a (S \ Q)) := by
    rw [card_singleton] at rank
    unfold Q
    omega
  have w := g.contained sub
  have cap : 29 ≤ (S \ Q).card := by
    have h := (block_table g.eq g.n).1 _ _ (inside_fit a (S \ Q)) (.inl w.1)
    rcases n with m|m
    · by_contra! small
      have := h.sixth m.ge
      exact g.r.min_six (by omega) m (w.2 (by omega))
        (fun U y => g.secure U (y.trans sub))
    exact h.seventh m
  rw [card_sdiff_of_subset inc] at cap
  have q : Q.card = (Boundary.group (front a H S) i).card := by
    unfold Q original
    rw [card_image_of_injective _ Subtype.val_injective]
    simp [clusters]
  unfold Q at q
  rw [q] at cap
  omega

omit g [Fintype I] in
theorem fresh (m : Multiplicity a H S 1) (W : Finset S) :
    Change.Fresh (front a H S) W := by
  intro i j _ _ same
  apply card_le_one.mp (m i)
  · exact mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩
  exact mem_filter.mpr ⟨mem_univ _,same⟩

theorem six_start (len : S.card = 30) (d : finrank F H = 7)
    (p : ∀ U ⊆ S, 25 ≤ U.card → finrank F ↥((pack H).range ⊓ away b U) ≤ 2) :
    Change.LowerStep (Change.start (front a H S)) (echoes b H S) ∅ 6 := by
  apply no_hit
  intro W sm x mx hx
  let U := S \ original a H S W
  have u : U ⊆ S := sdiff_subset
  have hi := (original_size W (g.one len d)).2
  have lo := p U u (by unfold U;rw [card_sdiff_of_subset (g.side W).2.1];omega)
  have le : away b S ≤ (pack H).range ⊓ away b U :=
    le_inf (packed_off g.eq g.fits) (off_le b u)
  have eq := Submodule.eq_of_le_of_finrank_le le (lo.trans g.cb.ge)
  rw [eq]
  exact ⟨mx,hx⟩

theorem many (m : Multiplicity a H S 1) (e : Change (front a H S)) (D : Finset S)
    (all : finrank F (e.inside (echoes b H S) D) = 6) :
    S.card ≤ D.card + 10 := by
  have inc : e.inside (echoes b H S) D ≤ echoes b H S := fun _ h => (Change.inside_iff.mp h).1
  have eq := Submodule.eq_of_le_of_finrank_le inc (by
    have := g.dim
    have := g.cb
    omega)
  let T := Sᶜ ∪ original a H S D
  have fit : Fits b (intoP (orth H)) T := by
    rintro _ ⟨v,rfl⟩ i mi
    have inside : i ∈ S := of_not_not fun n => mi (mem_union_left _ (mem_compl.mpr n))
    by_contra ne
    let x := ((readAt S).comp (b.comp (pack H))) v
    have k : x ∈ e.inside (echoes b H S) D := by rw [eq];exact LinearMap.mem_range_self _ _
    obtain ⟨j,z,nz⟩ := e.left x ⟨i,inside⟩ ne
    have mj : j ∈ D := of_not_not fun n => nz ((Change.inside_iff.mp k).2 _ n)
    exact mi (mem_union_right _ (mem_image.mpr ⟨⟨i,inside⟩,mem_biUnion.mpr
      ⟨j,mj,mem_filter.mpr ⟨mem_univ _,fun y => (z y).symm⟩⟩,rfl⟩))
  have w := Costing.dims H
  rw [g.width] at w
  have two : finrank F (orth H) = 2 := by omega
  have l := ((block_table g.eq g.n).2.1 _ _ fit (.inr ((intoP_height (orth H)).trans two.le))).eighth
    (by rw [intoP_dim,two])
  have t : T.card ≤ Sᶜ.card + (original a H S D).card := card_union_le _ _
  rw [card_compl] at t
  have := g.n
  have := card_le_univ S
  have := (original_size D m).2
  omega

end Gate
end

-- GateLate
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

def stop30 : Test := ⟨30,6,16,0,fun _ _ => 0,fun q r =>
  decide (q ≤ 28 ∧ 14 ≤ r ∨ q ≤ 22 ∧ 13 ≤ r ∨ q ≤ 19)⟩
def final30 : Test.Guard := fun k _ _ u p => decide (k = 0 ∧ 14 ≤ u ∧ 10 ≤ p)

set_option maxHeartbeats 2800000 in
theorem stop_verified : stop30.late final30 6 0 0 0 0 6 0 = true := by decide +kernel
namespace Gate
variable (g : Gate a b c H S)
include g

theorem stop (len : S.card = 30) (d : finrank F H = 7)
    (e : Change (front a H S)) (D : Finset S) (r : ℕ)
    (pay : r ≤ e.spent ((readAt S).comp c) D)
    (all : finrank F (e.inside (echoes b H S) D) = 6) :
    stop30.exit D.card r ≠ true := by
  intro out
  change decide (D.card ≤ 28 ∧ 14 ≤ r ∨ D.card ≤ 22 ∧ 13 ≤ r ∨ D.card ≤ 19) = true at out
  have f := fresh (g.one len d) Dᶜ
  have n := f.count g.act
  rw [card_compl,Fintype.card_coe,len] at n
  have l := Change.tail_size (front a H S) Dᶜ
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|_
  · obtain ⟨k,u,_⟩ := g.squeeze e D 0 (by omega)
    have h : Change.readRank (front a H S) Dᶜ ≤ 1 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  · obtain ⟨k,u,_⟩ := g.squeeze e D 1 (by omega)
    have h : Change.readRank (front a H S) Dᶜ ≤ 3 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have := g.many (g.one len d) e D all
  omega

end Gate
end

-- GateEnd
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Gate
variable (g : Gate a b c H S)
include g

theorem final_step (len : S.card = 30) (d : finrank F H = 7)
    (run : Run stop30 (front a H S) ((readAt S).comp c) (echoes b H S)) :
    Run.Blocked stop30 (front a H S) ((readAt S).comp c) (echoes b H S) final30 := by
  intro e D k r u p _ _ prev _ out
  obtain ⟨_,large,many⟩ := of_decide_eq_true out
  obtain ⟨A,x,mx,_,size,eq,prior⟩ := prev (by omega)
  let T := Change.hit A (e.f x)
  have t : T.card = u := size
  have y := Change.patch g.ort e mx A
  dsimp only at y
  rw [eq] at y
  change _ + Change.readRank (front a H S) T ≤ e.spent ((readAt S).comp c) D at y
  have w := e.spent_room ((readAt S).comp c) D
  rw [Fintype.card_coe] at w
  have n : 16 ≤ finrank F ((readAt S).comp c).range := run.cnt
  have z := Change.tail_size (front a H S) T
  have q := (rectangle (Change.tail (front a H S) T)).trans (Nat.mul_le_mul_right _
    ((width_mono (Change.tail_le _ _)).trans g.width.le))
  have sub : T ⊆ Aᶜ := fun i mi => mem_compl.mpr (Change.has.mp mi).1
  obtain ⟨left,wt,cn⟩ := g.cost_left e A T sub
  omega

end Gate

theorem Ready.min_seven (r : Ready a b c) (s : T.card = 29 ∨ T.card = 30)
    (d : finrank F (part a T) = 7) (w : width (part a T) = 2)
    (p : ∀ U ⊆ T, 25 ≤ U.card →
      finrank F ↥((pack (part a T)).range ⊓ away b U) ≤ 2) : False := by
  have p' (U : Finset I) (sub : U ⊆ T) (len : 25 ≤ U.card)
      (two : width (part a U) = 2) : finrank F (away b U) ≤ 2 := by
    have eq : orth (part a T) = orth (part a U) :=
      Submodule.eq_of_le_of_finrank_le (orth_anti (part_le a sub))
        (by have := Costing.dims (part a T); have := Costing.dims (part a U); omega)
    have le : away b U ≤ intoP (orth (part a T)) := by
      rw [eq]
      exact packed_off r.exact (inside_fit a U)
    have q := p U sub len
    change finrank F ↥(intoP (orth (part a T)) ⊓ away b U) ≤ 2 at q
    rwa [inf_eq_right.mpr le] at q
  obtain ⟨g,_,u⟩ := r.gate (.inr ⟨by omega,d⟩) w p'
  have l := u d
  have z := g.run (t:=stop30) g.cost l (by rw [g.cb];rfl)
    (by rw [g.cc];decide) (by rw [g.tall,g.cc,l];decide)
    (fun _ _ => Nat.zero_le _) (g.stop l d)
  exact z.late (g.final_step l d z) (g.six_start l d p) stop_verified
end

-- GateThirty
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Ready
variable (r : Ready a b c)
include r

theorem inner (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (d : 5 ≤ finrank F (away a S)) :
    P = orth (away a S) ∧ width (away a S) = 2 := by
  have left : P ≤ orth (away a S) := by
    intro y hy
    apply mem_orth.mpr
    intro x hx
    apply mv_zero hu
    intro z
    rw [r.exact]
    apply sum_eq_zero
    intro i _
    by_cases hi : i ∈ S
    · rw [away_iff.mp hx i hi,zero_mul,zero_mul]
    have q : b (ruling u y) i = 0 := s ⟨y,hy⟩ i hi
    rw [q,mul_zero,zero_mul]
  have := Costing.dims (away a S)
  have := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have ww : width (away a S) + finrank F P ≤ 4 :=
    (Nat.add_le_add_left (Submodule.finrank_mono left) _).trans_eq (Costing.dims _)
  have wt : width (away a S) = 2 := by omega
  have dim := Costing.dims (away a S)
  rw [wt] at dim
  exact ⟨Submodule.eq_of_le_of_finrank_le left (by
    rw [dp];exact Nat.le_of_add_le_add_left (a:=2) dim.le),wt⟩

theorem no_thirty (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (n : Sᶜ.card = 30) (d : finrank F (away a S) = 7) (z : 9 ≤ finrank F (away c S)) :
    False := by
  obtain ⟨q,w⟩ := r.inner hu dp s (by omega)
  have hi := (rectangle (away c S)).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  apply r.min_seven (T:=Sᶜ) (.inr n) (by rwa [part,compl_compl]) (by rwa [part,compl_compl])
  intro U sub len
  rw [part,compl_compl]
  change finrank F ↥(intoP (orth (away a S)) ⊓ away b U) ≤ 2
  rw [← q]
  have cap : intoP P ⊓ away b U ≤ intoP P ⊓ away b Sᶜ := by
    intro x hx
    refine ⟨hx.1,away_iff.mpr ?_⟩
    intro i mi
    by_contra nz
    let J := Sᶜ.filter fun i => b x i ≠ 0
    have j : Joint b P S J := Joint.single hx.1 (by simp [J])
    have ne : J.Nonempty := ⟨i,mem_filter.mpr ⟨mi,nz⟩⟩
    have sm := card_le_card (show J ⊆ Sᶜ \ U from by
      intro i h
      obtain ⟨t,y⟩ := mem_filter.mp h
      exact mem_sdiff.mpr ⟨t,fun m => y (away_iff.mp hx.2 i m)⟩)
    rw [card_sdiff_of_subset sub] at sm
    have bound := card_le_card sub
    obtain ⟨wa,hc,m,l⟩ := j.losses_of r.exact hu s q.le dp ne
    have aa := (block_table r.exact r.n).1 _ _ (off_fit a (S ∪ J)) (.inl wa)
    have cc := (block_table r.exact r.n).2.2 _ _ (off_fit c (S ∪ J)) (.inr hc)
    have a6 := aa.sixth
    have a7 := aa.seventh
    have a8 := aa.eighth
    have c6 := cc.sixth
    have c7 := cc.seventh
    have c8 := cc.eighth
    have p := card_compl (S ∪ J)
    rw [card_union_of_disjoint j.disjoint] at p
    have v := card_compl S
    have := card_pos.mpr ne
    omega
  have ze := zero_messages_of r.exact hu s (by omega)
  unfold part at ze
  rw [ze] at cap
  exact (Submodule.finrank_mono cap).trans_eq
    ((LinearMap.finrank_range_of_inj (ruling_inj hu P)).trans dp)

end Ready
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

-- SevenCase
/-! The seven-dimensional neighbour of a plane on ten or eleven positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

structure SevenCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S : Finset I)
    : Prop extends Ready a b c where
  hu : u ≠ 0
  plane : finrank F P = 2
  kept : Kept b u P S
  estimates : Along a c u P S
  seven : finrank F (away a S) = 7
  large : Sᶜ.card ≤ finrank F (away c S) + 21
  low : 31 ≤ Sᶜ.card
  high : Sᶜ.card ≤ 32

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem inside : P = orth (away a S) ∧ width (away a S) = 2 :=
  z.inner z.hu z.plane z.kept (by rw [z.seven]; decide)

theorem tall : height (away c S) = 3 := by
  have := (rectangle (away c S)).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  have := z.estimates.large_height
  have := z.low
  have := z.large
  omega

theorem zero : finrank F ↥(intoP P ⊓ away b Sᶜ) = 2 := by
  have k := zero_messages_of z.exact z.hu z.kept z.tall.ge
  unfold part at k
  rw [k,LinearMap.finrank_range_of_inj (ruling_inj z.hu P),z.plane]

end SevenCase
end

-- TenGap
/-! Equality splits the relation space, which the ruling partitions exclude. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.no_split (r : Ready a b c) (s : IsSupport (a.domRestrict (part a S)) S)
    (h : height (part a S) = 4) (w : width (part a S) = 2)
    (d : finrank F (part a S) = 4) (sm : S.card ≤ 22)
    (q : relations c S ≤ pieces (project a (part a S) S) (relations c S)) : False := by
  have lo := r.four (inside_fit a S) (.inl w.le) d.ge
  have z := weak_labels r.exact r.act s h q
  obtain ⟨v,hv,L,p,J,l,fit,_,sub⟩ := row_bucket_of_weak r.exact z s h w d
  exact no_part r.exact r.n s h d lo sm q l hv p fit sub

theorem Ready.gap (r : Ready a b c) (s : IsSupport (a.domRestrict (part a S)) S)
    (h : height (part a S) = 4) (w : width (part a S) = 2)
    (d : finrank F (part a S) = 4) (sm : S.card ≤ 22) :
    25 ≤ S.card + finrank F (away b S) ∧
    finrank F (Binary.allowed (front a (part a S) S) (relations c S)) + 17 ≤ S.card := by
  have f : FullFive.Local a b c (part a S) S := ⟨r.exact,r.n,w,s⟩
  have z := (neighbour_caps r.exact f.fits).2
  have y := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have c' := relations_high (c:=c) (T:=S) (by omega)
  have x := f.dim
  have l := Submodule.finrank_mono (echo_allowed f)
  have act := f.act
  let L := relations c S
  obtain ⟨_,_,_,_,_,_,g⟩ := systematic act L
  have m : finrank F L ≠ finrank F (Binary.allowed (front a (part a S) S) L) := by
    intro eq
    have p := exact_split act eq
    have inc : pieces (front a (part a S) S) L ≤ L := Submodule.span_le.mpr fun _ m => m.1
    exact r.no_split s h w d sm ((Submodule.eq_of_le_of_finrank_le (p.trans inc) eq.le).ge.trans p)
  unfold L at g m
  omega
end

-- SevenFew
/-! Two independent messages cannot miss 21 positions together. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem few
    (ts : T ⊆ Sᶜ) (lo : 21 ≤ T.card)
    (inc : away b T ≤ intoP P) : finrank F (away b T) ≤ 3 := by
  have dim := project_balance b (away b T) Sᶜ
  have small := Submodule.finrank_mono (show away b T ⊓ away b Sᶜ ≤ intoP P ⊓ away b Sᶜ from
    inf_le_inf inc le_rfl)
  rw [z.zero] at small
  have long := z.low
  let L := (project b (away b T) Sᶜ).range
  by_contra! bad
  have big : 2 ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L big
  have low : Lower L.subtype 2 (Sᶜ.card - 20) :=
    next_lower (lower_project z.exact z.n z.hu z.plane z.kept z.estimates inc) (by
      intro m l t
      change m ≤ 3 * (m - (Sᶜ.card - 24)) at t
      omega)
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ T
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : Sᶜ.card - 20 ≤ W.card := by
    apply cut
    intro x i hi
    obtain ⟨y,hy⟩ := x.val.property
    change x.val.val i = 0
    rw [← hy]
    exact away_iff.mp y.property i.val (of_not_not fun q => hi
      (mem_filter.mpr ⟨mem_univ _,q⟩))
  have m : W.image Subtype.val ⊆ Sᶜ \ T := by
    intro i h0
    obtain ⟨x,m,rfl⟩ := mem_image.mp h0
    exact mem_sdiff.mpr ⟨x.property,(mem_filter.mp m).2⟩
  have bound := card_le_card m
  rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset ts] at bound
  have := card_le_card ts
  omega

end SevenCase
end

-- SevenCut
/-! A projected word missing 22 positions would leave a four-space on each side. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem packed {H : Space} (sub : H ≤ away a S) (w : width H = 2) :
    (pack H).range = intoP P := by
  have q : P = orth H := by
    refine Submodule.eq_of_le_of_finrank_le (z.estimates.orthogonal.trans (orth_anti sub)) ?_
    have e := Costing.dims H
    rw [w] at e
    rw [z.plane]
    exact Nat.le_of_add_le_add_left (a:=2) e.le
  rw [q]
  rfl

theorem initial (j : Joint b P S J) (ne : J.Nonempty) : Sᶜ.card ≤ J.card + 22 := by
  have lo := z.low
  have := ShortPlane.remaining z.exact z.n z.hu z.plane z.kept z.estimates
    (by omega) z.tall.ge j ne
  rw [card_compl,card_union_of_disjoint j.disjoint] at this
  rw [card_compl]
  omega

end SevenCase

structure SevenCut (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V)
    (S J : Finset I) (x : M) : Prop where
  frame : SevenCase a b c u P S
  member : x ∈ intoP P
  on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0
  len : (Edge.tail S J).card = 22

variable {x : M}

namespace SevenCut
variable (g : SevenCut a b c u P S J x)
include g

theorem joint : Joint b P S J := Joint.single g.member g.on

theorem exact_len : Sᶜ.card = J.card + 22 := by
  have h := g.len
  rw [Edge.tail,card_compl,card_union_of_disjoint g.joint.disjoint] at h
  rw [card_compl]
  omega

theorem both :
    finrank F (part a (Edge.tail S J)) = 4 ∧ finrank F (part c (Edge.tail S J)) = 4 := by
  let z := g.frame
  have n := g.exact_len
  have lo := z.low
  obtain ⟨w,h,l,m⟩ := g.joint.losses_of z.exact z.hu z.kept z.estimates.orthogonal
    z.plane (card_pos.mp (by omega))
  have left := z.toReady.five (off_fit a (S ∪ J)) (.inl w)
  have right := z.cycle.cycle.five (off_fit c (S ∪ J)) (.inr h)
  have t := g.len
  unfold Edge.tail at t ⊢
  rw [part,part,compl_compl]
  have := z.large
  have := z.seven
  omega

end SevenCut
end

-- SevenActual
/-! There is no hidden position in a shortening of dimension four on 22. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem tight (sub : T ⊆ Sᶜ) (s : T.card ≤ 22) (d : 4 ≤ finrank F (part a T)) :
    width (part a T) = 2 ∧ finrank F (away b T) ≤ 3 ∧ 22 ≤ T.card := by
  have f : Fits a (part a T) T := inside_fit a T
  have le := part_le a sub
  rw [show part a Sᶜ = away a S by rw [part,compl_compl]] at le
  have lo := z.toReady.four f (.inl ((width_mono le).trans z.inside.2.le)) d
  have w : width (part a T) = 2 := by
    have := (width_mono le).trans z.inside.2.le
    by_contra bad
    have := z.cycle.cycle.thin f (by omega) d
    omega
  have v := z.few sub lo (into_original z.exact z.plane z.estimates sub w.ge)
  have := z.toReady.edge f w.le d
  exact ⟨w,v,by omega⟩

end SevenCase

variable {x : M}

namespace SevenCut
variable (g : SevenCut a b c u P S J x)
include g

omit g in
theorem sub : Edge.tail S J ⊆ Sᶜ := compl_subset_compl.mpr subset_union_left

theorem narrow : width (part a (Edge.tail S J)) = 2 :=
  (g.frame.tight sub g.len.le g.both.1.ge).1

theorem b_small : finrank F (away b (Edge.tail S J)) ≤ 3 :=
  (g.frame.tight sub g.len.le g.both.1.ge).2.1

theorem actual :
    IsSupport (a.domRestrict (part a (Edge.tail S J))) (Edge.tail S J) := by
  let T := Edge.tail S J
  obtain ⟨R,s,p⟩ := trim (inside_fit a T)
  have l : part a T ≤ part a R :=
    in_short (show Fits a (part a T) R from fun _ m => on_actual s ⟨_,m⟩)
  have v : T.card = 22 := g.len
  have k := g.frame.tight (p.trans sub) ((card_le_card p).trans v.le)
    (g.both.1.ge.trans (Submodule.finrank_mono l))
  have eq : R = T := eq_of_subset_of_card_le p (v.le.trans k.2.2)
  rw [eq] at s
  exact s

end SevenCut
end

-- SevenTall
/-! Two extra opposite pivots are forced at height three. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

variable {x : M}

namespace SevenCut
variable (g : SevenCut a b c u P S J x)
include g

theorem tall : height (part a (Edge.tail S J)) = 4 := by
  let T := Edge.tail S J
  let H := part a T
  let r := g.frame.toReady
  have f : Fits a H T := inside_fit a _
  have w : width H = 2 := g.narrow
  have d : finrank F H = 4 := g.both.1
  have h : 2 ≤ height H := by
    have := (rectangle H).trans (Nat.mul_le_mul_right _ w.le)
    omega
  have t := (neighbour_caps r.exact f).2
  have z : T.card = 22 := g.len
  have bs : finrank F (away b T) ≤ 3 := g.b_small
  have x := r.cycle.cycle.four (off_fit c T) (.inl (by omega))
  have y := r.cycle.neighbours21 (S:=Tᶜ) (H:=away c T)
  have y' (k : 3 ≤ height H) := (y (by omega) (off_fit c T)).2
  rw [card_compl] at x
  simp only [card_compl] at y'
  obtain ⟨k,price,rate⟩ := flipped_rate (H:=H) (by omega) w h
  have pay := actual_cost r.exact price g.actual
  change k + 32 ≤ T.card + (4 * width H + finrank F (away b T)) +
    (4 * height H + finrank F (away c T)) at pay
  have := r.n
  have := rate.2.2.2.2.2.1 d.ge
  have := rate.2.2.2.2.2.2.1 d.ge
  have := (Eighteen.area H).2
  change height H = 4
  unfold H part at d
  omega

theorem local_board : FullFive.Local a b c (part a (Edge.tail S J)) (Edge.tail S J) :=
  ⟨g.frame.toReady.exact,g.frame.toReady.n,g.narrow,g.actual⟩

theorem allowed_eq :
    echoes b (part a (Edge.tail S J)) (Edge.tail S J) =
      Binary.allowed (front a (part a (Edge.tail S J)) (Edge.tail S J)) (relations c (Edge.tail S J)) := by
  have d := g.local_board.dim
  have e := g.frame.toReady.gap g.actual g.tall g.narrow g.both.1 (by rw [g.len])
  have n := g.len
  have u := g.b_small
  exact Submodule.eq_of_le_of_finrank_le (echo_allowed g.local_board) (by omega)

end SevenCut
end

-- SevenLifts
/-! After removing a shortest message of weight nine or ten the distance is at least five. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

variable {x : M}

namespace SevenCut
variable (g : SevenCut a b c u P S J x)
include g

theorem lifts {y : M} (m : y ∈ intoP P) (non : ∃ i ∈ Edge.tail S J, b y i ≠ 0) :
    5 ≤ ((Edge.tail S J).filter fun i => b y i ≠ 0).card := by
  let U := (Edge.tail S J).filter fun i => b y i ≠ 0
  let W := J.filter fun i => b y i ≠ 0
  have ne : U.Nonempty := by
    obtain ⟨i,mi,bi⟩ := non
    exact ⟨i,mem_filter.mpr ⟨mi,bi⟩⟩
  have dis : Disjoint U J := by
    apply disjoint_left.mpr
    intro i mi ni
    exact mem_compl.mp (mem_filter.mp mi).1 (mem_union_right _ ni)
  have t1 (i : I) : i ∈ U ∪ W ↔ i ∉ S ∧ b y i ≠ 0 := by
    by_cases j : i ∈ J
    · simp [W,j,U,Edge.tail,(g.on i).mp j |>.1]
    simp [U,W,Edge.tail,j]
  have t2 (i : I) : i ∈ U ∪ (J \ W) ↔ i ∉ S ∧ b (x+y) i ≠ 0 := by
    by_cases j : i ∈ J
    · obtain ⟨a,b'⟩ := (g.on i).mp j
      rcases binary_scalar (b y i) with e|e <;>
        simp [U,W,Edge.tail,j,a,e,(binary_scalar _).resolve_left b',show (1:F) + 1 = 0 by decide]
    by_cases l : i ∈ S
    · simp [U,W,Edge.tail,j,l]
    have n : b x i = 0 := of_not_not fun q => j ((g.on i).mpr ⟨l,q⟩)
    simp [U,W,Edge.tail,j,l,n]
  have test {y : M} {V : Finset I} (m : y ∈ intoP P) (s : Disjoint U V)
      (t : ∀ i, i ∈ U ∪ V ↔ i ∉ S ∧ b y i ≠ 0) :
      Sᶜ.card ≤ U.card + V.card + 22 := by
    have h := g.frame.initial (Joint.single m t) (ne.mono subset_union_left)
    rwa [card_union_of_disjoint s] at h
  have sub : W ⊆ J := filter_subset _ _
  have k := test m (dis.mono_right sub) t1
  have l := test ((intoP P).add_mem g.member m) (dis.mono_right sdiff_subset) t2
  rw [card_sdiff_of_subset sub] at l
  have := g.exact_len
  have := g.frame.low
  have := card_le_card sub
  change 5 ≤ U.card
  omega

theorem distance (y : Edge.tail S J → F)
    (m : y ∈ Binary.allowed (front a (part a (Edge.tail S J)) (Edge.tail S J)) (relations c (Edge.tail S J)))
    (n : y ≠ 0) (U) (on : onSet U y) : 5 ≤ U.card := by
  rw [← g.allowed_eq] at m
  obtain ⟨w,rfl⟩ := m
  let z := pack (part a (Edge.tail S J)) w
  have p : z ∈ intoP P := by
    rw [← g.frame.packed Edge.Core.sub_alt g.narrow]
    exact LinearMap.mem_range_self _ _
  have h := g.lifts p (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp n
    exact ⟨i.val,i.property,hi⟩)
  apply (h.trans (card_le_card ?_)).trans (card_image_le (f:=Subtype.val))
  intro i hi
  obtain ⟨m,q⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨⟨i,m⟩,of_not_not fun r => q (on _ r),rfl⟩

end SevenCut
end

-- SevenDistance
/-! The seven-space has projected distance at least ten on 31 and eleven on 32. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

variable {x : M}

namespace SevenCut
variable (g : SevenCut a b c u P S J x)
include g

theorem impossible : False := by
  have v := g.b_small
  have w := g.local_board.dim
  have y := g.allowed_eq
  apply g.frame.toReady.forbid g.actual g.len.le g.narrow.le g.both.1 g.tall _ g.distance
  rw [← y]
  omega

end SevenCut

theorem SevenCase.distance (z : SevenCase a b c u P S) {x : M}
    (m : x ∈ intoP P) (on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0) (ne : J.Nonempty) :
    Sᶜ.card ≤ J.card + 21 := by
  have j := Joint.single m on
  have l := z.initial j ne
  by_contra! bad
  apply (SevenCut.mk z m on ?_).impossible
  rw [Edge.tail,card_compl,card_union_of_disjoint j.disjoint]
  rw [card_compl] at l bad
  omega
end

-- SevenEntry
/-! Every remaining plane of size ten or eleven gives one of the two seven-spaces. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.seven (r : Ready a b c) (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (sm : S.card ≤ 11) :
    SevenCase a b c u P S ∧ Sᶜ.card + S.card = 42 ∧ finrank F (away c S) + S.card = 21 := by
  have h := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have g := r.below_eight hu dp s
  have ten := r.plane10 u hu P dp S (on_actual s)
  obtain ⟨few,p,q⟩ := ShortPlane.two_pivots r.exact r.n dp h sm
  have := h.budget
  have seven : finrank F (away a S) = 7 := by omega
  have m : finrank F (away c S) + S.card = 21 := by omega
  have y := h.large_height
  have w : width (away c S) = 4 := by
    have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ y)
    have := (Eighteen.area (away c S)).1
    omega
  have pay (k : ℕ) (v : Cost (away c S) k) : k + 2 ≤ Sᶜ.card := by
    have b := (containing_cost r.exact.cycle.cycle v (off_fit c S)).2
    change k + 16 ≤ Sᶜ.card + 4 * height (away c S) + finrank F (part _ S) at b
    omega
  have low := pay _ (Weak.all_wide wide27 _ (by omega) w y)
  have large (f : 11 ≤ finrank F (away c S)) :=
    pay _ (BroadGrowth.broad30 _ f y)
  have n := r.n
  have t := card_compl S
  have x : Sᶜ.card ≠ 30 := fun eq => r.no_thirty hu dp (on_actual s) eq seven (by omega)
  exact ⟨⟨r,hu,dp,on_actual s,h,seven,by omega,by omega,by omega⟩,by omega,m⟩
end

-- SevenHold
/-! All six message dimensions persist on 22 or more positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

omit z in
theorem among (sub : T ⊆ Sᶜ) : part a T ≤ away a S := by
  have h := part_le a sub
  rwa [show part a Sᶜ = away a S by rw [part,compl_compl]] at h

theorem narrow (sub : T ⊆ Sᶜ) : width (part a T) ≤ 2 :=
  (width_mono (among sub)).trans z.inside.2.le

theorem narrow_eq (sub : T ⊆ Sᶜ) (d : 5 ≤ finrank F (part a T)) :
    width (part a T) = 2 := by
  have := z.narrow sub
  have := (rectangle (part a T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem hold (sub : T ⊆ Sᶜ) (len : 22 ≤ T.card) :
    finrank F ↥(intoP P ⊓ away b T) ≤ 2 := by
  apply le_trans _ z.zero.le
  apply Submodule.finrank_mono
  intro x m
  refine ⟨m.1,away_iff.mpr ?_⟩
  intro i mi
  by_contra nx
  let J := Sᶜ.filter fun i => b x i ≠ 0
  have h := z.distance (J:=J) m.1 (by simp [J]) ⟨i,mem_filter.mpr ⟨mi,nx⟩⟩
  have q := card_le_card (show J ⊆ Sᶜ \ T from by
    intro k mk
    obtain ⟨u,l⟩ := mem_filter.mp mk
    exact mem_sdiff.mpr ⟨u,fun w => l (away_iff.mp m.2 k w)⟩)
  rw [card_sdiff_of_subset sub] at q
  have := card_le_card sub
  omega

theorem small (sub : T ⊆ Sᶜ) (len : 22 ≤ T.card) (w : width (part a T) = 2) :
    finrank F (away b T) ≤ 2 := by
  have le := into_original z.exact z.plane z.estimates sub w.ge
  have k := z.hold sub len
  rwa [inf_eq_right.mpr le] at k

end SevenCase
end

-- SevenFour
/-! Four dimensions of the seven-space require 23 positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem four23 (sub : T ⊆ Sᶜ) (d : 4 ≤ finrank F (part a T)) : 23 ≤ T.card := by
  by_contra! bad
  obtain ⟨U,s,p⟩ := trim (inside_fit a T)
  change IsSupport (a.domRestrict (part a T)) U at s
  have eq : part a T = part a U := le_antisymm
    (in_short (show Fits a (part a T) U from fun _ m => on_actual s ⟨_,m⟩)) (part_le a p)
  rw [eq] at s d
  have size := card_le_card p
  have l := p.trans sub
  let r := z.toReady
  obtain ⟨w,_,u⟩ := z.tight l (by omega) d
  have n := r.n
  have b' := z.small l u w
  have f : Fits a (part a U) U := inside_fit a U
  have h : 2 ≤ height (part a U) := by
    have := (rectangle _).trans (Nat.mul_le_mul_right _ w.le)
    omega
  obtain ⟨k,cost,m⟩ := flipped_rate (H:=part a U) (by omega) w h
  have pay := actual_cost r.exact cost s
  have cw := (neighbour_caps r.exact f).2
  have x := r.cycle.cycle.four (off_fit c U) (.inl (by omega))
  have p1 := m.2.2.2.2.2.1 d
  have p2 := m.2.2.2.2.2.2.1 d
  have hi := (Eighteen.area (part a U)).2
  rw [card_compl] at x
  have high : height (part a U) = 4 := by omega
  have := r.five f (.inl w.le)
  have := r.gap s high w (by omega) (by omega)
  omega

end SevenCase
end

-- SevenTable
/-! The shortened spaces have support bounds 23, 26, 29 and 31. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem five26 (sub : T ⊆ Sᶜ) (d : 5 ≤ finrank F (part a T)) : 26 ≤ T.card :=
  z.five_pin (z.narrow sub) d
    (fun _ p l => z.small (p.trans sub) (by omega))
    (fun _ p l u => (z.small (p.trans sub) (by omega) u).trans (by decide))

theorem six29 (sub : T ⊆ Sᶜ) (d : 6 ≤ finrank F (part a T)) : 29 ≤ T.card := by
  have w := z.narrow_eq sub (by omega)
  have q := (block_table z.exact z.n).1 _ _ (show Fits a (part a T) T from inside_fit a T)
    (.inl w.le)
  have := q.sixth d
  have := q.seventh
  by_contra! sm
  exact z.min_six (by omega) (by omega) w (fun _ p l => z.small (p.trans sub) (by omega))

theorem seven31 (sub : T ⊆ Sᶜ) (d : 7 ≤ finrank F (part a T)) : 31 ≤ T.card := by
  have w := z.narrow_eq sub (by omega)
  have le := among (a:=a) sub
  have := (Submodule.finrank_mono le).trans z.seven.le
  have := z.six29 sub (by omega)
  by_contra! sm
  apply z.min_seven (by omega) (by omega) w
  intro U p l
  rw [z.packed le w]
  exact z.hold (p.trans sub) (by omega)

theorem active31 (n : Sᶜ.card = 31) :
    IsSupport (a.domRestrict (away a S)) Sᶜ := by
  obtain ⟨T,t,p⟩ := trim (off_fit a S)
  have le := in_short (show Fits a (away a S) T from fun _ m => on_actual t ⟨_,m⟩)
  have hi := z.seven31 p (z.seven.ge.trans (Submodule.finrank_mono le))
  have e := eq_of_subset_of_card_le p (n.le.trans hi)
  rwa [e] at t

end SevenCase
end

-- SevenGroups
/-! Multiplicity in the seven-space and every five-dimensional shortening. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open TableProof.Board
namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem groups (f : FullFive.Local a b c H T) (sub : T ⊆ Sᶜ) (W : Finset T) :
    let n := finrank F H
    let w := Change.readRank (front a H T) W
    let m := (original a H T W).card
    (w + 4 ≤ n → 23 + m ≤ T.card) ∧ (w + 5 ≤ n → 26 + m ≤ T.card) ∧
    (w + 6 ≤ n → 29 + m ≤ T.card) ∧ (w + 7 ≤ n → 31 + m ≤ T.card) := by
  let Q := original a H T W
  have l : Q ⊆ T := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have e := card_le_card l
  have p : T \ Q ⊆ Sᶜ := sdiff_subset.trans sub
  have x := z.four23 p
  have y := z.five26 p
  have u := z.six29 p
  have v := z.seven31 p
  rw [card_sdiff_of_subset l] at x y u v
  have d := Change.tail_size (front a H T) W
  have a0 := Submodule.finrank_mono (in_short (f.tail_fit W))
  change finrank F (Change.tail (front a H T) W) ≤ finrank F (part a (T \ Q)) at a0
  dsimp only
  unfold Q at *
  omega

end SevenCase
end

-- SevenFiveData
/-! At a shortening of dimension five on 26 positions, the two height alternatives leave zero slack. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem five_data (sub : T ⊆ Sᶜ) (n : T.card = 26) (d : 5 ≤ finrank F (part a T)) :
    FullFive.Local a b c (part a T) T ∧ finrank F (part a T) = 5 ∧
    finrank F (away b T) = 2 ∧
    ((height (part a T) = 4 ∧ finrank F (away c T) = 0 ∧ Cost (part a T) 20) ∨
    (height (part a T) = 3 ∧ finrank F (away c T) = 2 ∧ Cost (part a T) 18)) := by
  have w := z.narrow_eq sub d
  have ss : IsSupport (a.domRestrict (part a T)) T := by
    obtain ⟨U,t,p⟩ := trim (inside_fit a T)
    have le := in_short (show Fits a (part a T) U from fun _ m => on_actual t ⟨_,m⟩)
    have lo := z.five26 (p.trans sub) (d.trans (Submodule.finrank_mono le))
    have eq := eq_of_subset_of_card_le p (n.le.trans lo)
    rwa [eq] at t
  have f : FullFive.Local a b c (part a T) T := ⟨z.exact,z.n,w,ss⟩
  have six := z.six29 sub
  have two := z.small sub (by omega) w
  have three := (z.near_seven w.le f.fits d).2
  have cw := (neighbour_caps z.exact f.fits).2
  have cap := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := (rectangle _).trans (Nat.mul_le_mul_right _ w.le)
  have := (Eighteen.area (part a T)).2
  obtain ⟨k,price,r⟩ := flipped_rate (H:=part a T) (by omega) w (by omega)
  have pay := actual_cost z.exact price ss
  have kv := r.2.2.2.2.2.2.2.1 d
  have k4 := r.2.2.2.2.2.2.2.2.1 d
  refine ⟨f,by omega,by omega,?_⟩
  by_cases high : 4 ≤ height (part a T)
  · exact .inl ⟨by omega,by omega,weak price (k4 high)⟩
  exact .inr ⟨by omega,by omega,weak price kv⟩

end SevenCase
end

-- SevenBegin
/-! Initial gain from the support cap after replacing whole label groups. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem begin_step {k : ℕ} (sub : T ⊆ Sᶜ) (f : Local a b c H T)
    (cb : finrank F (away b T) = 2)
    (h : ∀ W : Finset T, W.card < k → 22 ≤ (T \ original a H T W).card) :
    Change.LowerStep (Change.start (front a H T)) (echoes b H T) ∅ k := by
  have p := z.packed ((in_short f.fits).trans (among sub)) f.width
  apply Gate.no_hit
  intro W m x hx y
  let U := T \ original a H T W
  have le : away b T ≤ (pack H).range ⊓ away b U :=
    le_inf (packed_off z.exact f.fits) (off_le b sdiff_subset)
  have eq : away b T = (pack H).range ⊓ away b U := by
    apply Submodule.eq_of_le_of_finrank_le le
    rw [cb,p]
    exact z.hold (sdiff_subset.trans sub) (h _ m)
  exact eq.ge (show x ∈ (pack H).range ⊓ away b U from ⟨hx,y⟩)

theorem copies {k : ℕ} (sub : T ⊆ Sᶜ) (f : Local a b c H T)
    (h : T.card ≤ 23+k) (d : 5 ≤ finrank F H) : Multiplicity a H T k := by
  intro i
  have l := (z.groups f sub {i}).1
  have rk := ((readAt ({i} : Finset T)).comp (front a H T)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_singleton] at rk
  change Change.readRank (front a H T) {i} ≤ 1 at rk
  specialize l (by omega)
  rw [original,card_image_of_injective _ Subtype.val_injective] at l
  simp [clusters] at l
  omega

end SevenCase
end

-- SevenNineteen
/-! In the deficient height case the last seven positions leave too many tests. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem last_nineteen (f : Local a b c H T)
    (st : T ⊆ Sᶜ) (len : T.card = 26) 
    (mult : Multiplicity a H T 3) (d : finrank F H = 5)
    (ht : height H = 3) (e : Change (front a H T)) (J : Finset T)
    (sm : J.card ≤ 19) (pay : 12 ≤ e.spent ((readAt T).comp c) J) : False := by
  have w := z.narrow st
  let h := front a H T
  let L := Change.tail h Jᶜ
  let U := T \ original a H T Jᶜ
  have l := Change.compressed h Jᶜ 0 (f.drop_single mult w len ht e J pay)
  have x := Change.tail_size h Jᶜ
  have wl := (width_mono (Change.tail_le h Jᶜ)).trans f.width.le
  have zl := (rectangle L).trans (Nat.mul_le_mul_right _ wl)
  change Change.readRank h Jᶜ + height L ≤ height H + 0 at l
  change Change.readRank h Jᶜ + finrank F L = finrank F H at x
  have bound : 4 ≤ finrank F L := by omega
  have i : L ≤ part a U := in_short (f.tail_fit _)
  have size := z.four23 (show U ⊆ Sᶜ from sdiff_subset.trans st)
    (bound.trans (Submodule.finrank_mono i))
  have sub : original a H T Jᶜ ⊆ T := by
    intro j m
    obtain ⟨k,_,rfl⟩ := mem_image.mp m
    exact k.property
  have large := (original_size Jᶜ mult).1
  rw [card_compl,Fintype.card_coe] at large
  unfold U at size
  rw [card_sdiff_of_subset sub] at size
  omega

end SevenCase
end

-- SevenFive
/-! A five-space in either seven-space actually needs at least 27 positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace SevenCase
variable (z : SevenCase a b c u P S)
include z

theorem five27 (sub : T ⊆ Sᶜ) (d : 5 ≤ finrank F (part a T)) : 27 ≤ T.card := by
  have v := z.five26 sub d
  by_contra! short
  have len : T.card = 26 := by omega
  obtain ⟨f,dh,l,h⟩ := z.five_data sub len d
  have mult := z.copies (k:=3) sub f (by omega) d
  have first := z.begin_step (k:=2) sub f l (by
    intro W lt
    have := (original_size W mult).2
    have := le_card_sdiff (original a (part a T) T W) T
    omega)
  rcases h with ⟨ht,r,p⟩|⟨ht,r,p⟩
  · have run := f.run (t:=Local.high26) p len (by change _ + 6 = 8; omega)
      (by change _ + 16 ≤ 16; omega) (by change _ ≤ 20+6+16+0; omega)
      (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ v => Bool.false_ne_true v)
    exact run.refined first Local.check_high
  have run := f.run (t:=Local.low26) p len (by change _ + 6 = 8; omega)
    (by change _ + 14 ≤ 16; omega) (by change _ ≤ 18+6+16+0; omega)
    (fun _ _ => Nat.zero_le _) (by
      intro E S k m _ out
      change decide (S.card ≤ 19 ∧ 12 ≤ k) = true at out
      obtain ⟨small,big⟩ := of_decide_eq_true out
      exact z.last_nineteen f sub len mult dh ht E S small (big.trans m))
  exact run.refined first Local.check_low

end SevenCase
end

-- CheckColumn
/-! Two columns of a width-two space produce a pair of tests for each simple term. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

structure Term (W : Type) where
  a : W → F
  b : W → F
  s : V
  t : V

namespace Term

def left (x : Term W) : W → V := fun w => x.a w • x.s
def right (x : Term W) : W → V := fun w => x.a w • x.t
def check (x : Term W) : (W → V) × (W → V) :=
  (x.left, x.right - fun w => x.b w • x.s)

theorem on_zero (x : Term W) (z : x.left = 0) : x.right = 0 ∨ x.right = x.check.2 := by
  by_cases h : x.s = 0
  · right
    funext i
    simp [check,h]
  left
  funext w
  have n : x.a w • x.s = 0 := congrFun z w
  simp [right,(smul_eq_zero.mp n).resolve_right h]

theorem same (x y : Term W) (p : x.check = y.check) (h : x.left ≠ 0) :
    x.right - y.right ∈ F ∙ x.left := by
  obtain ⟨w,hw⟩ := Function.ne_iff.mp h
  have a : x.a w = 1 := (binary_scalar _).resolve_left (fun e => hw (by simp [left,e]))
  have n : y.a w = 1 := (binary_scalar _).resolve_left (fun e => hw
    ((congrFun (congrArg Prod.fst p) w).trans (by simp [check,left,e])))
  have s : x.s = y.s := by simpa [check,left,a,n] using congrFun (congrArg Prod.fst p) w
  have ns : x.s ≠ 0 := fun e => hw (by simp [left,e])
  have e (v : W) : x.a v = y.a v := by
    have d : x.a v • x.s = y.a v • x.s := by
      simpa only [check,left,← s] using congrFun (congrArg Prod.fst p) v
    exact smul_left_injective F ns d
  have v : x.t - y.t = (x.b w - y.b w) • x.s := by
    have k := congrFun (congrArg Prod.snd p) w
    simp only [check,Pi.sub_apply,right,n,a,one_smul,← s] at k
    rw [sub_smul]
    calc
      _ = (x.t - x.b w • x.s) - (y.t - y.b w • x.s) + (x.b w • x.s - y.b w • x.s) := by abel
      _ = _ := by rw [k,sub_self,zero_add]
  refine Submodule.mem_span_singleton.mpr ⟨x.b w - y.b w,?_⟩
  funext i
  simp only [left,right,Pi.smul_apply,Pi.sub_apply]
  rw [← e i,← smul_sub,v]
  exact smul_comm _ _ _
end Term

end Checks
end

-- CheckImage
/-! Separate the rank of the checks and the rank visible on their kernel. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

variable {Y Z : Type} [AddCommGroup Y] [AddCommGroup Z] [Module F Y] [Module F Z]

theorem pair_rank [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
    (p : X →ₗ[F] Y) (q : X →ₗ[F] Z) :
    finrank F (p.prod q).range = finrank F p.range + finrank F (q.domRestrict p.ker).range := by
  have g := (q.domRestrict p.ker).finrank_range_add_finrank_ker
  rw [LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq p.ker,
    Submodule.map_comap_subtype] at g
  have h := (p.prod q).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod] at h
  have := p.finrank_range_add_finrank_ker
  omega

abbrev A (W : Type) := W → V
abbrev B (W : Type) := A W × A W
abbrev readChecks (t : I → Term W) : (I → F) →ₗ[F] B W :=
  Fintype.linearCombination F fun i => (t i).check
abbrev readLast (t : I → Term W) : (I → F) →ₗ[F] A W :=
  Fintype.linearCombination F fun i => (t i).right

def both (p : X →ₗ[F] Y × Y) : Submodule F Y :=
  let a := (LinearMap.fst F Y Y).comp p
  let b := (LinearMap.snd F Y Y).comp p
  a.range ⊔ (b.domRestrict a.ker).range

theorem both_rank [FiniteDimensional F X] [FiniteDimensional F Y] (p : X →ₗ[F] Y × Y) :
    finrank F (both p) ≤ finrank F p.range := by
  let a := (LinearMap.fst F Y Y).comp p
  let b := (LinearMap.snd F Y Y).comp p
  have h := pair_rank a b
  rw [show a.prod b = p from rfl] at h
  have := Submodule.finrank_sup_add_finrank_inf_eq a.range (b.domRestrict a.ker).range
  rw [h]
  exact Nat.le.intro this

end Checks
end

-- CheckRepresent
/-! Each nonzero pair of tests requires at most one representative. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem on_left_zero (p : X →ₗ[F] B W) {x : Term W}
    (m : x.check ∈ p.range) (e : x.left = 0) : x.right ∈ both p := by
  rcases x.on_zero e with z | z
  · exact z.symm ▸ Submodule.zero_mem _
  rw [z]
  obtain ⟨v,h⟩ := m
  exact Submodule.mem_sup_right (show x.check.2 ∈ _ from
    ⟨⟨v,LinearMap.mem_ker.mpr ((congrArg Prod.fst h).trans e)⟩,congrArg Prod.snd h⟩)

theorem representative (p : X →ₗ[F] B W) (d : p.range) :
    ∃ z : A W, ∀ x : Term W, x.check = d.val → x.right - z ∈ both p := by
  by_cases e : d.val.1 = 0
  · refine ⟨0,fun x h => ?_⟩
    rw [sub_zero]
    exact on_left_zero p (h.symm ▸ d.property) ((congrArg Prod.fst h).trans e)
  by_cases t : ∃ x : Term W, x.check = d.val
  · obtain ⟨y,hy⟩ := t
    refine ⟨y.right,fun x h => ?_⟩
    have l : x.left ∈ both p := by
      obtain ⟨v,hv⟩ := d.property
      exact Submodule.mem_sup_left ⟨v,congrArg Prod.fst (hv.trans h.symm)⟩
    obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp
      (x.same y (h.trans hy.symm) (fun k => e ((congrArg Prod.fst h).symm.trans k)))
    exact hr ▸ (both p).smul_mem r l
  exact ⟨0,fun x h => (t ⟨x,h⟩).elim⟩

theorem in_range (t : I → Term W) (i : I) : (t i).check ∈ (readChecks t).range := by
  refine ⟨Pi.single i 1,?_⟩
  simp [readChecks,Fintype.linearCombination_apply,Pi.single_apply]

end Checks
end

-- CheckCount
/-! A check space of dimension r allows at most 2^r - 1 independent surviving outputs. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem rank_bound [Fintype W] (t : I → Term W) :
    finrank F ((readLast t).domRestrict (readChecks t).ker).range <
      2 ^ finrank F (readChecks t).range := by
  let p := readChecks t
  let q := readLast t
  choose z hz using representative p
  let f : pts p.range → B W × A W := fun d => (d.val.val,z d.val)
  let D := Submodule.span F (Set.range f)
  let j := LinearMap.inr F (B W) (A W)
  let E := (both p).map j
  have mem (i : I) : ((t i).check,(t i).right) ∈ D ⊔ E := by
    let d : p.range := ⟨_,in_range t i⟩
    by_cases n : d = 0
    · have h : (t i).check = 0 := congrArg Subtype.val n
      refine Submodule.mem_sup_right ⟨(t i).right,
        on_left_zero p (in_range t i) (congrArg Prod.fst h),?_⟩
      rw [h]
      rfl
    let k : pts p.range := ⟨d,mem_pts.mpr n⟩
    refine Submodule.mem_sup.mpr ⟨f k,Submodule.subset_span ⟨k,rfl⟩,
      j ((t i).right - z d),⟨_,hz d (t i) rfl,rfl⟩,?_⟩
    change ((t i).check,z d) + (0,(t i).right - z d) = _
    ext <;> simp
  have le : (p.prod q).range ≤ D ⊔ E := by
    rintro _ ⟨x,rfl⟩
    have h := Submodule.sum_mem (D ⊔ E) (t := univ)
      (fun i _ => (D ⊔ E).smul_mem (x i) (mem i))
    convert h using 1
    apply Prod.ext <;> simp [p,q,readChecks,readLast,Fintype.linearCombination_apply,Prod.fst_sum,Prod.snd_sum]
  have size : finrank F D ≤ (pts p.range).card :=
    (finrank_range_le_card f).trans_eq (Fintype.card_coe _)
  have cap : finrank F E ≤ finrank F p.range :=
    (Submodule.finrank_map_le j _).trans (both_rank p)
  have h := Submodule.finrank_mono le
  rw [pair_rank] at h
  have := Submodule.finrank_sup_add_finrank_inf_eq D E
  have m := pts_count (X := p.range)
  change finrank F (q.domRestrict p.ker).range < 2 ^ finrank F p.range
  omega

end Checks
end

-- CheckVisible
/-! Only matrices killing the common image can be invisible to the test. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem visible [Fintype W] [FiniteDimensional F X] (t : I → Term W)
    (g : X →ₗ[F] (I → F)) (m : X →ₗ[F] A W) (inj : Function.Injective g)
    (zero : ∀ x, readChecks t (g x) = 0) (out : ∀ x, readLast t (g x) = m x) :
    finrank F m.range < 2 ^ (Fintype.card I - finrank F X) := by
  let p := readChecks t
  let q := readLast t
  have a : g.range ≤ p.ker := by
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr (zero x)
  have r := Submodule.finrank_mono a
  rw [LinearMap.finrank_range_of_inj inj] at r
  have d := p.finrank_range_add_finrank_ker
  rw [finrank_pi] at d
  have l : m.range ≤ (q.domRestrict p.ker).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨g x,LinearMap.mem_ker.mpr (zero x)⟩,out x⟩
  have e : finrank F p.range ≤ Fintype.card I - finrank F X := by omega
  exact ((Submodule.finrank_mono l).trans_lt (rank_bound t)).trans_le
    (Nat.pow_le_pow_right (by decide) e)

def readOn (U : Submodule F V) (G : Space) : G →ₗ[F] A U :=
  LinearMap.pi fun v : U => evaluate G v.val

theorem invisible (U : Submodule F V) (G : Space) :
    finrank F G + 4 * finrank F U ≤ 16 + finrank F (readOn U G).range := by
  let m := readOn U G
  let K := m.ker.map G.subtype
  have o : U ≤ orth K := by
    intro v hv
    apply mem_orth.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨v,hv⟩
  have h := (rectangle K).trans (Nat.mul_le_mul_left _ (Eighteen.area K).2)
  have r := m.finrank_range_add_finrank_ker
  have a : finrank F K = finrank F m.ker := Submodule.finrank_map_subtype_eq _ _
  have := (Nat.add_le_add_left (Submodule.finrank_mono o) (width K)).trans_eq (dims K)
  change finrank F G + 4 * finrank F U ≤ 16 + finrank F m.range
  omega

end Checks
end

-- CheckCommon
/-! The two column maps overlap on at least dim H - height H dimensions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

structure Pair (H : Space) (U : Submodule F V) where
  v : V
  u : V
  x : U → H
  y : U → H
  kill : ∀ w : U, mv (x w).val v = 0
  hit : ∀ w : U, mv (x w).val u = w.val
  other : ∀ w : U, mv (y w).val v = w.val

theorem common (d : 5 ≤ finrank F H) (w : width H ≤ 2) :
    ∃ U : Submodule F V, finrank F H ≤ height H + finrank F U ∧ Nonempty (Pair H U) := by
  obtain ⟨v,hv⟩ := Costing.active (H := H) (by omega)
  let K := slice H v
  have k : 0 < finrank F K := by
    have := slice_dim H v
    have := (Eighteen.area H).2
    unfold K
    omega
  obtain ⟨u,hu⟩ := Costing.active k
  have z : finrank F (slice K u) = 0 := by
    have a : width K < width H := slice_width hv
    have b := slice_width hu
    have l := rectangle (slice K u)
    rw [show width (slice K u) = 0 by omega,zero_mul] at l
    exact Nat.eq_zero_of_le_zero l
  let R := (evaluate H v).range
  let S := (evaluate K u).range
  let U := R ⊓ S
  have sub : R ⊔ S ≤ images H := by
    apply sup_le
    · rintro _ ⟨x,rfl⟩
      exact annihilates x.property v
    rintro _ ⟨x,rfl⟩
    exact annihilates (slice_le H v x.property) u
  refine ⟨U,?_,?_⟩
  · have up := (Submodule.finrank_mono sub).trans (images_dim H)
    have a : finrank F R + finrank F K = finrank F H := slice_rank H v
    have b : finrank F S + finrank F (slice K u) = finrank F K := slice_rank K u
    have := Submodule.finrank_sup_add_finrank_inf_eq R S
    exact (a.symm.trans (by rw [← b,z,add_zero])).le.trans (this.symm.le.trans (Nat.add_le_add_right up _))
  have first (t : U) : ∃ y : H, mv y.val v = t.val := t.property.1
  have last (t : U) : ∃ x : K, mv x.val u = t.val := t.property.2
  choose y hy using first
  choose x hx using last
  exact ⟨⟨v,u,fun t => ⟨_,slice_le H v (x t).property⟩,y,
    fun t => (mem_slice.mp (x t).property).2,hx,hy⟩⟩

end Checks
end

-- CheckOutput
/-! Read the trace identity on both columns, restricting the middle factor to G. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

variable {U : Submodule F V} {G : Space} {h : H →ₗ[F] (I → F)}
    {g : G →ₗ[F] (I → F)}

def FormulaOn (h : H →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) (g : G →ₗ[F] (I → F)) :=
  ∀ z : H, ∀ x, ∀ y : G, trABC x y.val z.val = tri (h z) (a x) (g y)

theorem on_support (r : Formula H h a b) (m : Fits b G S) :
    FormulaOn ((readAt S).comp h) ((readAt S).comp a) (project b G S) := by
  intro z x y
  rw [r]
  refine Eq.trans ?_ (Finset.sum_subtype S (fun _ => Iff.rfl)
    (fun i => h z i * a x i * b y.val i))
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  simp [m _ y.property i hi]

def col (a : M →ₗ[F] (I → F)) (v : V) (i : I) : V := fun k => a (ruling (unit k) v) i

theorem output (r : FormulaOn h a g) (z : H) (y : G) (v : V) :
    ∑ i, g y i • h z i • col a v i = mv y.val (mv z.val v) := by
  ext k
  have eq := r z (ruling (unit k) v) y
  rw [trace_cycle,trace_cycle,trace_ruling] at eq
  have a1 (j : Fin 4) : rowAction (unit k) y.val j = y.val k j := by
    simp [rowAction,unit]
  simp only [a1,tri] at eq
  change _ = ∑ j, y.val k j * mv z.val v j
  simp_rw [mul_comm (y.val k _)]
  rw [eq]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,col]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def columns (p : Pair H U) (h : H →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) (i : I) : Term U :=
  ⟨fun t => h (p.x t) i,fun t => h (p.y t) i,col a p.v i,col a p.u i⟩

end Checks
end

-- CheckBound
/-! Bound the visible dimension in terms of the redundancy on any supported set. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

variable {U : Submodule F V} {G : Space} {h : H →ₗ[F] (I → F)}
    {g : G →ₗ[F] (I → F)}

theorem pair_bound (p : Pair H U) (r : FormulaOn h a g) (i : Function.Injective g) :
    finrank F (readOn U G).range < 2 ^ (Fintype.card I - finrank F G) := by
  apply visible (columns p h a) g _ i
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

theorem redundancy (d : 5 ≤ finrank F H) (w : width H ≤ 2) (r : FormulaOn h a g)
    (i : Function.Injective g) :
    finrank F G + 4 * finrank F H <
      16 + 4 * height H + 2 ^ (Fintype.card I - finrank F G) := by
  obtain ⟨U,low,⟨p⟩⟩ := common d w
  have l := pair_bound p r i
  have := invisible U G
  omega

end Checks
end

-- CheckNarrow
/-! Most supported matrices kill one fixed plane. This controls their original support as well. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem narrow {G : Space} {h : H →ₗ[F] (I → F)}
    (d : 6 ≤ finrank F H) (w : width H ≤ 2) (r : Formula H h a b)
    (i : Function.Injective b) (m : Fits b G S) :
    ∃ K : Space, K ≤ G ∧ width K ≤ 2 ∧
      finrank F G < 2 ^ (S.card - finrank F G) + finrank F K := by
  obtain ⟨U,low,⟨p⟩⟩ := common (H := H) (by omega) w
  have inj : Function.Injective (project b G S) := by
    intro x y e
    apply Subtype.ext
    apply i
    funext j
    by_cases t : j ∈ S
    · exact congrFun e ⟨j,t⟩
    rw [m _ x.property _ t,m _ y.property _ t]
  have l := pair_bound p (on_support r m) inj
  rw [Fintype.card_coe] at l
  let f := readOn U G
  let K := f.ker.map G.subtype
  have o : U ≤ orth K := by
    intro v hv
    apply mem_orth.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨v,hv⟩
  refine ⟨K,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · have h := (Nat.add_le_add_left (Submodule.finrank_mono o) (width K)).trans_eq (dims K)
    have := (Eighteen.area H).2
    omega
  unfold K
  rw [Submodule.finrank_map_subtype_eq]
  exact f.finrank_range_add_finrank_ker.symm.trans_lt (Nat.add_lt_add_right l _)

end Checks
end

-- CheckTail
/-! In changed coordinates count the remaining positions. On returning, use the 32-position bound. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

namespace Checks
variable {W : Type}

theorem tail (f : Local a b c H S) (d : 6 ≤ finrank F H)
    (zero : finrank F (away c S) = 0) (e : Change (front a H S)) (D : Finset S) (δ : ℕ)
    (pay : S.card ≤ 16 + e.spent ((readAt S).comp c) D + δ) :
    Dᶜ.card < δ + 2^δ + 8 ∧
    (δ + 2^δ + 7 ≤ Dᶜ.card → (S \ original a H S Dᶜ).card ≤ 10) := by
  let B := e.back ((readAt S).comp c)
  let G := away B D
  have i : Function.Injective B := by
    have k : ((readAt S).comp c).ker = ⊥ := Submodule.finrank_eq_zero.mp zero
    exact e.g.injective.comp (LinearMap.ker_eq_bot.mp k)
  have r : Formula H (front a H S) (e.f.toLinearMap.comp ((readAt S).comp b)) B :=
    fun z x y => (f.form z x y).trans (e.keep z (readAt S (b x)) (readAt S (c y))).symm
  have sz : finrank F G + D.card = 16 + e.spent ((readAt S).comp c) D := away_rank e D
  have lo : Dᶜ.card ≤ finrank F G + δ := by
    rw [card_compl,Fintype.card_coe]
    omega
  have off : Fits B G Dᶜ := fun _ m i ni => away_iff.mp m i (by simpa using ni)
  obtain ⟨K,le,w,dim⟩ := narrow d f.width.le r i off
  have h : finrank F K ≤ 8 :=
    (rectangle _).trans (Nat.mul_le_mul w (Eighteen.area _).2)
  have j : 2 ^ (Dᶜ.card - finrank F G) ≤ 2 ^ δ := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨by omega,fun big => ?_⟩
  have fit : Fits c K (S \ original a H S Dᶜ)ᶜ := by
    have q := fit_back (c:=c) e Dᶜ
    have eq : (Dᶜ)ᶜ = D := compl_compl D
    rw [eq] at q
    intro x hx i hi
    apply q x (le hx)
    simpa using hi
  have := ((block_table f.eq f.n).2.2 _ _ fit (.inl w)).eighth (by omega)
  rw [card_compl] at this
  have := f.n
  omega

end Checks
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Boundary ShortFour FullThirtyThree

-- TenLists
/-! Two lists opposite a set of active positions in the seven-dimensional neighbour. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

structure TenCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (T : Finset I)
    : Prop extends SevenCase a b c u P Tᶜ where
  size : T.card = 32

namespace TenCase
variable (z : TenCase a b c u P T)
include z

theorem narrow (st : S ⊆ T) : width (part a S) ≤ 2 := by
  have := z.estimates.small_width
  have := z.plane
  exact (width_mono (part_le a st)).trans (show width (away a Tᶜ) ≤ 2 by omega)

theorem confined (st : S ⊆ T) (w : 2 ≤ width (part a S)) : away b S ≤ intoP P :=
  into_original z.exact z.plane z.estimates (by rwa [compl_compl]) w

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

theorem pair (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S) :
    24 ≤ S.card + finrank F (away b S) + finrank F (away c S) := by
  have := z.pair' st s
  have le := Submodule.finrank_mono (inf_le_right (a:=intoP P) (b:=away b S))
  omega

theorem projected_kernel (inc : H ≤ intoP P) :
    finrank F (H ⊓ away b T : Space) ≤ 2 := by
  have k := z.toSevenCase.zero
  rw [compl_compl] at k
  exact (Submodule.finrank_mono (inf_le_inf inc (le_refl (away b T)))).trans k.le

omit z in
theorem from_messages {d : ℕ}
    (p : ∀ {x : M} {J : Finset I}, x ∈ H → (∀ i, i ∈ J ↔ i ∈ T ∧ b x i ≠ 0) →
    J.Nonempty → d ≤ J.card) :
    Lower (project b H T).range.subtype 1 d := by
  intro U d W f
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show U ≠ ⊥ from fun z => by rw [z,finrank_bot] at d; omega)
  obtain ⟨y,hy⟩ := x.property
  let J := univ.filter fun i => i ∈ T ∧ b y.val i ≠ 0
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
  exact (p y.property (fun i => by simp [J]) ne).trans ((card_le_card sub).trans card_image_le)

theorem eleven {x : M} (m : x ∈ intoP P)
    (on : ∀ i, i ∈ J ↔ i ∈ T ∧ b x i ≠ 0) (ne : J.Nonempty) : 11 ≤ J.card := by
  have k := z.toSevenCase.distance m (J:=J) (fun i => by simpa using on i) ne
  rw [compl_compl,z.size] at k
  omega

theorem minimum (inc : H ≤ intoP P) :
    Lower (project b H T).range.subtype 1 11 :=
  from_messages (fun m => z.eleven (inc m))

end TenCase
end

-- TenShort
/-! Missing messages have distance eleven in the 32 remaining positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
include z

theorem cost {d l : ℕ} (st : S ⊆ T) (inc : H ≤ intoP P) (sub : H ≤ away b S)
    (low : Lower (project b H T).range.subtype d l) (big : 2+d ≤ finrank F H) :
    S.card + l ≤ 32 := by
  have dim := project_balance b H T
  have zero := z.projected_kernel inc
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

theorem general (st : S ⊆ T) (inc : H ≤ intoP P) (sub : H ≤ away b S) :
    (3 ≤ finrank F H → S.card ≤ 21) ∧
    (4 ≤ finrank F H → S.card ≤ 15) ∧
    (5 ≤ finrank F H → S.card ≤ 12) ∧
    (6 ≤ finrank F H → S.card ≤ 10) ∧
    (7 ≤ finrank F H → S.card ≤ 9) := by
  let L := (project b H T).range
  have one := z.minimum inc
  have two : Lower L.subtype 2 17 := next_lower one (by intro m a b; change m ≤ 3*(m-11) at b; omega)
  have three : Lower L.subtype 3 20 := next_lower two (by intro m a b; change m ≤ 7*(m-17) at b; omega)
  have four : Lower L.subtype 4 22 := next_lower three (by intro m a b; change m ≤ 15*(m-20) at b; omega)
  have five : Lower L.subtype 5 23 := next_lower four (by intro m a b; change m ≤ 31*(m-22) at b; omega)
  exact ⟨fun y => by have := z.cost st inc sub one y; omega,
    fun y => by have := z.cost st inc sub two y; omega,
    fun y => by have := z.cost st inc sub three y; omega,
    fun y => by have := z.cost st inc sub four y; omega,
    fun y => by have := z.cost st inc sub five y; omega⟩

theorem caps (st : S ⊆ T) (w : 2 ≤ width (part a S)) :
    (3 ≤ finrank F (away b S) → S.card ≤ 21) ∧
    (4 ≤ finrank F (away b S) → S.card ≤ 15) ∧
    (5 ≤ finrank F (away b S) → S.card ≤ 12) ∧
    (6 ≤ finrank F (away b S) → S.card ≤ 10) ∧
    (7 ≤ finrank F (away b S) → S.card ≤ 9) :=
  z.general st (z.confined st w) le_rfl

end TenCase
end

-- TenTwelve
/-! A message avoiding a width-two set leaves at most twenty positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
include z

theorem joint_cap (j : Joint b P Tᶜ J) (d : J.card = 11) :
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
  have := (z.caps st bad).2.1 cap
  omega

theorem high_distance (st : S ⊆ T) (w : 2 ≤ width (part a S)) :
    Lower (project b (away b S) T).range.subtype 1 12 := by
  apply from_messages
  intro x J m on ne
  have k := z.eleven (z.confined st w m) on ne
  by_contra! bad
  have j : Joint b P Tᶜ J := Joint.single (z.confined st w m) (fun i => by simpa using on i)
  have sub : S ⊆ (Tᶜ ∪ J)ᶜ := by
    intro i h
    simp only [mem_compl,mem_union,on,st h,away_iff.mp m i h]
    simp
  have := w.trans (width_mono (part_le a sub))
  have := (z.joint_cap j (by omega)).2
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
  have two : Lower L.subtype 2 18 := next_lower one (by intro m a b; change m ≤ 3*(m-12) at b; omega)
  have three : Lower L.subtype 3 21 := next_lower two (by intro m a b; change m ≤ 7*(m-18) at b; omega)
  have four : Lower L.subtype 4 23 := next_lower three (by intro m a b; change m ≤ 15*(m-21) at b; omega)
  have five : Lower L.subtype 5 24 := next_lower four (by intro m a b; change m ≤ 31*(m-23) at b; omega)
  have six : Lower L.subtype 6 25 := next_lower five (by intro m a b; change m ≤ 63*(m-24) at b; omega)
  exact ⟨fun y => by have := z.cost st inc le_rfl one y; omega,
    fun y => by have := z.cost st inc le_rfl two y; omega,
    fun y => by have := z.cost st inc le_rfl three y; omega,
    fun y => by have := z.cost st inc le_rfl four y; omega,
    fun y => by have := z.cost st inc le_rfl five y; omega,
    fun y => by have := z.cost st inc le_rfl six y; omega⟩

end TenCase
end

-- TenColumnCap
/-! Two surviving pivots control a short column and a missing message at eighteen or nineteen. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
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

end TenCase
end

-- TenMoment
/-! Each small plane forces four distinct missing messages of weight eleven. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

omit [Fintype I]

namespace TenCase

def marks (T : Finset I) (x : T → F) : Finset I :=
  (univ.filter (fun i : T => x i = 1)).image Subtype.val

theorem marks_mass (x : T → F) : (marks T x).card = mass x := by
  rw [marks,card_image_of_injective _ Subtype.val_injective]
  simp only [mass,TwentyThree.one,sum_boole,Nat.cast_id]

theorem marks_iff {x : T → F} {i : T} : i.val ∈ marks T x ↔ x i ≠ 0 := by
  rw [marks,mem_image]
  constructor
  · rintro ⟨j,m,h⟩
    have : j = i := Subtype.ext h
    rw [← this,(mem_filter.mp m).2]
    exact one_ne_zero
  intro n
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left n⟩,rfl⟩

theorem marks_project (x : H) (i : I) :
    i ∈ marks T (project b H T x) ↔ i ∈ T ∧ b x.val i ≠ 0 := by
  constructor
  · intro h
    obtain ⟨j,m,rfl⟩ := mem_image.mp h
    exact ⟨j.property,marks_iff.mp h⟩
  rintro ⟨m,k⟩
  exact (marks_iff (i:=⟨i,m⟩)).mpr k

theorem marks_ne {x : T → F} (n : x ≠ 0) : (marks T x).Nonempty := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp n
  exact ⟨_,marks_iff.mpr h⟩

theorem marks_add (x y : T → F) :
    (marks T x).card + (marks T y).card + (marks T (x+y)).card =
    2 * (marks T x ∪ marks T y).card := by
  have eq : marks T (x+y) = (marks T x ∪ marks T y) \ (marks T x ∩ marks T y) := by
    ext i
    by_cases h : i ∈ T
    · let j : T := ⟨i,h⟩
      change j.val ∈ _ ↔ j.val ∈ _
      simp only [mem_sdiff,mem_union,mem_inter,marks_iff,Pi.add_apply]
      exact (show ∀ a b : F, a+b ≠ 0 ↔ (a ≠ 0 ∨ b ≠ 0) ∧ ¬(a ≠ 0 ∧ b ≠ 0) by decide) _ _
    have v (u : T → F) : i ∉ marks T u := by
      rintro m
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      exact h j.property
    simp [v]
  rw [eq,card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
  have := card_union_add_card_inter (marks T x) (marks T y)
  have := card_le_card (show marks T x ∩ marks T y ⊆ marks T x ∪ marks T y from
    inter_subset_left.trans subset_union_left)
  omega

variable {L : Submodule F (T → F)} [Fintype L]

def shortList (L : Submodule F (T → F)) [Fintype L] :=
  univ.filter fun x : L => (marks T x.val).card = 11

theorem first_moment (L : Submodule F (T → F)) [Fintype L]
    (zero : ∀ x : L, ∀ i : T, i.val ∈ S → x.val i = 0)
    (low : ∀ x : L, x ≠ 0 → 11 ≤ (marks T x.val).card) (st : S ⊆ T) :
    24 * (2^finrank F L - 1) ≤
      (T.card-S.card) * 2^finrank F L + 2 * (shortList L).card := by
  let W := univ.filter (fun i : T => i.val ∉ S)
  have ub : W.card ≤ T.card - S.card := by
    have m : W.image Subtype.val ⊆ T \ S := by
      intro i h
      obtain ⟨j,k,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨j.property,(mem_filter.mp k).2⟩
    have := card_le_card m
    rwa [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset st] at this
  have per (i : T) :
      2 * (∑ x : L, TwentyThree.one (x.val i)) ≤ 2^finrank F L := by
    let l : L →ₗ[F] F := (LinearMap.proj i).comp L.subtype
    have := RowEnd.card_active univ l
    rw [lin_sum,card_univ,cardF] at this
    change 2 * (∑ x : L, TwentyThree.one (l x)) ≤ _
    simp only [RowEnd.active] at this
    simp only [TwentyThree.one,sum_boole,Nat.cast_id]
    have h : (0 : ℤ) ≤ ((2^finrank F L : ℕ) : ℤ) := by positivity
    split at this <;> omega
  have up := sum_le_sum (s:=W) fun i _ => per i
  rw [← mul_sum,sum_comm,sum_const,smul_eq_mul] at up
  have pay (x : L) :
      12 ≤ (∑ i ∈ W, TwentyThree.one (x.val i)) +
        (if (marks T x.val).card = 11 then 1 else 0) + (if x = 0 then 12 else 0) := by
    have w : (∑ i ∈ W, TwentyThree.one (x.val i)) = (marks T x.val).card := by
      rw [marks_mass]
      exact sum_subset (subset_univ _) (by
        intro i _ n
        have m : i.val ∈ S := of_not_not fun h => n (mem_filter.mpr ⟨mem_univ _,h⟩)
        simp [zero x i m,TwentyThree.one])
    rw [w]
    by_cases hx : x = 0
    · rw [ite_eq_left hx]; omega
    have := low x hx
    split_ifs <;> omega
  have down := sum_le_sum (s:=univ) fun x _ => pay x
  rw [sum_const,smul_eq_mul,card_univ,cardF,sum_add_distrib,sum_add_distrib,sum_boole,
    sum_ite_eq' _ 0,ite_eq_left (mem_univ (0:L))] at down
  have := Nat.mul_le_mul_right (2^finrank F L) ub
  rw [Nat.cast_id] at down
  unfold shortList
  omega

end TenCase
end

-- TenExtend
/-! A plane in a single ruling extends to at most three short triples. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

def sameRow (H : Space) : Space where
  carrier := {y | ∀ t ∈ orth H, mv y t = 0}
  zero_mem' := by intro t _; ext i; simp [mv]
  add_mem' := by
    intro x y a b t h
    have e : mv (x+y) t = mv x t + mv y t := by ext i; simp [mv,add_mul,sum_add_distrib]
    rw [e,a t h,b t h,add_zero]
  smul_mem' := by
    intro r x a t h
    have e : mv (r • x) t = r • mv x t := by ext i; simp [mv,mul_assoc,mul_sum]
    rw [e,a t h,smul_zero]

theorem row_le (H : Space) : H ≤ sameRow H :=
  fun _ m _t h => mem_orth.mp h _ m

theorem row_size (w : width H ≤ 1) : finrank F (sameRow H) ≤ 4 := by
  have m : orth H ≤ orth (sameRow H) := fun _ ht => mem_orth.mpr fun x hx => hx _ ht
  have := Submodule.finrank_mono m
  have := Costing.dims H
  have := Costing.dims (sameRow H)
  have := (rectangle (sameRow H)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem row_same {K : Space} (u : H ≤ K) (w : width K ≤ 1) (d : 2 ≤ finrank F H) :
    K ≤ sameRow H := by
  have c := Costing.dims H
  have e := Costing.dims K
  have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have eq := Submodule.eq_of_le_of_finrank_le (orth_anti u) (by omega)
  intro x h t ht
  exact mem_orth.mp (show t ∈ orth K by rwa [eq]) x h

theorem triple (z : Ready a b c) (w : width H ≤ 1)
    (d : 3 ≤ finrank F H) (f : Fits a H S) : 18 ≤ S.card := by
  obtain ⟨K,m,k⟩ := take_dim H d
  obtain ⟨v,nv,Q,dq,inc⟩ := row_rep K ((width_mono m).trans w) (by omega)
  exact (Advance.triples18 z.exact.cycle.cycle z.n v nv).1 Q (dq.trans k) S
    (fun x => f _ (m (inc x)))

theorem width_one (z : Ready a b c) (w : width H ≤ 1)
    (d : 2 ≤ finrank F H) (f : Fits a H S) : 10 ≤ S.card := by
  obtain ⟨K,m,k⟩ := take_dim H d
  obtain ⟨v,nv,Q,dq,inc⟩ := row_rep K ((width_mono m).trans w) (by omega)
  exact z.cycle.cycle.plane10 v nv Q (dq.trans k) S (fun x => f _ (m (inc x)))

def extraRow (a : M →ₗ[F] (I → F)) (S : Finset I) :=
  (project a (sameRow (part a S)) Sᶜ).range

theorem extra_dim (w : width (part a S) ≤ 1) (d : 2 ≤ finrank F (part a S)) :
    finrank F (extraRow a S) ≤ 2 := by
  have e := project_balance a (sameRow (part a S)) Sᶜ
  rw [show sameRow (part a S) ⊓ away a Sᶜ = part a S from inf_eq_right.mpr (row_le _)] at e
  have := row_size w
  unfold extraRow
  omega

theorem one_more (sub : S ⊆ J) (d : 2 ≤ finrank F (part a S)) (sm : S.card ≤ 12)
    (z : Ready a b c) (h : finrank F (part a J) = 3 ∧ width (part a J) ≤ 1) :
    ∃ p : extraRow a S, p ≠ 0 ∧ ∀ i : ↥Sᶜ, i.val ∉ J → p.val i = 0 := by
  have lt : part a S < part a J := by
    refine lt_of_le_of_ne (part_le a sub) ?_
    intro eq
    rw [← eq] at h
    have := triple z h.2 h.1.ge (inside_fit a S)
    omega
  obtain ⟨x,m,n⟩ := exists_mem_notMem_of_lt lt
  let y : sameRow (part a S) := ⟨x,row_same lt.le h.2 d m⟩
  let p : extraRow a S := ⟨project a _ Sᶜ y,y,rfl⟩
  refine ⟨p,?_,fun i k => inside_fit a J _ m _ k⟩
  intro e
  exact n (away_iff.mpr fun i hi => congrFun (congrArg Subtype.val e) ⟨i,hi⟩)

end TenCase
end

-- TenUnique
/-! Two distinct projected words of weight eleven leave different row extensions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase

theorem shared (z : Ready a b c) {K : Finset I} (i : S ⊆ J) (j : S ⊆ K)
    (d : 2 ≤ finrank F (part a S)) (w : width (part a J) ≤ 1)
    (p : extraRow a S) (n : p ≠ 0)
    (l : ∀ i : ↥Sᶜ, i.val ∉ J → p.val i = 0)
    (r : ∀ i : ↥Sᶜ, i.val ∉ K → p.val i = 0) :
    18 ≤ (J ∩ K).card := by
  obtain ⟨x,hx⟩ := p.property
  have m : x.val ∈ part a (J ∩ K) := by
    apply away_iff.mpr
    intro y h
    have v : y ∈ Sᶜ := mem_compl.mpr fun e => mem_compl.mp h (mem_inter.mpr ⟨i e,j e⟩)
    change project a _ Sᶜ x ⟨y,v⟩ = 0
    rw [hx]
    by_cases a : y ∈ J
    · exact r _ fun k => mem_compl.mp h (mem_inter.mpr ⟨a,k⟩)
    exact l _ a
  have lt : part a S < part a (J ∩ K) := by
    refine lt_of_le_of_ne (part_le a (subset_inter i j)) ?_
    intro eq
    rw [←eq] at m
    apply n
    apply Subtype.ext
    rw [← hx]
    exact funext fun y => away_iff.mp m _ y.property
  have ltD : 3 ≤ finrank F (part a (J ∩ K)) := by
    by_contra! bad
    exact lt.ne (Submodule.eq_of_le_of_finrank_le lt.le (by omega))
  exact triple z ((width_mono (part_le _ inter_subset_left)).trans w) (by omega)
    (inside_fit a (J ∩ K))

variable (z : TenCase a b c u P T)
include z

theorem low_all (inc : H ≤ intoP P) {L : Submodule F (T → F)}
    (sub : L ≤ (project b H T).range) (x : L) (n : x ≠ 0) :
    11 ≤ (marks T x.val).card := by
  have ne := marks_ne (show x.val ≠ 0 from fun e => n (Subtype.ext e))
  obtain ⟨y,hy⟩ := sub x.property
  exact z.eleven (inc y.property) (fun i => by rw [← hy]; exact marks_project y i) ne

theorem unique_cap (st : S ⊆ T) (sm : S.card ≤ 12) (w : width (part a S) ≤ 1)
    (d : 2 ≤ finrank F (part a S)) (inc : H ≤ intoP P)
    (off : H ≤ away b S) (L : Submodule F (T → F)) [Fintype L]
    (sub : L ≤ (project b H T).range) : (shortList L).card ≤ 3 := by
  let R (x : L) := (Tᶜ ∪ marks T x.val)ᶜ
  have r (x : L) : S ⊆ R x := by
    obtain ⟨y,hy⟩ := sub x.property
    intro i m
    simp [R,← hy,marks_project,st m,away_iff.mp (off y.property) _ m]
  have c (x : L) (h : x ∈ shortList L) :
      finrank F (part a (R x)) = 3 ∧ width (part a (R x)) ≤ 1 := by
    obtain ⟨y,hy⟩ := sub x.property
    apply z.joint_cap _ (mem_filter.mp h).2
    exact Joint.single (inc y.property) (fun i => by rw [← hy]; simpa using marks_project (b:=b) (T:=T) y i)
  obtain ⟨inst,cnt⟩ := binary_size (extraRow a S)
  let f (x : shortList L) := (one_more (r x.val) d sm z.toReady (c x.val x.property)).choose
  have inj : Function.Injective f := by
    intro x y e
    obtain ⟨n,l⟩ := (one_more (r x.val) d sm z.toReady (c x.val x.property)).choose_spec
    have k := (one_more (r y.val) d sm z.toReady (c y.val y.property)).choose_spec.2
    have q := shared z.toReady (r x.val) (r y.val) d (c x.val x.property).2 _ n l
      (by exact fun i h => (congrArg (fun p : extraRow a S => p.val i) e).trans (k i h))
    by_contra bad
    have ne : x.val + y.val ≠ 0 := by
      intro e
      apply bad
      exact Subtype.ext ((Square.add_zero_iff _ _).mp e)
    have m := z.low_all inc sub _ ne
    have pay := marks_add x.val.val y.val.val
    have u (x : shortList L) : (marks T x.val.val).card = 11 := (mem_filter.mp x.property).2
    have rr : R x.val ∩ R y.val = T \ (marks T x.val.val ∪ marks T y.val.val) := by
      ext i
      simp [R]
      tauto
    have part (x : shortList L) : marks T x.val.val ⊆ T := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    rw [rr,card_sdiff_of_subset (union_subset (part x) (part y)),z.size] at q
    rw [u x,u y] at pay
    change 11 ≤ (marks T (x.val.val + y.val.val)).card at m
    omega
  have v : ∀ x, f x ∈ pts (extraRow a S) := fun x =>
    mem_pts.mpr (one_more (r x.val) d sm z.toReady (c x.val x.property)).choose_spec.1
  have ub := card_le_card_of_injOn f (fun x _ => v x) inj.injOn (s:=univ)
  rw [card_univ,Fintype.card_coe] at ub
  have := pts_count (X:=extraRow a S)
  have := Nat.pow_le_pow_right (n:=2) (by decide) (extra_dim w d)
  omega

end TenCase
end

-- TenPlane
/-! Even in a seven-dimensional neighbour all planes need at least thirteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
include z

theorem thin_cost (st : S ⊆ T) (sm : S.card ≤ 12) (w : width (part a S) ≤ 1)
    (d : 2 ≤ finrank F (part a S)) (inc : H ≤ intoP P) (off : H ≤ away b S) (k : ℕ)
    (hd : k+2 ≤ finrank F H) :
    24 * (2^k - 1) ≤ (32-S.card) * 2^k + 6 := by
  have p := project_balance b H T
  have q := z.projected_kernel inc
  obtain ⟨L,sub,dl⟩ := take_dim (project b H T).range (show k ≤ _ by omega)
  obtain ⟨inst,cnt⟩ := binary_size L
  have m := z.unique_cap st sm w d inc off L sub
  have lim := first_moment L (by
    intro x i hi
    obtain ⟨y,e⟩ := sub x.property
    rw [← e]
    exact away_iff.mp (off y.property) _ hi) (z.low_all inc sub) st
  rw [dl,z.size] at lim
  omega

theorem high_image (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (h : 2 ≤ height H) (w : 2 ≤ width (part a S)) : 13 ≤ S.card := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  have min := Weak.basic_cost z.exact.cycle (cost_rev (flat (rev H))) fit
  change 4 * height H ≤ S.card at min
  have y := z.pair' st s
  have cw := (neighbour_caps z.exact fit).2
  have v := ((block_table z.exact z.n).2.2 _ _ (off_fit c S) (.inl (by omega)))
  have max := (rectangle (away c S)).trans
    (Nat.mul_le_mul (show width (away c S) ≤ 2 by omega) (Eighteen.area _).2)
  have m := v.eighth
  rw [card_compl] at m
  have := z.n
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := z.sharp st w
  have := z.pair st s
  omega

theorem high_thin (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (h : 2 ≤ height H) (w : width (part a S) ≤ 1) (d : 2 ≤ finrank F H) : 13 ≤ S.card := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  have min := Weak.basic_cost z.exact.cycle (cost_rev (flat (rev H))) fit
  change 4 * height H ≤ S.card at min
  have y := z.pair' st s
  have cw := (neighbour_caps z.exact fit).2
  have v := ((block_table z.exact z.n).2.2 _ _ (off_fit c S) (.inl (by omega)))
  have max := (rectangle (away c S)).trans
    (Nat.mul_le_mul (show width (away c S) ≤ 2 by omega) (Eighteen.area _).2)
  have m := v.eighth
  rw [card_compl] at m
  have := z.n
  by_contra! small
  have dp := d.trans (Submodule.finrank_mono (in_short fit))
  have lo := width_one z.toReady w dp (inside_fit a S)
  have q := z.thin_cost st (by omega) w dp (H:=intoP P ⊓ away b S) inf_le_left inf_le_right
  have v := q 3
  have u := q 4
  omega

theorem any_plane (st : S ⊆ T) (f : Fits a H S) (d : 2 ≤ finrank F H) :
    13 ≤ S.card := by
  obtain ⟨R,s,sub⟩ := trim f
  apply le_trans _ (card_le_card sub)
  by_cases h : 2 ≤ height H
  · by_cases w : 2 ≤ width (part a R)
    · exact z.high_image (sub.trans st) s h w
    exact z.high_thin (sub.trans st) s h (by omega) d
  have w : 2 ≤ width (part a R) := by
    have le : H ≤ part a R := in_short (fun _ m => on_actual s ⟨_,m⟩)
    have := width_mono le
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (show height H ≤ 1 by omega))
    omega
  have := (z.column (sub.trans st) s w d (by omega)).1
  omega

theorem no_plane (st : S ⊆ T) (sm : S.card ≤ 12) : finrank F (part a S) ≤ 1 := by
  have := z.any_plane (H:=part a S) st (inside_fit a S)
  omega

end TenCase
end

-- TenThreshold
/-! A three-dimensional shortening containing the all-ones word needs eighteen positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {R : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
include z

theorem at_most_two (st : S ⊆ T) (sm : S.card ≤ 17) (x : part a S)
    (pos : ∀ i ∈ S, a x.val i ≠ 0) : finrank F (part a S) ≤ 2 := by
  by_contra! big
  have bound := z.toReady.four (inside_fit a S) (.inl (z.narrow st))
  change 4 ≤ finrank F (part a S) → 21 ≤ S.card at bound
  let H := part a S
  have dim : finrank F H = 3 := by unfold H; omega
  have lo := z.any_plane (H:=H) st (inside_fit a S) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  let L (j : I) : H →ₗ[F] F := (LinearMap.proj j).comp (a.domRestrict H)
  let b : (H →ₗ[F] F) →ₗ[F] F :=
    { toFun := fun r => r x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have one (j) (m : j ∈ S) : b (L j) = 1 := (binary_scalar _).resolve_left (pos j m)
  have non : b.range ≠ ⊥ := by
    intro l
    have y : b (L i) ∈ b.range := ⟨_,rfl⟩
    rw [l,Submodule.mem_bot,one i hi] at y
    exact one_ne_zero y
  have h := b.finrank_range_add_finrank_ker
  rw [finrank_linearMap_self,dim] at h
  have := Submodule.one_le_finrank_iff.mpr non
  have small : finrank F b.ker ≤ 2 := by omega
  obtain ⟨inst,cnt⟩ := binary_size b.ker
  let U := (@univ b.ker inst).image (fun t => t.val + L i)
  have m : ∀ j ∈ S, L j ∈ U := by
    intro j hj
    refine mem_image.mpr ⟨⟨L j - L i, LinearMap.mem_ker.mpr ?_⟩,mem_univ _, sub_add_cancel _ _⟩
    rw [map_sub,one j hj,one i hi,sub_self]
  have lim (v : H →ₗ[F] F) (_ : v ∈ U) : (S.filter fun j => L j = v).card ≤ S.card - 13 := by
    let K := v.ker.map H.subtype
    let W := S.filter fun j => L j = v
    have f : Fits a K (S \ W) := by
      rintro _ ⟨y,hy,rfl⟩ j no
      by_cases a' : j ∈ S
      · have eq : L j = v := (mem_filter.mp (show j ∈ W from
          of_not_not fun p => no (mem_sdiff.mpr ⟨a',p⟩))).2
        change L j y = 0
        rw [eq]
        exact LinearMap.mem_ker.mp hy
      exact inside_fit a S _ y.property j a'
    have p : 2 ≤ finrank F K := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      have := v.finrank_range_add_finrank_ker
      have ub : finrank F v.range ≤ 1 := v.range.finrank_le.trans_eq (Module.finrank_self _)
      omega
    have c := z.any_plane (sdiff_subset.trans st) f p
    rw [card_sdiff_of_subset (show W ⊆ S from filter_subset _ _)] at c
    change W.card ≤ _
    omega
  have pay := card_le_mul_card_image_of_maps_to m (S.card-13) lim
  have ub : U.card ≤ 4 := (card_image_le.trans (by rw [card_univ,cnt]; exact Nat.pow_le_pow_right (by decide) small))
  have := Nat.mul_le_mul_left (S.card-13) ub
  omega

theorem threshold (st : S ⊆ T) (s : IsSupport (a.domRestrict H) S)
    (w : 2 ≤ width (part a S)) (h : 2 ≤ height H)
    (x : part a S) (pos : ∀ i ∈ S, a x.val i ≠ 0) :
    (S.card = 14 ∧ finrank F (away b S) = 4 ∧ finrank F (away c S) = 6 ∧
     finrank F (part a S) = 2) ∨
    16 ≤ S.card ∧
    (S.card ≤ 17 → finrank F (away b S) = 3 ∧
      (S.card = 16 → finrank F (part a S) = 2)) := by
  by_cases sm : S.card ≤ 17
  · have lo := z.high_image st s h w
    have p := z.at_most_two st sm x pos
    obtain ⟨_,u,v,_⟩ := z.sharp st w
    have pair := z.pair st s
    have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
    have cw := (neighbour_caps z.exact fit).2
    have pay := fun (d : 5 ≤ finrank F (away c S)) =>
      z.toReady.short_cost (S:=S) (by omega) d lo p
    omega
  omega

end TenCase
end

-- TenPrelim
/-! A fourteen forces a unique pair of directions on its support. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace TenCase
variable (z : TenCase a b c u P T)
variable {x y : M}
include z

theorem prelim (m : x ∈ part a T) (h : 2 ≤ rk x) :
    (weight a x = 14 ∧ finrank F (away b (supp a x)) = 4 ∧
     finrank F (away c (supp a x)) = 6 ∧ finrank F (part a (supp a x)) = 2) ∨
    16 ≤ weight a x ∧
    (weight a x ≤ 17 → finrank F (away b (supp a x)) = 3 ∧
      (weight a x = 16 → finrank F (part a (supp a x)) = 2)) := by
  have i := in_short (fits a x)
  exact z.threshold (within m) (support a x) (h.trans (width_mono i))
    ((height_line x).symm ▸ h) ⟨x,i (mem_line x)⟩
    (fun _ q => fun eq => one_ne_zero ((mem_filter.mp q).2.symm.trans eq))

theorem min_mixed (m : x ∈ part a T) (h : 2 ≤ rk x) : 14 ≤ weight a x := by
  rcases z.prelim m h with k|k <;> omega

theorem tiny_unique (m : x ∈ part a T) (n : y ∈ part a T) (nx : x ≠ 0)
    (ny : y ≠ 0) (p : weight a x + weight a y ≤ 12) : x = y := by
  by_contra ne
  have card := card_union_le (supp a x) (supp a y)
  have := z.no_plane (union_subset (within m) (within n)) (card.trans p)
  have inc : pairH x y ≤ part a (pairS a x y) :=
    in_short (fun _ m => on_actual (pair_active a x y) ⟨_,m⟩)
  exact absurd ((pair_big nx ny ne).trans (Submodule.finrank_mono inc)) (by
    unfold pairS part
    unfold part at this
    omega)

end TenCase
end

end Audit43.Binary.Eight.Early.PlaneRise
end
