import BinaryMM.C41LastPlanes

/-!
# 42. The last flag on thirty positions
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- WingList
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

structure Wing (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V)
    (S T : Finset I) (H : Space) : Prop extends FullFive.Local a b c H T where
  env : TwelveCase a b c u P S
  sub : T ⊆ Sᶜ
  d : finrank F H = 6
  away_eq : H = away a S
  size : 29 ≤ T.card

namespace TwelveCase
variable (f : TwelveCase a b c u P S)
include f

theorem wing : ∃ T : Finset I, Wing a b c u P S T (away a S) := by
  obtain ⟨T,t,sub⟩ := trim (off_fit a S)
  have fit : Fits a (away a S) T := fun _ m => on_actual t ⟨_,m⟩
  exact ⟨T,⟨⟨f.exact,f.n,f.two,t⟩,f,sub,f.six,rfl,
    f.need29 sub (f.six.ge.trans (Submodule.finrank_mono (in_short fit)))⟩⟩

end TwelveCase

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem bound : T.card ≤ 30 := (card_le_card g.sub).trans g.env.thirty.le

theorem cb : finrank F (away b T) = 2 := by
  have w := g.width.ge.trans (width_mono (in_short g.fits))
  have hi := (g.env.sharp g.sub w).1
  have m : intoP P ⊓ part b S ≤ away b T := inf_le_right.trans (off_le _ g.sub)
  have z := Submodule.finrank_mono m
  rw [zero_messages_of g.eq g.env.nz (on_actual g.env.supp) g.env.three.ge,
      LinearMap.finrank_range_of_inj (ruling_inj g.env.nz P),g.env.dim] at z
  have := g.size
  omega

theorem all : H = part a T := le_antisymm (in_short g.fits)
  ((part_le a g.sub).trans (by rw [part,compl_compl,g.away_eq]))

theorem cc : finrank F (away c T) ≤ 1 := by
  have d := g.d
  have w := (rectangle _).trans (Nat.mul_le_mul_right _ g.width.le)
  have h := (neighbour_caps g.eq g.fits).2
  have eq : finrank F (away a Tᶜ) = 6 := by rw [← part,← g.all,d]
  have u := g.env.toBase.cycle.large22 (H:=away c T) (by omega) (off_fit c T)
  rw [card_compl] at u
  have := g.n
  have := g.size
  omega

theorem costs : (height H = 4 ∧ finrank F (away c T) = 0 ∧ Cost H 22) ∨
    (height H = 3 ∧ Cost H 20 ∧ (T.card = 29 → finrank F (away c T) = 1)) := by
  have d := g.d
  have w := g.width
  have w' := (rectangle _).trans (Nat.mul_le_mul_right _ w.le)
  have h := (neighbour_caps g.eq g.fits).2
  have c := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := (Eighteen.area H).2
  have := g.cb
  have := g.cc
  obtain ⟨k,price,r⟩ := flipped_rate (H:=H) (by omega) w (by omega)
  have p := actual_cost g.eq price g.actual
  have k3 := r.2.2.2.2.2.2.2.2.2.1 d.ge
  have k4 := r.2.2.2.2.2.2.2.2.2.2.1 d.ge
  by_cases h4 : height H = 4
  · exact .inl ⟨h4,by omega,weak price (by omega)⟩
  exact .inr ⟨by omega,weak price (by omega),by omega⟩

end Wing
end

-- WingBegin
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

omit g [Fintype I] in
theorem orig_sub (U : Finset T) : original a H T U ⊆ T := by
  intro k m
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact v.property

theorem copies : Multiplicity a H T (T.card-28) := by
  intro i
  have sub : original a H T {i} ⊆ T := orig_sub _
  have d := Change.tail_size (front a H T) {i}
  have rk := ((readAt ({i} : Finset T)).comp (front a H T)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_singleton] at rk
  change Change.readRank (front a H T) {i} ≤ 1 at rk
  have lo := g.d
  have k := g.env.need28
    (show T \ original a H T {i} ⊆ Sᶜ from sdiff_subset.trans g.sub)
    ((show 5 ≤ finrank F (Change.tail (front a H T) {i}) by omega).trans
      (Submodule.finrank_mono (in_short (g.tail_fit _))))
  rw [card_sdiff_of_subset sub,original,card_image_of_injective _ Subtype.val_injective] at k
  simp [clusters] at k
  omega

theorem begin_bound {d : T → F} {e : Change (front a H T)}
    (m : d ∈ echoes b H T) (n : ¬ onSet ∅ (e.f d)) :
    9 + T.card ≤ 30 + (original a H T (Change.hit ∅ (e.f d))).card := by
  obtain ⟨v,rfl⟩ := m
  let x := pack H v
  have px : x ∈ intoP P := by
    rw [← g.env.packed g.away_eq.le g.width]
    exact LinearMap.mem_range_self _ _
  let J := Sᶜ.filter fun i => b x i ≠ 0
  have ne : J.Nonempty := by
    by_contra z
    have eq : readAt T (b x) = 0 := funext fun i => of_not_not fun p =>
      z ⟨i.val,mem_filter.mpr ⟨g.sub i.property,p⟩⟩
    exact n (show onSet ∅ (e.f (readAt T (b x))) by simp [eq,onSet])
  let W := Change.hit ∅ (e.f (readAt T (b x)))
  have inJ : J ⊆ (Sᶜ \ T) ∪ original a H T W := by
    intro j m
    obtain ⟨r,u⟩ := mem_filter.mp m
    by_cases h : j ∈ T
    · obtain ⟨i,s,p⟩ := e.left (readAt T (b x)) ⟨j,h⟩ u
      have k : i ∈ W := Change.has.mpr ⟨notMem_empty _,p⟩
      exact mem_union_right _ (mem_image.mpr ⟨⟨j,h⟩,
        mem_biUnion.mpr ⟨i,k,mem_filter.mpr ⟨mem_univ _,fun z => (s z).symm⟩⟩,rfl⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨r,h⟩)
  have t := g.env.distance px (fun i => by simp [J]) ne
  have l := (card_le_card inJ).trans (card_union_le _ _)
  rw [card_sdiff_of_subset g.sub,g.env.thirty] at l
  change 9 + T.card ≤ 30 + (original a H T W).card
  have := g.bound
  omega

theorem begin29 (len : T.card = 29) :
    Change.LowerStep (Change.start (front a H T)) (echoes b H T) ∅ 8 := by
  intro e _ d m n
  have t := g.begin_bound m n
  have l := (original_size (Change.hit ∅ (e.f d)) g.copies).2
  rw [len] at l
  omega

theorem begin30 (len : T.card = 30) :
    Change.LowerStep (Change.start (front a H T)) (echoes b H T) ∅ 5 := by
  intro e _ d m n
  have t := g.begin_bound m n
  have l := (original_size (Change.hit ∅ (e.f d)) g.copies).2
  rw [len] at l
  omega
end Wing
end

-- WingCost
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}
namespace Wing
variable (g : Wing a b c u P S T H)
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

theorem lone (U : Finset T) (size : (original a H T U).card ≤ 4) (e : Change (front a H T))
    (L : Space) (n : L ≤ away (e.back ((readAt T).comp c)) Uᶜ) (w : width L ≤ 1) :
    finrank F L ≤ 1 := by
  by_contra! high
  let R := T \ original a H T U
  have l : Fits c L Rᶜ := by
    intro x m i ni
    exact fit_back (c:=c) e U _ (n m) _ (by simpa [R] using ni)
  have b := g.env.toBase.cycle.large22 w l high
  rw [card_compl] at b
  have c := g.env.need29 (T:=R) (sdiff_subset.trans g.sub)
  change 6 ≤ finrank F (away a Rᶜ) → _ at c
  have k := g.env.need28 (T:=R) (sdiff_subset.trans g.sub)
  change 5 ≤ finrank F (away a Rᶜ) → _ at k
  have m : part a R ≤ away a S :=
    (part_le a (show R ⊆ T from sdiff_subset)).trans (g.all.ge.trans g.away_eq.le)
  have up : finrank F (away a Rᶜ) ≤ 6 := (Submodule.finrank_mono m).trans g.env.six.le
  have len : 25 ≤ R.card := by
    have := g.size
    unfold R
    rw [card_sdiff_of_subset (orig_sub _)]
    omega
  have := g.n
  omega

end Wing
end

-- WingRoom
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem at_most_one (U : Finset T) (few : U.card ≤ 2)
    (e : Change (front a H T)) (L : Space)
    (n : L ≤ away (e.back ((readAt T).comp c)) Uᶜ) (w : width L ≤ 1) : finrank F L ≤ 1 := by
  have hi : T.card - 28 ≤ 2 := by have := g.bound;omega
  apply g.lone U ((original_size U g.copies).2.trans (Nat.mul_le_mul few hi)) e L n w

theorem vacant (e : Change (front a H T)) (D : Finset T)
    (big : T.card + 1 ≤ 16 + e.spent ((readAt T).comp c) D) : T.card ≤ D.card := by
  by_contra! short
  have nonempty : 0 < Dᶜ.card := by rw [card_compl,Fintype.card_coe];omega
  obtain ⟨i,m⟩ := card_pos.mp nonempty
  let W : Finset T := {i}
  have sub : W ⊆ Dᶜ := singleton_subset_iff.mpr m
  obtain ⟨lo,cap,_⟩ := g.cost_left e D W sub
  have one : W.card = 1 := card_singleton _
  have p := Change.tail_size (front a H T) W
  have r := ((readAt W).comp (front a H T)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,one] at r
  change Change.readRank (front a H T) W ≤ 1 at r
  have w := (width_mono (Change.tail_le (front a H T) W)).trans g.width.le
  have lim := (rectangle _).trans (Nat.mul_le_mul_right _ w)
  have := g.d
  have := g.at_most_one W (by omega) e _ le_rfl (by omega)
  omega

end Wing

def wing29_full : Test := ⟨29,6,16,1,fun _ _ => 0,fun q r =>
  decide (q ≤ 20 ∧ 13 ≤ r ∨ q ≤ 18 ∧ 12 ≤ r ∨ q ≤ 15 ∧ 11 ≤ r)⟩

def wing29_short : Test := ⟨29,6,15,0,fun _ _ => 0,fun q r =>
  decide (q ≤ 28 ∧ 14 ≤ r ∨ q ≤ 23 ∧ 13 ≤ r ∨ q ≤ 20 ∧ 12 ≤ r ∨ q ≤ 15 ∧ 11 ≤ r)⟩

set_option maxHeartbeats 2200000 in
theorem valid29 : wing29_full.late (fun _ _ _ _ _ => false) 6 0 0 0 0 8 0 = true ∧
    wing29_short.late (fun _ _ _ _ _ => false) 6 0 0 0 0 8 0 = true := by decide +kernel
end

-- WingThirty
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem full : T.card = 30 := by
  have m := g.size
  have n := g.bound
  by_contra bad
  have eq : T.card = 29 := by omega
  have d := g.d
  obtain ⟨h,c,k⟩|⟨h,k,c'⟩ := g.costs
  · have r := g.run (t:=wing29_full) k eq (by rw [g.cb];rfl)
      (by rw [c];decide) (by rw [c,h,eq];decide)
      (fun _ _ => Nat.zero_le _) (by
        intro e D t p _ out
        have bound := Checks.price g.toLocal (by omega) e D
        rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
        · have x := bound 0 (by omega)
          omega
        · have x := bound 1 (by omega)
          omega
        have := bound 2 (by omega)
        omega)
    exact r.late (fun _ _ _ _ _ _ _ _ _ _ => Bool.false_ne_true) (g.begin29 eq) valid29.1
  have c := c' eq
  have r := g.run (t:=wing29_short) k eq (by rw [g.cb];rfl)
    (by rw [c];decide) (by rw [c,h,eq];decide)
    (fun _ _ => Nat.zero_le _) (by
      intro e D t p _ out
      have bound := Checks.price g.toLocal (by omega) e D
      rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
      · have := g.vacant e D (by omega)
        omega
      · have x := bound 1 (by omega)
        omega
      · have x := bound 2 (by omega)
        omega
      have := bound 3 (by omega)
      omega)
  exact r.late (fun _ _ _ _ _ _ _ _ _ _ => Bool.false_ne_true) (g.begin29 eq) valid29.2

theorem same : T = Sᶜ := eq_of_subset_of_card_le g.sub
  (g.env.thirty.le.trans g.full.ge)

end Wing

theorem TwelveCase.active (f : TwelveCase a b c u P S) :
    Wing a b c u P S Sᶜ (away a S) := by
  obtain ⟨T,g⟩ := f.wing
  rwa [← g.same]
end

-- WingParity
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks.Term
variable {W : Type}

def last (x : Term W) : W → V := fun w => x.b w • x.t

theorem parity (x y : Term W) (p : x.check = y.check) (r : x.last = y.last)
    (d : x.right ≠ y.right) : x.right = 0 ∨ x.right = x.check.2 := by
  by_cases z : x.left = 0
  · exact x.on_zero z
  have t : x.t ≠ y.t := by
    obtain ⟨w,hw⟩ := Function.ne_iff.mp z
    have a : x.a w = 1 := (binary_scalar _).resolve_left (fun e => hw (by simp [left,e]))
    have n : y.a w = 1 := (binary_scalar _).resolve_left (fun e => hw
      ((congrFun (congrArg Prod.fst p) w).trans (by simp [check,left,e])))
    have s : x.s = y.s := by simpa [check,left,a,n] using congrFun (congrArg Prod.fst p) w
    have ns : x.s ≠ 0 := fun e => hw (by simp [left,e])
    intro tt
    apply d
    funext v
    have e : x.a v • x.s = y.a v • x.s := by
      simpa only [check,left,← s] using congrFun (congrArg Prod.fst p) v
    rw [right,right,smul_left_injective F ns e,tt]
  by_cases a : x.t = 0
  · left; funext w; simp [right,a]
  right
  funext w
  have e : x.b w = 0 := by
    have m : x.b w • x.t = y.b w • y.t := congrFun r w
    apply (binary_scalar _).resolve_right
    intro a'
    rcases binary_scalar (y.b w) with b|b
    · exact a (by simpa [a',b] using m)
    exact t (by simpa [a',b] using m)
  simp [check,e]

end Checks.Term
end

-- WingColors
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks

theorem color_pairs {Z : Type} [Fintype Z] (f : I → Z)
    (x y : I → X) (D : Submodule F X) (dy : ∀ i, y i ∈ D)
    (eq : ∀ i j, f i = f j → y i = y j)
    (pair : ∀ i j, f i = f j → i ≠ j → x i ≠ x j ∧ (x i = 0 ∨ x i = y i)) :
    Fintype.card I ≤ 2 * Fintype.card Z ∧
    Fintype.card I + finrank F (Submodule.span F (Set.range x)) ≤ 2 * Fintype.card Z + finrank F D := by
  let J := {i : I // x i ∉ D}
  let o : I → Bool := fun i => decide (x i = 0)
  let h : I ⊕ J → Z × Bool := Sum.elim (fun i => (f i,o i)) (fun i => (f i.val,true))
  have a (i : J) (j : I) (t : f i.val = f j) : i.val = j := by
    by_contra e
    apply i.property
    rcases (pair _ _ t e).2 with q|q
    · rw [q]; exact D.zero_mem
    rw [q];exact dy _
  have d (i : J) (j : I) (t : f i.val = f j) (k : o j = true) : False := by
    apply i.property
    rw [a i j t,show x j = 0 by simpa [o] using k]
    exact D.zero_mem
  have hi : Function.Injective h := by
    rintro (i|i) (j|j) t
    · have s : f i = f j := congrArg Prod.fst t
      have u : o i = o j := congrArg Prod.snd t
      congr 1
      by_contra e
      obtain ⟨ne,l⟩ := pair _ _ s e
      apply ne
      have r := (pair _ _ s.symm (Ne.symm e)).2
      have z : x i = 0 ↔ x j = 0 := by simpa [o] using u
      rcases l with l|l
      · exact l.trans (z.mp l).symm
      rcases r with r|r
      · exact (z.mpr r).trans r.symm
      exact l.trans ((eq _ _ s).trans r.symm)
    · exact (d j i (congrArg Prod.fst t.symm) (congrArg Prod.snd t)).elim
    · exact (d i j (congrArg Prod.fst t) (congrArg Prod.snd t.symm)).elim
    exact congrArg Sum.inr (Subtype.ext (a i j.val (congrArg Prod.fst t)))
  have b := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at b
  let g : J → X := fun i => x i.val
  let R := Submodule.span F (Set.range g)
  have c : Submodule.span F (Set.range x) ≤ R ⊔ D := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases m : x i ∈ D
    · exact Submodule.mem_sup_right m
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i,m⟩,rfl⟩)
  have := Submodule.finrank_mono c
  have := Submodule.finrank_sup_add_finrank_inf_eq R D
  have p : finrank F R ≤ Fintype.card J := finrank_range_le_card _
  omega

end Checks
end

-- WingCode
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {W : Type} [Fintype W]

abbrev tested (t : I → Term W) := (readChecks t).prod (Fintype.linearCombination F fun i => (t i).last)

theorem two_colors (t : I → Term W) (D : Submodule F (I → F))
    (clean : D ≤ (tested t).ker)
    (small : ∀ (B : Finset I), B.card ≤ 2 → ∀ z ∈ D,
       (∀ i ∉ B, (z : I → F) i = 0) → readLast t z = 0 → z = 0) :
    Fintype.card I + 2 ≤ 2 * 2^(Fintype.card I - finrank F D) ∧
    Fintype.card I + finrank F (readLast t).range + 2 ≤
      2 * 2^(Fintype.card I - finrank F D) + (Fintype.card I - finrank F D) := by
  let Q := (I → F) ⧸ D
  let : Fintype Q := Fintype.ofFinite Q
  let C : I → Q := fun i => D.mkQ (Pi.single i 1)
  have nz (i : I) : C i ≠ 0 := by
    intro k
    have m : Pi.single i 1 ∈ D := (Submodule.Quotient.mk_eq_zero _).mp k
    have p := congrArg Prod.fst (LinearMap.mem_ker.mp (clean m))
    simp only [tested,LinearMap.prod_apply,Function.prod,readChecks,Fintype.linearCombination_apply_single,
      one_smul,Prod.fst_zero] at p
    have j : (t i).right = 0 := by
      rcases (t i).on_zero (congrArg Prod.fst p) with h|h
      · exact h
      rw [h,p]; rfl
    have z := small {i} (by simp) _ m
      (fun k ne => Pi.single_eq_of_ne (by simpa using ne) _)
      (by rw [readLast,Fintype.linearCombination_apply_single,one_smul,j])
    have := congrFun z i
    simp at this
  let f : I → pts Q := fun i => ⟨C i,mem_pts.mpr (nz i)⟩
  let b := Fintype.linearCombination F fun i => (t i).check.2
  have e (i j : I) (eq : f i = f j) : Pi.single i (1:F) - Pi.single j 1 ∈ D :=
    (Submodule.Quotient.eq D).mp (congrArg Subtype.val eq)
  have a (i j : I) (eq : f i = f j) : (t i).check = (t j).check ∧ (t i).last = (t j).last := by
    have m := LinearMap.mem_ker.mp (clean (e i j eq))
    rw [map_sub,sub_eq_zero] at m
    simpa only [tested,LinearMap.prod_apply,Function.prod,readChecks,Fintype.linearCombination_apply_single,
      one_smul,Prod.mk.injEq] using m
  have low := color_pairs f (fun i => (t i).right) (fun i => (t i).check.2) b.range
    (fun i => ⟨Pi.single i 1,by rw [show b = _ from rfl,Fintype.linearCombination_apply_single,one_smul]⟩)
    (fun i j h => congrArg Prod.snd (a i j h).1) (by
      intro i j eq ne
      have n : (t i).right ≠ (t j).right := by
        intro same
        have z := small {i,j} ((card_insert_le _ _).trans (by simp)) _ (e i j eq) (by
          intro k no
          simp at no
          simp [Pi.single_eq_of_ne no.1,Pi.single_eq_of_ne no.2]) (by
          rw [map_sub,readLast,Fintype.linearCombination_apply_single,
            Fintype.linearCombination_apply_single,same,sub_self])
        have := congrFun z i
        simp [ne] at this
      exact ⟨n,Term.parity _ _ (a _ _ eq).1 (a _ _ eq).2 n⟩)
  have q : D ≤ b.ker := by
    intro z m
    have h := congrArg Prod.snd (congrArg Prod.fst (LinearMap.mem_ker.mp (clean m)))
    apply LinearMap.mem_ker.mpr
    simpa only [b,tested,LinearMap.prod_apply,Function.prod,readChecks,Fintype.linearCombination_apply,
      Prod.snd_sum,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero] using h
  have r := Submodule.finrank_mono q
  have s := b.finrank_range_add_finrank_ker
  have p : finrank F Q + finrank F D = Fintype.card I :=
    D.finrank_quotient_add_finrank.trans (finrank_pi _)
  rw [finrank_pi] at s
  rw [← Fintype.range_linearCombination] at low
  change Fintype.card I ≤ 2 * Fintype.card (pts Q) ∧ Fintype.card I + finrank F (readLast t).range ≤ _ at low
  rw [Fintype.card_coe] at low
  have k := pts_count (X:=Q)
  rw [show Fintype.card I - finrank F D = finrank F Q by omega]
  omega

end Checks
end

-- WingBalanced
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks

theorem balanced (d : finrank F H = 6) (w : width H = 2) (h : height H = 3) :
    ∃ (U : Submodule F V) (p : Pair H U), finrank F U = 3 ∧ ∀ z, mv (p.y z).val p.u = 0 := by
  obtain ⟨U,low,⟨p⟩⟩ := common (H := H) (by omega) w.le
  have l : U ≤ images H := by
    intro z hz
    rw [← show mv (p.x ⟨z,hz⟩).val p.u = z from p.hit _]
    exact annihilates (p.x _).property _
  have r := images_dim H
  have m := Submodule.finrank_mono l
  have eq : U = images H := Submodule.eq_of_le_of_finrank_le l (by omega)
  have mem (z : U) : mv (p.y z).val p.u ∈ U := eq.symm ▸ annihilates (p.y z).property p.u
  let t (z : U) : U := ⟨_,mem z⟩
  let y (z : U) : H := p.y z - p.x (t z)
  have ok (z : U) : mv (y z).val p.v = z.val := by
    change evaluate H p.v (p.y z - p.x (t z)) = _
    rw [map_sub]
    exact (show mv (p.y z).val p.v - mv (p.x (t z)).val p.v = _ by rw [p.other,p.kill,sub_zero])
  refine ⟨U,⟨p.v,p.u,p.x,y,p.kill,p.hit,ok⟩,by omega,?_⟩
  intro z
  change evaluate H p.u (p.y z - p.x (t z)) = _
  rw [map_sub]
  exact sub_eq_zero.mpr (p.hit (t z)).symm

end Checks
end

-- WingSpare
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {U : Submodule F V} {G : Space} {h : H →ₗ[F] (I → F)}
    {g : G →ₗ[F] (I → F)}

def Spare (g : G →ₗ[F] (I → F)) : Prop :=
  ∀ J : Finset I, J.card ≤ 2 → ∀ L : Submodule F G, width (L.map G.subtype) ≤ 1 →
    (∀ x ∈ L, ∀ i ∉ J, g x i = 0) → finrank F L ≤ 1

theorem Spare.short (s : Spare g) (dim : 3 ≤ finrank F U)
    (J : Finset I) (j : J.card ≤ 2) :
    finrank F ( ((readAt Jᶜ).comp g).ker ⊓ (readOn U G).ker : Submodule F G) ≤ 1 := by
  apply s J j
  · let L := ((readAt Jᶜ).comp g).ker ⊓ (readOn U G).ker
    have r : U ≤ orth (L.map G.subtype) := by
      intro v hv
      apply mem_orth.mpr
      rintro _ ⟨x,hx,rfl⟩
      exact congrFun (LinearMap.mem_ker.mp hx.2) ⟨v,hv⟩
    have k := (Nat.add_le_add_left (Submodule.finrank_mono r) (width (L.map G.subtype))).trans_eq
      (dims _)
    exact le_trans (show width (L.map G.subtype) ≤ 1 by omega) le_rfl
  intro x hx i hi
  exact congrFun (LinearMap.mem_ker.mp hx.1) ⟨i,mem_compl.mpr hi⟩

theorem Spare.no_pair (s : Spare g) (dim : 3 ≤ finrank F U)
    (t : I → Term U) (l : finrank F g.ker = 1)
    (out : ∀ x : G, readLast t (g x) = readOn U G x)
    (J : Finset I) (j : J.card ≤ 2) (z : I → F) (m : z ∈ g.range)
    (off : ∀ i ∉ J, z i = 0) (zero : readLast t z = 0) : z = 0 := by
  let L := ((readAt Jᶜ).comp g).ker ⊓ (readOn U G).ker
  have le : g.ker ≤ L := by
    intro x hx
    have h := LinearMap.mem_ker.mp hx
    exact ⟨LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,h,map_zero]),
      LinearMap.mem_ker.mpr (by rw [← out,h,map_zero])⟩
  have e := Submodule.eq_of_le_of_finrank_le le ((s.short dim J j).trans_eq l.symm)
  obtain ⟨x,rfl⟩ := m
  apply LinearMap.mem_ker.mp
  rw [e]
  exact ⟨LinearMap.mem_ker.mpr (funext fun i => off i.val (mem_compl.mp i.property)),
    LinearMap.mem_ker.mpr ((out _).symm.trans zero)⟩

theorem Spare.no_unit (s : Spare g) (dim : 3 ≤ finrank F U) (hi : Fintype.card I ≤ finrank F G)
    (z : finrank F (readOn U G).range = 0) : Fintype.card I ≤ 1 := by
  by_contra! ne
  obtain ⟨i,k,nik⟩ := Fintype.one_lt_card_iff.mp ne
  let J : Finset I := {i,k}
  have j : J.card = 2 := by simp [J,nik]
  have k := s.short dim J j.le
  let q := (readAt Jᶜ).comp g
  let m := readOn U G
  have a := q.range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_compl,j] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq q.ker m.ker
  have c := q.finrank_range_add_finrank_ker
  have d := m.finrank_range_add_finrank_ker
  have e := (q.ker ⊔ m.ker : Submodule F G).finrank_le
  change finrank F m.range = 0 at z
  change finrank F (q.ker ⊓ m.ker : Submodule F G) ≤ 1 at k
  omega

end Checks
end

-- WingSharp
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks
variable {G : Space} {h : H →ₗ[F] (I → F)}
    {g : G →ₗ[F] (I → F)}

theorem Spare.sharp (s : Spare g)
    (d : finrank F H = 6) (w : width H = 2) (ht : height H = 3) (r : FormulaOn h a g)
    (δ : ℕ) (hi : Fintype.card I ≤ finrank F g.range + δ) :
    (δ = 0 → Fintype.card I ≤ 1) ∧
    (finrank F g.ker = 1 → Fintype.card I + 2 ≤ 2 * 2^δ ∧ Fintype.card I ≤ 2^δ + δ) := by
  obtain ⟨U,p,dim,other⟩ := balanced d w ht
  have sub : Fintype.card I - finrank F g.range ≤ δ := by omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) sub
  have sz := g.finrank_range_add_finrank_ker
  constructor
  · intro hδ
    have u := pair_range p r
    rw [hδ,pow_zero] at pow
    exact s.no_unit dim.ge (by omega) (by omega)
  intro l
  let t := columns p h a
  have clean : g.range ≤ (tested t).ker := by
    rintro _ ⟨y,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Prod.ext
    · change (readChecks t) (g y) = 0
      apply Prod.ext
      · funext z
        simp only [t,readChecks,Fintype.linearCombination_apply,Prod.fst_sum,Prod.smul_fst,
          Finset.sum_apply,Pi.smul_apply,Term.check,Term.left,columns]
        rw [output r,p.kill]
        ext k
        simp [mv]
      funext z
      simp only [t,readChecks,Fintype.linearCombination_apply,Prod.snd_sum,Prod.smul_snd,
        Finset.sum_apply,Pi.smul_apply,Term.check,Term.right,columns,Pi.sub_apply,
        smul_sub,sum_sub_distrib]
      rw [output r,output r,p.hit,p.other,sub_self]
      rfl
    change (Fintype.linearCombination F fun i => (t i).last) (g y) = 0
    funext z
    simp only [t,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,Term.last,columns]
    rw [output r,other]
    ext k
    simp [mv]
  have out (y : G) : readLast t (g y) = readOn U G y := by
    funext z
    simp only [t,readLast,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,
      Term.right,columns]
    rw [output r,p.hit]
    rfl
  have up := two_colors t g.range clean (s.no_pair dim.ge t l out)
  have low := invisible U G
  have a : (readOn U G).range ≤ (readLast t).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,out x⟩
  have b := Submodule.finrank_mono a
  omega

end Checks
end

-- WingRange
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem space (e : Change (front a H T)) (D : Finset T) :
    let B := e.back ((readAt T).comp c)
    let G := away B D
    let v := project B G Dᶜ
    Checks.Spare v ∧ finrank F v.ker = finrank F (away c T) ∧
      finrank F v.range + D.card + finrank F (away c T) = 16 + e.spent ((readAt T).comp c) D := by
  intro B G v
  have s : Checks.Spare v := by
    intro J m L w fit
    let U := J.image Subtype.val
    rw [← Submodule.finrank_map_subtype_eq G]
    apply g.at_most_one U (card_image_le.trans m) e _ _ w
    rintro _ ⟨x,hx,rfl⟩
    apply away_iff.mpr
    intro i hi
    by_cases a : i ∈ D
    · exact away_iff.mp x.property i a
    exact fit x hx ⟨i,mem_compl.mpr a⟩ (fun k => mem_compl.mp hi (mem_image.mpr ⟨_,k,rfl⟩))
  have eq : G ⊓ away B Dᶜ = away c T := by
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
  change finrank F v.range + finrank F (away c T) = finrank F G at k
  have x := v.finrank_range_add_finrank_ker
  have sz : finrank F G + D.card = 16 + e.spent ((readAt T).comp c) D := away_rank e D
  exact ⟨s,Nat.add_left_cancel (x.trans k.symm),by omega⟩

theorem short (ht : height H = 3) (e : Change (front a H T)) (D : Finset T) (δ : ℕ)
    (pay : T.card + finrank F (away c T) ≤ 16 + e.spent ((readAt T).comp c) D + δ) :
    (δ = 0 → T.card ≤ D.card + 1) ∧ (finrank F (away c T) = 1 →
      T.card + 2 ≤ D.card + 2 * 2^δ ∧ T.card ≤ D.card + 2^δ + δ) := by
  let B := e.back ((readAt T).comp c)
  let G := away B D
  have r : Formula H (front a H T) (e.f.toLinearMap.comp ((readAt T).comp b)) B :=
    fun z x y => (g.form z x y).trans (e.keep z (readAt T (b x)) (readAt T (c y))).symm
  have off : Fits B G Dᶜ := fun _ m i ni => away_iff.mp m i (by simpa using ni)
  obtain ⟨s,k,v⟩ := g.space e D
  have t := s.sharp g.d g.width ht (Checks.on_support r off) δ (by
    rw [Fintype.card_coe,card_compl,Fintype.card_coe]
    omega)
  rw [Fintype.card_coe,card_compl,Fintype.card_coe,k] at t
  omega

end Wing
end

end Audit43.Binary.Eight.Early.PlaneRise
end

-- WingPairPlan
/-! Lengths and charges at the start of the 30-position flag. -/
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

open Change

namespace Wing

def length (d : ℕ) : ℕ := if 6 ≤ d then 15 else 14

def pay (d v : ℕ) : ℕ :=
  let r := (d.log2 + 1) + (v.log2 + 1)
  if d = 5 ∧ v = 3 then max r 6
  else if 12 ≤ d ∧ d ≤ 14 ∧ v = 7 then max r 8
  else if d = 14 ∧ v = 8 then max r 9
  else if d = 6 ∧ v = 3 then max r 6
  else r

def finish (t : Test) (guard : Test.Guard) (d v : ℕ) : Bool :=
  t.late guard 4 (d+v) (pay d v) v (d.log2+1) ((v+1)/2) (required 4 d v (length d))

end Wing

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- WingTrials
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing

def high : Test := ⟨30,6,16,2,fun _ _ => 0,fun q r =>
  decide (q ≤ 26 ∧ 14 ≤ r ∨ q ≤ 22 ∧ 13 ≤ r ∨ q ≤ 18 ∧ 12 ≤ r)⟩

def mid : Test := ⟨30,6,16,0,fun _ _ => 0,fun q r =>
  decide (q ≤ 28 ∧ 14 ≤ r ∨ q ≤ 23 ∧ 13 ≤ r ∨ q ≤ 20 ∧ 12 ≤ r)⟩

def low : Test := ⟨30,6,15,1,fun _ _ => 0,fun q r =>
  decide (q ≤ 29 ∧ 15 ≤ r ∨ q ≤ 27 ∧ 14 ≤ r ∨ q ≤ 23 ∧ 13 ≤ r ∨ q ≤ 18 ∧ 12 ≤ r)⟩

end Wing
end

-- WingRuns
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem run_low (ht : height H = 3) (l : finrank F (away c T) = 1) (co : Cost H 20) :
    Run low (front a H T) ((readAt T).comp c) (echoes b H T) := by
  refine g.run co g.full (by rw [g.cb];rfl) (by rw [l];decide)
    (by rw [g.full,l,ht];decide) (fun _ _ => Nat.zero_le _) ?_
  intro e D t p _ out
  have len := g.full
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
  · have x := (g.short ht e D 0 (by omega)).2 l
    omega
  · have x := (g.short ht e D 1 (by omega)).2 l
    omega
  · have x := (g.short ht e D 2 (by omega)).2 l
    omega
  have x := (g.short ht e D 3 (by omega)).2 l
  omega

theorem run_mid (ht : height H = 3) (l : finrank F (away c T) = 0) (co : Cost H 20) :
    Run mid (front a H T) ((readAt T).comp c) (echoes b H T) := by
  refine g.run co g.full (by rw [g.cb];rfl) (by rw [l];decide)
    (by rw [g.full,l,ht];decide) (fun _ _ => Nat.zero_le _) ?_
  intro e D t p _ out
  have len := g.full
  have d := g.d
  have bound := Checks.price g.toLocal (by omega) e D
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
  · have x := (g.short ht e D 0 (by omega)).1 rfl
    omega
  · have x := bound 1 (by omega)
    omega
  have x := bound 2 (by omega)
  omega

end Wing
end

-- WingDrop
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem cover_size (W : Finset T) (r : ℕ) (d : Change.readRank (front a H T) W ≤ r) :
    W.card + 2 ≤ 2 * 2 ^ r := by
  let h := front a H T
  obtain ⟨R,sub,f,m⟩ := Change.reps h W
  have le : W.image Subtype.val ⊆ original a H T R := by
    intro i hi
    obtain ⟨j,n,rfl⟩ := mem_image.mp hi
    obtain ⟨k,u,s⟩ := m j n
    exact mem_image.mpr ⟨j,mem_biUnion.mpr ⟨k,u,mem_filter.mpr ⟨mem_univ _,fun x => (s x).symm⟩⟩,rfl⟩
  have hi := (card_le_card le).trans (original_size R g.copies).2
  rw [g.full,card_image_of_injective _ Subtype.val_injective] at hi
  have u := Change.tail_size h R
  have v := Change.tail_size h W
  have w := Submodule.finrank_mono (Change.tail_anti (h:=h) sub)
  change Change.readRank h W ≤ r at d
  have := (f.count g.act).trans_le (Nat.pow_le_pow_right (by decide) (show Change.readRank h R ≤ r by omega))
  omega

theorem cut_bounds (W : Finset T) :
    finrank F H ≤ finrank F (Change.tail (front a H T) W) + W.card ∧
    finrank F (Change.tail (front a H T) W) ≤ 2 * height (Change.tail (front a H T) W) := by
  have h := (rectangle _).trans (Nat.mul_le_mul_right _
    ((width_mono (Change.tail_le (front a H T) W)).trans g.width.le))
  have k := ((readAt W).comp (front a H T)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at k
  change Change.readRank (front a H T) W ≤ W.card at k
  have p := Change.tail_size (front a H T) W
  exact ⟨by omega,h⟩

theorem exceptional (ht : height H = 4) (W : Finset T)
    (loss : ∀ i ∈ W, height (Change.tail (front a H T) {i}) < 4) :
    W.card ≤ 6 ∧ (Change.Fresh (front a H T) W → W.card ≤ 3) := by
  let h := front a H T
  have p : Change.readRank h W ≤ 2 := by
    have o : ∀ U ⊆ W, U.card = 0+1 → height (Change.tail h U) < height H := by
      intro U sub one
      obtain ⟨i,rfl⟩ := card_eq_one.mp one
      rw [ht]
      exact loss i (sub (mem_singleton_self _))
    have z := Change.compressed h W 0 o
    have k := Change.tail_size h W
    have j := g.cut_bounds W
    have d := g.d
    unfold h at *
    omega
  have low := g.cover_size W 2 p
  refine ⟨by omega,fun f => ?_⟩
  have := (f.count g.act).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) p)
  omega

end Wing
end

-- WingZero
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem high_zero (ht : height H = 4) (e : Change (front a H T)) (W : Finset T)
    (dim : W.card ≤ finrank F (away (e.back ((readAt T).comp c)) Wᶜ)) : W.card ≤ 3 := by
  let B := e.back ((readAt T).comp c)
  let h := front a H T
  have pay : T.card ≤ 16 + e.spent ((readAt T).comp c) Wᶜ := by
    have d : finrank F (away B Wᶜ) + Wᶜ.card = 16 + e.spent ((readAt T).comp c) Wᶜ := away_rank e _
    rw [card_compl,Fintype.card_coe] at d
    change W.card ≤ finrank F (away B Wᶜ) at dim
    omega
  have cut (i : T) (m : i ∈ W) : height (Change.tail h {i}) < 4 := by
    have q := g.cost_left e Wᶜ {i} (by rw [compl_compl]; exact singleton_subset_iff.mpr m)
    rw [card_singleton] at q
    unfold h
    omega
  apply (g.exceptional ht W cut).2
  intro i j mi mj same
  by_contra ne
  have length : #({i,j} : Finset T) = 2 := card_eq_two.mpr ⟨i,j,ne,rfl⟩
  have sub : ({i,j} : Finset T) ⊆ W := insert_subset_iff.mpr ⟨mi,singleton_subset_iff.mpr mj⟩
  have le : Change.tail h {i} ≤ Change.tail h {i,j} := by
    intro x m
    obtain ⟨z,rfl,p⟩ := Change.tail_iff.mp m
    refine Change.tail_iff.mpr ⟨z,rfl,?_⟩
    intro k mk
    rcases mem_insert.mp mk with rfl|y
    · exact p _ (mem_singleton_self _)
    rw [mem_singleton.mp y]
    exact (same z).symm.trans (p _ (mem_singleton_self _))
  have q := g.cost_left e Wᶜ {i,j} (by rwa [compl_compl])
  have d := g.d
  have r := (g.cut_bounds {i}).1
  have t := (g.cut_bounds {i,j}).2
  rw [card_singleton] at r
  have u := Submodule.finrank_mono le
  unfold h at u
  have := g.at_most_one {i,j} length.le e _ le_rfl (by omega)
  omega

end Wing
end

-- WingPivot
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem pivot (ht : height H = 4) (W : Finset T) (len : 7 ≤ W.card) :
    ∃ i ∈ W, height (Change.tail (front a H T) {i}) = 4 := by
  by_contra! none
  have m := (g.exceptional ht W (fun i hi => by
    have := none i hi
    have := (Eighteen.area (Change.tail (front a H T) {i})).2
    omega)).1
  omega

theorem pivot_pair (W : Finset T) (len : 7 ≤ W.card)
    (loss : ∀ J ⊆ W, J.card = 2 → height (Change.tail (front a H T) J) < 4)
    {i j : T} (mi : i ∈ W) (mj : j ∈ W) (ne : j ≠ i)
    (p : height (Change.tail (front a H T) {i}) = 4) :
    height (Change.tail (front a H T) {j,i}) = 3 := by
  let h := front a H T
  let J : Finset T := {j,i}
  have s : J ⊆ W := insert_subset_iff.mpr ⟨mj,singleton_subset_iff.mpr mi⟩
  have b : J.card = 2 := card_eq_two.mpr ⟨j,i,ne,rfl⟩
  have lo : height (Change.tail h J) < 4 := loss _ s b
  by_contra bad
  change height (Change.tail h J) ≠ 3 at bad
  have n : height (Change.tail h J) ≤ 2 := by omega
  let _ : DecidableEq ↥T := fun _ _ => Classical.propDecidable _
  have le : Change.tail h J ≤ Change.tail h W := by
    intro x mx
    obtain ⟨z,rfl,eq⟩ := Change.tail_iff.mp mx
    refine Change.tail_iff.mpr ⟨z,rfl,?_⟩
    intro k mk
    by_cases ki : k = i
    · exact eq k (by simp [ki,J])
    have y : height (Change.tail h (insert k {i})) < height (Change.tail h {i}) := by
      rw [show height (Change.tail h {i}) = 4 from p]
      exact loss _ (insert_subset_iff.mpr ⟨mk,singleton_subset_iff.mpr mi⟩)
        (card_eq_two.mpr ⟨k,i,ki,rfl⟩)
    have u : Change.tail h (insert k J) = Change.tail h J := by
      by_contra diff
      have drop := Change.tail_spread (s:={i}) (t:=J) (h:=h) (i:=k) (singleton_subset_iff.mpr (by simp [J])) y diff
      have d := g.d
      have t := (g.cut_bounds J).1
      have e := (g.cut_bounds (insert k J)).2
      have a := Change.tail_insert h k J
      unfold h at *
      omega
    have z' : z.val ∈ Change.tail h (insert k J) := by rw [u]; exact Change.tail_iff.mpr ⟨_,rfl,eq⟩
    obtain ⟨z'',r,m⟩ := Change.tail_iff.mp z'
    rw [← show z'' = z from Subtype.ext r]
    exact m k (mem_insert_self _ _)
  have d := Change.tail_size h W
  have e := (g.cut_bounds J).1
  have t := Submodule.finrank_mono le
  unfold h at d t
  have := g.cover_size W 2 (by omega)
  omega

end Wing
end

-- WingImage
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Checks

theorem narrow_line (x : M) (hx : x ∈ K) (w : width K ≤ 1)
    {y z : V} (ny : y ≠ 0) (hit : mv x z = y) : ∀ u, mv x u ∈ F ∙ y := by
  let f : V →ₗ[F] V := ⟨⟨mv x,by intro u v;ext;simp [mv,mul_add,sum_add_distrib]⟩,
    by intro s v;ext;simp [mv,mul_left_comm,mul_sum]⟩
  have le : orth K ≤ f.ker := fun _ h => LinearMap.mem_ker.mpr (mem_orth.mp h x hx)
  have a := Submodule.finrank_mono le
  have b := dims K
  have c := f.finrank_range_add_finrank_ker
  rw [vdim] at c
  change finrank F (orth K) ≤ finrank F f.ker at a
  change finrank F f.range + finrank F f.ker = 4 at c
  have e : F ∙ y = f.range := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨z,hit⟩)
    (by rw [finrank_span_singleton ny];omega)
  intro u
  rw [e]
  exact LinearMap.mem_range_self f _

variable [DecidableEq I] {G : Space} {h : H →ₗ[F] (I → F)} {g : G →ₗ[F] (I → F)} {i j : I}

theorem pair_eval (r : FormulaOn h a g) {x : G}
    (w : g x = Pi.single i 1 + Pi.single j 1) (z : H) (v : V) :
    h z i • col a v i + h z j • col a v j = mv x.val (mv z.val v) := by
  have eq := output r z x v
  rw [w] at eq
  simp only [Pi.add_apply,add_smul,sum_add_distrib] at eq
  simpa [Pi.single_apply,ite_smul] using eq

theorem pivot_live (r : FormulaOn h a g) {x : G}
    (w : g x = Pi.single i 1 + Pi.single j 1) (ne : i ≠ j)
    (ht : height (Change.tail h {j}) = 4) : ∃ v, col a v i ≠ 0 := by
  by_contra! dead
  have e := high_image (y:=x.val) (P:=⊥) ht (by
    intro z v
    let y : H := ⟨_,Change.tail_le _ _ z.property⟩
    have k : h y j = 0 := Change.tail_zero z (mem_singleton_self _)
    exact show mv x.val (mv y.val v) = 0 by rw [← pair_eval r w,dead,k,smul_zero,zero_smul,zero_add])
  have zero : x = 0 := by
    apply Subtype.ext
    ext k l
    have u : mv x.val (unit l) = 0 := e _
    rw [entry] at u
    exact congrFun u k
  have d := congrFun w i
  simp [zero,ne] at d

end Checks
end

-- WingBurst
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

open Checks

theorem burst (h4 : finrank F (away c T) = 0) (e : Change (front a H T)) (D : Finset T)
    (pay : T.card ≤ 16 + e.spent ((readAt T).comp c) D + 1)
    {i j : T} (mi : i ∈ Dᶜ) (mj : j ∈ Dᶜ) (ne : j ≠ i)
    (pi : Pi.single i (1:F) ∉ (e.back ((readAt T).comp c)).range)
    (pj : Pi.single j (1:F) ∉ (e.back ((readAt T).comp c)).range) :
    ∃ x, e.back ((readAt T).comp c) x = Pi.single i (1:F) + Pi.single j 1 := by
  let B := e.back ((readAt T).comp c)
  have length : #({i,j} : Finset T) = 2 := card_eq_two.mpr ⟨i,j,ne.symm,rfl⟩
  have q := g.cost_left e D {i,j} (insert_subset_iff.mpr ⟨mi,singleton_subset_iff.mpr mj⟩)
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show away B ({i,j}ᶜ) ≠ ⊥ from fun z => by
      have l : 0 < finrank F (away B ({i,j}ᶜ)) := by unfold B;omega
      rw [z,finrank_bot] at l
      omega)
  have eq : B x = Pi.single i (B x i) + Pi.single j (B x j) := by
    ext k
    by_cases a : k = i
    · simp [a,ne.symm]
    by_cases b : k = j
    · simp [b,ne]
    simp [a,b,away_iff.mp m k (by simp [a,b])]
  have z : B x ≠ 0 := by
    intro zero
    apply n
    have k : ((readAt T).comp c).ker = ⊥ := Submodule.finrank_eq_zero.mp h4
    exact (e.g.injective.comp (LinearMap.ker_eq_bot.mp k)) (zero.trans (map_zero B).symm)
  rcases binary_scalar (B x i) with u|u <;> rcases binary_scalar (B x j) with v|v <;>
    rw [u,v] at eq
  · exact (z (by simpa using eq)).elim
  · exact (pj ⟨_,by simpa using eq⟩).elim
  · exact (pi ⟨_,by simpa using eq⟩).elim
  exact ⟨_,eq⟩
end Wing
end

-- WingCone
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

open Checks

theorem cone (e : Change (front a H T)) (D : Finset T)
    (pay : T.card ≤ 16 + e.spent ((readAt T).comp c) D + 1)
    (len : 7 ≤ Dᶜ.card)
    {i j : T} (mi : i ∈ Dᶜ) (mj : j ∈ Dᶜ) (ne : j ≠ i)
    (p : height (Change.tail (front a H T) {i}) = 4)
    (v : V) (nz : col (e.f.toLinearMap.comp ((readAt T).comp b)) v i ≠ 0)
    {x : M} (eq : e.back ((readAt T).comp c) x = Pi.single i (1:F) + Pi.single j 1) :
    x ∈ intoP (F ∙ col (e.f.toLinearMap.comp ((readAt T).comp b)) v i) := by
  let B := e.back ((readAt T).comp c)
  let h := front a H T
  let A := e.f.toLinearMap.comp ((readAt T).comp b)
  have funs : FormulaOn h A (B.domRestrict ⊤) :=
    fun z x y => (g.form z x y.val).trans (e.keep z (readAt T (b x)) (readAt T (c y.val))).symm
  have len3 := g.pivot_pair Dᶜ len (by
    intro J sub l
    have := g.cost_left e D J sub
    omega) mi mj ne p
  have ht : width (away B ({j,i}ᶜ)) ≤ 1 := by
    have := g.cost_left e D {j,i} (insert_subset_iff.mpr ⟨mj,singleton_subset_iff.mpr mi⟩)
    unfold B
    omega
  have dim : finrank F (Change.tail h {j,i}) ≤ 4 := by
    have strict : Change.tail h {j,i} < Change.tail h {i} := lt_of_le_of_ne
      (Change.tail_anti (singleton_subset_iff.mpr (by simp))) (by
        intro e
        change height (Change.tail h {j,i}) = _ at len3
        rw [e,p] at len3;omega)
    have n : Change.tail h {i} < H := by
      apply lt_of_le_of_ne (Change.tail_le _ _)
      intro z
      obtain ⟨y,k⟩ := g.act i
      obtain ⟨y',d,m⟩ := Change.tail_iff.mp (show y.val ∈ Change.tail h {i} by rw [z]; exact y.property)
      exact k ((show y = y' from Subtype.ext d.symm) ▸ m i (mem_singleton_self _))
    have := Submodule.finrank_lt_finrank_of_lt strict
    have := Submodule.finrank_lt_finrank_of_lt n
    have := g.d
    omega
  have out : ¬Change.tail h {j} ≤ Change.tail h {j,i} := by
    intro sub
    have := Submodule.finrank_mono sub
    have l := (g.cut_bounds {j}).1
    rw [card_singleton] at l
    have := g.d
    unfold h at *
    omega
  obtain ⟨z,m,k⟩ := Set.not_subset.mp out
  obtain ⟨u,rfl,y⟩ := Change.tail_iff.mp m
  have one : h u i = 1 := (binary_scalar _).resolve_left (fun e => k
    (Change.tail_iff.mpr ⟨u,rfl,by
      intro r t
      rcases mem_insert.mp t with rfl|r
      · exact y _ (mem_singleton_self _)
      rwa [mem_singleton.mp r]⟩))
  have hit := pair_eval funs (i:=i) (j:=j) (x:=⟨x,trivial⟩) eq u v
  rw [one,y _ (mem_singleton_self _),one_smul,zero_smul,add_zero] at hit
  have mem : x ∈ away B ({j,i}ᶜ) := by
    apply away_iff.mpr
    change ∀ k ∈ ({j,i} : Finset T)ᶜ, e.back ((readAt T).comp c) x k = 0
    rw [eq]
    intro k n
    simp at n
    simp [n.1,n.2]
  have a := narrow_line _ mem ht nz hit.symm
  refine ⟨fun j => ⟨mv x (unit j),a _⟩,?_⟩
  ext u j
  exact congrFun (Costing.entry x j) u

end Wing
end

-- WingFan
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

open Checks

theorem fan (e : Change (front a H T)) (U : Finset T)
    (five : U.card = 5) {i : T} (mi : i ∈ U)
    {v : V} (nv : v ≠ 0)
    (lift : ∀ j ∈ U, j ≠ i → ∃ x ∈ intoP (F ∙ v),
      e.back ((readAt T).comp c) x = Pi.single i (1:F) + Pi.single j 1) : False := by
  let B := e.back ((readAt T).comp c)
  let K := away B Uᶜ ⊓ intoP (F ∙ v)
  have h : height K ≤ 1 := (height_mono (show K ≤ intoP (F ∙ v) from inf_le_right)).trans
    ((intoP_height _).trans_eq (finrank_span_singleton nv))
  have d : 4 ≤ finrank F K := by
    have t : (U.erase i).card = 4 := by rw [card_erase_of_mem mi,five]
    apply t.ge.trans
    apply Edge.Star.independent B
    intro j m
    obtain ⟨n,mj⟩ := mem_erase.mp m
    obtain ⟨x,mx,r⟩ := lift j mj n
    change B x = _ at r
    refine ⟨x,⟨away_iff.mpr ?_,mx⟩,?_⟩
    · intro k nk
      rw [r]
      have ki : k ≠ i := fun u => mem_compl.mp nk (u.symm ▸ mi)
      have kj : k ≠ j := fun u => mem_compl.mp nk (u.symm ▸ mj)
      simp [ki,kj]
    intro k nk
    have a := (mem_erase.mp nk).1
    rw [r]
    simp [a,Pi.single_apply]
  let R := T \ original a H T U
  have fit : Fits c K Rᶜ := by
    intro x m i ni
    exact fit_back (c:=c) e U _ m.1 _ (by simpa [R] using ni)
  have co := fits_flip fit
  obtain ⟨y,ny,Q,q,f⟩ := row_rep (rev K) h (by rw [dim_rev];omega)
  rw [dim_rev] at q
  have s := (NextFull.full24 g.eq.cycle.reverse g.n y ny).1 Q
    (le_antisymm (Submodule.finrank_le _ |>.trans vdim.le) (d.trans q.ge)) _ (fun z => co _ (f z))
  have m := (original_size U g.copies).2
  rw [g.full,five] at m
  unfold R at s
  rw [card_compl,card_sdiff_of_subset (orig_sub _),g.full] at s
  have := g.n
  omega

end Wing
end

-- WingOne
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

open Checks

theorem high_one (ht : height H = 4) (l : finrank F (away c T) = 0)
    (e : Change (front a H T)) (D : Finset T)
    (pay : T.card ≤ 16 + e.spent ((readAt T).comp c) D + 1) : Dᶜ.card ≤ 7 := by
  by_contra! len
  let h := front a H T
  let B := e.back ((readAt T).comp c)
  let A := e.f.toLinearMap.comp ((readAt T).comp b)
  let R := Dᶜ.filter fun i => Pi.single i 1 ∈ B.range
  have small : R.card ≤ 3 := by
    apply g.high_zero ht e
    apply Edge.Star.independent B
    intro i hi
    obtain ⟨x,ex⟩ := (mem_filter.mp hi).2
    refine ⟨x,away_iff.mpr ?_,?_⟩
    · intro j nj
      change B x j = 0
      have ne : j ≠ i := fun eq => mem_compl.mp nj (eq.symm ▸ hi)
      simp [ex,ne]
    intro j _
    simp [ex,Pi.single_apply]
  let N := Dᶜ \ R
  have many : 5 ≤ N.card := by
    unfold N
    rw [card_sdiff_of_subset (show R ⊆ Dᶜ from filter_subset _ _)]
    omega
  obtain ⟨i,mi,p⟩ := g.pivot ht Dᶜ (by omega)
  obtain ⟨k,mk,p'⟩ := g.pivot ht (Dᶜ.erase i) (by rw [card_erase_of_mem mi];omega)
  obtain ⟨ki,km⟩ := mem_erase.mp mk
  have non (j : T) (mj : j ∈ Dᶜ) (q : height (Change.tail h {j}) = 4) :
      Pi.single j 1 ∉ B.range := by
    rintro ⟨x,t⟩
    have m : x ∈ away B ({j}ᶜ) := by
      apply away_iff.mpr
      rw [t]
      intro i ni
      simp at ni
      simp [ni]
    have n : x ≠ 0 := by
      intro eq
      have := congrFun t j
      simp [eq] at this
    have low := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
    rw [finrank_span_singleton n] at low
    have u := g.cost_left e D {j} (singleton_subset_iff.mpr mj)
    unfold h at q
    unfold B at low
    omega
  have ni := non i mi p
  obtain ⟨x,eq⟩ := g.burst l e D pay mi km ki ni (non k km p')
  have funs : FormulaOn h A (B.domRestrict ⊤) :=
    fun z x y => (g.form z x y.val).trans (e.keep z (readAt T (b x)) (readAt T (c y.val))).symm
  obtain ⟨v,nz⟩ := pivot_live funs (x:=⟨x,trivial⟩) (i:=i) (j:=k) eq ki.symm p'
  have mem : i ∈ N := mem_sdiff.mpr ⟨mi,fun x => ni (mem_filter.mp x).2⟩
  obtain ⟨U,iu,un,len5⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr mem)
    (by rw [card_singleton]; decide) many
  apply g.fan e U len5 (singleton_subset_iff.mp iu) nz
  intro j mj ne
  obtain ⟨jm,tj⟩ := mem_sdiff.mp (un mj)
  obtain ⟨y,t⟩ := g.burst l e D pay mi jm ne ni (fun u => tj (mem_filter.mpr ⟨jm,u⟩))
  exact ⟨y,g.cone e D pay (by omega) mi jm ne p v nz t,t⟩

end Wing
end

-- WingNoCore
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem no_core (e : Change (front a H T)) (D : Finset T)
    (all : finrank F (e.inside (echoes b H T) D) = 6)
    (len : 12 ≤ Dᶜ.card)
    (small : height (Change.tail (front a H T) Dᶜ) ≤ 1) :
    finrank F (Change.tail (front a H T) Dᶜ) ≤ 1 := by
  by_contra! big
  let R := T \ original a H T Dᶜ
  let K := Change.tail (front a H T) Dᶜ
  obtain ⟨U,s,p⟩ := trim (g.tail_fit Dᶜ)
  have fit : Fits a K U := fun _ m => on_actual s ⟨_,m⟩
  have le := in_short fit
  have h := (rectangle K).trans (Nat.mul_le_mul_left _ small)
  change 1 < finrank F K at big
  have w : 2 ≤ width (part a U) := le_trans (by omega) (width_mono le)
  have sub : U ⊆ Sᶜ := p.trans (sdiff_subset.trans g.sub)
  obtain ⟨k,l⟩ := g.env.column sub s w big small
  have m := card_le_card p
  rw [card_sdiff_of_subset (orig_sub _),g.full] at m
  have n := (original_size Dᶜ g.copies).1
  have size : (original a H T Dᶜ).card = Dᶜ.card := by omega
  have eq : U = R := eq_of_subset_of_card_le p (by rw [card_sdiff_of_subset (orig_sub _),g.full];omega)
  have sat : original a H T Dᶜ = Dᶜ.image Subtype.val := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [size,card_image_of_injective _ Subtype.val_injective])
    intro i mi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp mi
    exact mem_image.mpr ⟨v,mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩,rfl⟩
  have dim := g.dim
  have cb := g.cb
  have inside : echoes b H T ≤ e.inside (echoes b H T) D :=
    (Submodule.eq_of_le_of_finrank_le (show e.inside (echoes b H T) D ≤ _ from
      fun _ z => (Change.inside_iff.mp z).1) (by omega)).ge
  have away' : away b U ≤ away b T := by
    intro x hx
    have y := g.env.confined sub w hx
    rw [← g.env.packed g.away_eq.le g.width] at y
    obtain ⟨v,rfl⟩ := y
    let y := readAt T (b (pack H v))
    have t := (Change.inside_iff.mp (inside (show y ∈ echoes b H T from ⟨v,rfl⟩))).2
    apply away_iff.mpr
    intro i mi
    by_contra nz
    let j : T := ⟨i,mi⟩
    obtain ⟨r,v',nr⟩ := e.left y j nz
    have z : j.val ∈ original a H T Dᶜ := by
      by_contra bad
      exact nz (away_iff.mp hx i (by rw [eq];exact mem_sdiff.mpr ⟨mi,bad⟩))
    rw [sat] at z
    obtain ⟨k,mk,nk⟩ := mem_image.mp z
    have kk : k = j := Subtype.ext nk
    have rr : r.val ∈ original a H T Dᶜ := mem_image.mpr ⟨r,mem_biUnion.mpr
      ⟨j,kk ▸ mk,mem_filter.mpr ⟨mem_univ _,v'⟩⟩,rfl⟩
    rw [sat] at rr
    obtain ⟨i,ii,ii'⟩ := mem_image.mp rr
    have ri : i = r := Subtype.ext ii'
    exact nr (t r (mem_compl.mp (ri ▸ ii)))
  have z := l (by omega)
  have := Submodule.finrank_mono away'
  omega

end Wing
end

-- WingDouble
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Change

omit [Fintype I] in
theorem spread_limit {h : H →ₗ[F] (I → F)} {R U W : Finset I}
    (ru : R ⊆ U) (uw : U ⊆ W)
    (sat : ∀ i ∈ W, i ∉ R → height (tail h (insert i R)) < height (tail h R)) :
    finrank F (tail h U) + height (tail h W) ≤
      finrank F (tail h W) + height (tail h U) := by
  suffices aux : ∀ t, t ⊆ W → finrank F (tail h U) + height (tail h (U ∪ t)) ≤
      finrank F (tail h (U ∪ t)) + height (tail h U) by
    have y := aux W (Subset.refl _)
    rwa [union_eq_right.mpr uw] at y
  intro t
  induction t using Finset.induction_on with
  | empty => intro; rw [union_empty]
  | @insert i t hi ih =>
    intro m
    obtain ⟨mi,mt⟩ := insert_subset_iff.mp m
    have k := ih mt
    rw [union_insert]
    by_cases h' : i ∈ R
    · rw [insert_eq_of_mem (mem_union_left t (ru h'))]
      exact k
    by_cases eq : tail h (insert i (U ∪ t)) = tail h (U ∪ t)
    · rwa [eq]
    have := tail_spread (ru.trans subset_union_left) (sat _ mi h') eq
    have := tail_insert h i (U ∪ t)
    omega

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem two_pivots (ht : height H = 4)
    (e : Change (front a H T)) (D : Finset T)
    (all : finrank F (e.inside (echoes b H T) D) = 6)
    (len : 12 ≤ Dᶜ.card) (pay : T.card ≤ 16 + e.spent ((readAt T).comp c) D + 2) :
    ∃ R ⊆ Dᶜ, R.card = 2 ∧ height (tail (front a H T) R) = 4 ∧
       ∀ k ∈ Dᶜ, k ∉ R → height (tail (front a H T) (insert k R)) = 3 ∧
         finrank F (tail (front a H T) (insert k R)) = 3 := by
  let h := front a H T
  let W := Dᶜ
  have y := g.cost_left e D W (Subset.refl _)
  have z := g.d
  have s : height (tail (front a H T) Dᶜ) ≤ 1 := by
    unfold W at *
    omega
  have n := g.no_core e D all len s
  have o : finrank F (tail h W) ≤ height (tail h W) := by
    have := (g.cut_bounds W).2
    unfold h W at *
    omega
  have pair : ∃ R ⊆ W, R.card = 2 ∧ height (tail h R) = 4 := by
    by_contra! no
    have x := compressed h W 1 (by
      intro q sub card
      have := no q sub card
      have := (Eighteen.area (tail h q)).2
      omega)
    have := tail_size h W
    omega
  obtain ⟨R,r,l,t⟩ := pair
  refine ⟨R,r,l,t,?_⟩
  intro k m nk
  let J := insert k R
  let _ : DecidableEq ↥T := fun _ _ => Classical.propDecidable _
  have sat (j : T) (mj : j ∈ W) (nj : j ∉ R) :
      height (tail h (insert j R)) < height (tail h R) := by
    have v := g.cost_left e D (insert j R) (insert_subset_iff.mpr ⟨mj,r⟩)
    rw [card_insert_of_notMem nj,l] at v
    unfold h at *
    omega
  have a := spread_limit (W:=W) (subset_insert k R) (insert_subset_iff.mpr ⟨m,r⟩) sat
  have b := (g.cut_bounds (insert k R)).1
  rw [card_insert_of_notMem nk,l] at b
  have c := sat k m nk
  have d : height (tail h (insert k R)) = 3 := by
    unfold h at *
    omega
  have q : finrank F (tail h (insert k R)) = 3 := by unfold h at *;omega
  have eq : J = insert k R := by unfold J;congr 2; exact Subsingleton.elim _ _
  change height (tail h J) = 3 ∧ finrank F (tail h J) = 3
  rw [eq]; exact ⟨d,q⟩

end Wing
end

-- WingTent
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks
open Change

structure Tent (g : Wing a b c u P S T H) (e : Change (front a H T))
    (p q : T) (U : Finset T) where
  ne : p ≠ q
  big : 10 ≤ U.card
  np : p ∉ U
  nq : q ∉ U
  x : T → M
  one : ∀ i ∈ U, e.back ((readAt T).comp c) (x i) i = 1
  off : ∀ i ∈ U, onSet {i,p,q} (e.back ((readAt T).comp c) (x i))
  dir : ∀ i ∈ U, ∀ k ∈ ({i,p,q} : Finset T), ∀ v,
    e.back ((readAt T).comp c) (x i) k = 1 →
    ∀ t, col (e.f.toLinearMap.comp ((readAt T).comp b)) v k ≠ 0 →
      mv (x i) t ∈ F ∙ col (e.f.toLinearMap.comp ((readAt T).comp b)) v k

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem spread_dir (e : Change (front a H T))
    (D J : Finset T) (sub : J ⊆ Dᶜ)
    (three : J.card = 3)
    (ht : height (tail (front a H T) J) = 3)
    (d : finrank F (tail (front a H T) J) = 3)
    {x : M} (off : onSet J (e.back ((readAt T).comp c) x))
    (k : T) (mk : k ∈ J) (v : V)
    (one : e.back ((readAt T).comp c) x k = 1) (t : V)
    (nz : col (e.f.toLinearMap.comp ((readAt T).comp b)) v k ≠ 0) :
    mv x t ∈ F ∙ col (e.f.toLinearMap.comp ((readAt T).comp b)) v k := by
  let B := e.back ((readAt T).comp c)
  let h := front a H T
  let A := e.f.toLinearMap.comp ((readAt T).comp b)
  let f := (readAt J).comp h
  have eq : f.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have a := tail_size (front a H T) J
    have d6 := g.d
    change finrank F f.range + _ = _ at a
    rw [finrank_pi,Fintype.card_coe]
    omega
  let r : J → F := Pi.single ⟨k,mk⟩ 1
  obtain ⟨z,bz⟩ := (show r ∈ f.range by rw [eq];trivial)
  have funs : FormulaOn h A (B.domRestrict ⊤) :=
    fun z x y => (g.form z x y.val).trans (e.keep z (readAt T (b x)) (readAt T (c y.val))).symm
  have good : mv x (mv z.val v) = col A v k := by
    have a := output funs z ⟨x,trivial⟩ v
    change ∑ i, B x i • h z i • col A v i = mv x (mv z.val v) at a
    rw [← a,sum_eq_single k]
    · have m : h z k = 1 := (congrFun bz ⟨k,mk⟩).trans (Pi.single_eq_same _ _)
      change B x k = 1 at one
      rw [m,one,one_smul,one_smul]
    · intro j _ ne
      by_cases mj : j ∈ J
      · have y : h z j = 0 := (congrFun bz ⟨j,mj⟩).trans
          (Pi.single_eq_of_ne (fun d => ne (congrArg Subtype.val d)) _)
        rw [y,zero_smul,smul_zero]
      rw [show B x j = 0 from off _ mj,zero_smul]
    simp
  have xk : x ∈ away B Jᶜ := away_iff.mpr (fun i m => off i (mem_compl.mp m))
  have w : width (away B Jᶜ) ≤ 1 := by
    have := g.cost_left e D J sub
    unfold B
    omega
  exact narrow_line _ xk w nz good t

end Wing
end

-- WingPitch
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks
open Change

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem pitch (ht : height H = 4)
    (e : Change (front a H T)) (D : Finset T)
    (all : finrank F (e.inside (echoes b H T) D) = 6)
    (len : 12 ≤ Dᶜ.card) (pay : T.card ≤ 16 + e.spent ((readAt T).comp c) D + 2) :
    ∃ p q U, Nonempty (Tent g e p q U) := by
  obtain ⟨R,sub,sz,keep,drop⟩ := g.two_pivots ht e D all len pay
  obtain ⟨p,q,n,rfl⟩ := card_eq_two.mp sz
  let R : Finset T := {p,q}
  let U := Dᶜ \ R
  let B := e.back ((readAt T).comp c)
  have k : away B Rᶜ = ⊥ := by
    have := g.cost_left e D {p,q} sub
    apply Submodule.finrank_eq_zero.mp
    unfold B R
    omega
  have lift (i : T) (m : i ∈ U) : ∃ x, B x i = 1 ∧ onSet (insert i R) (B x) := by
    obtain ⟨mi,ni⟩ := mem_sdiff.mp m
    have h := g.cost_left e D (insert i R) (insert_subset_iff.mpr ⟨mi,sub⟩)
    rw [card_insert_of_notMem ni] at h
    have z : R.card = 2 := sz
    obtain ⟨x,t,u⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show away B (insert i R)ᶜ ≠ ⊥ from fun a => by
        have d : 0 < finrank F (away B (insert i R)ᶜ) := by unfold B;omega
        rw [a,finrank_bot] at d
        omega)
    have off : onSet (insert i R) (B x) := fun j a => away_iff.mp t j (mem_compl.mpr a)
    refine ⟨x,(binary_scalar _).resolve_left ?_,off⟩
    intro eq
    apply u
    exact show x ∈ (⊥ : Space) from k ▸ away_iff.mpr (fun j a => by
      by_cases d : j = i
      · rwa [d]
      exact off _ (fun m => mem_compl.mp a ((mem_insert.mp m).resolve_left d)))
  choose! x good using lift
  refine ⟨p,q,U,⟨⟨n,?_,?_,?_,x,fun i hi => (good i hi).1,fun i hi => (good i hi).2,?_⟩⟩⟩
  · unfold U R
    rw [card_sdiff_of_subset sub]
    omega
  · simp [U,R]
  · simp [U,R]
  intro i m
  obtain ⟨mi,ni⟩ := mem_sdiff.mp m
  obtain ⟨u,v⟩ := drop i mi ni
  have t : (insert i R).card = 3 := by rw [card_insert_of_notMem ni,show R.card=2 from sz]
  exact g.spread_dir e D (insert i R) (insert_subset_iff.mpr ⟨mi,sub⟩) t u v (good i m).2

end Wing
end

-- WingSilent
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks Change

namespace Tent
variable {g : Wing a b c u P S T H} {e : Change (front a H T)} {p q : T} {L U : Finset T}
variable (t : Tent g e p q U)

abbrev msg (_ : Tent g e p q U) (k : T) (v : V) := col (e.f.toLinearMap.comp ((readAt T).comp b)) v k
def Live (k : T) : Prop := ∃ v : V, t.msg k v ≠ 0
abbrev coeff (i k : T) := e.back ((readAt T).comp c) (t.x i) k
def free (i : T) : Prop := (t.Live p → t.coeff i p = 0) ∧ (t.Live q → t.coeff i q = 0)

theorem spread {i : T} (mi : i ∈ U) (j : T) (nj : j ∉ ({i,p,q} : Finset T)) :
    t.coeff i j = 0 := t.off i mi j nj

theorem unit_action {i : T} (mi : i ∈ U) (s : t.free i) (z : H)
    (off : front a H T z i = 0) (v : V) : mv (t.x i) (mv z.val v) = 0 := by
  let B := e.back ((readAt T).comp c)
  let h := front a H T
  let A := e.f.toLinearMap.comp ((readAt T).comp b)
  have funs : FormulaOn h A (B.domRestrict ⊤) :=
    fun z x y => (g.form z x y.val).trans (e.keep z (readAt T (b x)) (readAt T (c y.val))).symm
  have u := output funs z ⟨t.x i,trivial⟩ v
  change ∑ j, t.coeff i j • front a H T z j • t.msg j v = mv (t.x i) (mv z.val v) at u
  rw [← u]
  apply sum_eq_zero
  intro j _
  by_cases d : j ∈ ({i,p,q} : Finset T)
  · by_cases k : t.msg j v = 0
    · rw [k,smul_zero,smul_zero]
    have live : t.Live j := ⟨v,k⟩
    simp at d
    rcases d with rfl|rfl|rfl
    · rw [off,zero_smul,smul_zero]
    · rw [s.1 live,zero_smul]
    rw [s.2 live,zero_smul]
  rw [t.spread mi _ d,zero_smul]

theorem free_drop {i : T} (mi : i ∈ U) (s : t.free i) :
    height (tail (front a H T) {i}) < 4 := by
  by_contra! ge
  have eq := le_antisymm (Eighteen.area _).2 ge
  have z := high_image (y:=t.x i) (P:=⊥) eq (by
    intro z v
    exact t.unit_action mi s (Submodule.inclusion (tail_le _ _) z) (tail_zero z (mem_singleton_self _)) v)
  have x : t.x i = 0 := by
    ext j k
    have m : mv (t.x i) (unit k) = 0 := z _
    rw [entry] at m
    exact congrFun m j
  have y := t.one i mi
  simp [x] at y

end Tent
end

-- WingRows
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks Change
namespace Tent
variable {g : Wing a b c u P S T H} {e : Change (front a H T)} {p q : T} {L U : Finset T}
variable (t : Tent g e p q U)
include t

theorem select (sub : L ⊆ U) {K : Space} (collect : ∀ i ∈ L, t.x i ∈ K) :
    L.card ≤ finrank F K := by
  apply Edge.Star.independent (e.back ((readAt T).comp c))
  intro i mi
  refine ⟨_,collect i mi,?_⟩
  intro j mj
  split
  · rename_i h; rw [h]; exact t.one _ (sub mi)
  rename_i n
  exact t.spread (sub mi) _ (by
    simp [n,show j ≠ p from fun d => t.np (d ▸ sub mj),show j ≠ q from fun d => t.nq (d ▸ sub mj)])

theorem plane (ht : height H = 4) (sub : L ⊆ U) (free : ∀ i ∈ L, t.free i) :
    let K := Submodule.span F (t.x '' (↑L : Set T))
    width K ≤ 2 := by
  intro K
  let h := front a H T
  have drop : ∀ J ⊆ L, J.card = 0+1 → height (tail h J) < height H := by
    intro J s l
    obtain ⟨k,rfl⟩ := card_eq_one.mp l
    rw [ht]
    have m := singleton_subset_iff.mp s
    exact t.free_drop (sub m) (free _ m)
  have lim := Change.compressed h L 0 drop
  have d := tail_size h L
  have six := g.d
  have b := (g.cut_bounds L).2
  have low : 2 ≤ height (tail h L) := by unfold h at *;omega
  have z : height (tail h L) ≤ finrank F (orth K) := by
    apply height_le
    intro y m v
    obtain ⟨z,rfl,n⟩ := tail_iff.mp m
    apply mem_orth.mpr
    intro x hx
    have co : K ≤ (Rect.atCol (mv z.val v)).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,mi,rfl⟩
      exact LinearMap.mem_ker.mpr (t.unit_action (sub mi) (free _ mi) _ (n _ mi) v)
    exact LinearMap.mem_ker.mp (co hx)
  have := dims K
  omega

end Tent
end

-- WingRemainder
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks Change
namespace Tent
variable {g : Wing a b c u P S T H} {e : Change (front a H T)} {p q : T} {L U : Finset T}
variable (t : Tent g e p q U)
include t

theorem few_free (ht : height H = 4) (sub : L ⊆ U) (f : ∀ i ∈ L, t.free i) :
    L.card ≤ 4 := by
  let h := front a H T
  obtain ⟨R,r,fr,all⟩ := Change.reps h L
  have small := (g.exceptional ht R (fun i hi => t.free_drop (sub (r hi)) (f _ (r hi)))).2 fr
  let J := insert p (insert q R)
  let W := Tᶜ ∪ original a H T J
  have cap : W.card ≤ 22 := by
    have d := card_union_le Tᶜ (original a H T J)
    have a := (original_size J g.copies).2
    have x : J.card ≤ (insert q R).card + 1 := card_insert_le _ _
    have y := card_insert_le q R
    have m := g.n
    rw [card_compl,g.full] at d
    rw [g.full] at a
    unfold W
    omega
  let K := Submodule.span F (t.x '' (↑L : Set T))
  have sz : L.card ≤ finrank F K := t.select sub fun i m => Submodule.subset_span ⟨i,m,rfl⟩
  have fit : Fits c K W := by
    have l : K ≤ away c Wᶜ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,mi,rfl⟩
      let X : Finset T := {i,p,q}
      have n : t.x i ∈ away (e.back ((readAt T).comp c)) Xᶜ :=
        away_iff.mpr fun j k => t.off _ (sub mi) _ (mem_compl.mp k)
      have a : original a H T X ⊆ original a H T J := by
        obtain ⟨k,mk,u⟩ := all i mi
        intro j mj
        obtain ⟨j,my,rfl⟩ := mem_image.mp mj
        unfold clusters at my
        obtain ⟨l,ml,b⟩ := mem_biUnion.mp my
        refine mem_image.mpr ⟨j,?_,rfl⟩
        simp [X] at ml
        rcases ml with rfl|rfl|rfl
        · apply mem_biUnion.mpr
          exact ⟨k,by simp [J,mk],mem_filter.mpr ⟨mem_univ _,fun z =>
            (u z).symm.trans ((mem_filter.mp b).2 z)⟩⟩
        · exact mem_biUnion.mpr ⟨l,by simp [J],b⟩
        exact mem_biUnion.mpr ⟨l,by simp [J],b⟩
      apply away_iff.mpr
      intro k mk
      exact fit_back e X _ n k (fun d => mem_compl.mp mk (union_subset_union (Subset.refl _) a d))
    intro x mx j nj
    exact away_iff.mp (l mx) j (mem_compl.mpr nj)
  by_contra! bad
  have := g.env.toReady.cycle.cycle.five fit (.inl (t.plane ht sub f)) (by omega)
  omega

end Tent
end

-- WingColored
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks Change
namespace Tent
variable {g : Wing a b c u P S T H} {e : Change (front a H T)} {p q : T} {L U : Finset T}
variable (t : Tent g e p q U)
include t

def laneSet (s : Tent g e p q U) (k : T) : Finset T :=
  U.filter fun i => s.Live k ∧ s.coeff i k = 1

theorem exclusive (ht : height H = 4)
    (lp : t.Live p) (lq : t.Live q)
    (sub : L ⊆ U) (f : ∀ i ∈ L, t.free i) : L.card ≤ 3 := by
  apply g.high_zero ht e
  apply t.select sub
  intro i mi
  apply away_iff.mpr
  intro j nj
  by_cases o : j ∈ ({i,p,q} : Finset T)
  · simp at o
    rcases o with eq|eq|eq
    · exact (mem_compl.mp nj (eq.symm ▸ mi)).elim
    · rw [eq]; exact (f _ mi).1 lp
    rw [eq];exact (f _ mi).2 lq
  exact t.spread (sub mi) _ o

theorem contained {k : T} (mk : k = p ∨ k = q) {v : V} (nv : t.msg k v ≠ 0)
    {i : T} (mi : i ∈ t.laneSet k) :
    t.x i ∈ intoP (F ∙ t.msg k v) := by
  obtain ⟨h,_,l⟩ := mem_filter.mp mi
  have d := t.dir _ h k (by simp [mk]) v l
  refine ⟨fun j => ⟨mv (t.x i) (unit j),d _ nv⟩,?_⟩
  ext u j
  exact congrFun (Costing.entry (t.x i) j) u

theorem four {k : T} (mk : k = p ∨ k = q) : (t.laneSet k).card ≤ 4 := by
  by_cases m : (t.laneSet k).Nonempty
  · obtain ⟨i,mi⟩ := m
    obtain ⟨v,nv⟩ := (mem_filter.mp mi).2.1
    have d := t.select (show t.laneSet k ⊆ U from filter_subset _ _)
      (fun _ n => t.contained mk nv n)
    simpa [intoP_dim,finrank_span_singleton nv] using d
  rw [not_nonempty_iff_eq_empty.mp m,card_empty]
  decide

theorem overlap (m : (t.laneSet p ∩ t.laneSet q).Nonempty) :
    (t.laneSet p ∪ t.laneSet q).card ≤ 4 := by
  obtain ⟨i,mi⟩ := m
  obtain ⟨a,b⟩ := mem_inter.mp mi
  obtain ⟨v,nv⟩ := (mem_filter.mp a).2.1
  obtain ⟨w,nw⟩ := (mem_filter.mp b).2.1
  have n : t.x i ≠ 0 := by
    intro e
    have := t.one _ (mem_filter.mp a).1
    simp [e] at this
  obtain ⟨j,hj⟩ : ∃ j, mv (t.x i) j ≠ 0 := by
    by_contra! o
    apply n
    ext x y
    have := o (unit y)
    rw [entry] at this
    exact congrFun this x
  have l := t.dir i (mem_filter.mp a).1 p (by simp) v (mem_filter.mp a).2.2 j nv
  have r := t.dir i (mem_filter.mp a).1 q (by simp) w (mem_filter.mp b).2.2 j nw
  have z : t.msg p v = t.msg q w := ((on_line l).resolve_left hj).symm.trans
    ((on_line r).resolve_left hj)
  have d := t.select (show t.laneSet p ∪ t.laneSet q ⊆ U from
    union_subset (filter_subset _ _) (filter_subset _ _)) (K:=intoP (F ∙ t.msg p v)) (by
      intro x hx
      rcases mem_union.mp hx with x|x
      · exact t.contained (.inl rfl) nv x
      rw [z]
      exact t.contained (.inr rfl) nw x)
  simpa [intoP_dim,finrank_span_singleton nv] using d

end Tent
end

-- WingUnmixed
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

open Checks Change
namespace Tent
variable {g : Wing a b c u P S T H} {e : Change (front a H T)} {p q : T} {L U : Finset T}
variable (t : Tent g e p q U)
include t

theorem three {k j : T} (mk : k = p ∧ j = q ∨ k = q ∧ j = p)
    (lj : t.Live j)
    (d : ∀ i ∈ t.laneSet k, i ∉ t.laneSet j) : (t.laneSet k).card ≤ 3 := by
  by_contra! l
  have casek : k = p ∨ k = q := by tauto
  have r := t.four casek
  have n : k ∉ U := casek.elim (fun a => by rw [a];exact t.np) (fun a => by rw [a];exact t.nq)
  have out : k ∉ t.laneSet k := fun h => n (mem_filter.mp h).1
  have size : (insert k (t.laneSet k)).card = 5 := by rw [card_insert_of_notMem out];omega
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (t.laneSet k).card by omega)
  obtain ⟨v,nv⟩ := (mem_filter.mp mi).2.1
  apply g.fan e _ size (mem_insert_self _ _) nv
  intro i m ni
  have mi := (mem_insert.mp m).resolve_left ni
  obtain ⟨u,_,a⟩ := mem_filter.mp mi
  have z := (binary_scalar (t.coeff i j)).resolve_right
    (fun b => d i mi (mem_filter.mpr ⟨u,lj,b⟩))
  refine ⟨t.x i,t.contained casek nv mi,?_⟩
  ext l
  by_cases lk : l = k
  · rw [lk]
    change t.coeff i k = _
    simp [a,ni.symm]
  by_cases li : l = i
  · rw [li]
    simp [t.one i u,ni]
  have eq : t.coeff i l = 0 := by
    by_cases lj : l = j
    · rwa [lj]
    apply t.spread u
    simp only [mem_insert,mem_singleton]
    rcases mk with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
  change t.coeff i l = _
  simp [eq,lk,li]

theorem impossible (ht : height H = 4) : False := by
  let L := U \ (t.laneSet p ∪ t.laneSet q)
  have sub : L ⊆ U := sdiff_subset
  have f (i : T) (m : i ∈ L) : t.free i := by
    obtain ⟨mi,n⟩ := mem_sdiff.mp m
    constructor
    · intro z
      exact (binary_scalar _).resolve_right
        (fun b => n (mem_union_left _ (mem_filter.mpr ⟨mi,z,b⟩)))
    intro z
    exact (binary_scalar _).resolve_right
      (fun b => n (mem_union_right _ (mem_filter.mpr ⟨mi,z,b⟩)))
  have low := t.big
  have cap := t.few_free ht sub f
  have n : L.card = U.card - (t.laneSet p ∪ t.laneSet q).card :=
    card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  have wide := card_union_le (t.laneSet p) (t.laneSet q)
  have p4 := t.four (.inl rfl)
  have q4 := t.four (.inr rfl)
  by_cases o : (t.laneSet p ∩ t.laneSet q).Nonempty
  · have := t.overlap o
    omega
  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < (t.laneSet p).card by omega)
  obtain ⟨j,mj⟩ := card_pos.mp (show 0 < (t.laneSet q).card by omega)
  have lp := (mem_filter.mp mi).2.1
  have lq := (mem_filter.mp mj).2.1
  have := t.three (.inl ⟨rfl,rfl⟩) lq (fun i x y => o ⟨i,mem_inter.mpr ⟨x,y⟩⟩)
  have := t.three (.inr ⟨rfl,rfl⟩) lp (fun i x y => o ⟨i,mem_inter.mpr ⟨y,x⟩⟩)
  have := t.exclusive ht lp lq sub f
  omega

end Tent
end

-- WingHigh
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem run_high (ht : height H = 4) (l : finrank F (away c T) = 0) (co : Cost H 22) :
    Run high (front a H T) ((readAt T).comp c) (echoes b H T) := by
  refine g.run co g.full (by rw [g.cb];rfl) (by rw [l];decide)
    (by rw [g.full,l,ht];decide) (fun _ _ => Nat.zero_le _) ?_
  intro e D t p all out
  have len := g.full
  have rest := card_compl D
  rw [Fintype.card_coe] at rest
  rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
  · have k : finrank F (away (e.back ((readAt T).comp c)) D) + D.card =
      16 + e.spent ((readAt T).comp c) D := away_rank e D
    have x := g.high_zero ht e Dᶜ (by rw [compl_compl]; omega)
    omega
  · have x := g.high_one ht l e D (by omega)
    omega
  obtain ⟨p,q,U,⟨z⟩⟩ := g.pitch ht e D all (by omega) (by omega)
  exact z.impossible ht

end Wing
end

-- WingTwin
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing

def hits (x : I → F) := univ.filter fun i => x i ≠ 0

@[simp]
theorem mem_hits {x : I → F} {i : I} : i ∈ hits x ↔ x i ≠ 0 := by simp [hits]

theorem hits_sum (x y : I → F) :
    (hits x).card + (hits y).card + (hits (x+y)).card = 2 * (hits x ∪ hits y).card := by
  have u : hits (x+y) = (hits x ∪ hits y) \ (hits x ∩ hits y) := by
    ext i
    simp only [mem_hits,Pi.add_apply,mem_sdiff,mem_union,mem_inter]
    exact (show ∀ a b : F, a+b ≠ 0 ↔ (a ≠ 0 ∨ b ≠ 0) ∧ ¬ (a ≠ 0 ∧ b ≠ 0) by decide) _ _
  rw [u,card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
  have := card_le_card (inter_subset_left (s₁:=hits x) (s₂:=hits y))
  have := card_le_card (inter_subset_right (s₁:=hits x) (s₂:=hits y))
  have := card_union_add_card_inter (hits x) (hits y)
  omega

theorem hits_nonempty {x : I → F} (ne : x ≠ 0) : (hits x).Nonempty := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact ⟨i,mem_hits.mpr h⟩

theorem hits_sub {x : I → F} (e : onSet W x) : hits x ⊆ W :=
  fun i hi => of_not_not fun k => mem_hits.mp hi (e i k)

theorem twin (L : Submodule F (I → F)) (d : finrank F L = 5)
    (fit : ∀ x ∈ L, onSet W x) (w : W.card ≤ 20)
    (low : ∀ x ∈ L, x ≠ 0 → 9 ≤ (hits x).card) :
    ∃ x ∈ L, ∃ y ∈ L, (hits x).card = 9 ∧ (hits y).card = 9 ∧ (hits x ∪ hits y).card = 14 := by
  by_contra no
  have l : Lower L.subtype 2 15 := by
    intro P p S fits
    by_contra! short
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show P ≠ ⊥ from fun z => by rw [z,finrank_bot] at p;omega)
    have out : ¬P ≤ F ∙ x := by
      intro le
      have k := Submodule.finrank_mono le
      rw [p,finrank_span_singleton nx] at k
      omega
    obtain ⟨y,hy,ny⟩ := Set.not_subset.mp out
    have n : y ≠ 0 := fun e => ny (e.symm ▸ Submodule.zero_mem _)
    have m : x+y ≠ 0 := fun e =>
      ny ((Square.add_zero_iff x y).mp e ▸ Submodule.mem_span_singleton_self _)
    have x9 := low x.val x.property (fun e => nx (Subtype.ext e))
    have y9 := low y.val y.property (fun e => n (Subtype.ext e))
    have z9 := low (x.val+y.val) (L.add_mem x.property y.property) (fun e => m (Subtype.ext e))
    have z := hits_sum x.val y.val
    have t := card_le_card (union_subset (hits_sub (fits ⟨x,hx⟩)) (hits_sub (fits ⟨y,hy⟩)))
    change (hits x.val ∪ hits y.val).card ≤ S.card at t
    apply no
    by_cases q : (hits (x.val+y.val)).card = 9
    · by_cases v : (hits x.val).card = 9
      · refine ⟨_,x.property,_,L.add_mem x.property y.property,v,q,?_⟩
        have r := hits_sum x.val (x.val+y.val)
        rw [← add_assoc,twice,zero_add] at r
        omega
      refine ⟨_,y.property,_,L.add_mem x.property y.property,by omega,q,?_⟩
      have r := hits_sum y.val (x.val+y.val)
      rw [add_comm x.val y.val,← add_assoc,twice,zero_add,add_comm y.val x.val] at r
      omega
    exact ⟨_,x.property,_,y.property,by omega,by omega,by omega⟩
  have a : Lower L.subtype 3 18 := next_lower l
    (by intro k _ e; change k ≤ 7 * (k-15) at e;omega)
  have b : Lower L.subtype 4 20 := next_lower a
    (by intro k _ e; change k ≤ 15 * (k-18) at e;omega)
  have c : Lower L.subtype 5 21 := next_lower b
    (by intro k _ e; change k ≤ 31 * (k-20) at e;omega)
  have := c ⊤ (by rw [finrank_top,d]) W (fun v => fit v.val.val v.val.property)
  omega

end Wing
end

-- WingTriple
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem nine_support {z : T → F} (m : z ∈ echoes b H T) :
    Joint b P S ((hits z).image Subtype.val) := by
  obtain ⟨v,rfl⟩ := m
  let x := pack H v
  have inc : x ∈ intoP P := by
    rw [← g.env.packed g.away_eq.le g.width]
    exact LinearMap.mem_range_self _ _
  apply Joint.single inc
  intro i
  constructor
  · intro h
    obtain ⟨k,mk,rfl⟩ := mem_image.mp h
    exact ⟨mem_compl.mp (g.sub k.property),(mem_hits (i:=k)).mp mk⟩
  rintro ⟨mi,hi⟩
  exact mem_image.mpr ⟨⟨i,by rw [g.same];exact mem_compl.mpr mi⟩,mem_hits.mpr hi,rfl⟩

theorem distance9 {z : T → F} (m : z ∈ echoes b H T) (ne : z ≠ 0) :
    9 ≤ (hits z).card := by
  have nz := (hits_nonempty ne).image (Subtype.val : T → I)
  obtain ⟨v,rfl⟩ := m
  let x := pack H v
  have inc : x ∈ intoP P := by
    rw [← g.env.packed g.away_eq.le g.width]
    exact LinearMap.mem_range_self _ _
  have s := g.env.distance inc (by
    intro i
    constructor
    · intro h
      obtain ⟨k,mk,rfl⟩ := mem_image.mp h
      exact ⟨mem_compl.mp (g.sub k.property),(mem_hits (i:=k)).mp mk⟩
    rintro ⟨mi,hi⟩
    exact mem_image.mpr ⟨⟨i,by rw [g.same];exact mem_compl.mpr mi⟩,mem_hits.mpr hi,rfl⟩) nz
  exact s.trans card_image_le

theorem coincide (ht : height H = 3)
    (j : Joint b P S J) (w : Joint b P S W) (js : J.card = 9) (ws : W.card = 9)
    (o : (J ∩ W).Nonempty) : part a (S ∪ J)ᶜ = part a (S ∪ W)ᶜ := by
  let K := part a (S ∪ J)ᶜ
  let L := part a (S ∪ W)ᶜ
  obtain ⟨dk,wk⟩ := g.env.joint_cap j js
  obtain ⟨dl,wl⟩ := g.env.joint_cap w ws
  have sub : K ⊔ L ≤ H := by
    rw [g.away_eq]
    unfold K L part
    rw [compl_compl,compl_compl]
    exact sup_le (off_le _ subset_union_left) (off_le _ subset_union_left)
  have k : K ⊔ L < H := by
    apply lt_of_le_of_ne sub
    intro eq
    obtain ⟨i,mi⟩ := o
    obtain ⟨mJ,mW⟩ := mem_inter.mp mi
    have ti : i ∈ T := by
      rw [g.same]
      exact mem_compl.mpr (fun u => disjoint_left.mp j.disjoint u mJ)
    obtain ⟨x,hx⟩ := (g.actual i).mp ti
    obtain ⟨z,hz,y,hy,e⟩ := Submodule.mem_sup.mp (show x.val ∈ K ⊔ L by rw [eq]; exact x.property)
    have z0 : a z i = 0 := away_iff.mp hz _ (by simp [mJ])
    have y0 : a y i = 0 := away_iff.mp hy _ (by simp [mW])
    apply hx
    change a x.val i = 0
    rw [← e,map_add,Pi.add_apply,z0,y0,add_zero]
  have r := Submodule.finrank_lt_finrank_of_lt k
  have s := Submodule.finrank_sup_add_finrank_inf_eq K L
  have d := g.d
  change finrank F K = 3 at dk
  change finrank F L = 3 at dl
  change width K ≤ 1 at wk
  change width L ≤ 1 at wl
  have a := (rectangle (K ⊓ L)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have k1 := dims K
  have k2 := dims L
  have t := dims (K ⊓ L)
  have oo := width_mono (inf_le_left : K ⊓ L ≤ K)
  have l : orth (K ⊓ L) ≤ orth K := (Submodule.eq_of_le_of_finrank_le
    (orth_anti (inf_le_left : K ⊓ L ≤ K)) (by omega)).ge
  have m : orth (K ⊓ L) ≤ orth L := (Submodule.eq_of_le_of_finrank_le
    (orth_anti (inf_le_right : K ⊓ L ≤ L)) (by omega)).ge
  have n : orth (K ⊓ L) ≤ orth (K ⊔ L) := by
    intro v hv
    apply mem_orth.mpr
    rintro _ z
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp z
    rw [← show evaluate (K ⊔ L) v ⟨x+y,Submodule.add_mem _
      (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)⟩ = mv (x+y) v from rfl]
    rw [show (⟨x+y,_⟩ : ↥(K ⊔ L)) = (⟨x,Submodule.mem_sup_left hx⟩ : ↥(K ⊔ L)) +
      ⟨y,Submodule.mem_sup_right hy⟩ from rfl,map_add]
    exact (show mv x v + mv y v = 0 by rw [mem_orth.mp (l hv) x hx,mem_orth.mp (m hv) y hy,add_zero])
  have o := Submodule.finrank_mono n
  have u := dims (K ⊔ L)
  have z := (rectangle (K ⊔ L)).trans (Nat.mul_le_mul_left _ ((height_mono sub).trans ht.le))
  change K = L
  exact (Submodule.eq_of_le_of_finrank_le (le_sup_left : K ≤ K ⊔ L) (by omega)).trans
    (Submodule.eq_of_le_of_finrank_le (le_sup_right : L ≤ K ⊔ L) (by omega)).symm

end Wing
end

-- WingTwenty
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

open ShortFour Weak Weak.Fifteen Boundary

variable {J W : Finset I} {x y : M}

namespace Wing
variable (g : Wing a b c u P S T H)
include g

theorem no_twenty (ht : height H = 3) (L : Submodule F (T → F)) (inc : L ≤ echoes b H T)
    (d : finrank F L = 5) (W : Finset T) (w : W.card ≤ 20) (fit : ∀ x ∈ L, onSet W x) : False := by
  obtain ⟨x,hx,y,hy,s,t,b⟩ := twin L d fit w (fun _ m => g.distance9 (inc m))
  let U := (hits x).image Subtype.val
  let V := (hits y).image Subtype.val
  have u : Joint _ _ _ U := g.nine_support (inc hx)
  have v : Joint _ _ _ V := g.nine_support (inc hy)
  have su : U.card = 9 := (card_image_of_injective _ Subtype.val_injective).trans s
  have sv : V.card = 9 := (card_image_of_injective _ Subtype.val_injective).trans t
  have uv : (U ∪ V).card = 14 := by
    rw [← image_union,card_image_of_injective _ Subtype.val_injective]
    convert b using 2
    congr 2; exact Subsingleton.elim _ _
  have both : (U ∩ V).Nonempty := card_pos.mp (by
    have := card_union_add_card_inter U V
    omega)
  let K := part a (S ∪ U)ᶜ
  have eq : K = part a (S ∪ V)ᶜ := g.coincide ht u v su sv both
  obtain ⟨dk,wk⟩ := g.env.joint_cap u su
  obtain ⟨r,nr,Q,q,rq⟩ := row_rep K wk (by rw [show finrank F K = 3 from dk];decide)
  have z := (triples18 g.eq.cycle.cycle g.n r nr).1 Q (q.trans dk)
    (S ∪ (U ∪ V))ᶜ (by
      intro z i ni
      have m := of_not_not (fun h => ni (mem_compl.mpr h))
      have a : ruling r z.val ∈ part a (S ∪ V)ᶜ := eq ▸ rq z
      rcases mem_union.mp m with j|j
      · exact away_iff.mp (rq z) _ (by simp [j])
      rcases mem_union.mp j with j|j
      · exact away_iff.mp (rq z) _ (by simp [j])
      exact away_iff.mp a _ (by simp [j]))
  rw [card_compl,card_union_of_disjoint (disjoint_union_right.mpr ⟨u.disjoint,v.disjoint⟩),uv] at z
  have := g.env.size
  have := g.n
  omega

end Wing
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

-- WingErase
/-! A position seen in a full ruling cannot be the sole meeting point of two opposite words. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem full_active (r : Ready a b c) (w : width K ≤ 1) (d : finrank F K = 4)
    (o : Ω.card = 24) (fit : Fits a K Ω) (m : k ∈ Ω) : ∃ x ∈ K, a x k ≠ 0 := by
  by_contra! no
  obtain ⟨v,nv,Q,p,h⟩ := row_rep K w (by omega)
  have lo := NextFull.row24 r.exact.cycle.cycle r.n nv Q (p.trans d) (Ω.erase k)
    (fun x i miss => by
      by_cases e : i = k
      · rw [e];exact no _ (h x)
      exact fit _ (h x) i (fun hi => miss (mem_erase.mpr ⟨e,hi⟩)))
  rw [card_erase_of_mem m,o] at lo
  omega

theorem force_zero (r : Ready a b c) (w : width K ≤ 1)
    (d : finrank F K = 4) (o : Ω.card = 24) (fit : Fits a K Ω) (m : k ∈ Ω)
    (inc : L ≤ K) (dl : 3 ≤ finrank F L) (fl : Fits a L (R.erase k))
    {y : M} (my : y ∈ away b (R.erase k)) (ny : b y k ≠ 0) :
    Fits c (part c R) (R.erase k) := by
  obtain ⟨x,mx,nx⟩ := full_active r w d o fit m
  have positive := (rectangle L).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have same : orth K = orth L := by
    apply Submodule.eq_of_le_of_finrank_le (orth_anti inc)
    have := Costing.dims K
    have := Costing.dims L
    omega
  obtain ⟨t,ht⟩ := packed_off r.exact fl my
  let p (i : Fin 4) : orth K := ⟨(t i).val,by rw [same]; exact (t i).property⟩
  have q : pack K p = y := ht
  intro z mz i mi
  by_cases e : i = k
  · subst i
    have eq : tri (b y) (c z) (a x) = 0 := by
      rw [← r.exact.cycle,q.symm]
      exact Costing.vanish K ⟨x,mx⟩ p z
    unfold tri at eq
    rw [sum_eq_single_of_mem k (mem_univ _) (by
      intro i _ ik
      by_cases v : i ∈ R
      · rw [away_iff.mp my i (mem_erase.mpr ⟨ik,v⟩),zero_mul,zero_mul]
      rw [inside_fit c R _ mz i v,mul_zero,zero_mul])] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nx)).resolve_left ny
  exact inside_fit c R _ mz i (fun v => mi (mem_erase.mpr ⟨e,v⟩))

end Wing
end

-- WingActive
/-! The triple left by a nine uses every position in a full ruling where it could be active. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem b_four (r : Ready a b c) (C : Space) (l : 2 ≤ height C)
    (f : Fits c C R) (size : 20 ≤ R.card) : finrank F (away b R) ≤ 4 := by
  have w := (neighbour_caps r.exact.cycle.cycle f).2
  have h := r.cycle.five (off_fit b R) (.inl (by omega))
  rw [card_compl] at h
  have := r.n
  omega

theorem active_in (r : Ready a b c) (w : width K ≤ 1)
    (d : finrank F K = 4) (o : Ω.card = 24) (fit : Fits a K Ω) (inc : L ≤ K)
    (dl : 3 ≤ finrank F L) (fl : Fits a L R) (n : R.card = 21)
    (hc : 2 ≤ height (part c R)) (kr : k ∈ R) (ko : k ∈ Ω) :
    ∃ x ∈ L, a x k ≠ 0 := by
  by_contra! no
  have nz : Fits a L (R.erase k) := by
    intro x m i mi
    by_cases e : i = k
    · rw [e];exact no _ m
    exact fl x m i (fun h => mi (mem_erase.mpr ⟨e,h⟩))
  have hi := twenty_five r.exact.cycle.cycle r.n nz ((width_mono inc).trans w) dl
  have size : (R.erase k).card = 20 := by rw [card_erase_of_mem kr,n]
  have lo := b_four r _ hc (inside_fit c R) (by omega)
  obtain ⟨y,my,ny⟩ : ∃ y ∈ away b (R.erase k), b y k ≠ 0 := by
    by_contra! no
    have sub : away b (R.erase k) ≤ away b R := by
      intro y m
      apply away_iff.mpr
      intro i hi
      by_cases e : i = k
      · rw [e]; exact no _ m
      exact away_iff.mp m i (mem_erase.mpr ⟨e,hi⟩)
    have := Submodule.finrank_mono sub
    omega
  have miss := force_zero r w d o fit ko inc dl nz my ny
  have := b_four r _ hc miss size.ge
  omega

theorem on_three (r : Ready a b c) (n : U.card = 20)
    (w : width L ≤ 1) (d : finrank F L = 3) (l : IsSupport (a.domRestrict L) U)
    (x : finrank F (away b U) ≤ 5) :
    finrank F (away b U) = 5 ∧ finrank F (away c U) = 3 := by
  obtain ⟨v,nv,Q,h,i⟩ := row_rep L w (by omega)
  have eq : ((ruling v).domRestrict Q).range = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨y,rfl⟩
      exact i y
    rw [LinearMap.finrank_range_of_inj (ruling_inj nv Q),h]
  have act : IsSupport ((a.comp (ruling v)).domRestrict Q) U := by
    intro k
    constructor
    · intro m
      obtain ⟨y,my⟩ := (l k).mp m
      obtain ⟨z,e⟩ := eq.ge y.property
      exact ⟨z,by change a (((ruling v).domRestrict Q) z) k ≠ 0; rw [e]; exact my⟩
    rintro ⟨y,my⟩
    exact (l k).mpr ⟨⟨_,i y⟩,my⟩
  have t := ShortFour.triple_small r.exact.cycle.cycle r.n nv (h.trans d) act
  have p := (ruling_neighbours r.exact.cycle.cycle nv (P:=Q) (by omega) act).budget
  omega

end Wing
end

-- WingFirst
/-! The two dimensions opposite the triple on twenty positions are five and three. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem nine_height (g : Wing a b c u P S T H)
    (j : Joint b P S J) (d : J.card = 9) :
    2 ≤ height (part c (T \ J)) := by
  have n := g.env.ten
  have m := g.env.six
  have a := (g.env.joint_cap j d).1
  rw [part,compl_compl] at a
  obtain ⟨_,_,l,w⟩ := j.losses_of g.eq g.env.nz (on_actual g.env.supp)
    g.env.along.orthogonal g.env.dim (card_pos.mp (by omega))
  have tr : T \ J = (S ∪ J)ᶜ := by rw [g.same]; ext; simp
  have size : (T \ J).card = 21 := by
    rw [card_sdiff_of_subset (by
      intro i h
      rw [g.same]
      exact mem_compl.mpr fun v => disjoint_left.mp j.disjoint v h),g.full,d]
  have dc : 4 ≤ finrank F (part c (T \ J)) := by rw [tr,part,compl_compl]; omega
  by_contra! hi
  have y := g.env.toReady.reverse.cycle.cycle.thin (fits_flip (inside_fit c (T \ J)))
    (by change height (part c (T \ J)) ≤ _; omega) (by rwa [dim_rev])
  omega

theorem first_actual (g : Wing a b c u P S T H) {J U Ω : Finset I}
    (j : Joint b P S J) (d : J.card = 9) (f : J ⊆ U) (t : U ⊆ T) (cf : U.card = 10)
    (eqF : part a (T \ U) = part a (T \ J)) (sub : T \ U ⊆ Ω)
    (_small : Ω ⊆ T) (_q : Ω ∩ U ⊆ J)
    (card : Ω.card = 24) (r : width (part a Ω) ≤ 1) (big : finrank F (part a Ω) = 4) :
    IsSupport (a.domRestrict (part a (T \ U))) (T \ U) ∧
      finrank F (away b (T \ U)) = 5 ∧ finrank F (away c (T \ U)) = 3 := by
  have tr : T \ J = (S ∪ J)ᶜ := by rw [g.same]; ext; simp
  have d3 : finrank F (part a (T \ U)) = 3 := by rw [eqF,tr]; exact (g.env.joint_cap j d).1
  have h := g.nine_height j d
  have sz : (T \ J).card = 21 := by rw [card_sdiff_of_subset (f.trans t),g.full,d]
  have n : (T \ U).card = 20 := by rw [card_sdiff_of_subset t,g.full,cf]
  have l : T \ U ⊆ T \ J := sdiff_subset_sdiff (Subset.refl _) f
  have fit : Fits a (part a (T \ U)) (T \ J) := by rw [eqF];exact inside_fit _ _
  have act : IsSupport (a.domRestrict (part a (T \ U))) (T \ U) := by
    intro i
    constructor
    · intro m
      obtain ⟨x,mx,nx⟩ := active_in g.env.toReady r big card (inside_fit _ _)
        (part_le a sub) d3.ge fit sz h (l m) (sub m)
      exact ⟨⟨_,mx⟩,nx⟩
    rintro ⟨x,hx⟩
    exact of_not_not fun v => hx (inside_fit _ _ _ x.property i v)
  have cap := b_four g.env.toReady _ h (inside_fit _ _) (by omega)
  have := grow_off b l
  exact ⟨act,on_three g.env.toReady n ((width_mono (part_le a sub)).trans r) d3 act (by omega)⟩

end Wing
end

end Audit43.Binary.Eight.Early.PlaneRise
end

-- TwinParity
/-! A four-position intersection. A visible parity relation bounds
the projected rank by three and excludes any opposite word there. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth
open TableProof TableProof.Board FullFive ShortPlane Advance
open ShortFour Weak Weak.Fifteen Boundary Edge

variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J L Ω : Finset I} {x y z : M}

theorem even_limit {X : Type} [AddCommGroup X] [Module F X]
    (f : X →ₗ[F] (I → F)) (size : Fintype.card I = 4)
    (even : ∀ x, ∑ i, f x i = 0) : finrank F f.range ≤ 3 := by
  by_contra! bad
  have sur : Function.Surjective f := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top,finrank_pi]
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨x,h⟩ := sur (Pi.single i 1)
  have z := even x
  rw [h] at z
  simp [Pi.single_apply] at z

theorem no_four (e : Exact a b c) (size : L.card = 4)
    (even : ∀ x, ∑ i : L, c x i = 0) (d : 1 ≤ finrank F H) (fit : Fits a H L) : False := by
  have rank := even_limit ((readAt L).comp c) ((Fintype.card_coe _).trans size) even
  have m := ((readAt L).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at m
  have bound : 13 ≤ finrank F (away c L) := by unfold away;omega
  have cap := (neighbour_caps e fit).2
  have max := (rectangle (away c L)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have low := (rectangle H).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  omega

theorem covers (e : Exact a b c) (eq : L = Ω \ S)
    (fit : Fits a H Ω) (d : height H = 4) (sz : L.card = 4)
    (dc : finrank F (away c S) = 3)
    (even : ∀ x, ∑ i : L, c x i = 0) {v : L → F} (hv : ∑ i, v i = 0) :
    ∃ z ∈ away c S, ∀ i : L, c z i = v i := by
  let C := project c (away c S) L
  have full : Function.Injective C := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have px : x.val ∈ away c Ω := by
      apply away_iff.mpr
      intro i hi
      by_cases m : i ∈ S
      · exact away_iff.mp x.property _ m
      exact congrFun hx ⟨i,eq.symm ▸ mem_sdiff.mpr ⟨hi,m⟩⟩
    have cap := (neighbour_caps e fit).2
    have high := (rectangle (away c Ω)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    have zero : finrank F (away c Ω) = 0 := by omega
    rw [Submodule.finrank_eq_zero.mp zero] at px
    exact Subtype.ext px
  let U : Submodule F (L → F) := (∑ i : L, (LinearMap.proj i : (L → F) →ₗ[F] F)).ker
  have mem (w : L → F) : w ∈ U ↔ ∑ i, w i = 0 := by
    simp [U,LinearMap.mem_ker,LinearMap.sum_apply]
  have lim := even_limit U.subtype ((Fintype.card_coe _).trans sz) (fun x => (mem _).mp x.property)
  rw [Submodule.range_subtype] at lim
  have top : C.range = U := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,rfl⟩
      exact (mem _).mpr (even x.val)
    rw [LinearMap.finrank_range_of_inj full,dc]
    exact lim
  obtain ⟨x,hx⟩ := top.ge ((mem v).mpr hv)
  exact ⟨x.val,x.property,fun i => congrFun hx i⟩

end Audit43.Binary.Eight.Early.PlaneRise.Wing.Twin
end
