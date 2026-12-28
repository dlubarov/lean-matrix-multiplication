import BinaryMM.C29ExtraRows

/-!
# 30. Six dimensions on twenty-four positions and the rise to twenty-three
-/

set_option autoImplicit false

-- Nineteen
/-! Eliminate a ruling plane on nineteen positions, in any slot or
orientation. -/
noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical

variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

variable [Fintype I]

/-- Six dimensions in a three-row block do not fit on 23 positions. The
complement may contain arbitrary words, or none at all. -/
theorem six_off (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (hu : u ≠ 0) (bound : sᶜ.card ≤ 23)
    (fit : Fits c Z sᶜ) (sub : Z ≤ (rowAction u).ker) (big : 6 ≤ finrank F Z) : False := by
  have sz := (before_edge pc fit bound (by omega)).1
  have ht := into_three hu sub
  have dim := dims Z
  obtain ⟨p,hp,ps⟩ := trim fit
  have cap := (Finset.card_le_card ps).trans bound
  have b2 := (ranks (pb.ruling u hu).1 n p).2
  by_cases wide : width Z = 4
  · have cost := Eight.Early.FrobeniusRows.six_extra Z ht (by omega)
    have bill := pays e cost hp (0 : M →ₗ[F] M) (ruling u)
      (by intro z x y; simp [trABC]) (fun z x y => kills x u y ⟨z.val,sub z.property⟩)
    omega
  have pos : Nontrivial (orth Z) := Module.finrank_pos_iff.mp (show 0 < finrank F (orth Z) by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : orth Z)
  have nz : v.val ≠ 0 := fun h => nv (Subtype.ext h)
  have a2 := (ranks (pa.ruling v.val nz).2 n p).2
  have cost := Eight.Early.FrobeniusRows.eight_extra Z ht (by omega)
  have bill := pays e cost hp (imageRuling v.val) (ruling u)
    (fun z x y => common_kills v.val x y z.val (mem_orth.mp v.property _ z.property))
    (fun z x y => kills x u y ⟨z.val,sub z.property⟩)
  omega

theorem nineteen_false (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 19)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) : False := by
  classical
  let Z := ((readAt s).comp c).ker
  have bound : sᶜ.card ≤ 23 := by rw [Finset.card_compl]; omega
  have dn := neighbours a b c e u P s loc
  let G := ((readAt s).comp a).ker
  have fg : Fits a G sᶜ := by
    intro x hx i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,mem⟩
  have le : P ≤ orth G := by
    intro t ht
    apply mem_orth.mpr
    intro x hx
    apply mv_zero hu
    intro z
    rw [e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases f : b (ruling u t) i = 0
    · rw [f,mul_zero,zero_mul]
    · have hi := (loc i).mpr ⟨⟨t,ht⟩,f⟩
      have hz : a x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
      rw [hz,zero_mul,zero_mul]
  have l : finrank F P ≤ finrank F (orth G) := Submodule.finrank_mono le
  have d := dims G
  have gw : width G ≤ 2 := by omega
  have small : finrank F G ≤ 4 := by
    by_contra! bad
    have := (before_edge pa fg bound bad).1
    omega
  change 28 ≤ s.card + finrank F G + finrank F Z at dn
  have dz : 5 ≤ finrank F Z := by omega
  have fit : Fits c Z sᶜ := by
    intro x hx i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,mem⟩
  have live : Nontrivial P := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : P)
  have sub : Z ≤ (rowAction u).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply miss_row (u:=u) e (show y.val ≠ 0 from fun h => ny (Subtype.ext h))
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,(loc i).mpr ⟨y,hi⟩⟩
  have size := before_edge pc fit bound dz
  have dis (i) (m : i ∈ s) : i ∉ sᶜ := fun n => Finset.mem_compl.mp n m
  have cover (i) (m : i ∉ sᶜ) : i ∈ s := by simpa using m
  have sb : Small b s := by
    have f := disjoint_small e.reverse.cycle pb.flip cs.le (fits_flip fit) dis size.2
    intro H m
    rw [← dim_rev]
    exact f _ (fits_flip m)
  have dg : finrank F G ≤ 3 := by
    by_contra! bad
    have := high_width e.cycle pb pc pa cs.le bound cover sb fg bad
    omega
  exact six_off e n pa pb pc hu bound fit sub (by omega)

theorem bump_row
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c) (bp : Plane19 b)
    {v : V} (hv : v ≠ 0) : Lower (b.comp (ruling v)) 2 20 := by
  classical
  intro P dp t fit
  let r := (b.comp (ruling v)).domRestrict P
  let s := Finset.univ.filter fun i => ∃ y : P, r y i ≠ 0
  have loc : IsSupport r s := fun i => by simp [s]
  have sub : s ⊆ t := by
    intro i hi
    obtain ⟨y,hy⟩ := (loc i).mp hi
    by_contra no
    exact hy (fit y i no)
  have low := (bp v hv).1 P dp s (fun y => on_actual loc y)
  have lim := Finset.card_le_card sub
  by_contra! bad
  exact nineteen_false e n pa pb pc hv dp (s:=s) (by omega) loc

theorem bump_both
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c) (bp : Plane19 b) :
    Plane20 b := by
  intro v hv
  refine ⟨bump_row e n pa pb pc bp hv,?_⟩
  rw [← flip_row]
  exact bump_row e.reverse n pc.flip pb.flip pa.flip bp.flip hv

theorem planes_twenty (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c) (bp : Plane19 b) :
    Plane19 a → Plane19 c → Plane20 a ∧ Plane20 b ∧ Plane20 c :=
  fun ap cp => ⟨bump_both e.cycle.cycle n pc pa pb ap,bump_both e n pa pb pc bp,
    bump_both e.cycle n pb pc pa cp⟩

end Audit43.Binary.Nineteen
end

-- OnlyPlanesFinal
noncomputable section
namespace Audit43.Binary.Boundary
open Module Costing Expansion Twenty Nineteen
open Square (twice add_zero_iff)
open scoped Classical

variable {Z K : Space} {I : Type} {a b c : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)} {s : Finset I}

variable [Fintype I]

/-- From minimum plane support nineteen alone to twenty-one and full rulings of size twenty-eight. -/
theorem from_nineteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane19 a) (pb : Plane19 b) (pc : Plane19 c) :
    (Planes a ∧ Planes b ∧ Planes c) ∧
    (FullRulings a ∧ FullRulings b ∧ FullRulings c) := by
  obtain ⟨fa,fb,fc⟩ := automatic_four e n pa pb pc
  obtain ⟨p,q,r⟩ := planes_twenty e n ⟨pa.start,fa⟩ ⟨pb.start,fb⟩ ⟨pc.start,fc⟩ pb pa pc
  have x := both_sides e.cycle.cycle n r p q fc fb
  have y := both_sides e n p q r fa fc
  have z := both_sides e.cycle n q r p fb fa
  exact ⟨⟨x,y,z⟩,planes_force_full e n x y z⟩

end Audit43.Binary.Boundary
end

noncomputable section
namespace Audit43.Binary.Eighteen
open Module Expansion Costing Twenty Nineteen
open Square (twice add_zero_iff)
open scoped Classical

-- SixAndFourFinal
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem upper_six (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c) (hu : u ≠ 0)
    (cs : s.card = 18) (sub : away c s ≤ (rowAction u).ker) :
    finrank F (away c s) ≤ 6 := by
  by_contra! big
  have size : sᶜ.card ≤ 24 := by rw [Finset.card_compl]; omega
  by_cases sm : sᶜ.card ≤ 23
  · exact six_off e n pa pb pc hu sm (off_fit c s) sub (by omega)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < sᶜ.card by omega)
  have eq : (insert i s).card = 19 := by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi),cs]
  have inc : away c (insert i s) ≤ away c s := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    exact funext fun j => congrFun (LinearMap.mem_ker.mp hx) ⟨j,Finset.mem_insert_of_mem j.property⟩
  have := grow_short c s i
  exact six_off e n pa pb pc hu (by rw [Finset.card_compl]; omega)
    (off_fit c _) (inc.trans sub) (by omega)
end

-- SecondPlaneFinal
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem edge_data (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 18)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) : Edge a b c s := by
  classical
  let Z := away c s
  have bound : sᶜ.card ≤ 24 := by rw [Finset.card_compl]; omega
  have dn := neighbours a b c e u P s loc
  let G := away a s
  have le : P ≤ orth G := by
    intro t ht
    apply mem_orth.mpr
    intro x hx
    apply mv_zero hu
    intro z
    rw [e]
    apply Finset.sum_eq_zero
    intro i _
    by_cases f : b (ruling u t) i = 0
    · rw [f,mul_zero,zero_mul]
    · have hi := (loc i).mpr ⟨⟨t,ht⟩,f⟩
      have hz : a x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,hi⟩
      rw [hz,zero_mul,zero_mul]
  have l : finrank F P ≤ finrank F (orth G) := Submodule.finrank_mono le
  have d := dims G
  have gw : width G ≤ 2 := by omega
  have small : finrank F G ≤ 4 := no_five e n pa pb pc cs gw
  change 28 ≤ s.card + finrank F G + finrank F Z at dn
  have live : Nontrivial P := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : P)
  have sub : Z ≤ (rowAction u).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply miss_row (u:=u) e (show y.val ≠ 0 from fun h => ny (Subtype.ext h))
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,(loc i).mpr ⟨y,hi⟩⟩
  have up : finrank F Z ≤ 6 := upper_six e n pa pb pc hu cs sub
  have dg : finrank F G = 4 := by omega
  have dz : finrank F Z = 6 := by omega
  obtain ⟨rest,act⟩ := whole e n pa pb pc cs gw dg dz.ge
  have high : 3 ≤ height Z := by
    obtain ⟨K,k,d',q,fq,eq⟩ := drop_label (n:=5) (off_fit c s) dz.ge (by omega)
    exact (before_edge pc fq (by omega) d').2.trans (height_mono k)
  have bs : width (away b sᶜ) ≤ 1 := by
    have ha := (sides e.cycle.cycle s).2
    change height Z + _ ≤ _ at ha
    omega
  obtain ⟨w,h⟩ := full_side e n pa pb pc cs gw dg bs act
  have sb := on_short pb.flip (fits_flip (inside_fit b s))
    (by unfold height; rwa [rev_rev]) (by omega)
  rw [dim_rev] at sb
  have fl : Fits b ((ruling u).domRestrict P).range s := by
    rintro _ ⟨v,rfl⟩ i m
    exact of_not_not fun h => m ((loc i).mpr ⟨v,h⟩)
  have inj : Function.Injective ((ruling u).domRestrict P) := by
    obtain ⟨j,nj⟩ : ∃ j, u j ≠ 0 := by by_contra! no; exact hu (funext no)
    intro x y hx
    ext i
    exact mul_right_cancel₀ nj (congrFun (congrFun hx i) j)
  have low := Submodule.finrank_mono (in_short fl)
  rw [LinearMap.finrank_range_of_inj inj,dp] at low
  exact ⟨cs,rest,act,dg,w,h,by omega,dz⟩
end

-- EighteenFinal
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem eighteen_false (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 18)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) : False := by
  have ed := edge_data e n pa pb pc hu dp cs loc
  obtain ⟨v,hv,big⟩ := second_slice e ed
  obtain ⟨K,le,d⟩ := take_dim _ big
  have bound := (width_mono le).trans_lt (slice_width hv)
  rw [ed.w] at bound
  exact no_second e n pa pb pc ed (le.trans (slice_le _ _)) (by omega) d

theorem raise_row (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    {v : V} (hv : v ≠ 0) : Lower (b.comp (ruling v)) 2 19 := by
  intro P dp t fit
  let r := (b.comp (ruling v)).domRestrict P
  let s := Finset.univ.filter fun i => ∃ y : P, r y i ≠ 0
  have loc : IsSupport r s := fun i => by simp [s]
  have sub : s ⊆ t := by
    intro i hi
    obtain ⟨y,hy⟩ := (loc i).mp hi
    exact of_not_not fun m => hy (fit y i m)
  have low := (pb.ruling v hv).1.1 P dp s (fun y => on_actual loc y)
  have lim := Finset.card_le_card sub
  by_contra! bad
  exact eighteen_false e n pa pb pc hv dp (s:=s) (by omega) loc

theorem raise_both (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c) : Plane19 b := by
  intro v hv
  refine ⟨raise_row e n pa pb pc hv,?_⟩
  rw [← flip_row]
  exact raise_row e.reverse n pc.flip pb.flip pa.flip hv

/-- All three slots, both orientations. The triple hypothesis is explicit. -/
theorem from_eighteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Start18 a) (pb : Start18 b) (pc : Start18 c) :
    (Planes a ∧ Planes b ∧ Planes c) ∧
    (FullRulings a ∧ FullRulings b ∧ FullRulings c) := by
  obtain ⟨da,db,dc⟩ := derive_four e n pa pb pc
  have x : Inputs a := ⟨pa,da⟩
  have y : Inputs b := ⟨pb,db⟩
  have z : Inputs c := ⟨pc,dc⟩
  exact Boundary.from_nineteen e n (raise_both e.cycle.cycle n z x y)
    (raise_both e n x y z) (raise_both e.cycle n y z x)
end

end Audit43.Binary.Eighteen
end

-- ToTwentyTwoFinal
noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen Square
open scoped Classical

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

/-- The new bound, including both orientations. The initial support and pair hypotheses
are imposed separately on the original three lists. -/
theorem to_twenty_two (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (sa : Start18 a) (sb : Start18 b) (sc : Start18 c)
    (ma : MinimumEight a) (mb : MinimumEight b) (mc : MinimumEight c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) (ic : IndependentPairs c a) :
    Plane22 a ∧ Plane22 b ∧ Plane22 c := by
  obtain ⟨⟨pa,pb,pc⟩,_⟩ := Eighteen.from_eighteen e n sa sb sc
  exact ⟨improve_both e.cycle.cycle n pc pa pb mc mb ic ia,
    improve_both e n pa pb pc ma mc ia ib,
    improve_both e.cycle n pb pc pa mb ma ib ic⟩

end Audit43.Binary.TwentyOne
end

noncomputable section
namespace Audit43.Binary.TwentyThree
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo Square
open scoped Classical

-- ToTwentyThreeFinal
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

/-- Conditional support bounds for every ruling in every slot of a binary formula. -/
theorem to_twenty_three (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (sa : Start18 a) (sb : Start18 b) (sc : Start18 c)
    (ma : MinimumEight a) (mb : MinimumEight b) (mc : MinimumEight c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) (ic : IndependentPairs c a) :
    Profile23 a ∧ Profile23 b ∧ Profile23 c := by
  obtain ⟨pa,pb,pc⟩ := to_twenty_two e n sa sb sc ma mb mc ia ib ic
  exact ⟨both23 e.cycle.cycle n pc pa pb mc mb ic ia,
    both23 e n pa pb pc ma mc ia ib,
    both23 e.cycle n pb pc pa mb ma ib ic⟩
end

-- ShortestFinal
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

theorem shortest23 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (least : Shortest (Fintype.card I)) (sa : Start18 a) (sb : Start18 b) (sc : Start18 c)
    (ma : RankOneEight a) (mb : RankOneEight b) (mc : RankOneEight c) :
    Profile23 a ∧ Profile23 b ∧ Profile23 c := by
  have p := shortest_cost least
  exact to_twenty_three e n sa sb sc (minimum e.cycle ma) (minimum e.cycle.cycle mb)
    (minimum e mc) (necessary_pairs (entire e) p) (necessary_pairs (entire e.cycle) p)
    (necessary_pairs (entire e.cycle.cycle) p)
end

end Audit43.Binary.TwentyThree
end

-- WeightTenLocal
/-! Use the support bound only for the two-row branch of the pencil argument. -/
noncomputable section
namespace Audit43.Binary.Eight.Light
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v d h k p q : V}

private theorem rows_local (ok : Rect.Support33) (f : Setup a b c u v)
    (low : MinimumEight b) (db : BlockFour b) (dc : BlockFour c)
    (free : Free d h k) (inc : block h k ≤ neighbour b c u v)
    (np : p ≠ 0) (nq : q ≠ 0) (ne : p ≠ q)
    (hp : imageRuling d p ∈ neighbour b c u v)
    (hq : imageRuling d q ∈ neighbour b c u v) : False := by
  obtain ⟨nh,nk,nz⟩ := nz free
  have n : p+q ≠ 0 := (add_zero_iff p q).not.mpr ne
  obtain ⟨B,loc,sub⟩ := trim (c := c) (H := block h k)
    (s := (supp b (ruling u v))ᶜ) (fun x m => off_fit c _ x (inc m))
  have cap := (Finset.card_le_card sub).trans (room f)
  have size := ok f.exact f.card low db dc nh nk ((add_zero_iff _ _).not.mp nz)
    (s := B) (fun x m => on_actual loc ⟨x,m⟩)
  obtain ⟨R,r⟩ := complement np
  obtain ⟨S,s⟩ := complement nq
  obtain ⟨T,t⟩ := complement n
  have hsum : imageRuling d (p+q) ∈ neighbour b c u v := by
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  have count : Fintype.card QuotRow = 8 := by rw [cardF,quotient_dim]; decide
  obtain ⟨fd,dual⟩ := binary_size (Frequencies QuotRow)
  rw [finrank_linearMap_self,quotient_dim] at dual
  refine Slice.close count dual f (chart_form f free r np hp inc loc cap)
    (chart_form f free s nq hq inc loc cap) (chart_form f free t n hsum inc loc cap)
    ?_ (top_disjoint free ne) (top_disjoint free ?_) (top_disjoint free ?_) inc size
  · change imageRuling d p + imageRuling d q + imageRuling d (p+q) = 0
    rw [map_add,twice]
  · intro e
    exact nq (add_left_cancel (e.symm.trans (add_zero p).symm))
  · intro e
    exact np (add_right_cancel (e.symm.trans (zero_add q).symm))

private theorem no_eight_local (ok : Rect.Support33) (f : Setup a b c u v)
    (la : MinimumEight a) (lb : MinimumEight b) (db : BlockFour b) (dc : BlockFour c)
    (ind : IndependentPairs a b) : False := by
  obtain ⟨dim,dual⟩ := neighbour_dims f la
  rcases types dual (force_atoms finite_cover f la ind) with ⟨l,L,nl,plane,hit⟩|sq
  · have rows (y : Out (neighbour b c u v)) (p : V)
        (test : ∀ t ∈ L, l (dot p t • y) = 0) :
        imageRuling y.val p ∈ neighbour b c u v := pull_row (hit _ test)
    obtain ⟨d,h,k,m,n,free⟩ := kernel_frame dim nl
    obtain ⟨p,q,hp,hq,np,nq,pq⟩ := top_plane L plane
    apply rows_local ok f lb db dc free _ np nq pq
    · exact rows d p (fun t mt => by rw [hp t mt,zero_smul,map_zero])
    · exact rows d q (fun t mt => by rw [hq t mt,zero_smul,map_zero])
    intro y my
    obtain ⟨a,b,rfl⟩ := block_iff.mp my
    exact Submodule.add_mem _ (rows h a (fun _ _ => by rw [map_smul,m,smul_zero]))
      (rows k b (fun _ _ => by rw [map_smul,n,smul_zero]))
  obtain ⟨t,nt,dx,j,inj,rank,sub,kill⟩ := square_chart sq
  exact Block.no_square f la dx dim j t inj rank sub kill nt

private theorem slot_local (ok : Rect.Support33) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (least : Shortest (Fintype.card I)) (pa : Profile23 a) (pb : Profile23 b) (pc : Profile23 c)
    (db : BlockFour b) (dc : BlockFour c)
    (ma : MinimumEight a) (mb : MinimumEight b) (mc : MinimumEight c)
    (rb : RankOneEight b) : RankOneNine b := by
  intro u v nu nv
  by_contra! small
  have lo : 8 ≤ weight b (ruling u v) := rb u v nu nv
  have f : Setup a b c u v := ⟨e,n,pa,pb,pc,mc,nu,nv,by omega⟩
  exact no_eight_local ok f ma mb db dc (necessary_pairs (entire e) (shortest_cost least))

theorem weight_ten_local (ok : Rect.Support33) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (least : Shortest (Fintype.card I)) (sa : Start18 a) (sb : Start18 b) (sc : Start18 c)
    (ma : RankOneEight a) (mb : RankOneEight b) (mc : RankOneEight c) :
    RankOneTen a ∧ RankOneTen b ∧ RankOneTen c := by
  obtain ⟨pa,pb,pc⟩ := shortest23 e n least sa sb sc ma mb mc
  obtain ⟨da,db,dc⟩ := derive_four e n sa sb sc
  have la := minimum e.cycle ma
  have lb := minimum e.cycle.cycle mb
  have lc := minimum e mc
  exact from_nine e n pa pb pc la lb lc
    (slot_local ok e.cycle.cycle n least pc pa pb da db lc la lb ma)
    (slot_local ok e n least pa pb pc db dc la lb lc mb)
    (slot_local ok e.cycle n least pb pc pa dc da lb lc la mc)

end Audit43.Binary.Eight.Light
end

/-!
## A shorter integer certificate for the last inequality

The proof below supersedes the six-row certificate in Chapter 17.
Only degrees 1, 2, 3, 40 and 42 occur. All five rows have value zero at
rank two. At ranks one, three and four the maximum is attained at weight 16.
The same number of terms works in both parity cases.
-/
noncomputable section
namespace Audit43.Binary.Eight.Global.Five
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {t : ℤ}

def r1  : Row := ⟨69856, 3990, -1021, 331, 28⟩
def r2  : Row := ⟨16, 1077, -202, 67, 1⟩
def r3  : Row := ⟨0, 128, -24, 7, 3⟩
def r40 : Row := ⟨0, 112, -21, 8, -3⟩
def r42 : Row := ⟨24816, 19823, 333, -104, -21⟩
def cap : Row := ⟨26931936, 46636, 3744, -1275, 81⟩

theorem net :
    (∑ x, cap.eval x) + 665*450 + 454*2100 = -104118 := by
  rw [Row.sum]
  decide +kernel

def credit (i w : ℕ) :=
  r1.atRank i * B1 w + r2.atRank i * B2 w + r3.atRank i * B3 w +
  r40.atRank i * B40 w + r42.atRank i * B42 w

theorem nonneg (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, credit (rk x) (weight c x) := by
  simp only [credit,sum_add_distrib]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (pos1 (r1.pos (by decide +kernel)) c n)
    (pos2 (r2.pos (by decide +kernel)) c n))
    (pos3 (r3.pos (by decide +kernel)) c n))
    (pos40 (r40.pos (by decide +kernel)) c n))
    (pos42 (r42.pos (by decide +kernel)) c n)

def value (i w : ℕ) :=
  152*(2*counted i 1 q w - counted i 3 charge3 w) -
    665 * counted i 3 G w - 454 * counted i 3 P4 w + credit i w

set_option maxHeartbeats 2000000 in
theorem peak : ∀ i : Fin 5, ∀ w : Fin 43, allowed i.val w.val →
    value i.val w.val ≤ cap.atRank i.val := by decide +kernel

theorem values_at_sixteen : ∀ i : Fin 5, i.val ≠ 0 →
    value i.val 16 = cap.atRank i.val := by decide +kernel

theorem rank_two : ∀ w : Fin 43, value 2 w.val = 0 := by decide +kernel

theorem slot (e : Exact a b c) (n : Fintype.card I ≤ 42) (one : RankOneFifteen c) :
    152 * supply c - 665 * massAt c 3 G - 454 * massAt c 3 P4 ≤ ∑ x, cap.eval x := by
  have point (x : M) : value (rk x) (weight c x) ≤ cap.eval x := by
    apply peak ⟨rk x,Nat.lt_succ_of_le (area (lineOf x)).1⟩
      ⟨weight c x,Nat.lt_succ_of_le ((card_le_univ (supp c x)).trans n)⟩
    change allowed (rk x) (weight c x)
    refine ⟨?_,?_,(test_budget e x).1⟩
    · intro h
      by_cases z : x = 0
      · simp [weight,supp,ones,z]
      have := InvPair.nz_rank z
      omega
    · intro h
      obtain ⟨u,v,nu,nv,rfl⟩ := factor_one h
      exact one u v nu nv
  have each := sum_le_sum (s := univ) (fun x _ => point x)
  simp only [value,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at each
  exact le_trans (le_add_of_nonneg_right (nonneg c n)) each

theorem exclude (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (pc : Profile23 c)
    (la : MinimumEight a) (lb : MinimumEight b) (lc : MinimumEight c)
    (ma : RankOneFourteen a) (mb : RankOneFourteen b) (mc : RankOneFourteen c)
    (ht : t = allowance a b c)
    (ab : EndPair a b t) (ac : EndPair a c t) (ba : EndPair b a t)
    (bc : EndPair b c t) (ca : EndPair c a t) (cb : EndPair c b t) : False := by
  have x := next_slot e.cycle ma ab.1 ac.1
  have y := next_slot e.cycle.cycle mb bc.1 ba.1
  have z := next_slot e mc ca.1 cb.1
  have pos : 0 ≤ t := by rw [ht,allowance]; split <;> decide
  have h := local_gp e n pa pb lc mc
  have i := local_gp e.cycle n pb pc la ma
  have j := local_gp e.cycle.cycle n pc pa lb mb
  have sa := slot e.cycle n x
  have sb := slot e.cycle.cycle n y
  have sc := slot e n z
  have H := combine_s e.cycle n pb pc x pos (ba.2 y x) (ca.2 z x)
  have I' := combine_s e.cycle.cycle n pc pa y pos (cb.2 z y) (ab.2 x y)
  have J := combine_s e n pa pb z pos (ac.2 x z) (bc.2 y z)
  have := global_rate a b c t ht
  have := net
  unfold supply at sa sb sc
  omega

end Audit43.Binary.Eight.Global.Five
end

-- RankFromBeginning
/-! Only the starting bounds remain. All rectangular and finite steps are proved internally. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

theorem exclude_after_start (initial : Beginning) (a b c : M →ₗ[F] (I → F)) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (least : Shortest (Fintype.card I)) : False := by
  obtain ⟨sa,ua⟩ := initial I a b c e n least
  obtain ⟨sb,ub⟩ := initial I b c a e.cycle n least
  obtain ⟨sc,uc⟩ := initial I c a b e.cycle.cycle n least
  obtain ⟨pa,pb,pc⟩ := shortest23 e n least sa sb sc ua ub uc
  have la := minimum e.cycle ua
  have lb := minimum e.cycle.cycle ub
  have lc := minimum e uc
  obtain ⟨qa,qb,qc⟩ := weight_ten_local Rect.support33 e n least sa sb sc ua ub uc
  obtain ⟨ta,tb,tc⟩ := NinePrice.raise_twelve_local Rect.support33 covered_nine e n pa pb pc la lb lc qa qb qc
  obtain ⟨ma,mb,mc⟩ := from_twelve (OctPrice.check_twelve Links.covered_eight)
    (OctPrice.check_thirteen Links.covered_eight) e n pa pb pc la lb lc ta tb tc
  have x := end_both covered_seven e.cycle.cycle n least pc pa pb mc ma mb
  have y := end_both covered_seven e n least pa pb pc ma mb mc
  have z := end_both covered_seven e.cycle n least pb pc pa mb mc ma
  rw [turn a b c] at z
  rw [turn b c a,turn a b c] at x
  exact Five.exclude e n pa pb pc la lb lc ma mb mc rfl x.2 x.1 y.1 y.2 z.2 z.1

/-- A conditional rank bound for arbitrary finite exact formulas, including redundant ones. -/
theorem rank43_of_beginning (initial : Beginning) : Shortest 43 := by
  intro I inst a b c e
  let P := fun n : ℕ => ∃ (J : Type) (_ : Fintype J) (x y z : M →ₗ[F] (J → F)),
    Exact x y z ∧ Fintype.card J = n
  have witness : P (Fintype.card I) := ⟨I,inst,a,b,c,e,rfl⟩
  have existsP : ∃ n, P n := ⟨_,witness⟩
  have bound := Nat.find_min' existsP witness
  obtain ⟨J,j,x,y,z,f,eq⟩ := Nat.find_spec existsP
  have least : Shortest (Fintype.card J) := by
    intro K k l m p g
    rw [eq]
    exact Nat.find_min' existsP (show P (Fintype.card K) from ⟨K,k,l,m,p,g,rfl⟩)
  by_contra! small
  exact exclude_after_start initial x y z f (by omega) least

end Audit43.Binary.Eight.Global
end

-- RankFromSupports
/-! Reduction to two local support estimates. No hypothesis on individual weights remains. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Early

def Supports : Prop :=
  ∀ (I : Type) [Fintype I] (a b c : M →ₗ[F] (I → F)), Exact a b c →
    Fintype.card I ≤ 42 → Shortest (Fintype.card I) → Start18 a ∧ Early.Table a

theorem beginning_of_supports (h : Supports) : Beginning := by
  intro I inst a b c e n least
  obtain ⟨sa,ta⟩ := h I _ _ _ e n least
  obtain ⟨sb,tb⟩ := h I _ _ _ e.cycle n least
  obtain ⟨sc,tc⟩ := h I _ _ _ e.cycle.cycle n least
  obtain ⟨⟨pa,pb,pc⟩,fa,fb,fc⟩ := from_eighteen e n sa sb sc
  have u : Early.Starter a := ⟨pa,fa,ta,(h I _ _ _ e.cycle.reverse n least).2⟩
  have v : Early.Starter b := ⟨pb,fb,tb,(h I _ _ _ e.cycle.cycle.reverse n least).2⟩
  have w : Early.Starter c := ⟨pc,fc,tc,(h I _ _ _ e.reverse n least).2⟩
  have p := shortest_cost least
  exact ⟨sa,(eight_from_table e n u v w (necessary_pairs (entire e) p)
      (necessary_pairs (entire e.cycle) p) (necessary_pairs (entire e.cycle.cycle) p)).1⟩

theorem rank43_of_supports (h : Supports) : Shortest 43 :=
  rank43_of_beginning (beginning_of_supports h)

end Audit43.Binary.Eight.Global
end
