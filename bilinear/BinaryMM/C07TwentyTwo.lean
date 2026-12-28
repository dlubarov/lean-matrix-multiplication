import BinaryMM.C06TwentyOne

/-!
# 7. The twenty-two-position case
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.TwentyTwo
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne Square
open scoped Classical

-- FourSigns
/-! A three-space without a ruling plane cannot have every rank-two or higher word hit three of four positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

omit [Fintype I] in
theorem high_at (h : H →ₗ[F] (I → F)) (nr : NoRuling H) (d : 3 ≤ finrank F H) (i : I) :
    ∃ x : H, h x i = 0 ∧ 2 ≤ xr x := by
  let l := (LinearMap.proj i).comp h
  have := l.finrank_range_add_finrank_ker
  have b := Submodule.finrank_le l.range
  rw [finrank_self] at b
  have k : 2 ≤ finrank F l.ker := by omega
  obtain ⟨inst,_⟩ := binary_size H
  have n := (Nat.pow_le_pow_right (by decide : 0 < 2) k).trans_eq (card_in l.ker).symm
  obtain ⟨x,mx,y,my,ne⟩ := Finset.one_lt_card.mp
    (show 1 < ((pts H).filter (· ∈ l.ker)).card from by omega)
  have nx := mem_pts.mp (Finset.mem_filter.mp mx).1
  have ny := mem_pts.mp (Finset.mem_filter.mp my).1
  have lx : l x = 0 := (Finset.mem_filter.mp mx).2
  have ly : l y = 0 := (Finset.mem_filter.mp my).2
  by_contra! low
  obtain ⟨_,tx⟩ := rank_small (Nat.le_of_lt_succ (low x lx))
  obtain ⟨_,ty⟩ := rank_small (Nat.le_of_lt_succ (low y ly))
  obtain ⟨_,tz⟩ := rank_small (Nat.le_of_lt_succ (low (x+y)
    (show l (x+y) = 0 by rw [map_add,lx,ly,add_zero])))
  exact line_impossible nr.apart nx ny ne tx ty tz

omit [Fintype I] in
theorem four_signs (h : H →ₗ[F] (I → F)) (nr : NoRuling H) (d : 3 ≤ finrank F H)
    (sz : p.card = 4)
    (low : ∀ x : H, ∀ i ∈ p, ∀ j ∈ p, i ≠ j → h x i = 0 → h x j = 0 → xr x ≤ 1) :
    False := by
  have get (i : I) (m : i ∈ p) : ∃ x : H, h x i = 0 ∧ ∀ j ∈ p, i ≠ j → h x j = 1 := by
    obtain ⟨x,l,r⟩ := high_at h nr d i
    exact ⟨x,l,fun j n ne => (binary_scalar _).resolve_left fun z =>
      Nat.not_succ_le_self 1 (r.trans (low x i m j n ne l z))⟩
  obtain ⟨l,ml⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
  obtain ⟨i,j,k,ij,ik,jk,e⟩ := Finset.card_eq_three.mp
    (show (p.erase l).card = 3 by rw [Finset.card_erase_of_mem ml,sz])
  have mi := Finset.mem_erase.mp (show i ∈ p.erase l by simp [e])
  have mj := Finset.mem_erase.mp (show j ∈ p.erase l by simp [e])
  have mk := Finset.mem_erase.mp (show k ∈ p.erase l by simp [e])
  obtain ⟨x,x0,hx⟩ := get i mi.2
  obtain ⟨y,y0,hy⟩ := get j mj.2
  obtain ⟨z,z0,hz⟩ := get k mk.2
  have xy : x ≠ y := by
    intro eq
    exact zero_ne_one (x0.symm.trans (eq ▸ hy i mi.2 ij.symm))
  have xz : x ≠ z := by
    intro eq
    exact zero_ne_one (x0.symm.trans (eq ▸ hz i mi.2 ik.symm))
  have yz : y ≠ z := by
    intro eq
    exact zero_ne_one (y0.symm.trans (eq ▸ hz j mj.2 jk.symm))
  have same (u v : H) (a : I) (hu : h u a = 1) (hv : h v a = 1) :
      h (u+v) a = 0 := by simp [hu,hv,twice]
  obtain ⟨_,tx⟩ := rank_small (low (x+y) k mk.2 l ml mk.1
    (same _ _ _ (hx _ mk.2 ik) (hy _ mk.2 jk)) (same _ _ _ (hx _ ml mi.1) (hy _ ml mj.1)))
  obtain ⟨_,ty⟩ := rank_small (low (x+z) j mj.2 l ml mj.1
    (same _ _ _ (hx _ mj.2 ij) (hz _ mj.2 jk.symm)) (same _ _ _ (hx _ ml mi.1) (hz _ ml mk.1)))
  obtain ⟨_,tz⟩ := rank_small (low (y+z) i mi.2 l ml mi.1
    (same _ _ _ (hy _ mi.2 ij.symm) (hz _ mi.2 ik.symm)) (same _ _ _ (hy _ ml mj.1) (hz _ ml mk.1)))
  have eq : (x+y)+(x+z) = y+z := by rw [add_add_add_comm,twice,zero_add]
  exact line_impossible nr.apart (mt (add_zero_iff _ _).mp xy) (mt (add_zero_iff _ _).mp xz)
    (fun a => yz (add_left_cancel a)) tx ty (eq.symm ▸ tz)
end

-- FourExtra
/-! Bounding the growth of the B space above a plane on 22 positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

structure Border (a b c : M →ₗ[F] (I → F)) (s : Finset I) : Prop where
  eqn : Exact a b c
  cap : Fintype.card I ≤ 42
  pa : Planes a
  pb : Planes b
  pc : Plane22 c
  size : s.card = 22
  three : 3 ≤ finrank F (away c s)
  avoid : NoRuling (away c s)

omit [Fintype I] in
theorem back21 (h : Plane22 a) : Planes a := fun u hu =>
  ⟨fun P d t f => le_trans (by decide : 21 ≤ 22) ((h u hu).1 P d t f),
   fun P d t f => le_trans (by decide : 21 ≤ 22) ((h u hu).2 P d t f)⟩

variable (f : Border a b c s)
include f

theorem Border.narrow (st : s ⊆ t) (two : 2 ≤ finrank F (away c t)) :
    width (part b t) ≤ 2 := by
  have h := (sides f.eqn.cycle.cycle t).2
  change height (away c t) + width (part b t) ≤ 4 at h
  by_contra! big
  have := (f.avoid.sub (off_le c st)).reverse.wide (by
    rw [dim_rev]
    unfold height at h
    omega)
  unfold height at h
  omega

theorem Border.small (st : s ⊆ t) (sz : t.card ≤ 23) (ht : height (part b t) ≤ 2) :
    width (part b t) ≤ 2 ∧ finrank F (part b t) ≤ 3 := by
  have := grow_off c st
  have := f.size
  have := f.three
  have w := f.narrow st (by omega)
  refine ⟨w,?_⟩
  by_contra! big
  have pc := back21 f.pc
  have := (square24 f.eqn.cycle f.cap (inputs_of f.eqn.cycle f.cap f.pb pc f.pa)
    (inputs_of f.eqn.cycle.cycle f.cap pc f.pa f.pb) (inputs_of f.eqn f.cap f.pa f.pb pc)
    (inside_fit b t) w ht big).1
  omega

theorem Border.pair (st : s ⊆ t) (tr : t ⊆ r)
    (cr : r.card = 26) (ct : t.card = 24) (hr : height (part b r) ≤ 2)
    (big : 6 ≤ finrank F (part b r)) : height (away c t) ≤ 1 := by
  have h := (sides f.eqn.cycle.cycle t).2
  change height (away c t) + width (part b t) ≤ 4 at h
  by_contra! large
  have w : width (part b t) ≤ 2 := by omega
  have := grow_in b tr
  have pc := back21 f.pc
  have four : 4 ≤ finrank F (part b t) := by omega
  have three := ((square24 f.eqn.cycle f.cap (inputs_of f.eqn.cycle f.cap f.pb pc f.pa)
    (inputs_of f.eqn.cycle.cycle f.cap pc f.pa f.pb) (inputs_of f.eqn f.cap f.pa f.pb pc)
    (inside_fit b t) w ((height_mono (part_le b tr)).trans hr) four).2 ct.le).1
  obtain ⟨u,tu,ur,cu⟩ := Finset.exists_subsuperset_card_eq tr
    (by omega : t.card ≤ 25) (by omega)
  have := grow_off c tu
  have wu := f.narrow (st.trans tu) (by omega)
  have := grow_in b ur
  have := square_dims wu ((height_mono (part_le b ur)).trans hr) (by omega)
  omega

theorem Border.six_bad (sr : s ⊆ r) (cr : r.card = 26) (hr : height (part b r) ≤ 2)
    (big : 6 ≤ finrank F (part b r)) : False := by
  have sz : (r \ s).card = 4 := by rw [Finset.card_sdiff_of_subset sr,cr,f.size]
  apply four_signs (flippedList c (away c s)) f.avoid.reverse (by rw [dim_rev]; exact f.three) sz
  intro x i mi j mj ne xi xj
  obtain ⟨ir,is'⟩ := Finset.mem_sdiff.mp mi
  obtain ⟨jr,js⟩ := Finset.mem_sdiff.mp mj
  let t := insert i (insert j s)
  have st : s ⊆ t := (Finset.subset_insert j s).trans (Finset.subset_insert i _)
  have tr : t ⊆ r := Finset.insert_subset ir (Finset.insert_subset jr sr)
  have ct : t.card = 24 := by
    unfold t
    rw [Finset.card_insert_of_notMem (by simp [ne,is']),Finset.card_insert_of_notMem js,f.size]
  have mem : (turn (away c s) x).val ∈ away c t := by
    apply away_iff.mpr
    intro k mk
    rcases Finset.mem_insert.mp mk with rfl|m
    · exact xi
    rcases Finset.mem_insert.mp m with rfl|m
    · exact xj
    exact away_iff.mp (turn (away c s) x).property _ m
  have sub : Submodule.span F {x.val} ≤ rev (away c t) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (rev_mem mem)
  exact (single_width x).trans ((width_mono sub).trans (f.pair st tr cr ct hr big))

theorem Border.bounds (sr : s ⊆ r) (hr : height (part b r) ≤ 2) :
    finrank F (part b r) ≤ 8 ∧ finrank F (part b r) + 19 ≤ r.card ∧
    (23 ≤ r.card → finrank F (part b r) + 20 ≤ r.card) ∧
    (26 ≤ r.card → finrank F (part b r) + 21 ≤ r.card) := by
  have cs := f.size
  have lim := (rectangle _).trans (Nat.mul_le_mul (area _).1 hr)
  have small := (f.small (Finset.Subset.refl s) (by omega)
    ((height_mono (part_le b sr)).trans hr)).2
  have := grow_in b sr
  refine ⟨by omega,by omega,?_,?_⟩
  · intro high
    obtain ⟨t,st,tr,ct⟩ := Finset.exists_subsuperset_card_eq sr (by omega) high
    have := (f.small st ct.le ((height_mono (part_le b tr)).trans hr)).2
    have := grow_in b tr
    omega
  intro high
  obtain ⟨t,st,tr,ct⟩ := Finset.exists_subsuperset_card_eq sr (by omega) high
  have limt : ¬ 6 ≤ finrank F (part b t) := f.six_bad st ct ((height_mono (part_le b tr)).trans hr)
  have := grow_in b tr
  omega
end

-- Budget22
/-! At 25 positions the stronger ruling triple bound offsets the one extra B dimension allowed. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

theorem modified_budget {m t h b k : ℕ} (tot : t + m ≤ 42) (size : 22 ≤ t)
    (hh : 2 ≤ h ∧ h ≤ 3) (lo : 12 + (8-b) + (16-4*h-k) ≤ m)
    (bb : b ≤ 8 ∧ b + 19 ≤ t ∧ (23 ≤ t → b+20 ≤ t) ∧ (26 ≤ t → b+21 ≤ t))
    (cc : k ≤ 8 ∧ (4 ≤ k → 23 ≤ t) ∧ (5 ≤ k → k+20 ≤ t))
    (rr : h = 3 → k ≤ 4 ∧ (3 ≤ k → 26 ≤ t) ∧ (4 ≤ k → 28 ≤ t)) :
    Shape m t h b k := by
  rcases bb with ⟨b1,b2,b3,b4⟩
  by_cases mid : t = 25
  · unfold Shape leftOver
    rcases cc with ⟨k1,k2,k3⟩
    have := b3 (by omega)
    by_cases ht : h = 3
    · have := (rr ht).2.1
      omega
    omega
  exact (arithmetic tot (by omega) hh lo ⟨b1,b2,b3,fun k => b4 (by omega)⟩ cc
    (fun ht => ⟨(rr ht).1,fun _ => size,fun k => Nat.le_trans (by decide)
      ((rr ht).2.1 k),(rr ht).2.2⟩)).1

theorem Border.other_plane (st : Border a b c s) (w : width (part c p) ≤ 2) :
    finrank F (part c p) ≤ 8 ∧ (4 ≤ finrank F (part c p) → 23 ≤ p.card) ∧
    (5 ≤ finrank F (part c p) → finrank F (part c p) + 20 ≤ p.card) := by
  have := (rectangle _).trans (Nat.mul_le_mul w (area _).2)
  refine ⟨by omega,?_,fun d => narrow_cost st.eqn.cycle.cycle st.cap (back21 st.pc) st.pa st.pb
    (inside_fit c p) w d⟩
  intro d
  by_contra! small
  have ic := inputs_of st.eqn.cycle.cycle st.cap (back21 st.pc) st.pa st.pb
  exact (Nat.not_succ_le_self 3) (d.trans (three_small ic (inside_fit c p) (by omega) (.inr w)))

theorem Border.other_row (st : Border a b c s) (w : width (part c p) ≤ 1) :
    finrank F (part c p) ≤ 4 ∧ (3 ≤ finrank F (part c p) → 26 ≤ p.card) ∧
    (4 ≤ finrank F (part c p) → 28 ≤ p.card) := by
  have lim := (rectangle _).trans (Nat.mul_le_mul w (area _).2)
  have k : finrank F (part c p) ≤ 4 := by omega
  refine ⟨k,?_,?_⟩
  · intro d
    obtain ⟨L,le,dl⟩ := take_dim _ d
    obtain ⟨v,nv,P,dp,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
    exact (st.pc.triples26 v nv).1 P (dp.trans dl) p (fun y => inside_fit c p _ (le (inc y)))
  intro d
  obtain ⟨v,nv,P,dp,inc⟩ := row_rep _ w (by omega)
  have full := (planes_force_full st.eqn st.cap st.pa st.pb (back21 st.pc)).2.2
  exact (full v nv).1 P (dp.trans (le_antisymm k d)) p (fun y => inside_fit c p _ (inc y))

theorem Border.budget (st : Border a b c s) (dg : finrank F (away a s) = 3)
    (wg : width (away a s) = 2) (hg : 2 ≤ height (away a s) ∧ height (away a s) ≤ 3)
    (act : IsSupport (a.domRestrict (away a s)) p) :
    Shape p.card pᶜ.card (height (away a s)) (finrank F (away b p)) (finrank F (away c p)) := by
  have sub : s ⊆ pᶜ := by
    intro i m
    apply Finset.mem_compl.mpr
    intro ip
    obtain ⟨x,nx⟩ := (act i).mp ip
    exact nx (off_fit a s _ x.property i (fun k => Finset.mem_compl.mp k m))
  have fit : Fits a (away a s) p := fun x hx => on_actual act ⟨x,hx⟩
  obtain ⟨bh,cw⟩ := back st.eqn fit
  have lo := bill st.eqn act (surplus _ (by omega : width (away a s) < finrank F (away a s)))
  rw [wg] at lo
  have hb : height (part b pᶜ) ≤ 2 := by unfold part; rw [compl_compl]; omega
  have wc : width (part c pᶜ) ≤ 2 := by unfold part; rw [compl_compl]; omega
  have bnd := st.bounds sub hb
  have cnd := st.other_plane wc
  unfold part at bnd cnd
  rw [compl_compl] at bnd cnd
  have cs := st.size
  have le := Finset.card_le_card sub
  have tot : pᶜ.card + p.card ≤ 42 := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ p
    have := st.cap
    omega
  refine modified_budget tot (by omega) hg lo bnd cnd ?_
  intro h
  have row := st.other_row (p:=pᶜ) (by unfold part; rw [compl_compl]; omega)
  unfold part at row
  rwa [compl_compl] at row
end

-- NoThree22
/-! The tight twenty-position case also eliminates a three-dimensional neighbour at 22. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

omit [Fintype I] in
theorem no_plane_here (pa : Planes a) (sz : p.card ≤ 20) (fit : Fits a H p) :
    NoRuling H := by
  rintro K le ⟨v,P,nv,d,rfl|rfl⟩
  · have := (pa v nv).1 P d p (fun y => fit _ (le ⟨y,rfl⟩))
    omega
  have := (pa v nv).2 P d p (fun y => fit _ (le ⟨y,rfl⟩))
  omega

theorem Border.height_bound (st : Border a b c s)
    (w : width (away a s) = 2) : height (away a s) ≤ 3 := by
  have h := (sides st.eqn s).1
  have cs := st.size
  have small := (st.small (Finset.Subset.refl s) (by omega)
    (by unfold part; omega)).2
  have sz : sᶜ.card ≤ 20 := by rw [Finset.card_compl]; have := st.cap; omega
  obtain ⟨q,hq,sub⟩ := trim (off_fit a s)
  have grow := enlarge_by b q (sᶜ \ q)
  rw [Finset.union_sdiff_of_subset sub,Finset.card_sdiff_of_subset sub] at grow
  have le := Finset.card_le_card sub
  have price := bill st.eqn hq (cost_rev (flat (rev (away a s))))
  unfold part at small
  unfold height at *
  omega

theorem Border.not_three (st : Border a b c s) (dg : finrank F (away a s) = 3)
    (wg : width (away a s) ≤ 2) (live : ∀ i ∈ s, ∃ B ∈ part b s, b B i ≠ 0)
    (min8 : MinimumEight a) (ind : IndependentPairs b c) : False := by
  have cs := st.size
  have n := st.cap
  have sz : sᶜ.card ≤ 20 := by rw [Finset.card_compl]; omega
  have nr := no_plane_here st.pa sz (off_fit a s)
  have w : width (away a s) = 2 := le_antisymm wg (nr.wide (by omega))
  have lo : 2 ≤ height (away a s) := by
    by_contra! h
    unfold height at h
    exact h.not_ge (nr.reverse.wide (by rw [dim_rev]; omega))
  have hh := And.intro lo (st.height_bound w)
  obtain ⟨p,act,sub⟩ := trim (off_fit a s)
  have := Finset.card_le_card sub
  obtain ⟨m,t,hg,bd,cd,_⟩ := only_twenty st.eqn act w hh dg
    (st.budget dg w hh act) (by omega) nr min8 ind
  have eq : p = sᶜ := Finset.eq_of_subset_of_card_le sub (by omega)
  subst p
  have ha : part a sᶜ = away a s := by unfold part; rw [compl_compl]
  have hc : part c sᶜ = away c s := by unfold part; rw [compl_compl]
  have hb : height (part b s) ≤ 2 := by
    have := (sides st.eqn s).1
    unfold part
    omega
  have upper := (st.small (Finset.Subset.refl s) (by omega) hb).1
  have low : 2 ≤ width (away b sᶜ) := by
    by_contra! small
    have := thin_three st.pb (off_fit b sᶜ) (by omega) bd.ge
    rw [compl_compl] at this
    omega
  have ww : width (away b sᶜ) = 2 := le_antisymm upper low
  have cz := (sides st.eqn.cycle.cycle s).2
  have cz' := three_small (inputs_of st.eqn.cycle.cycle n (back21 st.pc) st.pa st.pb)
    (off_fit c s) (by omega) (.inl (by omega))
  have br : IsSupport (b.domRestrict (away b sᶜ)) sᶜᶜ := by
    rw [compl_compl]
    intro i
    constructor
    · intro m
      obtain ⟨x,mx,nx⟩ := live i m
      exact ⟨⟨x,mx⟩,nx⟩
    rintro ⟨x,nx⟩
    exact of_not_not fun k => nx (away_iff.mp x.property i (Finset.mem_compl.mpr k))
  have frame : TwentyOne.Frame a b c sᶜ := ⟨st.eqn,m,t,by rwa [ha],by rwa [ha],
    bd,br,ww,by rw [hc]; exact le_antisymm cz' st.three,by rw [hc]; exact st.avoid⟩
  have scene : Scene a b c sᶜ := ⟨frame,st.pa,st.pb,back21 st.pc,n,
    by rwa [ha],by rwa [ha],by rwa [ha],cd⟩
  exact scene.impossible min8 ind
end

-- Profile22
/-! The only remaining neighbour dimensions for either orientation on 22 positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {u : V} {P : Submodule F V}

theorem row22 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pb : Plane22 b) (pc : Plane22 c)
    (hu : u ≠ 0) (dp : finrank F P = 2)
    (cs : s.card = 22)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (min8 : MinimumEight a) (ind : IndependentPairs b c) :
    finrank F (away a s) = 2 ∧ finrank F (away c s) = 4 ∧
    width (away a s) = 2 ∧ height (away c s) = 3 ∧
    3 ≤ width (away c s) ∧ finrank F (part b s) = 2 := by
  have p1 := back21 pa
  have p2 := back21 pb
  have p3 := back21 pc
  obtain ⟨da,_,dc⟩ := automatic_four e n (weaken19 p1) (weaken19 p2) (weaken19 p3)
  have bound : sᶜ.card ≤ 20 := by rw [Finset.card_compl]; omega
  have dn := neighbours a b c e u P s loc
  change 28 ≤ s.card + finrank F (away a s) + finrank F (away c s) at dn
  have dg : finrank F (away a s) ≤ 3 := left_small e hu da dp (by omega) loc
  have live : Nontrivial P := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : P)
  have sub : away c s ≤ (rowAction u).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply miss_row (u:=u) e (show y.val ≠ 0 from fun h => ny (Subtype.ext h))
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,(loc i).mpr ⟨y,hi⟩⟩
  have dz := four_in_three e n (weaken20 p1) (weaken20 p2) (weaken20 p3) dc hu (by omega)
    (off_fit c s) sub
  have wh := into_three hu sub
  have f : Fits b ((ruling u).domRestrict P).range s := by
    rintro _ ⟨x,rfl⟩
    exact on_actual (r:=(b.comp (ruling u)).domRestrict P) loc x
  have wg := behind e.cycle f (off_fit a s) (fun _ m k => Finset.mem_compl.mp k m)
  rw [(ruling_size hu dp rfl).2] at wg
  have st : Border a b c s := ⟨e,n,p1,p2,pc,cs,by omega,no_plane_here p3 bound (off_fit c s)⟩
  have liveB (i) (m : i ∈ s) : ∃ B ∈ part b s, b B i ≠ 0 := by
    obtain ⟨y,hit⟩ := (loc i).mp m
    exact ⟨_,in_short f ⟨y,rfl⟩,hit⟩
  have ne : finrank F (away a s) ≠ 3 :=
    fun d => st.not_three d (by omega) liveB min8 ind
  have dg' : finrank F (away a s) = 2 := by omega
  have dz' : finrank F (away c s) = 4 := by omega
  have fh := dc _ _ (off_fit c s) (by omega) dz'.ge
  have wc := (sides e.cycle.cycle s).2
  have small : finrank F (part b s) ≤ 2 := by
    by_contra! big
    have := thin_three p2 (inside_fit b s) (by omega) big
    omega
  have inj : Function.Injective ((ruling u).domRestrict P) := by
    obtain ⟨j,nj⟩ : ∃ j, u j ≠ 0 := by by_contra! no; exact hu (funext no)
    intro x y hx
    ext i
    exact mul_right_cancel₀ nj (congrFun (congrFun hx i) j)
  have low := Submodule.finrank_mono (in_short f)
  rw [LinearMap.finrank_range_of_inj inj,dp] at low
  have nr := no_plane_here p1 bound (off_fit a s)
  have wide : 2 ≤ width (away a s) := by
    by_contra! k
    exact k.not_ge (nr.wide (by omega))
  exact ⟨dg',dz',by omega,by omega,fh.1,le_antisymm small low⟩

omit [Fintype I] in
theorem transpose22 (pa : Plane22 a) : Plane22 (a.comp transpose4) := by
  intro v hv
  rw [flip_row,flip_col]
  exact ⟨(pa v hv).2,(pa v hv).1⟩
end

end Audit43.Binary.TwentyTwo
end

noncomputable section
namespace Audit43.Binary.TwentyThree
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo Square
open scoped Classical

-- TwinLifts
/-! A nonzero check of rank at least two has at most two different lifts active on a given test. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

abbrev Eval (H : Space) := (evaluate H).range
abbrev Label (H : Space) := H →ₗ[F] F
abbrev Gen (H : Space) := V →ₗ[F] H →ₗ[F] V
abbrev Check (H : Space) := V →ₗ[F] ((H →ₗ[F] V) ⧸ Eval H)
abbrev tag {H : Space} (u : Gen H) : Check H := mark V (Eval H) u

def Unseen (l : Label H) := ∀ e ∈ Eval H, (∀ x, l x = 0 → e x = 0) → e = 0

structure WideFour (H : Space) : Prop where
  dim : finrank F H = 4
  w : width H = 4
  free : NoRuling H

variable {l m n : Label H} {u v w : Gen H} {x : H}

theorem Unseen.zero (nl : Unseen l) (hu : HasLabel u l) {y} (z : tag u y = 0) :
    u y = 0 := nl _ ((mark_zero _ _ _).mp z) (hu y)

theorem Unseen.eq (nl : Unseen l) (hu : HasLabel u l) (hv : HasLabel v l)
    (e : tag u = tag v) : u = v := by
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro y
  exact nl _ ((mark_zero _ _ _).mp (DFunLike.congr_fun
    (show mark V (Eval H) (u-v) = 0 from (map_sub (mark V (Eval H)) u v).trans (sub_eq_zero.mpr e)) y))
    (fun z hz => by rw [LinearMap.sub_apply,LinearMap.sub_apply,hu _ _ hz,hv _ _ hz,sub_zero])

theorem WideFour.pair (f : WideFour H) (l m : Label H) :
    finrank F (blind (Eval H) (l.ker ⊓ m.ker)) ≤ 2 := by
  let P := (l.ker ⊓ m.ker : Submodule F H)
  have sub : P.map H.subtype ≤ H := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have d : 2 ≤ finrank F (P.map H.subtype) := by
    rw [Submodule.finrank_map_subtype_eq]
    have k := two_cuts l m
    rw [f.dim] at k
    exact Nat.le_of_add_le_add_right (show 2+2 ≤ finrank F P + 2 from k)
  have lo : 2 ≤ width (P.map H.subtype) := by
    by_contra! h
    exact h.not_ge ((f.free.sub sub).wide (by omega))
  have := blind_dim H P
  rw [f.w] at this
  change finrank F (blind (evaluate H).range P) ≤ 2
  omega

theorem two_lifts (hu : HasLabel u l) (hv : HasLabel v m)
    (lx : l x = 1) (lm : l ≠ m) (eq : tag u = tag v) :
    (u-v).range ≤ blind (Eval H) (l.ker ⊓ m.ker) ∧
    finrank F (tag u).range ≤ finrank F (u-v).range := by
  have z : mark V (Eval H) (u-v) = 0 := (map_sub (mark V (Eval H)) u v).trans (sub_eq_zero.mpr eq)
  constructor
  · rintro _ ⟨y,rfl⟩
    refine ⟨(mark_zero _ _ _).mp (by rw [z]; rfl),?_⟩
    intro t h
    change u y t - v y t = 0
    rw [hu _ _ h.1,hv _ _ h.2,sub_zero]
  have le : (u-v).ker ≤ (tag u).ker := by
    intro y hy
    have uv : u y = v y := sub_eq_zero.mp (LinearMap.mem_ker.mp hy)
    have nz : l+m ≠ m := by
      intro e
      have q : l = 0 := add_right_cancel (e.trans (zero_add _).symm)
      exact zero_ne_one ((DFunLike.congr_fun q x).symm.trans lx)
    have : u y = 0 := isolated (hu y) (hv y) (hc:=fun _ _ => rfl) lm lm nz
      (c:=0) (by rw [uv,twice,add_zero])
    exact LinearMap.mem_ker.mpr ((mark_zero _ _ _).mpr (by rw [this]; exact Submodule.zero_mem _))
  have := Submodule.finrank_mono le
  have := (tag u).finrank_range_add_finrank_ker
  have := (u-v).finrank_range_add_finrank_ker
  omega

theorem WideFour.limit (f : WideFour H) (nl : Unseen l)
    (hu : HasLabel u l) (hv : HasLabel v m) (lx : l x = 1)
    (eq : tag u = tag v) (ne : u ≠ v) : finrank F (tag u).range ≤ 2 := by
  have lm : l ≠ m := by rintro rfl; exact ne (nl.eq hu hv eq)
  obtain ⟨le,b⟩ := two_lifts hu hv lx lm eq
  exact b.trans ((Submodule.finrank_mono le).trans (f.pair l m))
end

-- ThreeLifts
/-! Three distinct lifts at one active test would force all evaluations to vanish at a nonzero matrix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {l m n : Label H} {u v w : Gen H} {x : H}

theorem WideFour.no_cover_three (f : WideFour H) (l m n : Label H) :
    ¬ Eval H ≤ blind (Eval H) (l.ker ⊓ m.ker) ⊔ blind (Eval H) (l.ker ⊓ n.ker) := by
  intro le
  let P := (l.ker ⊓ m.ker : Submodule F H)
  have a := two_cuts l m
  have b := scalar_cut n
  have d := Submodule.finrank_sup_add_finrank_inf_eq P n.ker
  have k := Submodule.finrank_le (P ⊔ n.ker)
  have dim := f.dim
  change finrank F H ≤ finrank F P + 2 at a
  have sub : Eval H ≤ blind (Eval H) (P ⊓ n.ker) := by
    refine le.trans (sup_le ?_ ?_)
    · exact fun e h => ⟨h.1,fun x hx => h.2 x hx.1⟩
    exact fun e h => ⟨h.1,fun x hx => h.2 x ⟨hx.1.1,hx.2⟩⟩
  have up := Submodule.finrank_mono sub
  let K := (P ⊓ n.ker : Submodule F H).map H.subtype
  have bd := blind_dim H (P ⊓ n.ker)
  change width H ≤ finrank F (blind (evaluate H).range (P ⊓ n.ker)) at up
  have z : width K = 0 := by unfold K; omega
  have g := rectangle K
  rw [z,zero_mul] at g
  unfold K at g
  rw [Submodule.finrank_map_subtype_eq] at g
  omega

theorem WideFour.three_bad (f : WideFour H) (nl : Unseen l)
    (hu : HasLabel u l) (hv : HasLabel v m) (hw : HasLabel w n)
    (lx : l x = 1) (mx : m x = 1) (nx : n x = 1)
    (lm : l ≠ m) (ln : l ≠ n) (mn : m ≠ n)
    (uv : tag u = tag v) (uw : tag u = tag w) (hi : 2 ≤ finrank F (tag u).range) : False := by
  have bad : m+l ≠ n := by
    intro eq
    have t : m x + l x = n x := DFunLike.congr_fun eq x
    rw [lx,mx,nx,twice] at t
    exact zero_ne_one t
  obtain ⟨le₁,r₁⟩ := two_lifts hu hv lx lm uv
  obtain ⟨le₂,r₂⟩ := two_lifts hu hw lx ln uw
  let P := (u-v).range
  let Q := (u-w).range
  have off : P ⊓ Q = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨y,rfl⟩,z,hz⟩
    change u z - w z = u y - v y at hz
    have k : v y + u (z-y) + (-w z) = 0 := by
      rw [map_sub,show u z = u y - v y + w z from sub_eq_iff_eq_add.mp hz]
      abel
    have e := isolated (hv y) (hu (z-y)) (c:=-w z)
      (fun t h => by rw [LinearMap.neg_apply,hw z t h,neg_zero]) lm.symm mn bad k
    have y0 : tag u y = 0 := by
      rw [uv]
      exact (mark_zero _ _ _).mpr (by rw [e]; exact Submodule.zero_mem _)
    have z0 := nl.zero hu y0
    change u y - v y = 0
    rw [e,z0,sub_zero]
  have inc : P ⊔ Q ≤ Eval H := sup_le (fun _ a => (le₁ a).1) (fun _ a => (le₂ a).1)
  have eq : P ⊔ Q = Eval H := by
    apply Submodule.eq_of_le_of_finrank_le inc
    have := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [off,finrank_bot] at this
    change finrank F (tag u).range ≤ finrank F P at r₁
    change finrank F (tag u).range ≤ finrank F Q at r₂
    rw [show finrank F (Eval H) = 4 from f.w]
    omega
  exact f.no_cover_three l m n (eq.ge.trans (sup_le_sup le₁ le₂))
end

-- ActiveChecks
/-! Active members of an independent list must detect all four columns, even through scalar evaluations. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

structure Dark (g : I → Gen H) (l : I → Label H) (x : H) : Prop extends WideFour H where
  lab : ∀ i, HasLabel (g i) (l i)
  hit : ∀ i, l i x = 1
  miss : ∀ i, Unseen (l i)
  ind : LinearIndependent F g
  small : finrank F (checks (Eval H) g) ≤ 2
  many : 4 + finrank F (checks (Eval H) g) ≤ Fintype.card I
  test : ∃ d : I → V →ₗ[F] F, (∀ i y, tag (g i) y = 0 → d i y = 0) ∧
    ∀ y, (∀ i, d i y = 0) → y = 0

namespace Dark
variable {g : I → Gen H} {l : I → Label H} {x : H} (f : Dark g l x) {i j k : I}

abbrev ink (g : I → Gen H) (i : I) := tag (g i)

omit [Fintype I] in
theorem mem (i : I) : ink g i ∈ checks (Eval H) g := Submodule.subset_span ⟨i,rfl⟩

include f

theorem live (i : I) : ink g i ≠ 0 := by
  intro e
  exact f.ind.ne_zero i (LinearMap.ext (fun y => (f.miss i).zero (f.lab i) (DFunLike.congr_fun e y)))

theorem rank_limit (ij : i ≠ j) (eq : ink g i = ink g j) :
    finrank F (ink g i).range ≤ 2 :=
  f.toWideFour.limit (f.miss i) (f.lab i) (f.lab j) (f.hit i) eq
    (fun e => ij (f.ind.injective e))

theorem diff (ij : i ≠ j) (eq : ink g i = ink g j) : l i ≠ l j := by
  intro z
  exact ij (f.ind.injective ((f.miss i).eq (f.lab i) (z.symm ▸ f.lab j) eq))

theorem joint (ne : ink g i ≠ ink g j) :
    (ink g i).ker ⊓ (ink g j).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro y hy
  let W := checks (Eval H) g
  let P := W ⊓ (LinearMap.applyₗ y).ker
  have mi : ink g i ∈ P := ⟨mem i,hy.1⟩
  have mj : ink g j ∈ P := ⟨mem j,hy.2⟩
  have big := two_points _ mi mj (f.live _) (f.live _) ne
  have eq : P = W := Submodule.eq_of_le_of_finrank_le inf_le_left (f.small.trans big)
  obtain ⟨d,zero,det⟩ := f.test
  exact det y fun k => zero k y (show ink g k ∈ P from eq.symm ▸ mem k).2

theorem pair_cost (ne : ink g i ≠ ink g j) :
    4 ≤ finrank F (ink g i).range + finrank F (ink g j).range := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ink g i).ker (ink g j).ker
  rw [f.joint ne,finrank_bot] at h
  have d := Submodule.finrank_le ((ink g i).ker ⊔ (ink g j).ker)
  have := (ink g i).finrank_range_add_finrank_ker
  have := (ink g j).finrank_range_add_finrank_ker
  have := vdim
  omega

theorem count_ink (t : Finset I) :
    (t.image (ink g)).card + 1 ≤ 2 ^ finrank F (checks (Eval H) g) := by
  let W := checks (Eval H) g
  obtain ⟨inst,num⟩ := binary_size W
  have sub : insert 0 (t.image (ink g)) ⊆ Finset.univ.image (fun e : W => e.val) := by
    intro e me
    have m : e ∈ W := by
      rcases Finset.mem_insert.mp me with rfl|m
      · exact W.zero_mem
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      exact mem i
    exact Finset.mem_image.mpr ⟨⟨e,m⟩,Finset.mem_univ _,rfl⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  have off : 0 ∉ t.image (ink g) := by
    intro k
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp k
    exact f.live i e
  rw [Finset.card_insert_of_notMem off,Finset.card_univ,num] at h
  exact h

theorem high (i : I) : 2 ≤ finrank F (ink g i).range := by
  by_contra! low
  let t := Finset.univ.filter fun j => ink g j ≠ ink g i
  have inj : Set.InjOn (ink g) (↑t) := by
    intro j mj k _ eq
    have cost := f.pair_cost (Finset.mem_filter.mp mj).2
    by_contra ne
    have := f.rank_limit ne eq
    omega
  have off : ink g i ∉ t.image (ink g) := by
    intro a
    obtain ⟨j,m,e⟩ := Finset.mem_image.mp a
    exact (Finset.mem_filter.mp m).2 e
  have bound := (f.count_ink (insert i t)).trans (Nat.pow_le_pow_right (by decide) f.small)
  rw [Finset.image_insert,Finset.card_insert_of_notMem off,Finset.card_image_of_injOn inj] at bound
  obtain ⟨d,zero,det⟩ := f.test
  let P := (ink g i).ker
  let r : P →ₗ[F] (t → F) := LinearMap.pi fun j => (d j.val).domRestrict P
  have one : Function.Injective r := by
    apply (injective_iff_map_eq_zero r).mpr
    intro y hy
    apply Subtype.ext
    apply det
    intro j
    by_cases e : ink g j = ink g i
    · exact zero j _ (show ink g j y = 0 by rw [e]; exact y.property)
    exact congrFun hy ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
  have up := Submodule.finrank_le r.range
  rw [LinearMap.finrank_range_of_inj one,finrank_pi,Fintype.card_coe] at up
  have := (ink g i).finrank_range_add_finrank_ker
  have := vdim
  unfold P at up
  omega

end Dark
end

-- SixActive
/-! Equality forces six active terms, two over each of three checks. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

namespace Dark
variable {g : I → Gen H} {l : I → Label H} {x : H} (f : Dark g l x) {i j k : I}
include f

theorem no_three (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : ink g i = ink g j) (b : ink g i = ink g k) : False :=
  f.toWideFour.three_bad (f.miss i) (f.lab i) (f.lab j) (f.lab k)
    (f.hit i) (f.hit j) (f.hit k) (f.diff ij a) (f.diff ik b) (f.diff jk (a.symm.trans b))
    a b (f.high i)

omit f in
def bucket (g : I → Gen H) (q : Check H) := Finset.univ.filter fun i => ink g i = q

theorem two (q : Check H) : (bucket g q).card ≤ 2 := by
  by_contra! large
  obtain ⟨t,sub,sz⟩ := Finset.exists_subset_card_eq (show 3 ≤ (bucket g q).card by omega)
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp sz
  have get (i : I) (m : i ∈ ({a,b,c} : Finset I)) : ink g i = q :=
    (Finset.mem_filter.mp (sub m)).2
  exact f.no_three ab ac bc ((get a (by simp)).trans (get b (by simp)).symm)
    ((get a (by simp)).trans (get c (by simp)).symm)

theorem full : (Finset.univ.image (ink g)).card = 3 ∧
    ∀ q ∈ Finset.univ.image (ink g), (bucket g q).card = 2 := by
  let t := Finset.univ.image (ink g)
  have sub : Finset.univ ⊆ t.biUnion (bucket g) := by
    intro i m
    exact Finset.mem_biUnion.mpr ⟨ink g i,Finset.mem_image_of_mem _ m,Finset.mem_filter.mpr ⟨m,rfl⟩⟩
  have a := (Finset.card_le_card sub).trans Finset.card_biUnion_le
  rw [Finset.card_univ] at a
  have b : ∑ q ∈ t, (bucket g q).card ≤ ∑ _q ∈ t, 2 := Finset.sum_le_sum fun i _ => f.two i
  have sm := f.count_ink Finset.univ
  change t.card + 1 ≤ _ at sm
  have h := a.trans b
  rw [Finset.sum_const,smul_eq_mul] at h
  have d := f.small
  have n := f.many
  have eq : finrank F (checks (Eval H) g) = 2 := by
    by_contra! lt
    have := sm.trans (Nat.pow_le_pow_right (by decide) (show finrank F (checks (Eval H) g) ≤ 1 by omega))
    omega
  rw [eq] at sm
  refine ⟨show t.card = 3 by omega,?_⟩
  intro q m
  by_contra ne
  have bad : ∑ q ∈ t, (bucket g q).card < ∑ _q ∈ t, 2 :=
    Finset.sum_lt_sum (fun i _ => f.two i) ⟨q,m,lt_of_le_of_ne (f.two q) ne⟩
  rw [Finset.sum_const,smul_eq_mul] at bad
  omega

theorem twin (i : I) : ∃ j, i ≠ j ∧ ink g i = ink g j := by
  have sz := f.full.2 (ink g i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨j,m⟩ := Finset.card_pos.mp (show 0 < ((bucket g (ink g i)).erase i).card by
    rw [Finset.card_erase_of_mem (show i ∈ bucket g (ink g i) from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩),sz]; decide)
  obtain ⟨ne,m⟩ := Finset.mem_erase.mp m
  exact ⟨_,ne.symm,(Finset.mem_filter.mp m).2.symm⟩

theorem exact_rank (i : I) : finrank F (ink g i).range = 2 := by
  obtain ⟨j,ne,e⟩ := f.twin i
  exact le_antisymm (f.rank_limit ne e) (f.high i)

theorem line : ∃ i j k, ink g i ≠ ink g j ∧ ink g i ≠ ink g k ∧ ink g j ≠ ink g k ∧
    ink g i + ink g j = ink g k := by
  obtain ⟨p,q,r,pq,pr,qr,e⟩ := Finset.card_eq_three.mp f.full.1
  have get (u) (m : u ∈ ({p,q,r} : Finset (Check H))) : ∃ i, ink g i = u := by
    rw [← e] at m
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp m
    exact ⟨i,hi⟩
  obtain ⟨i,rfl⟩ := get p (by simp)
  obtain ⟨j,rfl⟩ := get q (by simp)
  obtain ⟨k,rfl⟩ := get r (by simp)
  refine ⟨i,j,k,pq,pr,qr,?_⟩
  let W := checks (Eval H) g
  let P := Submodule.span F {ink g j}
  have le : P ≤ W := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem j))
  have size : finrank F W ≤ finrank F P + 1 := by
    unfold P; rw [finrank_span_singleton (f.live j)]; exact f.small
  have ni : ink g i ∉ P := fun m => pq ((on_line m).resolve_left (f.live i))
  have nk : ink g k ∉ P := fun m => qr ((on_line m).resolve_left (f.live k)).symm
  have z := outside_coset le size (mem i) (mem k) ni nk
  have eq := (on_line z).resolve_left (sub_ne_zero.mpr pr)
  have a : ink g i = ink g j + ink g k := sub_eq_iff_eq_add.mp eq
  rw [a,add_comm (ink g j) (ink g k),add_assoc,twice,add_zero]

end Dark
end

-- CommonLabel
/-! The three rank-two checks have the same image. A common label would give a dependence. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

namespace Dark
variable {g : I → Gen H} {l : I → Label H} {x : H} (f : Dark g l x) {i j k : I}
include f

theorem share_range (ik : ink g i ≠ ink g k) (sum : ink g i + ink g j = ink g k) :
    (ink g i).range ≤ (ink g j).range := by
  let P := (ink g k).ker
  let h := (ink g i).domRestrict P
  have inj : Function.Injective h := by
    apply (injective_iff_map_eq_zero h).mpr
    intro y hy
    have a : y.val ∈ (ink g i).ker ⊓ (ink g k).ker := ⟨hy,y.property⟩
    rw [f.joint ik] at a
    exact Subtype.ext a
  have lo : h.range ≤ (ink g i).range := by rintro _ ⟨y,rfl⟩; exact ⟨y.val,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le lo (by
    rw [LinearMap.finrank_range_of_inj inj,f.exact_rank i]
    have b := (ink g k).finrank_range_add_finrank_ker
    rw [vdim,f.exact_rank k] at b
    unfold P
    omega)
  rw [← eq]
  rintro _ ⟨y,rfl⟩
  have e : ink g i y.val + ink g j y.val = 0 :=
    (DFunLike.congr_fun sum y.val).trans (LinearMap.mem_ker.mp y.property)
  exact ⟨y.val,((add_zero_iff _ _).mp e).symm⟩

theorem shared (i j : I) (le : (ink g j).range ≤ (ink g i).range) :
    ∃ k, ink g k = ink g j ∧ l k = l i := by
  obtain ⟨k,jk,e⟩ := f.twin j
  by_cases eq : l j = l i
  · exact ⟨j,rfl,eq⟩
  by_cases eq' : l k = l i
  · exact ⟨k,e.symm,eq'⟩
  let h := ink g i
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective h.rangeRestrict
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,y,rfl⟩; exact ⟨y,rfl⟩))
  let b := (ink g j).codRestrict h.range (fun y => le ⟨y,rfl⟩)
  let t := r.comp b
  have m : tag (g j) = tag ((g i).comp t) := by
    apply LinearMap.ext
    intro y
    exact (congrArg Subtype.val (DFunLike.congr_fun hr (b y))).symm
  exact False.elim (f.toWideFour.three_bad (f.miss j) (f.lab j) (f.lab k)
    (w:=(g i).comp t) (fun y => f.lab i (t y)) (f.hit j) (f.hit k) (f.hit i)
    (f.diff jk e) eq eq' e m (f.high j))

theorem impossible : False := by
  obtain ⟨i,j,k,ij,ik,jk,line⟩ := f.line
  have ji := f.share_range jk ((add_comm _ _).trans line)
  have rev : ink g k + ink g i = ink g j := by
    rw [← line,add_comm (ink g i) (ink g j),add_assoc,twice,add_zero]
  have ki := f.share_range jk.symm rev
  obtain ⟨m,em,lm⟩ := f.shared i j ji
  obtain ⟨n,en,ln⟩ := f.shared i k ki
  have lab : HasLabel (g i + g m) (l i) := by
    intro y z hz
    change g i y z + g m y z = 0
    rw [f.lab i _ _ hz,f.lab m _ _ (lm.symm ▸ hz),add_zero]
  have e : tag (g i + g m) = tag (g n) :=
    (map_add (mark V (Eval H)) (g i) (g m)).trans
      (show ink g i + ink g m = ink g n by rw [em,en,line])
  have bad := (f.miss i).eq lab (ln ▸ f.lab n) e
  apply f.ind.notMem_span n
  rw [← bad]
  refine Submodule.add_mem _ (Submodule.subset_span ⟨i,?_,rfl⟩) (Submodule.subset_span ⟨m,?_,rfl⟩)
  · exact fun hn => ik ((congrArg (ink g) hn).trans en)
  exact fun hn => jk (em.symm.trans ((congrArg (ink g) hn).trans en))

end Dark
end

-- SimpleFour
/-! An eighteen-term formula of minimum weight six forces a rank-one basis. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)}

omit [Fintype I] in
theorem read_test {g : I → Gen H} (cov : Covers (Eval H) g) (x : H) (nx : x ≠ 0) :
    ∃ d : V →ₗ[F] F, ∀ y, (∀ i, d (g i y x) = 0) → y = 0 := by
  obtain ⟨e,m,ex⟩ : ∃ e ∈ Eval H, e x ≠ 0 := by
    by_contra! none
    exact nx (separate_eval H x none)
  obtain ⟨d,one⟩ := Projective.exists_dual_eq_one F ex
  refine ⟨d,?_⟩
  intro y vanish
  by_contra ny
  obtain ⟨r,rr⟩ := Projective.exists_dual_eq_one F ny
  let L : V →ₗ[F] Eval H := r.smulRight ⟨e,m⟩
  let v : Gen H →ₗ[F] F :=
    { toFun := fun t => d (t y x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  have le : Submodule.span F (Set.range g) ≤ v.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact vanish i
  have z : d ((r y • e) x) = 0 := le (cov L)
  rw [rr,one_smul,one] at z
  exact one_ne_zero z

theorem WideFour.seen (f : WideFour H) (rep : Formula H h a b) (cap : Fintype.card I ≤ 18)
    (lo : ∀ x, x ≠ 0 → 6 ≤ wt h x) :
    Detects h (Finset.univ.filter (Weak (Eval H) h)) := by
  intro x miss
  by_contra nx
  let v := generator h b
  obtain ⟨J,k,inj,span,li⟩ := exists_linearIndependent' F v
  let inst := Fintype.ofInjective k inj
  let G := v ∘ k
  have cov : Covers (Eval H) G := by
    intro l
    unfold G
    rw [span]
    exact covers_trace rep l
  let t := Finset.univ.filter fun j => h x (k j) = 1
  let g := fun j : t => G j.val
  let l := fun j : t => (LinearMap.proj (k j.val)).comp h
  have hit (j : t) : l j x = 1 := (Finset.mem_filter.mp j.property).2
  have lab (j : t) : HasLabel (g j) (l j) := by
    intro y z hz
    ext i
    change h z (k j.val) * _ = 0
    rw [show h z (k j.val) = 0 from hz,zero_mul]
  have un (j : t) : Unseen (l j) := by
    intro e he zero
    by_contra ne
    have bad := miss (k j.val) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e,he,ne,zero⟩)
    exact zero_ne_one (bad.symm.trans (hit j))
  have sub : checks (Eval H) g ≤ checks (Eval H) G := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.subset_span ⟨j.val,rfl⟩
  have bound := check_budget cov
  rw [vdim,show finrank F (Eval H) = 4 from f.w,finrank_span_eq_card li] at bound
  have n := Fintype.card_le_of_injective k inj
  have lim := Submodule.finrank_mono sub
  have lack : Fintype.card J ≤ t.card + 12 := by
    have inc : tᶜ.image k ⊆ (ones h Finset.univ x)ᶜ := by
      intro i m
      obtain ⟨j,mj,rfl⟩ := Finset.mem_image.mp m
      exact Finset.mem_compl.mpr fun z => Finset.mem_compl.mp mj
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp z).2⟩)
    have z := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ inj,Finset.card_compl,Finset.card_compl] at z
    have kx := lo x nx
    unfold wt at kx
    omega
  have ind : LinearIndependent F g := li.comp (fun j : t => j.val) Subtype.val_injective
  apply Dark.impossible (g:=g) (l:=l) (x:=x)
  refine ⟨f,lab,hit,un,ind,by omega,by rw [Fintype.card_coe]; omega,?_⟩
  obtain ⟨d,det⟩ := read_test cov x nx
  refine ⟨fun i => d.comp ((LinearMap.applyₗ x).comp (g i)),?_,?_⟩
  · intro i y e
    change d (g i y x) = 0
    rw [(un i).zero (lab i) e,LinearMap.zero_apply,map_zero]
  intro y z
  apply det
  intro i
  by_cases m : i ∈ t
  · exact z ⟨i,m⟩
  have eq := (binary_scalar (h x (k i))).resolve_right
    (fun hi => m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
  have gg : G i y x = 0 := by
    ext j
    change h x (k i) * _ = 0
    rw [eq,zero_mul]
  rw [gg,map_zero]

theorem WideFour.basis (f : WideFour H) (rep : Formula H h a b) (cap : Fintype.card I ≤ 18)
    (lo : ∀ x, x ≠ 0 → 6 ≤ wt h x) :
    ∃ (J : Type) (_ : Fintype J) (v : Basis J F H) (u : J → V),
      ∀ j, Thin (evaluate H).range (v j) (u j) :=
  weak_basis (show finrank F (Eval H) = finrank F H from f.w.trans f.dim.symm)
    (f.seen rep cap lo)
end

-- Protect
/-! Protecting coordinates during two pivots. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

structure Sheet (h : H →ₗ[F] (I → F)) (a b : M →ₗ[F] (I → F))
    (D : Submodule F (I → F)) : Prop where
  cap : Fintype.card I ≤ 20
  rep : Formula H h a b
  low : ∀ x, x ≠ 0 → 8 ≤ wt h x
  nz : ∀ i, ∃ A, a A i ≠ 0
  dim : finrank F D = 2
  far : ∀ d ∈ D, ∀ T : Finset I, onSet T d → T.card ≤ 3 → d = 0
  vanish : ∀ x A d, d ∈ D → tri (h x) (a A) d = 0

variable (f : Sheet h a b D)
include f

theorem Sheet.change (g : M →ₗ[F] (I → F)) (ok : ∀ B, b B - g B ∈ D) :
    Formula H h a g := by
  intro z A B
  rw [f.rep]
  apply sub_eq_zero.mp
  have := f.vanish z A _ (ok B)
  simpa only [tri,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] using this

theorem Sheet.pick (safe : Detects D.subtype pᶜ) :
    ∃ (q : Finset I) (g : M →ₗ[F] (I → F)), q ⊆ pᶜ ∧ q.card = 2 ∧
      Formula H h a g ∧ ∀ B i, i ∈ q → g B i = 0 := by
  obtain ⟨q,inc,eq,det⟩ := information D.subtype _ safe
  obtain ⟨d,kill⟩ := solve_on b D.subtype q det
  refine ⟨q,b - D.subtype.comp d,inc,eq.trans f.dim,f.change _ ?_,?_⟩
  · intro B
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,sub_sub_cancel]
    exact (d B).property
  intro B i m
  exact sub_eq_zero.mpr (kill B i m)

theorem Sheet.safe (sz : p.card ≤ 3) : Detects D.subtype pᶜ := by
  intro d z
  exact Subtype.ext (f.far _ d.property p (fun i m => z i (Finset.mem_compl.mpr m)) sz)

omit f in
theorem drop (rep : Formula H h a b) (zero : ∀ B i, i ∈ q → b B i = 0) :
    Formula H ((readAt qᶜ).comp h) ((readAt qᶜ).comp a) ((readAt qᶜ).comp b) := by
  intro z A B
  rw [rep]
  let w (i : I) := h z i * a A i * b B i
  calc
    _ = ∑ i ∈ qᶜ, w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ m
      dsimp [w]
      rw [zero B i (by simpa using m),mul_zero]
    _ = _ := Finset.sum_subtype qᶜ (fun _ => Iff.rfl) w

omit f [Fintype I] in
theorem rest_weight (h : H →ₗ[F] (I → F)) (q : Finset I) (x : H) :
    wt ((readAt q).comp h) x = (ones h q x).card := by
  have eq : (ones ((readAt q).comp h) Finset.univ x).image Subtype.val = ones h q x := by
    ext i
    rw [Finset.mem_image,show ones h q x = q.filter (fun i => h x i = 1) from rfl,Finset.mem_filter]
    constructor
    · rintro ⟨j,m,rfl⟩
      exact ⟨j.property,(Finset.mem_filter.mp m).2⟩
    exact fun ⟨m,e⟩ => ⟨⟨i,m⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩
  rw [wt,← eq,Finset.card_image_of_injective _ Subtype.val_injective]

theorem Sheet.basis (u : WideFour H) :
    ∃ (J : Type) (_ : Fintype J) (v : Basis J F H) (w : J → V),
      ∀ j, Thin (evaluate H).range (v j) (w j) := by
  obtain ⟨q,g,_,eq,rep,zero⟩ := f.pick (f.safe (p:=∅) (by simp))
  apply u.basis (drop rep zero)
  · rw [Fintype.card_coe,Finset.card_compl,eq]
    have := f.cap
    omega
  intro x nx
  rw [rest_weight]
  have lo := f.low x nx
  have le : ones h Finset.univ x ⊆ q ∪ ones h qᶜ x := by
    intro i m
    by_cases hi : i ∈ q
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr hi,(Finset.mem_filter.mp m).2⟩)
  have t := (Finset.card_le_card le).trans (Finset.card_union_le _ _)
  unfold wt at lo
  omega
end

-- DeletePairs
/-! Annihilating a set of labels by full-width tests, and a binary obstruction on four positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

def Sound (h : H →ₗ[F] (I → F)) (p : Finset I) : Prop :=
  ∀ v : V, (∀ z : H, (∀ i ∈ p, h z i = 0) → evaluate H v z = 0) → v = 0

omit [Fintype I] in
theorem Sound.sub (ok : Sound h p) (le : t ⊆ p) : Sound h t :=
  fun v van => ok v fun z zero => van z fun i m => zero i (le m)

theorem Sound.kill (ok : Sound h p) (rep : Formula H h a b)
    (zero : ∀ B i, i ∈ q → b B i = 0) {A : M} (fit : onSet (p ∪ q) (a A)) : A = 0 := by
  have cols (j : Fin 4) : (fun i => A i j) = (0 : V) := by
    apply ok
    intro z van
    ext k
    change mv z.val (fun i => A i j) k = 0
    rw [← probe,rep]
    apply Finset.sum_eq_zero
    intro i _
    by_cases m : i ∈ p
    · rw [van i m,zero_mul,zero_mul]
    by_cases n : i ∈ q
    · rw [zero _ i n,mul_zero]
    rw [fit i (by simp [m,n]),mul_zero,zero_mul]
  exact funext fun i => funext fun j => congrFun (cols j) i

theorem Sheet.room (f : Sheet h a b D) (inc : q ⊆ pᶜ) (two : q.card = 2)
    (sz : p.card ≤ 4) : p.card ≤ 2 + finrank F (away a (p ∪ q)ᶜ) := by
  let L := (readAt (p ∪ q)ᶜ).comp a
  have d : Disjoint p q := Finset.disjoint_left.mpr fun _ m n => Finset.mem_compl.mp (inc n) m
  have eq := L.finrank_range_add_finrank_ker
  have dm : finrank F M = 16 := by simp [M,Mat,finrank_pi_fintype]
  rw [dm] at eq
  have bnd := Submodule.finrank_le L.range
  rw [finrank_pi,Fintype.card_coe,Finset.card_compl,Finset.card_union_of_disjoint d,two] at bnd
  have := f.cap
  change p.card ≤ 2 + finrank F L.ker
  omega

theorem Sheet.limit (f : Sheet h a b D) (ok : Sound h p) : p.card ≤ 2 := by
  by_contra! too
  obtain ⟨t,le,eq⟩ := Finset.exists_subset_card_eq (show 3 ≤ p.card by omega)
  obtain ⟨q,g,inc,two,rep,zero⟩ := f.pick (f.safe eq.le)
  have bot : away a (t ∪ q)ᶜ = ⊥ := by
    apply eq_bot_iff.mpr
    intro A m
    exact (ok.sub le).kill rep zero (inside_fit a _ A m)
  have bnd := f.room inc two (by omega)
  rw [bot,finrank_bot] at bnd
  omega

theorem Sheet.four (f : Sheet h a b D) (eq : p.card = 4)
    (safe : Detects D.subtype pᶜ)
    (ok : ∀ t ⊆ p, t.card ≤ 2 → Sound h t) : False := by
  obtain ⟨q,g,inc,two,rep,zero⟩ := f.pick safe
  let L := away a (p ∪ q)ᶜ
  have van (A : L) (t : Finset p) (c : t.card ≤ 2)
      (support : onSet t (view a L p A)) : A.val = 0 := by
    have le : t.image Subtype.val ⊆ p := by
      rintro _ m
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
      exact i.property
    apply (ok _ le (Finset.card_image_le.trans c)).kill rep zero
    intro i m
    by_cases k : i ∈ p
    · exact support ⟨i,k⟩ fun n => m (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨⟨i,k⟩,n,rfl⟩))
    exact inside_fit a (p ∪ q) _ A.property i (fun h => m
      (Finset.mem_union_right _ ((Finset.mem_union.mp h).resolve_left k)))
  have dist : ThreeApart (view a L p).range := by
    rintro _ ⟨A,rfl⟩ nz t fit
    by_contra! bad
    exact nz ((congrArg (view a L p) (show A = 0 from
      Subtype.ext (van A t (by omega) fit))).trans (map_zero _))
  have det : Function.Injective (view a L p) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro A z
    exact Subtype.ext (van A ∅ (by simp) (by rw [z]; exact fun _ _ => rfl))
  have dim := LinearMap.finrank_range_of_inj det
  have bnd : p.card ≤ 2 + finrank F L := f.room inc two eq.le
  have n : Fintype.card p = 4 := (Fintype.card_coe _).trans eq
  exact code_bound p _ dist (by omega) (by omega) (by omega)
end

-- FourAxes
/-! Four rank-one tests with independent rows and pairwise distinct image lines. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

structure Split (x y : H) : Prop where
  rank : 2 ≤ xr (x+y)
  split : ∀ v, evaluate H v (x+y) = 0 → evaluate H v x = 0 ∧ evaluate H v y = 0

structure Axes (x y z w : H) : Prop where
  nx : x ≠ 0
  ny : y ≠ 0
  nz : z ≠ 0
  nw : w ≠ 0
  xy : Split x y
  xz : Split x z
  xw : Split x w
  yz : Split y z
  yw : Split y w
  zw : Split z w
  all : ∀ v, evaluate H v x = 0 → evaluate H v y = 0 → evaluate H v z = 0 →
    evaluate H v w = 0 → v = 0

variable {x y z w : H}

theorem Split.rev (u : Split x y) : Split y x := by
  constructor
  · rw [add_comm]; exact u.rank
  intro v m
  rw [add_comm] at m
  exact (u.split v m).symm

theorem Axes.flip (u : Axes x y z w) : Axes y x z w :=
  ⟨u.ny,u.nx,u.nz,u.nw,u.xy.rev,u.yz,u.yw,u.xz,u.xw,u.zw,
    fun v a b c d => u.all v b a c d⟩

theorem Axes.turn (u : Axes x y z w) : Axes x z w y :=
  ⟨u.nx,u.nz,u.nw,u.ny,u.xz,u.xw,u.xy,u.zw,u.yz.rev,u.yw.rev,
    fun v a b c d => u.all v a d b c⟩

theorem Axes.swap (u : Axes x y z w) : Axes z w x y :=
  ⟨u.nz,u.nw,u.nx,u.ny,u.zw,u.xz.rev,u.yz.rev,u.xw.rev,u.yw.rev,u.xy,
    fun v a b c d => u.all v c d a b⟩

theorem Sheet.axes (f : Sheet h a b D) (u : WideFour H) : ∃ x y z w : H, Axes x y z w := by
  obtain ⟨J,inst,d,l,thin⟩ := f.basis u
  let e := Fintype.equivFinOfCardEq ((finrank_eq_card_basis d).symm.trans u.dim)
  let g := d.reindex e
  have ok (j : Fin 4) : Thin (Eval H) (g j) (l (e.symm j)) := by
    simpa only [g,Basis.reindex_apply] using thin (e.symm j)
  have split (i j : Fin 4) (ne : i ≠ j) : Split (g i) (g j) := by
    have neq := g.injective.ne ne
    constructor
    · by_contra! bad
      obtain ⟨_,t⟩ := rank_small (show xr (g i + g j) ≤ 1 by omega)
      exact line_impossible u.free.apart (g.ne_zero i) (g.ne_zero j) neq (ok i) (ok j) t
    intro v zero
    rw [map_add,Square.add_zero_iff] at zero
    suffices a : evaluate H v (g i) = 0 from ⟨a,zero.symm.trans a⟩
    by_contra no
    have a := (on_line (ok i _ ⟨v,rfl⟩)).resolve_left no
    have b := (on_line (ok j _ ⟨v,rfl⟩)).resolve_left (fun z => no (zero.trans z))
    have eq := a.symm.trans (zero.trans b)
    exact neq (u.free.apart.images (g.ne_zero i) (g.ne_zero j) (ok i) (eq.symm ▸ ok j))
  refine ⟨g 0,g 1,g 2,g 3,g.ne_zero _,g.ne_zero _,g.ne_zero _,g.ne_zero _,
    split _ _ (by decide),split _ _ (by decide),split _ _ (by decide),
    split _ _ (by decide),split _ _ (by decide),split _ _ (by decide),?_⟩
  intro v a b c d
  have z : evaluate H v = 0 := by
    apply g.ext
    intro j
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases h with rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact d
  have sz := dims H
  rw [u.w] at sz
  have m : v ∈ orth H := z
  rw [Submodule.finrank_eq_zero.mp (show finrank F (orth H) = 0 by omega)] at m
  exact m
end

-- CountingCaps
/-! Two families of label sets have at most two members each. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

abbrev Pattern := F → F → F → F → Prop

def equalPairs (i j k m : F) := i = j ∧ k = m
def doublePairs (i j k m : F) := equalPairs i j k m ∧ (i ≠ 0 ∨ k ≠ 0)
def cross (i j k m : F) := k = m ∧ i+j = k
def triple (i j k m : F) := i = 0 ∧ j = 1 ∧ k = 1 ∧ m = 1

def cells (P : Pattern) (x y z w : I → F) := Finset.univ.filter fun i => P (x i) (y i) (z i) (w i)

abbrev tally (P : Pattern) (x y z w : I → F) := (cells P x y z w).card

@[simp] theorem in_cells {P : Pattern} {x y z w : I → F} {i : I} :
    i ∈ cells P x y z w ↔ P (x i) (y i) (z i) (w i) :=
  ⟨fun m => (Finset.mem_filter.mp m).2,fun ok => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ok⟩⟩

variable {x y z w : H}

theorem Axes.equal (u : Axes x y z w) (h : H →ₗ[F] (I → F)) :
    Sound h (cells equalPairs (h x) (h y) (h z) (h w)) := by
  intro v van
  obtain ⟨a,b⟩ := u.xy.split v (van _ (by
    intro i m
    rw [map_add,Pi.add_apply,Square.add_zero_iff]
    exact (in_cells.mp m).1))
  obtain ⟨c,d⟩ := u.zw.split v (van _ (by
    intro i m
    rw [map_add,Pi.add_apply,Square.add_zero_iff]
    exact (in_cells.mp m).2))
  exact u.all v a b c d

theorem Axes.other (u : Axes x y z w) (h : H →ₗ[F] (I → F)) :
    Sound h (cells cross (h x) (h y) (h z) (h w)) := by
  intro v van
  obtain ⟨c,d⟩ := u.zw.split v (van _ (by
    intro i m
    rw [map_add,Pi.add_apply,Square.add_zero_iff]
    exact (in_cells.mp m).1))
  have z0 := van (x+y+z) (by
    intro i m
    rw [map_add,Pi.add_apply,Square.add_zero_iff,map_add,Pi.add_apply]
    exact (in_cells.mp m).2)
  rw [map_add,c,add_zero] at z0
  obtain ⟨a,b⟩ := u.xy.split v z0
  exact u.all v a b c d

theorem Sheet.bound (f : Sheet h a b D) (u : Axes x y z w) :
    tally doublePairs (h x) (h y) (h z) (h w) ≤ 2 :=
  f.limit ((u.equal h).sub fun _ m => in_cells.mpr (in_cells.mp m).1)

theorem Sheet.tight_pair (f : Sheet h a b D) (u : Split x y) (le : wt h (x+y) ≤ 8)
    (d : I → F) (m : d ∈ D) (i : I) (ne : d i ≠ 0) : h x i = h y i := by
  let r := ((LinearMap.proj i).comp b).smulRight d
  let g := b - r
  have ok : Formula H h a g := by
    apply f.change
    intro B
    change b B - (b B - b B i • d) ∈ D
    rw [sub_sub_cancel]
    exact D.smul_mem _ m
  have zero : ∀ B j, j ∈ ({i} : Finset I) → g B j = 0 := by
    intro B j mj
    rw [Finset.mem_singleton.mp mj]
    change b B i - b B i * d i = 0
    rw [(binary_scalar _).resolve_left ne,mul_one,sub_self]
  have cost : 4 * xr (x+y) ≤ wt ((readAt ({i} : Finset I)ᶜ).comp h) (x+y) :=
    word_cost (drop ok zero) _
  rw [rest_weight] at cost
  by_contra bad
  have hit : i ∈ ones h Finset.univ (x+y) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,(binary_scalar _).resolve_left ?_⟩
    rwa [map_add,Pi.add_apply,Square.add_zero_iff]
  have sub : ones h ({i} : Finset I)ᶜ (x+y) ⊂ ones h Finset.univ (x+y) := by
    refine ⟨Finset.filter_subset_filter _ (Finset.subset_univ _),fun s => ?_⟩
    exact Finset.mem_compl.mp (Finset.mem_filter.mp (s hit)).1 (Finset.mem_singleton_self _)
  have := Finset.card_lt_card sub
  have rank := u.rank
  unfold wt at le
  omega
end

-- FourLabels
/-! Four independent labels can all be protected, but the remaining code cannot have distance three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

theorem Sheet.isolate (f : Sheet h a b D) {i : I} {d : I → F}
    (m : d ∈ D) (van : onSet p d) (x : H) (hit : h x i = 1)
    (only : ∀ j ∈ p, j ≠ i → h x j = 0) : d i = 0 := by
  obtain ⟨A,ne⟩ := f.nz i
  have sum := f.vanish x A d m
  rw [tri,Finset.sum_eq_single i] at sum
  · rw [hit,one_mul] at sum
    exact (mul_eq_zero.mp sum).resolve_left ne
  · intro j _ n
    by_cases k : j ∈ p
    · rw [only j k n,zero_mul,zero_mul]
    rw [van j k,mul_zero]
  · simp

theorem Sheet.six_pairs (f : Sheet h a b D) {i j k l : I} (eq : ({i,j,k,l} : Finset I).card = 4)
    (safe : Detects D.subtype ({i,j,k,l} : Finset I)ᶜ)
    (ij : Sound h {i,j})
    (ik : Sound h {i,k})
    (il : Sound h {i,l})
    (jk : Sound h {j,k})
    (jl : Sound h {j,l})
    (kl : Sound h {k,l}) : False := by
  apply f.four eq safe
  intro t sub lim
  obtain ⟨s,le,inc,sz⟩ := Finset.exists_subsuperset_card_eq sub lim (by omega)
  apply Sound.sub _ le
  obtain ⟨u,v,bad,rfl⟩ := Finset.card_eq_two.mp sz
  have a := inc (Finset.mem_insert_self u {v})
  have b := inc (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
  simp only [Finset.mem_insert,Finset.mem_singleton] at a b
  rcases a with rfl|rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl|rfl
  · exact (bad rfl).elim
  · exact ij
  · exact ik
  · exact il
  · rw [Finset.pair_comm]; exact ij
  · exact (bad rfl).elim
  · exact jk
  · exact jl
  · rw [Finset.pair_comm]; exact ik
  · rw [Finset.pair_comm]; exact jk
  · exact (bad rfl).elim
  · exact kl
  · rw [Finset.pair_comm]; exact il
  · rw [Finset.pair_comm]; exact jl
  · rw [Finset.pair_comm]; exact kl
  · exact (bad rfl).elim

variable {x y z w : H}

theorem Axes.missing_two (u : Axes x y z w) (h : H →ₗ[F] (I → F)) {i j : I}
    (a : triple (h x i) (h y i) (h z i) (h w i))
    (b : triple (h y j) (h x j) (h z j) (h w j)) : Sound h {i,j} := by
  obtain ⟨a1,a2,a3,a4⟩ := a
  obtain ⟨b1,b2,b3,b4⟩ := b
  apply (u.other h).sub
  intro k m
  rcases Finset.mem_insert.mp m with rfl|m
  · simp [cross,a1,a2,a3,a4]
  rw [Finset.mem_singleton.mp m]
  simp [cross,b1,b2,b3,b4]
end

-- Absent
/-! At least one of the four triple labels is absent. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {x y z w : H}

theorem Sheet.absent (f : Sheet h a b D) (u : Axes x y z w) :
    tally triple (h x) (h y) (h z) (h w) = 0 ∨
    tally triple (h y) (h x) (h z) (h w) = 0 ∨
    tally triple (h z) (h x) (h y) (h w) = 0 ∨
    tally triple (h w) (h x) (h y) (h z) = 0 := by
  by_contra! all
  obtain ⟨e,f1,g,j1⟩ := all
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero e)
  obtain ⟨ix,iy,iz,iw⟩ := in_cells.mp mi
  obtain ⟨j,mj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero f1)
  obtain ⟨jy,jx,jz,jw⟩ := in_cells.mp mj
  obtain ⟨k,mk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero g)
  obtain ⟨kz,kx,ky,kw⟩ := in_cells.mp mk
  obtain ⟨l,ml⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero j1)
  obtain ⟨lw,lx,ly,lz⟩ := in_cells.mp ml
  have ij : i ≠ j := by
    intro e
    have h0 := ix
    rw [e,jx] at h0
    exact one_ne_zero h0
  have ik : i ≠ k := by
    intro e
    have h0 := ix
    rw [e,kx] at h0
    exact one_ne_zero h0
  have il : i ≠ l := by
    intro e
    have h0 := ix
    rw [e,lx] at h0
    exact one_ne_zero h0
  have jk : j ≠ k := by
    intro e
    have h0 := jy
    rw [e,ky] at h0
    exact one_ne_zero h0
  have jl : j ≠ l := by
    intro e
    have h0 := jy
    rw [e,ly] at h0
    exact one_ne_zero h0
  have kl : k ≠ l := by
    intro e
    have h0 := kz
    rw [e,lz] at h0
    exact one_ne_zero h0
  have eq : ({i,j,k,l} : Finset I).card = 4 := by simp [ij,ik,il,jk,jl,kl]
  apply f.six_pairs eq
  · intro d zero
    have onP : onSet {i,j,k,l} d.val := fun t m => zero t (Finset.mem_compl.mpr m)
    apply Subtype.ext
    ext t
    by_cases mem : t ∈ ({i,j,k,l} : Finset I)
    · simp only [Finset.mem_insert,Finset.mem_singleton] at mem
      rcases mem with rfl|rfl|rfl|rfl
      · apply f.isolate d.property onP (y+z+w)
        · simp only [map_add,Pi.add_apply,iy,iz,iw]
          decide
        intro t mem ne
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl|rfl
        · exact (ne rfl).elim
        · simp only [map_add,Pi.add_apply,jy,jz,jw]
          decide
        · simp only [map_add,Pi.add_apply,ky,kz,kw]
          decide
        · simp only [map_add,Pi.add_apply,ly,lz,lw]
          decide
      · apply f.isolate d.property onP (x+z+w)
        · simp only [map_add,Pi.add_apply,jx,jz,jw]
          decide
        intro t mem ne
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl|rfl
        · simp only [map_add,Pi.add_apply,ix,iz,iw]
          decide
        · exact (ne rfl).elim
        · simp only [map_add,Pi.add_apply,kx,kz,kw]
          decide
        · simp only [map_add,Pi.add_apply,lx,lz,lw]
          decide
      · apply f.isolate d.property onP (x+y+w)
        · simp only [map_add,Pi.add_apply,kx,ky,kw]
          decide
        intro t mem ne
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl|rfl
        · simp only [map_add,Pi.add_apply,ix,iy,iw]
          decide
        · simp only [map_add,Pi.add_apply,jx,jy,jw]
          decide
        · exact (ne rfl).elim
        · simp only [map_add,Pi.add_apply,lx,ly,lw]
          decide
      · apply f.isolate d.property onP (x+y+z)
        · simp only [map_add,Pi.add_apply,lx,ly,lz]
          decide
        intro t mem ne
        simp only [Finset.mem_insert,Finset.mem_singleton] at mem
        rcases mem with rfl|rfl|rfl|rfl
        · simp only [map_add,Pi.add_apply,ix,iy,iz]
          decide
        · simp only [map_add,Pi.add_apply,jx,jy,jz]
          decide
        · simp only [map_add,Pi.add_apply,kx,ky,kz]
          decide
        · exact (ne rfl).elim
    exact onP t mem
  · exact u.missing_two h ⟨ix,iy,iz,iw⟩ ⟨jy,jx,jz,jw⟩
  · exact u.turn.missing_two h ⟨ix,iz,iw,iy⟩ ⟨kz,kx,kw,ky⟩
  · exact u.turn.turn.missing_two h ⟨ix,iw,iy,iz⟩ ⟨lw,lx,ly,lz⟩
  · exact u.flip.turn.missing_two h ⟨jy,jz,jw,jx⟩ ⟨kz,ky,kw,kx⟩
  · exact u.flip.turn.turn.missing_two h ⟨jy,jw,jx,jz⟩ ⟨lw,ly,lx,lz⟩
  · exact u.swap.missing_two h ⟨kz,kw,kx,ky⟩ ⟨lw,lz,lx,ly⟩
end

-- BitCounts
/-! Three inequalities obtained by summing pointwise inequalities for four bits. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

def score (P : Pattern) (x y z w : F) : ℕ := if P x y z w then 1 else 0
def one (x : F) : ℕ := if x = 1 then 1 else 0
def mass (x : I → F) := ∑ i, one (x i)

theorem mass_wt (h : H →ₗ[F] (I → F)) (x : H) : wt h x = mass (h x) := by
  simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl

theorem score_sum (P : Pattern) (x y z w : I → F) :
    ∑ i, score P (x i) (y i) (z i) (w i) = tally P x y z w := by
  simp only [score,Finset.sum_boole,Nat.cast_id]; rfl

theorem budget_bit (x y z w : F) :
    one x + one y + one z + one w ≤
    1 + score doublePairs x y z w +
      score doublePairs x z w y +
      score doublePairs x w y z +
      2 * (score triple x y z w +
        score triple y x z w +
        score triple z x y w +
        score triple w x y z) := by
  rcases binary_scalar x with rfl|rfl <;> rcases binary_scalar y with rfl|rfl <;>
    rcases binary_scalar z with rfl|rfl <;> rcases binary_scalar w with rfl|rfl <;>
    simp [one,score,doublePairs,equalPairs,triple]

theorem sides_bit (x y z w : F) :
    score triple x y z w + score triple y x z w ≤
    score cross x y z w := by
  rcases binary_scalar x with rfl|rfl <;> rcases binary_scalar y with rfl|rfl <;>
    rcases binary_scalar z with rfl|rfl <;> rcases binary_scalar w with rfl|rfl <;>
    simp [score,triple,cross,show (1 : F)+1 = 0 from by decide]

theorem overlap_bit (x y z w : F) :
    one (x+y) + 2 * score doublePairs x y z w +
      4 * (score triple z x y w + score triple w x y z) ≤
    one x + one y + 2 * score cross z w x y := by
  rcases binary_scalar x with rfl|rfl <;> rcases binary_scalar y with rfl|rfl <;>
    rcases binary_scalar z with rfl|rfl <;> rcases binary_scalar w with rfl|rfl <;>
    simp [one,score,doublePairs,equalPairs,triple,cross,show (1 : F)+1 = 0 from by decide]

theorem budget_sum (x y z w : I → F) :
    mass x + mass y + mass z + mass w ≤
    Fintype.card I + tally doublePairs x y z w +
      tally doublePairs x z w y +
      tally doublePairs x w y z +
      2 * (tally triple x y z w +
        tally triple y x z w +
        tally triple z x y w +
        tally triple w x y z) := by
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => budget_bit (x i) (y i) (z i) (w i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,
    score_sum] at le
  exact le

theorem sides_sum (x y z w : I → F) :
    tally triple x y z w + tally triple y x z w ≤
    tally cross x y z w := by
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => sides_bit (x i) (y i) (z i) (w i))
  simp only [Finset.sum_add_distrib,
    score_sum] at le
  exact le

theorem overlap_sum (x y z w : I → F) :
    mass (x+y) + 2 * tally doublePairs x y z w +
      4 * (tally triple z x y w + tally triple w x y z) ≤
    mass x + mass y + 2 * tally cross z w x y := by
  have le := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => overlap_bit (x i) (y i) (z i) (w i))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,
    score_sum] at le
  exact le
end

-- TwentySheet
/-! Tight sums of two tests pin the irrelevant code to at most two positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {x y z w : H}

theorem Sheet.eight (f : Sheet h a b D) (u : Axes x y z w)
    (none : tally triple (h x) (h y) (h z) (h w) = 0) : wt h (x+y) ≤ 8 := by
  have n := f.cap
  have bm := budget_sum (h x) (h y) (h z) (h w)
  have ab := f.bound u
  have ac := f.bound u.turn
  have ad := f.bound u.turn.turn
  have bc := (sides_sum _ _ _ _).trans (f.limit (u.flip.turn.other h))
  have bd := (sides_sum _ _ _ _).trans (f.limit (u.flip.turn.turn.other h))
  have cd := sides_sum (h z) (h w) (h x) (h y)
  have lim := f.limit (u.swap.other h)
  change tally cross (h z) (h w) (h x) (h y) ≤ 2 at lim
  have hit := overlap_sum (h x) (h y) (h z) (h w)
  rw [show tally triple (h y) (h z) (h w) (h x) = tally triple (h y) (h x) (h z) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto,
   show tally triple (h z) (h y) (h w) (h x) = tally triple (h z) (h x) (h y) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto] at bc
  rw [show tally triple (h y) (h w) (h x) (h z) = tally triple (h y) (h x) (h z) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto,
   show tally triple (h w) (h y) (h x) (h z) = tally triple (h w) (h x) (h y) (h z) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto] at bd
  rw [show tally triple (h z) (h w) (h x) (h y) = tally triple (h z) (h x) (h y) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto,
   show tally triple (h w) (h z) (h x) (h y) = tally triple (h w) (h x) (h y) (h z) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto] at cd
  have a₁ := f.low _ u.nx
  have a₂ := f.low _ u.ny
  have a₃ := f.low _ u.nz
  have a₄ := f.low _ u.nw
  simp only [mass_wt] at a₁ a₂ a₃ a₄ ⊢
  rw [map_add]
  omega

theorem Sheet.center (f : Sheet h a b D) (u : Axes x y z w)
    (none : tally triple (h x) (h y) (h z) (h w) = 0) : False := by
  have n1 := f.eight u none
  have n2 := f.eight u.turn ((show tally triple (h x) (h z) (h w) (h y) = tally triple (h x) (h y) (h z) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto).trans none)
  have n3 := f.eight u.turn.turn ((show tally triple (h x) (h w) (h y) (h z) = tally triple (h x) (h y) (h z) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto).trans none)
  have dim := f.dim
  have : Nontrivial D := (Module.finrank_pos_iff (R:=F) (M:=↥D)).mp (by omega)
  obtain ⟨d,ne⟩ := exists_ne (0 : D)
  apply ne
  apply Subtype.ext
  refine f.far d.val d.property _ ?_ ((f.limit (u.equal h)).trans (by decide))
  intro i miss
  by_contra bad
  have eq := fun {j : H} (s : Split x j) (n : wt h (x+j) ≤ 8) =>
    f.tight_pair s n d.val d.property i bad
  exact miss (in_cells.mpr ⟨eq u.xy n1,(eq u.xz n2).symm.trans (eq u.xw n3)⟩)

theorem Sheet.impossible (f : Sheet h a b D) (u : WideFour H) : False := by
  obtain ⟨x,y,z,w,v⟩ := f.axes u
  rcases f.absent v with a|a|a|a
  · exact f.center v a
  · exact f.center v.flip a
  · exact f.center v.turn.flip ((show tally triple (h z) (h x) (h w) (h y) = tally triple (h z) (h x) (h y) (h w) by
    apply congrArg Finset.card; ext i; simp only [in_cells,triple]; tauto).trans a)
  · exact f.center v.turn.turn.flip a
end

-- RulingDistance
/-! Restrict the ruling off an actual plane. The remaining code has dimension two and distance four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {P : Submodule F V} {u : V} {r₀ : V →ₗ[F] (I → F)}

theorem kernel22 (lo : Lower r₀ 3 26) (dp : finrank F P = 2)
    (fit : ∀ y : P, onSet s (r₀ y.val)) (cs : s.card ≤ 25) :
    ((readAt sᶜ).comp r₀).ker = P := by
  let L := (readAt sᶜ).comp r₀
  have sub : P ≤ L.ker := by
    intro y hy
    apply LinearMap.mem_ker.mpr
    exact funext fun i => fit ⟨_,hy⟩ i (Finset.mem_compl.mp i.property)
  symm
  apply Submodule.eq_of_le_of_finrank_le sub
  by_contra! big
  obtain ⟨Q,inc,eq⟩ := take_dim L.ker (show 3 ≤ finrank F L.ker by omega)
  have low := lo Q eq s (fun x i m => congrFun (LinearMap.mem_ker.mp
    (inc x.property)) ⟨i,Finset.mem_compl.mpr m⟩)
  omega

theorem code22 (lo : Lower r₀ 3 26) (dp : finrank F P = 2)
    (fit : ∀ y : P, onSet s (r₀ y.val)) (cs : s.card = 22) :
    let D := ((readAt sᶜ).comp r₀).range
    finrank F D = 2 ∧ ∀ d ∈ D, ∀ T : Finset (↥sᶜ), onSet T d → T.card ≤ 3 → d = 0 := by
  intro D
  have k := kernel22 lo dp fit (by omega)
  constructor
  · have eq := ((readAt sᶜ).comp r₀).finrank_range_add_finrank_ker
    rw [k,dp,vdim] at eq
    change finrank F ((readAt sᶜ).comp r₀).range = 2
    omega
  rintro _ ⟨v,rfl⟩ T onT ct
  let p := s ∪ T.image Subtype.val
  have inc : s ⊆ p := Finset.subset_union_left
  have size : p.card ≤ 25 := by
    have a := Finset.card_union_le s (T.image Subtype.val)
    have b := Finset.card_image_le (s:=T) (f:=Subtype.val)
    unfold p
    omega
  have m : v ∈ ((readAt pᶜ).comp r₀).ker := by
    apply LinearMap.mem_ker.mpr
    ext i
    have off := Finset.mem_compl.mp i.property
    have mi : i.val ∈ sᶜ := Finset.mem_compl.mpr fun n => off (inc n)
    exact onT ⟨i.val,mi⟩ fun n => off (Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨i.val,mi⟩,n,rfl⟩))
  rw [kernel22 lo dp (fun y i n => fit y i fun x => n (inc x)) size] at m
  exact LinearMap.mem_ker.mp (k.symm ▸ m)

theorem off_formula (e : Exact a b c) (s : Finset I) :
    Formula (away c s) (project c (away c s) sᶜ) ((readAt sᶜ).comp a) ((readAt sᶜ).comp b) := by
  intro z A B
  let w := fun i => c z.val i * a A i * b B i
  calc
    _ = ∑ i, w i := by
      rw [e]
      apply Finset.sum_congr rfl
      intro i _
      change a A i * b B i * c z.val i = c z.val i * a A i * b B i
      rw [mul_comm _ (c z.val i),mul_assoc]
    _ = ∑ i ∈ sᶜ, w i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ m
      dsimp [w]
      rw [off_fit c s z.val z.property i m,zero_mul,zero_mul]
    _ = _ := Finset.sum_subtype sᶜ (fun _ => Iff.rfl) w

theorem sheet22 (e : Exact a b c) (n : Fintype.card I ≤ 42) (pb : Plane22 b)
    (hu : u ≠ 0) (dp : finrank F P = 2) (cs : s.card = 22)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (mc : MinimumEight c) (ia : IndependentPairs a b) :
    Sheet (project c (away c s) sᶜ) ((readAt sᶜ).comp a) ((readAt sᶜ).comp b)
      (ruled b u sᶜ).range := by
  have fit := on_actual (r:=(b.comp (ruling u)).domRestrict P) loc
  obtain ⟨dim,far⟩ := code22 (pb.triples26 u hu).1 dp fit cs
  refine ⟨?_,off_formula e s,?_,fun i => (ia.live i.val).1,dim,far,?_⟩
  · rw [Fintype.card_coe,Finset.card_compl]
    omega
  · intro x nx
    unfold project
    rw [rest_weight]
    apply mc x.val (fun z => nx (Subtype.ext z))
    intro i m
    by_cases hi : i ∈ sᶜ
    · exact (binary_scalar _).resolve_right fun k => m (Finset.mem_filter.mpr ⟨hi,k⟩)
    exact off_fit c s _ x.property i hi
  rintro x A _ ⟨v,rfl⟩
  have : Nontrivial P := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
  obtain ⟨y,ny⟩ := exists_ne (0 : P)
  have zero : rowAction u x.val = 0 := miss_row e (show y.val ≠ 0 from fun z => ny (Subtype.ext z))
    (fun i m => away_iff.mp x.property i ((loc i).mpr ⟨y,m⟩))
  exact ((off_formula e s x A (ruling u v)).symm.trans (trace_ruling _ _ _ _)).trans
    (by simp [zero])
end

-- Narrow22
/-! At a plane on 22 positions the four-space has width and height three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {u : V} {P : Submodule F V}

theorem narrow22 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pb : Plane22 b) (pc : Plane22 c)
    (hu : u ≠ 0) (dp : finrank F P = 2)
    (cs : s.card = 22)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (ma : MinimumEight a) (mc : MinimumEight c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) :
    finrank F (away a s) = 2 ∧ finrank F (away c s) = 4 ∧
    width (away a s) = 2 ∧ height (away c s) = 3 ∧
    width (away c s) = 3 ∧ finrank F (part b s) = 2 := by
  obtain ⟨d,k,w,h,lo,p⟩ := row22 e n pa pb pc hu dp cs loc ma ib
  refine ⟨d,k,w,h,?_,p⟩
  have bound : sᶜ.card ≤ 20 := by rw [Finset.card_compl]; omega
  have free := no_plane_here (back21 pc) bound (off_fit c s)
  have hi := (area (away c s)).1
  by_contra bad
  exact (sheet22 e n pb hu dp cs loc mc ia).impossible ⟨k,by omega,free⟩
end

-- Projection
/-! A projection deleting one row direction. Its kernel only depends on the matrix space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

theorem read_row (A : M) (u : V) (X : M) (j : Fin 4) :
    trABC A (ruling u (unit j)) X = rowAction (rowAction u X) A j := by
  rw [trace_ruling,entry]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem see_row (u : V) (A : M) :
    mv (transpose4 A) u = rowAction u A := by
  ext j
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem inner_row (r v y : V) : rowAction r (ruling y v) = (dot r v) • y := by
  ext j
  change ∑ i, r i * (v i * y j) = (∑ i, r i * v i) * y j
  simp [Finset.sum_mul,mul_assoc]

theorem detect_row (r : V) (n : r ≠ 0) : ∃ A : M, rowAction r A ≠ 0 := by
  let A : M := fun i j => if i = j then 1 else 0
  have eq : rowAction r A = r := by ext i; simp [rowAction,A]
  exact ⟨A,fun z => n (eq.symm.trans z)⟩

def remove (H : Space) (v r : V) : H →ₗ[F] M :=
  H.subtype - (ruling r).comp (evaluate H v)

theorem sum_dual (B : M) (y z : V) :
    ∑ i, mv B z i * y i = ∑ j, z j * rowAction y B j := by
  change ∑ i, (∑ j, B i j * z j) * y i = ∑ j, z j * ∑ i, y i * B i j
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [mul_comm,mul_left_comm]

theorem remove_trace (z : H) (r v : V) (A B : M) :
    trABC A B (remove H v r z) =
      trABC A B z.val - trABC (ruling (rowAction r A) v) B z.val := by
  have sub (Z W : M) : trABC A B (Z - W) = trABC A B Z - trABC A B W := by
    simp only [trABC,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  change trABC A B (z.val - ruling r (mv z.val v)) = _
  rw [sub,trace_cycle A B (ruling _ _),trace_ruling,
    ← trace_cycle z.val (ruling _ _) B,trace_ruling]
  exact congrArg (fun t => trABC A B z.val - t) (sum_dual B (rowAction r A) (mv z.val v))

theorem choose_missing (le : K ≤ H) (small : width K < width H) :
    ∃ v ∈ orth K, ∃ z : H, mv z.val v ≠ 0 := by
  by_contra! bad
  have sub : orth K ≤ orth H := fun v hv =>
    mem_orth.mpr fun x hx => bad v hv ⟨x,hx⟩
  have := width_mono le
  have h := dims H
  have k := dims K
  have d := Submodule.finrank_mono sub
  omega

theorem choose_missing_row (le : K ≤ H) (small : height K < height H) :
    ∃ u ∈ orth (rev K), ∃ z : H, rowAction u z.val ≠ 0 := by
  obtain ⟨u,hu,x,n⟩ := choose_missing (rev_mono le) small
  exact ⟨u,hu,turn H x,fun e => n ((see_row u (turn H x).val).trans e)⟩
end

-- SquarePiece
/-! Twelve positions meet the small triple. The other four are coordinates on an unused input direction. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

structure Piece (H K : Space) : Prop where
  le : K ≤ H
  dim : finrank F K = 3
  w : width K = 2
  ht : height K = 2
  big : finrank F H = 4
  wide : width H = 3
  high : height H = 3

namespace Piece
variable (f : Piece H K)
include f

theorem price : Cost K 12 := by
  have c := surplus K (show width K < finrank F K by rw [f.dim,f.w]; decide)
  rwa [f.w] at c

theorem zero_a (rep : Formula H h a b) (cap : Fintype.card I ≤ 16)
    (sup : IsSupport (h.comp (Submodule.inclusion f.le)) s)
    (mv : v ∈ orth K) (y : V) (i : I) (m : i ∈ s) : a (ruling y v) i = 0 := by
  obtain ⟨z,nz⟩ := (sup i).mp m
  have ok : Fintype.card I ≤ 4 * width (rev H) + 4 := by
    change Fintype.card I ≤ 4 * height H + 4
    rw [f.high]; omega
  have exc : width (rev K) < finrank F (rev K) := by
    rw [dim_rev,f.dim]
    exact f.ht.trans_lt (by decide)
  have eq := gap_ruling (opposite rep) (rev_mono f.le) ok exc (i:=i)
    ⟨(turn K).symm z,nz⟩ (u:=v) (by rwa [rev_rev]) y
  have r : transpose4 (ruling v y) = ruling y v := by
    ext i j
    exact mul_comm _ _
  change a (transpose4 (ruling v y)) i = 0 at eq
  rwa [r] at eq

set_option maxHeartbeats 520000 in
theorem coords (rep : Formula H h a b) (cap : Fintype.card I ≤ 16)
    (sup : IsSupport (h.comp (Submodule.inclusion f.le)) s)
    (m : v ∈ orth K) (live : ∃ z : H, mv z.val v ≠ 0) :
    s.card = 12 ∧ ∀ A, ∃ y, ∀ i ∉ s, a (ruling y v) i = a A i := by
  let g := (readAt sᶜ).comp (a.comp (imageRuling v))
  have inj : Function.Injective g := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    have van : a (imageRuling v y) = 0 := by
      ext i
      by_cases hi : i ∈ s
      · have eq : imageRuling v y = ruling y v := rfl
        rw [eq]
        exact f.zero_a rep cap sup m y i hi
      exact congrFun hy ⟨i,Finset.mem_compl.mpr hi⟩
    obtain ⟨z,nz⟩ := live
    funext j
    have z0 : mv z.val (fun i => imageRuling v y i j) = 0 := by
      ext k
      rw [← probe,rep,van]
      exact Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply,mul_zero,zero_mul]
    have col : (fun i => imageRuling v y i j) = y j • v := by ext; exact mul_comm _ _
    change evaluate H (fun i => imageRuling v y i j) z = 0 at z0
    rw [col,map_smul,LinearMap.smul_apply] at z0
    exact (smul_eq_zero.mp z0).resolve_right nz
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [vdim,finrank_pi,Fintype.card_coe,Finset.card_compl] at le
  have k : Formula K (h.comp (Submodule.inclusion f.le)) a b := fun z => rep (Submodule.inclusion f.le z)
  have lo := f.price s _ _ _ (short_identity k sup)
  rw [Fintype.card_coe] at lo
  have sur : Function.Surjective g :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [vdim,finrank_pi,Fintype.card_coe,Finset.card_compl]; omega)).mp inj
  refine ⟨by omega,?_⟩
  intro A
  obtain ⟨y,eq⟩ := sur (readAt sᶜ (a A))
  exact ⟨y,fun i hi => congrFun eq ⟨i,Finset.mem_compl.mpr hi⟩⟩

end Piece
end

-- HitProjection
/-! The contribution of the twelve positions is itself multiplication by a fixed linear projection. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

namespace Piece

variable (f : Piece H K)
include f

theorem match_row (rep : Formula H h a b) (cap : Fintype.card I ≤ 16)
    (sup : IsSupport (h.comp (Submodule.inclusion f.le)) s) (m : u ∈ orth (rev K))
    (x : H) (A C : M) (eq : ∀ i ∉ s, a C i = a A i) :
    rowAction (rowAction u x.val) C = rowAction (rowAction u x.val) A := by
  ext j
  rw [← read_row,← read_row,rep,rep]
  apply Finset.sum_congr rfl
  intro i _
  by_cases p : i ∈ s
  · have z := gap_ruling rep f.le (by rw [f.wide]; omega)
      (by rw [f.w,f.dim]; decide) ((sup i).mp p) m (unit j)
    rw [z,mul_zero,mul_zero]
  rw [eq i p]

theorem hit_projection (rep : Formula H h a b) (cap : Fintype.card I ≤ 16)
    (sup : IsSupport (h.comp (Submodule.inclusion f.le)) s)
    (m : v ∈ orth K) (live : ∃ z : H, mv z.val v ≠ 0)
    (mu : u ∈ orth (rev K)) (nz : rowAction u x.val ≠ 0) :
    s.card = 12 ∧ ∀ (z : H) (A B : M),
      trABC A B (remove H v (rowAction u x.val) z) =
        tri (readAt s (h z)) (readAt s (a A)) (readAt s (b B)) := by
  obtain ⟨size,choose⟩ := f.coords rep cap sup m live
  let r := rowAction u x.val
  have one : dot r v = 1 := by
    apply (binary_scalar _).resolve_left
    intro zero
    obtain ⟨A,n⟩ := detect_row r nz
    obtain ⟨y,e⟩ := choose A
    have eq : rowAction r (ruling y v) = rowAction r A := f.match_row rep cap sup mu x _ _ e
    rw [inner_row,zero,zero_smul] at eq
    exact n eq.symm
  refine ⟨size,?_⟩
  intro z A B
  obtain ⟨y,e⟩ := choose A
  have eq : rowAction r (ruling y v) = rowAction r A := f.match_row rep cap sup mu x _ _ e
  rw [inner_row,one,one_smul] at eq
  change trABC A B (remove H v r z) = _
  rw [remove_trace,← eq,rep,rep,tri,tri,← Finset.sum_sub_distrib]
  let g := fun i => h z i * a A i * b B i - h z i * a (ruling y v) i * b B i
  calc
    _ = ∑ i ∈ s, g i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ n
      dsimp [g]; rw [e i n,sub_self]
    _ = ∑ i ∈ s, h z i * a A i * b B i := by
      apply Finset.sum_congr rfl
      intro i mi
      dsimp [g]; rw [f.zero_a rep cap sup m y i mi,mul_zero,zero_mul,sub_zero]
    _ = _ := Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => h z i * a A i * b B i)

end Piece
end

-- ShortPrices
/-! Minimum length gives pair independence. A length-twelve formula cannot represent a four-space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

theorem necessary_pairs (rep : Formula H h a b) (price : Cost H (Fintype.card I)) :
    IndependentPairs a b := by
  intro v rel
  ext i
  by_contra n
  have hit := (binary_scalar (v i)).resolve_left n
  let g := h - ((LinearMap.proj i).comp h).smulRight v
  have form : Formula H g a b := by
    intro z A B
    rw [rep]
    change tri (h z) (a A) (b B) = tri (h z - h z i • v) (a A) (b B)
    have zero := rel A B
    unfold tri at zero ⊢
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc]
    simp only [mul_assoc] at zero
    rw [← Finset.mul_sum,zero,mul_zero,sub_zero]
  let p := Finset.univ.filter fun j => ∃ z, g z j ≠ 0
  have sup : IsSupport g p := fun j => by simp [p]
  have low := price p _ _ _ (short_identity form sup)
  have miss : i ∉ p := by
    intro m
    obtain ⟨z,nz⟩ := (sup i).mp m
    apply nz
    change h z i - h z i * v i = 0
    rw [hit,mul_one,sub_self]
  have lt := Finset.card_lt_card (show p ⊂ Finset.univ from
    ⟨Finset.subset_univ _,fun sub => miss (sub (Finset.mem_univ i))⟩)
  rw [Fintype.card_coe] at low
  rw [Finset.card_univ] at lt
  omega

theorem price_four (four : finrank F H = 4) : Cost H 14 := by
  by_cases w : 3 ≤ width H
  · exact weak (width_three four.ge w) (by decide)
  by_cases ht : 3 ≤ height H
  · exact weak (height_three four.ge ht) (by decide)
  have lim := rectangle H
  have a := Nat.mul_le_mul (show width H ≤ 2 by omega) (le_refl (height H))
  have b := Nat.mul_le_mul (le_refl (width H)) (show height H ≤ 2 by omega)
  exact fourteen four (by omega) (by omega)

theorem lost_test (L : H →ₗ[F] M) (four : finrank F H = 4)
    (cap : Fintype.card I ≤ 12)
    (rep : ∀ z A B, trABC A B (L z) = tri (h z) (a A) (b B)) :
    ∃ z : H, z ≠ 0 ∧ L z = 0 := by
  by_contra! det
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    exact fun z e => by_contra fun n => det z n e
  let g := LinearEquiv.ofInjective L inj
  have cost := price_four ((LinearMap.finrank_range_of_inj inj).trans four)
  have bound := cost I (h.comp g.symm.toLinearMap) a b (by
    intro z A B
    have k : L (g.symm z) = z.val := congrArg Subtype.val (g.apply_symm_apply z)
    exact (congrArg (trABC A B) k.symm).trans (rep _ A B))
  omega
end

-- KernelTest
/-! A fixed test vanishes at every surviving position meeting the small triple. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

def Works (h : H →ₗ[F] (I → F)) (p : Finset I) :=
  p.card = 4 ∧ ∃ g l : M →ₗ[F] ((↥pᶜ) → F), Formula H ((readAt pᶜ).comp h) g l

structure Windows (h : H →ₗ[F] (I → F)) : Prop where
  cap : Fintype.card I ≤ 20
  low : ∀ z, z ≠ 0 → 8 ≤ wt h z
  start : ∃ p, Works h p ∧ ∀ i ∈ p, ∃ q, Works h q ∧ i ∉ q ∧ (p ∩ q).Nonempty

namespace Piece
variable (f : Piece H K)
include f

theorem cut (rep : Formula H h a b) (cap : Fintype.card I ≤ 16)
    (m : v ∈ orth K) (live : ∃ z : H, mv z.val v ≠ 0)
    (mu : u ∈ orth (rev K)) (nz : rowAction u x.val ≠ 0) :
    let L := remove H v (rowAction u x.val)
    (∃ z, z ≠ 0 ∧ L z = 0) ∧
    ∀ z, L z = 0 → ∀ i, h z i = 1 → ∀ y : K, h (Submodule.inclusion f.le y) i = 0 := by
  intro L
  let k := h.comp (Submodule.inclusion f.le)
  let s := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have sup : IsSupport k s := fun i => by simp [s]
  obtain ⟨size,hit⟩ := f.hit_projection rep cap sup m live mu nz
  have card : Fintype.card s = 12 := (Fintype.card_coe _).trans size
  refine ⟨lost_test (h:=(readAt s).comp h) (a:=(readAt s).comp a) (b:=(readAt s).comp b)
    L f.big card.le hit,?_⟩
  intro z zero i yes y
  have rk : Formula K k a b := fun t => rep (Submodule.inclusion f.le t)
  have ind := necessary_pairs (short_identity rk sup) (by rw [card]; exact f.price)
  have van : readAt s (h z) = 0 := by
    apply ind
    intro A B
    rw [LinearMap.comp_apply,LinearMap.comp_apply,← hit]
    change trABC A B (L z) = 0
    rw [zero]
    simp [trABC]
  by_contra n
  have mi : i ∈ s := (sup i).mpr ⟨y,n⟩
  exact one_ne_zero (yes.symm.trans (congrFun van ⟨i,mi⟩))

theorem fixed_test (g : Windows h) :
    ∃ z, z ≠ 0 ∧ ∀ i, h z i = 1 → ∀ y : K, h (Submodule.inclusion f.le y) i = 0 := by
  obtain ⟨v,m,live⟩ := choose_missing f.le (by rw [f.w,f.wide]; decide)
  obtain ⟨u,mu,x,nz⟩ := choose_missing_row f.le (by rw [f.ht,f.high]; decide)
  obtain ⟨p,⟨size,a,b,rep⟩,change⟩ := g.start
  have cap := g.cap
  obtain ⟨z,n,zero⟩ := (f.cut rep (by rw [Fintype.card_coe,Finset.card_compl]; omega)
    m live mu nz).1
  refine ⟨z,n,?_⟩
  intro i hit
  obtain ⟨q,⟨size',a',b',rep'⟩,safe⟩ : ∃ q, Works h q ∧ i ∉ q := by
    by_cases mi : i ∈ p
    · obtain ⟨q,w,off,_⟩ := change i mi
      exact ⟨q,w,off⟩
    exact ⟨p,⟨size,a,b,rep⟩,mi⟩
  exact (f.cut rep' (by rw [Fintype.card_coe,Finset.card_compl]; omega)
    m live mu nz).2 z zero ⟨i,Finset.mem_compl.mpr safe⟩ hit

theorem impossible (g : Windows h) : False := by
  obtain ⟨z,n,van⟩ := f.fixed_test g
  let s := (ones h Finset.univ z)ᶜ
  let k := h.comp (Submodule.inclusion f.le)
  let r := (readAt s).comp k
  have low (x : K) (nx : x ∈ pts K) : 8 ≤ wt r x := by
    have n : Submodule.inclusion f.le x ≠ 0 := fun eq =>
      (mem_pts.mp nx) (Subtype.ext (congrArg (fun z : H => z.val) eq))
    have eq : ones k s x = ones k Finset.univ x := by
      apply Finset.Subset.antisymm (Finset.filter_subset_filter _ (Finset.subset_univ _))
      intro i mi
      refine Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ?_,(Finset.mem_filter.mp mi).2⟩
      intro j
      exact one_ne_zero ((Finset.mem_filter.mp mi).2.symm.trans
        (van i (Finset.mem_filter.mp j).2 x))
    unfold r
    rw [rest_weight,eq]
    exact g.low _ n
  have upper := hit_sum f.dim r
  have lower := Finset.sum_le_sum low
  rw [Finset.sum_const,smul_eq_mul] at lower
  have l := pts_count (X:=↥K)
  rw [f.dim] at l
  have wz := g.low z n
  unfold wt at wz
  rw [Fintype.card_coe,Finset.card_compl] at upper
  have := g.cap
  omega

end Piece
end

-- SplitExchange
/-! A split formula determines its four deleted positions by equality of labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

structure Cube (H : Space) : Prop where
  dim : finrank F H = 4
  w : width H = 3
  ht : height H = 3
  free : NoRuling H

namespace Windows
variable (g : Windows h)
include g

theorem pivotal (sz : p.card = 4) (nx : x ≠ 0)
    (short : wt ((readAt pᶜ).comp h) x ≤ 4) (i : I) (m : i ∈ p) : h x i = 1 := by
  have low := g.low x nx
  rw [rest_weight] at short
  by_contra n
  have sub : ones h Finset.univ x ⊆ p.erase i ∪ ones h pᶜ x := by
    intro j mj
    have eq := (Finset.mem_filter.mp mj).2
    by_cases k : j ∈ p
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun e => n (e ▸ eq),k⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr k,eq⟩)
  have e := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_erase_of_mem m] at e
  unfold wt at low
  omega

theorem recover (cube : Cube H) (avoid : NoSmallTriple H) (ok : Works h p)
    (i : I) (mi : i ∈ p) (l : I) : l ∈ p ↔ ∀ z, h z l = h z i := by
  obtain ⟨sz,a,b,rep⟩ := ok
  have cp : Fintype.card (↥pᶜ) ≤ 4 * width H + 4 := by
    have := g.cap
    rw [Fintype.card_coe,Finset.card_compl,cube.w]
    omega
  obtain ⟨_,J,inst,c,v,_,_,_,S,size,part,hit⟩ :=
    splitting rep cp (by rw [cube.dim,cube.w]; decide) cube.free avoid
  have yes (j : J) (n : I) (m : n ∈ p) : h (c j) n = 1 := by
    apply g.pivotal sz (c.ne_zero j) _ n m
    refine le_trans (Finset.card_le_card ?_) (size j).le
    intro a ha
    apply (hit j a).mpr
    rw [(Finset.mem_filter.mp ha).2]
    exact one_ne_zero
  constructor
  · intro ml z
    have eq : (LinearMap.proj l).comp h = (LinearMap.proj i).comp h := by
      apply c.ext
      intro j
      exact (yes j l ml).trans (yes j i mi).symm
    exact DFunLike.congr_fun eq z
  intro eq
  by_contra ml
  let r : (↥pᶜ) := ⟨l,Finset.mem_compl.mpr ml⟩
  obtain ⟨j,_,only⟩ := part r
  have n : Nontrivial J := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← finrank_eq_card_basis c,cube.dim]; decide)
  obtain ⟨k,ne⟩ := exists_ne j
  apply ne
  apply only k
  apply (hit _ _).mpr
  change h (c k) l ≠ 0
  rw [eq,yes k i mi]
  exact one_ne_zero

theorem impossible (cube : Cube H) : False := by
  by_cases avoid : NoSmallTriple H
  · obtain ⟨p,ok,change⟩ := g.start
    obtain ⟨i,m⟩ := Finset.card_pos.mp (ok.1.symm ▸ (by decide : 0 < 4) : 0 < p.card)
    obtain ⟨q,other,miss,l,mem⟩ := change i m
    obtain ⟨mp,mq⟩ := Finset.mem_inter.mp mem
    exact miss ((g.recover cube avoid other l mq i).mpr
      ((g.recover cube avoid ok l mp i).mp m))
  unfold NoSmallTriple at avoid
  push Not at avoid
  obtain ⟨K,le,d,w,t⟩ := avoid
  have lim := rectangle K
  have e := Nat.mul_le_mul w (le_refl (height K))
  have k := Nat.mul_le_mul (le_refl (width K)) (show height K ≤ 2 by omega)
  exact Piece.impossible (K:=K)
    ⟨le,d,by omega,by omega,cube.dim,cube.w,cube.ht⟩ g

end Windows
end

-- FreePairs
/-! The triple bound suffices to repivot on either side, with three forbidden coordinates. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

def Move (a : M →ₗ[F] (I → F)) (R : V →ₗ[F] M) (p : Finset I) :=
  p.card = 2 ∧ ∃ d : M →ₗ[F] V, ∀ A i, i ∈ p → a (A - R (d A)) i = 0

def Flexible (a : M →ₗ[F] (I → F)) (R : V →ₗ[F] M) :=
  ∀ t : Finset I, t.card ≤ 3 → ∃ p : Finset I, p ⊆ tᶜ ∧ Move a R p

variable {R : V →ₗ[F] M}

theorem flexible_pair (low : Lower (a.comp R) 3 26) (cs : s.card = 22) :
    Flexible ((readAt sᶜ).comp a) R := by
  intro t ct
  let g := ((readAt sᶜ).comp a).comp R
  let L := (readAt tᶜ).comp g
  have small : finrank F L.ker ≤ 2 := by
    by_contra! big
    obtain ⟨Q,le,d⟩ := take_dim L.ker (show 3 ≤ finrank F L.ker by omega)
    have cover : ∀ x : Q, onSet (s ∪ t.image Subtype.val) ((a.comp R) x.val) := by
      intro x i m
      have mi : i ∈ sᶜ := Finset.mem_compl.mpr fun h => m (Finset.mem_union_left _ h)
      have no : (⟨i,mi⟩ : (↥sᶜ)) ∉ t :=
        fun h => m (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨i,mi⟩,h,rfl⟩))
      exact congrFun (LinearMap.mem_ker.mp (le x.property))
        ⟨⟨i,mi⟩,Finset.mem_compl.mpr no⟩
    have up := (low Q d _ cover).trans (Finset.card_union_le _ _)
    have b := Finset.card_image_le (s:=t) (f:=Subtype.val)
    omega
  obtain ⟨T,co⟩ := L.ker.exists_isCompl
  have sum := Submodule.finrank_add_eq_of_isCompl co
  rw [vdim] at sum
  obtain ⟨P,sub,dp⟩ := take_dim T (show 2 ≤ finrank F T by omega)
  have det : Detects (g.domRestrict P) tᶜ := by
    intro x z
    have m : x.val ∈ L.ker := LinearMap.mem_ker.mpr (funext fun i => z i i.property)
    exact Subtype.ext (show x.val ∈ (⊥ : Submodule F V) from
      co.disjoint.le_bot (show x.val ∈ L.ker ⊓ T from ⟨m,sub x.property⟩))
  obtain ⟨p,le,sz,bj⟩ := information _ _ det
  obtain ⟨d,z⟩ := solve_on ((readAt sᶜ).comp a) _ _ bj
  refine ⟨p,?_,sz.trans dp,P.subtype.comp d,?_⟩
  · simpa only [Finset.subset_iff,Finset.mem_compl] using le
  intro A i m
  rw [map_sub,Pi.sub_apply]
  exact sub_eq_zero.mpr (z A i m)

theorem choose_pairs (x y : Finset I → Prop)
    (first : ∀ t : Finset I, t.card ≤ 3 → ∃ p, p ⊆ tᶜ ∧ x p)
    (second : ∀ t : Finset I, t.card ≤ 3 → ∃ q, q ⊆ tᶜ ∧ y q)
    (left : ∀ p, x p → p.card = 2) (right : ∀ q, y q → q.card = 2)
    (use : ∀ p q, x p → y q → Disjoint p q → Works h (p ∪ q)) :
    ∃ p, Works h p ∧ ∀ i ∈ p, ∃ q, Works h q ∧ i ∉ q ∧ (p ∩ q).Nonempty := by
  obtain ⟨p,_,px⟩ := first ∅ (by simp)
  obtain ⟨q,inc,qy⟩ := second p (left p px ▸ (by decide : 2 ≤ 3))
  have dis : Disjoint p q := Finset.disjoint_left.mpr fun _ m n => Finset.mem_compl.mp (inc n) m
  refine ⟨p ∪ q,use p q px qy dis,?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with m|m
  · have lim := Finset.card_insert_le i q
    have eq := right q qy
    obtain ⟨r,off,rx⟩ := first (insert i q) (by omega)
    have sep : Disjoint r q := Finset.disjoint_left.mpr fun _ n k =>
      Finset.mem_compl.mp (off n) (Finset.mem_insert_of_mem k)
    obtain ⟨j,mj⟩ := Finset.card_pos.mp (show 0 < q.card by omega)
    refine ⟨r ∪ q,use r q rx qy sep,?_,j,Finset.mem_inter.mpr
      ⟨Finset.mem_union_right _ mj,Finset.mem_union_right _ mj⟩⟩
    exact fun u => (Finset.mem_union.mp u).elim
      (fun n => Finset.mem_compl.mp (off n) (Finset.mem_insert_self _ _))
      (Finset.disjoint_left.mp dis m)
  have lim := Finset.card_insert_le i p
  have eq := left p px
  obtain ⟨r,off,ry⟩ := second (insert i p) (by omega)
  have sep : Disjoint p r := Finset.disjoint_left.mpr fun _ n k =>
    Finset.mem_compl.mp (off k) (Finset.mem_insert_of_mem n)
  obtain ⟨j,mj⟩ := Finset.card_pos.mp (show 0 < p.card by omega)
  refine ⟨p ∪ r,use p r px ry sep,?_,j,Finset.mem_inter.mpr
    ⟨Finset.mem_union_left _ mj,Finset.mem_union_left _ mj⟩⟩
  exact fun u => (Finset.mem_union.mp u).elim (fun n => Finset.disjoint_left.mp dis n m)
    (fun n => Finset.mem_compl.mp (off n) (Finset.mem_insert_self _ _))
end

-- PivotWindows
/-! Disjoint pairs give a sixteen-term formula, retaining the original test labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {K : Space} {x : H} {v u : V}

theorem shift (z : H) (A B : M) (m : v ∈ orth H) (mu : u ∈ orth (rev H)) (y k : V) :
    trABC (A - imageRuling v y) (B - ruling u k) z.val = trABC A B z.val := by
  have left (C : M) : trABC (A - imageRuling v y) C z.val = trABC A C z.val := by
    have sub (D : M) : trABC (A - D) C z.val = trABC A C z.val - trABC D C z.val := by
      simp only [trABC,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [sub,common_kills _ _ _ _ (mem_orth.mp m _ z.property),sub_zero]
  have right (D : M) : trABC A (B - D) z.val = trABC A B z.val - trABC A D z.val := by
    simp only [trABC,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]
  have zero : rowAction u z.val = 0 :=
    (see_row _ _).symm.trans (mem_orth.mp mu _ (rev_mem z.property))
  rw [left,right,trace_ruling,zero]
  simp

theorem use_pairs (rep : Formula H h a b) (m : v ∈ orth H) (mu : u ∈ orth (rev H))
    (first : Move a (imageRuling v) p) (second : Move b (ruling u) q)
    (dis : Disjoint p q) : Works h (p ∪ q) := by
  obtain ⟨sp,d,z1⟩ := first
  obtain ⟨sq,l,z2⟩ := second
  let g := a.comp (LinearMap.id - (imageRuling v).comp d)
  let k := b.comp (LinearMap.id - (ruling u).comp l)
  have sh : Formula H h g k := fun z A B =>
    (shift z A B m mu (d A) (l B)).symm.trans (rep z _ _)
  let s := (p ∪ q)ᶜ
  refine ⟨by rw [Finset.card_union_of_disjoint dis,sp,sq],(readAt s).comp g,(readAt s).comp k,?_⟩
  intro z A B
  rw [sh]
  let r := fun i => h z i * g A i * k B i
  calc
    _ = ∑ i ∈ s, r i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ n
      dsimp [r]
      rcases Finset.mem_union.mp (show i ∈ p ∪ q by simpa only [s,Finset.mem_compl,not_not] using n) with a|b
      · rw [show g A i = 0 from z1 A i a,mul_zero,zero_mul]
      rw [show k B i = 0 from z2 B i b,mul_zero]
    _ = _ := Finset.sum_subtype s (fun _ => Iff.rfl) r

theorem cube_exclusion (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pb : Plane22 b) (mc : MinimumEight c)
    (cs : s.card = 22) (cube : Cube (away c s)) : False := by
  let H := away c s
  obtain ⟨v,mv,nv⟩ : ∃ v ∈ orth H, v ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro eq
    have d := dims H
    rw [eq,finrank_bot,cube.w] at d
    omega
  obtain ⟨u,mu,nu⟩ : ∃ u ∈ orth (rev H), u ≠ 0 := by
    apply Submodule.exists_mem_ne_zero_of_ne_bot
    intro eq
    have d := dims (rev H)
    rw [eq,finrank_bot] at d
    change height H + 0 = 4 at d
    rw [cube.ht] at d
    omega
  have l := flexible_pair (pa.triples26 v nv).2 cs
  have r := flexible_pair (pb.triples26 u nu).1 cs
  have st := choose_pairs _ _ l r (fun _ z => z.1) (fun _ z => z.1)
    (fun _ _ => use_pairs (off_formula e s) mv mu)
  refine Windows.impossible (h:=project c H sᶜ) ⟨?_,?_,st⟩ cube
  · rw [Fintype.card_coe,Finset.card_compl]
    omega
  intro x nx
  unfold project
  rw [rest_weight]
  apply mc x.val (fun z => nx (Subtype.ext z))
  intro i m
  by_cases hi : i ∈ sᶜ
  · exact (binary_scalar _).resolve_right fun k => m (Finset.mem_filter.mpr ⟨hi,k⟩)
  exact off_fit c s _ x.property i hi
end

-- ToTwentyThree
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

theorem no22 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pb : Plane22 b) (pc : Plane22 c)
    (ma : MinimumEight a) (mc : MinimumEight c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c)
    {u : V} (hu : u ≠ 0) : Lower (b.comp (ruling u)) 2 23 := by
  intro P dp s fit
  let h := (b.comp (ruling u)).domRestrict P
  let t := Finset.univ.filter fun i => ∃ y, h y i ≠ 0
  have loc : IsSupport h t := fun i => by simp [t]
  have sub : t ⊆ s := by
    intro i m
    obtain ⟨y,l⟩ := (loc i).mp m
    exact of_not_not fun k => l (fit y i k)
  have lo := (pb u hu).1 P dp t (fun y => on_actual loc y)
  have up := Finset.card_le_card sub
  by_contra! bad
  have sz : t.card = 22 := by omega
  obtain ⟨_,d,_,z,w,_⟩ := narrow22 e n pa pb pc hu dp sz loc ma mc ia ib
  exact cube_exclusion e n pa pb mc sz
    ⟨d,w,z,no_plane_here (back21 pc) (by rw [Finset.card_compl]; omega) (off_fit c t)⟩

def Bounds23 (r : V →ₗ[F] (I → F)) : Prop :=
  Lower r 2 23 ∧ Lower r 3 27 ∧ Lower r 4 29

def Profile23 (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ u, u ≠ 0 → Bounds23 (a.comp (ruling u)) ∧ Bounds23 (a.comp (imageRuling u))

theorem grow23 {r : V →ₗ[F] (I → F)} (lo : Lower r 2 23) : Bounds23 r := by
  have tr : Lower r 3 27 := next_lower lo (by
    intro m _ lim
    change m ≤ 7*(m-23) at lim
    omega)
  exact ⟨lo,tr,next_lower tr (by
    intro m _ lim
    change m ≤ 15*(m-27) at lim
    omega)⟩

theorem both23 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane22 a) (pb : Plane22 b) (pc : Plane22 c)
    (ma : MinimumEight a) (mc : MinimumEight c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) : Profile23 b := by
  intro u hu
  refine ⟨grow23 (no22 e n pa pb pc ma mc ia ib hu),grow23 ?_⟩
  rw [← flip_row]
  exact no22 e.reverse n (transpose22 pc) (transpose22 pb) (transpose22 pa)
    mc.flip ma.flip ib.flip ia.flip hu
end

-- Shortest
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

def Shortest (n : ℕ) : Prop :=
  ∀ (J : Type) [Fintype J] (f g k : M →ₗ[F] (J → F)), Exact f g k → n ≤ Fintype.card J

def RankOneEight (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ u v : V, u ≠ 0 → v ≠ 0 → 8 ≤ (ones a Finset.univ (ruling u v)).card

theorem shortest_cost {n : ℕ} (lower : Shortest n) : Cost (⊤ : Space) n := by
  intro J inst h f g eq
  apply lower J f g (h.comp (LinearMap.id.codRestrict ⊤ fun _ => Submodule.mem_top))
  intro A B C
  rw [eq ⟨C,Submodule.mem_top⟩ A B]
  apply Finset.sum_congr rfl
  intro i _
  change h ⟨C,Submodule.mem_top⟩ i * f A i * g B i = f A i * g B i * h ⟨C,Submodule.mem_top⟩ i
  rw [mul_comm _ (h _ i),mul_assoc]

theorem entire (e : Exact a b c) :
    Formula (⊤ : Space) (c.domRestrict ⊤) a b := by
  intro z A B
  rw [e]
  apply Finset.sum_congr rfl
  intro i _
  change a A i * b B i * c z.val i = c z.val i * a A i * b B i
  rw [mul_comm _ (c z.val i),mul_assoc]

theorem minimum (e : Exact a b c) (small : RankOneEight c) : MinimumEight c := by
  intro C ne s fit
  let x : (⊤ : Space) := ⟨C,Submodule.mem_top⟩
  have nx : x ≠ 0 := fun z => ne (congrArg (fun y : (⊤ : Space) => y.val) z)
  have sub : ones (c.domRestrict ⊤) Finset.univ x ⊆ s := by
    intro i m
    exact of_not_not fun off => one_ne_zero ((Finset.mem_filter.mp m).2.symm.trans (fit i off))
  apply le_trans _ (Finset.card_le_card sub)
  by_cases low : xr x ≤ 1
  · obtain ⟨v,thin⟩ := rank_small low
    obtain ⟨nu,nv,eq⟩ := outer_bits nx thin
    have le := small _ _ nu nv
    rw [← eq] at le
    exact le
  exact le_trans (by omega) (word_cost (entire e) x)
end

-- PointResidual
/-! Residual distances outside a specified test of a ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}

variable {h : H →ₗ[F] (I → F)} {D : Submodule F (I → F)}

variable {R : V →ₗ[F] (I → F)} {v : V} {P : Submodule F V}

theorem residual_bound (lo : Lower R 2 23) (v0 : v ≠ 0) (mem : v ∈ P)
    (fit : ∀ y : P, onSet s (R y.val)) :
    let w := (ones R Finset.univ v).card
    let d := 23 - w
    let k := d + (d+1)/2
    (finrank F P = 3 → w + k ≤ s.card) ∧
    (finrank F P = 4 → w + k + (k+5)/6 ≤ s.card) := by
  intro w d k
  let L := Submodule.span F {v}
  obtain ⟨W,co⟩ := L.exists_isCompl
  let T := P ⊓ W
  have le : L ≤ P := (Submodule.span_singleton_le_iff_mem _ _).mpr mem
  have sub : T ≤ P := inf_le_left
  have inc : L ⊔ T = P := by
    unfold T
    rw [inf_comm,← sup_inf_assoc_of_le _ le,co.sup_eq_top,top_inf_eq]
  have n : v ∉ T := fun m => v0 (co.disjoint.le_bot
    (show v ∈ L ⊓ W from ⟨Submodule.subset_span (Set.mem_singleton _),m.2⟩))
  have dis : L ⊓ T = ⊥ := (co.disjoint.mono_right (show T ≤ W from inf_le_right)).eq_bot
  have ds := Submodule.finrank_sup_add_finrank_inf_eq L T
  rw [inc,dis,finrank_bot,show finrank F L = 1 from finrank_span_singleton v0] at ds
  let p := ones R Finset.univ v
  have pv : onSet p (R v) := fun i mi => (binary_scalar _).resolve_right fun b =>
    mi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,b⟩)
  have ps : p ⊆ s := by
    intro i m
    exact of_not_not fun n => one_ne_zero ((Finset.mem_filter.mp m).2.symm.trans (fit ⟨v,mem⟩ i n))
  let g : T →ₗ[F] (I → F) := {
    toFun := fun y i => if i ∈ p then 0 else R y.val i
    map_add' := by intro y z; ext i; by_cases hi : i ∈ p <;> simp [hi]
    map_smul' := by intro r y; ext i; by_cases hi : i ∈ p <;> simp [hi] }
  have one : Lower g 1 d := by
    intro U dim t ft
    obtain ⟨a,m,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=U) (by
      intro h; rw [h,finrank_bot] at dim; omega)
    let y : U := ⟨a,m⟩
    have ny : y ≠ 0 := fun e => ne (congrArg (fun z : U => z.val) e)
    have vy : y.val.val ≠ 0 := fun e => ny (Subtype.ext (Subtype.ext e))
    have ne : v ≠ y.val.val := by
      intro eq
      exact n (eq.symm ▸ y.val.property)
    have sy : onSet (p ∪ t) (R y.val.val) := by
      intro i no
      have e := ft y i (fun h => no (Finset.mem_union_right _ h))
      have ni : i ∉ p := fun h => no (Finset.mem_union_left _ h)
      simpa [g,ni] using e
    have bound := (pair_plane lo v0 vy ne
      (fun i h => pv i fun m => h (Finset.mem_union_left t m)) sy).trans (Finset.card_union_le p t)
    change 23 ≤ w + t.card at bound
    unfold d
    omega
  have two : Lower g 2 k := next_lower one (by
    intro m low b
    change m ≤ 3*(m-d) at b
    unfold k
    omega)
  have three : Lower g 3 (k+(k+5)/6) := next_lower two (by
    intro m low b
    change m ≤ 7*(m-k) at b
    omega)
  have hit : ∀ z : (⊤ : Submodule F T), onSet (s \ p) (g z.val) := by
    intro z i hi
    by_cases m : i ∈ p
    · simp [g,m]
    have miss : i ∉ s := fun a => hi (Finset.mem_sdiff.mpr ⟨a,m⟩)
    simpa [g,m] using fit ⟨z.val.val,sub z.val.property⟩ i miss
  have eq : (s \ p).card + w = s.card := by
    change (s \ p).card + p.card = _
    rw [Finset.card_sdiff_of_subset ps,Nat.sub_add_cancel (Finset.card_le_card ps)]
  constructor
  · intro d3
    have b := two ⊤ (by rw [finrank_top]; omega) _ hit
    omega
  intro d4
  have b := three ⊤ (by rw [finrank_top]; omega) _ hit
  omega
end

end Audit43.Binary.TwentyThree
end

-- TestRanks
/-! The two disjoint neighbours of a single matrix and its contraction rank. -/
noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

abbrev lineOf (x : M) : Space := Submodule.span F {x}
abbrev rk (x : M) := width (lineOf x)
abbrev supp (c : M →ₗ[F] (I → F)) (x : M) := ones c Finset.univ x
abbrev weight (c : M →ₗ[F] (I → F)) (x : M) := (supp c x).card

theorem mem_line (x : M) : x ∈ lineOf x :=
  Submodule.subset_span (Set.mem_singleton _)

theorem height_line_le (x : M) : height (lineOf x) ≤ rk x := by
  let H := lineOf x
  let z : H := ⟨x,mem_line x⟩
  let g := ev (evaluate H).range z
  apply le_trans _ (LinearMap.finrank_range_le g)
  apply height_le
  intro y m v
  rcases on_line m with rfl|rfl
  · have e : mv 0 v = 0 := by ext; simp [mv]
    rw [e]
    exact Submodule.zero_mem _
  exact ⟨⟨evaluate H v,⟨v,rfl⟩⟩,rfl⟩

theorem rev_line (x : M) : rev (lineOf x) = lineOf (transpose4 x) := by
  apply le_antisymm
  · rintro _ ⟨y,m,rfl⟩
    rcases on_line m with rfl|rfl
    · rw [map_zero]; exact Submodule.zero_mem _
    · exact mem_line _
  exact (Submodule.span_singleton_le_iff_mem _ _).mpr (rev_mem (mem_line x))

theorem height_line (x : M) : height (lineOf x) = rk x := by
  apply le_antisymm (height_line_le x)
  have d := height_line_le (transpose4 x)
  unfold rk height at *
  rwa [← rev_line,rev_rev] at d

theorem support (c : M →ₗ[F] (I → F)) (x : M) :
    IsSupport (c.domRestrict (lineOf x)) (supp c x) := by
  intro i
  rw [supp,ones,Finset.mem_filter]
  constructor
  · rintro ⟨_,m⟩
    exact ⟨⟨x,mem_line x⟩,fun e => one_ne_zero (m.symm.trans e)⟩
  rintro ⟨z,n⟩
  change c z.val i ≠ 0 at n
  rcases on_line z.property with e|e
  · rw [e,map_zero] at n
    exact (n rfl).elim
  rw [e] at n
  exact ⟨Finset.mem_univ _,(binary_scalar _).resolve_left n⟩

theorem fits (c : M →ₗ[F] (I → F)) (x : M) : Fits c (lineOf x) (supp c x) :=
  fun y m => on_actual (support c x) ⟨y,m⟩

theorem test_budget (e : Exact a b c) (x : M) :
    let f := finrank F (away a (supp c x))
    let g := finrank F (away b (supp c x))
    4 * rk x ≤ weight c x ∧ f + 4 * rk x ≤ 16 ∧ g + 4 * rk x ≤ 16 ∧
    32 ≤ f + g + 4 * rk x + weight c x := by
  have d := pay_pair e (support c x) (flat (lineOf x))
  have l := exact_charge e.cycle.cycle (fits c x)
  have r := exact_charge_right e.cycle.cycle (fits c x)
  rw [height_line] at r
  unfold rk at r ⊢
  unfold weight
  dsimp only
  omega

theorem miss {i : I} (n : i ∉ supp c x) : c x i = 0 :=
  (binary_scalar _).resolve_right fun h => n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

end Audit43.Binary.Eight
end
