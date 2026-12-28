import BinaryMM.C05Twenty

/-!
# 6. The twenty-one-position case
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen
open Square (twice add_zero_iff)
open scoped Classical
open Eighteen

-- NextSize
/-! The two exact dimensions on the complement of a plane on twenty-one positions. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

omit [Fintype I] in
theorem weaken20 (pa : Planes a) : Plane20 a := fun v hv =>
  ⟨fun P d t f => le_trans (by decide : 20 ≤ 21) ((pa v hv).1 P d t f),
   fun P d t f => le_trans (by decide : 20 ≤ 21) ((pa v hv).2 P d t f)⟩

omit [Fintype I] in
theorem weaken19 (pa : Planes a) : Plane19 a := fun v hv =>
  ⟨fun P d t f => le_trans (by decide : 19 ≤ 21) ((pa v hv).1 P d t f),
   fun P d t f => le_trans (by decide : 19 ≤ 21) ((pa v hv).2 P d t f)⟩

theorem four_in_three (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane20 a) (pb : Plane20 b) (pc : Plane20 c) (dc : BlockFour c)
    (hu : u ≠ 0) (bound : s.card ≤ 21) (fit : Fits c Z s)
    (sub : Z ≤ (rowAction u).ker) : finrank F Z ≤ 4 := by
  by_contra! non
  have dz : 5 ≤ finrank F Z := by omega
  have four : NoBlock Z := fun K le => dc K s (fun x hx => fit x (le hx)) (by omega)
  have both := four Z le_rfl (by omega)
  have base : Base Z := ⟨dz,le_antisymm (into_three hu sub) both.2,four⟩
  obtain ⟨p,hp,ps⟩ := trim fit
  have lim := (Finset.card_le_card ps).trans bound
  have d := dims Z
  by_cases w : width Z = 3
  · exact Square.no_distinct (distinct_square (to_square e n pa pb pc hu base sub w hp (by omega)))
  have full : width Z = 4 := by omega
  have low := surplus Z (by omega)
  rw [full] at low
  have cp := (reduce e n (pb u hu).1 sub low hp (by omega)).2.1
  omega

theorem profile (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 21)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) :
    finrank F (away a s) = 3 ∧ finrank F (away c s) = 4 ∧
    width (away a s) ≤ 2 ∧ height (away c s) = 3 ∧
    3 ≤ width (away c s) ∧ finrank F (away b sᶜ) ≤ 2 := by
  obtain ⟨da,_,dc⟩ := automatic_four e n (weaken19 pa) (weaken19 pb) (weaken19 pc)
  have bound : sᶜ.card ≤ 21 := by rw [Finset.card_compl]; omega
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
  have dz := four_in_three e n (weaken20 pa) (weaken20 pb) (weaken20 pc) dc hu bound
    (off_fit c s) sub
  have fh := dc _ _ (off_fit c s) (by omega) (by omega)
  have wh := into_three hu sub
  have f : Fits b ((ruling u).domRestrict P).range s := by
    rintro _ ⟨x,rfl⟩
    exact on_actual (r:=(b.comp (ruling u)).domRestrict P) loc x
  have wg := behind e.cycle f (off_fit a s) (fun _ m k => Finset.mem_compl.mp k m)
  rw [(ruling_size hu dp rfl).2] at wg
  have wc := (sides e.cycle.cycle s).2
  refine ⟨by omega,by omega,by omega,by omega,fh.1,?_⟩
  by_contra! big
  obtain ⟨L,le,d⟩ := take_dim (away b sᶜ) (show 3 ≤ finrank F (away b sᶜ) by omega)
  have f : Fits b L s := fun x m => inside_fit b s x (le m)
  have := (row_limits (weaken19 pb).start f ((width_mono le).trans (by omega))).2.1 d
  omega
end

-- NoOpposite
/-! The complement of a plane on 21 positions contains no ruling plane in either neighbouring slot. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem below_four (e : Exact a b c) (sz : sᶜ.card ≤ 21) (w : width (away a s) ≤ 2)
    (small : finrank F (away b sᶜ) ≤ 2) : height (away a s) ≤ 3 := by
  obtain ⟨q,hq,sub⟩ := trim (off_fit a s)
  have grow := enlarge_by b q (sᶜ \ q)
  rw [Finset.union_sdiff_of_subset sub,Finset.card_sdiff_of_subset sub] at grow
  have le := Finset.card_le_card sub
  have h : IsSupport (a.domRestrict (away a s)) qᶜᶜ := by rwa [compl_compl]
  have price := prices e (s:=qᶜ) h (cost_rev (flat (rev (away a s))))
  rw [compl_compl] at price
  unfold height at *
  omega

theorem row_data (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card ≤ 21) (fit : ∀ y : P, onSet s (b (ruling u y.val))) :
    finrank F (away a s) = 3 ∧ finrank F (away c s) = 4 ∧
    width (away a s) ≤ 2 ∧ height (away a s) ≤ 3 ∧
    finrank F (away b sᶜ) ≤ 2 := by
  let h := (b.comp (ruling u)).domRestrict P
  let t := Finset.univ.filter fun i => ∃ y : P, h y i ≠ 0
  have loc : IsSupport h t := fun i => by simp [t]
  have sub : t ⊆ s := by
    intro i m
    obtain ⟨y,l⟩ := (loc i).mp m
    exact of_not_not fun k => l (fit y i k)
  have size := (pb u hu).1 P dp t (fun y => on_actual loc y)
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  subst s
  have ct := Finset.card_le_card sub
  obtain ⟨g,z,w,_,_,small⟩ := profile e n pa pb pc hu dp (s:=t) (by omega) loc
  exact ⟨g,z,w,below_four e (by rw [Finset.card_compl]; omega) w small,small⟩

theorem flip_dim (a : M →ₗ[F] (I → F)) (s : Finset I) :
    finrank F (away (a.comp transpose4) s) = finrank F (away a s) := by
  have first := Submodule.finrank_mono (in_away (fits_flip (off_fit a s)))
  have second : rev (away (a.comp transpose4) s) ≤ away a s := by
    apply in_away
    rintro _ ⟨x,hx,rfl⟩
    exact off_fit (a.comp transpose4) s x hx
  have r := Submodule.finrank_mono second
  rw [dim_rev] at r first
  omega

theorem plane_data (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (cs : s.card ≤ 21) (pl : RulingPlane K) (fit : Fits b K s) :
    3 ≤ finrank F (away a s) ∧ 3 ≤ finrank F (away c s) ∧
    finrank F (away b sᶜ) ≤ 2 := by
  obtain ⟨v,P,nv,d,k|k⟩ := pl
  · obtain ⟨g,z,_,_,r⟩ := row_data e n pa pb pc nv d cs
      (fun y => fit _ (k.symm ▸ (show ruling v y.val ∈ ((ruling v).domRestrict P).range
        from ⟨y,rfl⟩)))
    exact ⟨g.ge,by omega,r⟩
  have f (y : P) : onSet s ((b.comp transpose4) (ruling v y.val)) := by
    change onSet s (((b.comp transpose4).comp (ruling v)) y.val)
    rw [flip_row]
    exact fit _ (k.symm ▸ (show imageRuling v y.val ∈ ((imageRuling v).domRestrict P).range
      from ⟨y,rfl⟩))
  obtain ⟨g,z,_,_,r⟩ := row_data e.reverse n pc.flip pb.flip pa.flip nv d cs f
  rw [flip_dim] at g z r
  exact ⟨by omega,g.ge,r⟩

theorem no_opposite (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (cs : s.card = 21) (pl : RulingPlane K) (fit : Fits b K s) :
    NoRuling (away a s) ∧ NoRuling (away c s) := by
  have sz : sᶜ.card ≤ 21 := by rw [Finset.card_compl]; omega
  have sm := (plane_data e n pa pb pc cs.le pl fit).2.2
  constructor
  · intro H sub hp
    have f : Fits a H sᶜ := fun x m => off_fit a s x (sub m)
    have := (plane_data e.cycle.cycle n pc pa pb sz hp f).2.1
    omega
  intro H sub hp
  have f : Fits c H sᶜ := fun x m => off_fit c s x (sub m)
  have := (plane_data e.cycle n pb pc pa sz hp f).1
  omega
end

end Audit43.Binary.TwentyOne
end

noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen
open Square (twice add_zero_iff)
open scoped Classical

-- SquareCost
/-! The support cost of a full square, including the endpoint at twenty-four. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem bill (e : Exact a b c) (h : IsSupport (a.domRestrict H) s)
    {k : ℕ} (cost : Cost H k) :
    k + (16 - 4 * width H - finrank F (away b s)) +
      (16 - 4 * height H - finrank F (away c s)) ≤ s.card := by
  have h' : IsSupport (a.domRestrict H) sᶜᶜ := by rwa [compl_compl]
  have pp := prices e (s:=sᶜ) h' cost
  rw [compl_compl] at pp
  exact pp

theorem back (e : Exact a b c) (f : Fits a H s) :
    height (away b s) + width H ≤ 4 ∧ height H + width (away c s) ≤ 4 :=
  ⟨behind e.cycle (off_fit b s) f (fun _ m => Finset.mem_compl.mp m),
   behind e f (off_fit c s) (fun _ h m => Finset.mem_compl.mp m h)⟩

omit [Fintype I] in
theorem square_dims (w : width H ≤ 2) (h : height H ≤ 2) (d : 4 ≤ finrank F H) :
    width H = 2 ∧ height H = 2 ∧ finrank F H = 4 := by
  have := rectangle H
  have := Nat.mul_le_mul_right (height H) w
  have := Nat.mul_le_mul_left (width H) h
  omega

theorem square24 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (f : Fits a H s) (w : width H ≤ 2) (h : height H ≤ 2) (d : 4 ≤ finrank F H) :
    24 ≤ s.card ∧ (s.card ≤ 24 →
      finrank F (away b s) = 3 ∧ finrank F (away c s) = 3) := by
  obtain ⟨w',h',d'⟩ := square_dims w h d
  obtain ⟨q,hq,sub⟩ := trim f
  have fq : Fits a H q := fun x hx => on_actual hq ⟨x,hx⟩
  have lim : 23 ≤ q.card := by
    by_contra! lt
    have := three_small pa fq (by omega) (.inr w)
    omega
  have small : qᶜ.card ≤ 22 := by rw [Finset.card_compl]; omega
  obtain ⟨sb,sc⟩ := back e fq
  have := three_small pb (off_fit b q) small (.inl (by omega))
  have := three_small pc (off_fit c q) small (.inr (by omega))
  have := bill e hq (fourteen d' w' h')
  have := Finset.card_le_card sub
  refine ⟨by omega,fun l => ?_⟩
  have eq := Finset.eq_of_subset_of_card_le sub (by omega)
  rw [← eq]
  omega
end

-- NarrowCost
/-! All plane blocks of dimension five or more pay twenty extra positions. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

omit [Fintype I] in
theorem thin_two (pa : Planes a) (f : Fits a H s) (w : width H ≤ 1)
    (d : 2 ≤ finrank F H) : 21 ≤ s.card := by
  obtain ⟨L,le,dl⟩ := take_dim H d
  obtain ⟨v,nv,P,dp,inc⟩ := row_plane L ((width_mono le).trans w) dl
  exact (pa v nv).1 P dp s (fun y => f _ (le (inc y)))

theorem thin_three (pa : Planes a) (f : Fits a H s) (w : width H ≤ 1)
    (d : 3 ≤ finrank F H) : 25 ≤ s.card := by
  obtain ⟨L,le,dl⟩ := take_dim H d
  obtain ⟨v,nv,P,dp,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
  exact triples (pa v nv).1 P (dp.trans dl) s (fun y => f _ (le (inc y)))

theorem inputs_of (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c) : Inputs a :=
  ⟨(weaken19 pa).start,(automatic_four e n (weaken19 pa) (weaken19 pb) (weaken19 pc)).1⟩

theorem narrow_cost (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (f : Fits a H s) (w : width H ≤ 2) (d : 5 ≤ finrank F H) :
    finrank F H + 20 ≤ s.card := by
  obtain ⟨q,hq,sub⟩ := trim f
  have fq : Fits a H q := fun x hx => on_actual hq ⟨x,hx⟩
  have lim : 24 ≤ q.card := by
    by_contra! lt
    have := before_edge (inputs_of e n pa pb pc) fq (by omega) d
    omega
  have small : qᶜ.card ≤ 18 := by rw [Finset.card_compl]; omega
  have rect := rectangle H
  have mul := Nat.mul_le_mul_right (height H) w
  have hi := (area H).2
  obtain ⟨sb,sc⟩ := back e fq
  have w' : width H = 2 := by
    have := Nat.mul_le_mul_left (width H) hi
    omega
  have := three_small (inputs_of e.cycle n pb pc pa) (off_fit b q) (by omega) (.inl (by omega))
  have low : Cost H (3 * height H + finrank F H + 3) := by
    apply cost_rev
    rw [← dim_rev H]
    exact retain_cost (rev H) (by rw [dim_rev]; unfold height at hi; omega)
  have := bill e hq low
  have := Finset.card_le_card sub
  by_cases full : height H = 4
  · omega
  by_cases big : 2 ≤ finrank F (away c q)
  · have := thin_two pc (off_fit c q) (by omega) big
    omega
  omega

theorem low_cost (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (f : Fits a H s) (h : height H ≤ 2) (d : 5 ≤ finrank F H) :
    finrank F H + 20 ≤ s.card := by
  have := narrow_cost e.reverse.cycle.cycle n pa.flip pc.flip pb.flip
    (fits_flip f) h (by rw [dim_rev]; exact d)
  rwa [dim_rev] at this
end

-- ImageTriple
/-! A four-space with three narrow hyperplanes through a row plane. -/
section
variable {H P X Y Z : Space}

theorem extend_line {W U R : Submodule F V} {v : V} (le : W ≤ U)
    (lim : finrank F U ≤ finrank F W + 1) (m : v ∈ U) (nv : v ∉ W)
    {x : M} (a : ∀ y ∈ W, mv x y ∈ R) (b : mv x v ∈ R) :
    ∀ y ∈ U, mv x y ∈ R := by
  intro y hy
  by_cases h : y ∈ W
  · exact a _ h
  have k := a _ (Square.Pencil.outside le lim hy m h nv)
  have eq : mv x y = mv x (y+v) + mv x v := by
    let f := (evaluate (⊤ : Space)).flip ⟨x,Submodule.mem_top⟩
    change f y = f (y+v) + f v
    rw [map_add,add_assoc,twice,add_zero]
  rw [eq]
  exact R.add_mem k b

theorem compressed_image (d : finrank F H = 4) (h : height H ≤ 2)
    (w : width P = 1) {R : Submodule F V} (dr : finrank F R = 1)
    (ri : R ≤ images H) (im : ∀ x ∈ H, ∀ y ∈ orth P, mv x y ∈ R) :
    ∃ K : Space, K ≤ H ∧ 3 ≤ finrank F K ∧ height K ≤ 1 := by
  obtain ⟨v,nv⟩ : ∃ v, v ∉ orth P := by
    by_contra! all
    have eq : orth P = ⊤ := eq_top_iff.mpr fun x _ => all x
    have k := dims P
    rw [eq,finrank_top,vdim] at k
    omega
  let L := R.comap (evaluate H v)
  have pp : (evaluate H v).range ≤ images H := by
    rintro _ ⟨x,rfl⟩
    exact annihilates x.property v
  refine ⟨L.map H.subtype,H.map_subtype_le L,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    have hh := preimage_dim (evaluate H v) pp ri
    change finrank F H + finrank F R ≤ finrank F L + finrank F (images H) at hh
    have := images_dim H
    have dd : 3 ≤ finrank F L := by omega
    exact dd
  apply (height_le (P:=R) ?_).trans dr.le
  rintro _ ⟨x,hx,rfl⟩ y
  have := dims P
  have lim : finrank F (⊤ : Submodule F V) ≤ finrank F (orth P) + 1 := by rw [finrank_top,vdim]; omega
  exact extend_line (le_top : orth P ≤ ⊤) lim
    (Submodule.mem_top : v ∈ (⊤ : Submodule F V)) nv (im _ x.property) hx y Submodule.mem_top

theorem mv_sum (x y : M) (v : V) : mv (x+y) v = mv x v + mv y v :=
  map_add (evaluate (⊤ : Space) v) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩

theorem through_pair (sub : P ≤ X) (inc : X ≤ H) (w : width P = 1)
    (wx : width X ≤ 2) (join : X ⊔ Z = H) {v : V} (mz : v ∈ orth Z)
    (miss : v ∉ orth H) (mp : v ∈ orth P) :
    ∀ x ∈ X, ∀ y ∈ orth P, mv x y ∈ (evaluate H v).range := by
  have nx : v ∉ orth X := by
    intro m
    apply miss
    apply mem_orth.mpr
    intro t ht
    rw [← join] at ht
    obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp ht
    rw [mv_sum,mem_orth.mp m _ hx,mem_orth.mp mz _ hz,add_zero]
  intro x hx
  have := dims P
  have := dims X
  have lim : finrank F (orth P) ≤ finrank F (orth X) + 1 := by omega
  apply extend_line (orth_anti sub) lim mp nx
  · intro y hy
    rw [mem_orth.mp hy _ hx]
    exact Submodule.zero_mem _
  exact ⟨⟨x,inc hx⟩,rfl⟩

theorem three_sections (d : finrank F H = 4) (h : height H ≤ 2) (wh : 3 ≤ width H)
    (w : width P = 1) (px : P ≤ X) (py : P ≤ Y) (pz : P ≤ Z)
    (wx : width X ≤ 2) (wy : width Y ≤ 2) (wz : width Z ≤ 2) (dz : 3 ≤ finrank F Z)
    (xy : X ⊔ Y = H) (xz : X ⊔ Z = H) (yz : Y ⊔ Z = H) :
    ∃ K : Space, K ≤ H ∧ 3 ≤ finrank F K ∧ height K ≤ 1 := by
  obtain ⟨v,mz,miss⟩ : ∃ v ∈ orth Z, v ∉ orth H := by
    by_contra! all
    have := Submodule.finrank_mono (show orth Z ≤ orth H from fun x hx => all x hx)
    have := dims Z
    have := dims H
    omega
  have inc : Z ≤ H := le_sup_right.trans_eq xz
  have deg : finrank F (evaluate H v).range = 1 := by
    have le : Z ≤ slice H v := fun x hx => mem_slice.mpr ⟨inc hx,mem_orth.mp mz x hx⟩
    have := Submodule.finrank_mono le
    have := slice_rank H v
    have lt : slice H v < H := lt_of_le_not_ge (slice_le H v)
      (fun le => miss (orth_anti le (in_slice_orth H v)))
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega
  apply compressed_image d h w deg
  · rintro _ ⟨x,rfl⟩
    exact annihilates x.property v
  intro t ht u hu
  rw [← xy] at ht
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ht
  rw [mv_sum]
  exact Submodule.add_mem _
    (through_pair px (le_sup_left.trans_eq xy) w wx xz mz miss (orth_anti pz mz) x hx u hu)
    (through_pair py (le_sup_right.trans_eq xy) w wy yz mz miss (orth_anti pz mz) y hy u hu)
end

-- GrowPair
/-! Local rank increments above a plane supported on twenty-one positions. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

variable {t r : Finset I}

abbrev part (a : M →ₗ[F] (I → F)) (s : Finset I) : Space := away a sᶜ

theorem grow_off (a : M →ₗ[F] (I → F)) (le : s ⊆ p) :
    finrank F (away a s) + s.card ≤ finrank F (away a p) + p.card := by
  have h := enlarge_by a s (p \ s)
  rw [Finset.union_sdiff_of_subset le,Finset.card_sdiff_of_subset le] at h
  have := Finset.card_le_card le
  omega

theorem grow_in (a : M →ₗ[F] (I → F)) (le : s ⊆ p) :
    finrank F (part a p) + s.card ≤ finrank F (part a s) + p.card := by
  have h := grow_off a (show pᶜ ⊆ sᶜ from fun _ m => Finset.mem_compl.mpr
    fun u => Finset.mem_compl.mp m (le u))
  rw [Finset.card_compl,Finset.card_compl] at h
  have := Finset.card_le_univ s
  have := Finset.card_le_univ p
  unfold part
  omega

theorem part_le (a : M →ₗ[F] (I → F)) (le : s ⊆ p) : part a s ≤ part a p :=
  in_short (fun x h i m => inside_fit a s x h i fun k => m (le k))

theorem off_le (a : M →ₗ[F] (I → F)) (le : s ⊆ p) : away a p ≤ away a s :=
  in_away (fun x h i m => off_fit a p x h i fun k =>
    m (Finset.mem_compl.mpr (fun j => Finset.mem_compl.mp k (le j))))

structure Stage (a b c : M →ₗ[F] (I → F)) (s : Finset I) : Prop where
  eqn : Exact a b c
  cap : Fintype.card I ≤ 42
  pa : Planes a
  pb : Planes b
  pc : Planes c
  cs : s.card = 21
  plane : finrank F (part b s) = 2
  row : width (part b s) = 1
  four : finrank F (away c s) = 4
  avoid : NoRuling (away c s)

theorem Stage.width_two (st : Stage a b c s) (le : s ⊆ t)
    (two : 2 ≤ finrank F (away c t)) : width (part b t) ≤ 2 := by
  have h := (sides st.eqn.cycle.cycle t).2
  change height (away c t) + width (part b t) ≤ 4 at h
  by_contra! big
  have := (st.avoid.sub (off_le c le)).reverse.wide (by
    rw [dim_rev]
    unfold height at h
    omega)
  unfold height at h
  omega

theorem Stage.pair (st : Stage a b c s) (le : s ⊆ t) (size : t.card ≤ 23)
    (ht : height (part b t) ≤ 2) :
    width (part b t) ≤ 2 ∧ finrank F (part b t) ≤ 3 := by
  have g := grow_off c le
  rw [st.four,st.cs] at g
  have w := st.width_two le (by omega)
  refine ⟨w,?_⟩
  by_contra! big
  have ia := inputs_of st.eqn st.cap st.pa st.pb st.pc
  have ib := inputs_of st.eqn.cycle st.cap st.pb st.pc st.pa
  have ic := inputs_of st.eqn.cycle.cycle st.cap st.pc st.pa st.pb
  have := (square24 st.eqn.cycle st.cap ib ic ia (inside_fit b t) w ht big).1
  omega

theorem Stage.wider (st : Stage a b c s) (sr : s ⊆ r) (tr : t ⊆ r)
    (ct : t.card = 24) (cr : r.card = 25) (ht : height (part b r) ≤ 2)
    (d : 5 ≤ finrank F (part b r)) : 3 ≤ width (part b t) := by
  have g := grow_in b tr
  have h := (height_mono (part_le b tr)).trans ht
  by_contra! small
  have w : width (part b t) ≤ 2 := by omega
  have ia := inputs_of st.eqn st.cap st.pa st.pb st.pc
  have ib := inputs_of st.eqn.cycle st.cap st.pb st.pc st.pa
  have ic := inputs_of st.eqn.cycle.cycle st.cap st.pc st.pa st.pb
  have four : 4 ≤ finrank F (part b t) := by omega
  have := ((square24 st.eqn.cycle st.cap ib ic ia (inside_fit b t) w h four).2 ct.le).1
  have := grow_off c tr
  have := st.width_two sr (by omega)
  have := square_dims this ht (by omega)
  omega
end

-- SelectThree
/-! Choosing three extra positions with no extra word confined to just one. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

variable {t r u₁ u₂ : Finset I}

theorem part_join (d₁ : 3 ≤ finrank F (part b u₁)) (d₂ : 3 ≤ finrank F (part b u₂))
    (d : finrank F (part b (u₁ ∩ u₂)) ≤ 2) :
    4 ≤ finrank F (part b u₁ ⊔ part b u₂ : Space) := by
  have le : part b u₁ ⊓ part b u₂ ≤ part b (u₁ ∩ u₂) := by
    apply in_short
    intro x hx i m
    by_cases p : i ∈ u₁
    · exact inside_fit b u₂ x hx.2 i fun k => m (Finset.mem_inter.mpr ⟨p,k⟩)
    exact inside_fit b u₁ x hx.1 i p
  have := Submodule.finrank_mono le
  have := Submodule.finrank_sup_add_finrank_inf_eq (part b u₁) (part b u₂)
  omega

theorem Stage.choose_three (st : Stage a b c s) (sr : s ⊆ r) (cr : r.card = 25)
    (hr : height (part b r) ≤ 2) :
    ∃ t, s ⊆ t ∧ t ⊆ r ∧ t.card = 24 ∧
       ∀ u : Finset I, s ⊆ u → u ⊆ t → u.card = 22 → finrank F (part b u) ≤ 2 := by
  have cs := st.cs
  by_cases extra : ∃ i ∈ r, i ∉ s ∧ 3 ≤ finrank F (part b (insert i s))
  · obtain ⟨i,ir,ns,large⟩ := extra
    refine ⟨r.erase i,Finset.subset_erase.mpr ⟨sr,ns⟩,Finset.erase_subset _ _,
      by rw [Finset.card_erase_of_mem ir,cr],?_⟩
    intro u su ut cu
    have ni := (Finset.subset_erase.mp ut).2
    have sub : insert i u ⊆ r := Finset.insert_subset ir (Finset.subset_erase.mp ut).1
    have sz : (insert i u).card ≤ 23 := by rw [Finset.card_insert_of_notMem ni,cu]
    have high := (st.pair (su.trans (Finset.subset_insert i u)) sz
      ((height_mono (part_le b sub)).trans hr)).2
    have eq : insert i s ∩ u = s := by
      ext j
      simp only [Finset.mem_inter,Finset.mem_insert]
      exact ⟨fun h => h.1.resolve_left (fun e => ni (e ▸ h.2)),fun h => ⟨.inr h,su h⟩⟩
    by_contra! big
    have := part_join large (show 3 ≤ finrank F (part b u) from big) (by rw [eq,st.plane])
    have := Submodule.finrank_mono (sup_le
      (part_le b (Finset.insert_subset (Finset.mem_insert_self i u) (su.trans (Finset.subset_insert i u))))
      (part_le b (Finset.subset_insert i u)))
    omega
  obtain ⟨t,st',tr,ct⟩ := Finset.exists_subsuperset_card_eq sr (by omega : s.card ≤ 24) (by omega)
  refine ⟨t,st',tr,ct,?_⟩
  intro u su ut cu
  obtain ⟨i,iu,ns⟩ := show ∃ i ∈ u, i ∉ s from by
    by_contra! no
    have := Finset.card_le_card (show u ⊆ s from fun j h => no j h)
    omega
  have eq : insert i s = u := Finset.eq_of_subset_of_card_le (Finset.insert_subset iu su)
    (by rw [Finset.card_insert_of_notMem ns]; omega)
  by_contra! big
  exact extra ⟨i,tr (ut iu),ns,by rw [eq]; exact big⟩
end

-- GrowFour
/-! Four added positions can increase the dimension by at most two. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

variable {t r : Finset I}

theorem Stage.four_more (st : Stage a b c s) (sr : s ⊆ r) (cr : r.card = 25)
    (hr : height (part b r) ≤ 2) : finrank F (part b r) ≤ 4 := by
  by_contra! large
  have big : 5 ≤ finrank F (part b r) := large
  obtain ⟨t,st',tr,ct,good⟩ := st.choose_three sr cr hr
  have wt := st.wider sr tr ct cr hr big
  have ht := (height_mono (part_le b tr)).trans hr
  have dt : finrank F (part b t) = 4 := by
    have := grow_in b tr
    by_cases hi : 5 ≤ finrank F (part b t)
    · have k := low_cost st.eqn.cycle st.cap st.pb st.pc st.pa (inside_fit b t) ht hi
      change finrank F (part b t) + 20 ≤ t.card at k
      omega
    omega
  let L (i : I) := part b (t.erase i)
  have pair (i : I) (mi : i ∈ t \ s) :
      part b s ≤ L i ∧ width (L i) ≤ 2 ∧ 3 ≤ finrank F (L i) := by
    obtain ⟨it,ns⟩ := Finset.mem_sdiff.mp mi
    have sl : s ⊆ t.erase i := Finset.subset_erase.mpr ⟨st',ns⟩
    have cl : (t.erase i).card = 23 := by rw [Finset.card_erase_of_mem it,ct]
    have w := (st.pair sl cl.le ((height_mono (part_le b (Finset.erase_subset i t))).trans ht)).1
    have := grow_in b (Finset.erase_subset i t)
    exact ⟨part_le b sl,w,by unfold L; omega⟩
  have join (i j : I) (mi : i ∈ t \ s) (mj : j ∈ t \ s) (ne : i ≠ j) :
      L i ⊔ L j = part b t := by
    have sub : t.erase i ∩ t.erase j = (t.erase i).erase j := by
      ext k
      simp only [Finset.mem_inter,Finset.mem_erase]
      tauto
    have low : finrank F (part b (t.erase i ∩ t.erase j)) ≤ 2 := by
      rw [sub]
      obtain ⟨it,ns⟩ := Finset.mem_sdiff.mp mi
      obtain ⟨jt,ns'⟩ := Finset.mem_sdiff.mp mj
      apply good _ (Finset.subset_erase.mpr ⟨Finset.subset_erase.mpr ⟨st',ns⟩,ns'⟩)
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ne.symm,jt⟩),
        Finset.card_erase_of_mem it,ct]
    exact Submodule.eq_of_le_of_finrank_le
      (sup_le (part_le b (Finset.erase_subset i t)) (part_le b (Finset.erase_subset j t)))
      (dt.le.trans (part_join (pair i mi).2.2 (pair j mj).2.2 low))
  obtain ⟨x,y,z,xy,xz,yz,ex⟩ := Finset.card_eq_three.mp (show (t \ s).card = 3 by
    rw [Finset.card_sdiff_of_subset st',ct,st.cs])
  have mx : x ∈ t \ s := by simp [ex]
  have my : y ∈ t \ s := by simp [ex]
  have mz : z ∈ t \ s := by simp [ex]
  obtain ⟨K,le,d,h⟩ := three_sections dt ht wt st.row
    (pair x mx).1 (pair y my).1 (pair z mz).1
    (pair x mx).2.1 (pair y my).2.1 (pair z mz).2.1 (pair z mz).2.2
    (join x y mx my xy) (join x z mx mz xz) (join y z my mz yz)
  have fit : Fits b K t := fun x m => inside_fit b t _ (le m)
  have := thin_three st.pb.flip (fits_flip fit) h (by rw [dim_rev]; exact d)
  omega

theorem Stage.growth (st : Stage a b c s) (sr : s ⊆ r) (hr : height (part b r) ≤ 2) :
    (23 ≤ r.card → finrank F (part b r) + 20 ≤ r.card) ∧
    (25 ≤ r.card → finrank F (part b r) + 21 ≤ r.card) := by
  have cs := st.cs
  constructor
  · intro h
    obtain ⟨t,st',tr,ct⟩ := Finset.exists_subsuperset_card_eq sr (by omega) h
    have := (st.pair st' ct.le ((height_mono (part_le b tr)).trans hr)).2
    have := grow_in b tr
    omega
  intro h
  obtain ⟨t,st',tr,ct⟩ := Finset.exists_subsuperset_card_eq sr (by omega) h
  have := st.four_more st' ct ((height_mono (part_le b tr)).trans hr)
  have := grow_in b tr
  omega
end

-- Collect
/-! Assembling all the local data from the original ruling plane. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

theorem collect (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 21)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0) :
    Stage a b c s ∧ finrank F (away a s) = 3 ∧ width (away a s) = 2 ∧
    2 ≤ height (away a s) ∧ height (away a s) ≤ 3 := by
  obtain ⟨g,z,w,_,_,sm⟩ := profile e n pa pb pc hu dp cs loc
  have f : Fits b ((ruling u).domRestrict P).range s := by
    rintro _ ⟨v,rfl⟩ i m
    exact of_not_not fun h => m ((loc i).mpr ⟨v,h⟩)
  have inj : Function.Injective ((ruling u).domRestrict P) := by
    obtain ⟨j,nj⟩ : ∃ j, u j ≠ 0 := by by_contra! no; exact hu (funext no)
    intro x y hx
    ext i
    exact mul_right_cancel₀ nj (congrFun (congrFun hx i) j)
  have d := LinearMap.finrank_range_of_inj inj
  rw [dp] at d
  have low := Submodule.finrank_mono (in_short f)
  rw [d] at low
  have eq := Submodule.eq_of_le_of_finrank_le (in_short f) (sm.trans_eq d.symm)
  have ww := (ruling_size hu dp rfl).1
  rw [eq] at ww
  obtain ⟨ag,az⟩ := no_opposite e n pa pb pc cs ⟨u,P,hu,dp,.inl rfl⟩ f
  have lo := ag.wide (by omega)
  refine ⟨⟨e,n,pa,pb,pc,cs,le_antisymm sm low,ww,z,az⟩,g,by omega,?_,
    below_four e (by rw [Finset.card_compl]; omega) w sm⟩
  by_contra! small
  unfold height at small
  have := ag.reverse.wide (by rw [dim_rev]; omega)
  omega

theorem Stage.caps (st : Stage a b c s) (sr : s ⊆ p)
    (h : height (part b p) ≤ 2) :
    finrank F (part b p) ≤ 8 ∧
    finrank F (part b p) + 19 ≤ p.card ∧
    (23 ≤ p.card → finrank F (part b p) + 20 ≤ p.card) ∧
    (25 ≤ p.card → finrank F (part b p) + 21 ≤ p.card) := by
  have g := grow_in b sr
  rw [st.plane,st.cs] at g
  have := (rectangle _).trans (Nat.mul_le_mul (area _).1 h)
  exact ⟨by omega,by omega,st.growth sr h⟩

theorem Stage.c_plane (st : Stage a b c s) (w : width (part c p) ≤ 2) :
    finrank F (part c p) ≤ 8 ∧ (4 ≤ finrank F (part c p) → 23 ≤ p.card) ∧
    (5 ≤ finrank F (part c p) → finrank F (part c p) + 20 ≤ p.card) := by
  have := (rectangle _).trans (Nat.mul_le_mul w (area _).2)
  refine ⟨by omega,?_,fun d => narrow_cost st.eqn.cycle.cycle st.cap st.pc st.pa st.pb
    (inside_fit c p) w d⟩
  intro d
  by_contra! small
  have ic := inputs_of st.eqn.cycle.cycle st.cap st.pc st.pa st.pb
  exact (Nat.not_succ_le_self 3) (d.trans (three_small ic (inside_fit c p) (by omega) (.inr w)))

theorem Stage.c_row (st : Stage a b c s) (sr : s ⊆ p)
    (dg : finrank F (away a s) = 3) (w : width (part c p) ≤ 1) :
    finrank F (part c p) ≤ 4 ∧ (2 ≤ finrank F (part c p) → 22 ≤ p.card) ∧
    (3 ≤ finrank F (part c p) → 25 ≤ p.card) ∧
    (4 ≤ finrank F (part c p) → 28 ≤ p.card) := by
  have lim := (rectangle _).trans (Nat.mul_le_mul w (area _).2)
  have k : finrank F (part c p) ≤ 4 := by omega
  refine ⟨k,?_,thin_three st.pc (inside_fit c p) w,?_⟩
  · intro d
    by_contra! small
    have cs := st.cs
    have eq := Finset.eq_of_subset_of_card_le sr (by omega)
    subst p
    obtain ⟨H,le,dh⟩ := take_dim _ d
    obtain ⟨v,nv,P,dp,inc⟩ := row_plane H ((width_mono le).trans w) dh
    have := (row_data st.eqn.cycle st.cap st.pb st.pc st.pa nv dp cs.le
      (fun y => inside_fit c s _ (le (inc y)))).2.1
    omega
  intro d
  obtain ⟨v,nv,P,dp,inc⟩ := row_rep _ w (by omega)
  have full := (planes_force_full st.eqn st.cap st.pa st.pb st.pc).2.2
  exact (full v nv).1 P (dp.trans (le_antisymm k d)) p (fun y => inside_fit c p _ (inc y))
end

-- Budget21
/-! The budget on the actual support of the three-dimensional neighbour. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

def leftOver (m h b k : ℕ) := m - (8-b) - (16-4*h-k)

def Shape (m t h b k : ℕ) :=
  12 ≤ leftOver m h b k ∧ leftOver m h b k ≤ 13 ∧
  (h = 2 → m ≤ 15 ∧ 7 ≤ k ∧ 6 ≤ b ∧ 27 ≤ t) ∧
  (leftOver m h b k = 13 →
    (m = 20 ∧ t = 22 ∧ h = 3 ∧ b = 3 ∧ k = 2) ∨
    (m ≤ 14 ∧ 28 ≤ t ∧ 7 ≤ b ∧ k = 16 - 4*h))

def Outcomes (m t h b k : ℕ) :=
  Shape m t h b k ∧
  (m = 17 → t = 25 ∧ h = 3 ∧ b = 4 ∧ k = 3 ∧ leftOver m h b k = 12)

theorem arithmetic {m t h b k : ℕ} (tot : t + m ≤ 42) (size : 21 ≤ t)
    (hh : 2 ≤ h ∧ h ≤ 3) (lo : 12 + (8-b) + (16-4*h-k) ≤ m)
    (bb : b ≤ 8 ∧ b + 19 ≤ t ∧ (23 ≤ t → b+20 ≤ t) ∧ (25 ≤ t → b+21 ≤ t))
    (cc : k ≤ 8 ∧ (4 ≤ k → 23 ≤ t) ∧ (5 ≤ k → k+20 ≤ t))
    (rr : h = 3 → k ≤ 4 ∧ (2 ≤ k → 22 ≤ t) ∧ (3 ≤ k → 25 ≤ t) ∧
      (4 ≤ k → 28 ≤ t)) : Outcomes m t h b k := by
  unfold Outcomes Shape leftOver
  rcases hh with ⟨h1,h2⟩
  rcases bb with ⟨b1,b2,b3,b4⟩
  rcases cc with ⟨k1,k2,k3⟩
  by_cases ht : h = 3
  · obtain ⟨r1,r2,r3,r4⟩ := rr ht
    have sum : 24 ≤ m+b+k := by omega
    have eq : m - (8-b) - (16-4*h-k) + 12 = m+b+k := by omega
    have loc : (m+b+k ≤ 24 ∨ (m = 20 ∧ t = 22 ∧ b = 3 ∧ k = 2) ∨
        (m ≤ 14 ∧ 28 ≤ t ∧ 7 ≤ b ∧ k = 4 ∧ m+b+k = 25)) := by
      by_cases t1 : t ≤ 22
      · omega
      by_cases t2 : t ≤ 24
      · omega
      omega
    have at17 : m = 17 → t = 25 ∧ b = 4 ∧ k = 3 := by
      intro m17
      by_cases t1 : t ≤ 24
      · omega
      omega
    clear b3 b4 k2 k3 r2 r3 r4 rr
    omega
  have sum : 28 ≤ m+b+k := by omega
  have eq : m - (8-b) - (16-4*h-k) + 16 = m+b+k := by omega
  have tt : 27 ≤ t := by
    by_contra! lt
    by_cases t1 : t ≤ 22
    · omega
    by_cases t2 : t ≤ 24
    · omega
    omega
  have := b4 (by omega)
  clear b3 b4 k2 rr
  omega

theorem Stage.budget (st : Stage a b c s) (dg : finrank F (away a s) = 3)
    (wg : width (away a s) = 2) (hg : 2 ≤ height (away a s) ∧ height (away a s) ≤ 3)
    (act : IsSupport (a.domRestrict (away a s)) p) :
    Outcomes p.card pᶜ.card (height (away a s)) (finrank F (away b p)) (finrank F (away c p)) := by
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
  have bnd := st.caps sub hb
  have cnd := st.c_plane wc
  unfold part at bnd cnd
  rw [compl_compl] at bnd cnd
  have cs := st.cs
  have le := Finset.card_le_card sub
  have tot : pᶜ.card + p.card ≤ 42 := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ p
    have := st.cap
    omega
  refine arithmetic tot (by omega) hg lo bnd cnd ?_
  intro h
  have row := st.c_row sub dg (by unfold part; rw [compl_compl]; omega)
  unfold part at row
  rwa [compl_compl] at row
end

end Audit43.Binary.TwentyOne
end

noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen
open Square (twice add_zero_iff)
open scoped Classical
open Square

-- LightWords
/-! Counting short words in any reduced formula with width two. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {x y : H}

def wt {T : Type} [AddCommGroup T] [Module F T] (h : T →ₗ[F] (I → F)) (x : T) := (ones h Finset.univ x).card

theorem few_thin [Fintype H]
    (w : width H = 2) (nr : NoRuling H) :
    ((pts H).filter fun x => xr x ≤ 1).card ≤ 3 := by
  let E := (evaluate H).range
  obtain ⟨inst,_⟩ := binary_size E
  have n := pts_count (X:=E)
  change finrank F E = 2 at w
  rw [w] at n
  let B := fun e : E => (pts H).filter fun x => x ∈ e.val.ker
  have sm (e : E) (m : e ∈ pts E) : (B e).card ≤ 1 := by
    have ne : e ≠ 0 := (mem_pts (x:=e)).mp m
    obtain ⟨v,hv⟩ := e.property
    have nv : v ∉ orth H := by
      intro h
      apply ne
      apply Subtype.ext
      change e.val = 0
      rw [← hv]
      exact h
    have sw := slice_width (H:=H) nv
    have dim : finrank F (slice H v) ≤ 1 := by
      by_contra! large
      change width H = 2 at w
      have := (nr.sub (slice_le H v)).wide (by omega)
      omega
    unfold slice at dim
    rw [Submodule.finrank_map_subtype_eq,hv] at dim
    have c := (card_in e.val.ker).le.trans (Nat.pow_le_pow_right (by decide) dim)
    change (B e).card + 1 ≤ 2^1 at c
    omega
  have sub : (pts H).filter (fun x => xr x ≤ 1) ⊆ (pts E).biUnion B := by
    intro x hx
    have small : xr x ≤ 1 := (Finset.mem_filter.mp hx).2
    by_contra miss
    have inj : Function.Injective (ev E x) := by
      intro p q he
      by_contra ne
      have z : (p-q).val x = 0 := sub_eq_zero.mpr he
      exact miss (Finset.mem_biUnion.mpr ⟨p-q,(mem_pts (x:=p-q)).mpr (sub_ne_zero.mpr ne),
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,z⟩⟩)
    have eq := LinearMap.finrank_range_of_inj (f:=ev E x) inj
    have hi : xr x = 2 := eq.trans w
    omega
  have high := (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum sm))
  rw [Finset.sum_const,smul_eq_mul] at high
  omega

theorem short_count [Fintype H] (rep : Formula H h a b)
    (w : width H = 2) (nr : NoRuling H) :
    ((pts H).filter fun x => wt h x < 8).card ≤ 3 := by
  apply le_trans (Finset.card_le_card ?_) (few_thin w nr)
  intro x hx
  obtain ⟨m,l⟩ := Finset.mem_filter.mp hx
  have := (word_cost rep x).trans_lt l
  exact Finset.mem_filter.mpr ⟨m,by omega⟩

theorem hit_sum [Fintype H] (d : finrank F H = 3) (h : H →ₗ[F] (I → F)) :
    ∑ x ∈ pts H, wt h x ≤ 4 * Fintype.card I := by
  have lim (i : I) : ((pts H).filter fun x => h x i = 1).card ≤ 4 := by
    let l := (LinearMap.proj i).comp h
    have cover : (pts H).filter (fun x => h x i = 1) ⊆ pts H \ ((pts H).filter fun x => x ∈ l.ker) := by
      intro x m
      obtain ⟨mx,e⟩ := Finset.mem_filter.mp m
      apply Finset.mem_sdiff.mpr
      refine ⟨mx,fun k => one_ne_zero (e.symm.trans ?_)⟩
      exact LinearMap.mem_ker.mp (Finset.mem_filter.mp k).2
    have := Finset.card_le_card cover
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at this
    have z := scalar_cut l
    have c := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ finrank F l.ker by omega)).trans_eq
      (card_in l.ker).symm
    have k := pts_count (X:=H)
    rw [d] at k
    omega
  change (∑ x ∈ pts H, (Finset.univ.filter fun i => h x i = 1).card) ≤ _
  have hit (x : H) : (Finset.univ.filter fun i => h x i = 1).card =
      ∑ i, if h x i = 1 then 1 else 0 := by rw [Finset.sum_boole,Nat.cast_id]
  simp_rw [hit]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_boole,Nat.cast_id]
  exact (Finset.sum_le_sum (s:=Finset.univ) fun i _ => lim i).trans_eq (by simp [mul_comm])

theorem light_pair (rep : Formula H h a b) (nr : NoRuling H)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (lx : wt h x < 8) (ly : wt h y < 8) : 8 ≤ wt h (x+y) := by
  by_contra! small
  have low (u : H) (l : wt h u < 8) : ∃ v, Thin (evaluate H).range u v := by
    have := (word_cost rep u).trans_lt l
    exact rank_small (by omega)
  obtain ⟨_,tx⟩ := low _ lx
  obtain ⟨_,ty⟩ := low _ ly
  obtain ⟨_,ts⟩ := low _ small
  exact line_impossible nr.apart nx ny ne tx ty ts
end

-- ThreeLights
/-! At length twelve the short words would have to be three fives. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {x y : H}

theorem hit_pair {T : Type} [AddCommGroup T] [Module F T] (h : T →ₗ[F] (I → F)) (x y : T) :
    wt h (x+y) + 2 * (ones h Finset.univ x ∩ ones h Finset.univ y).card = wt h x + wt h y ∧
    wt h x + wt h y + wt h (x+y) ≤ 2 * Fintype.card I := by
  let P := ones h Finset.univ x
  let Q := ones h Finset.univ y
  have eq : ones h Finset.univ (x+y) = (P ∪ Q) \ (P ∩ Q) := by
    ext i
    rcases binary_scalar (h x i) with a|a <;>
      rcases binary_scalar (h y i) with b|b <;>
        simp [ones,P,Q,a,b,twice]
  have sub : P ∩ Q ⊆ P ∪ Q := Finset.inter_subset_left.trans Finset.subset_union_left
  have := Finset.card_le_card sub
  have := Finset.card_union_add_card_inter P Q
  have := Finset.card_le_univ (P ∪ Q)
  unfold wt
  rw [eq,Finset.card_sdiff_of_subset sub]
  change _ + 2 * (P ∩ Q).card = P.card + Q.card ∧ P.card + Q.card + _ ≤ _
  omega

theorem light_bill (rep : Formula H h a b) (nr : NoRuling H)
    (d : finrank F H = 3) (w : width H = 2) {r : ℕ}
    (low : ∀ x : H, x ≠ 0 → r ≤ wt h x) :
    ∃ A : Finset H, (∀ x ∈ A, x ≠ 0 ∧ wt h x < 8) ∧ A.card ≤ 3 ∧
    (7 - A.card) * 8 + (∑ x ∈ A, wt h x) ≤ 4 * Fintype.card I ∧
    A.card * r ≤ ∑ x ∈ A, wt h x := by
  obtain ⟨inst,_⟩ := binary_size H
  let A := (pts H).filter fun x => wt h x < 8
  have mem (x : H) : x ∈ A ↔ x ≠ 0 ∧ wt h x < 8 := by simp [A]
  have sub : A ⊆ pts H := Finset.filter_subset _ _
  have size : (pts H).card = 7 := by
    have k := pts_count (X:=H)
    rw [d] at k
    omega
  refine ⟨A,fun x => (mem x).mp,short_count rep w nr,?_,?_⟩
  · have lim := hit_sum d h
    have est : (∑ _x ∈ pts H \ A, 8) ≤ ∑ x ∈ pts H \ A, wt h x := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨mx,na⟩ := Finset.mem_sdiff.mp hx
      exact le_of_not_gt (fun l => na ((mem x).mpr ⟨mem_pts.mp mx,l⟩))
    have bound := Nat.add_le_add_right est (∑ x ∈ A, wt h x)
    rw [Finset.sum_sdiff sub,Finset.sum_const,smul_eq_mul,
      Finset.card_sdiff_of_subset sub,size] at bound
    exact bound.trans lim
  have est : (∑ _x ∈ A, r) ≤ ∑ x ∈ A, wt h x := Finset.sum_le_sum
    (fun x m => low x ((mem x).mp m).1)
  simpa using est

theorem no_thirteen (rep : Formula H h a b) (nr : NoRuling H)
    (d : finrank F H = 3) (w : width H = 2) (cap : Fintype.card I ≤ 13)
    (low : ∀ x : H, x ≠ 0 → 7 ≤ wt h x) : False := by
  obtain ⟨A,_,_,_,_⟩ := light_bill rep nr d w low
  omega

theorem three_fives (rep : Formula H h a b) (nr : NoRuling H)
    (d : finrank F H = 3) (w : width H = 2) (cap : Fintype.card I ≤ 12)
    (low : ∀ x : H, x ≠ 0 → 5 ≤ wt h x) :
    ∃ x y z : H, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ wt h x = 5 ∧ wt h y = 5 ∧ wt h z = 5 ∧
      wt h (x+y) = 8 ∧ wt h (x+z) = 8 ∧ wt h (y+z) = 8 := by
  obtain ⟨A,mem,small,top,bot⟩ := light_bill rep nr d w low
  have ca : A.card = 3 := by omega
  have sum : (∑ x ∈ A, wt h x) ≤ 16 := by omega
  obtain ⟨x,y,z,xy,xz,yz,eq⟩ := Finset.card_eq_three.mp ca
  obtain ⟨nx,lx⟩ := mem x (by simp [eq])
  obtain ⟨ny,ly⟩ := mem y (by simp [eq])
  obtain ⟨nz,lz⟩ := mem z (by simp [eq])
  rw [eq,Finset.sum_insert (by simp [xy,xz]),Finset.sum_insert (by simp [yz]),Finset.sum_singleton] at sum
  have := low x nx
  have := low y ny
  have := low z nz
  have := light_pair rep nr nx ny xy lx ly
  have := light_pair rep nr nx nz xz lx lz
  have := light_pair rep nr ny nz yz ly lz
  have cnt := (hit_pair h (x+z) (y+z)).2
  rw [pair_add] at cnt
  have := (hit_pair h x y).1
  have := (hit_pair h x z).1
  exact ⟨x,y,z,xy,xz,yz,by omega⟩
end

-- OneSide
/-! A slice of weight five is exact on the input or the output side. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {x y : H}

def InSide (h : H →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) (x : H) :=
  ∀ i, h x i = 1 → ∀ A, action x A = 0 → a A i = 0

def OutSide (h : H →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F)) (x : H) :=
  ∀ i, h x i = 1 → ∀ j, out b i j ∈ (ev (evaluate H).range x).range

theorem one_side (rep : Formula H h a b) (nx : x ≠ 0) (wx : wt h x = 5) :
    InSide h a x ∨ OutSide h b x := by
  let s := ones h Finset.univ x
  let P := (ev (evaluate H).range x).range
  have live : 0 < finrank F P := by
    by_contra! small
    have eq : P = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    apply nx
    apply separate_eval H x
    intro e m
    have l : e x ∈ P := ⟨⟨e,m⟩,rfl⟩
    rwa [eq,Submodule.mem_bot] at l
  have le : (inc P).range ≤ (synth b s).range := covers rep x
  by_cases top : 5 ≤ finrank F (synth b s).range
  · have inj : Function.Injective (synth b s) := full_rank_inj (by
      rw [finrank_pi,Fintype.card_coe]
      exact wx.le.trans top)
    left
    intro i hit A zero
    let j : s := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
    have z := inj (((from_formula rep x A).symm.trans zero).trans (map_zero _).symm)
    exact congrFun z j
  have bd : finrank F (synth b s).range ≤ 4 * finrank F P := by omega
  have eq := Submodule.eq_of_le_of_finrank_le le (bd.trans_eq (inc_dim P).symm)
  right
  intro i hit j
  let k : s := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩⟩
  have m : out b i ∈ (inc P).range := eq.symm ▸
    (show out b i ∈ (synth b s).range from ⟨_,synth_unit b s k⟩)
  obtain ⟨v,e⟩ := m
  rw [← e]
  exact (v j).property

theorem live_pair (rep : Formula H h a b) (d : finrank F H = 3) (w : width H = 2)
    (cap : Fintype.card I ≤ 12) (i : I) : (∃ A, a A i ≠ 0) ∧ (∃ j, out b i j ≠ 0) := by
  have live : ∃ x A B, h x i * a A i * b B i ≠ 0 := by
    by_contra! none
    let t := Finset.univ.erase i
    have form : Formula H ((readAt t).comp h) ((readAt t).comp a) ((readAt t).comp b) := by
      intro x A B
      rw [rep,tri,← Finset.sum_erase_add _ _ (Finset.mem_univ i),none,add_zero]
      exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun k => h x k * a A k * b B k)
    have fee := surplus H (by omega) t _ _ _ form
    rw [Fintype.card_coe,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ] at fee
    omega
  obtain ⟨x,A,B,ne⟩ := live
  refine ⟨⟨A,fun z => ne (by rw [z,mul_zero,zero_mul])⟩,?_⟩
  by_contra! all
  have eq : B = ∑ j, ∑ k, B j k • ruling (unit k) (unit j) := by
    ext u v
    simp [Finset.sum_apply,ruling,unit]
  have z : b B i = 0 := by
    rw [eq,map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_sum,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [map_smul,Pi.smul_apply]
    exact smul_eq_zero_of_right _ (congrFun (all j) k)
  exact ne (by rw [z,mul_zero])
end

-- Overlap
/-! A twelve-term formula on a plane-free three-space has a word of weight at most four. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {x y : H}

theorem separate_actions (nr : NoRuling H) (nx : x ≠ 0) (ny : y ≠ 0)
    (ne : x ≠ y) (lx : xr x ≤ 1) (ly : xr y ≤ 1) (A : M) :
    ∃ B, action x B = action x A ∧ action y B = 0 := by
  obtain ⟨v,tx⟩ := rank_small lx
  obtain ⟨_,ty⟩ := rank_small ly
  obtain ⟨e,he,ex,ey⟩ := nr.apart.rows nx ny ne tx ty
  let E := (evaluate H).range
  have pick (j : Fin 4) : ∃ u : E, u.val x = action x A j ∧ u.val y = 0 := by
    rcases on_line (tx _ (col H A j).property) with z|z
    · exact ⟨0,z.symm,rfl⟩
    exact ⟨⟨e,he⟩,((on_line (tx e he)).resolve_left ex).trans z.symm,ey⟩
  choose u ux uy using pick
  obtain ⟨B,eq⟩ := columns_onto H u
  exact ⟨B,funext fun j => by rw [action,eq]; exact ux j,
    funext fun j => by rw [action,eq]; exact uy j⟩

theorem side_conflict (rep : Formula H h a b) (nr : NoRuling H)
    (d : finrank F H = 3) (w : width H = 2) (cap : Fintype.card I ≤ 12)
    (ne : x ≠ y) (wx : wt h x = 5) (wy : wt h y = 5) (ws : wt h (x+y) = 8) :
    ¬ (InSide h a x ∧ InSide h a y) ∧ ¬ (OutSide h b x ∧ OutSide h b y) := by
  have := (hit_pair h x y).1
  obtain ⟨i,m⟩ := Finset.card_pos.mp
    (show 0 < (ones h Finset.univ x ∩ ones h Finset.univ y).card by omega)
  obtain ⟨mx,my⟩ := Finset.mem_inter.mp m
  have hx := (Finset.mem_filter.mp mx).2
  have hy := (Finset.mem_filter.mp my).2
  have nx : x ≠ 0 := by intro e; simp [e] at hx
  have ny : y ≠ 0 := by intro e; simp [e] at hy
  have lx : xr x ≤ 1 := by have := (word_cost rep x).trans_eq wx; omega
  have ly : xr y ≤ 1 := by have := (word_cost rep y).trans_eq wy; omega
  obtain ⟨⟨A,nA⟩,j,nj⟩ := live_pair rep d w cap i
  constructor
  · rintro ⟨ax,ay⟩
    obtain ⟨B,ex,ey⟩ := separate_actions nr nx ny ne lx ly A
    have same : action x (A+B) = 0 := by
      funext j
      change ev _ _ (col H (A+B) j) = 0
      rw [col_add,map_add]
      exact (add_zero_iff _ _).mpr (congrFun ex.symm j)
    have z := ax i hx (A+B) same
    rw [map_add,Pi.add_apply,ay i hy B ey,add_zero] at z
    exact nA z
  rintro ⟨bx,by'⟩
  obtain ⟨v,tx⟩ := rank_small lx
  obtain ⟨u,ty⟩ := rank_small ly
  obtain ⟨e,ex⟩ := bx i hx j
  obtain ⟨f,fy⟩ := by' i hy j
  have vx : out b i j = v := (on_line (ex ▸ tx _ e.property :
      out b i j ∈ Submodule.span F {v})).resolve_left nj
  have uy : out b i j = u := (on_line (fy ▸ ty _ f.property :
      out b i j ∈ Submodule.span F {u})).resolve_left nj
  exact ne (nr.apart.images nx ny tx ((uy.symm.trans vx) ▸ ty))

theorem no_twelve (rep : Formula H h a b) (nr : NoRuling H)
    (d : finrank F H = 3) (w : width H = 2) (cap : Fintype.card I ≤ 12)
    (low : ∀ x : H, x ≠ 0 → 5 ≤ wt h x) : False := by
  obtain ⟨x,y,z,xy,xz,yz,wx,wy,wz,s,t,u⟩ := three_fives rep nr d w cap low
  have side (a' : H) (w' : wt h a' = 5) := one_side rep
    (show a' ≠ 0 by intro e; simp [e,wt,ones] at w') w'
  obtain ⟨ai,ao⟩ := side_conflict rep nr d w cap xy wx wy s
  obtain ⟨bi,bo⟩ := side_conflict rep nr d w cap xz wx wz t
  obtain ⟨ci,co⟩ := side_conflict rep nr d w cap yz wy wz u
  rcases side x wx with ix|ox
  · exact co ⟨(side y wy).resolve_left (fun iy => ai ⟨ix,iy⟩),
      (side z wz).resolve_left (fun iz => bi ⟨ix,iz⟩)⟩
  exact ci ⟨(side y wy).resolve_right (fun oy => ao ⟨ox,oy⟩),
    (side z wz).resolve_right (fun oz => bo ⟨ox,oz⟩)⟩
end

end Audit43.Binary.TwentyOne
end

noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen
open Square (twice add_zero_iff)
open scoped Classical

-- ExactCharge
/-! The rank of an irrelevant list is exact on the actual support. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s t : Finset I} [Fintype I]

omit [Fintype I] in
theorem away_iff {x : M} : x ∈ away b t ↔ ∀ i ∈ t, b x i = 0 :=
  ⟨fun h i m => congrFun (LinearMap.mem_ker.mp h) ⟨i,m⟩,
   fun h => LinearMap.mem_ker.mpr (funext fun i => h i i.property)⟩

theorem packed_off (e : Exact a b c) (fit : Fits a H t) :
    away b t ≤ (pack H).range := by
  intro B hB
  have cols (j : Fin 4) : (fun i => B i j) ∈ orth H := by
    apply mem_orth.mpr
    intro x hx
    ext k
    change mv x (fun i => B i j) k = 0
    rw [← probe,e.cycle]
    apply Finset.sum_eq_zero
    intro i _
    by_cases m : i ∈ t
    · rw [away_iff.mp hB _ m,zero_mul,zero_mul]
    rw [fit x hx i m,mul_zero]
  exact ⟨fun j => ⟨_,cols j⟩,rfl⟩

theorem exact_charge (e : Exact a b c) (fit : Fits a H p) :
    finrank F (away b p) + charge b H p + 4 * width H = 16 := by
  have inc := packed_off e fit
  let r := (readAt p).comp (b.comp (pack H))
  have eq : r.ker.map (pack H) = away b p := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    intro x hx
    obtain ⟨v,rfl⟩ := inc hx
    exact ⟨v,hx,rfl⟩
  have inj : Function.Injective (pack H) := by
    intro x y z
    exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun z i) j)
  have dim : finrank F (away b p) = finrank F r.ker := by
    rw [← eq,← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext (inj e))
  have sum := r.finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at sum
  have := dims H
  change finrank F (away b p) + finrank F r.range + 4 * width H = 16
  omega

theorem exact_charge_right (e : Exact a b c) (fit : Fits a H p) :
    finrank F (away c p) + charge (c.comp transpose4) (rev H) p + 4 * height H = 16 := by
  have x := exact_charge e.reverse.cycle.cycle (fits_flip fit)
  rwa [flip_dim] at x
end

-- ActualTerms
/-! Carrying the actual support and the minimum weight through both eliminations. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

def MinimumEight (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ x : M, x ≠ 0 → ∀ s : Finset I, onSet s (a x) → 8 ≤ s.card

theorem actual_terms (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) :
    ∃ (t : Finset p) (f g : M →ₗ[F] (t → F)),
      Formula H (surviving a H p t) f g ∧
      t.card = leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) := by
  let h := (readAt p).comp (a.domRestrict H)
  let u := (readAt p).comp b
  let v := (readAt p).comp c
  let xx := (readAt p).comp (b.comp (pack H))
  let yy := (readAt p).comp (gap H c)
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
  unfold leftOver
  unfold height at *
  omega

omit [Fintype I] in
theorem retained_weight (min8 : MinimumEight a) (sup : IsSupport (a.domRestrict H) p)
    (t : Finset p) (x : H) (nx : x ≠ 0) :
    8 + t.card ≤ wt (surviving a H p t) x + p.card := by
  let L := Submodule.span F {x.val}
  have le : L ≤ H := (Submodule.span_singleton_le_iff_mem _ _).mpr x.property
  let h := surviving a H p t
  let q := ones h Finset.univ x
  have f (z : H) (m : z.val ∈ L) : onSet q (h z) := by
    rcases on_line m with a|a
    · rw [show z = 0 from Subtype.ext a,map_zero]
      exact fun _ _ => rfl
    rw [show z = x from Subtype.ext a]
    exact fun i ni => (binary_scalar _).resolve_right fun hi =>
      ni (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  obtain ⟨r,fr,lim⟩ := lost_positions sup le q f
  have d := min8 x.val (fun z => nx (Subtype.ext z)) r
    (fr x.val (Submodule.subset_span (Set.mem_singleton _)))
  exact (Nat.add_le_add_right d _).trans lim
end

-- Masks21
/-! In the twelve-term case the relation space on all original positions is stable under masks. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

def IndependentPairs (a b : M →ₗ[F] (I → F)) : Prop :=
  ∀ v : I → F, (∀ x y, tri v (a x) (b y) = 0) → v = 0

theorem IndependentPairs.read (ind : IndependentPairs b c) (p : Finset I) :
    IndependentPairs ((readAt p).comp b) ((readAt p).comp c) := by
  intro v rel
  let w (i : I) := if h : i ∈ p then v ⟨i,h⟩ else 0
  have zero : w = 0 := by
    apply ind
    intro x y
    unfold tri
    rw [← Finset.sum_subset (Finset.subset_univ p) (fun i _ hi => by simp [w,hi]),
        Finset.sum_subtype p (fun _ => Iff.rfl)]
    refine Eq.trans ?_ (rel x y)
    exact Finset.sum_congr rfl fun i _ => by simp [w,i.property]
  exact funext fun i => by simpa [w,i.property] using congrFun zero i.val

theorem flat_code (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) (ht : height H = 3)
    (cap : leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) ≤ 12) :
    let g := (readAt p).comp c
    ortho g = ((readAt p).comp (b.comp (pack H))).range := by
  intro g
  let r := (readAt p).comp (a.domRestrict H)
  let u := (readAt p).comp b
  let y := u.comp (pack H)
  have act : Active r := fun i => (sup i).mp i.property
  have sh : Formula H r u g := restricted_identity e.cycle H p sup
  have sub : y.range ≤ allowed r (ortho g) := by
    rintro _ ⟨v,rfl⟩ x z
    have zz := (sh x (pack H v) z).symm.trans (vanish H x v z)
    refine Eq.trans ?_ zz
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have inc : ortho g ≤ ortho g.range.subtype := by
    rintro v hv ⟨_,z,rfl⟩
    exact hv z
  have := Submodule.finrank_mono inc
  have bd := ortho_le g.range.subtype g.range.injective_subtype
  rw [Fintype.card_coe] at bd
  have dm : finrank F M = 16 := by simp [M,Mat,finrank_pi_fintype]
  have eq := g.finrank_range_add_finrank_ker
  change finrank F g.range + finrank F (away c p) = finrank F M at eq
  have f : Fits a H p := fun x hx => on_actual sup ⟨x,hx⟩
  have right := exact_charge_right e f
  have dl := exact_charge e f
  change finrank F (away b p) + finrank F y.range + 4 * width H = 16 at dl
  have := Submodule.finrank_mono sub
  obtain ⟨_,_,_,_,_,_,lim⟩ := systematic act (ortho g)
  unfold leftOver at cap
  have same : finrank F (ortho g) = finrank F (allowed r (ortho g)) := by omega
  have inside : allowed r (ortho g) ≤ ortho g := (exact_split act same).trans
    (Submodule.span_le.mpr (fun _ hx => hx.1))
  exact (Submodule.eq_of_le_of_finrank_le (sub.trans inside) (by omega)).symm

theorem mask_closed (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) (ht : height H = 3)
    (cap : leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) ≤ 12) :
    let r := (readAt p).comp (a.domRestrict H)
    let g := (readAt p).comp c
    ortho g ≤ allowed r (ortho g) := by
  intro r g
  let u := (readAt p).comp b
  let y := u.comp (pack H)
  have act : Active r := fun i => (sup i).mp i.property
  have sh : Formula H r u g := restricted_identity e.cycle H p sup
  have sub : y.range ≤ allowed r (ortho g) := by
    rintro _ ⟨v,rfl⟩ x z
    have zz := (sh x (pack H v) z).symm.trans (vanish H x v z)
    refine Eq.trans ?_ zz
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have eq : ortho g = y.range := flat_code e sup w ht cap
  exact eq.le.trans sub
end

end Audit43.Binary.TwentyOne
end

-- MaskOverlap
/-! The product of the two words is a relation on the original pairs. -/
noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen
open Square (twice add_zero_iff)
open scoped Classical
open Square

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {x y : H}

theorem zero_action (rep : Formula H h a b) {A : M} (ax : action x A = 0) :
    h x * a A ∈ ortho b := by
  intro B
  have zero : trABC A B x.val = 0 := by
    rw [trace_cycle]
    have eq (i j) : ∑ k, x.val j k * A k i = 0 := congrFun (congrFun ax i) j
    unfold trABC
    simp [eq]
  refine Eq.trans ?_ ((rep x A B).symm.trans zero)
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem no_mix (rep : Formula H h a b) (nr : NoRuling H)
    (closed : ortho b ≤ allowed h (ortho b)) (ind : IndependentPairs a b)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (lx : xr x ≤ 1) (ly : xr y ≤ 1) : h x * h y = 0 := by
  apply ind
  intro A B
  obtain ⟨D,ex,ey⟩ := separate_actions nr nx ny ne lx ly A
  have z : action x (A+D) = 0 := by
    funext j
    change ev _ _ (col H (A+D) j) = 0
    rw [col_add,map_add]
    exact (add_zero_iff _ _).mpr (congrFun ex.symm j)
  have v := closed (zero_action rep z) y
  have u := closed (zero_action rep ey) x
  have rel : (h x * h y) * a A ∈ ortho b := by
    have q := (ortho b).sub_mem v u
    rw [map_add,mul_add,mul_add,← mul_assoc,← mul_assoc,mul_comm (h y) (h x),
      mul_assoc (h x) (h y) (a D),add_sub_cancel_right] at q
    exact q
  refine Eq.trans ?_ (rel B)
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

theorem too_many_hits (rep : Formula H h a b) (nr : NoRuling H)
    (closed : ortho b ≤ allowed h (ortho b)) (ind : IndependentPairs a b)
    (d : finrank F H = 3) (low : ∀ x : H, x ≠ 0 → 8 ≤ wt h x) (cap : Fintype.card I ≤ 21)
    {J : Type} [Fintype J] (c : Basis J F H) (small : ∀ j, xr (c j) ≤ 1) : False := by
  let S := fun j => ones h Finset.univ (c j)
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset J)) S := by
    intro j _ k _ ne
    apply Finset.disjoint_left.mpr
    intro i m n
    have z := no_mix rep nr closed ind (c.ne_zero j) (c.ne_zero k)
      (fun e => ne (c.injective e)) (small j) (small k)
    have q := congrFun z i
    rw [Pi.mul_apply,(Finset.mem_filter.mp m).2,(Finset.mem_filter.mp n).2,one_mul,Pi.zero_apply] at q
    exact one_ne_zero q
  have lim := Finset.card_le_univ (Finset.univ.biUnion S)
  rw [Finset.card_biUnion dis] at lim
  have lo : (∑ _j : J, 8) ≤ ∑ j : J, (S j).card := Finset.sum_le_sum
    (fun j _ => low _ (c.ne_zero j))
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,← finrank_eq_card_basis c,d] at lo
  omega

end Audit43.Binary.TwentyOne
end

noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen
open Square (twice add_zero_iff)
open scoped Classical

-- LongSupport
/-! A tight height-three budget forces disjoint supports before the pivots. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

open Square

omit [Fintype I] in
theorem initial_weight (min8 : MinimumEight a) (sup : IsSupport (a.domRestrict H) p)
    (x : H) (nx : x ≠ 0) : 8 ≤ wt ((readAt p).comp (a.domRestrict H)) x := by
  let h := (readAt p).comp (a.domRestrict H)
  let q := ones h Finset.univ x
  have fit : onSet (q.image Subtype.val) (a x.val) := by
    intro i hi
    by_cases m : i ∈ p
    · apply (binary_scalar _).resolve_right
      intro e
      exact hi (Finset.mem_image.mpr ⟨⟨i,m⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩,rfl⟩)
    exact on_actual sup x i m
  exact (min8 x.val (fun z => nx (Subtype.ext z)) _ fit).trans Finset.card_image_le

theorem no_flat (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) (ht : height H = 3) (d : finrank F H = 3)
    (cap : leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) ≤ 12)
    (cp : p.card ≤ 21) (nr : NoRuling H) (min8 : MinimumEight a)
    (ind : IndependentPairs b c) : False := by
  obtain ⟨t,f,g,rep,size⟩ := actual_terms e sup w
  obtain ⟨J,inst,v,S,cs,_,hit⟩ := flat_blocks rep nr (by rw [Fintype.card_coe]; omega) (by omega)
  have low (j : J) : xr (v j) ≤ 1 := by
    have sub : ones (surviving a H p t) Finset.univ (v j) ⊆ S j := by
      intro i m
      apply (hit j i).mpr
      rw [(Finset.mem_filter.mp m).2]
      exact one_ne_zero
    have := (word_cost rep (v j)).trans ((Finset.card_le_card sub).trans_eq (cs j))
    omega
  have form : Formula H ((readAt p).comp (a.domRestrict H))
      ((readAt p).comp b) ((readAt p).comp c) := restricted_identity e.cycle H p sup
  exact too_many_hits form nr (mask_closed e sup w ht cap) (ind.read p) d
    (initial_weight min8 sup) (by rw [Fintype.card_coe]; exact cp) v low

theorem only_twenty (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) (ht : 2 ≤ height H ∧ height H ≤ 3) (d : finrank F H = 3)
    (outcome : Shape p.card pᶜ.card (height H) (finrank F (away b p)) (finrank F (away c p)))
    (cp : p.card ≤ 21) (nr : NoRuling H) (min8 : MinimumEight a)
    (ind : IndependentPairs b c) :
    p.card = 20 ∧ pᶜ.card = 22 ∧ height H = 3 ∧
      finrank F (away b p) = 3 ∧ finrank F (away c p) = 2 ∧
      ∃ (t : Finset p) (f g : M →ₗ[F] (t → F)),
        t.card = 13 ∧ Formula H (surviving a H p t) f g := by
  obtain ⟨t,f,g,rep,size⟩ := actual_terms e sup w
  obtain ⟨lower,upper,small,at13⟩ := outcome
  have twelve := surplus H (by omega) t _ _ _ rep
  rw [Fintype.card_coe] at twelve
  have m : 16 ≤ p.card := by
    by_contra! tiny
    have weight := retained_weight min8 sup t
    by_cases cheap : t.card ≤ 12
    · apply no_twelve rep nr d w (by rw [Fintype.card_coe]; omega)
      intro x hx
      have := weight x hx
      omega
    have := at13 (by omega)
    apply no_thirteen rep nr d w (by rw [Fintype.card_coe]; omega)
    intro x hx
    have := weight x hx
    omega
  have hh : height H = 3 := by omega
  have full : leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) = 13 := by
    by_contra low
    exact no_flat e sup w hh d (by omega) cp nr min8 ind
  obtain ⟨a1,a2,a3,a4,a5⟩ := (at13 full).resolve_right (by omega)
  exact ⟨a1,a2,a3,a4,a5,t,f,g,by omega,rep⟩
end

-- Residual21
/-! The remaining configuration for a 21-position row plane, with the additional hypotheses explicit. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I} [Fintype I]

structure Residual (a b c : M →ₗ[F] (I → F)) (s p : Finset I) : Prop where
  total : Fintype.card I = 42
  size : p.card = 20
  off : pᶜ.card = 22
  one : (pᶜ \ s).card = 1
  dim : finrank F (away a s) = 3
  rows : width (away a s) = 2
  images : height (away a s) = 3
  bdim : finrank F (away b p) = 3
  brows : width (away b p) = 2
  bimages : height (away b p) = 2
  cdim : finrank F (away c p) = 2
  crows : width (away c p) = 1
  common : finrank F (part c s) = 1
  cd : finrank F (part c p) = 3
  ch : height (part c p) = 2
  reduced : ∃ (t : Finset p) (f g : M →ₗ[F] (t → F)),
    t.card = 13 ∧ Formula (away a s) (surviving a (away a s) p t) f g

theorem residual21 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 21)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (act : IsSupport (a.domRestrict (away a s)) p)
    (min8 : MinimumEight a) (ind : IndependentPairs b c) :
    Residual a b c s p := by
  obtain ⟨st,d,w,h⟩ := collect e n pa pb pc hu dp cs loc
  have f : Fits b ((ruling u).domRestrict P).range s := by
    rintro _ ⟨v,rfl⟩ i m
    exact of_not_not fun k => m ((loc i).mpr ⟨v,k⟩)
  have nr := (no_opposite e n pa pb pc cs ⟨u,P,hu,dp,.inl rfl⟩ f).1
  have sub : s ⊆ pᶜ := by
    intro i m
    apply Finset.mem_compl.mpr
    intro ip
    obtain ⟨x,nx⟩ := (act i).mp ip
    exact nx (off_fit a s _ x.property i (fun k => Finset.mem_compl.mp k m))
  have len : p.card ≤ 21 := by
    have := Finset.card_le_card sub
    rw [Finset.card_compl] at this
    omega
  obtain ⟨m,t,hg,db,dc,red⟩ := only_twenty e act w h d (st.budget d w h act).1 len nr min8 ind
  have total : Fintype.card I = 42 := by rw [Finset.card_compl] at t; omega
  have fit : Fits a (away a s) p := fun x hx => on_actual act ⟨x,hx⟩
  obtain ⟨l,r⟩ := back e fit
  have bh : height (away b p) ≤ 2 := by omega
  have cw : width (away c p) ≤ 1 := by omega
  have low : 2 ≤ width (away b p) := by
    by_contra! no
    have := thin_three pb (off_fit b p) (by omega) db.ge
    omega
  have pair := st.pair sub (by omega) (by unfold part; rw [compl_compl]; exact bh)
  unfold part at pair
  rw [compl_compl] at pair
  have bw : width (away b p) = 2 := le_antisymm pair.1 low
  have br := rectangle (away b p)
  rw [bw] at br
  have cr := (rectangle (away c p)).trans (Nat.mul_le_mul_left _ (area _).2)
  have little : finrank F (part c s) = 1 := by
    have g := grow_in c sub
    have ws := width_mono (part_le c sub)
    unfold part at g ws ⊢
    rw [compl_compl] at g ws
    have k := (st.c_row (p:=s) (Finset.Subset.refl s) d (ws.trans cw)).2.1
    unfold part at k
    omega
  have gz := grow_off c sub
  rw [st.four] at gz
  have bound := (sides e.cycle p).1
  have zht : height (part c p) ≤ 2 := by
    change height (part c p) + width (away b p) ≤ 4 at bound
    omega
  have zdim := three_small (inputs_of e.cycle.cycle n pc pa pb) (inside_fit c p)
    (by omega) (.inl zht)
  change finrank F (part c p) ≤ 3 at zdim
  change 4 + s.card ≤ finrank F (part c p) + pᶜ.card at gz
  have zlo : 2 ≤ height (part c p) := by
    by_contra! no
    have := thin_two pc.flip (fits_flip (inside_fit c p)) (Nat.le_of_lt_succ no)
      (by rw [dim_rev]; change 2 ≤ finrank F (part c p); omega)
    omega
  exact ⟨total,m,t,by rw [Finset.card_sdiff_of_subset sub,t,cs],d,w,hg,db,bw,by omega,
    dc,by omega,little,by omega,by omega,red⟩
end

end Audit43.Binary.TwentyOne
end

noncomputable section
namespace Audit43.Binary.TwentyOne
open Module Expansion Costing Twenty Nineteen Eighteen Square
open scoped Classical

-- SliceRanks
/-! Reading one set of positions inside another, and orthogonality on a single label. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

abbrev view (b : M →ₗ[F] (I → F)) (G : Space) (q : Finset I) :=
  (readAt q).comp (b.domRestrict G)

abbrev rankAt (b : M →ₗ[F] (I → F)) (G : Space) (q : Finset I) :=
  finrank F (view b G q).range

omit [Fintype I] in
theorem view_rank (b : M →ₗ[F] (I → F)) (G : Space) (q : Finset I) :
    rankAt b G q + finrank F (G ⊓ away b q : Space) = finrank F G := by
  have eq : (view b G q).ker.map G.subtype = G ⊓ away b q := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x.property,hx⟩
    exact fun x hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  exact (view b G q).finrank_range_add_finrank_ker

omit [Fintype I] in
theorem rank_sum (r : ∀ x ∈ G, ∀ y ∈ Z, ∑ i ∈ q, b x i * c y i = 0) :
    rankAt b G q + rankAt c Z q ≤ q.card := by
  have le : (view c Z q).range ≤ ortho (view b G q).range.subtype := by
    rintro _ ⟨y,rfl⟩ ⟨_,x,rfl⟩
    exact (Finset.sum_subtype q (fun _ => Iff.rfl) (fun i => b x.val i * c y.val i)).symm.trans
      (r _ x.property _ y.property)
  have := Submodule.finrank_mono le
  have k := ortho_le (view b G q).range.subtype (view b G q).range.injective_subtype
  rw [Fintype.card_coe] at k
  unfold rankAt
  omega

abbrev plus (b : M →ₗ[F] (I → F)) (p q : Finset I) := away b (p \ q)

omit [Fintype I] in
theorem plus_rank (b : M →ₗ[F] (I → F)) (le : q ⊆ p) :
    rankAt b (plus b p q) q + finrank F (away b p) = finrank F (plus b p q) := by
  have eq : plus b p q ⊓ away b q = away b p := by
    ext x
    simp only [plus,Submodule.mem_inf,away_iff,Finset.mem_sdiff]
    constructor
    · exact fun h i m => if n : i ∈ q then h.2 i n else h.1 i ⟨m,n⟩
    exact fun h => ⟨fun i m => h _ m.1,fun i m => h _ (le m)⟩
  rw [← eq]
  exact view_rank b _ _

theorem plus_sub (b : M →ₗ[F] (I → F)) (p : Finset I) (le : t ⊆ q) :
    plus b p t ≤ plus b p q :=
  off_le b (Finset.sdiff_subset_sdiff (Finset.Subset.refl p) le)

theorem plus_view (b : M →ₗ[F] (I → F)) (p : Finset I) (out : q ⊆ p) (le : t ⊆ q) :
    rankAt b (plus b p q) (q \ t) + finrank F (plus b p t) =
      finrank F (plus b p q) := by
  have eq : plus b p q ⊓ away b (q \ t) = plus b p t := by
    apply le_antisymm
    · intro x hx
      apply away_iff.mpr
      intro i m
      obtain ⟨mp,nt⟩ := Finset.mem_sdiff.mp m
      by_cases n : i ∈ q
      · exact away_iff.mp hx.2 i (Finset.mem_sdiff.mpr ⟨n,nt⟩)
      exact away_iff.mp hx.1 i (Finset.mem_sdiff.mpr ⟨mp,n⟩)
    exact le_inf (plus_sub b p le) (off_le b (Finset.sdiff_subset_sdiff
      out (Finset.Subset.refl _)))
  rw [← eq]
  exact view_rank b _ _

def Relations (b c : M →ₗ[F] (I → F)) (p q : Finset I) : Prop :=
  ∀ x ∈ plus b p q, ∀ y, ∑ i ∈ q, b x i * c y i = 0

theorem Relations.sub (rel : Relations b c p q) (out : q ⊆ p) (le : t ⊆ q) :
    Relations b c p t := by
  intro x hx y
  rw [Finset.sum_subset le (fun i hi nt => by
    rw [away_iff.mp hx i (Finset.mem_sdiff.mpr ⟨out hi,nt⟩),zero_mul])]
  exact rel _ (plus_sub b p le hx) y
end

-- SquareCut
/-! The inactive square and its extensions by a set of equal labels. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

structure Frame (a b c : M →ₗ[F] (I → F)) (p : Finset I) : Prop where
  eqn : Exact a b c
  sz : p.card = 20
  off : pᶜ.card = 22
  ad : finrank F (part a p) = 3
  live : IsSupport (a.domRestrict (part a p)) p
  bd : finrank F (away b p) = 3
  br : IsSupport (b.domRestrict (away b p)) pᶜ
  bw : width (away b p) = 2
  cd : finrank F (part c p) = 3
  nr : NoRuling (part c p)

structure Patch (a b c : M →ₗ[F] (I → F)) (p q : Finset I) : Prop extends Frame a b c p where
  sub : q ⊆ p
  ht : height (plus b p q) ≤ 2
  rel : Relations b c p q

theorem Patch.shrink (f : Patch a b c p q) (le : t ⊆ q) : Patch a b c p t :=
  ⟨f.toFrame,le.trans f.sub,(height_mono (plus_sub b p le)).trans f.ht,f.rel.sub f.sub le⟩

theorem complement_rank (c : M →ₗ[F] (I → F)) (_le : q ⊆ p) :
    rankAt c (part c p) q + finrank F (part c (p \ q)) = finrank F (part c p) := by
  have eq : part c p ⊓ away c q = part c (p \ q) := by
    apply le_antisymm
    · apply in_short
      intro x hx i hi
      by_cases m : i ∈ p
      · exact away_iff.mp hx.2 i (of_not_not fun h => hi (Finset.mem_sdiff.mpr ⟨m,h⟩))
      exact inside_fit c p x hx.1 i m
    exact le_inf (part_le c Finset.sdiff_subset) (in_away
      (fun x hx i n => inside_fit c _ x hx i fun m => n (Finset.mem_compl.mpr
        (Finset.mem_sdiff.mp m).2)))
  rw [← eq]
  exact view_rank c _ _

theorem extend_card (le : q ⊆ p) :
    (p \ q)ᶜ.card = pᶜ.card + q.card := by
  rw [Finset.card_compl,Finset.card_compl,Finset.card_sdiff_of_subset le]
  have := Finset.card_le_univ p
  have := Finset.card_le_card le
  omega

theorem Frame.width_cut (f : Frame a b c p) (le : q ⊆ p)
    (rk : rankAt c (part c p) q ≤ 1) : width (plus b p q) ≤ 2 := by
  have d := complement_rank c le
  rw [f.cd] at d
  have h := (sides f.eqn.cycle.cycle (p \ q)ᶜ).2
  rw [compl_compl] at h
  change height (part c (p \ q)) + width (plus b p q) ≤ 4 at h
  by_contra! bad
  have := (f.nr.sub (part_le c (Finset.sdiff_subset (s:=p) (t:=q)))).reverse.wide
    (by rw [dim_rev]; unfold height at h; omega)
  unfold height at h
  omega

theorem Frame.square_cut (f : Frame a b c p) (le : q ⊆ p)
    (_inc : away b p ≤ H) (d : 4 ≤ finrank F H) (w : width H ≤ 2) (h : height H ≤ 2)
    (act : IsSupport (b.domRestrict H) (p \ q)ᶜ) :
    3 + rankAt c (part c p) q ≤ q.card := by
  obtain ⟨w',h',d'⟩ := square_dims w h d
  have non : q.Nonempty := by
    by_contra no
    rw [Finset.not_nonempty_iff_eq_empty.mp no,Finset.sdiff_empty] at act
    have := Submodule.finrank_mono (in_away (H:=H) (a:=b) (s:=p)
      (fun x hx => on_actual act ⟨x,hx⟩))
    rw [f.bd] at this
    omega
  have lt : away a (p \ q)ᶜ < part a p := by
    refine lt_of_le_not_ge (part_le a Finset.sdiff_subset) ?_
    intro bad
    obtain ⟨i,m⟩ := non
    obtain ⟨x,n⟩ := (f.live i).mp (le m)
    exact n (inside_fit a _ _ (bad x.property) i (fun z => (Finset.mem_sdiff.mp z).2 m))
  have small := Submodule.finrank_lt_finrank_of_lt lt
  rw [f.ad] at small
  have r := complement_rank c le
  rw [f.cd] at r
  have k := bill f.eqn.cycle act (fourteen d' w' h')
  rw [extend_card le,f.off,w',h'] at k
  unfold part at r ⊢
  omega

theorem Frame.trim_square (f : Frame a b c p) (le : q ⊆ p)
    (inc : away b p ≤ H) (d : 4 ≤ finrank F H) (w : width H ≤ 2) (h : height H ≤ 2)
    (sub : H ≤ plus b p q) :
    ∃ t ⊆ q, 3 + rankAt c (part c p) t ≤ t.card ∧
      IsSupport (b.domRestrict H) (p \ t)ᶜ := by
  obtain ⟨r,ar,up⟩ := trim (H:=H) (s:=(p \ q)ᶜ) (c:=b)
    (fun x m => off_fit b _ _ (sub m))
  have lo : pᶜ ⊆ r := by
    intro i m
    obtain ⟨x,n⟩ := (f.br i).mp m
    exact (ar i).mpr ⟨⟨x.val,inc x.property⟩,n⟩
  have t : r ∩ p ⊆ q := by
    intro i m
    obtain ⟨mr,mp⟩ := Finset.mem_inter.mp m
    exact of_not_not (fun n => Finset.mem_compl.mp (up mr) (Finset.mem_sdiff.mpr ⟨mp,n⟩))
  have eq : (p \ (r ∩ p))ᶜ = r := by
    ext i
    by_cases m : i ∈ p
    · simp [m]
    simp [m,lo (Finset.mem_compl.mpr m)]
  have ar' : IsSupport (b.domRestrict H) (p \ (r ∩ p))ᶜ := by rwa [eq]
  exact ⟨_,t,f.square_cut (t.trans le) inc d w h ar',ar'⟩

theorem Patch.distance (f : Patch a b c p q) (tiny : q.card ≤ 2) :
    finrank F (plus b p q) ≤ 3 := by
  by_contra! large
  have k := plus_rank b f.sub
  rw [f.bd] at k
  have o := rank_sum (Z:=part c p) (c:=c) (fun x hx y _ => f.rel x hx y)
  have w := f.width_cut f.sub (by omega)
  obtain ⟨_,sub,lo,_⟩ := f.trim_square f.sub (off_le b Finset.sdiff_subset) large w f.ht le_rfl
  have := Finset.card_le_card sub
  omega
end

-- SixBits
/-! Binary words of distance three on at most six positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

def ThreeApart (D : Submodule F (I → F)) : Prop :=
  ∀ x ∈ D, x ≠ 0 → ∀ t : Finset I, onSet t x → 3 ≤ t.card

theorem Patch.dist (f : Patch a b c p q) :
    ThreeApart (view b (plus b p q) q).range := by
  rintro _ ⟨x,rfl⟩ nz t fit
  let r := t.image Subtype.val
  have sub : r ⊆ q := by
    rintro _ m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact i.property
  have mem : x.val ∈ plus b p r := by
    apply away_iff.mpr
    intro i m
    obtain ⟨mi,no⟩ := Finset.mem_sdiff.mp m
    by_cases k : i ∈ q
    · exact fit ⟨i,k⟩ (fun l => no (Finset.mem_image.mpr ⟨⟨i,k⟩,l,rfl⟩))
    exact away_iff.mp x.property i (Finset.mem_sdiff.mpr ⟨mi,k⟩)
  by_contra! bad
  have dim := (f.shrink sub).distance (Finset.card_image_le.trans (by omega))
  have eq := Submodule.eq_of_le_of_finrank_le (off_le b (Finset.sdiff_subset (s:=p) (t:=r)))
    (dim.trans_eq f.bd.symm)
  exact nz (funext fun i => away_iff.mp (eq.ge mem) i.val (f.sub i.property))

theorem Patch.small (f : Patch a b c p q) (sz : q.card ≤ 6) :
    rankAt b (plus b p q) q ≤ 1 ∨ rankAt b (plus b p q) q + 3 ≤ q.card := by
  by_contra! no
  exact code_bound q _ f.dist (by unfold rankAt at no; omega)
    (by rw [Fintype.card_coe]; unfold rankAt at no; omega) (by rwa [Fintype.card_coe])

theorem ThreeApart.weight {D : Submodule F (I → F)} (dist : ThreeApart D)
    (x : D) (nx : x ≠ 0) : 3 ≤ wt D.subtype x := by
  apply dist x.val x.property (fun z => nx (Subtype.ext z))
  intro i m
  exact (binary_scalar _).resolve_right (fun e =>
    m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩))

theorem ThreeApart.no_constant {D : Submodule F (I → F)} (dist : ThreeApart D)
    (lim : Fintype.card I ≤ 6) (lo : 2 ≤ finrank F D)
    (big : 6 ≤ Fintype.card I → 3 ≤ finrank F D) : (1 : I → F) ∉ D := by
  intro m
  let x : D := ⟨1,m⟩
  have full : wt D.subtype x = Fintype.card I := by simp [wt,ones,x]
  obtain ⟨inst,_⟩ := binary_size D
  have n := pts_count (X:=D)
  have pick (A : Finset D) (sz : A.card + 1 < 2 ^ finrank F D) :
      ∃ y ∈ pts D, y ∉ A := by
    by_contra! h
    have := Finset.card_le_card (show pts D ⊆ A from fun y hy => h y hy)
    omega
  have three (y : D) (ny : y ≠ 0) (ne : y ≠ x) :
      wt D.subtype y = 3 ∧ Fintype.card I = 6 := by
    have := dist.weight y ny
    have := dist.weight (x+y) (fun h => ne ((add_zero_iff _ _).mp h).symm)
    have := (hit_pair D.subtype x y).2
    omega
  obtain ⟨y,my,ny⟩ := pick {x} (by
    rw [Finset.card_singleton]
    exact lt_of_lt_of_le (by decide : 1+1 < 2^2) (Nat.pow_le_pow_right (by decide) lo))
  have yo := mem_pts.mp my
  have wy := three y yo (by simpa using ny)
  obtain ⟨z,mz,nz⟩ := pick {x,y,x+y} (by
    have len : ({x,y,x+y} : Finset D).card ≤ 3 := by
      have := Finset.card_insert_le x ({y,x+y} : Finset D)
      have := Finset.card_insert_le y ({x+y} : Finset D)
      rw [Finset.card_singleton] at this
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (big wy.2.ge)
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at nz
  have wz := three z (mem_pts.mp mz) nz.1
  have ws := three (z+y) (fun h => nz.2.1 ((add_zero_iff _ _).mp h)) (by
    intro h
    exact nz.2.2 (by rw [← h,add_assoc,twice,add_zero]))
  have := (hit_pair D.subtype z y).1
  omega

theorem Patch.no_constant (f : Patch a b c p q) (sz : q.card ≤ 6)
    (big : q.card ≤ finrank F (plus b p q)) (five : 5 ≤ q.card) :
    (1 : q → F) ∉ (view b (plus b p q) q).range := by
  have h := plus_rank b f.sub
  rw [f.bd] at h
  unfold rankAt at h
  exact f.dist.no_constant (by rwa [Fintype.card_coe]) (by omega)
    (by rw [Fintype.card_coe]; omega)
end

-- NoCompletion
/-! A dense six-position patch cannot complete the inactive square. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

theorem Frame.constant (f : Frame a b c p) (le : t ⊆ p)
    (inc : away b p ≤ H) (d : finrank F H = 4)
    (act : IsSupport (b.domRestrict H) (p \ t)ᶜ) :
    (1 : t → F) ∈ (view b (plus b p t) t).range := by
  have strict : away b p < H := lt_of_le_of_ne inc (fun e => by
    have := f.bd; rw [e,d] at this; omega)
  obtain ⟨B,hB,miss⟩ := exists_mem_notMem_of_lt strict
  have mem := in_away (H:=H) (a:=b) (s:=p \ t) (fun x hx => on_actual act ⟨x,hx⟩)
  refine ⟨⟨B,mem hB⟩,funext fun i => (binary_scalar _).resolve_left ?_⟩
  intro zero
  let L := away b p ⊔ (F ∙ B)
  have low : away b p < L := lt_of_le_not_ge le_sup_left
    (fun h => miss (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
  have eq : L = H := by
    have := Submodule.finrank_lt_finrank_of_lt low
    rw [f.bd] at this
    exact Submodule.eq_of_le_of_finrank_le
      (sup_le inc ((Submodule.span_singleton_le_iff_mem _ _).mpr hB)) (by omega)
  obtain ⟨x,n⟩ := (act i.val).mp (Finset.mem_compl.mpr
    (fun m => (Finset.mem_sdiff.mp m).2 i.property))
  have hx : x.val ∈ L := eq.symm ▸ x.property
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hz
  apply n
  change b x.val i.val = 0
  change b B i.val = 0 at zero
  rw [← h,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    away_iff.mp hy _ (le i.property),zero,smul_zero,add_zero]

theorem Patch.leftover (f : Patch a b c p q) (sub : t ⊆ q) :
    rankAt b (plus b p q) (q \ t) + rankAt c (part c p) q ≤
      (q \ t).card + rankAt c (part c p) t := by
  have rel (x) (hx : x ∈ plus b p q) (y) (hy : y ∈ part c (p \ t)) :
      ∑ i ∈ q \ t, b x i * c y i = 0 := by
    rw [Finset.sum_subset Finset.sdiff_subset (fun i mi n => by
      rw [inside_fit c _ y hy i (fun h =>
        n (Finset.mem_sdiff.mpr ⟨mi,(Finset.mem_sdiff.mp h).2⟩)),mul_zero])]
    exact f.rel _ hx y
  have eq : (p \ t) \ (q \ t) = p \ q := by
    ext i
    simp only [Finset.mem_sdiff]
    by_cases k : i ∈ t
    · simp [k,sub k]
    simp [k]
  have k := complement_rank c (show q \ t ⊆ p \ t from
    Finset.sdiff_subset_sdiff f.sub (Finset.Subset.refl t))
  rw [eq] at k
  have := rank_sum rel
  have := complement_rank c f.sub
  have := complement_rank c (sub.trans f.sub)
  omega

theorem Patch.six_square (f : Patch a b c p q) (sz : q.card = 6)
    (big : 6 ≤ finrank F (plus b p q))
    (inc : away b p ≤ H) (d : 4 ≤ finrank F H) (w : width H ≤ 2)
    (sub : H ≤ plus b p q) : False := by
  have h := (height_mono sub).trans f.ht
  have r : 2 ≤ rankAt c (part c p) q := by
    by_contra! bad
    have := (square_dims (f.width_cut f.sub (by omega)) f.ht (by omega)).2.2
    omega
  obtain ⟨t,le,price,act⟩ := f.trim_square f.sub inc d w h sub
  have grow := plus_view b p f.sub le
  have top := Submodule.finrank_le (view b (plus b p q) (q \ t)).range
  rw [finrank_pi,Fintype.card_coe,Finset.card_sdiff_of_subset le] at top
  change rankAt b (plus b p q) (q \ t) ≤ _ at top
  have len := Finset.card_le_card le
  have cut := f.shrink le
  have small : t.card ≤ 4 := by
    by_contra! large
    exact cut.no_constant (by omega) (by omega) large
      (f.constant cut.sub inc (square_dims w h d).2.2 act)
  have rk := plus_rank b cut.sub
  rw [f.bd] at rk
  have bound := cut.small (by omega)
  have := f.leftover le
  rw [Finset.card_sdiff_of_subset le] at this
  omega

theorem Patch.wide_six (f : Patch a b c p q) (sz : q.card = 6)
    (big : 6 ≤ finrank F (plus b p q)) : width (plus b p q) = 4 := by
  let L := plus b p q
  have inc : away b p ≤ L := off_le b Finset.sdiff_subset
  have ht : height L ≤ 2 := f.ht
  have dim : 6 ≤ finrank F L := big
  have wh : 2 < width L := by
    by_contra! low
    exact f.six_square sz big inc (by omega) low le_rfl
  obtain ⟨v,hv,nv⟩ : ∃ v ∈ orth (away b p), v ∉ orth L := by
    by_contra! no
    have := Submodule.finrank_mono (show orth (away b p) ≤ orth L from fun v => no v)
    have := dims L
    have u := dims (away b p)
    rw [f.bw] at u
    omega
  have keep : away b p ≤ slice L v := fun _ m => mem_slice.mpr ⟨inc m,mem_orth.mp hv _ m⟩
  have := slice_dim L v
  have := slice_width nv
  have := (area L).1
  change width L = 4
  by_contra no
  exact f.six_square sz big keep (by omega) (by omega) (slice_le _ _)
end

-- SixCount
/-! Seven nonzero tests would require at least twenty-five hits on six positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

theorem Patch.complement (f : Patch a b c p q) (t : Finset I) :
    height (part c (p \ t)) + width (plus b p t) ≤ 4 := by
  have h := (sides f.eqn.cycle.cycle (p \ t)ᶜ).2
  rw [compl_compl] at h
  exact h

theorem Patch.complete_rank (f : Patch a b c p q) (sz : q.card = 6)
    (big : 6 ≤ finrank F (plus b p q)) : rankAt c (part c p) q = 3 := by
  have k := f.complement q
  rw [f.wide_six sz big] at k
  have d := (rectangle (part c (p \ q))).trans (Nat.mul_le_mul (area _).1
    (show height (part c (p \ q)) ≤ 0 by omega))
  have := complement_rank c f.sub
  rw [f.cd] at this
  omega

theorem Patch.weights (f : Patch a b c p q) (sz : q.card = 6)
    (big : 6 ≤ finrank F (plus b p q)) (x : rev (part c p)) (nx : x ≠ 0) :
    let g := (view c (part c p) q).comp (turn (part c p)).toLinearMap
    3 ≤ wt g x ∧ (wt g x < 4 → xr x ≤ 1) := by
  intro g
  let y := turn (part c p) x
  let t := q.filter fun i => c y.val i = 0
  have sub : t ⊆ q := Finset.filter_subset _ _
  have cnt : t.card + wt g x = 6 := by
    have eq : wt g x = (q.filter (fun i => ¬ c y.val i = 0)).card := by
      apply Finset.card_bij (fun i _ => i.val)
      · intro i m
        have e : c y.val i.val = 1 := (Finset.mem_filter.mp m).2
        exact Finset.mem_filter.mpr ⟨i.property,e ▸ one_ne_zero⟩
      · exact fun _ _ _ _ e => Subtype.ext e
      intro i m
      obtain ⟨n,h⟩ := Finset.mem_filter.mp m
      exact ⟨⟨i,n⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(binary_scalar _).resolve_left h⟩,rfl⟩
    rw [eq,← sz]
    exact Finset.card_filter_add_card_filter_not (s:=q) _
  have mem : y.val ∈ part c (p \ t) := by
    apply away_iff.mpr
    intro i k
    by_cases m : i ∈ p
    · have l : i ∈ t := of_not_not fun no =>
        Finset.mem_compl.mp k (Finset.mem_sdiff.mpr ⟨m,no⟩)
      exact (Finset.mem_filter.mp l).2
    exact inside_fit c p _ y.property i m
  have line : Submodule.span F {x.val} ≤ rev (part c (p \ t)) :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (rev_mem mem)
  have pos := Submodule.finrank_mono line
  rw [finrank_span_singleton (show x.val ≠ 0 from fun h => nx (Subtype.ext h)),dim_rev] at pos
  have rel := f.leftover sub
  rw [f.complete_rank sz big,Finset.card_sdiff_of_subset sub] at rel
  have := complement_rank c (sub.trans f.sub)
  rw [f.cd] at this
  have := plus_view b p f.sub sub
  have many : t.card + 1 ≤ finrank F (plus b p t) := by omega
  have low := (f.shrink sub).small (by omega)
  have k := plus_rank b (sub.trans f.sub)
  rw [f.bd] at k
  refine ⟨by omega,fun lt => ?_⟩
  have wide : 3 ≤ width (plus b p t) := by
    by_contra! bad
    exact f.six_square sz big (H:=plus b p t) (off_le b Finset.sdiff_subset) (by omega)
      (show width (plus b p t) ≤ 2 by omega) (plus_sub b p sub)
  have := f.complement t
  exact (single_width x).trans ((width_mono line).trans
    (show height (part c (p \ t)) ≤ 1 by omega))

theorem Patch.no_six (f : Patch a b c p q) (sz : q.card = 6)
    (big : 6 ≤ finrank F (plus b p q)) : False := by
  let Z := rev (part c p)
  let g := (view c (part c p) q).comp (turn (part c p)).toLinearMap
  obtain ⟨inst,_⟩ := binary_size Z
  have d : finrank F Z = 3 := (dim_rev _).trans f.cd
  have w : width Z = 2 := by
    have z := (sides f.eqn.cycle.cycle pᶜ).2
    rw [compl_compl,f.bw] at z
    change width Z + 2 ≤ 4 at z
    exact le_antisymm (by omega) (f.nr.reverse.wide (by change width Z < finrank F Z; omega))
  let A := (pts Z).filter fun x => xr x ≤ 1
  have sm : A.card ≤ 3 := few_thin w f.nr.reverse
  have all : (pts Z).card = 7 := by
    have h := pts_count (X:=Z)
    rw [d] at h
    omega
  have base : ∑ _x ∈ A, 3 ≤ ∑ x ∈ A, wt g x := Finset.sum_le_sum (fun x m =>
    (f.weights sz big x (mem_pts.mp (Finset.mem_filter.mp m).1)).1)
  have rest : ∑ _x ∈ pts Z \ A, 4 ≤ ∑ x ∈ pts Z \ A, wt g x := by
    apply Finset.sum_le_sum
    intro x hx
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hx
    exact le_of_not_gt fun l => n (Finset.mem_filter.mpr ⟨m,(f.weights sz big x (mem_pts.mp m)).2 l⟩)
  have gap := (add_le_add rest base)
  have sub : A ⊆ pts Z := Finset.filter_subset _ _
  rw [Finset.sum_sdiff sub,Finset.sum_const,Finset.sum_const,
    Finset.card_sdiff_of_subset sub,smul_eq_mul,smul_eq_mul] at gap
  have h := hit_sum d g
  rw [Fintype.card_coe,sz] at h
  omega
end

-- PatchBound
/-! A group of two or more positions cannot attain the bound for a full-height cut. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

theorem Patch.large (f : Patch a b c p q) (len : 6 ≤ q.card)
    (d : q.card ≤ finrank F (plus b p q)) : False := by
  obtain ⟨t,le,sz⟩ := Finset.exists_subset_card_eq len
  have h := plus_view b p f.sub le
  have k := Submodule.finrank_le (view b (plus b p q) (q \ t)).range
  rw [finrank_pi,Fintype.card_coe,Finset.card_sdiff_of_subset le] at k
  change rankAt b (plus b p q) (q \ t) ≤ _ at k
  exact (f.shrink le).no_six sz (by omega)

theorem extra_word (_le : q ⊆ p)
    (dim : finrank F (away b p) < finrank F (plus b p q))
    (lack : ∀ t ⊆ q, t.card < q.card → finrank F (plus b p t) ≤ finrank F (away b p)) :
    ∃ x ∈ plus b p q, ∀ i ∈ q, b x i = 1 := by
  have lt : away b p < plus b p q := lt_of_le_of_ne (off_le b Finset.sdiff_subset)
    (fun k => (Nat.ne_of_lt dim) (congrArg (fun L : Space => finrank F L) k))
  obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_lt lt
  refine ⟨x,hx,fun i m => (binary_scalar _).resolve_left ?_⟩
  intro zero
  have small := lack (q.erase i) (Finset.erase_subset _ _) (Finset.card_erase_lt_of_mem m)
  have eq := Submodule.eq_of_le_of_finrank_le (off_le b Finset.sdiff_subset) small
  apply nx
  apply eq.ge
  apply away_iff.mpr
  intro j k
  obtain ⟨mj,n⟩ := Finset.mem_sdiff.mp k
  by_cases e : j = i
  · rwa [e]
  exact away_iff.mp hx j (Finset.mem_sdiff.mpr ⟨mj,fun h => n (Finset.mem_erase.mpr ⟨e,h⟩)⟩)

theorem Patch.gap (f : Patch a b c p q) (len : 2 ≤ q.card)
    (lc : finrank F (away c p) = 2)
    (row : ∀ t ⊆ q, (3 ≤ finrank F (plus c p t) → 3 ≤ t.card) ∧
      (4 ≤ finrank F (plus c p t) → 6 ≤ t.card) ∧ finrank F (plus c p t) ≤ 4) :
    finrank F (plus b p q) + finrank F (plus c p q) < q.card + 4 := by
  by_contra! bad
  obtain ⟨p3,p4,cap⟩ := row q (Finset.Subset.refl _)
  have sm : q.card < 6 := lt_of_not_ge (fun h => f.large h (by omega))
  have k := plus_rank b f.sub
  rw [f.bd] at k
  have := f.small sm.le
  have := f.distance
  have sz : q.card = 3 := by omega
  obtain ⟨x,hx,hit⟩ := extra_word (b:=b) f.sub (by rw [f.bd]; omega)
    (fun _ h n => by rw [f.bd]; exact (f.shrink h).distance (by omega))
  obtain ⟨y,_,yes⟩ := extra_word (b:=c) f.sub (by omega) (by
    intro t h n
    have := (row t h).1
    omega)
  have e := f.rel _ hx y
  have eq : (∑ i ∈ q, b x i * c y i) = ∑ _i ∈ q, (1 : F) :=
    Finset.sum_congr rfl fun i m => by rw [hit _ m,yes _ m,one_mul]
  rw [eq,Finset.sum_const,sz] at e
  exact (by decide : (3 : ℕ) • (1 : F) ≠ 0) e
end

-- FullCut
/-! A repeated coordinate label forces a loss of image dimension on its kernel. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

structure Scene (a b c : M →ₗ[F] (I → F)) (p : Finset I) : Prop extends Frame a b c p where
  pa : Planes a
  pb : Planes b
  pc : Planes c
  cap : Fintype.card I ≤ 42
  rows : width (part a p) = 2
  imgs : height (part a p) = 3
  clean : NoRuling (part a p)
  cd0 : finrank F (away c p) = 2

theorem Scene.row_bound (f : Scene a b c p) (le : q ⊆ p) (w : width (plus c p q) ≤ 1) :
    (3 ≤ finrank F (plus c p q) → 3 ≤ q.card) ∧
    (4 ≤ finrank F (plus c p q) → 6 ≤ q.card) ∧ finrank F (plus c p q) ≤ 4 := by
  have cap := (rectangle _).trans (Nat.mul_le_mul w (area _).2)
  have size := extend_card le
  rw [f.off] at size
  have fit : Fits c (plus c p q) (p \ q)ᶜ := off_fit _ _
  refine ⟨fun d => ?_,fun d => ?_,by omega⟩
  · have := thin_three f.pc fit w d
    omega
  obtain ⟨v,nv,P,dp,inc⟩ := row_rep _ w (by omega)
  have full := (planes_force_full f.eqn f.cap f.pa f.pb f.pc).2.2
  have := (full v nv).1 P (dp.trans (le_antisymm (by omega) d)) _ (fun y => fit _ (inc y))
  omega

theorem packed_same (sub : H ≤ G) (w : width H = width G) : (pack H).range = (pack G).range := by
  have eq := Submodule.eq_of_le_of_finrank_le (orth_anti sub)
    (by have := dims G; have := dims H; omega)
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨fun j => ⟨_,eq.ge (x j).property⟩,rfl⟩
  rintro _ ⟨x,rfl⟩
  exact ⟨fun j => ⟨_,eq.le (x j).property⟩,rfl⟩

theorem Scene.rows_of_two (f : Scene a b c p) (sub : H ≤ part a p) (d : finrank F H = 2) :
    width H = 2 := by
  have lo := (width_mono sub).trans_eq f.rows
  by_contra bad
  have := (f.clean.sub sub).wide (by omega)
  omega

theorem Scene.group_small (f : Scene a b c p) (le : q ⊆ p)
    (sub : H ≤ part a p) (d : finrank F H = 2) (h : height H = 3)
    (act : IsSupport (a.domRestrict H) (p \ q))
    (x : part a p) (hit : ∀ i ∈ q, a x.val i = 1) : q.card ≤ 1 := by
  have w := f.rows_of_two sub d
  have fit : Fits a H (p \ q) := fun y hy => on_actual act ⟨y,hy⟩
  obtain ⟨hb,hc⟩ := back f.eqn fit
  change height (plus b p q) + width H ≤ 4 at hb
  change height H + width (plus c p q) ≤ 4 at hc
  have packB := packed_off f.eqn fit
  rw [packed_same sub (w.trans f.rows.symm)] at packB
  have rel : Relations b c p q := by
    intro B m C
    obtain ⟨v,ev⟩ := packB m
    have z := vanish _ x v C
    rw [ev,f.eqn.cycle] at z
    unfold tri at z
    rw [← Finset.sum_subset (Finset.subset_univ q) (fun i _ n => by
      by_cases ip : i ∈ p
      · rw [away_iff.mp m _ (Finset.mem_sdiff.mpr ⟨ip,n⟩),zero_mul,zero_mul]
      rw [inside_fit a p _ x.property i ip,mul_zero])] at z
    exact Eq.trans (Finset.sum_congr rfl fun i mi => by rw [hit i mi,mul_one]) z
  have patch : Patch a b c p q := ⟨f.toFrame,le,by omega,rel⟩
  have cost : Cost H 12 := cost_rev (by
    have k := flat (rev H)
    change Cost (rev H) (4 * height H) at k
    rw [h] at k
    exact k)
  have price := bill f.eqn act cost
  rw [w,h,Finset.card_sdiff_of_subset le,f.sz] at price
  change 12 + (16 - 4*2 - finrank F (plus b p q)) +
    (16 - 4*3 - finrank F (plus c p q)) ≤ 20 - q.card at price
  have l := Finset.card_le_card le
  rw [f.sz] at l
  by_contra! many
  have := patch.gap many f.cd0 (fun t m =>
    f.row_bound (m.trans le) ((width_mono (plus_sub c p m)).trans (by omega)))
  omega
end

-- SingleCut
/-! After deleting a single full-height label the irrelevant code is the whole relation space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

variable {i j k : I}

def Solo (b c : M →ₗ[F] (I → F)) (G : Space) (p : Finset I) (i : I) :=
  i ∈ p ∧ ∀ v : I → F,
    (∀ y, ∑ j ∈ p.erase i, c y j * v j = 0) ↔
    ∃ B ∈ (pack G).range, ∀ j ∈ p.erase i, b B j = v j

theorem Scene.single (f : Scene a b c p) (m : i ∈ p)
    (sub : H ≤ part a p) (d : finrank F H = 2) (h : height H = 3)
    (act : IsSupport (a.domRestrict H) (p.erase i)) :
    Solo b c (part a p) p i := by
  have w := f.rows_of_two sub d
  have fit : Fits a H (p.erase i) := fun y hy => on_actual act ⟨y,hy⟩
  obtain ⟨hb,hc⟩ := back f.eqn fit
  have sz : (p.erase i).card = 19 := by rw [Finset.card_erase_of_mem m,f.sz]
  have cs : (p.erase i)ᶜ.card = 23 := by
    have k := f.off
    rw [Finset.card_compl] at k ⊢
    have := f.sz
    have := Finset.card_le_univ p
    omega
  have db : finrank F (away b (p.erase i)) ≤ 3 := by
    by_contra! large
    have hZ := grow_in c (Finset.erase_subset i p)
    rw [f.cd,f.sz,sz] at hZ
    have low : 2 ≤ height (part c (p.erase i)) := by
      by_contra! low
      have := (f.nr.sub (part_le c (Finset.erase_subset i p))).reverse.wide
        (by rw [dim_rev]; unfold height at low; omega)
      unfold height at low
      omega
    have bc := (sides f.eqn.cycle.cycle (p.erase i)ᶜ).2
    rw [compl_compl] at bc
    change height (part c (p.erase i)) + width (away b (p.erase i)) ≤ 4 at bc
    have := (square24 f.eqn.cycle f.cap (inputs_of f.eqn.cycle f.cap f.pb f.pc f.pa)
      (inputs_of f.eqn.cycle.cycle f.cap f.pc f.pa f.pb) (inputs_of f.eqn f.cap f.pa f.pb f.pc)
      (off_fit b (p.erase i)) (by omega) (by omega) large).1
    omega
  have dc : finrank F (away c (p.erase i)) ≤ 2 := by
    by_contra! large
    have := thin_three f.pc (off_fit c (p.erase i)) (by omega) large
    omega
  have eq := flat_code f.eqn act w h (by unfold leftOver; omega)
  rw [← LinearMap.comp_assoc,LinearMap.range_comp,packed_same sub (w.trans f.rows.symm)] at eq
  refine ⟨m,fun v => ?_⟩
  have iff : (∀ y, ∑ j ∈ p.erase i, c y j * v j = 0) ↔
      readAt (p.erase i) v ∈ ortho ((readAt (p.erase i)).comp c) := by
    apply forall_congr'
    intro y
    rw [Finset.sum_subtype _ (fun _ => Iff.rfl)]
    rfl
  rw [iff,eq]
  exact ⟨fun ⟨B,mem,e⟩ => ⟨B,mem,fun j mj => congrFun e ⟨j,mj⟩⟩,
    fun ⟨B,mem,e⟩ => ⟨B,mem,funext fun j => e j j.property⟩⟩
end

-- Solo
/-! Three independent single labels restrict every lifted word. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

variable {i j k : I}

theorem IndependentPairs.live (ind : IndependentPairs b c) (i : I) :
    (∃ B, b B i ≠ 0) ∧ (∃ C, c C i ≠ 0) := by
  by_contra! no
  let v : I → F := fun j => if j = i then 1 else 0
  have eq : v = 0 := by
    apply ind
    intro B C
    by_cases m : b B i = 0
    · simp [tri,v,m]
    simp [tri,v,no ⟨B,m⟩ C]
  have := congrFun eq i
  simp [v] at this

theorem Solo.same (si : Solo b c G p i) (sj : Solo b c G p j)
    (ind : IndependentPairs b c) {B : M} (m : B ∈ (pack G).range) :
    b B i = b B j := by
  have eq (C : M) : c C i * b B i = c C j * b B j := by
    have e (l : I) (sl : Solo b c G p l) :
        c C l * b B l = ∑ k ∈ p, c C k * b B k := by
      have h := (sl.2 (b B)).mpr ⟨B,m,fun _ _ => rfl⟩ C
      rw [← Finset.add_sum_erase _ _ sl.1,h,add_zero]
    exact (e i si).trans (e j sj).symm
  obtain ⟨X,hx⟩ := (ind.live i).2
  obtain ⟨Y,hy⟩ := (ind.live j).2
  rcases binary_scalar (b B i) with u|u <;> rcases binary_scalar (b B j) with v|v
  · exact u.trans v.symm
  · exact False.elim (hy (by simpa [u,v] using (eq Y).symm))
  · exact False.elim (hx (by simpa [u,v] using eq X))
  exact u.trans v.symm

theorem Solo.lift (si : Solo b c G p i) (e : Exact a b c)
    (fit : Fits a G p) (x : G) (xi : a x.val i = 0) (B : M)
    (van : ∀ C, trABC B C x.val = 0) :
    ∃ D ∈ (pack G).range, ∀ j ∈ p.erase i, b D j = a x.val j * b B j := by
  apply (si.2 (a x.val * b B)).mp
  intro C
  have h := van C
  rw [e.cycle] at h
  unfold tri at h
  rw [← Finset.sum_subset (Finset.subset_univ (p.erase i)) (fun j _ n => by
    by_cases m : j = i
    · rw [m,xi,mul_zero]
    rw [fit _ x.property _ (fun k => n (Finset.mem_erase.mpr ⟨m,k⟩)),mul_zero])] at h
  exact Eq.trans (Finset.sum_congr rfl fun j _ => by simp only [Pi.mul_apply,mul_comm,mul_left_comm]) h

theorem Solo.force (si : Solo b c G p i) (sj : Solo b c G p j) (sk : Solo b c G p k)
    (ind : IndependentPairs b c) (e : Exact a b c) (fit : Fits a G p)
    (z : G) (zi : a z.val i = 0) (zj : a z.val j = 1) (zk : a z.val k = 0)
    (ki : k ≠ i) {B : M} (m : B ∈ (pack G).range) : b B k = 0 := by
  have ji : j ≠ i := fun eq => one_ne_zero (zj.symm.trans (by rw [eq,zi]))
  obtain ⟨D,md,d⟩ := si.lift e fit z zi B (by
    obtain ⟨v,rfl⟩ := m
    exact vanish G z v)
  have l := sj.same sk ind md
  rw [d j (Finset.mem_erase.mpr ⟨ji,sj.1⟩),d k (Finset.mem_erase.mpr ⟨ki,sk.1⟩),zj,zk,
    one_mul,zero_mul] at l
  exact (sk.same sj ind m).trans l

theorem Solo.clash (si : Solo b c G p i) (sj : Solo b c G p j) (sk : Solo b c G p k)
    (ind : IndependentPairs b c) (e : Exact a b c) (fit : Fits a G p) (nr : NoRuling G)
    {x y z : G} (xi : a x.val i = 0) (xk : a x.val k = 1)
    (yj : a y.val j = 0) (yk : a y.val k = 1)
    (zi : a z.val i = 0) (zj : a z.val j = 1) (zk : a z.val k = 0)
    (ne : x ≠ y) (lx : xr x ≤ 1) (ly : xr y ≤ 1) : False := by
  have ki : k ≠ i := fun h => one_ne_zero (xk.symm.trans (by rw [h,xi]))
  have kj : k ≠ j := fun h => one_ne_zero (yk.symm.trans (by rw [h,yj]))
  have nx : x ≠ 0 := by intro h; simp [h] at xk
  have ny : y ≠ 0 := by intro h; simp [h] at yk
  have kill (l : I) (sl : Solo b c G p l) (kl : k ≠ l) (v : G)
      (vl : a v.val l = 0) (vk : a v.val k = 1) (B : M) (h : action v B = 0) :
      b B k = 0 := by
    have van : ∀ C, trABC B C v.val = 0 := by
      intro C
      rw [trace_cycle]
      have eq (u w) : ∑ r, v.val w r * B r u = 0 := congrFun (congrFun h u) w
      unfold trABC
      simp [eq]
    obtain ⟨D,md,d⟩ := sl.lift e fit v vl B van
    have hz := si.force sj sk ind e fit z zi zj zk ki md
    rwa [d k (Finset.mem_erase.mpr ⟨kl,sk.1⟩),vk,one_mul] at hz
  obtain ⟨B,n⟩ := (ind.live k).1
  obtain ⟨D,ex,ey⟩ := separate_actions nr nx ny ne lx ly B
  have zero : action x (B+D) = 0 := by
    funext u
    change ev _ _ (col G (B+D) u) = 0
    rw [col_add,map_add]
    exact (add_zero_iff _ _).mpr (congrFun ex.symm u)
  have l := kill i si ki x xi xk _ zero
  rw [map_add,Pi.add_apply,kill j sj kj y yj yk _ ey,add_zero] at l
  exact n l
end

-- WeakLabels
/-! Labels with a simple evaluation account for every repetition. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

abbrev flippedList (a : M →ₗ[F] (I → F)) (G : Space) :=
  (a.domRestrict G).comp (turn G).toLinearMap

def Weak (E : Submodule F (G →ₗ[F] V)) (h : G →ₗ[F] (I → F)) (i : I) : Prop :=
  ∃ u ∈ E, u ≠ 0 ∧ ∀ x, h x i = 0 → u x = 0

def UniqueAt (h : G →ₗ[F] (I → F)) (p : Finset I) (i : I) : Prop :=
  ∀ j ∈ p, Same h i j → j = i

omit [Fintype I] in
theorem height_drop (sub : H ≤ G) (lt : height H < height G)
    {i : I} (ker : ∀ x : G, a x.val i = 0 → x.val ∈ H) :
    Weak (evaluate (rev G)).range (flippedList a G) i := by
  have down : orth (rev G) < orth (rev H) := by
    refine lt_of_le_of_ne (orth_anti (rev_mono sub)) ?_
    intro eq
    have m := dims (rev G)
    rw [eq] at m
    have := dims (rev H)
    unfold height at lt
    omega
  obtain ⟨v,mv,nv⟩ := exists_mem_notMem_of_lt down
  refine ⟨_,⟨v,rfl⟩,fun k => nv (LinearMap.mem_ker.mpr k),fun x e => ?_⟩
  exact mem_orth.mp mv _ (rev_mem (ker (turn G x) e))

theorem Scene.dichotomy (f : Scene a b c p) {i : I} (hi : i ∈ p) :
    let G := part a p
    let h := flippedList a G
    Weak (evaluate (rev G)).range h i ∨ (UniqueAt h p i ∧ Solo b c G p i) := by
  intro G h
  let r := a.domRestrict G
  let l := (LinearMap.proj i).comp r
  let H := l.ker.map G.subtype
  have sub : H ≤ G := G.map_subtype_le _
  obtain ⟨x,nx⟩ := (f.live i).mp hi
  have ne : l ≠ 0 := fun e => nx (DFunLike.congr_fun e x)
  have d : finrank F H = 2 := by
    unfold H
    rw [Submodule.finrank_map_subtype_eq]
    have k := Dual.finrank_ker_add_one_of_ne_zero ne
    change _ + 1 = finrank F (part a p) at k
    rw [f.ad] at k
    omega
  by_cases loss : height H < height G
  · exact .inl (height_drop sub loss (fun z m => ⟨z,m,rfl⟩))
  have ht : height H = 3 := (le_antisymm (height_mono sub) (le_of_not_gt loss)).trans f.imgs
  let q := p.filter (Same r i)
  have mi : i ∈ q := Finset.mem_filter.mpr ⟨hi,fun _ => rfl⟩
  have act : IsSupport (a.domRestrict H) (p \ q) := by
    intro j
    constructor
    · intro m
      obtain ⟨mj,no⟩ := Finset.mem_sdiff.mp m
      have active : Active (view a G p) := fun t => (f.live t).mp t.property
      obtain ⟨z,zi,zj⟩ := separate active (i:=⟨i,hi⟩) (j:=⟨j,mj⟩)
        (fun s => no (Finset.mem_filter.mpr ⟨mj,s⟩))
      exact ⟨⟨z.val,⟨z,zi,rfl⟩⟩,fun k => one_ne_zero (zj.symm.trans k)⟩
    rintro ⟨⟨_,z,m,rfl⟩,nz⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨(f.live j).mpr ⟨z,nz⟩,fun e => ?_⟩
    exact nz (((Finset.mem_filter.mp e).2 z).symm.trans (show r z i = 0 from m))
  have len := f.group_small (Finset.filter_subset _ _) sub d ht act x
    (fun j m => ((Finset.mem_filter.mp m).2 x).symm.trans ((binary_scalar _).resolve_left nx))
  have eq : q = {i} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr mi)
    (by rw [Finset.card_singleton]; exact len)).symm
  right
  constructor
  · intro j m l'
    have mem : j ∈ q := Finset.mem_filter.mpr ⟨m,fun y => l' ((turn G).symm y)⟩
    rwa [eq,Finset.mem_singleton] at mem
  apply f.single hi sub d ht
  rwa [eq,Finset.sdiff_singleton_eq_erase] at act
end

-- WeakBasis
/-! Three simple evaluations separate the tests and give a rank-one basis. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

variable {h : G →ₗ[F] (I → F)} {E : Submodule F (G →ₗ[F] V)}

omit [Fintype I] in
theorem weak_detect (d : finrank F G = 3) (fit : ∀ x : G, onSet p (h x))
    (lo : ∀ x : G, x ≠ 0 → ∀ t, onSet t (h x) → 8 ≤ t.card)
    (choice : ∀ i ∈ p, Weak E h i ∨ UniqueAt h p i) :
    Detects h (p.filter (Weak E h)) := by
  intro x hx
  by_contra nx
  let s := p.filter fun i => h x i ≠ 0
  have big := lo x nx s (by
    intro i m
    by_cases k : i ∈ p
    · exact of_not_not fun n => m (Finset.mem_filter.mpr ⟨k,n⟩)
    exact fit x i k)
  let W := G →ₗ[F] F
  obtain ⟨inst,n⟩ := binary_size W
  let lab (i : s) : W := (LinearMap.proj i.val).comp h
  have inj : Function.Injective lab := by
    intro i j eq
    obtain ⟨mi,hi⟩ := Finset.mem_filter.mp i.property
    have u := (choice i mi).resolve_left fun m => hi (hx _ (Finset.mem_filter.mpr ⟨mi,m⟩))
    exact Subtype.ext (u j (Finset.mem_filter.mp j.property).1
      (fun y => DFunLike.congr_fun eq y)).symm
  have k := Fintype.card_le_of_injective lab inj
  rw [Fintype.card_coe] at k
  have dd : finrank F W = 3 := by unfold W; rw [Module.finrank_linearMap_self,d]
  rw [dd] at n
  obtain ⟨i,e⟩ := ((Fintype.bijective_iff_injective_and_card lab).mpr
    ⟨inj,by rw [Fintype.card_coe]; omega⟩).2 0
  exact (Finset.mem_filter.mp i.property).2 (DFunLike.congr_fun e x)

theorem weak_basis (dim : finrank F E = finrank F G) (det : Detects h (p.filter (Weak E h))) :
    ∃ (J : Type) (_ : Fintype J) (v : Basis J F G) (u : J → V),
      ∀ j, Thin E (v j) (u j) := by
  obtain ⟨s,sub,card,bj⟩ := information h _ det
  let v := Basis.ofEquivFun (LinearEquiv.ofBijective ((readAt s).comp h) bj)
  have unit (i j : s) : h (v i) j = if i = j then 1 else 0 := by
    have r := v.equivFun_self i j
    unfold v at r
    rw [Basis.equivFun_ofEquivFun] at r
    exact r
  have weak (i : s) : Weak E h i := (Finset.mem_filter.mp (sub i.property)).2
  choose g mem ne zero using weak
  have off (i j : s) (d : j ≠ i) : g j (v i) = 0 :=
    zero _ _ (by rw [unit,ite_eq_right (Ne.symm d)])
  have live (i : s) : g i (v i) ≠ 0 := by
    intro z
    apply ne i
    apply v.ext
    intro j
    by_cases e : i = j
    · subst j; exact z
    exact off _ _ e
  have li : LinearIndependent F g := by
    apply Fintype.linearIndependent_iff.mpr
    intro f eq j
    have zz := DFunLike.congr_fun eq (v j)
    rw [LinearMap.sum_apply,Finset.sum_eq_single j] at zz
    · exact (smul_eq_zero.mp (show f j • g j (v j) = 0 from zz)).resolve_right (live j)
    · intro k _ k0
      rw [LinearMap.smul_apply,off j k k0,smul_zero]
    simp
  have cov : Submodule.span F (Set.range g) = E := by
    apply Submodule.eq_of_le_of_finrank_le
    · apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact mem j
    rw [finrank_span_eq_card li,Fintype.card_coe,card,dim]
  have grid : Grid E v g := by
    refine ⟨cov.ge,off,live,fun i z => ?_⟩
    rcases binary_scalar (h z i) with a|a
    · exact .inl (zero _ _ a)
    have eq := zero i (z-v i) (by simp [unit,a])
    exact .inr (sub_eq_zero.mp (by rwa [map_sub] at eq))
  exact ⟨s,inferInstance,v,_,grid.thin⟩

omit [Fintype I] in
theorem weak_no_pair (nr : NoRuling G) {x y : G} {u v : V}
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (tx : Thin (evaluate G).range x u) (ty : Thin (evaluate G).range y v)
    {i : I} (hx : h x i = 1) (hy : h y i = 1) : ¬ Weak (evaluate G).range h i := by
  rintro ⟨e,m,n,z⟩
  have eq : e x = e y := sub_eq_zero.mp (by rw [← map_sub]; apply z; simp [hx,hy])
  have live : e x ≠ 0 := by
    intro l
    apply n
    apply LinearMap.ext
    intro w
    rcases binary_scalar (h w i) with a|a
    · exact z w a
    have q := z (w-x) (by simp [hx,a])
    rwa [map_sub,l,sub_zero] at q
  have ex := (on_line (tx e m)).resolve_left live
  have ey := (on_line (ty e m)).resolve_left (eq ▸ live)
  exact ne (nr.apart.images nx ny tx ((ex.symm.trans (eq.trans ey)).symm ▸ ty))

theorem turn_rank {x : rev G} {v : V} (nx : x ≠ 0)
    (t : Thin (evaluate (rev G)).range x v) : xr (turn G x) ≤ 1 := by
  obtain ⟨_,_,eq⟩ := outer_bits nx t
  have e : (turn G x).val = ruling v (rowBits x) := by
    change transpose4 x.val = _
    rw [eq]
    ext i j
    exact mul_comm _ _
  have le : (ev (evaluate G).range (turn G x)).range ≤ F ∙ rowBits x := by
    rintro _ ⟨⟨_,y,rfl⟩,rfl⟩
    change mv (turn G x).val y ∈ _
    rw [e,mv_simple]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  exact (Submodule.finrank_mono le).trans (by
    obtain ⟨nv,_,_⟩ := outer_bits nx t
    exact (finrank_span_singleton nv).le)
end

-- HitCount
/-! Three heavy words on twenty positions force a triple hit and two distinct double hits. -/
section
variable {I : Type} {X Y Z p : Finset I}

def Fork (X Y Z : Finset I) :=
  ∃ i j k, (i ∉ X ∧ i ∈ Y ∧ i ∈ Z) ∧ (j ∈ X ∧ j ∉ Y ∧ j ∈ Z) ∧
    (k ∈ X ∧ k ∈ Y ∧ k ∈ Z)

theorem fork_of_two (one : (X ∩ Y ∩ Z).card = 1)
    (a : 2 ≤ (Y ∩ Z).card) (b : 2 ≤ (X ∩ Z).card) : Fork X Y Z := by
  obtain ⟨i,mi,ni⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_eq_of_lt one (show 1 < (Y ∩ Z).card from a))
  obtain ⟨j,mj,nj⟩ := Finset.exists_mem_notMem_of_card_lt_card (lt_of_eq_of_lt one (show 1 < (X ∩ Z).card from b))
  obtain ⟨k,mk⟩ := Finset.card_pos.mp (show 0 < (X ∩ Y ∩ Z).card by omega)
  simp only [Finset.mem_inter] at mi ni mj nj mk
  exact ⟨i,j,k,⟨fun h => ni ⟨⟨h,mi.1⟩,mi.2⟩,mi⟩,
    ⟨mj.1,fun h => nj ⟨⟨mj.1,h⟩,mj.2⟩,mj.2⟩,mk.1.1,mk.1.2,mk.2⟩

theorem fork_count (xs : X ⊆ p) (ys : Y ⊆ p) (zs : Z ⊆ p) (sz : p.card = 20)
    (x : 8 ≤ X.card) (y : 8 ≤ Y.card) (z : 8 ≤ Z.card)
    (xy : (X ∩ Y).card ≤ 2) (xz : (X ∩ Z).card ≤ 2) (yz : (Y ∩ Z).card ≤ 2)
    (nice : (X ∩ Y ∩ Z).card ≤ 1)
    (miss : (X ∩ Y ∩ Z).card = 0 → (X ∩ Y).card ≤ 1 ∧ (X ∩ Z).card ≤ 1 ∧
      (Y ∩ Z).card ≤ 1) : Fork X Y Z ∨ Fork X Z Y ∨ Fork Y Z X := by
  have u := Finset.card_le_card (Finset.union_subset (Finset.union_subset xs ys) zs)
  have v := Finset.card_union_add_card_inter X Y
  have w := Finset.card_union_add_card_inter (X ∪ Y) Z
  have e := Finset.card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have eq : X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by
    ext; simp only [Finset.mem_inter]; tauto
  rw [eq,← Finset.union_inter_distrib_right] at e
  have one : (X ∩ Y ∩ Z).card = 1 := by
    by_contra! no
    obtain ⟨_,_,_⟩ := miss (by omega)
    omega
  by_cases a : 2 ≤ (Y ∩ Z).card
  · by_cases b : 2 ≤ (X ∩ Z).card
    · exact .inl (fork_of_two one a b)
    right; left
    apply fork_of_two
    · rwa [Finset.inter_right_comm]
    · rwa [Finset.inter_comm]
    omega
  right; right
  apply fork_of_two
  · rwa [Finset.inter_comm _ X,← Finset.inter_assoc]
  · rw [Finset.inter_comm]; omega
  rw [Finset.inter_comm]; omega
end

-- HitPair
/-! Evaluation at three basis tests distinguishes all labels. Any mixed hit is isolated. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

variable {h : G →ₗ[F] (I → F)} {x y z : G}

def MixedUnique (h : G →ₗ[F] (I → F)) (p : Finset I) (x y : G) :=
  ∀ i ∈ p, h x i = 1 → h y i = 1 → UniqueAt h p i

def Identify (h : G →ₗ[F] (I → F)) (x y z : G) :=
  ∀ i j, h x i = h x j → h y i = h y j → h z i = h z j → Same h i j

omit [Fintype I] in
theorem pair_cap (m : MixedUnique h p x y) (ids : Identify h x y z) :
    let A := ones h p x ∩ ones h p y
    let T := A ∩ ones h p z
    A.card ≤ 2 ∧ T.card ≤ 1 ∧ (T.card = 0 → A.card ≤ 1) := by
  intro A T
  have same (i j : I) (mi : i ∈ A) (mj : j ∈ A) (e : h z i = h z j) : j = i := by
    simp only [A,ones,Finset.mem_inter,Finset.mem_filter] at mi mj
    exact m i mi.1.1 mi.1.2 mi.2.2 j mj.1.1 (ids i j (mi.1.2.trans mj.1.2.symm)
      (mi.2.2.trans mj.2.2.symm) e)
  have inj : Function.Injective (fun i : A => h z i) :=
    fun i j e => Subtype.ext (same _ _ i.property j.property e).symm
  have bd := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_coe,ZMod.card] at bd
  refine ⟨bd,Finset.card_le_one.mpr ?_,fun k => Finset.card_le_one.mpr ?_⟩
  · intro i mi j mj
    obtain ⟨iA,xi⟩ := Finset.mem_inter.mp mi
    obtain ⟨jA,xj⟩ := Finset.mem_inter.mp mj
    exact same j i jA iA ((Finset.mem_filter.mp xj).2.trans (Finset.mem_filter.mp xi).2.symm)
  intro i mi j mj
  have zero (l) (ml : l ∈ A) : h z l = 0 := by
    apply (binary_scalar _).resolve_right
    intro e
    have mem : l ∈ T := Finset.mem_inter.mpr ⟨ml,Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp ml).1).1,e⟩⟩
    rw [Finset.card_eq_zero.mp k] at mem
    exact Finset.notMem_empty _ mem
  exact same j i mj mi ((zero _ mj).trans (zero _ mi).symm)

omit [Fintype I] in
theorem mixed_fork (ids : Identify h x y z)
    (xy : MixedUnique h p x y) (xz : MixedUnique h p x z) (yz : MixedUnique h p y z)
    (sz : p.card = 20) (wx : 8 ≤ (ones h p x).card) (wy : 8 ≤ (ones h p y).card)
    (wz : 8 ≤ (ones h p z).card) :
    let X := ones h p x
    let Y := ones h p y
    let Z := ones h p z
    Fork X Y Z ∨ Fork X Z Y ∨ Fork Y Z X := by
  intro X Y Z
  obtain ⟨a,b,c⟩ := pair_cap xy ids
  obtain ⟨d,_,e⟩ := pair_cap xz (z:=y) (fun i j l n u => ids i j l u n)
  obtain ⟨f,_,g⟩ := pair_cap yz (z:=x) (fun i j l n u => ids i j u l n)
  refine fork_count (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) sz wx wy wz a d f b (fun no => ⟨c no,e ?_,g ?_⟩)
  · rwa [Finset.inter_right_comm]
  rwa [Finset.inter_comm _ (ones h p x),← Finset.inter_assoc]

theorem isolated_fork {x y z : G} (ind : IndependentPairs b c)
    (e : Exact a b c) (fit : Fits a G p) (nr : NoRuling G)
    (ne : x ≠ y) (lx : xr x ≤ 1) (ly : xr y ≤ 1)
    (iso : ∀ i ∈ p, ((a x.val i = 1 ∧ a z.val i = 1) ∨
      (a y.val i = 1 ∧ a z.val i = 1)) → Solo b c G p i)
    (fork : Fork (ones (a.domRestrict G) p x) (ones (a.domRestrict G) p y)
      (ones (a.domRestrict G) p z)) : False := by
  obtain ⟨i,j,k,mi,mj,mk⟩ := fork
  have mem (l : I) (v : G) : l ∈ ones (a.domRestrict G) p v ↔ l ∈ p ∧ a v.val l = 1 :=
    Finset.mem_filter
  simp only [mem] at mi mj mk
  have xi := (binary_scalar (a x.val i)).resolve_right fun h => mi.1 ⟨mi.2.1.1,h⟩
  have yj := (binary_scalar (a y.val j)).resolve_right fun h => mj.2.1 ⟨mj.1.1,h⟩
  have si := iso i mi.2.1.1 (.inr ⟨mi.2.1.2,mi.2.2.2⟩)
  have sj := iso j mj.1.1 (.inl ⟨mj.1.2,mj.2.2.2⟩)
  have sk := iso k mk.1.1 (.inl ⟨mk.1.2,mk.2.2.2⟩)
  apply si.clash sj sk ind e fit nr (x:=x) (y:=y) (z:=y+z)
    xi mk.1.2 yj mk.2.1.2 _ _ _ ne lx ly
  · simp [mi.2.1.2,mi.2.2.2,twice]
  · simp [yj,mj.2.2.2]
  simp [mk.2.1.2,mk.2.2.2,twice]
end

-- TwentySupport
/-! Closing the twenty-position configuration on the actual support, before any pivots. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

theorem Scene.impossible (f : Scene a b c p) (min8 : MinimumEight a)
    (ind : IndependentPairs b c) : False := by
  let G := part a p
  let h := flippedList a G
  let E := (evaluate (rev G)).range
  have fit : Fits a G p := inside_fit _ _
  have supp (x : rev G) : onSet p (h x) := fit _ (turn G x).property
  have lo (x : rev G) (nx : x ≠ 0) (t : Finset I) (hit : onSet t (h x)) : 8 ≤ t.card :=
    min8 _ (fun k => nx ((turn G).injective (Subtype.ext k))) t hit
  have d : finrank F (rev G) = 3 := (dim_rev _).trans f.ad
  have det := weak_detect (E:=E) d supp lo (fun i m => (f.dichotomy m).imp_right And.left)
  have dim : finrank F E = finrank F (rev G) := f.imgs.trans d.symm
  obtain ⟨J,inst,v,u,thin⟩ := weak_basis dim det
  have count : (Finset.univ : Finset J).card = 3 := by
    rw [Finset.card_univ,← finrank_eq_card_basis v,d]
  obtain ⟨r,s,t,rs,rt,st,all⟩ := Finset.card_eq_three.mp count
  have ids : Identify h (v r) (v s) (v t) := by
    intro i j l m n
    have eq : (LinearMap.proj i).comp h = (LinearMap.proj j).comp h := by
      apply v.ext
      intro k
      have mk : k ∈ ({r,s,t} : Finset J) := all ▸ Finset.mem_univ k
      simp only [Finset.mem_insert,Finset.mem_singleton] at mk
      rcases mk with rfl|rfl|rfl
      · exact l
      · exact m
      exact n
    exact DFunLike.congr_fun eq
  have pair (j k : J) (ne : j ≠ k) (i) (m : i ∈ p) (hj : h (v j) i = 1)
      (hk : h (v k) i = 1) : UniqueAt h p i ∧ Solo b c G p i :=
    (f.dichotomy m).resolve_left (weak_no_pair f.clean.reverse (v.ne_zero j) (v.ne_zero k)
      (fun e => ne (v.injective e)) (thin j) (thin k) hj hk)
  have unique (j k) (ne : j ≠ k) : MixedUnique h p (v j) (v k) :=
    fun i m hj hk => (pair j k ne i m hj hk).1
  have high (j) : 8 ≤ (ones h p (v j)).card := by
    apply lo _ (v.ne_zero j)
    intro i n
    by_cases m : i ∈ p
    · exact (binary_scalar _).resolve_right fun e => n (Finset.mem_filter.mpr ⟨m,e⟩)
    exact supp _ _ m
  have stop (j k l : J) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
      (fork : Fork (ones h p (v j)) (ones h p (v k)) (ones h p (v l))) : False := by
    refine isolated_fork ind f.eqn fit f.clean (x:=turn G (v j)) (y:=turn G (v k))
      (z:=turn G (v l)) (fun e => jk (v.injective ((turn G).injective e)))
      (turn_rank (v.ne_zero j) (thin j)) (turn_rank (v.ne_zero k) (thin k)) ?_ fork
    rintro i m (⟨hj,hl⟩|⟨hk,hl⟩)
    · exact (pair _ _ jl i m hj hl).2
    exact (pair _ _ kl i m hk hl).2
  rcases mixed_fork ids (unique r s rs) (unique r t rt) (unique s t st) f.sz
    (high r) (high s) (high t) with l|l|l
  · exact stop r s t rs rt st l
  · exact stop r t s rt rs st.symm l
  exact stop s t r st rs.symm rt.symm l
end

-- ToTwentyTwo
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t : Finset I}

theorem twenty_one_false (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    {u : V} (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 21)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (min8 : MinimumEight a) (ind : IndependentPairs b c) : False := by
  let p := Finset.univ.filter fun i => ∃ x : away a s, a x.val i ≠ 0
  have act : IsSupport (a.domRestrict (away a s)) p := fun i => by simp [p]
  have r := residual21 e n pa pb pc hu dp cs loc act min8 ind
  have st := (collect e n pa pb pc hu dp cs loc).1
  have fit : Fits b ((ruling u).domRestrict P).range s := by
    rintro _ ⟨y,rfl⟩ i m
    exact of_not_not fun h => m ((loc i).mpr ⟨y,h⟩)
  have na := (no_opposite e n pa pb pc cs ⟨u,P,hu,dp,.inl rfl⟩ fit).1
  have le : p ⊆ sᶜ := by
    intro i m
    obtain ⟨x,nx⟩ := (act i).mp m
    exact Finset.mem_compl.mpr fun k => nx (away_iff.mp x.property i k)
  have sr : s ⊆ pᶜ := fun i m => Finset.mem_compl.mpr fun l => Finset.mem_compl.mp (le l) m
  have eq : part a p = away a s := le_antisymm (off_le a sr)
    (in_short (fun x h => on_actual act ⟨x,h⟩))
  have br : IsSupport (b.domRestrict (away b p)) pᶜ := by
    intro i
    constructor
    · intro m
      by_contra! no
      by_cases k : i ∈ s
      · obtain ⟨y,l⟩ := (loc i).mp k
        have h : ruling u y.val ∈ away b p := in_away (s:=p) (a:=b)
          (H:=((ruling u).domRestrict P).range)
          (fun x t j q => fit _ t j fun z => q (sr z)) ⟨y,rfl⟩
        exact l (no ⟨_,h⟩)
      have only := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨m,k⟩)) (by rw [r.one,Finset.card_singleton])
      have inc : away b p ≤ part b s := by
        apply in_short
        intro x hx j nj
        by_cases t : j ∈ p
        · exact away_iff.mp hx j t
        have l : j ∈ pᶜ \ s := Finset.mem_sdiff.mpr ⟨Finset.mem_compl.mpr t,nj⟩
        rw [← only,Finset.mem_singleton] at l
        subst j
        exact no ⟨_,hx⟩
      have := Submodule.finrank_mono inc
      rw [r.bdim,st.plane] at this
      omega
    rintro ⟨x,l⟩
    exact Finset.mem_compl.mpr fun h => l (away_iff.mp x.property _ h)
  have base : Frame a b c p :=
    ⟨e,r.size,r.off,by rw [eq,r.dim],by rwa [eq],r.bdim,br,r.brows,r.cd,
      st.avoid.sub (off_le c sr)⟩
  have scene : Scene a b c p := ⟨base,pa,pb,pc,n,by rw [eq,r.rows],by rw [eq,r.images],
    by rwa [eq],r.cdim⟩
  exact scene.impossible min8 ind

theorem improve_row (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (min8 : MinimumEight a) (ind : IndependentPairs b c)
    {u : V} (hu : u ≠ 0) : Lower (b.comp (ruling u)) 2 22 := by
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
  exact twenty_one_false e n pa pb pc hu dp (s:=t) (by omega) loc min8 ind

omit [Fintype I] in
theorem MinimumEight.flip (h : MinimumEight a) : MinimumEight (a.comp transpose4) := by
  intro x hx
  exact h _ (fun m => hx (congrArg transpose4 m))

theorem IndependentPairs.flip (h : IndependentPairs a b) :
    IndependentPairs (b.comp transpose4) (a.comp transpose4) := by
  intro v eq
  apply h
  intro x y
  exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _) (eq (transpose4 y) (transpose4 x))

def Plane22 (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ v, v ≠ 0 → Lower (a.comp (ruling v)) 2 22 ∧ Lower (a.comp (imageRuling v)) 2 22

theorem improve_both (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (ma : MinimumEight a) (mc : MinimumEight c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) : Plane22 b := by
  intro v nv
  refine ⟨improve_row e n pa pb pc ma ib nv,?_⟩
  rw [← flip_row]
  exact improve_row e.reverse n pc.flip pb.flip pa.flip mc.flip ia.flip nv

theorem Plane22.triples26 (h : Plane22 a) (v : V) (nv : v ≠ 0) :
    Lower (a.comp (ruling v)) 3 26 ∧ Lower (a.comp (imageRuling v)) 3 26 := by
  have step : ∀ m : ℕ, 22 ≤ m → m ≤ (2^(2+1)-1)*(m-22) → 26 ≤ m := by
    intro m lo lim
    change m ≤ 7 * (m-22) at lim
    omega
  exact ⟨next_lower (h v nv).1 step, next_lower (h v nv).2 step⟩
end

end Audit43.Binary.TwentyOne
end
