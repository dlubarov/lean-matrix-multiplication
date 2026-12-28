import BinaryMM.C27ShortBlocks

/-!
# 28. Short planes in each orientation
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.ShortPlane
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth

-- ShortPlaneFive
/-! A five-space on at most twenty-four positions needs a four-dimensional opposite neighbour. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem three_off (e : Exact a b c) (f : Fits b H S)
    (thin : width H ≤ 1) (d : 3 ≤ finrank F H) :
    24 ≤ S.card + finrank F (away c S) := by
  obtain ⟨u,nu,P,p,le⟩ := row_rep H thin (by omega)
  let r := (b.comp (ruling u)).domRestrict P
  let T := univ.filter fun i => ∃ x : P, r x i ≠ 0
  have t : IsSupport r T := fun i => by simp [T]
  have sub : T ⊆ S := by
    intro i m
    obtain ⟨x,h⟩ := (t i).mp m
    exact of_not_not fun n => h (f _ (le x) i n)
  have h := ruling_neighbours e nu (P:=P) (by omega) t
  have := h.small_dim
  have := (h.shorten sub).2
  omega

theorem five_requires_four (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (s : IsSupport (a.domRestrict H) T) (d : 5 ≤ finrank F H)
    (w0 : width (part a T) ≤ 2) (short : T.card ≤ 24) :
    4 ≤ finrank F (away b T) := by
  have f : Fits a H T := fun x hx => on_actual s ⟨x,hx⟩
  have w := (width_mono (in_short f)).trans w0
  have pa := (block_table e n).1
  have lo := (pa _ T f (.inl w)).fifth d
  have hw := (rectangle H).trans (Nat.mul_le_mul_right _ (Eighteen.area H).1)
  have ht := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area H).2)
  have hd := (rectangle H).trans (Nat.mul_le_mul_right _ w)
  have wc := (neighbour_caps e f).2
  obtain ⟨k,price,r⟩ := flipped_rate (H:=H) (by omega) (by omega) (by omega)
  have pay := actual_cost e price s
  have kv := r.2.2.2.2.2.2.2.1 d
  have k4 := r.2.2.2.2.2.2.2.2.1 d
  have four := ((WideGrowth.rules e.cycle n).thin (off_fit c T) (.inl (by omega))).2.2
  rw [card_compl] at four
  have ct := card_le_univ T
  by_cases h : 4 ≤ height H
  · have := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have bound := three_off e.cycle (off_fit c T) (by omega)
  rw [card_compl] at bound
  have := (pa _ T (inside_fit a T) (.inl w0)).sixth
  omega
end

-- ShortPlaneWords
/-! A large residual support cannot be missed by two independent messages. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem lower_project (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) {L : Space} (inc : L ≤ intoP P) :
    Lower (project b L Sᶜ).range.subtype 1 (Sᶜ.card - 24) := by
  intro U d W f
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
    have v : onSet W x.val := f ⟨x,hx⟩
    rw [← hy] at v
    exact of_not_not fun q => nz (v z q)
  obtain ⟨pa,_,pc⟩ := block_table e n
  have := j.distance (j.residual_of e n hu s h.orthogonal dp ne h.budget pa pc)
  have := (card_le_card sub).trans card_image_le
  omega

theorem few_missed (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 28 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (ts : T ⊆ Sᶜ) (lo : 23 ≤ T.card)
    (inc : away b T ≤ intoP P) : finrank F (away b T) ≤ 3 := by
  have dim := project_balance b (away b T) Sᶜ
  have ker := zero_messages_of e hu s zh
  have sub : away b T ⊓ away b Sᶜ ≤ intoP P ⊓ part b S := inf_le_inf inc le_rfl
  have small := Submodule.finrank_mono sub
  rw [ker,LinearMap.finrank_range_of_inj (ruling_inj hu P),dp] at small
  let L := (project b (away b T) Sᶜ).range
  by_contra! bad
  have big : 2 ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L big
  have low : Lower L.subtype 2 (Sᶜ.card - 22) :=
    next_lower (lower_project e n hu dp s h inc) (by
      intro m l t
      change m ≤ 3 * (m - (Sᶜ.card - 24)) at t
      omega)
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ T
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : Sᶜ.card - 22 ≤ W.card := by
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
end

-- ShortPlaneCap
/-! The two complementary counts force the residual interval down to 22 positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem into_original (e : Exact a b c) (dp : finrank F P = 2)
    (h : Along a c u P S) (ts : T ⊆ Sᶜ) (wide : 2 ≤ width (part a T)) :
    away b T ≤ intoP P := by
  have i := part_le a ts
  change part a T ≤ away a (Sᶜ)ᶜ at i
  rw [compl_compl] at i
  have z : P = orth (part a T) :=
    Submodule.eq_of_le_of_finrank_le (h.orthogonal.trans (orth_anti (show part a T ≤ away a S from i)))
      (show finrank F (orth (part a T)) ≤ finrank F P by have := dims (part a T); omega)
  rw [z]
  exact packed_off e (inside_fit a T)

theorem op_limit (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 28 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (ts : T ⊆ Sᶜ) (lo : 23 ≤ T.card) (hi : T.card ≤ 24)
    (d : 4 ≤ finrank F (part a T)) (k : 2 ≤ height (part c T)) :
    finrank F (away b T) ≤ 3 := by
  have w : 2 ≤ width (part a T) := by
    by_contra! sm
    have big := Weak.full_off e.cycle.cycle (H:=part a T) (inside_fit a T) (by omega) d
    have bd := (neighbour_caps e.cycle.cycle (H:=part c T) (inside_fit c T)).2
    have q := ((block_table e n).2.1 _ _ (off_fit b T) (.inl (by omega))).fifth
    have q4 := ((block_table e n).2.1 _ _ (off_fit b T) (.inl (by omega))).fourth
    rw [card_compl] at q q4
    omega
  exact few_missed e n hu dp s h long zh ts lo (into_original e dp h ts w)
end

-- ShortPlaneTurn
/-! The four-dimensional obstruction works for either of the two short spaces. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem turn_away (a : M →ₗ[F] (I → F)) (S : Finset I) :
    away (a.comp transpose4) S = rev (away a S) := by
  apply le_antisymm _ (in_away (fits_flip (off_fit a S)))
  have fit : Fits a (rev (away (a.comp transpose4) S)) Sᶜ := by
    rintro _ ⟨x,hx,rfl⟩
    exact off_fit (a.comp transpose4) S _ hx
  have t := rev_mono (in_away fit)
  rwa [rev_rev] at t

theorem witness (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (d : 5 ≤ finrank F (part a T)) (w : width (part a T) ≤ 2) (short : T.card ≤ 24) :
    ∃ R ⊆ T, 23 ≤ R.card ∧ 5 ≤ finrank F (part a R) ∧ 4 ≤ finrank F (away b R) := by
  obtain ⟨R,l,r⟩ := trim (show Fits a (part a T) T from inside_fit a T)
  have lo := ((block_table e n).1 _ R (show Fits a (part a T) R from
    fun x hx => on_actual l ⟨x,hx⟩) (.inl w)).fifth d
  exact ⟨R,r,lo,d.trans (Submodule.finrank_mono (in_short (show Fits a (part a T) R from
      fun x hx => on_actual l ⟨x,hx⟩))),five_requires_four e n l d ((width_mono (part_le a r)).trans w)
      ((card_le_card r).trans short)⟩

theorem reverse_witness (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (d : 5 ≤ finrank F (part c T)) (w : height (part c T) ≤ 2) (short : T.card ≤ 24) :
    ∃ R ⊆ T, 23 ≤ R.card ∧ 5 ≤ finrank F (part c R) ∧ 4 ≤ finrank F (away b R) := by
  have t : part (c.comp transpose4) T = rev (part c T) := turn_away c Tᶜ
  obtain ⟨R,l,r,f,p⟩ := witness e.reverse n (T:=T)
    (by rw [t,dim_rev]; exact d) (by rw [t]; exact w) short
  rw [turn_away,dim_rev] at p
  rw [part,turn_away,dim_rev] at f
  exact ⟨R,l,r,f,p⟩
end

-- ShortPlaneLimit
/-! Two large shortenings on one side of a ruling plane are incompatible. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem excluded (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 28 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (ts : T ⊆ Sᶜ) (wa : width (part a T) ≤ 2) (hc : height (part c T) ≤ 2)
    (short : T.card ≤ 24) (cost : T.card ≤ 14 + finrank F (part a T) + finrank F (part c T)) :
    T.card ≤ 22 := by
  by_contra! high
  obtain ⟨pa,_,pc⟩ := block_table e n
  have da := (pa _ _ (show Fits a (part a T) T from inside_fit a T) (.inl wa)).sixth
  have dc := (pc _ _ (show Fits c (part c T) T from inside_fit c T) (.inr hc)).sixth
  obtain ⟨R,r,lo,gain,big⟩ : ∃ R ⊆ T, 23 ≤ R.card ∧
      (5 ≤ finrank F (part a R) ∨ 5 ≤ finrank F (part c R)) ∧ 4 ≤ finrank F (away b R) := by
    by_cases d : 5 ≤ finrank F (part a T)
    · obtain ⟨R,r,z,g,v⟩ := witness e n d wa short
      exact ⟨R,r,z,.inl g,v⟩
    obtain ⟨R,r,z,g,v⟩ := reverse_witness e n (by omega) hc short
    exact ⟨R,r,z,.inr g,v⟩
  have l := grow_in a r
  have m := grow_in c r
  have size := card_le_card r
  by_cases y : 2 ≤ height (part c R)
  · have := op_limit e n hu dp s h long zh (r.trans ts) lo (by omega) (by omega) y
    omega
  have bc := (rectangle (part c R)).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  have ba := (rectangle (part a R)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have i := into_original e dp h (r.trans ts) (by omega)
  have := few_missed e n hu dp s h long zh (r.trans ts) lo i
  omega

theorem remaining (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 28 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (j : Joint b P S J) (ne : J.Nonempty) : (S ∪ J)ᶜ.card ≤ 22 := by
  obtain ⟨wa,hc,l,m⟩ := j.losses_of e hu s h.orthogonal dp ne
  obtain ⟨pa,_,pc⟩ := block_table e n
  have sh := (j.residual_of e n hu s h.orthogonal dp ne h.budget pa pc).max
  refine excluded e n hu dp s h long zh (T:=(S ∪ J)ᶜ)
    (compl_subset_compl.mpr subset_union_left) ?_ ?_ sh ?_
  · rwa [part,compl_compl]
  · rwa [part,compl_compl]
  rw [part,part,compl_compl,card_compl,card_union_of_disjoint j.disjoint]
  have := h.budget
  omega
end

end Audit43.Binary.Eight.Early.ShortPlane
end

noncomputable section
namespace Audit43.Binary.Eight.Early.BroadGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

-- BroadFrame
/-! In codimension zero or one we can prescribe two full rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

private theorem find_row {Z : Space} {m : ℕ} (w : width Z ≤ m+2)
    (d : (m+2)*3 ≤ finrank F Z) (ht : height Z = 4) :
    ∃ u, u ∉ orth Z ∧ 4 + finrank F (slice Z u) = finrank F Z := by
  obtain ⟨u,hu⟩ : ∃ u, 3 < finrank F (evaluate Z u).range := by
    by_contra! no
    have := eval_rigid Z m 3 w no d (by decide)
    omega
  have e := slice_rank Z u
  have b := image_bound Z u
  refine ⟨u,?_,by omega⟩
  intro z
  have sub : Z ≤ slice Z u := fun x hx => mem_slice.mpr ⟨hx,mem_orth.mp z x hx⟩
  have := Submodule.finrank_mono sub
  omega

theorem frame (d : 11 ≤ finrank F H) (ht : height H = 3) (wh : width H = 4) :
    ∃ p : Frame H, p.Free := by
  let J := rev H
  have h : height J = 4 := by rw [height,show J = rev H from rfl,rev_rev,wh]
  have w : width J = 3 := ht
  have dj : 11 ≤ finrank F J := d.trans_eq (dim_rev H).symm
  obtain ⟨f,hf,df⟩ := find_row (m:=1) w.le (by omega) h
  let L := slice J f
  have wl : width L < width J := slice_width hf
  have dl : 7 ≤ finrank F L := by unfold L; omega
  have hl : height L = 4 := by
    have q := (rectangle L).trans (Nat.mul_le_mul_right _ (show width L ≤ 2 by omega))
    have s := (Eighteen.area L).2
    omega
  obtain ⟨g,hg,dg⟩ := find_row (m:=0) (by omega) (by omega) hl
  let N := slice L g
  have wn : width N < width L := slice_width hg
  obtain ⟨l,hn⟩ := active (H:=N) (by unfold N; omega)
  have z : slice N l = ⊥ := by
    have := slice_width hn
    have cap := rectangle (slice N l)
    rw [show width (slice N l) = 0 by omega,zero_mul] at cap
    exact Submodule.finrank_eq_zero.mp (le_antisymm cap (Nat.zero_le _))
  refine ⟨⟨f,g,l,?_⟩,?_⟩
  · intro x p q t
    rw [← flip_eval] at p q t
    have m : ((turn H).symm x).val ∈ slice N l :=
      mem_slice.mpr ⟨mem_slice.mpr ⟨mem_slice.mpr ⟨((turn H).symm x).property,p⟩,q⟩,t⟩
    rw [z] at m
    apply (turn H).symm.injective
    rw [map_zero]
    exact Subtype.ext m
  have sur (K : Space) (u : V) (eq : 4 + finrank F (slice K u) = finrank F K) :
      Function.Surjective (evaluate K u) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have k := slice_rank K u
    rw [vdim]
    omega
  intro x _ y _
  obtain ⟨u,hu⟩ := sur J f df x
  obtain ⟨v,hv⟩ := sur L g dg (y - evaluate J g u)
  let v' : J := ⟨v.val, slice_le J f v.property⟩
  have vf : evaluate J f v' = 0 := (mem_slice.mp v.property).2
  have vg : evaluate J g v' = _ := hv
  refine ⟨turn H (v'+u),?_⟩
  change rowAction f _ = _ ∧ rowAction g _ = _
  rw [← flip_eval,← flip_eval,LinearEquiv.symm_apply_apply]
  change evaluate J f (v'+u) = x ∧ evaluate J g (v'+u) = y
  rw [map_add,map_add,vf,hu,vg,zero_add,sub_add_cancel]
  exact ⟨rfl,rfl⟩
end

-- BroadRows
/-! Three binary rows still detect the entire input after extension. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

private theorem linear_read (rep : Formula H h a b) (z : I → R) (m : z ∈ E R h) :
    ∀ r : R →ₗ[F] F, ∃ x : H, h x = r ∘ z ∧
      ∀ v, rowAction v x.val = r ∘ (probe R a b v z) := by
  induction m using Submodule.span_induction with
  | mem z mz =>
    obtain ⟨_,⟨y,rfl⟩,rfl⟩ := mz
    intro r
    have bit (x : F) : r 1 * x = r (algebraMap F R x) := by
      have c : ∀ x : F, x = 0 ∨ x = 1 := by decide
      rcases c x with e|e <;> simp [e]
    refine ⟨r 1 • y,?_,fun v => ?_⟩
    · rw [map_smul]
      exact funext (fun i => bit _)
    change _ = r ∘ (probe R a b v (embed R (h y)))
    rw [Submodule.coe_smul_of_tower,map_smul,probe_binary rep]
    exact funext (fun i => bit _)
  | zero =>
    intro r
    refine ⟨0,?_,?_⟩
    · ext; simp
    intro v; ext; simp
  | add x y _ _ p q =>
    intro r
    obtain ⟨u,hu,ru⟩ := p r
    obtain ⟨v,hv,rv⟩ := q r
    refine ⟨u+v,?_,fun f => ?_⟩
    · rw [map_add,hu,hv]
      ext; simp
    rw [Submodule.coe_add,map_add,ru,rv,map_add]
    ext; simp
  | smul c x _ p =>
    intro r
    obtain ⟨u,hu,ru⟩ := p (r.comp (LinearMap.mulLeft F c))
    refine ⟨u,hu,fun f => ?_⟩
    rw [ru,map_smul]
    rfl

theorem detect (rep : Formula H h a b) (p : Frame H) (x : E R h)
    (hf : row R rep p.f x = 0) (hg : row R rep p.g x = 0) (hl : row R rep p.l x = 0) :
    x = 0 := by
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (Submodule.coe_eq_zero.not.mpr ne)
  obtain ⟨r,hr⟩ := Projective.exists_dual_eq_one F (show x.val i ≠ 0 from hi)
  obtain ⟨y,hy,read⟩ := linear_read rep x.val x.property r
  have van (f : V) (vf : row R rep f x = 0) : rowAction f y.val = 0 := by
    have v0 : probe R a b f x.val = 0 := congrArg Subtype.val vf
    rw [read,v0]
    ext; simp
  have z := p.detect y (van _ hf) (van _ hg) (van _ hl)
  have t := congrFun hy i
  simp [z,hr] at t

omit [Fintype I] in
theorem square_mem (D : Submodule F (I → F)) (z : I → R) (m : z ∈ extend R D) :
    z ^ 2 ∈ extend R D := by
  induction m using Submodule.span_induction with
  | mem z mz =>
    obtain ⟨y,my,rfl⟩ := mz
    exact Submodule.subset_span ⟨y,my,funext (fun i => (embedded_square _).symm)⟩
  | zero => rw [zero_pow (by decide : 2 ≠ 0)]; exact Submodule.zero_mem _
  | add x y _ _ p q =>
    have e : (x+y)^2 = x^2 + y^2 := by
      ext i; simp [add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2]
    rw [e]
    exact Submodule.add_mem _ p q
  | smul c x _ p =>
    have e : (c • x)^2 = (c^2) • x^2 := by ext i; simp [mul_pow]
    rw [e]
    exact Submodule.smul_mem _ _ p

def squared (x : E R h) : E R h := ⟨x.val^2,square_mem _ _ x.property⟩

theorem row_sq (rep : Formula H h a b) (x : E R h) (f : V) :
    (row R rep f (squared x)).val = (row R rep f x).val^2 := by
  ext j
  change traceMap R a (col R b f 0 * x.val^2) (test j 0) =
    (traceMap R a (col R b f 0 * x.val) (test j 0))^2
  rw [mul_comm,mul_comm (col R b f 0)]
  apply square_trace
end

-- BroadRoot
/-! Taking square roots of a subspace does not increase dimension, even over
a nonperfect field. Restrict to an information set of the original space. -/
section
variable {I : Type}

def roots (Z : Submodule R (I → R)) : Submodule R (I → R) where
  carrier := {x | x^2 ∈ Z}
  zero_mem' := by change (0 : I → R)^2 ∈ Z; rw [zero_pow (by decide : 2 ≠ 0)]; exact Z.zero_mem
  add_mem' := by
    intro x y hx hy
    have e : (x+y)^2 = x^2 + y^2 := by
      ext i; simp [add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2]
    change (x+y)^2 ∈ Z
    rw [e]
    exact Z.add_mem hx hy
  smul_mem' := by
    intro c x hx
    have e : (c • x)^2 = (c^2) • x^2 := by ext i; simp [mul_pow]
    change (c • x)^2 ∈ Z
    rw [e]
    exact Z.smul_mem _ hx

theorem root_dim [Fintype I] (Z : Submodule R (I → R)) :
    finrank R (roots Z) ≤ finrank R Z := by
  obtain ⟨s,-,cs,h⟩ := information Z.subtype _ (all_detect Z.injective_subtype)
  have inj : Function.Injective ((readAt s).comp (roots Z).subtype) := by
    intro x y e
    have p (i : s) : x.val i = y.val i := congrFun e i
    have z : (⟨x.val^2,x.property⟩ : Z) = ⟨y.val^2,y.property⟩ := by
      apply h.1
      ext i
      change (x.val i)^2 = (y.val i)^2
      rw [p]
    exact Subtype.ext (funext fun i => sq_inj (congrFun (congrArg Subtype.val z) i))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  rwa [finrank_pi,Fintype.card_coe,cs] at d
end

-- BroadParameter
/-! A one-parameter row orthogonal to both (r²,r,1) and (r⁴,r²,1). -/
section
abbrev v (r : R) := r + r^2
abbrev w (r : R) := r * r^2

theorem dv {r : R} (dr : diff r = 1) : diff (v r) = 1 := by
  rw [v,diff_add,dr,diff_sq,add_zero]

theorem dw {r : R} (dr : diff r = 1) : diff (w r) = r^2 := by
  rw [w,diff_mul,dr,diff_sq,one_mul,mul_zero,add_zero]

theorem v_ne {r : R} (dr : diff r = 1) : v r ≠ 0 := by
  intro z
  have h := dv dr
  rw [z,diff_zero] at h
  exact zero_ne_one h

theorem v_sq_ne {r : R} (dr : diff r = 1) : (v r)^2 - v r ≠ 0 := by
  intro z
  have h := congrArg diff (sub_eq_zero.mp z)
  rw [diff_sq,dv dr] at h
  exact zero_ne_one h

theorem bits {r : R} (dr : diff r = 1) : Bits (v r) (w r) := by
  intro x y z e
  have p := congrArg diff e
  rw [diff_add,diff_add,diff_mul,diff_mul,diff_bit,diff_bit,diff_bit,dv dr,dw dr,
    diff_zero,mul_zero,mul_zero,add_zero,add_zero,one_mul,zero_add] at p
  have yz : y = 0 ∧ z = 0 := by
    have n0 : r^2 ≠ 0 := by
      intro h
      have hr := eq_zero_of_pow_eq_zero h
      rw [hr,diff_zero] at dr
      exact zero_ne_one dr
    have n1 : r^2 ≠ 1 := by
      intro h
      have hr := sq_inj (show r^2 = (1:R)^2 by rw [one_pow,h])
      rw [hr,show diff 1 = 0 by simpa using diff_bit 1] at dr
      exact zero_ne_one dr
    by_contra! bad
    exact two_bits n0 n1 (or_iff_not_imp_left.mpr (fun e => bad (not_not.mp e))) p
  rw [yz.1,yz.2,map_zero,mul_zero,mul_zero,add_zero,add_zero] at e
  exact ⟨(algebraMap F R).injective (e.trans (map_zero _).symm),yz⟩

theorem v_line (r : R) : (r^2)^2 + v r * r^2 = w r := by
  rw [v,add_mul,← sq (r^2),add_left_comm, double,add_zero,w]

theorem v_line_sq (r : R) : (r^2)^2 + (v r)^2 * r^2 = (w r)^2 := by
  rw [v,add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul,zero_mul,add_zero,
    add_mul,← sq (r^2),← add_assoc,double,zero_add,w,mul_pow,mul_comm]

theorem other_line_ne {r : R} (dr : diff r = 1) :
    r^2 + (v r)^2 * r + (w r)^2 ≠ 0 := by
  intro z
  have h := congrArg diff z
  rw [diff_add,diff_add,diff_sq,diff_sq,diff_mul,diff_sq,dr,zero_mul,zero_add,
    zero_add,add_zero,mul_one,diff_zero] at h
  exact v_ne dr (eq_zero_of_pow_eq_zero h)

theorem choose_r {X T : Type} [AddCommGroup X] [Module R X] [AddCommGroup T]
    [Module R T] [FiniteDimensional R T]
    (A B C : X →ₗ[R] T) (sur : Function.Surjective (A.prod B)) :
    ∃ r : R, diff r = 1 ∧
      Function.Surjective ((mix A B C (v r) (w r)).prod (mix A B C ((v r)^2) ((w r)^2))) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  have fin := generic _ ((0 : X →ₗ[R] T).prod C) (C.prod (0 : X →ₗ[R] T)) sur
  have inj : Function.Injective (fun x : R => (t+x^2)^2) :=
    fun _ _ e => sq_inj (add_left_cancel (sq_inj e))
  obtain ⟨q,ok⟩ := (fin.preimage inj.injOn).exists_notMem
  let r := t+q^2
  have dr : diff r = 1 := by
    have one : diff 1 = 0 := by simpa using diff_bit 1
    have dt := diff_tmul 1
    rw [one,mul_zero,add_zero,mul_one] at dt
    rw [show r = t + q^2 from rfl,diff_add,diff_sq,dt,add_zero]
  let P := A + (r^2)^2 • C
  let Q := B + r^2 • C
  have big : Function.Surjective (P.prod Q) := by
    have eq : P.prod Q = A.prod B + r^2 • (0 : X →ₗ[R] T).prod C +
        (r^2)^2 • C.prod (0 : X →ₗ[R] T) := by
      ext <;> simp [P,Q]
    rw [eq]
    exact not_not.mp ok
  have eq (x y : R) (h : (r^2)^2 + x * r^2 = y) : mix A B C x y = P + x • Q := by
    unfold P Q
    rw [← h,mix,add_smul,smul_add,smul_smul]
    abel
  refine ⟨r,dr,?_⟩
  rw [eq _ _ (v_line _),eq _ _ (v_line_sq _)]
  rintro ⟨x,y⟩
  let z := ((v r)^2 - v r)⁻¹ • (y - x)
  obtain ⟨u,hu⟩ := big (x-v r • z,z)
  have p : P u = x-v r • z := congrArg Prod.fst hu
  have q : Q u = z := congrArg Prod.snd hu
  refine ⟨u,Prod.ext (show P u + v r • Q u = x by rw [p,q,sub_add_cancel]) ?_⟩
  change P u + (v r)^2 • Q u = y
  have e : ((v r)^2-v r) • z = y - x := smul_inv_smul₀ (v_sq_ne dr) _
  rw [sub_smul] at e
  rw [p,q,sub_add_eq_add_sub,add_sub_assoc,e,add_sub_cancel]
end

-- BroadLine
/-! The unsquared line, its visible second projection, and its hidden square. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

def line (rep : Formula H h a b) (p : Frame H) (r : R) :=
  ((row R rep p.f - r^2 • row R rep p.l).prod
    (row R rep p.g - r • row R rep p.l)).ker

abbrev C (b : M →ₗ[F] (I → F)) (p : Frame H) (r : R) :=
  Y b p (v r) (w r)

abbrev S (rep : Formula H h a b) (p : Frame H) (r : R) :=
  U rep p (v r) (w r)

abbrev T (rep : Formula H h a b) (p : Frame H) (r : R) :=
  U rep p ((v r)^2) ((w r)^2)

def lift (rep : Formula H h a b) (p : Frame H) (r : R) :=
  (E R h).subtype.comp (line rep p r).subtype

theorem line_dim (rep : Formula H h a b) (p : Frame H) (r : R) (wh : width H = 4) :
    finrank F H ≤ finrank R (line rep p r) + 8 := by
  let P := (row R rep p.f - r^2 • row R rep p.l).prod (row R rep p.g - r • row R rep p.l)
  have eq := P.finrank_range_add_finrank_ker
  rw [frame_size rep p] at eq
  have le := P.range.finrank_le
  rw [finrank_prod,WideGrowth.width_dim wh] at le
  change finrank F H ≤ finrank R P.ker + 8
  omega

theorem line_rows (rep : Formula H h a b) (p : Frame H) (r : R) (x : line rep p r) :
    row R rep p.f x.val = r^2 • row R rep p.l x.val ∧
    row R rep p.g x.val = r • row R rep p.l x.val := by
  have z := LinearMap.mem_ker.mp x.property
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst z),sub_eq_zero.mp (congrArg Prod.snd z)⟩

theorem last_detect (rep : Formula H h a b) (p : Frame H) (r : R) (x : line rep p r)
    (hz : row R rep p.l x.val = 0) : x = 0 := by
  obtain ⟨f,g⟩ := line_rows rep p r x
  rw [hz,smul_zero] at f g
  exact Subtype.ext (detect rep p _ f g hz)

theorem line_first (rep : Formula H h a b) (p : Frame H) (r : R) (x : line rep p r) :
    S rep p r x.val = 0 := by
  obtain ⟨f,g⟩ := line_rows rep p r x
  change row R rep p.f x.val + v r • row R rep p.g x.val +
    w r • row R rep p.l x.val = 0
  rw [f,g,smul_smul,← add_smul,← add_smul]
  have z : r^2 + v r * r + w r = 0 := by
    rw [v,w,add_mul,← sq,mul_comm (r^2) r,← add_assoc,double,zero_add,double]
  rw [z,zero_smul]

theorem line_second (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1) :
    Function.Injective ((SquareGrowth.D R H).subtype.comp
      ((T rep p r).comp (line rep p r).subtype)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x z
  obtain ⟨f,g⟩ := line_rows rep p r x
  have q : row R rep p.f x.val + (v r)^2 • row R rep p.g x.val +
      (w r)^2 • row R rep p.l x.val = 0 := Subtype.ext z
  rw [f,g,smul_smul,← add_smul,← add_smul] at q
  exact last_detect rep p r _ ((smul_eq_zero.mp q).resolve_left (other_line_ne dr))

theorem disappears (rep : Formula H h a b) (p : Frame H) (r : R) (x : line rep p r) :
    S rep p r (squared x.val) = 0 ∧ T rep p r (squared x.val) = 0 := by
  obtain ⟨f,g⟩ := line_rows rep p r x
  have aux (s t : R) (e : (r^2)^2 + s * r^2 = t) :
      U rep p s t (squared x.val) = 0 := by
    apply Subtype.ext
    change (row R rep p.f (squared x.val)).val + s • (row R rep p.g (squared x.val)).val +
      t • (row R rep p.l (squared x.val)).val = 0
    rw [row_sq,row_sq,row_sq,f,g,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower]
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.pow_apply,mul_pow,Pi.zero_apply]
    rw [← mul_assoc s,← add_mul,e,double]
  exact ⟨aux _ _ (v_line _),aux _ _ (v_line_sq _)⟩
end

-- BroadPaid
/-! The square products see every row on the unsquared line. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

variable {X : Type} [AddCommGroup X] [Module R X]

theorem charged (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R)
    (F : X →ₗ[R] (Fin 4 → R)) (P : (I → R) →ₗ[R] Out16 R)
    (inj : Function.Injective F) (id : ∀ x k l,
      readRow R l (P ((C k)^2 * e x)) = if l = k then F x else 0)
    {n : ℕ} (d : n ≤ finrank R X)
    (Z : Submodule R (I → R)) (all : ∀ k x, (C k)^2 * e x ∈ Z) :
    4*n ≤ finrank R Z := by
  obtain ⟨q,z,hz⟩ := picks inj d
  let Q : (I → R) →ₗ[R] (Fin 4 × Fin n → R) :=
    LinearMap.pi fun i => (LinearMap.proj (i.1,q i.2)).comp P
  have full : Function.Surjective (Q.domRestrict Z) := by
    apply single_surjective
    rintro ⟨k,j⟩
    refine ⟨⟨_,all k (z j)⟩,?_⟩
    ext ⟨l,i⟩
    change readRow R l (P ((C k)^2 * e (z j))) (q i) = _
    rw [id]
    by_cases h : l = k <;> simp [h,hz,Pi.single_apply]
  have count := room_for_output Q Z full
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at count
  omega

theorem charged_pure (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R)
    (F : X →ₗ[R] (Fin 4 → R)) (P : (I → R) →ₗ[R] Out16 R)
    (inj : Function.Injective F) (id : ∀ x k l,
      readRow R l (P ((C k)^2 * e x)) = if l = k then F x else 0)
    {u : I → R} {α β γ : R} (cv : Cover C u) (pu : u = pivot C α β γ)
    {n : ℕ} (d : n ≤ finrank R X) :
    4*n ≤ finrank R (normalPure (SquareGrowth.start u e) C u) := by
  apply le_trans _ (Submodule.finrank_map_le (times u) _)
  exact charged e C F P inj id d _ (fun k x => pure_mem e cv pu x k)

theorem seven (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R)
    {u : I → R} {α β γ : R} (cv : Cover C u) (pu : u = pivot C α β γ)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun k => C k * e x))
    (d : 3 ≤ finrank R X)
    (big : 4*3 ≤ finrank R (normalPure (SquareGrowth.start u e) C u))
    (Z : Submodule R (I → R)) (all : ∀ k x, C k * e x ∈ Z) :
    7 ≤ finrank R Z := by
  let V := SquareGrowth.start u e
  have low : 3 ≤ finrank R V := d.trans_eq
    (LinearMap.finrank_range_of_inj (start_inj e cv li)).symm
  have cap : finrank R (normalStep V C u) ≤ finrank R Z :=
    Submodule.finrank_mono (step_killed e cv pu Z all)
  by_contra! small
  have step : finrank R (normalStep V C u) ≤ finrank R V + 3 := by omega
  have lim : finrank R (normalPure V C u) ≤ finrank R (normalStep V C u) + 4 :=
    Growth.growth3 V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
      (times_comm _ _) (times_comm _ _) (times_comm _ _) step
  change 4*3 ≤ finrank R (normalPure V C u) at big
  omega
end

-- BroadSeven
/-! The first hidden bound. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem line_sees (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    (x : line rep p r) (nx : x ≠ 0) :
    LinearIndependent R (fun k => C b p r k * lift rep p r x) :=
  sees rep p (bits dr) x.val (fun z => nx (Subtype.ext z))

theorem line_sees_sq (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    (x : line rep p r) (nx : x ≠ 0) :
    LinearIndependent R (fun k => C b p r k ^ 2 * lift rep p r x) := by
  simp only [C,y_square]
  exact sees rep p (bits dr).square x.val (fun z => nx (Subtype.ext z))

theorem line_pure (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} {α β γ : R} (cv : Cover (C b p r) u) (pu : u = pivot (C b p r) α β γ)
    {n : ℕ} (d : n ≤ finrank R (line rep p r)) :
    4*n ≤ finrank R (normalPure (SquareGrowth.start (X:=↥(line rep p r)) u (lift rep p r))
      (C b p r) u) := by
  apply charged_pure (X:=↥(line rep p r)) (lift rep p r) (C b p r)
    ((SquareGrowth.D R H).subtype.comp ((T rep p r).comp (line rep p r).subtype))
    (proj16 a) _ _ cv pu
  · exact d
  · exact line_second rep p dr
  intro x k l
  change readRow R l (proj16 a ((Y b p (v r) (w r) k)^2 * x.val.val)) = _
  rw [y_square,read_mix rep]
  rfl

theorem line_seven (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} {α β γ : R} (cv : Cover (C b p r) u) (pu : u = pivot (C b p r) α β γ)
    (d : 3 ≤ finrank R (line rep p r)) (Z : Submodule R (I → R))
    (all : ∀ k x, C b p r k * lift rep p r x ∈ Z) :
    7 ≤ finrank R Z := by
  apply seven (X:=↥(line rep p r)) (lift rep p r) (C b p r) cv pu _ _ _ Z
  · exact all
  · exact line_sees rep p dr
  · exact d
  exact line_pure rep p dr cv pu d
end

-- BroadTangent
/-! The derivative of the parameter reads the whole unsquared line. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

def change (b : M →ₗ[F] (I → F)) (p : Frame H) (r : R) (i : Fin 4) :=
  col R b p.g i + r^2 • col R b p.l i

def slope (rep : Formula H h a b) (p : Frame H) (r : R) :
    line rep p r →ₗ[R] (Fin 4 → R) :=
  (SquareGrowth.D R H).subtype.comp
    ((row R rep p.g + r^2 • row R rep p.l).comp (line rep p r).subtype)

omit [Fintype I] in
theorem tangent (b : M →ₗ[F] (I → F)) (p : Frame H) {r : R} (dr : diff r = 1)
    (k : Fin 4) (i : I) : diff (C b p r k i) = change b p r k i := by
  simp only [C,change,Y,SquareGrowth.col,embed,Pi.add_apply,Pi.smul_apply,smul_eq_mul,diff_add,
    diff_mul,diff_bit,dv dr,dw dr,mul_zero,zero_add,add_zero,one_mul]

theorem tangent_row (rep : Formula H h a b) (p : Frame H) (r : R) (x : line rep p r)
    (i k : Fin 4) :
    readRow R k (proj16 a (change b p r i * lift rep p r x)) =
      if k = i then slope rep p r x else 0 := by
  change readRow R k (proj16 a
    ((col R b p.g i + r^2 • col R b p.l i) * x.val.val)) = _
  rw [add_mul,smul_mul_assoc,map_add,map_smul,map_add,map_smul,read_col rep,read_col rep]
  split
  · rfl
  simp

theorem slope_inj (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1) :
    Function.Injective (slope rep p r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have e : row R rep p.g x.val + r^2 • row R rep p.l x.val = 0 := Subtype.ext hx
  rw [(line_rows rep p r x).2,← add_smul] at e
  exact last_detect rep p r x ((smul_eq_zero.mp e).resolve_left (v_ne dr))

theorem polar_line (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} (cv : Cover (C b p r) u)
    (Z : Submodule R (I → R)) (all : ∀ k x, C b p r k * lift rep p r x ∈ Z)
    (l : I → R) (x : Fin 4 → line rep p r) (li : LinearIndependent R x)
    (eq : ∀ j i, u i ≠ 0 → lift rep p r (x j) i = l i * C b p r j i)
    (diag : LinearIndependent R (fun i => l * (C b p r i ^ 2))) :
    10 ≤ finrank R Z := by
  let Y := C b p r
  let B := change b p r
  let G := slope rep p r ∘ x
  have inc (i j) : l * (Y i * Y j) = Y i * lift rep p r (x j) :=
    (cancel_common (u:=u) (v:=Y i) (fun k z => cv k z i) (eq j)).symm
  have big : 3 ≤ finrank R (Submodule.span R (Set.range G)) := by
    have ind : LinearIndependent R G := by
      apply LinearIndependent.map' (M:=↥(line rep p r)) _ (slope rep p r)
      · apply le_bot_iff.mp
        intro y hy
        exact slope_inj rep p dr ((LinearMap.mem_ker.mp hy).trans (map_zero _).symm)
      exact li
    rw [finrank_span_eq_card ind,Fintype.card_fin]
    decide
  apply polar_ten Y l G (logMap a l) Z (fun i j => (inc i j).symm ▸ all i (x j)) diag big
  intro i j k
  have van (i : Fin 4) (m : I) (z : u m = 0) : B i m = 0 := by
    have f := congrArg diff (cv m z i)
    rw [tangent b p dr,diff_zero] at f
    exact f
  have aux (i j) : B i * (l * Y j) = B i * lift rep p r (x j) := by
    rw [mul_left_comm]
    exact (cancel_common (van i) (eq j)).symm
  have killed : traceMap R a (l * (Y i * Y j)) = 0 := by
    rw [inc]
    exact LinearMap.mem_ker.mp (blank rep p (v r) (w r) i
      ⟨(x j).val,LinearMap.mem_ker.mpr (line_first rep p r (x j))⟩)
  rw [polar Y B (tangent b p dr) l i j killed,map_add,aux,aux,tangent_row rep,tangent_row rep]
  rfl
end

-- BroadHidden
/-! Seven or ten hidden dimensions by square-rooting the product space. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem line_ten (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} {α β γ : R} (cv : Cover (C b p r) u) (pu : u = pivot (C b p r) α β γ)
    (d : 4 ≤ finrank R (line rep p r)) (Z : Submodule R (I → R))
    (all : ∀ k x, C b p r k * lift rep p r x ∈ Z) :
    10 ≤ finrank R Z := by
  have le : finrank R (line rep p r) ≤ finrank R (Fin 4 → R) := by
    apply LinearMap.finrank_le_finrank_of_injective (f:=slope rep p r)
    exact slope_inj rep p dr
  rw [finrank_pi,Fintype.card_fin] at le
  apply forced_ten (X:=↥(line rep p r)) (lift rep p r) (C b p r) Z cv pu
  · exact le_antisymm le d
  · exact line_sees rep p dr
  · exact line_sees_sq rep p dr
  · exact all
  · exact line_pure rep p dr cv pu d
  exact polar_line rep p dr cv Z all

theorem hidden (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} {α β γ : R} (cv : Cover (C b p r) u) (pu : u = pivot (C b p r) α β γ)
    (d : 11 ≤ finrank F H) (wh : width H = 4)
    (Z : Submodule R (I → R))
    (all : ∀ k x, S rep p r x = 0 → T rep p r x = 0 → C b p r k ^ 2 * x.val ∈ Z) :
    7 ≤ finrank R Z ∧ (12 ≤ finrank F H → 10 ≤ finrank R Z) := by
  have inc (k : Fin 4) (x : line rep p r) : C b p r k * lift rep p r x ∈ roots Z := by
    obtain ⟨ha,hb⟩ := disappears rep p r x
    change (C b p r k * x.val.val)^2 ∈ Z
    rw [mul_pow]
    exact all k (squared x.val) ha hb
  have sz := line_dim rep p r wh
  constructor
  · exact (line_seven rep p dr cv pu (by omega) _ inc).trans (root_dim _)
  intro hi
  exact (line_ten rep p dr cv pu (by omega) _ inc).trans (root_dim _)
end

-- BroadGain
/-! Add the hidden dimensions to the sixteen visible outputs. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem output_count (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} {α β γ : R} (cv : Cover (C b p r) u) (pu : u = pivot (C b p r) α β γ)
    (d : 11 ≤ finrank F H) (wh : width H = 4)
    (sur : Function.Surjective ((S rep p r).prod (T rep p r)))
    (Z : Submodule R (I → R))
    (all : ∀ k x, S rep p r x = 0 → C b p r k ^ 2 * x.val ∈ Z) :
    23 ≤ finrank R Z ∧ (12 ≤ finrank F H → 26 ≤ finrank R Z) := by
  have val (k l : Fin 4) (x : E R h) :
      readRow R l (proj16 a (C b p r k ^ 2 * x.val)) =
        if l = k then (T rep p r x).val else 0 := by
    rw [C,y_square,read_mix rep]
  have big : SquareGrowth.D R H = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [WideGrowth.width_dim wh,finrank_pi,Fintype.card_fin]
  have full : Function.Surjective ((proj16 a).domRestrict Z) := by
    apply single_surjective
    rintro ⟨k,j⟩
    let z : SquareGrowth.D R H := ⟨Pi.single j 1,by rw [big]; exact Submodule.mem_top⟩
    obtain ⟨x,hx⟩ := sur (0,z)
    have hz : T rep p r x = z := congrArg Prod.snd hx
    refine ⟨⟨_,all k x (congrArg Prod.fst hx)⟩,?_⟩
    ext ⟨l,i⟩
    change readRow R l (proj16 a (C b p r k ^ 2 * x.val)) i = _
    rw [val,hz]
    by_cases h : l = k <;> simp [h,z,Pi.single_apply]
  have inc (k : Fin 4) (x : E R h) (hx : S rep p r x = 0) (hz : T rep p r x = 0) :
      C b p r k ^ 2 * x.val ∈ (Z ⊓ (proj16 a).ker : Submodule R (I → R)) := by
    refine ⟨all k x hx,LinearMap.mem_ker.mpr ?_⟩
    ext ⟨l,i⟩
    change readRow R l (proj16 a (C b p r k ^ 2 * x.val)) i = 0
    rw [val,hz]
    simp
  obtain ⟨lo,hi⟩ := hidden rep p dr cv pu d wh _ inc
  have eq := room_for_output _ _ full
  rw [Fintype.card_prod,Fintype.card_fin] at eq
  omega

theorem gain (rep : Formula H h a b) (p : Frame H) {r : R} (dr : diff r = 1)
    {u : I → R} {α β γ : R} (cv : Cover (C b p r) u) (pu : u = pivot (C b p r) α β γ)
    (d : 11 ≤ finrank F H) (wh : width H = 4)
    (sur : Function.Surjective ((S rep p r).prod (T rep p r))) :
    let V := SquareGrowth.start (X:=↥(S rep p r).ker) u (vec rep p (v r) (w r))
    23 ≤ finrank R (normalPure V (C b p r) u) ∧
      (12 ≤ finrank F H → 26 ≤ finrank R (normalPure V (C b p r) u)) := by
  intro V
  let Z := normalPure V (C b p r) u
  have cap := Submodule.finrank_map_le (times u) Z
  have inc (k : Fin 4) (x : E R h) (hx : S rep p r x = 0) :
      C b p r k ^ 2 * x.val ∈ Z.map (times u) := by
    have m := pure_mem (X:=↥(S rep p r).ker) (vec rep p (v r) (w r)) cv pu
      ⟨x,LinearMap.mem_ker.mpr hx⟩ k
    exact m
  obtain ⟨lo,hi⟩ := output_count rep p dr cv pu d wh sur _ inc
  exact ⟨lo.trans cap,fun h => (hi h).trans cap⟩
end

-- BroadCost
/-! In a three-by-four block, eleven dimensions require thirty terms and
all twelve dimensions require thirty-two. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem finish {X : Type} [AddCommGroup X] [Module R X]
    (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R) (N : Submodule R (I → R))
    {u : I → R} {α β γ : R} (cv : Cover C u) (pu : u = pivot C α β γ)
    (d : 7 ≤ finrank R X)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun i => C i * e x))
    (all : ∀ i x, C i * e x ∈ N)
    (big : 23 ≤ finrank R (normalPure (SquareGrowth.start u e) C u))
    (huge : 8 ≤ finrank R X → 26 ≤ finrank R (normalPure (SquareGrowth.start u e) C u)) :
    14 ≤ finrank R N ∧ (8 ≤ finrank R X → 16 ≤ finrank R N) := by
  let V := SquareGrowth.start u e
  have eq : finrank R V = finrank R X := LinearMap.finrank_range_of_inj (start_inj e cv li)
  have upper : finrank R (normalStep V C u) ≤ finrank R N :=
    Submodule.finrank_mono (step_killed e cv pu N all)
  change 23 ≤ finrank R (normalPure V C u) at big
  constructor
  · by_contra! small
    have dw : finrank R (normalStep V C u) ≤ finrank R V + 6 := by omega
    have low : finrank R (normalPure V C u) ≤ finrank R (normalStep V C u) + 9 :=
      Growth.growth6 V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
        (times_comm _ _) (times_comm _ _) (times_comm _ _) dw
    omega
  intro dx
  have ok : 26 ≤ finrank R (normalPure V C u) := huge dx
  by_contra! small
  have dw : finrank R (normalStep V C u) ≤ finrank R V + 7 := by omega
  have low : finrank R (normalPure V C u) ≤ finrank R (normalStep V C u) + 10 :=
    Growth.growth7 V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
      (times_comm _ _) (times_comm _ _) (times_comm _ _) dw
  omega

theorem lower (rep : Formula H h a b) (d : 11 ≤ finrank F H)
    (ht : height H ≤ 3) :
    30 ≤ Fintype.card I ∧ (12 ≤ finrank F H → 32 ≤ Fintype.card I) := by
  have wh : width H = 4 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ ht)
    have := (Eighteen.area H).1
    omega
  have hh : height H = 3 := by
    have := rectangle H
    rw [wh] at this
    omega
  obtain ⟨p,pf⟩ := frame d hh wh
  obtain ⟨r,dr,sur⟩ := choose_r _ _ (row R rep p.l) (free (K:=R) rep p pf)
  have full : Function.Surjective (S rep p r) := by
    intro y
    obtain ⟨x,hx⟩ := sur (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have size := (S rep p r).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top,WideGrowth.width_dim wh,frame_size rep p] at size
  obtain ⟨α,β,γ,cv⟩ := get_cover (C b p r)
  let u := pivot (C b p r) α β γ
  have pu : u = pivot (C b p r) α β γ := rfl
  obtain ⟨big,huge⟩ := gain rep p dr cv pu d wh sur
  let N := (traceMap R a).ker
  have lim : finrank R N + 4 * width H ≤ Fintype.card I := room (K:=R) rep N (le_refl N)
  rw [wh] at lim
  have both : 14 ≤ finrank R N ∧
      (8 ≤ finrank R (S rep p r).ker → 16 ≤ finrank R N) := by
    apply finish (X:=↥(S rep p r).ker) (vec rep p (v r) (w r)) (C b p r) N cv pu
    · exact show 7 ≤ finrank R (S rep p r).ker by omega
    · exact fun x nx => sees rep p (bits dr) x.val (fun z => nx (Subtype.ext z))
    · exact blank rep p (v r) (w r)
    · exact big
    intro h
    change 8 ≤ finrank R (S rep p r).ker at h
    exact huge (by omega)
  omega

theorem broad30 (H : Space) (d : 11 ≤ finrank F H) (ht : height H ≤ 3) : Cost H 30 := by
  intro I inst h a b rep
  exact (lower rep d ht).1

theorem broad32 (H : Space) (d : 12 ≤ finrank F H) (ht : height H ≤ 3) : Cost H 32 := by
  intro I inst h a b rep
  exact (lower rep (by omega) ht).2 d
end

end Audit43.Binary.Eight.Early.BroadGrowth
end

-- ShortPlaneLarge
/-! The two pivots exclude the full twelve-space unless the plane uses only eight positions. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.ShortPlane
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem two_pivots (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (dp : finrank F P = 2) (h : Along a c u P S) (sm : S.card ≤ 11) :
    finrank F (part b S) ≤ 2 ∧
    (11 ≤ finrank F (away c S) → S.card ≤ 10) ∧
    (12 ≤ finrank F (away c S) → S.card ≤ 8) := by
  have budget := h.budget
  have g := h.small_dim
  have z := h.large_dim
  have ha := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have hc := (rectangle (away c S)).trans (Nat.mul_le_mul_right _ (Eighteen.area _).1)
  have w := (neighbour_caps e (off_fit a S)).1
  have t := (neighbour_caps e.cycle.cycle (off_fit c S)).2
  change height (part b S) + width (away a S) ≤ 4 at w
  change height (away c S) + width (part b S) ≤ 4 at t
  have k := (rectangle (part b S)).trans (Nat.mul_le_mul
    (show width (part b S) ≤ 1 by omega) (show height (part b S) ≤ 2 by omega))
  have pay (q : ℕ) (p : Cost (away c S) q) : q + S.card ≤ 40 := by
    have v := (containing_cost e.cycle.cycle p (off_fit c S)).2
    change q + 16 ≤ Sᶜ.card + 4 * height (away c S) + finrank F (part b S) at v
    rw [card_compl] at v
    have := card_le_univ S
    have := h.large_height
    omega
  refine ⟨by omega,?_,?_⟩
  · intro d
    have := pay 30 (BroadGrowth.broad30 _ d h.large_height)
    omega
  intro d
  have := pay 32 (BroadGrowth.broad32 _ d h.large_height)
  omega

end Audit43.Binary.Eight.Early.ShortPlane
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Puncture
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane

-- PunctureBalls
/-! Hamming's bound in the form needed for the projected code. -/
section
variable {K : Type} [Field K] [Algebra F K] [CharP K 2] {X : Type} [Fintype X]

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

def err (j : Option X) (i : X) : F := if j = some i then 1 else 0

omit [Fintype X] in
private theorem err_inj : Function.Injective (err (X:=X)) := by
  rintro (_|i) (_|j) e
  · rfl
  · simpa [err] using congrFun e j
  · simpa [err] using congrFun e i
  by_cases h : i = j
  · rw [h]
  simpa [err,h] using congrFun e j

theorem sparse (D : Submodule F (X → F)) (d : 6 ≤ finrank F D)
    (s : Finset X) (small : s.card ≤ 9) :
    ∃ v ∈ D, v ≠ 0 ∧ (univ.filter fun i : s => v i ≠ 0).card ≤ 2 := by
  let f : D × Option (↥s) → (s → F) := fun z i => z.1.val i + err z.2 i
  have large : Fintype.card (s → F) < Fintype.card (D × Option (↥s)) := by
    rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fun,Fintype.card_coe,
      Fintype.card_congr (Module.finBasis F D).equivFun.toEquiv,
      Fintype.card_fun,Fintype.card_fin,ZMod.card]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
      (by decide : 0 < 2) d))
    have h : ∀ n : ℕ, n ≤ 9 → 2^n < 2^6 * (n+1) := by
      intro n hn
      interval_cases n <;> decide
    exact h _ small
  have fail : ¬ Function.Injective f := fun h => not_le_of_gt large (Fintype.card_le_of_injective f h)
  unfold Function.Injective at fail
  push Not at fail
  obtain ⟨⟨x,i⟩,⟨y,j⟩,e,n⟩ := fail
  have ne : x.val - y.val ≠ 0 := by
    intro h
    have z : x = y := Subtype.ext (sub_eq_zero.mp h)
    subst y
    have q : i = j := err_inj (funext fun k => add_left_cancel (a:=x.val k) (congrFun e k))
    exact n (by rw [q])
  let U := univ.filter fun k : s => (x.val - y.val) k ≠ 0
  refine ⟨_,D.sub_mem x.property y.property,ne,?_⟩
  have sub : U.image some ⊆ {i,j} := by
    intro a m
    obtain ⟨k,r,rfl⟩ := mem_image.mp m
    by_contra no
    have ni : i ≠ some k := fun e => no (by simp [e])
    have nj : j ≠ some k := fun e => no (by simp [e])
    have l : x.val k = y.val k := by simpa [f,err,ni,nj] using congrFun e k
    exact (mem_filter.mp r).2 (sub_eq_zero.mpr l)
  have bound := card_le_card sub
  rw [card_image_of_injective U (show Function.Injective (@some (↥s)) from fun _ _ => Option.some.inj)] at bound
  exact bound.trans (by exact (card_insert_le _ _).trans (by simp))
end

-- PunctureHidden
/-! Growth leaves at most nine dimensions for the products by squared labels. -/
section
variable {K : Type} [Field K] [Algebra F K] [CharP K 2] {X : Type} [Fintype X]

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {Y B : Fin 4 → X → K} {D : Submodule K (X → K)}
variable {P : (X → K) →ₗ[K] (Fin 4 × Fin 4 → K)} {u : X → K} {a b c : K}

omit [Algebra F K] in
theorem hidden
    (zero : ∀ j, ∀ d ∈ D, P (Y j*d) = 0)
    (square : ∀ j, ∀ d ∈ D, P (Y j^2*d) = 0)
    (cancel : ∀ j k, P (Y j*B k) = 0)
    (paid : ∀ j k, P (Y j^2*B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot Y a b c i ≠ 0)
    (large : 6 ≤ finrank K D) (lim : Fintype.card X ≤ 32) :
    ∃ L : Submodule K (X → K), finrank K L ≤ 9 ∧
      ∀ j, ∀ d ∈ D, Y j^2 * d ∈ L := by
  let u := pivot Y a b c
  let H := words D B
  let W := normalStep H Y u
  let Z := normalPure H Y u
  let A := P.comp (times (u^2))
  have upper : finrank K W + 16 ≤ Fintype.card X := step_dim zero cancel paid hu
  have lower : finrank K D + 4 ≤ finrank K H := words_dim square paid
  have gain : finrank K Z ≤ finrank K W + 9 := by
    have gap : finrank K W ≤ finrank K H + 6 := by omega
    exact Growth.growth6 H (times (Y 1/u)) (times (Y 2/u)) (times (Y 3/u))
      (times_comm _ _) (times_comm _ _) (times_comm _ _) gap
  have sur : Function.Surjective (A.domRestrict Z) := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨⟨_,mul_row hu j (words_mem B D k)⟩,?_⟩
    change P (u^2 * ((Y j/u)^2 * B k)) = _
    rw [cancel_square hu,paid]
  have room := room_for_output _ _ sur
  rw [Fintype.card_prod,Fintype.card_fin] at room
  let L := (Z ⊓ A.ker : Submodule K (X → K)).map (times (u^2))
  refine ⟨L,(Submodule.finrank_map_le _ _).trans (by omega),?_⟩
  intro j d md
  refine ⟨(Y j/u)^2 * d,⟨mul_row hu j ((show D ≤ H from le_sup_left) md),?_⟩,
    cancel_square hu (Y j) d⟩
  change P (u^2 * ((Y j/u)^2 * d)) = 0
  rw [cancel_square hu,square _ _ md]
end

-- PunctureInfo
/-! A sparse restriction on an information set forces the whole support into a plane. -/
section
variable {K : Type} [Field K] [Algebra F K] [CharP K 2] {X : Type} [Fintype X]

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

omit [CharP K 2] in
theorem plane (D : Submodule F (X → F)) (d : 6 ≤ finrank F D)
    (Y : Fin 4 → X → K) (W : Submodule K (X → K)) (small : finrank K W ≤ 9)
    (mem : ∀ j, ∀ v ∈ D, (fun i => Y j i * algebraMap F K (v i)) ∈ W) :
    ∃ v ∈ D, v ≠ 0 ∧ ∃ L : Submodule K (Fin 4 → K), finrank K L ≤ 2 ∧
      ∀ q, v q ≠ 0 → (fun j => Y j q) ∈ L := by
  obtain ⟨s,-,sc,h⟩ := information W.subtype _ (all_detect W.injective_subtype)
  have one (i : s) : ∃ w : W, ∀ j : s, w.val j = if j = i then 1 else 0 := by
    obtain ⟨w,hw⟩ := h.2 (fun j => if j = i then 1 else 0)
    exact ⟨w,fun j => congrFun hw j⟩
  choose w hw using one
  have rep (u : X → K) (mu : u ∈ W) (q : X) : u q = ∑ i : s, u i * (w i).val q := by
    have eq : (⟨u,mu⟩ : W) = ∑ i : s, u i • w i := by
      apply h.1
      ext j
      simp [map_sum, Finset.sum_apply,hw]
    simpa [map_sum, Finset.sum_apply] using congrFun (congrArg W.subtype eq) q
  obtain ⟨v,mv,nv,sz⟩ := sparse D d s (sc.trans_le small)
  let U := univ.filter fun i : s => v i ≠ 0
  let g : U → Fin 4 → K := fun i j => Y j i.val.val
  let L := Submodule.span K (Set.range g)
  refine ⟨v,mv,nv,L,(finrank_range_le_card g).trans (by rw [Fintype.card_coe];exact sz),?_⟩
  intro q nq
  have vq := (binary_scalar _).resolve_left nq
  have eq : (fun j => Y j q) = ∑ i : s, (w i).val q •
      (fun j => Y j i * algebraMap F K (v i)) := by
    ext j
    have r := rep _ (mem j v mv) q
    simpa [Finset.sum_apply,vq,mul_comm] using r
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  apply L.smul_mem
  by_cases m : v i = 0
  · simp only [m,map_zero,mul_zero]
    exact L.zero_mem
  have a : g ⟨i,mem_filter.mpr ⟨mem_univ _,m⟩⟩ ∈ L := Submodule.subset_span ⟨_,rfl⟩
  simpa [g,(binary_scalar _).resolve_left m] using a
end

end Audit43.Binary.Eight.Early.Puncture
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Puncture
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane
open Rect.Formal

-- PunctureBits
/-! The generic direction and its square cannot satisfy a binary quadratic. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem tn : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero

theorem tother : t ≠ 1 := by
  intro e
  apply t_valid
  rw [e,one_pow,double]

theorem sn : t^2 ≠ 0 := pow_ne_zero _ tn

theorem so : t^2 ≠ 1 := by
  intro e
  have z : (t+1)^2 = 0 := by
    rw [add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul,zero_mul,
      add_zero,one_pow,e,double]
  exact tother ((eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _))

private theorem nonroot : t^2 * t^2 ≠ 1 + t^2 := by
  intro e
  have eq : ((t^2+t)+1)^2 = 0 := by
    have nil (x y : R) : (x+y)^2 = x^2+y^2 := by
      rw [add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul,zero_mul,add_zero]
    rw [nil,nil,one_pow,sq (t^2),e,add_assoc 1,double,add_zero,double]
  have p : ((Polynomial.X : Polynomial F)^2 + Polynomial.X)+1 = 0 := by
    apply RatFunc.algebraMap_injective F
    rw [map_add,map_add,map_pow,map_one,map_zero]
    exact sq_eq_zero_iff.mp eq
  have m := congrArg (fun q : Polynomial F => Polynomial.derivative q) p
  simp [sq,show (2:Polynomial F) = 0 from CharP.cast_eq_zero _ 2,← two_mul] at m

private theorem bits (x y : F) :
    t^2 * t^2 ≠ algebraMap F R x + t^2 * algebraMap F R y := by
  have nz := mul_ne_zero sn sn
  have ne : t^2 * t^2 ≠ 1 := by
    intro e
    apply so
    have z : (t^2+1)^2 = 0 := by
      rw [add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul,zero_mul,
        add_zero,one_pow,sq (t^2),e,double]
    exact (eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp z)).trans (CharTwo.neg_eq _)
  have nd : t^2 * t^2 ≠ t^2 := fun h => so (mul_left_cancel₀ sn (h.trans (mul_one _).symm))
  rcases binary_scalar x with rfl|rfl <;> rcases binary_scalar y with rfl|rfl <;>
    simp [nz,ne,nd,nonroot]

theorem match_pair {x y : Label} (e : liftPair (t^2) y = t^2 • liftPair (t^2) x) :
    x.2 = 0 ∧ y.1 = 0 ∧ x.1 = y.2 := by
  have q (j : Fin 4) : x.2 j = 0 ∧ y.1 j = 0 ∧ x.1 j = y.2 j := by
    have a := congrFun e j
    simp only [liftPair,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,mul_add] at a
    have b : x.2 j = 0 := by
      by_contra h
      rw [(binary_scalar _).resolve_left h,map_one,mul_one] at a
      apply bits (y.1 j) (y.2 j + x.1 j)
      rw [map_add,mul_add,← add_assoc,a,add_comm (t^2 * algebraMap F R (x.1 j)),
        add_assoc,double,add_zero]
    rw [b,map_zero,mul_zero,mul_zero,add_zero] at a
    have r : algebraMap F R (y.1 j) + t^2 * algebraMap F R (y.2 j - x.1 j) = 0 := by
      rw [map_sub,mul_sub,← add_sub_assoc,a,sub_self]
    have z : ¬ (y.1 j ≠ 0 ∨ y.2 j - x.1 j ≠ 0) := fun h => two_bits sn so h r
    push Not at z
    exact ⟨b,z.1,(sub_eq_zero.mp z.2).symm⟩
  exact ⟨funext fun j => (q j).1,funext fun j => (q j).2.1,funext fun j => (q j).2.2⟩
end

-- PunctureRead
/-! Reading both binary components on an information set over the extension field. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

def labels (L : Submodule R (Fin 4 → R)) : Submodule F Label :=
  (L.restrictScalars F).comap (liftPair (t^2))

def pairRead (s : Finset (Fin 4)) : Label →ₗ[F] (s → F) × (s → F) :=
  ((readAt s).comp (LinearMap.fst F _ _)).prod ((readAt s).comp (LinearMap.snd F _ _))

theorem pair_inj {s : Finset (Fin 4)} {L : Submodule R (Fin 4 → R)}
    (det : Function.Injective ((readAt s).comp L.subtype)) :
    Function.Injective ((pairRead s).comp (labels L).subtype) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  change (readAt s x.val.1,readAt s x.val.2) = (0,0) at h
  obtain ⟨a,b⟩ := Prod.mk.inj h
  let y : L := ⟨liftPair (t^2) x.val,x.property⟩
  have e : y = 0 := by
    apply det
    ext i
    have u : x.val.1 i = 0 := congrFun a i
    have v : x.val.2 i = 0 := congrFun b i
    simp [y,liftPair,u,v]
  have z (j : Fin 4) : ¬ (x.val.1 j ≠ 0 ∨ x.val.2 j ≠ 0) :=
    fun p => two_bits sn so p (congrFun (congrArg L.subtype e) j)
  push Not at z
  exact Subtype.ext (Prod.ext (funext fun j => (z j).1) (funext fun j => (z j).2))

theorem label_dim {L : Submodule R (Fin 4 → R)} (d : finrank R L ≤ 2) :
    finrank F (labels L) ≤ 4 := by
  obtain ⟨s,-,sc,h⟩ := information L.subtype _ (all_detect L.injective_subtype)
  have a := LinearMap.finrank_le_finrank_of_injective (pair_inj h.1)
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at a
  omega
end

-- PunctureSplit
/-! Equality in the bound of four forces the same binary plane on both sides. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem label_split {L : Submodule R (Fin 4 → R)} (d : finrank R L ≤ 2)
    (large : 4 ≤ finrank F (labels L)) :
    ∃ W : Submodule F V, 2 ≤ finrank F W ∧
      ∀ v ∈ W, (v,0) ∈ labels L ∧ (0,v) ∈ labels L := by
  obtain ⟨s,-,sc,h⟩ := information L.subtype _ (all_detect L.injective_subtype)
  have inj := pair_inj h.1
  have a := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod,finrank_pi,Fintype.card_coe] at a
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank F (labels L) = finrank F ((s → F) × (s → F)) by
      rw [finrank_prod,finrank_pi,Fintype.card_coe]
      omega)).mp inj
  let W := ((labels L).comap (LinearMap.inl F V V)) ⊓
    ((labels L).comap (LinearMap.inr F V V))
  refine ⟨W,?_,fun _ m => m⟩
  have onto : Function.Surjective ((readAt s).comp W.subtype) := by
    intro v
    obtain ⟨x,hx⟩ := sur (v,0)
    obtain ⟨y,hy⟩ := sur (0,v)
    obtain ⟨ax,bx⟩ := Prod.mk.inj (show (readAt s x.val.1,readAt s x.val.2) = (v,0) from hx)
    obtain ⟨ay,by'⟩ := Prod.mk.inj (show (readAt s y.val.1,readAt s y.val.2) = (0,v) from hy)
    let p : L := ⟨liftPair (t^2) x.val,x.property⟩
    let q : L := ⟨liftPair (t^2) y.val,y.property⟩
    have e : q = t^2 • p := by
      apply h.1
      ext i
      have u : x.val.1 i = v i := congrFun ax i
      have r : x.val.2 i = 0 := congrFun bx i
      have w : y.val.1 i = 0 := congrFun ay i
      have z : y.val.2 i = v i := congrFun by' i
      simp [p,q,liftPair,u,r,w,z]
    obtain ⟨z,r,w⟩ := match_pair (x:=x.val) (y:=y.val) (congrArg L.subtype e)
    have m : x.val.1 ∈ W := by
      change (x.val.1,0) ∈ labels L ∧ (0,x.val.1) ∈ labels L
      exact ⟨by rw [←z]; exact x.property,by rw [w,←r]; exact y.property⟩
    exact ⟨⟨_,m⟩,ax⟩
  have k := LinearMap.finrank_le_finrank_of_surjective onto
  rw [finrank_pi,Fintype.card_coe] at k
  omega
end

-- PunctureFew
/-! Any eighteen positions detect at least five dimensions of the six-dimensional projected code. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem higher_project (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 28 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    {L : Space} (inc : L ≤ intoP P) :
    Lower (project b L Sᶜ).range.subtype 1 (Sᶜ.card - 22) := by
  intro U d W f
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
    have v : onSet W x.val := f ⟨x,hx⟩
    rw [← hy] at v
    exact of_not_not fun q => nz (v z q)
  have bound := remaining e n hu dp s h long zh j ne
  rw [card_compl,card_union_of_disjoint j.disjoint] at bound
  rw [card_compl]
  have := (card_le_card sub).trans card_image_le
  omega

theorem missed18 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2) (s : Kept b u P S)
    (h : Along a c u P S) (long : 32 ≤ Sᶜ.card) (zh : 3 ≤ height (away c S))
    (ts : T ⊆ Sᶜ) (lo : 18 ≤ T.card)
    (inc : away b T ≤ intoP P) : finrank F (away b T) ≤ 3 := by
  have dim := project_balance b (away b T) Sᶜ
  have ker := zero_messages_of e hu s zh
  have sub : away b T ⊓ away b Sᶜ ≤ intoP P ⊓ part b S := inf_le_inf inc le_rfl
  have small := Submodule.finrank_mono sub
  rw [ker,LinearMap.finrank_range_of_inj (ruling_inj hu P),dp] at small
  let L := (project b (away b T) Sᶜ).range
  by_contra! bad
  have big : 2 ≤ finrank F L := by unfold L; omega
  obtain ⟨U,le,du⟩ := take_dim L big
  have low : Lower L.subtype 2 (Sᶜ.card - 17) :=
    next_lower (higher_project e n hu dp s h (by omega) zh inc) (by
      intro m l t
      change m ≤ 3 * (m - (Sᶜ.card - 22)) at t
      omega)
  let W := univ.filter fun i : ↥(Sᶜ) => i.val ∉ T
  have cut := low (U.comap L.subtype) (by
    rw [← Submodule.finrank_map_subtype_eq L, Submodule.map_comap_subtype,
      inf_eq_right.mpr le,du]) W
  have q : Sᶜ.card - 17 ≤ W.card := by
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
end

-- PunctureSquare
/-! A full two-by-two square within the block needs at least twenty-three positions. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem no_square (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (st : S ⊆ T) (sm : S.card ≤ 22) (cov : Fits a H S)
    (d : 4 ≤ finrank F H) (w : width H ≤ 2) (z : height H ≤ 2) : False := by
  obtain ⟨ww,zz,dd⟩ := square_dims w z d
  obtain ⟨Q,q,sub⟩ := trim cov
  have h : Fits a H Q := fun x hx => on_actual q ⟨x,hx⟩
  obtain ⟨pa,_,pc⟩ := block_table e n
  have lo := (pa H Q h (.inl w)).fourth d
  have qi : Q ⊆ Tᶜᶜ := by rw [compl_compl];exact sub.trans st
  have i := into_original e f.plane f.estimates qi (ww.ge.trans (width_mono (in_short h)))
  have cap := missed18 e n hu f.plane f.kept f.estimates
    (by rw [compl_compl]; exact f.low) f.height_eq.ge qi (by omega) i
  have wc := (neighbour_caps e h).2
  have p := pc _ _ (off_fit c Q) (.inl (by omega))
  have five := p.fifth
  have six := p.sixth
  rw [card_compl] at five six
  have := card_le_card sub
  have := actual_cost e (fourteen dd ww zz) q
  omega
end

-- PunctureMixed
/-! Choose a nonzero projected message whose mixed labels lie in one plane. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem mixed_support (e : Exact a b c)
    (nh : h ≠ 0) (nk : k ≠ 0) (ne : h ≠ k)
    (s : IsSupport (c.domRestrict (block h k)) S) (sm : S.card ≤ 32)
    (lg : 6 ≤ finrank F (Rect.restricted b h k S)) :
    ∃ v ∈ Rect.restricted b h k S, v ≠ 0 ∧ ∃ L : Submodule R (Fin 4 → R),
      finrank R L ≤ 2 ∧ ∀ i : S, v i ≠ 0 →
        ((fun j => Rect.side c h S j i),(fun j => Rect.side c k S j i)) ∈ labels L := by
  let X := mixed t (Rect.side c h S) (Rect.side c k S)
  have act : ∀ i : S, ∃ j, X j i ≠ 0 := by
    intro i
    obtain ⟨j,q⟩ := active_side s i
    exact ⟨j,two_bits tn tother q⟩
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨l,m,r,hu⟩ := pivot_exists X act
  have fit : Fits c (block h k) S := fun x hx => on_actual s ⟨x,hx⟩
  obtain ⟨P,B,z,q,w,y⟩ := outputs e nh nk ne fit t tn tother
  have large : 6 ≤ finrank R (extend R (Rect.restricted b h k S)) := by
    rwa [extend,extension_dim]
  obtain ⟨W,d,mem⟩ := hidden z q w y hu large (by rwa [Fintype.card_coe])
  have sub (j) (v) (mv : v ∈ Rect.restricted b h k S) :
      (fun i => (X j ^ 2) i * algebraMap F R (v i)) ∈ W :=
    mem j (fun i => algebraMap F R (v i)) (Submodule.subset_span ⟨v,mv,rfl⟩)
  obtain ⟨v,mv,nv,L,dl,cov⟩ := plane _ lg (fun j => X j ^ 2) W d sub
  refine ⟨v,mv,nv,L,dl,fun i ni => ?_⟩
  have p := cov i ni
  simp only [X,binary_sq] at p
  exact p
end

-- PunctureTest
/-! The annihilator of the labels is supported off the projected word. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

private def testLabels (W : Submodule F (V × V)) : V × V →ₗ[F] W →ₗ[F] F where
  toFun x := ((dot x.1).coprod (dot x.2)).domRestrict W
  map_add' x y := by
    ext z
    simp [add_add_add_comm]
  map_smul' a x := by
    ext z
    simp [mul_add]

private theorem zero_test {W : Submodule F (V × V)} {z : V × V}
    (hz : z ∈ (testLabels W).ker) {p q : V} (m : (p,q) ∈ W) :
    dot z.1 p + dot z.2 q = 0 := by
  have h : testLabels W z = 0 := LinearMap.mem_ker.mp hz
  have w := DFunLike.congr_fun h ⟨(p,q),m⟩
  simp [testLabels] at w
  exact w

omit [Fintype I] in
theorem test_space (nh : h ≠ 0) (nk : k ≠ 0) (ne : h ≠ k)
    (s : IsSupport (c.domRestrict (block h k)) T) (sub : J ⊆ T)
    {L : Submodule R (Fin 4 → R)} (d : finrank R L ≤ 2)
    (cov : ∀ i : T, i.val ∈ J →
      ((fun j => Rect.side c h T j i),(fun j => Rect.side c k T j i)) ∈ labels L) :
    ∃ H : Space, Fits c H (T \ J) ∧ height H ≤ 2 ∧ 4 ≤ finrank F H ∧
        (finrank F H ≤ 4 → width H ≤ 2) := by
  let f := (imageRuling h).coprod (imageRuling k)
  let g := testLabels (labels L)
  let H := g.ker.map f
  have inj : Function.Injective (f.domRestrict g.ker) :=
    (block_inj nh nk ne).comp g.ker.injective_subtype
  have e := LinearMap.finrank_range_of_inj inj
  rw [LinearMap.range_domRestrict] at e
  have r := g.range.finrank_le
  rw [finrank_linearMap_self] at r
  have r2 : finrank F g.range ≤ finrank F (labels L) := r
  have m := g.finrank_range_add_finrank_ker
  rw [finrank_prod,vdim,←e] at m
  have rank : finrank F g.range + finrank F H = 8 := m
  have l := label_dim d
  have bill : 8 ≤ finrank F (labels L) + finrank F H :=
    rank.symm.le.trans (Nat.add_le_add_right r2 _)
  have low : H ≤ block h k := by
    rintro _ ⟨z,_,rfl⟩
    exact ⟨z,rfl⟩
  refine ⟨H,?_,(height_mono low).trans (block_height h k),Nat.le_of_add_le_add_left (show 4 + 4 ≤ 4 + finrank F H from bill.trans (Nat.add_le_add_right l _)),?_⟩
  · rintro _ ⟨z,hz,rfl⟩ i hi
    by_cases a : i ∈ J
    · let j : T := ⟨i,sub a⟩
      change c (imageRuling h z.1 + imageRuling k z.2) j = 0
      rw [map_add,Pi.add_apply,side_eval c h T z.1 j,side_eval c k T z.2 j]
      exact zero_test (W:=labels L) (z:=z) hz (cov j a)
    exact on_actual s ⟨_,low (Submodule.mem_map.mpr ⟨z,hz,rfl⟩)⟩ i
      (fun p => hi (mem_sdiff.mpr ⟨p,a⟩))
  intro small
  obtain ⟨U,big,pure⟩ := label_split d (Nat.le_of_add_le_add_right (show 4 + 4 ≤ finrank F (labels L) + 4 from bill.trans (Nat.add_le_add_left small _)))
  have u : U ≤ orth H := by
    intro v hv
    apply mem_orth.mpr
    rintro _ ⟨z,hz,rfl⟩
    have p : dot z.1 v = 0 := by
      simpa using zero_test (z:=z) hz (pure v hv).1
    have q : dot z.2 v = 0 := by
      simpa using zero_test (z:=z) hz (pure v hv).2
    change mv (ruling z.1 h + ruling z.2 k) v = 0
    rw [mv_sum,mv_simple,mv_simple,p,q,zero_smul,zero_smul,add_zero]
  have hd : 2 ≤ finrank F (orth H) := big.trans (Submodule.finrank_mono u)
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hd (width H)).trans_eq (dims H) : width H + 2 ≤ 2 + 2)
end

end Audit43.Binary.Eight.Early.Puncture
end

-- PunctureFrame
/-! Identify the annihilating matrices in a chosen two-row frame. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.Puncture
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane
open Rect.Formal Coverage Light

variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem choose_frame (d : finrank F H = 8) (ht : height H ≤ 2) :
    ∃ h k : V, h ≠ 0 ∧ k ≠ 0 ∧ h ≠ k ∧ H = block h k := by
  have cap := (rectangle H).trans (Nat.mul_le_mul_right _ (Eighteen.area H).1)
  have dim : finrank F (Out H) = 2 := by rw [out_dim]; omega
  obtain ⟨inst,h⟩ := binary_size (Out H)
  rw [dim] at h
  have sz := pts_count (X:=Out H)
  rw [dim] at sz
  obtain ⟨x,mx,y,my,ne⟩ := Finset.one_lt_card.mp (show 1 < (pts (Out H)).card by omega)
  have nx : x.val ≠ 0 := fun h => mem_pts.mp mx (Subtype.ext h)
  have ny : y.val ≠ 0 := fun h => mem_pts.mp my (Subtype.ext h)
  have xy : x.val ≠ y.val := fun h => ne (Subtype.ext h)
  let U := block x.val y.val
  have small : height (H ⊔ U) ≤ 2 := by
    apply le_trans _ dim.le
    apply height_le
    intro w m v
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp m
    obtain ⟨p,q,rfl⟩ := block_iff.mp hb
    change mv (a + (ruling p x.val + ruling q y.val)) v ∈ Out H
    rw [mv_sum,mv_sum,mv_simple,mv_simple]
    exact Submodule.add_mem _ (values H ⟨a,ha⟩ v) (Submodule.add_mem _
      ((Out H).smul_mem _ x.property) ((Out H).smul_mem _ y.property))
  have lim := (rectangle (H ⊔ U)).trans (Nat.mul_le_mul (Eighteen.area _).1 small)
  have eq : H = H ⊔ U := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have sub : U ≤ H := le_sup_right.trans eq.ge
  have b := LinearMap.finrank_range_of_inj (block_inj nx ny xy)
  rw [finrank_prod,vdim] at b
  exact ⟨_,_,nx,ny,xy,(Submodule.eq_of_le_of_finrank_le sub (d.trans b.symm).le).symm⟩

theorem east_into (eq : P = orth (rev (block h k))) {x : M} (m : x ∈ east h k) :
    transpose4 x ∈ intoP P := by
  have cols (j : Fin 4) : x j ∈ P := by
    rw [eq]
    apply mem_orth.mpr
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,q,rfl⟩ := block_iff.mp hz
    have a : dot h (x j) = 0 := by
      have r : mv x h j = 0 := congrFun (LinearMap.mem_ker.mp m.1) j
      simpa [mv,dot,mul_comm] using r
    have b : dot k (x j) = 0 := by
      have r : mv x k j = 0 := congrFun (LinearMap.mem_ker.mp m.2) j
      simpa [mv,dot,mul_comm] using r
    have flip (v w : V) : transpose4 (ruling v w) = ruling w v := by
      ext i j
      exact mul_comm _ _
    change mv (transpose4 (ruling p h + ruling q k)) (x j) = 0
    rw [map_add,flip,flip,mv_sum,mv_simple,mv_simple,a,b,zero_smul,zero_smul,add_zero]
  exact ⟨fun j => ⟨_,cols j⟩,rfl⟩

end Audit43.Binary.Eight.Early.Puncture
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Puncture
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane
open Rect.Formal

-- PunctureEast
/-! Transport the six-dimensional code to the two-row frame and pull the chosen word back. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem choose_word (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (f : FullCase a b c u P T)
    (nh : h ≠ 0) (nk : k ≠ 0) (ne : h ≠ k)
    (frame : rev (part a T) = block h k)
    (s : IsSupport ((a.comp transpose4).domRestrict (block h k)) T) (sm : T.card ≤ 32) :
    ∃ H : Space, ∃ S ⊆ T, S.card ≤ 22 ∧ Fits (a.comp transpose4) H S ∧
      height H ≤ 2 ∧ 4 ≤ finrank F H ∧ (finrank F H ≤ 4 → width H ≤ 2) := by
  have eq : P = orth (rev (block h k)) := by
    rw [←frame,rev_rev]
    have := (rectangle (part a T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    have := f.full
    have := dims (part a T)
    have := f.plane
    exact Submodule.eq_of_le_of_finrank_le f.estimates.orthogonal (by
      change finrank F (orth (part a T)) ≤ finrank F P;omega)
  have eastEq : rev (east h k) = intoP P := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨x,hx,rfl⟩
      exact east_into eq hx
    rw [dim_rev,intoP_dim,f.plane]
    exact east_lower _ _
  have six := f.six
  rw [messages,compl_compl] at six
  have inc : (project b (intoP P) T).range ≤ Rect.restricted (b.comp transpose4) h k T := by
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    rw [←eastEq] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨⟨_,hy⟩,rfl⟩
  obtain ⟨v,⟨x,hx⟩,nv,L,dl,cov⟩ := mixed_support e.reverse nh nk ne s sm
    (six.ge.trans (Submodule.finrank_mono inc))
  let J := univ.filter fun i => i ∈ T ∧ b (transpose4 x.val) i ≠ 0
  have sub : J ⊆ T := fun _ m => (mem_filter.mp m).2.1
  have j : Joint b P Tᶜ J := Joint.single (east_into eq x.property) (fun i => by simp [J])
  have nz : J.Nonempty := by
    obtain ⟨i,r⟩ := Function.ne_iff.mp nv
    rw [←hx] at r
    exact ⟨_,mem_filter.mpr ⟨mem_univ _,i.property,r⟩⟩
  have cap := remaining e n hu f.plane f.kept f.estimates
    (by rw [compl_compl]; have := f.low;omega) f.height_eq.ge j nz
  have lim : (T \ J).card ≤ 22 := by
    rwa [compl_union,compl_compl,←sdiff_eq_inter_compl] at cap
  obtain ⟨H,ch,w,d,r⟩ := test_space nh nk ne s sub dl (fun i hi => cov i (by
    rw [←hx]; exact (mem_filter.mp hi).2.2))
  exact ⟨H,_,sdiff_subset,lim,ch,w,d,r⟩
end

-- PunctureLast
/-! A full small neighbour requires at least thirty-three positions. -/
section
variable {h k : V}

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem length33 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (f : FullCase a b c u P T) : 33 ≤ T.card := by
  by_contra! y
  have sz : T.card ≤ 32 := by omega
  have w : width (part a T) ≤ 2 := by
    have := f.plane
    have := f.estimates.small_width
    unfold part
    omega
  obtain ⟨h,k,nh,nk,ne,fr⟩ := choose_frame ((dim_rev _).trans f.full)
    (by rwa [height,rev_rev])
  have fit := fits_flip (inside_fit a T)
  rw [fr] at fit
  have eight : finrank F (block h k) = 8 := by rw [←fr,dim_rev];exact f.full
  obtain ⟨U,s,ut⟩ := trim fit
  have cov : Fits (a.comp transpose4) (block h k) U := fun x hx => on_actual s ⟨x,hx⟩
  have pa := (block_table e.reverse n).2.2
  have lo := (pa _ _ cov (.inr (block_height _ _))).eighth eight.ge
  have eq := eq_of_subset_of_card_le ut (sz.trans lo)
  subst U
  obtain ⟨H,S,st,sm,z,d,l,wide⟩ := choose_word e n hu f nh nk ne fr s sz
  have r := (pa _ _ z (.inr d)).fifth
  have a' : Fits a (rev H) S := by
    rintro _ ⟨x,hx,rfl⟩
    exact z _ hx
  exact no_square e n hu f st sm a' (by rwa [dim_rev]) d
    (by rw [height,rev_rev]; exact wide (by omega))
end

end Audit43.Binary.Eight.Early.Puncture
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Seventeen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary

-- StFrame
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

structure Frame (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I) : Prop where
  exact : Exact a b c
  n : Fintype.card I ≤ 42
  nonzero : u ≠ 0
  dim : finrank F P = 3
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  size : S.card = 17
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

theorem short (f : Frame a b c u P S T) : T.card ≤ 25 := by
  have := card_le_card f.subset
  rw [card_compl,f.size] at this
  have := f.n
  omega

theorem fits (f : Frame a b c u P S T) : Fits a (away a S) T :=
  fun x hx => on_actual f.actual ⟨x,hx⟩

theorem large (f : Frame a b c u P S T) : 7 ≤ finrank F (away c S) := by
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
  have a := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := f.full
  have := card_compl K
  omega

theorem unguarded (f : Frame a b c u P S T) : finrank F (away c T) = 0 := by
  have := behind f.exact f.fits (off_fit c T) (fun _ ht m => mem_compl.mp m ht)
  have := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ f.width_small)
  have := f.full
  have := (rectangle (away c T)).trans (Nat.mul_le_mul (show width (away c T) ≤ 0 by omega)
    (Eighteen.area _).2)
  omega

end Frame
end

-- StCuts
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
  refine ⟨(rectangle _).trans (Nat.mul_le_mul thin (Eighteen.area _).2),?_,?_⟩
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

-- StWords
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

-- StDistance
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

end Frame
end

-- StRate
/-! Two independent words at distance four use at least six positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

theorem rate_four {D : Submodule F (I → F)} {U : Finset I}
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 4 ≤ s.card)
    (fit : ∀ x ∈ D, onSet U x) (n : 2 ≤ finrank F D) :
    4 + finrank F D ≤ U.card := by
  have one : Lower D.subtype 1 4 := by
    intro P d t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp
      (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have start : Lower D.subtype 2 6 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-4) at b; omega)
  have grow (k : ℕ) (d : 2 ≤ k) : Lower D.subtype k (4+k) := by
    induction k, d using Nat.le_induction with
    | base => exact start
    | succ k _ ih =>
      apply next_lower ih
      intro m a b
      by_contra! n
      rw [show m - (4+k) = 0 by omega,mul_zero] at b
      omega
  exact grow _ n ⊤ (finrank_top _ _) U (fun x => fit _ x.val.property)
end

-- StCaps
/-! Two independent words at distance four use at least six positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}
namespace Frame

theorem groups (f : Frame a b c u P S T) (i : T) : (group (labels a S T) i).card ≤ 8 := by
  obtain ⟨d,w⟩ := f.cut i
  obtain ⟨v,g,L,e,m⟩ := row_rep _ w (by omega)
  have := lower17 SquareGrowth.sq22 WideGrowth.wide27 f.exact.cycle.cycle f.n v g L
    (e.trans d) (rest a S i) (fun x => inside_fit _ _ _ (m x))
  have := f.short
  have := rest_size a S i
  omega

end Frame
end

end Audit43.Binary.Eight.Early.Weak.Seventeen
end

-- StOuter
/-! Two independent words at distance four use at least six positions. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Seventeen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary
open Fifteen

variable {I X : Type} [Fintype I] [AddCommGroup X] [Module F X]
  {r : X →ₗ[F] (I → F)} {J : Submodule F (I → F)}

theorem consume (split : J ≤ pieces r J) (dist : ∀ x ∈ J, x ≠ 0 → 4 ≤ (used x).card)
    (s : Finset I) (sat : ∀ i ∈ s, group r i ⊆ s)
    (one : ∀ i ∉ s, finrank F (confined J (group r i)) ≤ 1) :
    4 * finrank F J + s.card ≤ Fintype.card I + 4 * finrank F (confined J s) := by
  let W := {x | x ∈ piecesWords r J ∧ onSet sᶜ x}
  have sub : pieces r J ≤ confined J s ⊔ Submodule.span F W := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,i,b⟩
    by_cases z : x = 0
    · rw [z]
      exact Submodule.zero_mem _
    have hx : x ∈ piecesWords r J := ⟨a,z,i,fun j n =>
      b j (fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
    by_cases t : onSet sᶜ x
    · exact (le_sup_right : Submodule.span F W ≤ _) (Submodule.subset_span (show x ∈ W from ⟨hx,t⟩))
    unfold onSet at t
    push Not at t
    obtain ⟨j,m,v⟩ := t
    have g := (confine_iff.mp (same x hx j (mem_filter.mpr ⟨mem_univ _,v⟩))).2
    have l := sat j (of_not_not (fun q => m (mem_compl.mpr q)))
    exact (le_sup_left : confined J s ≤ _) (confine_iff.mpr ⟨a,fun k h => g k (fun e => h (l e))⟩)
  have := Submodule.finrank_mono (split.trans sub)
  have := Submodule.finrank_sup_add_finrank_inf_eq (confined J s) (Submodule.span F W)
  have := finrank_span_le_card (R:=F) W
  have occ (x) (hx : x ∈ W) (i) (m : i ∈ used x) : i ∉ s :=
    fun t => (mem_filter.mp m).2 (hx.2 i (fun e => mem_compl.mp e t))
  have dis : W.PairwiseDisjoint used := by
    intro x hx y hy ne
    apply disjoint_left.mpr
    intro j m n
    have d := two_members hx.1.2.1 hy.1.2.1 ne (same x hx.1 j m) (same y hy.1 j n)
    have := one j (occ x hx j m)
    omega
  have small : W.toFinset.biUnion used ⊆ sᶜ := by
    intro i m
    obtain ⟨x,h,e⟩ := mem_biUnion.mp m
    exact mem_compl.mpr (occ _ (Set.mem_toFinset.mp h) _ e)
  have count := card_le_card small
  rw [card_biUnion (by simpa using dis),card_compl] at count
  have hi (x) (m : x ∈ W.toFinset) : 4 ≤ (used x).card :=
    dist x (Set.mem_toFinset.mp m).1.1 (Set.mem_toFinset.mp m).1.2.1
  have low := sum_le_sum hi
  rw [sum_const,smul_eq_mul] at low
  have := card_le_univ s
  omega

end Audit43.Binary.Eight.Early.Weak.Seventeen
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Seventeen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary Fifteen

-- StMeet
/-! A full row ruling meets every full column ruling. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem full_row (H : Space) (w : width H ≤ 1) (d : 4 ≤ finrank F H) :
    ∃ v : V, v ≠ 0 ∧ ∀ t, ruling v t ∈ H := by
  obtain ⟨v,nv,Q,q,inc⟩ := row_rep H w (by omega)
  have top : Q = ⊤ := Submodule.eq_top_of_finrank_eq
    (show finrank F Q = finrank F V by rw [vdim]; have := Q.finrank_le; rw [vdim] at this; omega)
  exact ⟨v,nv,fun t => inc ⟨t,by rw [top]; trivial⟩⟩

theorem meet {L : Space} (w : width H ≤ 1) (d : 4 ≤ finrank F H)
    (h : height L ≤ 1) (k : 4 ≤ finrank F L) :
    ∃ x ∈ H, x ∈ L ∧ x ≠ 0 := by
  obtain ⟨v,nv,f⟩ := full_row H w d
  obtain ⟨y,ny,g⟩ := full_row (rev L) h (by rw [dim_rev]; exact k)
  refine ⟨ruling v y,f y,?_,?_⟩
  · rw [← rev_rev L]
    exact ⟨ruling y v,g v,by ext i j; exact mul_comm _ _⟩
  obtain ⟨i,p⟩ := Function.ne_iff.mp ny
  obtain ⟨j,q⟩ := Function.ne_iff.mp nv
  exact fun eq => mul_ne_zero p q (congrFun (congrFun eq i) j)

theorem no_lift (e : Exact a b c) (hu : u ≠ 0) (s : away c S ≤ (rowAction u).ker)
    (all : away c S ⊔ away c J = ⊤) {x : M} (fit : onSet J (a x)) : x = 0 := by
  have q (y) : mv x y = 0 := by
    apply mv_zero hu
    intro z
    obtain ⟨p,hp,r,hr,rfl⟩ := Submodule.mem_sup.mp
      (show z ∈ away c S ⊔ away c J from by rw [all]; trivial)
    have fst : trABC x (ruling u y) p = 0 := by
      rw [trace_ruling, LinearMap.mem_ker.mp (s hp)]
      simp
    have snd : trABC x (ruling u y) r = 0 := by
      rw [e]
      apply sum_eq_zero
      intro i _
      by_cases m : i ∈ J
      · rw [away_iff.mp hr _ m,mul_zero]
      rw [fit i m,zero_mul,zero_mul]
    rw [e] at fst snd ⊢
    simp only [map_add,tri,Pi.add_apply,mul_add,sum_add_distrib] at fst snd ⊢
    rw [fst,snd,add_zero]
  ext i j
  have t := q (Costing.unit j)
  rw [Costing.entry] at t
  exact congrFun t i
end

-- StLine
/-! Four projected messages in one group confine the opposite shortening to a line. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace Frame

theorem restricted_line (f : Frame a b c u P S T) (D : Finset T)
    (d : 4 ≤ finrank F (confined (beta b P T) D)) :
    height (part c (Dᶜ.image Subtype.val)) ≤ 1 := by
  let R := Dᶜ.image Subtype.val
  have sub : R ⊆ T := by
    intro i t
    obtain ⟨j,_,rfl⟩ := mem_image.mp t
    exact j.property
  let L := intoP P ⊓ away b R
  have lift : confined (beta b P T) D ≤ (project b L T).range := by
    intro x hx
    obtain ⟨⟨y,eq⟩,onD⟩ := confine_iff.mp hx
    have off : y.val ∈ away b R := by
      apply away_iff.mpr
      intro i m
      obtain ⟨j,v,rfl⟩ := mem_image.mp m
      have e : b y.val j = x j := congrFun eq j
      exact e.trans (onD _ (mem_compl.mp v))
    exact ⟨⟨y.val,y.property,off⟩,eq⟩
  have dim := project_balance b L T
  have k : L ⊓ away b T = intoP P ⊓ away b T := by
    unfold L
    rw [inf_assoc,inf_eq_right.mpr (off_le b sub)]
  rw [k,f.restricted] at dim
  have hi := d.trans (Submodule.finrank_mono lift)
  have h : height L ≤ 3 := (height_mono (show L ≤ intoP P from inf_le_left)).trans
    ((intoP_height P).trans_eq f.dim)
  have cr := (rectangle L).trans (Nat.mul_le_mul_left _ h)
  have r : Fits b L Rᶜ := fun x hx => off_fit b R _ hx.2
  have bound := behind f.exact.cycle.cycle (show Fits c (part c R) R from inside_fit c R) r
    (fun _ t q => mem_compl.mp q t)
  change height (part c R) ≤ 1
  omega

end Frame
end

-- StTurn
/-! An opposite three-space forces the second full ruling. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

def Bound (a b : M →ₗ[F] (I → F)) :=
  ∀ {v : V} {Q : Submodule F V} {R : Finset I}, v ≠ 0 → finrank F Q = 3 →
    IsSupport ((b.comp (ruling v)).domRestrict Q) R → R.card = 17 →
    4 ≤ finrank F (away a R)

theorem second_full (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (bound : Bound (a.comp transpose4) (c.comp transpose4))
    (t : T.card ≤ 17) (h : height (part c T) ≤ 1)
    (d : 3 ≤ finrank F (part c T)) :
    height (away a T) ≤ 1 ∧ 4 ≤ finrank F (away a T) := by
  let L := rev (part c T)
  have ld : 3 ≤ finrank F L := by unfold L; rw [dim_rev]; exact d
  obtain ⟨Z,p,k⟩ := take_dim L ld
  obtain ⟨v,nv,Q,q,m⟩ := row_rep Z ((width_mono p).trans h) (by omega)
  let r := ((c.comp transpose4).comp (ruling v)).domRestrict Q
  let U := univ.filter fun i => ∃ x, r x i ≠ 0
  have loc : IsSupport r U := fun _ => by simp [U]
  have sub : U ⊆ T := by
    intro j h
    obtain ⟨x,nx⟩ := (loc j).mp h
    exact of_not_not fun z => nx (fits_flip (inside_fit c T) _ (p (m x)) _ z)
  have dq := q.trans k
  have low := ((WideGrowth.rules e.reverse.cycle.cycle n) v nv).1.1 Q dq U (on_actual loc)
  have same := eq_of_subset_of_card_le sub (t.trans low)
  have eq := card_le_card sub
  have big := bound nv dq loc (by omega)
  have sm := (ruling_neighbours e.reverse.cycle.cycle nv (P:=Q) (by omega) loc).small_width
  rw [same,ShortPlane.turn_away,dim_rev] at big
  rw [same,ShortPlane.turn_away] at sm
  exact ⟨show width (rev (away a T)) ≤ 1 by omega,big⟩
end

-- StConflict
/-! If the two full rulings meet in one word, its product cannot see all the local columns. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

namespace Frame

theorem conflict (f : Frame a b c u P S T)
    (bound : Bound (a.comp transpose4) (c.comp transpose4)) (D : Finset T)
    (t : (Dᶜ.image Subtype.val).card ≤ 17)
    (h : height (part c (Dᶜ.image Subtype.val)) ≤ 1)
    (cap : finrank F ((readAt (D.image Subtype.val)).comp c).range ≤ 4) : False := by
  let R := Dᶜ.image Subtype.val
  let J := D.image Subtype.val
  have eq : Rᶜ = S ∪ J := by
    have st := eq_of_subset_of_card_le f.subset (by have := f.off; rw [f.size]; omega)
    rw [st]
    ext i
    by_cases m : i ∈ T
    · let k : T := ⟨i,m⟩
      have same (U : Finset T) : i ∈ U.image Subtype.val ↔ k ∈ U := by
        refine ⟨fun p => ?_,fun p => mem_image.mpr ⟨k,p,rfl⟩⟩
        obtain ⟨x,u,l⟩ := mem_image.mp p
        rwa [← show k = x from Subtype.ext l.symm] at u
      simp only [R,J,mem_compl,mem_union,same,not_not,m,not_true_eq_false,false_or]
    · have zz (U : Finset T) : i ∉ U.image Subtype.val := by
        intro p
        obtain ⟨x,_,rfl⟩ := mem_image.mp p
        exact m x.property
      simp [R,zz,m]
  have g := f.large
  have l := (loss_le c S J).trans cap
  have z := loss_eq c S J
  change height (part c R) ≤ 1 at h
  change R.card ≤ 17 at t
  have d : 3 ≤ finrank F (part c R) := by rw [part,eq]; omega
  have q := ((WideGrowth.rules f.exact.cycle f.n).thin
    (show Fits c (part c R) R from inside_fit c R) (.inr h)).2.2
  have cl : finrank F (part c R) ≤ 3 := by omega
  obtain ⟨ht,big⟩ := second_full f.exact f.n bound t h d
  obtain ⟨x,m,r,nx⟩ := meet f.width_small f.full.ge ht big
  have sup : away c S ⊔ away c J = ⊤ := by
    have narrow : away c S ⊓ away c J ≤ part c R := by
      rw [part,eq]
      intro y hy
      apply away_iff.mpr
      exact fun i mi => (mem_union.mp mi).elim (away_iff.mp hy.1 i) (away_iff.mp hy.2 i)
    have := (Submodule.finrank_mono narrow).trans cl
    have := Submodule.finrank_sup_add_finrank_inf_eq (away c S) (away c J)
    have dim := ((readAt J).comp c).finrank_range_add_finrank_ker
    rw [matrix_dim] at dim
    change finrank F ((readAt J).comp c).range + finrank F (away c J) = 16 at dim
    change finrank F ((readAt J).comp c).range ≤ 4 at cap
    apply Submodule.eq_top_of_finrank_eq
    have ub := (away c S ⊔ away c J : Space).finrank_le
    rw [matrix_dim] at ub ⊢
    omega
  apply nx
  apply no_lift f.exact f.nonzero f.along.killed sup
  intro i off
  by_cases mi : i ∈ S
  · exact away_iff.mp m i mi
  exact away_iff.mp r i (of_not_not fun y => (mem_union.mp
    (show i ∈ S ∪ J by rw [← eq]; exact mem_compl.mpr y)).elim mi off)

end Frame
end

end Audit43.Binary.Eight.Early.Weak.Seventeen
end

-- StLast
/-! No starting estimate on ruling planes is needed at seventeen. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.Weak.Seventeen
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

namespace Frame
theorem impossible (f : Frame a b c u P S T)
    (bound : Bound (a.comp transpose4) (c.comp transpose4)) : False := by
  have l : T.card = 25 := le_antisymm f.short f.long
  have low := relations_low c T
  have hi := relations_high f.unguarded
  have nine := f.nine
  obtain ⟨_,_,_,_,_,_,d⟩ := systematic f.active (relations c T)
  have q := exact_split f.active (J:=relations c T) (by omega)
  have inc : pieces (labels a S T) (relations c T) ≤ relations c T :=
    Submodule.span_le.mpr fun _ e => e.1
  have eq := Submodule.eq_of_le_of_finrank_le (q.trans inc) (by omega)
  rw [eq] at q
  have beq : beta b P T = relations c T :=
    Submodule.eq_of_le_of_finrank_le (f.all_allowed.trans eq.le) (by
      unfold beta
      rw [f.projected]
      omega)
  have dist (x) (m : x ∈ relations c T) (z : x ≠ 0) (s) (t : onSet s x) : 4 ≤ s.card := by
    have p : 1 ≤ finrank F (confined (relations c T) s) := by
      apply Nat.pos_of_ne_zero
      intro h
      exact z ((Submodule.finrank_eq_zero.mp h).le
        (show x ∈ confined (relations c T) s from confine_iff.mpr ⟨m,t⟩))
    rw [← beq] at m
    have := f.large_message m z t
    omega
  have have_big : ∃ i : T, 2 ≤ finrank F (confined (relations c T) (group (labels a S T) i)) := by
    by_contra! none
    have m := consume q (fun x h z => dist x h z (used x) (fun i k => of_not_not fun y =>
      k (mem_filter.mpr ⟨mem_univ _,y⟩))) ∅ (by simp) (fun i _ => by have := none i; omega)
    have z : confined (relations c T) ∅ = ⊥ := by
      apply bot_unique
      intro x m
      exact funext (fun i => (confine_iff.mp m).2 i (notMem_empty _))
    rw [z,finrank_bot,card_empty,Fintype.card_coe,l] at m
    omega
  obtain ⟨i,di⟩ := have_big
  have rate := rate_four (U:=group (labels a S T) i)
    (fun x hx => dist x (confine_iff.mp hx).1) (fun _ hx => (confine_iff.mp hx).2) di
  have L : (group (labels a S T) i).card ≤ finrank F (confined (relations c T) (group (labels a S T) i)) +
      finrank F (away c (rest a S i)) := Fifteen.Frame.split_limit q i
  have ruler : 4 ≤ finrank F (away c (rest a S i)) →
      T.card ≤ (group (labels a S T) i).card + 17 := (f.ruling_caps i).2.2
  have := f.groups i
  have d8 : (group (labels a S T) i).card = 8 := by omega
  have d4 : 4 ≤ finrank F (confined (relations c T) (group (labels a S T) i)) := by
    have := (f.ruling_caps i).1
    omega
  have t := rest_size a S i
  unfold rest at t
  apply f.conflict bound (group (labels a S T) i) (by omega)
    (f.restricted_line _ (by rwa [beq]))
  have := group_rank c (group (labels a S T) i)
  omega
end Frame

theorem no_full (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (size : S.card = 17)
    (g : finrank F (away a S) = 4)
    (bound : Bound (a.comp transpose4) (c.comp transpose4)) : False := by
  let T := univ.filter fun i => ∃ x : away a S, a x.val i ≠ 0
  have t : IsSupport (a.domRestrict (away a S)) T := fun i => by simp [T]
  exact (Frame.mk e n hu dp s size g t (supports SquareGrowth.sq22 e n).2.2).impossible bound

end Audit43.Binary.Eight.Early.Weak.Seventeen
end
