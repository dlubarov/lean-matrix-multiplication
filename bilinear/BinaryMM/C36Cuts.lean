import BinaryMM.C35Messages

/-!
# 36. The restrictions on a flag
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- CutGroup
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem Setting.square_three (r : Setting a b c) (f : Fits a H S)
    (w : width H ≤ 2) (ht : height H ≤ 2) (d : 3 ≤ finrank F H) : 15 ≤ S.card := by
  obtain ⟨T,t,p⟩ := trim f
  have q : Fits a H T := fun _ m => on_actual t ⟨_,m⟩
  have lo := small_square r.exact r.n q w ht d
  have := (rectangle H).trans (Nat.mul_le_mul_left _ ht)
  have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
  obtain ⟨pb,pc⟩ := (block_table r.exact r.n).2
  obtain ⟨v,s⟩ := neighbour_caps r.exact q
  have one := (pb _ _ (off_fit b T) (.inr (by omega))).seventh
  have two := (pc _ _ (off_fit c T) (.inl (by omega))).seventh
  rw [card_compl] at one two
  obtain ⟨k,y,j⟩ := flipped_rate d (by omega) (by omega)
  have := actual_cost r.exact y t
  have := card_le_card p
  have := r.n
  have := j.2.2.2.2.1
  omega

theorem Setting.group_cap (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : 4 ≤ finrank F H)
    (i : S) (big : 8 ≤ (group (front a H S) i).card) :
    finrank F (away c ((group (front a H S) i)ᶜ.image Subtype.val)) ≤ 4 := by
  let f := front a H S
  let R := (group f i)ᶜ.image Subtype.val
  let l := (LinearMap.proj i).comp f
  let L := l.ker.map H.subtype
  have fit : Fits a L R := by
    rintro _ ⟨y,hy,rfl⟩ j no
    by_cases m : j ∈ S
    · let k : S := ⟨j,m⟩
      have same : Same f i k := by
        by_contra miss
        exact no (mem_image.mpr ⟨k,mem_compl.mpr fun q => miss (mem_filter.mp q).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact on_actual s y j m
  have dim : 3 ≤ finrank F L := by
    unfold L
    rw [Submodule.finrank_map_subtype_eq]
    have ul : finrank F l.range ≤ 1 := l.range.finrank_le.trans_eq (Module.finrank_self _)
    have q := d.trans (l.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_right ul _))
    exact Nat.le_of_add_le_add_left (show 1+3 ≤ 1+finrank F l.ker from q)
  have narrow : width L ≤ 2 := (width_mono (H.map_subtype_le _)).trans w
  have high : 3 ≤ height L := by
    by_contra! low
    have := r.square_three fit narrow (by omega) dim
    unfold R f at this
    rw [card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe] at this
    omega
  have := (neighbour_caps r.exact fit).2
  exact (rectangle _).trans (Nat.mul_le_mul (show width (away c R) ≤ 1 by omega)
    (Eighteen.area _).2)
end

-- CutMarks
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem singleton_tag {x : H} (nx : x ≠ 0) (low : rk x.val ≤ 1) :
    ∃ v y : V, v ≠ 0 ∧ y ≠ 0 ∧ x.val = ruling v y ∧ v ∈ Out (rev H) := by
  have n : x.val ≠ 0 := fun e => nx (Subtype.ext e)
  have p : 0 < finrank F (lineOf x.val) := by rw [lineOf,finrank_span_singleton n]; decide
  obtain ⟨v,nv,P,d,h⟩ := row_rep (lineOf x.val) low p
  have inst : Nontrivial P := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
  obtain ⟨y,ny⟩ := exists_ne (0:P)
  have eq : x.val = ruling v y.val := by
    refine ((on_line (h y)).resolve_left ?_).symm
    intro z
    apply ny
    apply ruling_inj nv P
    rw [map_zero]
    exact z
  have nz : y.val ≠ 0 := fun e => ny (Subtype.ext e)
  refine ⟨v,y.val,nv,nz,eq,?_⟩
  obtain ⟨j,mj⟩ := Function.ne_iff.mp nz
  have one := (binary_scalar _).resolve_left mj
  have u := values (rev H) ⟨transpose4 x.val,rev_mem x.property⟩ (unit j)
  change mv (transpose4 x.val) (unit j) ∈ Out (rev H) at u
  have e : transpose4 x.val = ruling y.val v := by rw [eq]; ext; exact mul_comm _ _
  rw [e,mv_simple] at u
  simpa [dot,unit,one] using u

theorem count_rows (w : width H ≤ 2) (v : Fin 4 → V)
    (p : ∀ i, v i ≠ 0) (f : ∀ i, v i ∈ Out (rev H)) :
    ∃ i j, i ≠ j ∧ v i = v j := by
  obtain ⟨inst,_⟩ := binary_size (Out (rev H))
  let z : Fin 4 → pts (Out (rev H)) := fun i => ⟨⟨v i,f i⟩,mem_pts.mpr
    fun t => p i (congrArg Subtype.val t)⟩
  by_contra! bad
  have inj : Function.Injective z := fun i j e => by
    by_contra ne
    exact bad _ _ ne (congrArg (fun t => t.val.val) e)
  have t := Fintype.card_le_of_injective z inj
  rw [Fintype.card_fin,Fintype.card_coe] at t
  have z := pts_count (X:=Out (rev H))
  rw [out_dim,height,rev_rev] at z
  have := Nat.pow_le_pow_right (by decide : 0 < 2) w
  omega

theorem Setting.force_plane (r : Setting a b c) (w : width H ≤ 2)
    (x : Fin 4 → H) (ind : Function.Injective x) (n : ∀ i, x i ≠ 0)
    (light : ∀ i, weight a (x i).val ≤ 7)
    (pairs : ∀ i j, i ≠ j → ∃ T : Finset I, T.card ≤ 12 ∧
      onSet T (a (x i).val) ∧ onSet T (a (x j).val)) : False := by
  have low (i) : rk (x i).val ≤ 1 := by
    have := (test_budget r.exact.cycle (x i).val).1
    have := light i
    omega
  choose v y nv ny eq m using fun i => singleton_tag (n i) (low i)
  obtain ⟨i,j,ne,u⟩ := count_rows w v nv m
  obtain ⟨T,small,l,r'⟩ := pairs i j ne
  let Q := (part a T).comap (ruling (v i))
  have inc : y i ∈ Q := by
    apply Submodule.mem_comap.mpr
    rw [← eq]
    exact away_iff.mpr (fun i m => l i (mem_compl.mp m))
  have inc' : y j ∈ Q := by
    apply Submodule.mem_comap.mpr
    rw [u,← eq]
    exact away_iff.mpr (fun i m => r' i (mem_compl.mp m))
  have diff : y i ≠ y j := by
    intro e
    apply ne; apply ind; apply Subtype.ext
    rw [eq,eq,e,u]
  obtain ⟨P,p,d⟩ := take_dim Q (two_members (ny i) (ny j) diff inc inc')
  have := (r.left.planes _ (nv i)).1 P d T (fun z => inside_fit a _ _ (p z.property))
  omega
end

-- CutFourWords
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem Setting.four_disjoint (r : Setting a b c) (w : width H ≤ 2)
    (d : finrank F H = 4) (fit : Fits a H S) (len : S.card ≤ 22)
    (Q : Fin 4 → Finset S) (big : ∀ i, 5 ≤ (Q i).card)
    (dis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (p : Fin 4 → S) (same : ∀ i, ∀ j ∈ Q i, Same (front a H S) (p i) j) : False := by
  let D : H →ₗ[F] V := LinearMap.pi fun i => (LinearMap.proj (p i)).comp (front a H S)
  let R (W : Finset (Fin 4)) := S \ (W.biUnion Q).image Subtype.val
  have Eighteen.area (W : Finset (Fin 4)) : (R W).card + 5*W.card ≤ S.card := by
    have sub : (W.biUnion Q).image Subtype.val ⊆ S := by
      intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact j.property
    have y : ∑ _ ∈ W, 5 ≤ ∑ i ∈ W, (Q i).card := sum_le_sum (fun i _ => big i)
    rw [sum_const,smul_eq_mul] at y
    have q := card_le_card sub
    unfold R
    rw [card_sdiff_of_subset sub]
    rw [card_image_of_injective _ Subtype.val_injective,card_biUnion (fun i _ j _ => dis i j)] at q ⊢
    rw [Nat.mul_comm 5]
    omega
  have miss (x : H) (W : Finset (Fin 4)) (z : ∀ i ∈ W, D x i = 0) :
      onSet (R W) (a x.val) := by
    intro i hi
    by_cases m : i ∈ S
    · obtain ⟨j,t,rfl⟩ := mem_image.mp (show i ∈ (W.biUnion Q).image Subtype.val from
        of_not_not fun b => hi (mem_sdiff.mpr ⟨m,b⟩))
      obtain ⟨k,q,h⟩ := mem_biUnion.mp t
      exact ((same _ _ h) x).symm.trans (z k q)
    exact fit _ x.property _ m
  have few (x : H) (W : Finset (Fin 4)) (z : ∀ i ∈ W, D x i = 0) :
      weight a x.val ≤ (R W).card := by
    apply card_le_card
    intro i hi
    exact of_not_not fun n => one_ne_zero ((mem_filter.mp hi).2.symm.trans (miss x W z i n))
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    by_contra n
    have dist := few x univ (by simp [eq])
    have u := Eighteen.area univ
    rw [card_univ,Fintype.card_fin] at u
    have low := ((block_table r.exact r.n).1 _ _ (fits a x.val)
      (.inl ((width_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr x.property)).trans w))).first
    rw [lineOf,finrank_span_singleton (show x.val ≠ 0 from fun h => n (Subtype.ext h))] at low
    unfold weight at dist
    omega
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (d.trans vdim.symm)).mp inj
  choose x hx using fun i => sur (Pi.single i 1)
  have distinct : Function.Injective x := by
    intro i j e
    by_contra ne
    have z := congrFun ((hx i).symm.trans ((congrArg D e).trans (hx j))) i
    simp [ne] at z
  have nz (i) : x i ≠ 0 := by
    intro eq
    have z := hx i
    rw [eq,map_zero] at z
    have := congrFun z i
    simp at this
  apply r.force_plane w x distinct nz
  · intro i
    have b := Eighteen.area (univ.erase i)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
    exact (few (x i) (univ.erase i) (fun k m => by
      rw [hx,Pi.single_eq_of_ne (mem_erase.mp m).1])).trans (by omega)
  intro i j ne
  let W := (univ.erase i).erase j
  have b := Eighteen.area W
  unfold W at b
  rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  refine ⟨R W,by unfold W; omega,miss (x i) W ?_,miss (x j) W ?_⟩
  · intro k m
    rw [hx,Pi.single_eq_of_ne (mem_erase.mp (mem_erase.mp m).2).1]
  intro k m
  rw [hx,Pi.single_eq_of_ne (mem_erase.mp m).1]
end

-- CutOutside
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

omit [FiniteDimensional F X] in
theorem full_sides {r : X →ₗ[F] (T → F)} {L : Submodule F (T → F)}
    (act : Active r) (slack : finrank F (Binary.allowed r L) ≤ finrank F (pieces r L) + 1)
    (i : T) :
    finrank F (Binary.allowed r L) ≤ finrank F (confined L (group r i)) +
      finrank F (confined L (group r i)ᶜ) := by
  let U := group r i
  let J := pieces r L
  have j : J ≤ L := Submodule.span_le.mpr fun _ m => m.1
  have le : J ≤ pieces r J := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,t,z⟩
    exact Submodule.subset_span ⟨Submodule.subset_span ⟨m,t,z⟩,t,z⟩
  by_cases q : confined L Uᶜ ≤ J
  · have sub : Binary.allowed r L ≤ J := by
      intro x hx
      have shrink (W : Finset T) (m : W ⊆ Uᶜ) :
          ∃ y ∈ J, ∀ k ∈ W, x k = y k := by
        induction W using Finset.induction_on with
        | empty => exact ⟨0,J.zero_mem,by simp⟩
        | @insert k W _ ih =>
          obtain ⟨mk,m'⟩ := insert_subset_iff.mp m
          obtain ⟨y,my,z⟩ := ih m'
          have ne : ¬ Same r i k := fun h => mem_compl.mp mk (mem_filter.mpr ⟨mem_univ _,h⟩)
          obtain ⟨u,ui,uk⟩ := Binary.separate act ne
          have mxy : x-y ∈ Binary.allowed r L := (Binary.allowed r L).sub_mem hx
            (Fifteen.piece_allowed my)
          have add : r u * (x-y) ∈ J := by
            apply q
            refine confine_iff.mpr ⟨mxy u,?_⟩
            intro t mt
            have h : Same r i t := (mem_filter.mp (show t ∈ U from of_not_not fun z => mt (mem_compl.mpr z))).2
            simp [← h u,ui]
          refine ⟨_,J.add_mem add my,?_⟩
          intro t mt
          rcases mem_insert.mp mt with rfl|h
          · simp [uk]
          simp [z t h]
      obtain ⟨y,m,h⟩ := shrink Uᶜ (Subset.refl _)
      obtain ⟨u,p⟩ := act i
      have xy : x-y ∈ Binary.allowed r L := (Binary.allowed r L).sub_mem hx
        (Fifteen.piece_allowed m)
      have o (k) (n : k ∉ U) : (x-y) k = 0 := sub_eq_zero.mpr (h k (mem_compl.mpr n))
      have eq : r u * (x-y) = x-y := by
        funext t
        rw [Pi.mul_apply]
        by_cases l : t ∈ U
        · have g : Same r i t := (mem_filter.mp l).2
          rw [← g u,(binary_scalar _).resolve_left p,one_mul]
        rw [o t l,mul_zero]
      have d : x-y ∈ J := group_sub i (confine_iff.mpr ⟨eq ▸ xy u,o⟩)
      exact sub_add_cancel x y ▸ J.add_mem d m
    exact (Submodule.finrank_mono sub).trans (piece_sides (r:=r) (J:=L) i)
  have strict : confined J Uᶜ < confined L Uᶜ :=
    lt_of_le_not_ge (inf_le_inf j le_rfl) (fun h => q (h.trans inf_le_left))
  have p := Submodule.finrank_lt_finrank_of_lt strict
  have b := Submodule.finrank_mono (show confined J U ≤ confined L U from inf_le_inf j le_rfl)
  have z := (Submodule.finrank_mono le).trans (piece_sides (r:=r) (J:=J) i)
  change finrank F J ≤ finrank F (confined J U) + finrank F (confined J Uᶜ) at z
  change finrank F (Binary.allowed r L) ≤ finrank F J + 1 at slack
  change _ ≤ finrank F (confined L U) + finrank F (confined L Uᶜ)
  omega
end

-- CutLocal
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem five_rate {D : Submodule F (I → F)} {U : Finset I}
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 5 ≤ s.card)
    (fit : ∀ x ∈ D, onSet U x) :
    (2 ≤ finrank F D → 8 ≤ U.card) ∧ (3 ≤ finrank F D → 10 ≤ U.card) := by
  have one : Lower D.subtype 1 5 := by
    intro P k t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have two : Lower D.subtype 2 8 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-5) at b; omega)
  have three : Lower D.subtype 3 10 :=
    next_lower two (by intro m a b; change m ≤ 7*(m-8) at b; omega)
  constructor
  · intro d
    obtain ⟨L,_,k⟩ := take_dim (⊤ : Submodule F D) (n:=2) (by rw [finrank_top];exact d)
    exact two L k U (fun x => fit _ x.val.property)
  intro d
  obtain ⟨L,_,k⟩ := take_dim (⊤ : Submodule F D) (n:=3) (by rw [finrank_top];exact d)
  exact three L k U (fun x => fit _ x.val.property)

theorem Setting.singleton (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : 4 ≤ finrank F H)
    (many : 5 ≤ finrank F (Binary.allowed (front a H S) (relations c S)))
    (few : finrank F (relations c S) ≤ 6)
    (dist : ∀ x ∈ Binary.allowed (front a H S) (relations c S), x ≠ 0 →
      ∀ s, onSet s x → 5 ≤ s.card)
    (i : S) :
    finrank F (confined (relations c S) (group (front a H S) i)) ≤ 1 := by
  let L := relations c S
  let u := front a H S
  let U := group u i
  let D := confined L U
  have ds (x) (m : x ∈ D) (nz : x ≠ 0) :=
    dist x (local_allowed m.1 i (fun j n => (confine_iff.mp m).2 j
      (fun h => n (mem_filter.mp h).2))) nz
  by_contra! high
  have rate := five_rate ds (fun x m => (confine_iff.mp m).2)
  have hi : U.card ≤ 9 := (small_groups r.exact r.n s sm w d i).1
  have big : 8 ≤ U.card := rate.1 high
  have upper : finrank F (away c (Uᶜ.image Subtype.val)) ≤ 4 := r.group_cap s sm w d i big
  have rest := group_rank c Uᶜ
  rw [card_compl,Fintype.card_coe] at rest
  have rank := ((readAt (Uᶜ.image Subtype.val)).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at rank
  have act : Active u := fun i => (s i).mp i.property
  have split := full_sides (L:=L) act (one_defect act (by unfold L u;omega)) i
  unfold away at upper
  change finrank F (confined L Uᶜ) + _ ≤ _ at rest
  change finrank F (Binary.allowed u L) ≤ finrank F D + finrank F (confined L Uᶜ) at split
  change 5 ≤ finrank F (Binary.allowed u L) at many
  omega
end

-- CutDisjoint
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

omit [FiniteDimensional F X] in
theorem get_groups {h : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}
    (many : 4 ≤ finrank F (pieces h L))
    (single : ∀ i, finrank F (confined L (group h i)) ≤ 1)
    (dist : ∀ x ∈ Binary.allowed h L, x ≠ 0 → ∀ s, onSet s x → 5 ≤ s.card) :
    ∃ (Q : Fin 4 → Finset I) (p : Fin 4 → I),
      (∀ i, 5 ≤ (Q i).card) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) ∧
      ∀ i, ∀ j ∈ Q i, Same h (p i) j := by
  let U := (piecesWords h L).toFinset
  have size : 4 ≤ U.card := many.trans (piece_size (J:=L) (r:=h))
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin 4) ≤ Fintype.card U by rw [Fintype.card_fin,Fintype.card_coe];exact size)
  let Q (i : Fin 4) := used (v i).val
  have small (i) : (v i).val ∈ piecesWords h L := Set.mem_toFinset.mp (v i).property
  have dis (i j) (ne : i ≠ j) : Disjoint (Q i) (Q j) :=
    different single (small i) (small j) (fun eq => ne (v.injective (Subtype.ext eq)))
  have low (i) : 5 ≤ (Q i).card :=
    dist _ (piece_allowed (piece_mem (small i))) (small i).2.1 _
      (confine_iff.mp (piece_on (small i))).2
  choose p z using fun i => (small i).2.2
  refine ⟨Q,p,low,dis,?_⟩
  intro i j m
  by_contra bad
  exact (mem_filter.mp m).2 (z i j (fun t => bad (mem_filter.mp t).2))

theorem Setting.pieces_bound (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : finrank F H = 4)
    {L : Submodule F (S → F)}
    (many : 4 ≤ finrank F (pieces (front a H S) L))
    (single : ∀ i, finrank F (confined L (group (front a H S) i)) ≤ 1)
    (dist : ∀ x ∈ Binary.allowed (front a H S) L, x ≠ 0 → ∀ s, onSet s x → 5 ≤ s.card) :
    False := by
  obtain ⟨Q,p,low,dis,z⟩ := get_groups many single dist
  have fit : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  exact r.four_disjoint w d fit sm Q low dis p z
end

-- CutBreak
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

variable {J : Finset I} {x : M}

namespace Core
variable (g : Core a b c u P S J x)
include g

theorem impossible : False := by
  let R := tail S J
  let H := part a R
  let h := front a H R
  let L := relations c R
  have length : R.card = 22 := g.len
  have active : Active h := g.local_board.act
  have many : 5 ≤ finrank F (Binary.allowed h L) := by
    unfold L h H R
    rw [←g.allowed_eq]
    have := g.b_small
    have := g.local_board.dim
    omega
  have few : finrank F L ≤ 6 := by
    have t : 16 + finrank F L ≤ R.card := relations_high g.full_c
    omega
  have top := one_defect (J:=L) active (by omega)

  have single : ∀ i, finrank F (confined L (group h i)) ≤ 1 :=
    g.env.singleton g.actual length.le g.narrow.le g.four.ge many few g.distance
  have q : 4 ≤ finrank F (pieces h L) := by omega
  exact g.env.pieces_bound g.actual length.le g.narrow.le g.four q single g.distance

end Core

theorem Pair.lower_nine (f : Pair a b c u P S) (r : Strong a b c)
    {x : M} (m : x ∈ intoP P) {J : Finset I}
    (go : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0) (j : J.Nonempty) :
    9 ≤ J.card := by
  have n := f.distance m J go j
  have := f.thirteen
  have z : J.card ≠ 7 := fun h => (Core.mk r f m go h).impossible
  have y : J.card ≠ 8 := f.not_eight r (Joint.single m go)
  rw [f.thirteen] at n
  omega
end

-- CutKeep
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board
namespace Pair
variable (f : Pair a b c u P S)
include f

theorem near_off (r : Strong a b c) (p : T ⊆ Sᶜ) (s : 21 ≤ T.card) :
    intoP P ⊓ away b T = ((ruling u).domRestrict P).range := by
  have k := zero_messages f.exact f.nonzero f.supp f.three.ge
  rw [← k]
  apply le_antisymm _ (inf_le_inf le_rfl (off_le b p))
  intro x y
  refine ⟨y.1,away_iff.mpr ?_⟩
  intro i mi
  by_contra h
  let J := univ.filter fun j => j ∉ S ∧ b x j ≠ 0
  have go (i) : i ∈ J ↔ i ∉ S ∧ b x i ≠ 0 := by simp [J]
  have lo := f.lower_nine r y.1 go ⟨i,(go i).mpr ⟨mem_compl.mp mi,h⟩⟩
  have sub : J ⊆ Sᶜ \ T := by
    intro j hj
    obtain ⟨a,b⟩ := (go j).mp hj
    exact mem_sdiff.mpr ⟨mem_compl.mpr a,fun z => b (away_iff.mp y.2 j z)⟩
  have z := card_le_card sub
  rw [card_sdiff_of_subset p,card_compl] at z
  have := f.n
  have := f.thirteen
  omega

theorem still_two (r : Strong a b c) (p : T ⊆ Sᶜ) (s : 21 ≤ T.card)
    (w : width H = 2) (fit : Fits a H T) :
    finrank F (away b T) = 2 := by
  have sub : H ≤ away a S := by
    have h := (in_short fit).trans (part_le a p)
    rwa [part,compl_compl] at h
  have m := packed_off f.exact fit
  rw [f.packed sub w] at m
  have t := f.near_off r p s
  rw [inf_eq_right.mpr m] at t
  rw [t,LinearMap.finrank_range_of_inj (ruling_inj f.nonzero P),f.dim]

theorem small_four (r : Strong a b c) (p : T ⊆ Sᶜ)
    (d : 4 ≤ finrank F (part a T)) : 23 ≤ T.card := by
  by_contra! short
  obtain ⟨U,t,z⟩ := trim (inside_fit a T)
  have eq : part a T = part a U := le_antisymm
    (in_short (show Fits a (part a T) U from fun x hx => on_actual t ⟨x,hx⟩)) (part_le a z)
  change IsSupport (a.domRestrict (part a T)) U at t
  rw [eq] at t d
  have u := z.trans p
  have lo : part a U ≤ away a S := by
    have h := part_le a u
    rwa [part,part,compl_compl] at h
  have w := (width_mono lo).trans f.two.le
  have fit : Fits a (part a U) U := inside_fit a U
  have up := card_le_card z
  have size := f.four fit (.inl w) d
  have h : 3 ≤ height (part a U) := by
    by_contra! l
    have := f.cycle.cycle.no_square fit w (by omega) d
    omega
  have w2 : width (part a U) = 2 := by
    by_contra! l
    have := (f.cycle.cycle.thin fit (.inl (by omega))).2.2.2 d
    omega
  have k := f.still_two r u size w2 fit
  have ct := (neighbour_caps f.exact fit).2
  have cap := (f.cycle.thin (off_fit c U) (.inl (by omega))).2.2.2
  rw [card_compl] at cap
  have n := f.n
  obtain ⟨price,q,y⟩ := flipped_rate (H:=part a U) (by omega) w2 (by omega)
  have m := y.2.2.2.2.2.2.1 d h
  have x := actual_cost f.exact q t
  have b := f.five25 fit (.inl w)
  have hh := (Eighteen.area (part a U)).2
  have g := f.gap t (by omega) w2 (by omega) (by omega)
  omega

end Pair
end

-- CutLarge
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem Setting.large22 (r : Setting a b c) (w : width H ≤ 1)
    (fit : Fits b H S) (d : 2 ≤ finrank F H) :
    22 ≤ S.card + finrank F (away c S) := by
  obtain ⟨L,l,m⟩ := take_dim H d
  obtain ⟨v,nv,Q,q,z⟩ := row_rep L ((width_mono l).trans w) (by omega)
  have dp := q.trans m
  let f := (b.comp (ruling v)).domRestrict Q
  let T := univ.filter fun i => ∃ x, f x i ≠ 0
  have t : IsSupport f T := fun i => by simp [T]
  have sub : T ⊆ S := by
    intro i hi
    obtain ⟨x,hx⟩ := (t i).mp hi
    exact of_not_not fun y => hx (fit _ (l (z x)) i y)
  have := grow_off c sub
  by_cases low : T.card ≤ 14
  · have u := (r.planes nv dp t low).2.2.1
    omega
  have g := ruling_neighbours r.exact nv (P:=Q) (by omega) t
  have p := g.small_width
  have u := ((block_table r.exact r.n).1 _ _ (off_fit a T)
    (.inl (show width (away a T) ≤ 2 by omega))).seventh
  rw [card_compl] at u
  have := r.n
  have := g.budget
  omega

theorem Setting.little_c (r : Setting a b c) (fit : Fits a H T) (h : 3 ≤ height H)
    (high : 20 + finrank F (part a T) < T.card) : finrank F (away c T) ≤ 1 := by
  have lim := (neighbour_caps r.exact fit).2
  have q := r.cycle.large22 (H:=away c T) (by omega) (off_fit c T)
  rw [card_compl] at q
  have := card_le_univ T
  unfold part at high
  have := r.n
  omega

theorem Pair.short_echoes (f : Pair a b c u P S) (r : Strong a b c)
    (sub : T ⊆ Sᶜ) (l : FullFive.Local a b c H T)
    {e : Change (front a H T)} {y : T → F} (m : y ∈ echoes b H T)
    (nz : y ≠ 0) {W : Finset T} (on : onSet W (e.f y)) :
    (T \ Board.original a H T W).card ≤ 20 := by
  obtain ⟨v,rfl⟩ := m
  by_contra! high
  let U := T \ Board.original a H T W
  have h : H ≤ away a S := by
    have p := (in_short l.fits).trans (part_le a sub)
    rwa [part,compl_compl] at p
  have p : pack H v ∈ intoP P := by
    rw [← f.packed h l.width]
    exact LinearMap.mem_range_self _ v
  have q : pack H v ∈ away b U := by
    apply away_iff.mpr
    intro i mi
    obtain ⟨a',b'⟩ := mem_sdiff.mp mi
    by_contra ne
    obtain ⟨k,z,t⟩ := e.left (((readAt T).comp (b.comp (pack H))) v) ⟨i,a'⟩ ne
    have mk : k ∈ W := of_not_not fun no => t (on _ no)
    exact b' (mem_image.mpr ⟨⟨i,a'⟩,mem_biUnion.mpr
      ⟨k,mk,mem_filter.mpr ⟨mem_univ _,fun u => (z u).symm⟩⟩,rfl⟩)
  have mem : pack H v ∈ intoP P ⊓ away b U := ⟨p,q⟩
  rw [f.near_off r (sdiff_subset.trans sub) high,
    ← zero_messages f.exact f.nonzero f.supp f.three.ge] at mem
  exact nz (LinearMap.mem_ker.mp (off_le b sub mem.2))
end

-- CutFive
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board
namespace Pair
variable (f : Pair a b c u P S)
include f

theorem start_bound (r : Strong a b c) (p : T ⊆ Sᶜ)
    (l : Local a b c H T) {m : ℕ} (d : m+3 ≤ finrank F H) :
    Change.LowerStep (Change.start (front a H T)) (echoes b H T) ∅ m := by
  intro e _ y my nz
  let W := Change.hit ∅ (e.f y)
  have n : y ≠ 0 := fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl)
  have on : onSet W (e.f y) := fun i mi => of_not_not fun h =>
    mi (Change.has.mpr ⟨notMem_empty _,h⟩)
  have short := f.short_echoes r p l my n (e:=e) on
  have z := f.small_four r (sdiff_subset.trans p : T \ original a H T W ⊆ Sᶜ)
  have v := Change.tail_size (front a H T) W
  have k := Submodule.finrank_mono (in_short (l.tail_fit W))
  unfold part at z
  have u : Change.readRank (front a H T) W ≤ W.card := by
    have m := ((readAt W).comp (front a H T)).range.finrank_le
    rwa [finrank_pi,Fintype.card_coe] at m
  change m ≤ W.card
  omega

theorem no26 (r : Strong a b c) (p : T ⊆ Sᶜ)
    (s : IsSupport (a.domRestrict H) T) (d : 5 ≤ finrank F H) : 27 ≤ T.card := by
  by_contra! short
  have fit : Fits a H T := fun _ m => on_actual s ⟨_,m⟩
  have h : H ≤ away a S := by
    have z := (in_short fit).trans (part_le a p)
    rwa [part,compl_compl] at z
  have w := (width_mono h).trans f.two.le
  have n := f.n
  have w2 : width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area H).2)
    omega
  have lo := f.five25 fit (.inl w) d
  have high : 3 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  have b' := f.still_two r p (by omega) w2 fit
  have c' := (neighbour_caps f.exact fit).2
  have cc := f.cycle.thin19 (off_fit c T) (.inl (by omega))
  rw [card_compl] at cc
  obtain ⟨k,cost,e⟩ := flipped_rate (H:=H) (by omega) w2 (by omega)
  have l := actual_cost f.exact cost s
  have upper := e.2.2.2.2.2.2.2.1 d
  have bigger := e.2.2.2.2.2.2.2.2.1 d
  have table := ((block_table f.exact n).1 _ _ (inside_fit a T) (.inl
    ((width_mono (part_le a p)).trans (by rw [part,compl_compl]; exact f.two.le)))).sixth
  change 6 ≤ finrank F (part a T) → 27 ≤ T.card at table
  have u := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have len : T.card = 26 := by omega
  have cap := f.little_c fit high (by omega)
  have h4 : height H = 4 := by omega
  have g : Local a b c H T := ⟨f.exact,n,w2,s⟩
  have q := g.run (t:=Local.high26) (weak cost (bigger h4.ge)) len
    (by rw [b']; rfl) (by change _ + 16 ≤ 16; omega)
    (by change _ ≤ 20+6+16+0; omega)
    (fun _ _ => Nat.zero_le _) (fun _ _ _ _ _ z => Bool.false_ne_true z)
  exact q.refined (f.start_bound r p g d) Local.check_high

theorem small_five (r : Strong a b c) (p : T ⊆ Sᶜ)
    (d : 5 ≤ finrank F (part a T)) : 27 ≤ T.card := by
  obtain ⟨U,t,q⟩ := trim (inside_fit a T)
  exact (f.no26 r (q.trans p) t d).trans (card_le_card q)

end Pair
end

-- CutHome
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board
namespace Pair
variable (f : Pair a b c u P S)
include f

theorem live29 (r : Strong a b c) :
    IsSupport (a.domRestrict (away a S)) Sᶜ ∧ Sᶜ.card = 29 := by
  obtain ⟨T,t,p⟩ := trim (off_fit a S)
  have l : Local a b c (away a S) T := ⟨f.exact,f.n,f.two,t⟩
  have w := f.two
  have d := f.six
  have n := f.n
  have len := f.thirteen
  have ht := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ w.le)
  have high := (Eighteen.area (away a S)).2
  have y := ((block_table f.exact n).1 _ _ l.fits (.inl w.le)).sixth d.ge
  have b' := f.still_two r p (by omega) w l.fits
  have u : finrank F (part a T) ≤ 6 := by
    have m := part_le a p
    rw [part,part,compl_compl] at m
    exact (Submodule.finrank_mono m).trans d.le
  have c' := f.little_c l.fits (by omega) (by omega)
  have ca := (neighbour_caps f.exact l.fits).2
  have cc := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  obtain ⟨k,o,g⟩ := flipped_rate (H:=away a S) (by omega) w (by omega)
  have big := g.2.2.2.2.2.2.2.2.2.2.1 d.ge
  have low := g.2.2.2.2.2.2.2.2.2.1 d.ge
  have cost := actual_cost f.exact o t
  have q := card_le_card p
  have v := card_compl S
  have size : 29 ≤ T.card := by
    by_contra! short
    have z : Dense a b c (away a S) T := by
      refine ⟨f.toSetting,t,w,by omega,d,by have := l.dim; omega,?_⟩
      intro x mx nx W fit
      obtain ⟨j,rfl⟩ := mx
      let Y := W.image Subtype.val
      let R := T \ Y
      have k : pack (away a S) j ∈ intoP P ⊓ away b R := by
        refine ⟨?_,away_iff.mpr ?_⟩
        · rw [← f.packed le_rfl w]; exact LinearMap.mem_range_self _ _
        intro i mi
        obtain ⟨a',b'⟩ := mem_sdiff.mp mi
        exact fit ⟨i,a'⟩ (fun y => b' (mem_image.mpr ⟨_,y,rfl⟩))
      by_contra! bad
      have ct : 21 ≤ R.card := by
        have h := card_le_card (show Y ⊆ T from by
          intro i mi; obtain ⟨i,_,rfl⟩ := mem_image.mp mi; exact i.property)
        have h' := card_image_le (s:=W) (f:=Subtype.val)
        unfold R Y at *
        rw [card_sdiff_of_subset (by
          intro i mi; obtain ⟨i,_,rfl⟩ := mem_image.mp mi; exact i.property)]
        omega
      rw [f.near_off r (sdiff_subset.trans p) ct,
        ← zero_messages f.exact f.nonzero f.supp f.three.ge] at k
      exact nx (LinearMap.mem_ker.mp (off_le b p k.2))
    exact z.no28 (by omega)
  have eq := eq_of_subset_of_card_le p (by omega)
  exact ⟨eq ▸ t,by omega⟩

end Pair
end

-- CutLabels
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

structure Home (a b c : M →ₗ[F] (I → F)) (H : Space) (S : Finset I) : Prop
    extends Local a b c H S where
  env : Strong a b c
  frame : ∃ u P, Pair a b c u P Sᶜ
  all : H = part a S
  size : S.card = 29

namespace Home
variable (g : Home a b c H S)
include g

theorem six : finrank F H = 6 := by
  obtain ⟨_,_,f⟩ := g.frame
  rw [g.all]; exact f.six

theorem backwards : finrank F (away b S) = 2 := by
  obtain ⟨_,_,f⟩ := g.frame
  exact f.still_two g.env (by simp) (by rw [g.size]; decide) g.width g.fits

theorem forwards : finrank F (away c S) ≤ 1 := by
  obtain ⟨_,_,f⟩ := g.frame
  have q := f.small_c
  rw [part,compl_compl] at q
  exact q

theorem tall : 3 ≤ height H := by
  have := (rectangle H).trans (Nat.mul_le_mul_right _ g.width.le)
  have := g.six
  omega

theorem wide (W : Finset S) :
    width (Change.tail (front a H S) W) ≤ 2 ∧
    finrank F (Change.tail (front a H S) W) ≤ 2 * height (Change.tail (front a H S) W) := by
  have w := (width_mono (Change.tail_le (front a H S) W)).trans g.width.le
  exact ⟨w,(rectangle _).trans (Nat.mul_le_mul_right _ w)⟩

theorem cap (W : Finset S) (fit : T = S \ original a H S W) :
    (4 ≤ finrank F (Change.tail (front a H S) W) → 23 ≤ T.card) ∧
    (5 ≤ finrank F (Change.tail (front a H S) W) → 27 ≤ T.card) := by
  obtain ⟨_,_,f⟩ := g.frame
  subst T
  have n := Submodule.finrank_mono (in_short (g.tail_fit W))
  have p : S ⊆ (Sᶜ)ᶜ := by simp
  exact ⟨fun t => f.small_four g.env (sdiff_subset.trans p) (t.trans n),
    fun t => f.small_five g.env (sdiff_subset.trans p) (t.trans n)⟩

theorem mult : Multiplicity a H S 2 := by
  intro i
  have z := (g.cap {i} rfl).2
  have n := g.six
  have w := Change.tail_size (front a H S) {i}
  have m : Change.readRank (front a H S) {i} ≤ 1 := by
    have v := ((readAt {i}).comp (front a H S)).range.finrank_le
    rwa [finrank_pi,Fintype.card_coe,card_singleton] at v
  have h := (Dense.length (a:=a) (H:=H) {i}).1
  rw [clusters,singleton_biUnion] at h
  have := g.size
  omega

theorem initial :
    Change.LowerStep (Change.start (front a H S)) (echoes b H S) ∅ 5 := by
  intro e _ y my nz
  let W := Change.hit ∅ (e.f y)
  have n : y ≠ 0 := fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl)
  have on : onSet W (e.f y) := fun i mi => of_not_not fun h =>
    mi (Change.has.mpr ⟨notMem_empty _,h⟩)
  obtain ⟨_,_,f⟩ := g.frame
  have short := f.short_echoes g.env (by simp) g.toLocal my n (e:=e) on
  have l := (original_size W g.mult).2
  rw [original,card_image_of_injective _ Subtype.val_injective] at l
  have z := (Dense.length (a:=a) (H:=H) W).1
  have := g.size
  change 5 ≤ W.card
  omega

end Home
end

-- CutWorn
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem covered (W : Finset S) :
    away a (Sᶜ ∪ original a H S W) ≤ Change.tail (front a H S) W := by
  intro x m
  have p : x ∈ H := by rw [g.all]; exact off_le a subset_union_left m
  refine Change.tail_iff.mpr ⟨⟨x,p⟩,rfl,?_⟩
  intro i mi
  exact away_iff.mp m _ (mem_union_right _ (mem_image.mpr ⟨i,
    mem_biUnion.mpr ⟨i,mi,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩,rfl⟩))

theorem worn (W : Finset S) (small : W.card ≤ 2) (fit : Fits c K (Sᶜ ∪ original a H S W))
    (thin : width K ≤ 1) : finrank F K ≤ 1 := by
  by_contra! large
  have n := g.env.cycle.large22 thin fit large
  have hi := Submodule.finrank_mono (g.covered W)
  have cap := card_union_le Sᶜ (original a H S W)
  rw [card_compl] at cap
  have m := (original_size W g.mult).2
  have t := (g.cap W rfl).2
  have l := (Dense.length (a:=a) (H:=H) W).1
  have u : (original a H S W).card = (clusters a H S W).card :=
    card_image_of_injective _ Subtype.val_injective
  have dim := Submodule.finrank_mono (Change.tail_le (front a H S) W)
  have := g.size
  have := g.env.n
  have := g.six
  omega

theorem separate (e : Change (front a H S)) (W : Finset S) :
    height (Change.tail (front a H S) W) +
      width (away (e.back ((readAt S).comp c)) Wᶜ) ≤ 4 := by
  exact behind g.env.exact (g.tail_fit W) (fit_back e W) (by
    intro i mi ni
    obtain ⟨inside,out⟩ := mem_sdiff.mp mi
    exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)

theorem drop (e : Change (front a H S)) (W : Finset S) (small : W.card ≤ 2)
    (enough : 5 ≤ height H + finrank F (away (e.back ((readAt S).comp c)) Wᶜ)) :
    height (Change.tail (front a H S) W) < height H := by
  have h := g.separate e W
  have lim := (rectangle (away (e.back ((readAt S).comp c)) Wᶜ)).trans
    (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have high := g.tall
  by_contra! miss
  have := g.worn W small (fit_back e W) (by omega)
  omega

theorem minimize (e : Change (front a H S)) (D : Finset S) (W : Finset S)
    (sub : W ⊆ Dᶜ) :
    e.spent ((readAt S).comp c) D + W.card ≤
      13 + finrank F (away (e.back ((readAt S).comp c)) Wᶜ) := by
  let B := e.back ((readAt S).comp c)
  have d : finrank F (away B D) + D.card = 16 + e.spent ((readAt S).comp c) D := away_rank e D
  have dis : D ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (sub z) m
  have le := grow_off B dis
  have size := card_le_univ W
  rw [Fintype.card_coe] at size
  rw [card_compl,Fintype.card_coe] at le
  have := g.size
  unfold B at *
  omega

end Home
end

-- CutShortened
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

omit g in
theorem nine_rate {D : Submodule F (I → F)} {U : Finset I}
    (dist : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 9 ≤ s.card)
    (fit : ∀ x ∈ D, onSet U x) (len : U.card ≤ 16) : finrank F D ≤ 2 := by
  have one : Lower D.subtype 1 9 := by
    intro Q d R hit
    have inst : Nontrivial Q := (Module.finrank_pos_iff (R:=F) (M:=↥Q)).mp
      (show 0 < finrank F Q by rw [d];decide)
    obtain ⟨y,ny⟩ := exists_ne (0 : Q)
    exact dist _ y.val.property (fun e => ny (Subtype.ext (Subtype.ext e))) _ (hit y)
  have two : Lower D.subtype 2 14 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-9) at b; omega)
  have three : Lower D.subtype 3 17 :=
    next_lower two (by intro m a b; change m ≤ 7*(m-14) at b; omega)
  by_contra! bad
  obtain ⟨Q,_,k⟩ := take_dim (⊤ : Submodule F D) (n:=3) (by rw [finrank_top]; exact bad)
  have := three Q k U (fun x => fit _ x.val.property)
  omega

theorem shortened (p : T ⊆ S) (l : 13 ≤ T.card)
    (w : width K = 2) (fit : Fits a K T) :
    finrank F (away b T) ≤ 4 := by
  obtain ⟨_,_,f⟩ := g.frame
  have sub := packed_off g.env.exact fit
  rw [f.packed (by rw [← show part a S = away a Sᶜ from rfl]
                   exact (in_short fit).trans (part_le a p)) w] at sub
  let X := away b T
  let E := (readAt S).comp b
  let φ := E.domRestrict X
  let D := φ.range
  let U := univ.filter (fun i : S => i.val ∉ T)
  have ds : ∀ x ∈ D, x ≠ 0 → ∀ s, onSet s x → 9 ≤ s.card := by
    rintro _ ⟨x,rfl⟩ nz R hit
    let J := univ.filter fun i => i ∈ S ∧ b x.val i ≠ 0
    have go (i) : i ∈ J ↔ i ∉ Sᶜ ∧ b x.val i ≠ 0 := by simp [J]
    have n : J.Nonempty := by
      have u : φ x ≠ 0 := nz
      obtain ⟨j,m⟩ := Function.ne_iff.mp u
      exact ⟨j.val,mem_filter.mpr ⟨mem_univ _,j.property,m⟩⟩
    have a := f.lower_nine g.env (sub x.property) go n
    have inc : J ⊆ R.image Subtype.val := by
      intro i mi
      obtain ⟨h,k⟩ := (mem_filter.mp mi).2
      refine mem_image.mpr ⟨⟨i,h⟩,of_not_not ?_,rfl⟩
      intro z
      apply k
      change φ x ⟨i,h⟩ = 0
      exact hit _ z
    exact a.trans ((card_le_card inc).trans card_image_le)
  have small : finrank F D ≤ 2 := by
    apply nine_rate (U:=U) ds
    · rintro _ ⟨x,rfl⟩ i mi
      exact away_iff.mp x.property _ (of_not_not fun h => mi (mem_filter.mpr ⟨mem_univ _,h⟩))
    have m : U.image Subtype.val ⊆ S \ T := by
      intro i mi
      obtain ⟨j,mj,rfl⟩ := mem_image.mp mi
      exact mem_sdiff.mpr ⟨j.property,(mem_filter.mp mj).2⟩
    have h := card_le_card m
    rw [card_image_of_injective _ Subtype.val_injective,card_sdiff_of_subset p] at h
    have := g.size
    omega
  have lim : φ.ker.map X.subtype ≤ away b S := by
    rintro _ ⟨x,z,rfl⟩
    exact z
  have hi := Submodule.finrank_mono lim
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (show Function.Injective (X.subtype.domRestrict φ.ker) from fun x y h => Subtype.ext (Subtype.ext h)),g.backwards] at hi
  have eq : finrank F D + finrank F φ.ker = finrank F (away b T) :=
    φ.finrank_range_add_finrank_ker
  omega

end Home
end

-- CutNarrow
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem floor (p : T ⊆ S) (fit : Fits a K T) (h : height K ≤ 1)
    (d : 2 ≤ finrank F K) : 15 ≤ T.card := by
  by_contra! small
  have l := (g.env.cycle.cycle.thin fit (.inr h)).2.1 d
  have w : width K = 2 := by
    have := rectangle K
    have k : K ≤ H := by rw [g.all];exact (in_short fit).trans (part_le a p)
    have u := (width_mono k).trans g.width.le
    have := Nat.mul_le_mul_left (width K) h
    omega
  have low := g.shortened p l w fit
  obtain ⟨L,i,z⟩ := take_dim (rev K) (n:=2) (by rw [dim_rev];exact d)
  obtain ⟨v,nv,Q,q,u⟩ := row_rep L ((width_mono i).trans h) (by omega)
  let m := ((a.comp transpose4).comp (ruling v)).domRestrict Q
  let R := univ.filter fun j => ∃ x, m x j ≠ 0
  have t : IsSupport m R := fun j => by simp [R]
  have sub : R ⊆ T := by
    intro j mj
    obtain ⟨x,hx⟩ := (t j).mp mj
    exact of_not_not fun n => hx (fits_flip fit _ (i (u x)) _ n)
  have y := card_le_card sub
  have r := g.env.back.cycle.planes nv (q.trans z) t (by omega)
  have := grow_off (b.comp transpose4) sub
  rw [← rev_off b T,dim_rev] at this
  omega

theorem tight (e : Change (front a H S)) (W : Finset S)
    (d : 2 ≤ finrank F (Change.tail (front a H S) W)) :
    finrank F (away (e.back ((readAt S).comp c)) Wᶜ) ≤ 8 := by
  let L := away (e.back ((readAt S).comp c)) Wᶜ
  by_contra! many
  have w := g.separate e W
  have l := (rectangle L).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  change 8 < finrank F L at many
  change _ + width L ≤ 4 at w
  have : height (Change.tail (front a H S) W) ≤ 1 := by omega
  have len := g.floor sdiff_subset (g.tail_fit W) this d
  have non := (g.wide W).2
  have h : height (rev L) ≤ 3 := by rw [height,rev_rev]; omega
  have z := fits_flip (fit_back (c:=c) e W)
  have big := g.env.back.cycle.eight_high z
  have fit : (Sᶜ ∪ original a H S W).card ≤ 27 := by
    have p : Sᶜ ∪ original a H S W = (S \ original a H S W)ᶜ := by
      ext; simp; tauto
    rw [p,card_compl]
    have := g.env.n
    omega
  have t := big (by omega) (by rw [dim_rev]; exact Nat.le_of_lt many) h
  have u := t.2.1 (by rw [dim_rev]; exact many)
  rw [dim_rev] at u
  change 20 + finrank F L ≤ _ at u
  omega

end Home
end

-- CutOrbit
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem compress (W : Finset S) (δ : ℕ)
    (loss : ∀ T ⊆ W, T.card = δ+1 → height (Change.tail (front a H S) T) < height H) :
    12 ≤ 2*(height H + δ) + finrank F (Change.tail (front a H S) W) := by
  have u := Change.compressed _ _ _ loss
  have h := Change.tail_size (front a H S) W
  have := g.six
  have := (g.wide W).2
  omega

theorem leave_two (full : height H = 4) (e : Change (front a H S)) (W : Finset S)
    (many : 9 ≤ finrank F (away (e.back ((readAt S).comp c)) Wᶜ)) :
    ∃ T ⊆ W, T.card = 2 ∧ height (Change.tail (front a H S) T) = 4 := by
  by_contra! impossible
  have ma := Eighteen.area H
  have z : finrank F (Change.tail (front a H S) W) ≤ 1 := by
    by_contra! big
    have := g.tight e W big
    omega

  have l := g.compress W 1 (by
    intro T sub len
    have := impossible T sub len
    have := Eighteen.area (Change.tail (front a H S) T)
    omega)
  omega

end Home
end

-- CutRays
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

structure Star (a b c : M →ₗ[F] (I → F)) (H : Space) (S : Finset I)
    (e : Change (front a H S)) (W U : Finset S) : Prop extends Home a b c H S where
  full : height H = 4
  sub : U ⊆ W
  two : U.card = 2
  left : 14 ≤ W.card
  keep : height (Change.tail (front a H S) U) = 4
  many : W.card ≤ finrank F (away (e.back ((readAt S).comp c)) Wᶜ) + 2

namespace Star
variable {e : Change (front a H S)} {W U : Finset S}
  (g : Star a b c H S e W U)
include g

theorem three (i : S) (p : i ∈ W \ U) :
    1 ≤ finrank F (away (e.back ((readAt S).comp c)) (insert i U)ᶜ) := by
  let B := e.back ((readAt S).comp c)
  have le := grow_off B (show Wᶜ ⊆ (insert i U)ᶜ from compl_subset_compl.mpr
      (insert_subset_iff.mpr ⟨(mem_sdiff.mp p).1,g.sub⟩))
  have max := card_le_univ W
  have l := card_le_card (insert_subset_iff.mpr ⟨(mem_sdiff.mp p).1,g.sub⟩)
  rw [card_compl,card_compl,card_insert_of_notMem (mem_sdiff.mp p).2] at le
  rw [card_insert_of_notMem (mem_sdiff.mp p).2] at l
  have := g.two
  have := g.many
  unfold B at le
  omega

theorem drop3 (i : S) (p : i ∈ W \ U) :
    height (Change.tail (front a H S) (insert i U)) < 4 := by
  have := g.three i p
  have := g.separate e (insert i U)
  have := (rectangle (away (e.back ((readAt S).comp c)) (insert i U)ᶜ)).trans
    (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

omit g [Fintype I] in
theorem with_extra {h : H →ₗ[F] (I → F)} {r w s : Finset I}
    (rsub : r ⊆ s) (sub : s ⊆ w)
    (saturated : ∀ i ∈ w, i ∉ r → height (Change.tail h (insert i r)) < height (Change.tail h r)) :
    finrank F (Change.tail h s) + height (Change.tail h w) ≤
      finrank F (Change.tail h w) + height (Change.tail h s) := by
  suffices aux : ∀ t, t ⊆ w → finrank F (Change.tail h s) + height (Change.tail h (s ∪ t)) ≤
      finrank F (Change.tail h (s ∪ t)) + height (Change.tail h s) by
    have y := aux w (Subset.refl _)
    rw [union_eq_right.mpr sub] at y
    exact y
  intro t
  induction t using Finset.induction_on with
  | empty => intro; rw [union_empty]
  | @insert i t hi ih =>
    intro m
    obtain ⟨mi,mt⟩ := insert_subset_iff.mp m
    have k := ih mt
    rw [union_insert]
    by_cases h' : i ∈ s
    · rw [insert_eq_of_mem (mem_union_left t h')]
      exact k
    by_cases eq : Change.tail h (insert i (s ∪ t)) = Change.tail h (s ∪ t)
    · rwa [eq]
    have := Change.tail_spread (rsub.trans subset_union_left) (saturated _ mi (fun z => h' (rsub z))) eq
    have := Change.tail_insert h i (s ∪ t)
    omega

omit g [Fintype I] in
def cutAt (i : I) (s : Finset I) := insert i s

theorem lower3 (i : S) (p : i ∈ W \ U) :
    height (Change.tail (front a H S) (cutAt i U)) < height (Change.tail (front a H S) U) := by
  have t : cutAt i U = insert i U := by ext; simp [cutAt]
  rw [t]
  exact (g.drop3 i p).trans_eq g.keep.symm

theorem limit (i : S) (p : i ∈ W \ U) :
    finrank F (Change.tail (front a H S) (insert i U)) = 3 ∧
    height (Change.tail (front a H S) (insert i U)) = 3 ∧
    Change.readRank (front a H S) (insert i U) = 3 := by
  have q := g.three i p
  have sub := insert_subset_iff.mpr ⟨(mem_sdiff.mp p).1,g.sub⟩
  have z : finrank F (Change.tail (front a H S) W) ≤ 1 := by
    by_contra! big
    have := g.tight e W big
    have := g.left
    have := g.many
    omega
  have low := (g.wide W).2
  have l := g.drop3 i p
  have y := Change.tail_size (front a H S) (insert i U)
  have m := ((readAt (insert i U)).comp (front a H S)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe,card_insert_of_notMem (mem_sdiff.mp p).2,g.two] at m
  change Change.readRank (front a H S) (insert i U) ≤ 3 at m
  have := g.six
  have u : finrank F (Change.tail (front a H S) (insert i U)) ≤
      height (Change.tail (front a H S) (insert i U)) := by
    have b := with_extra (I:=↥S) (h:=front a H S) (r:=U) (s:=insert i U) (w:=W)
      (subset_insert i U) sub (fun j mj nj => g.lower3 j (mem_sdiff.mpr ⟨mj,nj⟩))
    omega
  omega

end Star
end

-- CutBeams
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Star
variable {e : Change (front a H S)} {W U : Finset S}
  (g : Star a b c H S e W U)
include g

theorem word (i : S) (p : i ∈ W \ U) :
    ∃ x : M, x ∈ away (e.back ((readAt S).comp c)) (insert i U)ᶜ ∧
      e.back ((readAt S).comp c) x i = 1 ∧ rk x ≤ 1 := by
  let φ := e.back ((readAt S).comp c)
  let K := away φ (insert i U)ᶜ
  have inst : Nontrivial K := Module.finrank_pos_iff.mp (g.three i p)
  obtain ⟨x,nx⟩ := exists_ne (0 : K)
  have h := g.separate e (insert i U)
  have h' := (g.limit i p).2.1
  have wk : width K ≤ 1 := by unfold K φ; omega
  refine ⟨x.val,x.property,?_,(width_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.property))).trans wk⟩
  apply (binary_scalar _).resolve_left
  intro z
  have m : x.val ∈ away φ Uᶜ := by
    apply away_iff.mpr
    intro j mj
    by_cases t : j = i
    · exact t ▸ z
    exact away_iff.mp x.property j (mem_compl.mpr (by simp [t,mem_compl.mp mj]))
  have low : 1 ≤ finrank F (away φ Uᶜ) :=
    (finrank_span_singleton (show x.val ≠ 0 from fun eq => nx (Subtype.ext eq))).ge.trans
      (Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr m)))
  have z := g.separate e U
  have y := g.keep
  have t := (rectangle (away φ Uᶜ)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  unfold φ at *
  omega

theorem unit3 (i : S) (p : i ∈ W \ U) (j : S) :
    ∃ x : H, ∀ k ∈ insert i U, front a H S x k = if k = j then 1 else 0 := by
  let φ := (readAt (insert i U)).comp (front a H S)
  have l : φ.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_pi,Fintype.card_coe,card_insert_of_notMem (mem_sdiff.mp p).2,g.two]
    exact (g.limit i p).2.2
  let v : ↥(insert i U) → F := fun k => if k.val = j then 1 else 0
  have m : v ∈ φ.range := by rw [l]; exact Submodule.mem_top
  obtain ⟨x,q⟩ := m
  exact ⟨x,fun k mk => congrFun q ⟨k,mk⟩⟩

end Star
end

-- CutLight
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Star
variable {e : Change (front a H S)} {W U : Finset S}
  (g : Star a b c H S e W U)
include g

omit g [Fintype I] in
def col (B : M →ₗ[F] (I → F)) (i : I) (y : V) : V :=
  fun k => B (ruling (unit k) y) i

omit g [Fintype I] in
def powered (B : M →ₗ[F] (I → F)) (i : I) : Prop := ∃ y : V, col B i y ≠ 0

theorem at_point (z : H) (x : M) (y : V) (k : Fin 4) :
    mv x (mv z.val y) k =
      ∑ j : S, front a H S z j * col (e.f.toLinearMap.comp ((readAt S).comp b)) j y k *
        e.back ((readAt S).comp c) x j := by
  have q := g.form z (ruling (unit k) y) x
  rw [← trace_cycle,trace_ruling] at q
  have r (i) : rowAction (unit k) x i = x k i := by
    change ∑ j, unit k j * x j i = _
    simp [unit]
  simp_rw [r] at q
  have u := e.keep z (((readAt S).comp b) (ruling (unit k) y)) (((readAt S).comp c) x)
  exact (show mv x (mv z.val y) k = _ from
    (sum_congr rfl (fun i _ => mul_comm _ _))).trans (q.trans u.symm)

theorem project_one (i : S) (p : i ∈ W \ U) (x : M)
    (m : x ∈ away (e.back ((readAt S).comp c)) (insert i U)ᶜ)
    (j : S) (hit : e.back ((readAt S).comp c) x j ≠ 0) (y : V) :
    ∃ z : H, mv x (mv z.val y) = col (e.f.toLinearMap.comp ((readAt S).comp b)) j y := by
  obtain ⟨z,q⟩ := g.unit3 i p j
  refine ⟨z,funext fun k => ?_⟩
  rw [g.at_point,sum_eq_single j]
  · have mj : j ∈ insert i U :=
      of_not_not (fun t => hit (away_iff.mp m _ (mem_compl.mpr t)))
    rw [q j mj,ite_eq_left rfl,one_mul,(binary_scalar _).resolve_left hit,mul_one]
  · intro l _ n
    by_cases t : l ∈ insert i U
    · rw [q _ t,ite_eq_right n,zero_mul,zero_mul]
    rw [away_iff.mp m l (mem_compl.mpr t),mul_zero]
  simp

omit g [Fintype I] in
theorem hits_line {x : M} {t v : V} (nz : v ≠ 0) (p : mv x t = v) (low : rk x ≤ 1) :
    x ∈ intoP (F ∙ v) := by
  have nx : x ≠ 0 := by
    intro z
    apply nz
    rw [← p,z]
    ext; simp [mv]
  obtain ⟨q,y,_,_,eq,_⟩ := singleton_tag (H:=⊤) (x:=⟨x,Submodule.mem_top⟩)
    (fun h => nx (congrArg Subtype.val h)) low
  change x = _ at eq
  rw [eq,mv_simple] at p
  rcases binary_scalar (dot q t) with m|m
  · rw [m,zero_smul] at p
    exact (nz p.symm).elim
  rw [m,one_smul] at p
  rw [eq,p]
  exact ruling_intoP q (F ∙ v) ⟨⟨v,Submodule.subset_span (Set.mem_singleton _)⟩,rfl⟩

end Star
end

-- CutSun
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Star
variable {e : Change (front a H S)} {W U : Finset S}
  (g : Star a b c H S e W U)
include g

omit g [Fintype I] in
theorem independent [DecidableEq I] (φ : M →ₗ[F] (I → F)) (T : Finset I) (K : Space)
    (select : ∀ i ∈ T, ∃ x ∈ K, ∀ j ∈ T, φ x j = if j = i then 1 else 0) :
    T.card ≤ finrank F K := by
  let l := (readAt T).comp (φ.domRestrict K)
  have sur : Function.Surjective l := by
    have pick (i : T) : ∃ x : K, ∀ j : T, l x j = if j = i then 1 else 0 := by
      obtain ⟨x,m,r⟩ := select _ i.property
      refine ⟨⟨x,m⟩,fun j => ?_⟩
      change φ x j.val = _
      rw [r j.val j.property]; simp
    choose f hf using pick
    intro v
    refine ⟨∑ i, v i • f i,?_⟩
    ext j
    simp [map_sum,Finset.sum_apply,hf]
  have dim := LinearMap.finrank_le_finrank_of_surjective sur
  rwa [finrank_pi,Fintype.card_coe] at dim

theorem ray_limit {T : Finset S} (sub : T ⊆ W \ U) (j : S)
    (live : powered (e.f.toLinearMap.comp ((readAt S).comp b)) j)
    (hits : ∀ i ∈ T, ∃ x ∈ away (e.back ((readAt S).comp c)) (insert i U)ᶜ,
      e.back ((readAt S).comp c) x i = 1 ∧ rk x ≤ 1 ∧
      e.back ((readAt S).comp c) x j ≠ 0) :
    T.card ≤ 4 := by
  obtain ⟨y,n⟩ := live
  let v := col (e.f.toLinearMap.comp ((readAt S).comp b)) j y
  have cap : finrank F (intoP (F ∙ v)) = 4 := by
    rw [intoP_dim,finrank_span_singleton n,mul_one]
  refine (independent (e.back ((readAt S).comp c)) T (intoP (F ∙ v)) ?_).trans cap.le
  intro i mi
  obtain ⟨x,m,one,low,h⟩ := hits i mi
  obtain ⟨z,eq⟩ := g.project_one i (sub mi) x m j h y
  refine ⟨x,hits_line n eq low,?_⟩
  intro k mk
  split
  · rename_i r; rwa [r]
  rename_i ne
  exact away_iff.mp m k (mem_compl.mpr (by simp [ne,(mem_sdiff.mp (sub mk)).2]))

theorem unpowered (i : S) (x : M)
    (m : x ∈ away (e.back ((readAt S).comp c)) (insert i U)ᶜ)
    (one : e.back ((readAt S).comp c) x i = 1)
    (miss : ∀ j ∈ U, powered (e.f.toLinearMap.comp ((readAt S).comp b)) j →
      e.back ((readAt S).comp c) x j = 0) :
    height (Change.tail (front a H S) {i}) < 4 := by
  have n : x ≠ 0 := by intro z; rw [z,map_zero,Pi.zero_apply] at one; exact zero_ne_one one
  let φ : V →ₗ[F] V := (evaluate ⊤).flip ⟨x,Submodule.mem_top⟩
  have non : φ ≠ 0 := by
    intro z
    apply n
    ext i j
    have q : mv x (unit j) = 0 := DFunLike.congr_fun z (unit j)
    rw [entry] at q
    exact congrFun q i
  have h : height (Change.tail (front a H S) {i}) ≤ finrank F φ.ker := by
    apply height_le
    intro z mz y
    obtain ⟨w,rfl,h⟩ := Change.tail_iff.mp mz
    apply LinearMap.mem_ker.mpr
    ext k
    change mv x (mv w.val y) k = 0
    rw [g.at_point]
    apply sum_eq_zero
    intro l _
    by_cases t : l ∈ insert i U
    · rcases mem_insert.mp t with rfl|u
      · rw [h _ (mem_singleton_self _),zero_mul,zero_mul]
      by_cases live : powered (e.f.toLinearMap.comp ((readAt S).comp b)) l
      · rw [miss l u live,mul_zero]
      have z : col (e.f.toLinearMap.comp ((readAt S).comp b)) l y = 0 :=
        of_not_not (fun n => live ⟨y,n⟩)
      rw [z,Pi.zero_apply,mul_zero,zero_mul]
    rw [away_iff.mp m l (mem_compl.mpr t),mul_zero]
  by_contra! high
  apply non
  exact LinearMap.ker_eq_top.mp (Submodule.eq_of_le_of_finrank_le le_top
    (by rw [finrank_top,vdim]; exact high.trans h))

end Star
end

-- CutUnits
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem no_match (e : Change (front a H S)) (W : Finset S)
    (units : ∀ i ∈ W, ∃ x : M, onSet {i} (e.back ((readAt S).comp c) x) ∧
      e.back ((readAt S).comp c) x i = 1) :
    Change.Fresh (front a H S) W := by
  intro i j mi mj same
  by_contra ne
  have length : #({i,j} : Finset S) = 2 := card_eq_two.mpr ⟨i,j,ne,rfl⟩
  let φ := e.back ((readAt S).comp c)
  let K := away φ ({i,j}ᶜ)
  have q : 2 ≤ finrank F K := by
    apply length.ge.trans
    apply Star.independent φ _ K
    intro k mk
    have mk' : k ∈ W := by
      rcases mem_insert.mp mk with rfl|m
      · exact mi
      rw [mem_singleton.mp m]
      exact mj
    obtain ⟨x,p,t⟩ := units k mk'
    refine ⟨x,away_iff.mpr ?_,?_⟩
    · intro i hi
      exact p i (by intro u; apply mem_compl.mp hi; rwa [mem_singleton.mp u])
    intro i _
    split
    · rename_i r; rw [r];exact t
    · rename_i r; exact p i (mt mem_singleton.mp r)
  have low : 3 ≤ height (Change.tail (front a H S) {i,j}) := by
    have le : Change.tail (front a H S) {i} ≤ Change.tail (front a H S) {i,j} := by
      intro x m
      obtain ⟨z,rfl,p⟩ := Change.tail_iff.mp m
      refine Change.tail_iff.mpr ⟨z,rfl,?_⟩
      intro k mk
      rcases mem_insert.mp mk with rfl|y
      · exact p _ (mem_singleton_self _)
      rw [mem_singleton.mp y,← same]
      exact p _ (mem_singleton_self _)
    have d := Change.tail_size (front a H S) {i}
    have l := Submodule.finrank_mono le
    have h := (g.wide {i,j}).2
    have num := ((readAt {i}).comp (front a H S)).range.finrank_le
    rw [finrank_pi,Fintype.card_coe,card_singleton] at num
    change Change.readRank (front a H S) {i} ≤ 1 at num
    have := g.six
    omega
  have t := g.separate e {i,j}
  have hi := g.worn _ length.le (fit_back (c:=c) e {i,j}) (by omega)
  exact (Nat.not_succ_le_self _) (q.trans hi)

theorem single_cap (W : Finset S) (h : height H = 4)
    (loss : ∀ i ∈ W, height (Change.tail (front a H S) {i}) < 4) :
    W.card ≤ 6 ∧ (Change.Fresh (front a H S) W → W.card ≤ 3) := by
  have o : ∀ U ⊆ W, U.card = 0+1 → height (Change.tail (front a H S) U) < height H := by
    intro U sub one
    obtain ⟨i,rfl⟩ := card_eq_one.mp one
    rw [h]
    exact loss i (sub (mem_singleton_self _))
  have z := g.compress W 0 o
  have l := Change.tail_size (front a H S) W
  have := g.six
  have u : Change.readRank (front a H S) W ≤ 2 := by omega
  obtain ⟨n,b⟩ := Dense.length (a:=a) (H:=H) W
  have := (g.cap W rfl).1 (by omega)
  have := g.size
  refine ⟨by omega,?_⟩
  intro fr
  have := (fr.count g.act).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  omega

end Home
end

-- CutShade
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Star
variable {e : Change (front a H S)} {W U : Finset S}
  (g : Star a b c H S e W U)
include g

theorem fail : False := by
  let B := e.f.toLinearMap.comp ((readAt S).comp b)
  let φ := e.back ((readAt S).comp c)
  let T := U.filter (powered B)
  let Q (j : S) := (W \ U).filter fun i =>
    ∃ x ∈ away φ (insert i U)ᶜ, φ x i = 1 ∧ rk x ≤ 1 ∧ φ x j ≠ 0
  have cnt (j) (m : j ∈ T) : (Q j).card ≤ 4 :=
    g.ray_limit (filter_subset _ _) j (mem_filter.mp m).2 (fun _ h => (mem_filter.mp h).2)
  have up : (T.biUnion Q).card ≤ T.card*4 := by
    refine card_biUnion_le.trans ((sum_le_sum cnt).trans ?_)
    rw [sum_const,smul_eq_mul]
  let R := (W \ U) \ T.biUnion Q
  have facts (i : S) (mi : i ∈ R) :
      ∃ x ∈ away φ (insert i U)ᶜ, φ x i = 1 ∧ ∀ j ∈ T, φ x j = 0 := by
    obtain ⟨m,q⟩ := mem_sdiff.mp mi
    obtain ⟨x,p,hi,low⟩ := g.word i m
    exact ⟨x,p,hi,fun j mj => of_not_not fun hz => q (mem_biUnion.mpr
      ⟨j,mj,mem_filter.mpr ⟨m,x,p,hi,low,hz⟩⟩)⟩
  have cap := g.single_cap R g.full (by
    intro i mi
    obtain ⟨x,p,n,u⟩ := facts i mi
    exact g.unpowered i x p n (fun j mj powered => u j (mem_filter.mpr ⟨mj,powered⟩)))
  have lim := card_le_card (show T ⊆ U from filter_subset _ _)
  have big : 12 ≤ R.card + T.card*4 := by
    have t : (W \ U).card ≤ ((W \ U) \ T.biUnion Q).card + (T.biUnion Q).card := card_le_card_sdiff_add_card
    rw [card_sdiff_of_subset g.sub] at t
    have := g.left
    have := g.two
    unfold R
    omega
  have all := eq_of_subset_of_card_le (show T ⊆ U from filter_subset _ _)
    (show U.card ≤ T.card by have := g.two;omega)
  have too := cap.2 (g.no_match e R (by
    intro i mi
    obtain ⟨x,p,n,u⟩ := facts i mi
    refine ⟨x,?_,n⟩
    intro j mj
    by_cases h : j ∈ U
    · exact u j (all.symm ▸ h)
    exact away_iff.mp p j (mem_compl.mpr (by simp [h,mt mem_singleton.mpr mj]))))
  have := g.two
  omega

end Star
end

-- CutParity
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

theorem extra_row [DecidableEq I] (φ : M →ₗ[F] (I → F)) (k : finrank F φ.ker = 1)
    (T : Finset I) (x : M) (h : onSet T (φ x)) (nz : φ x ≠ 0) :
    2 ≤ finrank F (away φ Tᶜ) := by
  by_contra! small
  have inc : φ.ker ≤ away φ Tᶜ :=
    fun y m => away_iff.mpr (fun i _ => congrFun (LinearMap.mem_ker.mp m) i)
  have eq := Submodule.eq_of_le_of_finrank_le inc (by omega)
  have m : x ∈ away φ Tᶜ := away_iff.mpr (fun i m => h i (mem_compl.mp m))
  rw [← eq] at m
  exact nz (LinearMap.mem_ker.mp m)

theorem parity_four [DecidableEq I] (φ : M →ₗ[F] (I → F)) (k : finrank F φ.ker = 1)
    (W : Finset I) (len : 10 ≤ W.card) (d : W.card ≤ 1 + finrank F (away φ Wᶜ))
    (single : ∀ i, finrank F (away φ ({i}ᶜ)) ≤ 1) :
    ∃ V : Finset I, 4 ≤ V.card ∧
      ∀ i ∈ V, ∀ j ∈ V, i ≠ j → 2 ≤ finrank F (away φ {i,j}ᶜ) := by
  let L := away φ Wᶜ
  let Q := (project φ L W).range
  let E := (↥W → F) ⧸ Q
  have h : finrank F E ≤ 2 := by
    have b := project_balance φ L W
    have eq : L ⊓ away φ W ≤ φ.ker := by
      intro x m
      exact LinearMap.mem_ker.mpr (funext fun i => by
        by_cases p : i ∈ W
        · exact away_iff.mp m.2 i p
        exact away_iff.mp m.1 i (mem_compl.mpr p))
    have a := Submodule.finrank_mono eq
    have l := Q.finrank_quotient_add_finrank
    rw [finrank_pi,Fintype.card_coe] at l
    unfold E Q L at *
    omega
  let f (i : W) := Q.mkQ (Pi.single i 1)
  have n (i : W) : f i ≠ 0 := by
    intro z
    obtain ⟨x,hx⟩ := (Submodule.Quotient.mk_eq_zero Q).mp z
    have u : φ x.val i = 1 := (congrFun hx i).trans (Pi.single_eq_same _ _)
    have v : φ x.val ≠ 0 := fun z => one_ne_zero (u.symm.trans (congrFun z i.val))
    have on : onSet {i.val} (φ x.val) := by
      intro j mj
      by_cases m : j ∈ W
      · have p : (⟨j,m⟩ : W) ≠ i := fun q => mj (mem_singleton.mpr (congrArg Subtype.val q))
        exact (congrFun hx ⟨j,m⟩).trans (Pi.single_eq_of_ne p _)
      exact away_iff.mp x.property j (mem_compl.mpr m)
    exact (Nat.not_succ_le_self _) ((extra_row φ k _ _ on v).trans (single i.val))
  obtain ⟨inst,sz⟩ := binary_size E
  let B := (univ : Finset E).erase 0
  have pick : ∃ b ∈ B, 4 ≤ (univ.filter fun i => f i = b).card := by
    by_contra! no
    have cnt := card_le_mul_card_image_of_maps_to (s:=univ) (t:=B) (f:=f)
      (fun i _ => mem_erase.mpr ⟨n i,mem_univ _⟩) 3 (fun b mb => Nat.le_of_lt_succ (no b mb))
    unfold B at cnt
    rw [card_univ,Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,sz] at cnt
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  obtain ⟨b,_,big⟩ := pick
  refine ⟨(univ.filter (fun i => f i = b)).image Subtype.val,?_,?_⟩
  · rwa [card_image_of_injective _ Subtype.val_injective]
  intro i mi j mj ne
  obtain ⟨i,pi,rfl⟩ := mem_image.mp mi
  obtain ⟨j,pj,rfl⟩ := mem_image.mp mj
  have same := (mem_filter.mp pi).2.trans (mem_filter.mp pj).2.symm
  obtain ⟨x,hx⟩ := (Submodule.Quotient.eq Q).mp same
  have u : φ x.val i = 1 := by
    have t := congrFun hx i
    rw [Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne (fun e => ne (congrArg Subtype.val e)),sub_zero] at t
    exact t
  apply extra_row φ k _ x.val _ (fun z => one_ne_zero (u.symm.trans (congrFun z i.val)))
  intro l ml
  by_cases m : l ∈ W
  · have p : (⟨l,m⟩ : W) ≠ i := fun q => ml (mem_insert.mpr (.inl (congrArg Subtype.val q)))
    have q : (⟨l,m⟩ : W) ≠ j := fun q => ml (mem_insert.mpr (.inr (mem_singleton.mpr (congrArg Subtype.val q))))
    have t := congrFun hx ⟨l,m⟩
    rw [Pi.sub_apply,Pi.single_eq_of_ne p,Pi.single_eq_of_ne q,sub_zero] at t
    exact t
  exact away_iff.mp x.property l (mem_compl.mpr m)
end

-- CutRect
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem absent (e : Change (front a H S)) (h : height H = 3) :
    finrank F (e.back ((readAt S).comp c)).ker = 1 := by
  have eq : (e.back ((readAt S).comp c)).ker = away c S := by
    ext x
    change e.g _ = 0 ↔ ((readAt S).comp c x) = 0
    exact e.g.map_eq_zero_iff
  rw [eq]
  obtain ⟨k,o,m⟩ := flipped_rate (H:=H) (by rw [g.six];decide) g.width (by omega)
  have big := m.2.2.2.2.2.2.2.2.2.1 g.six.ge
  have t := actual_cost g.env.exact o g.actual
  rw [g.width,g.backwards,g.size,h] at t
  have := g.forwards
  omega

theorem rectangle_limit (e : Change (front a H S)) (h : height H = 3)
    (W : Finset S) (len : 10 ≤ W.card)
    (d : W.card ≤ 1 + finrank F (away (e.back ((readAt S).comp c)) Wᶜ)) : False := by
  have single (i : S) : finrank F (away (e.back ((readAt S).comp c)) ({i}ᶜ)) ≤ 1 := by
    by_contra! bad
    have m := g.drop e {i} (by simp) (by omega)
    have z := (g.wide {i}).2
    have t := Change.tail_size (front a H S) {i}
    have k := ((readAt {i}).comp (front a H S)).range.finrank_le
    rw [finrank_pi,Fintype.card_coe,card_singleton] at k
    change Change.readRank (front a H S) {i} ≤ 1 at k
    have := g.six
    omega
  obtain ⟨V,big,pairs⟩ := parity_four _ (g.absent e h) W len d single
  have loss : ∀ U ⊆ V, U.card = 1+1 → height (Change.tail (front a H S) U) < height H := by
    intro U sub n
    obtain ⟨i,j,ne,q⟩ := card_eq_two.mp n
    rw [q] at sub
    have t := pairs i (sub (mem_insert_self _ _)) j
      (sub (mem_insert_of_mem (mem_singleton_self _))) ne
    have y : U = {i,j} := q
    rw [y]
    exact g.drop e _ (by rw [← y,n]) (by omega)
  have fresh : Change.Fresh (front a H S) V := by
    intro i j mi mj same
    by_contra ne
    have n : #({i,j} : Finset S) = 2 := card_eq_two.mpr ⟨i,j,ne,rfl⟩
    have z := loss {i,j} (insert_subset_iff.mpr ⟨mi,singleton_subset_iff.mpr mj⟩) n
    have le : Change.tail (front a H S) {i} ≤ Change.tail (front a H S) {i,j} := by
      intro x m
      obtain ⟨z,rfl,p⟩ := Change.tail_iff.mp m
      refine Change.tail_iff.mpr ⟨z,rfl,?_⟩
      intro k mk
      rcases mem_insert.mp mk with rfl|y
      · exact p _ (mem_singleton_self _)
      rw [mem_singleton.mp y,← same]
      exact p _ (mem_singleton_self _)
    have l := height_mono le
    have w := (g.wide {i}).2
    have t := Change.tail_size (front a H S) {i}
    have k := ((readAt {i}).comp (front a H S)).range.finrank_le
    rw [finrank_pi,Fintype.card_coe,card_singleton] at k
    change Change.readRank (front a H S) {i} ≤ 1 at k
    have := g.six
    omega
  have z := g.compress V 1 loss
  have l := Change.tail_size (front a H S) V
  have := g.six
  have u : Change.readRank (front a H S) V ≤ 2 := by omega
  have := (fresh.count g.act).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) u)
  omega

end Home
end

-- CutBounds
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

def high29 : Test := ⟨29,6,16,1,fun _ _ => 0,fun q r =>
  decide (q ≤ 25 ∧ 13 ≤ r ∨ q ≤ 19 ∧ 12 ≤ r ∨ q ≤ 15 ∧ 11 ≤ r ∨ q ≤ 13)⟩
def big29 : Test.Guard := fun k _ _ u p => decide (k = 0 ∧ 14 ≤ u ∧ 9 ≤ p)

set_option maxHeartbeats 3000000

theorem high_checked : high29.late big29 6 0 0 0 0 5 0 = true := by decide +kernel
theorem low_checked : p29.late guard29 6 0 0 0 0 5 0 = true := by decide +kernel
end

-- CutMiddle
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem mid (e : Change (front a H S)) (D : Finset S) {δ : ℕ} (low : δ ≤ 1)
    (pay : 17 ≤ e.spent ((readAt S).comp c) D + δ + height H) :
    12 ≤ 2*(height H + δ) + finrank F (Change.tail (front a H S) Dᶜ) := by
  apply g.compress
  intro U sub n
  have := g.minimize e D U sub
  exact g.drop e U (by omega) (by omega)

theorem terminal (e : Change (front a H S)) (D : Finset S) (h : height H = 4)
    (pay : 13 ≤ e.spent ((readAt S).comp c) D) : 26 ≤ D.card := by
  have h' := (neighbour_caps g.env.exact g.fits).2
  have t := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have k : (e.back ((readAt S).comp c)).ker = ⊥ := by
    have eq : (e.back ((readAt S).comp c)).ker = away c S := by
      ext x
      exact e.g.map_eq_zero_iff
    rw [eq]
    exact Submodule.finrank_eq_zero.mp (by omega)
  have enough (i : S) (mi : i ∈ Dᶜ) :
      1 ≤ finrank F (away (e.back ((readAt S).comp c)) ({i}ᶜ)) := by
    have z := g.minimize e D {i} (singleton_subset_iff.mpr mi)
    rw [card_singleton] at z
    omega
  have cnt := (g.single_cap Dᶜ h (by
    intro i mi
    have := enough i mi
    exact (g.drop e {i} (by simp) (by omega)).trans_eq h)).2
  have fr := g.no_match e Dᶜ (by
    intro i mi
    let φ := e.back ((readAt S).comp c)
    let X := away φ {i}ᶜ
    have : Nontrivial X := Module.finrank_pos_iff.mp (enough i mi)
    obtain ⟨x,nx⟩ := exists_ne (0:X)
    have y : onSet {i} (φ x.val) := fun j m => away_iff.mp x.property j (mem_compl.mpr m)
    refine ⟨x.val,y,(binary_scalar _).resolve_left ?_⟩
    intro z
    apply nx
    apply Subtype.ext
    exact (LinearMap.ker_eq_bot.mp k) (show φ x.val = φ 0 by
      rw [map_zero]
      ext j
      by_cases q : j = i
      · rw [q]; exact z
      exact y _ (mt mem_singleton.mp q)))
  have n := cnt fr
  rw [card_compl,Fintype.card_coe,g.size] at n
  omega

theorem min_length (e : Change (front a H S)) (D : Finset S)
    (all : finrank F (e.inside (echoes b H S) D) = 6) : 14 ≤ D.card := by
  have fix : (Change.start (front a H S)).Fix ∅ e := by
    refine ⟨by simp,by simp,?_⟩
    intro d
    constructor
    · intro z
      have n : d = 0 := funext fun i => z i (notMem_empty _)
      rw [n,map_zero]
      exact fun _ _ => rfl
    intro z
    have n : d = 0 := e.f.map_eq_zero_iff.mp (funext fun i => z i (notMem_empty _))
    rw [n,map_zero]
    exact fun _ _ => rfl
  have q : Change.LowerStep e (echoes b H S) ∅ 5 :=
    fun _ l => g.initial _ (fix.trans l)
  obtain ⟨K,n,m⟩ := Change.segment e q (empty_subset D)
  have bot : e.inside (echoes b H S) ∅ = ⊥ := by
    apply le_bot_iff.mp
    intro x u
    exact show x = 0 from e.f.map_eq_zero_iff.mp
      (funext fun i => (Change.inside_iff.mp u).2 i (notMem_empty _))
  rw [bot,finrank_bot,all] at n
  by_contra! small
  exact Forbidden.impossible Forbidden.thirteen (R:=K.subtype) (by omega)
    (by
      rw [Fintype.card_coe]
      apply Nat.le_trans _ (show D.card ≤ 13 by omega)
      apply card_le_card
      intro i h
      simpa using h) m

end Home
end

-- CutHigh
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem high (h : height H = 4) : False := by
  have l := (neighbour_caps g.env.exact g.fits).2
  have m := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  obtain ⟨k,u,v⟩ := flipped_rate (H:=H) (by rw [g.six];decide) g.width (by omega)
  have pay := v.2.2.2.2.2.2.2.2.2.2.1 g.six.ge h.ge
  have sz := g.size
  have run := g.run (t:=high29) u sz (by rw [g.backwards];rfl)
    (by change _+16 ≤ 16;omega) (by change _ ≤ k+6+16+1;omega)
    (fun _ _ => Nat.zero_le _) (by
      intro e D r spent all out
      change decide (D.card ≤ 25 ∧ 13 ≤ r ∨ D.card ≤ 19 ∧ 12 ≤ r ∨
        D.card ≤ 15 ∧ 11 ≤ r ∨ D.card ≤ 13) = true at out
      have z := g.minimize e D Dᶜ (Subset.refl _)
      rw [card_compl,Fintype.card_coe] at z
      rcases of_decide_eq_true out with ⟨_,big⟩|⟨_,big⟩|⟨_,big⟩|short
      · have := g.terminal e D h (big.trans spent)
        omega
      · have y := g.mid e D (δ:=1) le_rfl (by omega)
        have := g.tight e Dᶜ (by omega)
        omega
      · obtain ⟨U,sub,n,keep⟩ := g.leave_two h e Dᶜ (by omega)
        have q : Star a b c H S e Dᶜ U := ⟨g,h,sub,n,by
          rw [card_compl,Fintype.card_coe]; omega,keep,by
          rw [card_compl,Fintype.card_coe];omega⟩
        exact q.fail
      have := g.min_length e D all
      omega)
  refine run.late (stop:=big29) ?_ g.initial high_checked
  intro e D k r u p _ _ prev _ out
  obtain ⟨_,large,many⟩ := of_decide_eq_true out
  obtain ⟨A,d,md,_,len,eq,prior⟩ := prev (by omega)
  let T := Change.hit A (e.f d)
  have t : T.card = u := len
  have y := Change.patch g.ort e md A
  dsimp only at y
  rw [eq] at y
  change _ + Change.readRank (front a H S) T ≤ e.spent ((readAt S).comp c) D at y
  have w := e.spent_room ((readAt S).comp c) D
  rw [Fintype.card_coe] at w
  have n : 16 ≤ finrank F ((readAt S).comp c).range := run.cnt
  have z := Change.tail_size (front a H S) T
  have := g.six
  have tight := g.tight e T (by omega)
  have sub : T ⊆ Aᶜ := fun i mi => mem_compl.mpr (Change.has.mp mi).1
  have := g.minimize e A T sub
  omega

end Home
end

-- CutLow
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

namespace Home
variable (g : Home a b c H S)
include g

theorem short (h : height H = 3) : False := by
  have l := g.forwards
  obtain ⟨k,u,v⟩ := flipped_rate (H:=H) (by rw [g.six];decide) g.width (by omega)
  have pay := v.2.2.2.2.2.2.2.2.2.1 g.six.ge
  have sz := g.size
  have run := g.run (t:=p29) u sz (by rw [g.backwards];rfl)
    (by change _+15 ≤ 16;omega) (by change _ ≤ k+6+16+0;omega)
    (fun _ _ => Nat.zero_le _) (by
      intro e D r spent _ out
      change decide (D.card ≤ 28 ∧ 14 ≤ r ∨ D.card ≤ 22 ∧ 13 ≤ r ∨
        D.card ≤ 18 ∧ 12 ≤ r) = true at out
      have z := g.minimize e D Dᶜ (Subset.refl _)
      have w : Dᶜ.card = 29-D.card := by rw [card_compl,Fintype.card_coe,sz]
      rcases of_decide_eq_true out with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩
      · have y := g.mid e D (δ:=0) (by decide) (by omega)
        have same := Submodule.eq_of_le_of_finrank_le (Change.tail_le (front a H S) Dᶜ)
          (by rw [g.six];omega)
        obtain ⟨i,mi⟩ := card_pos.mp (show 0 < Dᶜ.card by omega)
        obtain ⟨x,nx⟩ := g.act i
        have mem : x.val ∈ Change.tail (front a H S) Dᶜ := same.symm ▸ x.property
        obtain ⟨t,p,q⟩ := Change.tail_iff.mp mem
        exact nx ((Subtype.ext p : t = x) ▸ q i mi)
      · have y := g.mid e D (δ:=1) le_rfl (by omega)
        have := (g.cap Dᶜ rfl).1 (by omega)
        obtain ⟨a,b⟩ := Dense.length (a:=a) (H:=H) Dᶜ
        omega
      exact g.rectangle_limit e h Dᶜ (by omega) (by omega))
  refine run.late (stop:=guard29) ?_ g.initial low_checked
  intro e D k r u p _ _ prev _ out
  obtain ⟨_,_,large,many⟩ := of_decide_eq_true out
  obtain ⟨A,d,md,_,len,eq,prior⟩ := prev (by omega)
  let T := Change.hit A (e.f d)
  have t : T.card = u := len
  have y := Change.patch g.ort e md A
  dsimp only at y
  rw [eq] at y
  change _ + Change.readRank (front a H S) T ≤ e.spent ((readAt S).comp c) D at y
  have w := e.spent_room ((readAt S).comp c) D
  rw [Fintype.card_coe] at w
  have n : 15 ≤ finrank F ((readAt S).comp c).range := run.cnt
  have z := Change.tail_size (front a H S) T
  have := g.six
  have tight := g.tight e T (by omega)
  have sub : T ⊆ Aᶜ := fun i mi => mem_compl.mpr (Change.has.mp mi).1
  have := g.minimize e A T sub
  omega

end Home

theorem Pair.absurd (f : Pair a b c u P S) (r : Strong a b c) : False := by
  obtain ⟨act,n⟩ := f.live29 r
  have g : Home a b c (away a S) Sᶜ := by
    refine ⟨⟨f.exact,f.n,f.two,act⟩,r,⟨u,P,?_⟩,?_,n⟩
    · rwa [compl_compl]
    rw [part,compl_compl]
  by_cases h : height (away a S) = 4
  · exact g.high h
  have := g.tall
  have := (Eighteen.area (away a S)).2
  exact g.short (by omega)
end

-- CutFifteen
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

open FullFive TableProof.Board

theorem Strong.lower15 (r : Strong a b c) (v : V) (hv : v ≠ 0) :
    Lower (b.comp (ruling v)) 2 15 := by
  intro P p Q q
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ Q := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (q x i f)
  apply le_trans _ (card_le_card sub)
  by_contra! sm
  exact (Pair.mk r.toSetting hv p s (by omega)).absurd r

theorem Strong.planes15 (r : Strong a b c) (v : V) (hv : v ≠ 0) :
    Lower (b.comp (ruling v)) 2 15 ∧ Lower (b.comp (imageRuling v)) 2 15 := by
  rw [← flip_row]
  exact ⟨r.lower15 v hv,r.back.lower15 v hv⟩
end

end Audit43.Binary.Eight.Early.Edge
end

-- AfterThirteen
/-! Derive the stronger ruling estimates from a single additional plane bound. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance ShortFour FullThirtyThree ThirtyFour

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

open Edge

def Thirteen : Prop :=
  ∀ (I : Type) [Fintype I] (a b c : M →ₗ[F] (I → F)), Ready a b c →
    ∀ v, v ≠ 0 → Lower (b.comp (ruling v)) 2 13

theorem Ready.caps13 (r : Ready a b c) (h : Thirteen) : Edge.Caps b where
  active := r.cycle.cycle.act
  planes v nv := by
    rw [← flip_row]
    exact ⟨h I _ _ _ r v nv,h I _ _ _ r.reverse v nv⟩
  full := NextFull.full24 r.exact r.n

theorem Ready.back_pair (r : Ready a b c) : IndependentPairs b a := by
  intro v eq
  apply necessary_pairs (entire r.exact) (shortest_cost r.least) v
  intro x y
  exact Eq.trans (Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _) (eq y x)

theorem Ready.strong (r : Ready a b c) (h : Thirteen) : Strong a b c :=
  ⟨⟨r.exact,r.n,r.cycle.cycle.caps13 h,r.caps13 h,r.cycle.caps13 h⟩,
    r.cycle.cycle.back_pair,r.back_pair,r.cycle.back_pair⟩

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

-- TenGroup
/-! A large group at distance five needs only the basic block estimates. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.square_three (r : Ready a b c) (f : Fits a H S)
    (w : width H ≤ 2) (ht : height H ≤ 2) (d : 3 ≤ finrank F H) : 15 ≤ S.card := by
  obtain ⟨T,t,p⟩ := trim f
  have q : Fits a H T := fun _ m => on_actual t ⟨_,m⟩
  have lo := small_square r.exact r.n q w ht d
  have := (rectangle H).trans (Nat.mul_le_mul_left _ ht)
  have := (rectangle H).trans (Nat.mul_le_mul_right _ w)
  obtain ⟨pb,pc⟩ := (block_table r.exact r.n).2
  obtain ⟨v,s⟩ := neighbour_caps r.exact q
  have one := (pb _ _ (off_fit b T) (.inr (by omega))).seventh
  have two := (pc _ _ (off_fit c T) (.inl (by omega))).seventh
  rw [card_compl] at one two
  obtain ⟨k,y,j⟩ := flipped_rate d (by omega) (by omega)
  have := actual_cost r.exact y t
  have := card_le_card p
  have := r.n
  have := j.2.2.2.2.1
  omega

theorem Ready.group_cap (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : 4 ≤ finrank F H)
    (i : S) (big : 8 ≤ (group (front a H S) i).card) :
    finrank F (away c ((group (front a H S) i)ᶜ.image Subtype.val)) ≤ 4 := by
  let f := front a H S
  let R := (group f i)ᶜ.image Subtype.val
  let l := (LinearMap.proj i).comp f
  let L := l.ker.map H.subtype
  have fit : Fits a L R := by
    rintro _ ⟨y,hy,rfl⟩ j no
    by_cases m : j ∈ S
    · let k : S := ⟨j,m⟩
      have same : Same f i k := by
        by_contra miss
        exact no (mem_image.mpr ⟨k,mem_compl.mpr fun q => miss (mem_filter.mp q).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact on_actual s y j m
  have dim : 3 ≤ finrank F L := by
    unfold L
    rw [Submodule.finrank_map_subtype_eq]
    have ul : finrank F l.range ≤ 1 := l.range.finrank_le.trans_eq (Module.finrank_self _)
    have q := d.trans (l.finrank_range_add_finrank_ker.symm.le.trans (Nat.add_le_add_right ul _))
    exact Nat.le_of_add_le_add_left (show 1+3 ≤ 1+finrank F l.ker from q)
  have narrow : width L ≤ 2 := (width_mono (H.map_subtype_le _)).trans w
  have high : 3 ≤ height L := by
    by_contra! low
    have := r.square_three fit narrow (by omega) dim
    unfold R f at this
    rw [card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe] at this
    omega
  have := (neighbour_caps r.exact fit).2
  exact (rectangle _).trans (Nat.mul_le_mul (show width (away c R) ≤ 1 by omega)
    (Eighteen.area _).2)
end

-- TenLocal
/-! A large group at distance five needs only the basic block estimates. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.singleton (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : 4 ≤ finrank F H)
    (many : 5 ≤ finrank F (Binary.allowed (front a H S) (relations c S)))
    (few : finrank F (relations c S) ≤ 6)
    (dist : ∀ x ∈ Binary.allowed (front a H S) (relations c S), x ≠ 0 →
      ∀ s, onSet s x → 5 ≤ s.card)
    (i : S) :
    finrank F (confined (relations c S) (group (front a H S) i)) ≤ 1 := by
  let L := relations c S
  let u := front a H S
  let U := group u i
  let D := confined L U
  have ds (x) (m : x ∈ D) (nz : x ≠ 0) :=
    dist x (local_allowed m.1 i (fun j n => (confine_iff.mp m).2 j
      (fun h => n (mem_filter.mp h).2))) nz
  by_contra! high
  have rate := five_rate ds (fun x m => (confine_iff.mp m).2)
  have hi : U.card ≤ 9 := (small_groups r.exact r.n s sm w d i).1
  have big : 8 ≤ U.card := rate.1 high
  have upper : finrank F (away c (Uᶜ.image Subtype.val)) ≤ 4 := r.group_cap s sm w d i big
  have rest := group_rank c Uᶜ
  rw [card_compl,Fintype.card_coe] at rest
  have rank := ((readAt (Uᶜ.image Subtype.val)).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at rank
  have act : Active u := fun i => (s i).mp i.property
  have split := full_sides (L:=L) act (one_defect act (by unfold L u;omega)) i
  unfold away at upper
  change finrank F (confined L Uᶜ) + _ ≤ _ at rest
  change finrank F (Binary.allowed u L) ≤ finrank F D + finrank F (confined L Uᶜ) at split
  change 5 ≤ finrank F (Binary.allowed u L) at many
  omega
end

-- TenRoom
/-! The local relations span exactly four dimensions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

structure FiveRoom (f : X →ₗ[F] (I → F)) (L : Submodule F (I → F)) : Prop where
  act : Active f
  size : Fintype.card I ≤ 22
  many : 5 ≤ finrank F (Binary.allowed f L)
  few : finrank F L ≤ 6
  single : ∀ i, finrank F (confined L (group f i)) ≤ 1
  dist : ∀ x ∈ Binary.allowed f L, x ≠ 0 → ∀ s, onSet s x → 5 ≤ s.card

namespace FiveRoom
variable (q : FiveRoom f L)
include q

theorem four : finrank F (pieces f L) = 4 := by
  have hi := q.many
  have lo := q.few
  have z := one_defect (J:=L) q.act (by omega)
  let W := (piecesWords f L).toFinset
  have bound := card_le_univ (W.biUnion used)
  rw [card_biUnion (by
    intro i mi j mj ne
    exact different q.single (Set.mem_toFinset.mp mi) (Set.mem_toFinset.mp mj) ne)] at bound
  have t : ∑ _ ∈ W, 5 ≤ ∑ v ∈ W, (used v).card := by
    apply sum_le_sum
    intro v m
    have l : v ∈ piecesWords f L := Set.mem_toFinset.mp m
    exact q.dist v (piece_allowed (piece_mem l)) l.2.1 _ (confine_iff.mp (piece_on l)).2
  rw [sum_const,smul_eq_mul] at t
  have v : finrank F (pieces f L) ≤ W.card := piece_size
  have := q.size
  omega

theorem push {J : Submodule F (I → F)} (sub : J ≤ L) (small : finrank F J ≤ 5) :
    ∃ y ∈ Binary.allowed f L, ∃ x, f x * y ∉ J := by
  by_contra! h
  have le : Binary.allowed f L ≤ Binary.allowed f J := fun y m => h y m
  have big := q.many.trans (Submodule.finrank_mono le)
  obtain ⟨_,_,_,_,_,_,g⟩ := systematic q.act J
  have r := exact_split (J:=J) q.act (by omega)
  have inc : pieces f J ≤ pieces f L := Submodule.span_le.mpr fun _ m =>
    Submodule.subset_span ⟨sub m.1,m.2⟩
  have := Submodule.finrank_mono (r.trans inc)
  have := q.four
  omega

end FiveRoom
end

-- TenTwo
/-! Two products on dual basis vectors suffice modulo the local relations. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace FiveRoom
variable (q : FiveRoom f L)
include q

theorem select (x : Fin 4 → X) (gen : ∀ z, ∃ w : V, z = ∑ i, w i • x i)
    {J : Submodule F (I → F)} (sub : J ≤ L) (small : finrank F J ≤ 5) :
    ∃ i, ∃ y ∈ Binary.allowed f L, f (x i) * y ∉ J := by
  obtain ⟨y,m,z,ne⟩ := q.push sub small
  obtain ⟨w,rfl⟩ := gen z
  by_contra! no
  apply ne
  rw [map_sum,sum_mul]
  apply J.sum_mem
  intro i _
  rw [map_smul,smul_mul_assoc]
  exact J.smul_mem _ (no i y m)

theorem pair (x : Fin 4 → X) (gen : ∀ z, ∃ w : V, z = ∑ i, w i • x i) :
    ∃ i j, ∃ u v : I → F, L ≤ (pieces f L ⊔ F ∙ (f (x i) * u)) ⊔ F ∙ (f (x j) * v) := by
  have loc : pieces f L ≤ L := Submodule.span_le.mpr fun _ h => h.1
  obtain ⟨i,u,m,n⟩ := q.select x gen loc (by rw [q.four]; decide)
  let J := pieces f L ⊔ F ∙ (f (x i) * u)
  have le : J ≤ L := sup_le loc ((Submodule.span_singleton_le_iff_mem _ _).mpr (m _))
  have hi : finrank F J ≤ 5 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq (pieces f L) (F ∙ (f (x i) * u))
    rw [q.four,finrank_span_singleton (show f (x i) * u ≠ 0 from fun z =>
      n (z.symm ▸ (pieces f L).zero_mem))] at this
    unfold J
    omega
  have lo := Submodule.finrank_lt_finrank_of_lt (show pieces f L < J from
    lt_of_le_not_ge le_sup_left (fun h => n (h (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _)))))
  obtain ⟨j,v,m',n'⟩ := q.select x gen le hi
  have k := Submodule.finrank_lt_finrank_of_lt (show J < J ⊔ F ∙ (f (x j) * v) from
    lt_of_le_not_ge le_sup_left (fun h => n' (h (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _)))))
  rw [q.four] at lo
  have := q.few
  exact ⟨i,j,u,v,(Submodule.eq_of_le_of_finrank_le (sup_le le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (m' (x j)))) (by omega)).ge⟩

end FiveRoom
end

-- TenFree
/-! Two of four independent labels survive both products. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace FiveRoom
variable (q : FiveRoom f L)
include q

theorem free (x : Fin 4 → X) (gen : ∀ z, ∃ w : V, z = ∑ i, w i • x i)
    (p : Fin 4 → I) (dual : ∀ i j, i ≠ j → f (x i) (p j) = 0) :
    ∃ i j, i ≠ j ∧ L ≤ pieces f L ⊔ confined L (group f (p i) ∪ group f (p j))ᶜ := by
  obtain ⟨a,b,u,v,h⟩ := q.pair x gen
  let W := (univ.erase a).erase b
  have two : 1 < W.card := by
    have g := card_le_card (show univ.erase a ⊆ insert b W from
      fun i m => by
        by_cases e : i = b
        · exact mem_insert.mpr (.inl e)
        exact mem_insert.mpr (.inr (mem_erase.mpr ⟨e,m⟩)))
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at g
    have := card_insert_le b W
    omega
  obtain ⟨i,mi,j,mj,ne⟩ := one_lt_card.mp two
  let U := group f (p i) ∪ group f (p j)
  have miss (k : Fin 4) (nk : k ∉ W) (l : I) (ml : l ∈ U) :
      f (x k) l = 0 := by
    rcases mem_union.mp ml with n|n
    · exact ((mem_filter.mp n).2 (x k)).symm.trans (dual k i fun e => nk (e.symm ▸ mi))
    exact ((mem_filter.mp n).2 (x k)).symm.trans (dual k j fun e => nk (e.symm ▸ mj))
  refine ⟨i,j,ne,?_⟩
  intro y my
  obtain ⟨_,hh,t,ht,rfl⟩ := Submodule.mem_sup.mp (h my)
  obtain ⟨s,hs,r,hr,rfl⟩ := Submodule.mem_sup.mp hh
  obtain ⟨k₁,rfl⟩ := Submodule.mem_span_singleton.mp hr
  obtain ⟨k₂,rfl⟩ := Submodule.mem_span_singleton.mp ht
  rw [add_assoc] at my ⊢
  apply Submodule.add_mem_sup hs
  apply confine_iff.mpr
  have inc : pieces f L ≤ L := Submodule.span_le.mpr fun _ h => h.1
  refine ⟨(L.add_mem_iff_right (inc hs)).mp my,?_⟩
  intro l no
  have ml : l ∈ U := of_not_not fun m => no (mem_compl.mpr m)
  simp [miss a (by simp [W]) l ml,miss b (by simp [W]) l ml]

end FiveRoom
end

-- TenRest
/-! Losing two local groups costs at most two dimensions on the relation side. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

namespace FiveRoom
variable (q : FiveRoom f L)
include q

theorem rest (i j : I)
    (h : L ≤ pieces f L ⊔ confined L (group f i ∪ group f j)ᶜ) :
    finrank F L ≤ finrank F (confined L (group f i ∪ group f j)ᶜ) + 2 := by
  let A := confined L (group f i)
  let B := confined L (group f j)
  let C := confined L (group f i ∪ group f j)ᶜ
  have le : pieces f L ≤ (A ⊔ B) ⊔ C := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,t,z⟩
    have localize (p : I) (e : Same f p t) : x ∈ confined L (group f p) := by
      apply confine_iff.mpr
      exact ⟨m,fun k n => z k (fun u => n (mem_filter.mpr ⟨mem_univ _,fun v =>
        (e v).trans (u v)⟩))⟩
    by_cases a : Same f i t
    · exact Submodule.mem_sup_left (Submodule.mem_sup_left (localize _ a))
    by_cases b : Same f j t
    · exact Submodule.mem_sup_left (Submodule.mem_sup_right (localize _ b))
    apply Submodule.mem_sup_right
    refine confine_iff.mpr ⟨m,?_⟩
    intro k nk
    apply z
    intro e
    rcases mem_union.mp (of_not_not fun n => nk (mem_compl.mpr n)) with p|p
    · exact a (fun v => ((mem_filter.mp p).2 v).trans (e v).symm)
    exact b (fun v => ((mem_filter.mp p).2 v).trans (e v).symm)
  have := Submodule.finrank_mono (h.trans (sup_le le le_sup_right))
  have := Submodule.finrank_sup_add_finrank_inf_eq (A ⊔ B) C
  have := Submodule.finrank_sup_add_finrank_inf_eq A B
  have la : finrank F A ≤ 1 := q.single _
  have lb : finrank F B ≤ 1 := q.single _
  change finrank F L ≤ finrank F C + 2
  omega

end FiveRoom
end

-- TenDual
/-! The four group labels have a dual basis of rank-one matrices. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.dual_four (r : Ready a b c) (w : width H ≤ 2)
    (d : finrank F H = 4) (fit : Fits a H S) (len : S.card ≤ 22)
    (Q : Fin 4 → Finset S) (big : ∀ i, 5 ≤ (Q i).card)
    (dis : ∀ i j, i ≠ j → Disjoint (Q i) (Q j))
    (p : Fin 4 → S) (same : ∀ i, ∀ j ∈ Q i, Same (front a H S) (p i) j) :
    ∃ x : Fin 4 → H, (∀ z, ∃ w : V, z = ∑ i, w i • x i) ∧
      (∀ i j, front a H S (x i) (p j) = (Pi.single i 1 : V) j) ∧ ∀ i, rk (x i).val ≤ 1 := by
  let D : H →ₗ[F] V := LinearMap.pi fun i => (LinearMap.proj (p i)).comp (front a H S)
  let R (W : Finset (Fin 4)) := S \ (W.biUnion Q).image Subtype.val
  have limit (W : Finset (Fin 4)) : (R W).card + 5*W.card ≤ S.card := by
    have sub : (W.biUnion Q).image Subtype.val ⊆ S := by
      intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact j.property
    have y : ∑ _ ∈ W, 5 ≤ ∑ i ∈ W, (Q i).card := sum_le_sum (fun i _ => big i)
    rw [sum_const,smul_eq_mul] at y
    have q := card_le_card sub
    unfold R
    rw [card_sdiff_of_subset sub]
    rw [card_image_of_injective _ Subtype.val_injective,card_biUnion (fun i _ j _ => dis i j)] at q ⊢
    rw [Nat.mul_comm 5]
    omega
  have miss (x : H) (W : Finset (Fin 4)) (z : ∀ i ∈ W, D x i = 0) :
      onSet (R W) (a x.val) := by
    intro i hi
    by_cases m : i ∈ S
    · obtain ⟨j,t,rfl⟩ := mem_image.mp (show i ∈ (W.biUnion Q).image Subtype.val from
        of_not_not fun b => hi (mem_sdiff.mpr ⟨m,b⟩))
      obtain ⟨k,q,h⟩ := mem_biUnion.mp t
      exact ((same _ _ h) x).symm.trans (z k q)
    exact fit _ x.property _ m
  have few (x : H) (W : Finset (Fin 4)) (z : ∀ i ∈ W, D x i = 0) :
      weight a x.val ≤ (R W).card := by
    apply card_le_card
    intro i hi
    exact of_not_not fun n => one_ne_zero ((mem_filter.mp hi).2.symm.trans (miss x W z i n))
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    by_contra n
    have dist := few x univ (by simp [eq])
    have u := limit univ
    rw [card_univ,Fintype.card_fin] at u
    have low := ((block_table r.exact r.n).1 _ _ (fits a x.val)
      (.inl ((width_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr x.property)).trans w))).first
    rw [lineOf,finrank_span_singleton (show x.val ≠ 0 from fun h => n (Subtype.ext h))] at low
    unfold weight at dist
    omega
  have sur : Function.Surjective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (d.trans vdim.symm)).mp inj
  choose x hx using fun i => sur (Pi.single i 1)
  refine ⟨x,?_,fun i j => congrFun (hx i) j,?_⟩
  · intro z
    refine ⟨D z,inj ?_⟩
    rw [map_sum]
    simp_rw [map_smul,hx]
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  intro i
  have b := limit (univ.erase i)
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  have l := few (x i) (univ.erase i) (fun k m => by
    rw [hx,Pi.single_eq_of_ne (mem_erase.mp m).1])
  have := (test_budget r.exact.cycle (x i).val).1
  omega
end

-- TenHeight
/-! Removing two rank-one basis vectors preserves at least two image directions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem height_join (H K : Space) : height (H ⊔ K) ≤ height H + height K := by
  have le : height (H ⊔ K) ≤ finrank F (Out H ⊔ Out K : Submodule F V) := by
    apply height_le
    intro x m t
    obtain ⟨y,k,z,h,rfl⟩ := Submodule.mem_sup.mp m
    rw [mv_sum]
    exact Submodule.add_mem_sup (values H ⟨_,k⟩ t) (values K ⟨_,h⟩ t)
  have z := Submodule.finrank_sup_add_finrank_inf_eq (Out H) (Out K)
  rw [out_dim,out_dim] at z
  omega

theorem high_two {K : Space} (h : height H = 4)
    (x : Fin 4 → H) (gen : ∀ z, ∃ w : V, z = ∑ i, w i • x i)
    (low : ∀ i, rk (x i).val ≤ 1) (i j : Fin 4)
    (rest : ∀ k, k ≠ i → k ≠ j → (x k).val ∈ K) :
    2 ≤ height K := by
  let A := lineOf (x i).val
  let B := lineOf (x j).val
  have le : H ≤ K ⊔ (A ⊔ B) := by
    intro z m
    let y : H := ⟨z,m⟩
    obtain ⟨w,p⟩ := gen y
    change H.subtype y ∈ _
    rw [p,map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases e : k = i
    · subst k
      exact Submodule.mem_sup_right (Submodule.mem_sup_left (mem_line _))
    by_cases f : k = j
    · subst k
      exact Submodule.mem_sup_right (Submodule.mem_sup_right (mem_line _))
    exact Submodule.mem_sup_left (rest k e f)
  have := (height_mono le).trans (height_join _ _)
  have := height_join A B
  have u : height A ≤ 1 := (height_line _).le.trans (low i)
  have v : height B ≤ 1 := (height_line _).le.trans (low j)
  omega
end

-- TenPairOff
/-! Two untouched groups would force a full block on thirty positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.unused (r : Ready a b c) (U : Finset S) (big : 10 ≤ U.card)
    (len : 21 ≤ S.card)
    (loss : finrank F (relations c S) ≤ finrank F (confined (relations c S) Uᶜ) + 2)
    (high : 2 ≤ height (part a (Uᶜ.image Subtype.val))) : False := by
  let R := Uᶜ.image Subtype.val
  have lo := relations_low c S
  have z := group_rank c Uᶜ
  have d := ((readAt R).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at d
  have q : R.card = Uᶜ.card := card_image_of_injective _ Subtype.val_injective
  rw [card_compl,Fintype.card_coe] at z q
  have h := (neighbour_caps r.exact (inside_fit a R)).2
  have cap : width (away c R) ≤ 2 := by
    change 2 ≤ height (away a Rᶜ) at high
    omega
  have dim := (rectangle (away c R)).trans (Nat.mul_le_mul cap (Eighteen.area _).2)
  have t := ((block_table r.exact r.n).2.2 _ _ (off_fit c R) (.inl cap)).eighth
  rw [card_compl] at t
  have := r.n
  unfold away at dim t
  unfold R at *
  omega
end

-- TenRoomData
/-! A full-height four-space on at most 22 cannot carry five pivots of distance five. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.room (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : finrank F H = 4) (h : height H = 4)
    (many : 5 ≤ finrank F (Binary.allowed (front a H S) (relations c S)))
    (dist : ∀ x ∈ Binary.allowed (front a H S) (relations c S), x ≠ 0 →
      ∀ s, onSet s x → 5 ≤ s.card) : FiveRoom (front a H S) (relations c S) := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  let f := front a H S
  have cap := (neighbour_caps r.exact fit).2
  have no := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have few : finrank F (relations c S) ≤ 6 := by
    have := relations_high (c:=c) (T:=S) (by omega)
    omega
  have q : FiveRoom f (relations c S) :=
    ⟨fun i => (s i).mp i.property,by rwa [Fintype.card_coe],many,few,
     r.singleton s sm w d.ge many few dist,dist⟩
  exact q

theorem residual {x : Fin 4 → H} {p : Fin 4 → S}
    (fit : Fits a H S) (h : height H = 4)
    (g : ∀ z, ∃ w : V, z = ∑ i, w i • x i)
    (low : ∀ i, rk (x i).val ≤ 1)
    (u : ∀ i j, i ≠ j → front a H S (x i) (p j) = 0)
    (i k : Fin 4) :
    2 ≤ height (part a ((group (front a H S) (p i) ∪ group (front a H S) (p k))ᶜ.image Subtype.val)) := by
  let f := front a H S
  let U := group f (p i) ∪ group f (p k)
  refine high_two h x g low i k ?_
  intro t ti tk
  apply away_iff.mpr
  intro b mb
  by_cases sb : b ∈ S
  · let y : S := ⟨b,sb⟩
    have m : y ∈ U := of_not_not fun no =>
      mem_compl.mp mb (mem_image.mpr ⟨y,mem_compl.mpr no,rfl⟩)
    rcases mem_union.mp m with v|v
    · exact ((mem_filter.mp v).2 (x t)).symm.trans (u _ _ ti)
    exact ((mem_filter.mp v).2 (x t)).symm.trans (u _ _ tk)
  exact fit _ (x t).property _ sb
end

-- TenForbid
/-! A full-height four-space on at most 22 cannot carry five pivots of distance five. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

theorem Ready.forbid (r : Ready a b c) (s : IsSupport (a.domRestrict H) S)
    (sm : S.card ≤ 22) (w : width H ≤ 2) (d : finrank F H = 4) (h : height H = 4)
    (many : 5 ≤ finrank F (Binary.allowed (front a H S) (relations c S)))
    (dist : ∀ x ∈ Binary.allowed (front a H S) (relations c S), x ≠ 0 →
      ∀ s, onSet s x → 5 ≤ s.card) : False := by
  have fit : Fits a H S := fun _ m => on_actual s ⟨_,m⟩
  have lo := r.four fit (.inl w) d.ge
  let f := front a H S
  have q : FiveRoom f (relations c S) := r.room s sm w d h many dist
  obtain ⟨Q,p,l,j,z⟩ := Edge.get_groups (h:=f) (L:=relations c S) q.four.ge q.single q.dist
  obtain ⟨x,g,dual,low⟩ := r.dual_four w d fit sm Q l j p z
  have u (i j) (n : i ≠ j) : f (x i) (p j) = 0 :=
    by unfold f; rw [dual,Pi.single_eq_of_ne n.symm]
  obtain ⟨i,k,ne,off⟩ := q.free x g p u
  let U := group f (p i) ∪ group f (p k)
  have large : 10 ≤ U.card := by
    have sub (t) : Q t ⊆ group f (p t) :=
      fun a m => mem_filter.mpr ⟨mem_univ _,z t a m⟩
    apply le_trans _ (card_le_card (union_subset_union (sub i) (sub k)))
    rw [card_union_of_disjoint (j i k ne)]
    exact Nat.add_le_add (l i) (l k)
  refine r.unused U large lo ?_ ?_
  · have aux (W : Finset S) (b : finrank F (relations c S) ≤
          finrank F (confined (relations c S) W) + 2) (e : ∀ t, t ∈ W ↔ t ∉ U) :
          finrank F (relations c S) ≤ finrank F (confined (relations c S) Uᶜ) + 2 := by
      rwa [show Uᶜ = W from Finset.ext fun t => mem_compl.trans (e t).symm]
    refine aux _ (q.rest (p i) (p k) off) ?_
    simp [U]
  exact residual (x:=x) (p:=p) fit h g low u i k
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- GateTwo
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Ready
variable (r : Ready a b c)
include r

theorem below_eight (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) :
    finrank F (away a S) ≤ 7 := by
  have h := r.plane10 u hu P dp S (on_actual s)
  by_cases eq : S.card = 10
  · have := ((Advance.small_plane r.exact r.n hu dp s eq.le).2.1 eq).1
    omega
  have w := (ruling_neighbours r.exact hu (P:=P) (by omega) s).small_width
  have t := ((block_table r.exact r.n).1 _ _ (off_fit a S) (.inl
    (show width (away a S) ≤ 2 by omega))).eighth
  rw [card_compl] at t
  have := r.n
  omega

theorem neighbours21 (w : width H ≤ 1) (fit : Fits b H S) :
    (2 ≤ finrank F H → 21 ≤ S.card + finrank F (away c S)) ∧
    (3 ≤ finrank F H → 25 ≤ S.card + finrank F (away c S)) := by
  have aux (i : ℕ) (n : i = 2 ∨ i = 3) (d : i ≤ finrank F H) :
      ∃ T ⊆ S, ∃ v : V, v ≠ 0 ∧ ∃ Q : Submodule F V, finrank F Q = i ∧
        IsSupport ((b.comp (ruling v)).domRestrict Q) T := by
    obtain ⟨L,s,m⟩ := take_dim H d
    obtain ⟨v,nv,Q,q,h⟩ := row_rep L ((width_mono s).trans w) (by omega)
    let y := (b.comp (ruling v)).domRestrict Q
    let T := univ.filter fun i => ∃ x, y x i ≠ 0
    have p : IsSupport y T := fun i => by simp [T]
    refine ⟨T,?_,v,nv,Q,q.trans m,p⟩
    intro i mi
    obtain ⟨x,hx⟩ := (p i).mp mi
    exact of_not_not fun z => hx (fit _ (s (h x)) _ z)
  constructor
  · intro d
    obtain ⟨T,p,v,nv,Q,q,l⟩ := aux 2 (.inl rfl) d
    have := ((ruling_neighbours r.exact nv (P:=Q) (by omega) l).shorten p).2
    have := r.below_eight nv q l
    omega
  intro d
  obtain ⟨T,p,v,nv,Q,q,l⟩ := aux 3 (.inr rfl) d
  have := ((ruling_neighbours r.exact nv (P:=Q) (by omega) l).shorten p).2
  have := triple_small r.exact r.n (fun z nz => (NextFull.full24 r.exact.cycle.cycle r.n z nz).1)
    (block_table r.exact r.n).2.2 nv l q ((Advance.triples18 r.exact r.n v nv).1 _ q _ (on_actual l))
  omega

theorem near_seven (w : width H ≤ 2) (fit : Fits a H S)
    (d : 5 ≤ finrank F H) :
    (2 ≤ finrank F (away c S) → S.card ≤ 21 + finrank F (part a S)) ∧
    (3 ≤ finrank F (away c S) → S.card ≤ 17 + finrank F (part a S)) := by
  have q := (rectangle H).trans (Nat.mul_le_mul_right _ w)
  have h := (neighbour_caps r.exact fit).2
  have t := r.cycle.neighbours21 (H:=away c S) (by omega) (off_fit c S)
  rw [card_compl] at t
  have := r.n
  have := card_le_univ S
  unfold part
  omega

end Ready
end

-- GatePin
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Ready
variable (r : Ready a b c)
include r

theorem five_pin (w : width (part a S) ≤ 2) (d : 5 ≤ finrank F (part a S))
    (p : ∀ U ⊆ S, 25 ≤ U.card → width (part a U) = 2 → finrank F (away b U) ≤ 2)
    (p' : ∀ U ⊆ S, 24 ≤ U.card → width (part a U) = 2 → finrank F (away b U) ≤ 3) :
    26 ≤ S.card := by
  by_contra! bad
  obtain ⟨T,t,sub⟩ := trim (inside_fit a S)
  change IsSupport (a.domRestrict (part a S)) T at t
  have eq : part a S = part a T :=
    le_antisymm (in_short (show Fits a (part a S) T from fun x m => on_actual t ⟨_,m⟩))
      (part_le a sub)
  rw [eq] at t w d
  have n := card_le_card sub
  have u := r.five (inside_fit a T) (.inl w) d
  have l := ((block_table r.exact r.n).1 _ _ (inside_fit a T) (.inl w)).sixth
  change 6 ≤ finrank F (part a T) → 27 ≤ T.card at l
  have wh := rectangle (part a T)
  have w2 : width (part a T) = 2 := by
    have := wh.trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have h3 := wh.trans (Nat.mul_le_mul_right _ w)
  have b1 := p T sub
  have b2 := p' T sub u w2
  have c1 := (r.near_seven w (inside_fit a T) d).2
  have cw := (neighbour_caps r.exact (H:=part a T) (S:=T) (inside_fit a T)).2
  have c2 := (rectangle (away c T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  obtain ⟨k,cost,v⟩ := flipped_rate (H:=part a T) (by omega) w2 (by omega)
  have z := actual_cost r.exact cost t
  have := v.2.2.2.2.2.2.2.1 d
  have := v.2.2.2.2.2.2.2.2.1 d
  omega

theorem pin_iff (T : Finset I) (wT : width (part a T) ≤ 2) (lo : 25 ≤ T.card)
    (p : ∀ U ⊆ T, 25 ≤ U.card → width (part a U) = 2 → finrank F (away b U) ≤ 2)
    (u : S ⊆ T) (ws : width (part a S) ≤ 2) (d : 5 ≤ finrank F (part a S)) :
    26 ≤ S.card := by
  refine r.five_pin ws d (fun _ t => p _ (t.trans u)) ?_
  intro V sub n w
  by_cases l : 25 ≤ V.card
  · exact (p V (sub.trans u) l w).trans (by decide)
  obtain ⟨X,low,hi,eq⟩ := exists_subsuperset_card_eq (sub.trans u) (by omega) lo
  have two := w.ge.trans (width_mono (part_le a low))
  have y : finrank F (away b X) ≤ 2 := by
    apply p _ hi eq.ge
    have cap := width_mono (part_le a hi)
    omega
  have := grow_off b low
  omega

end Ready
end

-- GateSetup
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

structure Gate (a b c : M →ₗ[F] (I → F)) (H : Space) (S : Finset I) : Prop
    extends Local a b c H S where
  r : Ready a b c
  entire : H = part a S
  tall : height H = 4
  cb : finrank F (away b S) = 2
  cc : finrank F (away c S) = 0
  cost : Cost H (S.card - 6)
  secure : ∀ U ⊆ S, 25 ≤ U.card → Costing.width (part a U) = 2 → finrank F (away b U) ≤ 2
namespace Ready
variable (r : Ready a b c)
include r

theorem gate (cases :
      (T.card ≤ 28 ∧ finrank F (part a T) = 6) ∨
      (T.card ≤ 30 ∧ finrank F (part a T) = 7))
    (w : width (part a T) = 2)
    (p : ∀ U ⊆ T, 25 ≤ U.card → Costing.width (part a U) = 2 → finrank F (away b U) ≤ 2) :
    Gate a b c (part a T) T ∧
      (finrank F (part a T) = 6 → T.card = 28) ∧
      (finrank F (part a T) = 7 → T.card = 30) := by
  obtain ⟨U,t,sub⟩ := trim (inside_fit a T)
  change IsSupport (a.domRestrict (part a T)) U at t
  have f : Fits a (part a T) U := fun x m => on_actual t ⟨x,m⟩
  have eq : part a T = part a U := le_antisymm (in_short f) (part_le a sub)
  have small := card_le_card sub
  have y := ((block_table r.exact r.n).1 _ _ f (.inl w.le)).sixth (by omega)
  have b' := p U sub (by omega) (by rw [← eq];exact w)
  have cw := (neighbour_caps r.exact f).2
  have c' := (rectangle (away c U)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have caps := r.near_seven w.le f (by omega)
  rw [← eq] at caps
  have lo := (rectangle (part a T)).trans (Nat.mul_le_mul_right _ w.le)
  have hi := (Eighteen.area (part a T)).2
  obtain ⟨k,cost,m⟩ := flipped_rate (H:=part a T) (by omega) w (by omega)
  have pay := actual_cost r.exact cost t
  have a1 := m.2.2.2.2.2.2.2.2.2.1 (by omega)
  have a2 := m.2.2.2.2.2.2.2.2.2.2.1 (by omega)
  have a3 := m.2.2.2.2.2.2.2.2.2.2.2.1
  have full : height (part a T) = 4 := by omega
  have same : U = T := eq_of_subset_of_card_le sub (by omega)
  subst U
  refine ⟨⟨⟨r.exact,r.n,w,t⟩,r,rfl,full,by omega,by omega,weak cost (by omega),p⟩,
    by omega,by omega⟩

end Ready
end

-- GateSteps
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open TableProof TableProof.Board FullFive ShortPlane Advance
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T U : Finset I}

namespace Gate
variable (g : Gate a b c H S)
include g

theorem side (W : Finset S) :
    W.card ≤ (original a H S W).card ∧ original a H S W ⊆ S ∧
    finrank F H ≤ W.card + finrank F (part a (S \ original a H S W)) := by
  have low : W.card ≤ (original a H S W).card := by
    unfold original
    rw [card_image_of_injective _ Subtype.val_injective]
    apply card_le_card
    intro i mi
    exact mem_biUnion.mpr ⟨i,mi,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩
  have l := Change.tail_size (front a H S) W
  have z := Submodule.finrank_mono (in_short (g.tail_fit W))
  have v := ((readAt W).comp (front a H S)).range.finrank_le
  rw [finrank_pi,Fintype.card_coe] at v
  change Change.readRank (front a H S) W ≤ W.card at v
  unfold part
  refine ⟨low,?_,by omega⟩
  intro j m
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  exact i.property

theorem contained (p : T ⊆ S) :
    width (part a T) ≤ 2 ∧ (5 ≤ finrank F (part a T) → width (part a T) = 2) := by
  have w := g.width
  rw [g.entire] at w
  have h := (width_mono (part_le a p)).trans w.le
  have q := (rectangle (part a T)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  exact ⟨h,fun _ => by omega⟩

omit g [Fintype I] in
theorem no_hit {m : ℕ}
    (p : ∀ W : Finset S, W.card < m →
      ∀ x ∈ (pack H).range, x ∈ away b (S \ original a H S W) → x ∈ away b S) :
    Change.LowerStep (Change.start (front a H S)) (echoes b H S) ∅ m := by
  intro e _ d md nz
  by_contra! small
  let W := Change.hit ∅ (e.f d)
  have n : d ≠ 0 := fun z => nz (by rw [z,map_zero];exact fun _ _ => rfl)
  obtain ⟨v,rfl⟩ := md
  apply n
  apply LinearMap.mem_ker.mp
  apply p _ small _ (LinearMap.mem_range_self _ v)
  apply away_iff.mpr
  intro i mi
  obtain ⟨a',b'⟩ := mem_sdiff.mp mi
  by_contra ne
  obtain ⟨k,z,t⟩ := e.left (((readAt S).comp (b.comp (pack H))) v) ⟨i,a'⟩ ne
  have mk : k ∈ W := Change.has.mpr ⟨notMem_empty _,t⟩
  exact b' (mem_image.mpr ⟨⟨i,a'⟩,mem_biUnion.mpr
    ⟨k,mk,mem_filter.mpr ⟨mem_univ _,fun u => (z u).symm⟩⟩,rfl⟩)

theorem start_six (sz : S.card = 28) (d : finrank F H = 6) :
    Change.LowerStep (Change.start (front a H S)) (echoes b H S) ∅ 2 := by
  apply no_hit
  intro W small x _ ax
  let U := S \ original a H S W
  have p : U ⊆ S := sdiff_subset
  have five : 5 ≤ finrank F (part a U) := by have := (g.side W).2.2;unfold U; omega
  have w := g.width
  rw [g.entire] at w
  have z := g.r.pin_iff S w.le (by omega) g.secure p (g.contained p).1 five
  have u := g.secure U p (by omega) ((g.contained p).2 five)
  have eq := Submodule.eq_of_le_of_finrank_le (off_le b p) (u.trans g.cb.ge)
  exact eq.symm ▸ (show x ∈ away b U from ax)

end Gate
end

end Audit43.Binary.Eight.Early.PlaneRise
end
