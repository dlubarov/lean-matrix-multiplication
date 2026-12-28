import BinaryMM.C17Weighted

/-!
# 18. Seven-dimensional neighbours
-/

set_option autoImplicit false

-- RulingGroups
/-! Count only those triples for which the shared kernel is properly enlarged. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

def strip (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (P : Flats) :=
  testSet (E ⊓ unseen b c u P) \ testSet (E ⊓ unseen b c u ⊤)

def groups (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) :=
  (spanRange ⊥ ⊤ 3).filter fun P => (strip b c u E P).Nonempty

theorem strip_iff : x ∈ strip b c u E P ↔
    x ∈ E ∧ x ∈ unseen b c u P ∧ x ∉ unseen b c u ⊤ := by
  simp only [strip,mem_sdiff,mem_testSet,Submodule.mem_inf]
  tauto

theorem strip_ne (h : x ∈ strip b c u E P) : x ≠ 0 :=
  fun z => (strip_iff.mp h).2.2 (z ▸ Submodule.zero_mem _)

theorem strip_hidden (d : finrank F P = 3) :
    x ∈ strip b c u E P ↔ x ∈ E ∧ hidden b c u x = P := by
  rw [strip_iff]
  refine ⟨fun ⟨m,h,k⟩ => ⟨m,unseen_unique h d k⟩,fun ⟨m,k⟩ => ⟨m,
    unseen_iff.mpr k.ge,?_⟩⟩
  intro l
  rw [← k,unseen_top.mp l,finrank_top,vdim] at d
  contradiction

theorem strip_card (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (P : Flats) :
    (strip b c u E P).card = 2^(room b c u E P) - 2^(room b c u E ⊤) := by
  rw [strip,card_sdiff_of_subset (testSet_mono unseen_common),testSet_card,testSet_card]

theorem group_dim (g : P ∈ groups b c u E) : finrank F P = 3 :=
  (in_range.mp (mem_filter.mp g).1).2.2

theorem group_vec (g : P ∈ groups b c u E) (inc : E ≤ neighbour b c u v) : v ∈ P := by
  obtain ⟨x,m⟩ := (mem_filter.mp g).2
  obtain ⟨mx,eq⟩ := (strip_hidden (group_dim g)).mp m
  rw [← eq]
  exact hidden_iff.mpr (inc mx)

theorem group_gap (g : P ∈ groups b c u E) : room b c u E ⊤ < room b c u E P := by
  have h := card_pos.mpr (mem_filter.mp g).2
  rw [strip_card] at h
  exact lt_of_not_ge fun l => Nat.not_lt_of_le (Nat.pow_le_pow_right (by decide : 0 < 2) l)
    (by omega)

theorem group_sum (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) :
    room b c u E ⊤ + (∑ P ∈ groups b c u E, (room b c u E P - room b c u E ⊤))
    ≤ finrank F E := room_sum b c u E _ fun _ h => group_dim h

theorem group_count (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) :
    room b c u E ⊤ + (groups b c u E).card ≤ finrank F E := by
  apply le_trans _ (group_sum b c u E)
  apply Nat.add_le_add_left
  simpa only [sum_const,smul_eq_mul,mul_one] using
    sum_le_sum (s:=groups b c u E) (fun P h => show 1 ≤ room b c u E P - room b c u E ⊤
      from Nat.sub_pos_of_lt (group_gap h))

def remainder (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) :=
  (testSet E).filter fun x => finrank F (hidden b c u x) ≤ 2

theorem group_partition (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (p : M → ℕ) :
    ∑ x ∈ testSet E, p x = (∑ x ∈ testSet (E ⊓ unseen b c u ⊤), p x) +
      (∑ P ∈ groups b c u E, ∑ x ∈ strip b c u E P, p x) +
      ∑ x ∈ remainder b c u E, p x := by
  let D := fun x => finrank F (hidden b c u x)
  let B := (testSet E).filter fun x => ¬ D x ≤ 2
  let A := B.filter fun x => ¬ x ∈ unseen b c u ⊤
  have dim (x) (m : x ∈ A) : D x = 3 := by
    obtain ⟨h,q⟩ := mem_filter.mp m
    have gt := (mem_filter.mp h).2
    have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (mt unseen_top.mpr q))
    rw [finrank_top,vdim] at lt
    exact le_antisymm (Nat.le_of_lt_succ lt) (lt_of_not_ge gt)
  have all (x) (m : x ∈ A) : hidden b c u x ∈ groups b c u E := by
    have d := dim x m
    exact mem_filter.mpr ⟨in_range.mpr ⟨bot_le,le_top,d⟩,
      x,(strip_hidden d).mpr ⟨mem_testSet.mp (mem_filter.mp (mem_filter.mp m).1).1,rfl⟩⟩
  have first : B.filter (fun x => x ∈ unseen b c u ⊤) = testSet (E ⊓ unseen b c u ⊤) := by
    ext x
    simp only [B,mem_filter,mem_testSet,Submodule.mem_inf]
    exact ⟨fun ⟨⟨h,_⟩,q⟩ => ⟨h,q⟩, fun ⟨h,q⟩ =>
      ⟨⟨h,by unfold D; rw [unseen_top.mp q,finrank_top,vdim]; decide⟩,q⟩⟩
  have fibre (P) (g : P ∈ groups b c u E) :
      A.filter (fun x => hidden b c u x = P) = strip b c u E P := by
    ext x
    rw [mem_filter,strip_hidden (group_dim g)]
    refine ⟨fun ⟨m,h⟩ => ⟨mem_testSet.mp (mem_filter.mp (mem_filter.mp m).1).1,h⟩,
      fun ⟨m,h⟩ => ⟨?_,h⟩⟩
    have d : D x = 3 := by unfold D; rw [h,group_dim g]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_testSet.mpr m,by omega⟩,
      (strip_iff.mp ((strip_hidden (group_dim g)).mpr ⟨m,h⟩)).2.2⟩
  have ha := sum_fiberwise_of_maps_to all p
  rw [sum_congr rfl (fun P g => congrArg (fun T => ∑ x ∈ T, p x) (fibre P g))] at ha
  have hb := sum_filter_add_sum_filter_not B (fun x => x ∈ unseen b c u ⊤) p
  rw [first] at hb
  rw [ha,hb,add_comm]
  exact (sum_filter_add_sum_filter_not (testSet E) (fun x => D x ≤ 2) p).symm

end Audit43.Binary.Eight.Global
end

-- OneUnseenThree
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {Q R : Submodule F V} {x y z : M} {S : Finset I}

/-- An active position on a proper subspace is hit by a word outside it,
by adding a subspace word if necessary. -/
theorem hits_outside (sub : Z ≤ H) (sm : finrank F Z < finrank F H)
    (mz : z ∈ Z) {i : I} (hit : c z i ≠ 0) : ∃ x ∈ H, x ∉ Z ∧ i ∈ supp c x := by
  have bad : ¬ H ≤ Z := fun h => sm.not_ge (Submodule.finrank_mono h)
  obtain ⟨p,hp,np⟩ := Set.not_subset.mp (show ¬ (H : Set M) ⊆ Z from bad)
  rcases binary_scalar (c p i) with h|h
  · refine ⟨p+z,H.add_mem hp (sub mz),?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    · intro m
      have k := Z.add_mem m mz
      rw [add_assoc,Square.twice,add_zero] at k
      exact np k
    rw [map_add,Pi.add_apply,h,zero_add]
    exact (binary_scalar _).resolve_left hit
  exact ⟨p,hp,np,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

/-- A nine outside the fully disjoint subspace uses exactly one
nonzero ruling label. Its opposite neighbour is a full block. -/
theorem nine_full (e : Exact a b c) (one : RankOneFourteen c) (nv : v ≠ 0)
    (mx : x ∈ neighbour b c u v) (nz : x ∉ unseen b c u ⊤)
    (wx : weight c x = 9) :
    rk x = 2 ∧ finrank F (away a (supp c x)) = 8 := by
  have nx : x ≠ 0 := fun eq => nz (eq ▸ Submodule.zero_mem _)
  have r := rank_short e one nx (by omega)
  have h := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (mt unseen_top.mpr nz))
  rw [finrank_top,vdim] at h
  have eq := exact_charge_right e.cycle.cycle (fits c x)
  rw [height_line,r] at eq
  have m := neighbour_mask e nv mx
  have t := test_budget e x
  dsimp only at t
  rw [r] at t
  exact ⟨r,by omega⟩

theorem unseen_unique_three (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (ind : IndependentPairs a b)
    (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (dQ : finrank F Q = 3) (dR : finrank F R = 3)
    (bigQ : 3 ≤ finrank F (E ⊓ unseen b c u Q : Space))
    (bigR : 3 ≤ finrank F (E ⊓ unseen b c u R : Space)) :
    Q = R := by
  by_contra ne
  obtain ⟨q,t,wq⟩ := unseen_rigid e n pb low one nu nv inc dQ bigQ
  obtain ⟨r,_,wr⟩ := unseen_rigid e n pb low one nu nv inc dR bigR
  let T := E ⊓ unseen b c u ⊤
  have dt : finrank F T = 2 := t
  obtain ⟨p,hp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=T) (by intro z; rw [z,finrank_bot] at dt; contradiction)
  obtain ⟨i,mi⟩ := Finset.card_pos.mp (show 0 < (supp c p).card from
    lt_of_lt_of_le (by decide : 0 < 8) (weight_low low np))
  have bit : c p i ≠ 0 := fun z => one_ne_zero ((Finset.mem_filter.mp mi).2.symm.trans z)
  obtain ⟨x,hx,tx,ix⟩ := hits_outside (H:=E ⊓ unseen b c u Q) unseen_common (by omega) hp bit
  obtain ⟨z,hz,tz,iz⟩ := hits_outside (H:=E ⊓ unseen b c u R) unseen_common (by omega) hp bit
  have wx := wq _ hx tx
  have wz := wr _ hz tz
  have nx : x ∉ unseen b c u ⊤ := fun m => tx ⟨hx.1,m⟩
  have nz : z ∉ unseen b c u ⊤ := fun m => tz ⟨hz.1,m⟩
  have neq : hidden b c u x ≠ hidden b c u z := by
    rw [unseen_unique hx.2 dQ nx,unseen_unique hz.2 dR nz]
    exact ne
  obtain ⟨rx,fx⟩ := nine_full e one nv (inc hx.1) nx wx
  obtain ⟨rz,fz⟩ := nine_full e one nv (inc hz.1) nz wz
  have dis := ShortPair.disjoint_short e n pa ind low one nv (inc hx.1) (inc hz.1)
    rx rz fx fz wx.ge wz.ge (by intro eq; exact neq (by rw [eq])) (.inl neq)
  exact Finset.disjoint_left.mp dis ix iz

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

-- LateGroups
/-! Shape of the shared kernel and of each nonempty group. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

structure LocalData (a b c : M →ₗ[F] (I → F)) (u v : V) (E : Space) : Prop where
  e : Exact a b c
  n : Fintype.card I ≤ 42
  pa : Profile23 a
  pb : Profile23 b
  ind : IndependentPairs a b
  low : MinimumEight c
  one : RankOneFourteen c
  nu : u ≠ 0
  nv : v ≠ 0
  inc : E ≤ neighbour b c u v
  long : 14 ≤ weight b (ruling u v)

theorem group_large (g : P ∈ groups b c u E) (d : room b c u E ⊤ = 2) :
    3 ≤ room b c u E P := by have := group_gap g; omega

def saving (c : M →ₗ[F] (I → F)) (x : M) : ℕ :=
  if rk x = 2 then 11 - weight c x else 0

theorem savings_cast (c : M →ₗ[F] (I → F)) (E : Space) [Fintype E] :
    (∑ x : E, if rk x.val = 2 then max (0:ℤ) (11 - (weight c x.val : ℤ)) else 0) =
    ↑(∑ x ∈ testSet E, saving c x) := by
  rw [Nat.cast_sum,sum_subtype (p:=fun x : M => x ∈ E) (testSet E)
    (fun _ => mem_testSet) (fun x => (saving c x : ℤ))]
  apply sum_congr rfl
  intro x _
  unfold saving
  split_ifs <;> omega

theorem saving_small (e : Exact a b c) (low : MinimumEight c) (x : M) :
    saving c x ≤ 3 ∧ (x = 0 → saving c x = 0) := by
  have k := (test_budget e x).1
  by_cases z : x = 0
  · have w : weight c x = 0 := by simp [weight,supp,ones,z]
    unfold saving; split_ifs <;> omega
  have r := weight_low low z
  simp only [z,false_implies,and_true]; unfold saving; split_ifs <;> omega

theorem saving_top (e : Exact a b c) (low : MinimumEight c)
    (u : V) (E : Space) :
    ∑ x ∈ testSet (E ⊓ unseen b c u ⊤), saving c x ≤ 3 * (2 ^ room b c u E ⊤ - 1) := by
  let H := E ⊓ unseen b c u ⊤
  have m : (0:M) ∈ testSet H := mem_testSet.mpr (Submodule.zero_mem _)
  have r := sum_le_card_nsmul ((testSet H).erase 0) (saving c) 3
    (fun x _ => (saving_small e low x).1)
  have eq := sum_erase_add _ (saving c) m
  rw [(saving_small e low 0).2 rfl,add_zero] at eq
  rw [card_erase_of_mem m,testSet_card,smul_eq_mul,mul_comm,eq] at r
  exact r

variable (f : LocalData a b c u v E)
include f

theorem LocalData.cap : room b c u E ⊤ ≤ 2 := unseen_two f.n f.pb f.low f.nu E

theorem LocalData.unique (d : room b c u E ⊤ = 2) : (groups b c u E).card ≤ 1 :=
  card_le_one.mpr fun _ i _ j => unseen_unique_three f.e f.n f.pa f.pb f.ind f.low
    f.one f.nu f.nv f.inc (group_dim i) (group_dim j) (group_large i d) (group_large j d)

theorem LocalData.layout (g : P ∈ groups b c u E) :
    (room b c u E P ≤ 2) ∨
     (room b c u E P = 3 ∧ room b c u E ⊤ = 2 ∧ ∀ x ∈ strip b c u E P, weight c x = 9) := by
  by_cases h : room b c u E P ≤ 2
  · exact .inl h
  obtain ⟨d,t,w⟩ := unseen_rigid f.e f.n f.pb f.low f.one f.nu f.nv f.inc (group_dim g)
    (lt_of_not_ge h)
  refine .inr ⟨d,t,?_⟩
  intro x m
  obtain ⟨i,j,k⟩ := strip_iff.mp m
  exact w x ⟨i,j⟩ (fun h => k h.2)

theorem LocalData.outside (m : x ∈ strip b c u E P) : 9 ≤ weight c x := by
  have h := weight_low f.low (strip_ne m)
  have i := strip_iff.mp m
  exact lt_of_le_of_ne h (fun r => i.2.2 (unseen_eight f.e f.one f.nv (f.inc i.1) r.symm))
end

-- GroupSaving
/-! Count the words outside the common kernel once for both parities. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

variable (f : LocalData a b c u v E)
include f

theorem LocalData.outlay (d : finrank F E ≤ 6) :
    3 * (2 ^ room b c u E ⊤ - 1) +
        2 * (∑ P ∈ groups b c u E, (strip b c u E P).card) ≤ 23 ∧
    3 * (2 ^ room b c u E ⊤ - 1) +
        (∑ P ∈ groups b c u E, (strip b c u E P).card) ≤ 13 := by
  have top := f.cap
  have max := group_sum b c u E
  have ct := group_count b c u E
  rcases (by omega : room b c u E ⊤ = 0 ∨ room b c u E ⊤ = 1 ∨ room b c u E ⊤ = 2)
      with t|t|t
  · have stripcost (P) (g : P ∈ groups b c u E) :
        2 * (strip b c u E P).card ≤ 3 * (room b c u E P - room b c u E ⊤) := by
      have h : room b c u E P ≤ 2 := (f.layout g).resolve_right (by rintro ⟨_,p,_⟩; omega)
      have pos := group_gap g
      rw [strip_card,t]
      rcases (by omega : room b c u E P = 1 ∨ room b c u E P = 2) with a|a <;> rw [a] <;> decide
    have h := sum_le_sum stripcost
    rw [← Finset.mul_sum,← Finset.mul_sum] at h
    rw [t]
    omega
  · have stripcost (P) (g : P ∈ groups b c u E) : (strip b c u E P).card ≤ 2 := by
      have h : room b c u E P ≤ 2 := (f.layout g).resolve_right (by rintro ⟨_,p,_⟩; omega)
      have pos := group_gap g
      rw [strip_card,t,show room b c u E P = 2 from by omega]; decide
    have h := sum_le_sum stripcost
    rw [sum_const,smul_eq_mul] at h
    rw [t]
    omega
  · have stripcost (P) (g : P ∈ groups b c u E) : (strip b c u E P).card ≤ 4 := by
      have k := group_large g t
      have h := ((f.layout g).resolve_left (by omega)).1
      rw [strip_card,t,h]; decide
    have h := sum_le_sum stripcost
    rw [sum_const,smul_eq_mul] at h
    have r := f.unique t
    rw [t]
    omega

theorem LocalData.per_group (_g : P ∈ groups b c u E) :
    (∑ x ∈ strip b c u E P, saving c x) ≤ 2 * (strip b c u E P).card ∧
    (parity c = 0 → (∑ x ∈ strip b c u E P, saving c x) ≤ (strip b c u E P).card) := by
  have basic (x) (m : x ∈ strip b c u E P) : saving c x ≤ 2 := by
    have := f.outside m
    unfold saving
    split <;> omega
  constructor
  · simpa only [smul_eq_mul,mul_comm] using sum_le_card_nsmul _ _ _ basic
  intro even
  have better (x) (m : x ∈ strip b c u E P) : saving c x ≤ 1 := by
    have h := (Block.parity_w c x).1
    rw [even,LinearMap.zero_apply,ZMod.val_zero] at h
    have := f.outside m
    unfold saving
    split <;> omega
  simpa only [smul_eq_mul,mul_one] using sum_le_card_nsmul _ _ _ better

theorem LocalData.near_savings (d : finrank F E ≤ 6) :
    (∑ x ∈ testSet (E ⊓ unseen b c u ⊤), saving c x) +
      (∑ P ∈ groups b c u E, ∑ x ∈ strip b c u E P, saving c x) ≤ 23 ∧
    (parity c = 0 → (∑ x ∈ testSet (E ⊓ unseen b c u ⊤), saving c x) +
      (∑ P ∈ groups b c u E, ∑ x ∈ strip b c u E P, saving c x) ≤ 13) := by
  have t := saving_top f.e f.low u E
  have r := f.outlay d
  constructor
  · have h := sum_le_sum (s:=groups b c u E) (fun P g => (f.per_group g).1)
    rw [← Finset.mul_sum] at h
    exact (Nat.add_le_add t h).trans r.1
  intro even
  exact (Nat.add_le_add t (sum_le_sum (fun _ g => (f.per_group g).2 even))).trans r.2
end

end Audit43.Binary.Eight.Global
end

-- LateCount
/-! Rank-three tests meeting at least two independent labels of the ruling.
Count the tests of weight at most sixteen by incidence with planes through the given word. -/
noncomputable section
namespace Audit43.Binary.Eight.Light
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical
open Finset

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v w : V}

theorem late_high (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (nv : v ≠ 0) (mx : x ∈ neighbour b c u v)
    (rx : rk x = 3) (d : finrank F (hidden b c u x) ≤ 2) :
    15 ≤ weight c x ∧ (weight c x ≤ 16 → finrank F (hidden b c u x) = 2) := by
  have eq := exact_charge_right e.cycle.cycle (fits c x)
  rw [height_line,rx] at eq
  have ch := neighbour_mask e nv mx
  have t := test_budget e x
  have wide := behind e (off_fit a (supp c x)) (fits c x)
    (fun _ h k => mem_compl.mp h k)
  change height (away a (supp c x)) + rk x ≤ 4 at wide
  have lim := line_bounds pa (off_fit a (supp c x)) (by omega)
  rw [card_compl] at lim
  unfold weight at *
  dsimp only at t
  omega

theorem late_room (n : Fintype.card I ≤ 42) (pb : Profile23 b) (nu : u ≠ 0)
    (nv : v ≠ 0) (m : w ∈ directions v) :
    (available b u v w).card ≤ 19 ∧
    ((available b u v w).card = 19 → weight b (ruling u v) + (rest b u v w).card = 23) := by
  have mem := mem_erase.mp m
  have nw := (mem_erase.mp mem.2).1
  let s := supp b (ruling u v)
  let t := rest b u v w
  have z : onSet (s ∪ t) (b (ruling u v)) := fun i no =>
    miss fun mi => no (mem_union_left _ mi)
  have y : onSet (s ∪ t) (b (ruling u w)) := by
    intro i no
    apply (binary_scalar _).resolve_right
    intro yes
    exact no (mem_union_right _ (mem_filter.mpr
      ⟨mem_compl.mpr fun mi => no (mem_union_left _ mi),yes⟩))
  have lower := pair_plane (pb u nu).1.1 nv nw mem.1.symm z y
  have dis : Disjoint s t := disjoint_left.mpr fun _ h q =>
    mem_compl.mp (mem_filter.mp q).1 h
  have eq := card_union_of_disjoint dis
  change (s ∪ t)ᶜ.card ≤ 19 ∧ ((s ∪ t)ᶜ.card = 19 → s.card + t.card = 23)
  rw [card_compl]
  omega

/- All residual weight-nine directions have odd parity, hence at most eight occur. -/
omit [Fintype I] in
private theorem late_parity (R : V →ₗ[F] (I → F)) (p : Finset I) (v : V) :
    ((directions v).filter fun w => (ones R p w).card = 9).card ≤ 8 := by
  let T := (directions v).filter fun w => (ones R p w).card = 9
  let L := fun w => ∑ i ∈ p, R w i
  have hit (w) (m : w ∈ T) : L w = 1 := by
    have eq : L w = ((ones R p w).card : F) := by
      calc
        _ = ∑ i ∈ p, if R w i = 1 then (1:F) else 0 := by
          apply sum_congr rfl
          intro i _
          rcases binary_scalar (R w i) with h|h <;> simp [h]
        _ = _ := by rw [sum_boole]; rfl
    rw [eq,(mem_filter.mp m).2]
    decide
  rcases T.eq_empty_or_nonempty with h|⟨w,m⟩
  · change T.card ≤ 8
    simp [h]
  have sub : T.image (fun y => y+w) ⊆ Tᶜ := by
    intro y k
    obtain ⟨z,h,rfl⟩ := mem_image.mp k
    apply mem_compl.mpr
    intro t
    have eq : L (z+w) = L z + L w := by simp [L,sum_add_distrib]
    rw [hit _ h,hit _ m,hit _ t] at eq
    exact (by decide : (1:F) ≠ 1+1) eq
  have hi := card_le_card sub
  rw [card_image_of_injective _ (add_left_injective w),card_compl,cardF V,vdim] at hi
  change T.card ≤ 8
  omega

theorem late_count (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (low : MinimumEight c)
    (nu : u ≠ 0) (nv : v ≠ 0) (B : Finset M)
    (mem : ∀ x ∈ B, x ∈ neighbour b c u v)
    (rank : ∀ x ∈ B, rk x = 3) (upper : ∀ x ∈ B, weight c x ≤ 16)
    (dim : ∀ x ∈ B, finrank F (hidden b c u x) ≤ 2) :
    B.card ≤ 14 ∧ (weight b (ruling u v) = 14 → B.card ≤ 11) ∧
    ((∀ x ∈ B, ∀ y ∈ B, weight c (x+y) ≠ 8) → B.card ≤ 7) := by
  let T (w : V) := B.filter fun x => w ∈ hidden b c u x
  have high (x) (h : x ∈ B) := late_high e n pa nv (mem x h) (rank x h) (dim x h)
  have count : 2 * B.card ≤ ∑ w ∈ directions v, (T w).card := by
    have row (x) (h : x ∈ B) :
        2 ≤ ∑ w ∈ directions v, if w ∈ hidden b c u x then (1:ℕ) else 0 := by
      rw [sum_boole,Nat.cast_id]
      exact hidden_count x c b u v ((high x h).2 (upper x h)).ge
    have h := sum_le_sum row
    rw [sum_const,smul_eq_mul,mul_comm,sum_comm] at h
    simpa only [T,sum_boole,Nat.cast_id] using h
  have col (w) (h : w ∈ directions v) :
      (T w).card ≤ 2 ∧ (2 ≤ (T w).card →
        weight b (ruling u v) + (rest b u v w).card = 23 ∧
        ∃ x ∈ B, ∃ y ∈ B, weight c (x+y) = 8) := by
    obtain ⟨room,eq⟩ := late_room n pb nu nv h
    have fit (x) (hx : x ∈ T w) := available_fit (mem x (mem_filter.mp hx).1)
      (mem_filter.mp hx).2
    have long (x) (hx : x ∈ T w) := (high x (mem_filter.mp hx).1).1
    obtain ⟨hi,pair⟩ := two_long low (T w) fit room long
    refine ⟨hi,fun d => ⟨eq (pair d).1,?_⟩⟩
    obtain ⟨x,y,ne,xy⟩ := card_eq_two.mp (le_antisymm hi d)
    have hx : x ∈ T w := by simp [xy]
    have hy : y ∈ T w := by simp [xy]
    refine ⟨x,(mem_filter.mp hx).1,y,(mem_filter.mp hy).1,?_⟩
    have a := pair_hits (fit x hx) (fit y hy)
    have b := long x hx
    have j := long y hy
    have z := weight_low low ((Square.add_zero_iff x y).not.mpr ne)
    omega
  refine ⟨?_,?_,?_⟩
  · have h := count.trans (sum_le_sum (fun w m => (col w m).1))
    rw [sum_const,smul_eq_mul,direction_count nv] at h
    omega
  · intro eq
    have top (w) (h : w ∈ directions v) :
        (T w).card ≤ 1 + if (rest b u v w).card = 9 then 1 else 0 := by
      obtain ⟨cap,pair⟩ := col w h
      by_cases two : 2 ≤ (T w).card
      · have := (pair two).1
        split <;> omega
      omega
    have g := count.trans (sum_le_sum top)
    rw [sum_add_distrib,sum_const,smul_eq_mul,direction_count nv,sum_boole,Nat.cast_id] at g
    have lim := late_parity (b.comp (ruling u)) (supp b (ruling u v))ᶜ v
    unfold rest at g
    omega
  intro no
  have top (w) (h : w ∈ directions v) : (T w).card ≤ 1 := by
    by_contra! hi
    obtain ⟨x,hx,y,hy,eq⟩ := ((col w h).2 hi).2
    exact no x hx y hy eq
  have g := count.trans (sum_le_sum top)
  rw [sum_const,smul_eq_mul,direction_count nv] at g
  omega

end Audit43.Binary.Eight.Light
end

-- LateRemainder
/-! The words outside the triple groups contribute at most two savings units. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

def extra (c : M →ₗ[F] (I → F)) (x : M) : Prop := rk x = 2 ∧ weight c x ≤ 10

def other (c : M →ₗ[F] (I → F)) (x : M) : Prop := rk x = 3 ∧ weight c x ≤ 16

theorem extra_mem (m : x ∈ remainder b c u E) :
    x ∈ E ∧ finrank F (hidden b c u x) ≤ 2 :=
  ⟨mem_testSet.mp (mem_filter.mp m).1, (mem_filter.mp m).2⟩

variable (f : LocalData a b c u v E)
include f

theorem LocalData.extras : ((remainder b c u E).filter (extra c)).card ≤ 2 := by
  apply ShortPair.two_exceptions f.e f.n f.pa f.ind f.low f.nv f.long
  intro x h
  obtain ⟨m,w⟩ := mem_filter.mp h
  have h := extra_mem m
  exact ⟨⟨f.inc h.1,w.1,w.2⟩,h.2⟩

theorem LocalData.mixed (m : x ∈ remainder b c u E) :
    saving c x ≤ (if extra c x then 1 else 0) ∧
    deficit c x ≤ (if extra c x then 1 else 0) + (if other c x then 1 else 0) := by
  obtain ⟨k,d⟩ := extra_mem m
  have ms := f.inc k
  have ten (r : rk x = 2) (w : weight c x ≤ 10) :=
    (ShortPair.tight_of_short f.e f.nv ⟨ms,r,w⟩ d).1
  have high (r : rk x = 3) := (late_high f.e f.n f.pa f.nv ms r d).1
  unfold saving deficit extra other
  split_ifs <;> omega

theorem LocalData.tail_savings :
    ∑ x ∈ remainder b c u E, saving c x ≤ 2 := by
  have h := sum_le_sum (s:=remainder b c u E) (fun x m => (f.mixed m).1)
  rw [sum_boole,Nat.cast_id] at h
  exact h.trans f.extras

/-- The dimension bound alone now suffices for the local savings input (157). -/
theorem LocalData.savings (d : finrank F E ≤ 6) :
    (∑ x ∈ testSet E, saving c x) ≤ 25 ∧
    (parity c = 0 → (∑ x ∈ testSet E, saving c x) ≤ 15) := by
  have z := f.near_savings d
  rw [group_partition b c u E]
  exact ⟨Nat.add_le_add z.1 f.tail_savings,fun q => Nat.add_le_add (z.2 q) f.tail_savings⟩

theorem LocalData.tail_loss :
    (∑ x ∈ remainder b c u E, deficit c x) ≤ 16 ∧
    (weight b (ruling u v) = 14 → (∑ x ∈ remainder b c u E, deficit c x) ≤ 13) ∧
    ((∀ z ∈ E, weight c z ≠ 8) → (∑ x ∈ remainder b c u E, deficit c x) ≤ 9) := by
  let T := (remainder b c u E).filter (other c)
  have inE (x) (m : x ∈ T) := (extra_mem (mem_filter.mp m).1).1
  have k := late_count f.e f.n f.pa f.pb f.low f.nu f.nv T
    (fun x m => f.inc (inE x m))
    (fun _ m => (mem_filter.mp m).2.1) (fun _ m => (mem_filter.mp m).2.2)
    (fun _ m => (extra_mem (mem_filter.mp m).1).2)
  have h := sum_le_sum (s:=remainder b c u E) (fun x m => (f.mixed m).2)
  rw [sum_add_distrib,sum_boole,sum_boole,Nat.cast_id,Nat.cast_id] at h
  exact ⟨h.trans (Nat.add_le_add f.extras k.1),fun w =>
    h.trans (Nat.add_le_add f.extras (k.2.1 w)),fun no =>
    h.trans (Nat.add_le_add f.extras (k.2.2
      (fun x m y r => no _ (E.add_mem (inE x m) (inE y r)))))⟩

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light Finset

-- PointLoss
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {P Q R : Flats} {x y z : M} {S : Finset I}

/-- Except at a rank-three twelve, the point loss is at most two. -/
theorem loss_point (e : Exact a b c) (_n : Fintype.card I ≤ 42)
    (_pb : Profile23 b) (_low : MinimumEight c) (_one : RankOneFourteen c)
    (_nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (mx : x ∈ E) : deficit c x ≤ 3 ∧
      (2 < deficit c x → rk x = 3 ∧ weight c x = 12 ∧ x ∈ unseen b c u ⊤) := by
  have t := test_budget e x
  dsimp only at t
  unfold deficit
  constructor
  · split_ifs <;> omega
  intro large
  have step : rk x = 3 ∧ weight c x = 12 := by split_ifs at large <;> omega
  obtain ⟨r,d⟩ := step
  refine ⟨r,d,unseen_top.mpr ?_⟩
  have eq := exact_charge_right e.cycle.cycle (fits c x)
  rw [height_line,r] at eq
  have m := neighbour_mask e nv (inc mx)
  have s := (Submodule.finrank_le (hidden b c u x)).trans vdim.le
  apply Submodule.eq_top_of_finrank_eq
  rw [vdim]
  omega

theorem loss_zero (e : Exact a b c) : deficit c 0 = 0 := by
  have t := (test_budget e 0).1
  have w : weight c 0 = 0 := by simp [weight,supp,ones]
  unfold deficit
  split_ifs <;> omega

theorem loss_unique (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (mx : x ∈ E) (mz : z ∈ E) (dx : 2 < deficit c x) (dz : 2 < deficit c z) :
    x = z := by
  obtain ⟨_,wx,hx⟩ := (loss_point e n pb low one nu nv inc mx).2 dx
  obtain ⟨_,wz,hz⟩ := (loss_point e n pb low one nu nv inc mz).2 dz
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E ⊤
  have cover := (pb u nu).1.2.2 ⊤ (by rw [finrank_top,vdim]) Sᶜ f
  rw [card_compl] at cover
  by_contra ne
  have t := pair_hits (fit x ⟨mx,hx⟩) (fit z ⟨mz,hz⟩)
  have l := weight_low low ((Square.add_zero_iff x z).not.mpr ne)
  omega

theorem loss_point_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (w : weight b (ruling u v) = 14) (mx : x ∈ E) : deficit c x ≤ 2 := by
  by_contra! bad
  obtain ⟨_,wx,hx⟩ := (loss_point e n pb low one nu nv inc mx).2 bad
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E ⊤
  have cover := (residual_bound (pb u nu).1.1 nv (Submodule.mem_top) f).2
    (by rw [finrank_top,vdim])
  have wt : (ones (b.comp (ruling u)) univ v).card = 14 := w
  rw [wt,card_compl] at cover
  have sub : supp c x ⊆ S := by
    intro i m
    exact of_not_not (fun k => one_ne_zero ((mem_filter.mp m).2.symm.trans (fit x ⟨mx,hx⟩ i k)))
  have lim := card_le_card sub
  unfold weight at wx
  omega
end

-- TopLoss
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {P Q R : Flats} {x y z : M} {S : Finset I}

theorem subspace_loss (e : Exact a b c) (H : Space) (k : ℕ)
    (m : ∀ x ∈ H, x ≠ 0 → deficit c x ≤ k) :
    ∑ x ∈ testSet H, deficit c x ≤ (2 ^ finrank F H - 1) * k := by
  have z : (0 : M) ∈ testSet H := mem_testSet.mpr (Submodule.zero_mem _)
  have t := sum_le_card_nsmul ((testSet H).erase 0) (deficit c) k
    (fun x h => m x (mem_testSet.mp (mem_erase.mp h).2) (mem_erase.mp h).1)
  rw [smul_eq_mul,card_erase_of_mem z,testSet_card] at t
  rw [← add_sum_erase _ _ z,loss_zero e,zero_add]
  exact t

/-- With at least two dimensions in thirteen positions, every
nonzero word weighs at most ten. -/
theorem short_at_thirteen (low : MinimumEight c)
    (fit : Fits c H S) (size : S.card ≤ 13)
    (big : 2 ≤ finrank F H) (mx : x ∈ H) : weight c x ≤ 10 := by
  have z : (0 : M) ∈ testSet H := mem_testSet.mpr (Submodule.zero_mem _)
  have large : 1 < ((testSet H).erase 0).card := by
    rw [card_erase_of_mem z,testSet_card]
    have p := Nat.pow_le_pow_right (show 2 > 0 by decide) big
    omega
  obtain ⟨y,h,ne⟩ := exists_mem_ne large x
  obtain ⟨ny,my⟩ := mem_erase.mp h
  have u := weight_low low ny
  have v := weight_low low ((Square.add_zero_iff y x).not.mpr ne)
  have t := pair_hits (fit y (mem_testSet.mp my)) (fit x mx)
  omega

theorem top_loss (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v) :
    ∑ x ∈ testSet (E ⊓ unseen b c u ⊤), deficit c x ≤ 3 * room b c u E ⊤ := by
  let T := E ⊓ unseen b c u ⊤
  have k : finrank F T ≤ 2 := unseen_two n pb low nu E
  change ∑ x ∈ testSet T, deficit c x ≤ 3 * finrank F T
  by_cases m : 2 ≤ finrank F T
  · obtain ⟨S,fit,f⟩ := unseen_positions b c u E ⊤
    have cover := (pb u nu).1.2.2 ⊤ (by rw [finrank_top,vdim]) Sᶜ f
    rw [card_compl] at cover
    apply (subspace_loss e T 2 ?_).trans
    · rw [show finrank F T = 2 by omega]; decide
    intro x mx _
    have t := short_at_thirteen low fit (by omega) m mx
    have d := loss_point e n pb low one nu nv inc mx.1
    by_contra! bad
    have := (d.2 bad).2.1
    omega
  apply (subspace_loss e T 3 (fun x hx _ => (loss_point e n pb low one nu nv inc hx.1).1)).trans
  rcases show finrank F T = 0 ∨ finrank F T = 1 by omega with z|z <;> rw [z] <;> decide

theorem top_loss_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (w : weight b (ruling u v) = 14) :
    ∑ x ∈ testSet (E ⊓ unseen b c u ⊤), deficit c x ≤ 2 * room b c u E ⊤ := by
  let T := E ⊓ unseen b c u ⊤
  have k : finrank F T ≤ 1 := unseen_line n pb low nu nv w E
  change ∑ x ∈ testSet T, deficit c x ≤ 2 * finrank F T
  apply (subspace_loss e T 2
    (fun x hx _ => loss_point_fourteen e n pb low one nu nv inc w hx.1)).trans
  rcases show finrank F T = 0 ∨ finrank F T = 1 by omega with z|z <;> rw [z] <;> decide
end

-- StripLoss
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {P Q R : Flats} {x y z : M} {S : Finset I}

/-- A group word costs at most one unless it is long enough to
have rank three. Even then the cost is at most two. -/
theorem strip_point (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (mx : x ∈ strip b c u E P) :
    deficit c x ≤ 2 ∧ (1 < deficit c x → 13 ≤ weight c x) := by
  obtain ⟨xE,_,nz⟩ := strip_iff.mp mx
  have p := loss_point e n pb low one nu nv inc xE
  have cap : deficit c x ≤ 2 := le_of_not_gt (fun bad => nz (p.2 bad).2.2)
  have w9 := weight_low low (strip_ne mx)
  have ne : weight c x ≠ 8 := fun l => nz (unseen_eight e one nv (inc xE) l)
  have t := test_budget e x
  dsimp only at t
  refine ⟨cap,fun bad => ?_⟩
  unfold deficit at cap bad
  split_ifs at * <;> omega

theorem strip_budget (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (g : P ∈ groups b c u E) :
    ∑ x ∈ strip b c u E P, deficit c x ≤ (strip b c u E P).card + 1 := by
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E P
  have cover := (pb u nu).1.2.1 P (group_dim g) Sᶜ f
  rw [card_compl] at cover
  let A := strip b c u E P
  by_cases z : ∃ x ∈ A, 1 < deficit c x
  · obtain ⟨x,mx,dx⟩ := z
    have cost := strip_point e n pb low one nu nv inc mx
    have wx := cost.2 dx
    have each (z) (mz : z ∈ A.erase x) : deficit c z ≤ 1 := by
      obtain ⟨ne,m⟩ := mem_erase.mp mz
      by_contra! d
      have wz := (strip_point e n pb low one nu nv inc m).2 d
      have l := weight_low low ((Square.add_zero_iff z x).not.mpr ne)
      have pair := pair_hits (fit z (mem_testSet.mp (mem_sdiff.mp m).1))
        (fit x (mem_testSet.mp (mem_sdiff.mp mx).1))
      omega
    have t := sum_le_card_nsmul (A.erase x) (deficit c) 1 each
    rw [smul_eq_mul,mul_one,card_erase_of_mem mx] at t
    have sz := card_pos.mpr (show A.Nonempty from ⟨x,mx⟩)
    change ∑ x ∈ A, deficit c x ≤ A.card + 1
    rw [← add_sum_erase _ _ mx]
    exact (Nat.add_le_add cost.1 t).trans (by omega)
  push Not at z
  have t := sum_le_card_nsmul A (deficit c) 1 z
  rw [smul_eq_mul,mul_one] at t
  exact t.trans (Nat.le_succ _)

theorem strip_loss (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (g : P ∈ groups b c u E) :
    ∑ x ∈ strip b c u E P, deficit c x ≤
      if room b c u E ⊤ = 0 then 2 * (room b c u E P - room b c u E ⊤)
      else if room b c u E ⊤ = 1 then 3 else 4 := by
  have gap := group_gap g
  by_cases big : 3 ≤ room b c u E P
  · obtain ⟨d,t,h⟩ := unseen_rigid e n pb low one nu nv inc (group_dim g) big
    have each (x) (mx : x ∈ strip b c u E P) : deficit c x ≤ 1 := by
      obtain ⟨m,q⟩ := mem_sdiff.mp mx
      have wx := h x (mem_testSet.mp m) (mt mem_testSet.mpr q)
      exact le_of_not_gt fun bad => by
        have := (strip_point e n pb low one nu nv inc mx).2 bad
        omega
    have bound := sum_le_card_nsmul _ _ 1 each
    rw [smul_eq_mul,mul_one,strip_card] at bound
    unfold room at *
    rw [d,t] at bound
    rw [t]
    exact bound
  have lim := strip_budget e n pb low one nu nv inc g
  rw [strip_card] at lim
  rcases show room b c u E ⊤ = 0 ∨ room b c u E ⊤ = 1 by omega with z|z
  · rcases show room b c u E P = 1 ∨ room b c u E P = 2 by omega with d|d <;>
      rw [d,z] at lim ⊢ <;> exact lim
  rw [show room b c u E P = 2 by omega,z] at lim ⊢
  exact lim

theorem strip_loss_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (w : weight b (ruling u v) = 14) (g : P ∈ groups b c u E) :
    ∑ x ∈ strip b c u E P, deficit c x ≤
      2 * (room b c u E P - room b c u E ⊤) := by
  have gap := group_gap g
  by_cases z : room b c u E ⊤ = 0
  · have lim := strip_loss e n pb low one nu nv inc g
    rwa [ite_eq_left z] at lim
  have cap : room b c u E P ≤ 2 :=
    unseen_fourteen e n pb low one nu nv inc w (group_vec g inc) (group_dim g)
  have d : room b c u E P = 2 := by omega
  have t : room b c u E ⊤ = 1 := by omega
  have count := strip_card b c u E P
  rw [d,t] at count
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E P
  have cover := (residual_bound (pb u nu).1.1 nv (group_vec g inc) f).1 (group_dim g)
  have wt : (ones (b.comp (ruling u)) univ v).card = 14 := w
  rw [wt,card_compl] at cover
  have each (x) (mx : x ∈ strip b c u E P) : deficit c x ≤ 1 := by
    by_contra! dx
    have wx := (strip_point e n pb low one nu nv inc mx).2 dx
    obtain ⟨y,my,ne⟩ := exists_mem_ne (s:=strip b c u E P) (by omega) x
    have pair := pair_hits (fit y (mem_testSet.mp (mem_sdiff.mp my).1))
      (fit x (mem_testSet.mp (mem_sdiff.mp mx).1))
    have l := weight_low low ((Square.add_zero_iff y x).not.mpr ne)
    have m := weight_low low (strip_ne my)
    omega
  have lim := sum_le_card_nsmul _ _ 1 each
  rw [smul_eq_mul,mul_one,count] at lim
  rw [d,t]
  exact lim
end

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

-- SixUnion
/-! Among six projected supports with at most three shared positions there is
a pair using at most eight positions. -/
section
theorem six_union {A J : Type} (L : Finset A) (N W : Finset J) (S : A → Finset J)
    (size : L.card = 6) (cap : N.card ≤ 20) (small : W.card ≤ 3) (inc : W ⊆ N)
    (sub : ∀ p ∈ L, S p ⊆ N)
    (sep : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → ∀ i ∈ S p, i ∈ S q → i ∈ W) :
    ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ (S p ∪ S q).card ≤ 8 := by
  let T (p : A) := S p \ W
  have dis : (↑L : Set A).PairwiseDisjoint T := by
    intro p mp q mq ne
    apply Finset.disjoint_left.mpr
    intro i a b
    exact (mem_sdiff.mp a).2 (sep p mp q mq ne i (mem_sdiff.mp a).1 (mem_sdiff.mp b).1)
  have cover : L.biUnion T ⊆ N \ W := by
    intro i m
    obtain ⟨p,h,k⟩ := mem_biUnion.mp m
    exact mem_sdiff.mpr ⟨sub p h (mem_sdiff.mp k).1,(mem_sdiff.mp k).2⟩
  have total := card_le_card cover
  rw [card_biUnion dis,card_sdiff_of_subset inc] at total
  let f (p : A) := (T p).card
  obtain ⟨p,mp,least⟩ := exists_min_image L f (card_pos.mp (by omega))
  have first := sum_le_sum (s:=L) least
  rw [sum_const,smul_eq_mul,size] at first
  by_contra! bad
  have pair (q : A) (mq : q ∈ L.erase p) : 9 ≤ f q + (f p + W.card) := by
    have inside : S p ∪ S q ⊆ T q ∪ (T p ∪ W) := by
      intro i mi
      by_cases w : i ∈ W
      · exact mem_union_right _ (mem_union_right _ w)
      rcases mem_union.mp mi with a|b
      · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨a,w⟩))
      exact mem_union_left _ (mem_sdiff.mpr ⟨b,w⟩)
    have hit := bad p mp q (mem_erase.mp mq).2 (mem_erase.mp mq).1.symm
    exact (Nat.succ_le_of_lt hit).trans ((card_le_card inside).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)))
  have rest := sum_le_sum pair
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem mp,size] at rest
  have eq := L.sum_erase_add f mp
  change (∑ p ∈ L, f p) ≤ N.card - W.card at total
  omega

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {P Q : Flats} {x y z : M} {u v : V}

theorem double_label (d : finrank F P = 3) (f : finrank F Q = 3) (ne : P ≠ Q)
    (hx : x ∈ unseen b c u P) (hy : y ∈ unseen b c u Q)
    {i : I} (a : c x i ≠ 0) (b' : c y i ≠ 0) : labelKer b u i = ⊤ := by
  have s := pool_single d (mem_singleton_self P) hx i a
  have t := pool_single f (mem_singleton_self Q) hy i b'
  rw [mem_singleton] at s t
  by_contra h
  exact ne ((s.resolve_left h).symm.trans (t.resolve_left h))

theorem different_labels (d : finrank F P = 3) (f : finrank F Q = 3) (ne : P ≠ Q)
    (hx : hidden b c u x = P) (hy : hidden b c u y = Q) :
    finrank F (hidden b c u (x+y)) ≤ 2 := by
  have left {P Q : Flats} {x y : M} (pd : finrank F P = 3) (qd : finrank F Q = 3)
      (diff : P ≠ Q) (ax : hidden b c u x = P) (ay : hidden b c u y = Q) :
      hidden b c u (x+y) ≤ P := by
    have ux := unseen_iff.mpr ax.ge
    have uy := unseen_iff.mpr ay.ge
    rw [← ax]
    apply unseen_iff.mp
    apply unseen_labels.mpr
    intro i hit
    by_cases h : c y i = 0
    · exact unseen_labels.mp (unseen_iff.mpr (le_refl (hidden b c u (x+y)))) i
        (by simpa only [map_add,Pi.add_apply,h,add_zero] using hit)
    rw [double_label pd qd diff ux uy hit h]
    exact le_top
  have m := left d f ne hx hy
  have n := left f d ne.symm hy hx
  rw [add_comm y] at n
  by_contra! big
  have b : 3 ≤ finrank F (hidden b c u (x+y)) := big
  exact ne ((Submodule.eq_of_le_of_finrank_eq m
    (le_antisymm (Submodule.finrank_mono m) (d.le.trans b))).symm.trans
    (Submodule.eq_of_le_of_finrank_eq n (le_antisymm (Submodule.finrank_mono n) (f.le.trans b))))
end

-- SixShort
/-! Six proper extensions of the common line cannot all have two short lifts.
A pair of small projected supports forces two disjoint tens into sixteen positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {P Q : Flats} {x y z : M} {u v : V} {E : Space} {S : Finset I}

theorem two_label_weight (e : Exact a b c) (one : RankOneFourteen c) (nv : v ≠ 0)
    (mem : x ∈ neighbour b c u v) (d : finrank F (hidden b c u x) ≤ 2) :
    10 ≤ weight c x ∧ (weight c x = 10 →
      rk x = 2 ∧ finrank F (away a (supp c x)) = 8) := by
  by_cases h : weight c x ≤ 10
  · have nz : x ≠ 0 := by
      intro z
      have m : x ∈ unseen b c u ⊤ := by rw [z]; exact Submodule.zero_mem _
      rw [unseen_top.mp m,finrank_top,vdim] at d
      omega
    have pos := InvPair.nz_rank nz
    have base := (test_budget e x).1
    have r : rk x = 2 := by
      by_contra k
      obtain ⟨s,t,ns,nt,eq⟩ := factor_one (x:=x) (by omega)
      rw [eq] at h
      have := one s t ns nt
      omega
    have sh : Short b c u v x := ⟨mem,r,h⟩
    obtain ⟨eq,f,_⟩ := ShortPair.tight_of_short e nv sh d
    exact ⟨eq.ge,fun _ => ⟨r,f⟩⟩
  omega

private theorem no_short_pair (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (ind : IndependentPairs a b)
    (low : MinimumEight c) (one : RankOneFourteen c) (nv : v ≠ 0)
    (mx : x ∈ neighbour b c u v) (my : y ∈ neighbour b c u v)
    (mz : z ∈ neighbour b c u v) (uz : z ∈ unseen b c u ⊤)
    (wz : weight c z = 8) (wx : 9 ≤ weight c x) (wx' : 9 ≤ weight c (x+z))
    (wy : 9 ≤ weight c y) (wy' : 9 ≤ weight c (y+z))
    (d : finrank F (hidden b c u (x+y)) ≤ 2)
    (fx : onSet S (c x)) (fy : onSet S (c y)) (fz : onSet S (c z)) (cap : S.card ≤ 16) :
    False := by
  have sub : hidden b c u (x+y+z) ≤ hidden b c u (x+y) := by
    apply unseen_iff.mp
    have t := (unseen b c u (hidden b c u (x+y+z))).add_mem
      (show x+y+z ∈ unseen b c u (hidden b c u (x+y+z)) from unseen_iff.mpr le_rfl)
      (unseen_mono le_top uz)
    rwa [add_assoc (x+y),twice,add_zero] at t
  have dd := (Submodule.finrank_mono sub).trans d
  have m := (neighbour b c u v).add_mem mx my
  have m' := (neighbour b c u v).add_mem m mz
  obtain ⟨ten,k⟩ := two_label_weight e one nv m d
  obtain ⟨ten',k'⟩ := two_label_weight e one nv m' dd
  have total := triple_hits fx fy fz
  obtain ⟨r,h⟩ := k (by omega)
  obtain ⟨r',h'⟩ := k' (by omega)
  have ne : x+y ≠ x+y+z := by
    intro eq
    have ez := add_left_cancel (show x+y+0 = x+y+z by simpa only [add_zero] using eq)
    simp [weight,supp,ones,← ez] at wz
  have sep := ShortPair.disjoint_short e n pa ind low one nv m m' r r' h h'
    (by omega) (by omega) ne (.inr (.inl ten))
  have fit {w : M} (f : onSet S (c w)) : supp c w ⊆ S := by
    intro i mi
    by_contra outside
    exact one_ne_zero ((mem_filter.mp mi).2.symm.trans (f i outside))
  have size := card_le_card (union_subset (fit (on_add fx fy)) (fit (on_add (on_add fx fy) fz)))
  rw [card_union_of_disjoint sep] at size
  change weight c (x+y) + weight c (x+y+z) ≤ S.card at size
  omega

/-- The common eight leaves at most three possible shared positions off the ruling. -/
private theorem common_positions (n : Fintype.card I ≤ 42) (pb : Profile23 b)
    (nu : u ≠ 0) (nv : v ≠ 0) (w : weight b (ruling u v) = 14)
    (mz : z ∈ neighbour b c u v) (wz : weight c z = 8) (uz : z ∈ unseen b c u ⊤) :
    let N := (supp b (ruling u v) ∪ supp c z)ᶜ
    N.card ≤ 20 ∧ (N.filter fun i => labelKer b u i = ⊤).card ≤ 3 := by
  intro N
  let W := N.filter fun i => labelKer b u i = ⊤
  have dis : Disjoint (supp b (ruling u v)) (supp c z) := by
    apply disjoint_left.mpr
    intro i a b
    exact one_ne_zero ((mem_filter.mp b).2.symm.trans (away_iff.mp mz i a))
  have dh : Disjoint W (supp c z) := by
    apply disjoint_left.mpr
    intro i a h
    exact mem_compl.mp (mem_filter.mp a).1 (mem_union_right _ h)
  have fit (p : (⊤ : Flats)) : onSet (W ∪ supp c z)ᶜ ((b.comp (ruling u)) p.val) := by
    intro i no
    have inside : i ∈ W ∪ supp c z := by simpa only [mem_compl,not_not] using no
    apply label_hit.mp
    rcases mem_union.mp inside with h|h
    · rw [(mem_filter.mp h).2]
      exact Submodule.mem_top
    exact unseen_labels.mp uz i (fun y => one_ne_zero ((mem_filter.mp h).2.symm.trans y))
      p.property
  have lim := (residual_bound (pb u nu).1.1 nv (Submodule.mem_top) fit).2
    (by rw [finrank_top,vdim])
  have wt : (ones (b.comp (ruling u)) univ v).card = 14 := w
  rw [wt,card_compl,card_union_of_disjoint dh] at lim
  change (supp b (ruling u v) ∪ supp c z)ᶜ.card ≤ 20 ∧ W.card ≤ 3
  rw [card_compl,card_union_of_disjoint dis]
  unfold weight at w wz
  omega

theorem six_short (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (ind : IndependentPairs a b)
    (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (w : weight b (ruling u v) = 14)
    (inc : E ≤ neighbour b c u v)
    (mz : z ∈ E) (wz : weight c z = 8) (uz : z ∈ unseen b c u ⊤)
    (L : Finset Flats) (size : L.card = 6) (dim : ∀ P ∈ L, finrank F P = 3)
    (pairs : ∀ P ∈ L, ∃ x ∈ E, hidden b c u x = P ∧
      9 ≤ weight c x ∧ 9 ≤ weight c (x+z)) : False := by
  let N := (supp b (ruling u v) ∪ supp c z)ᶜ
  let W := N.filter fun i => labelKer b u i = ⊤
  obtain ⟨cap,small⟩ := common_positions n pb nu nv w (inc mz) wz uz
  choose! X hx hd h1 h2 using pairs
  let S := fun P => supp c (X P) \ supp c z
  have inside (P) (m : P ∈ L) : S P ⊆ N := by
    intro i hi
    obtain ⟨hit,miss⟩ := mem_sdiff.mp hi
    apply mem_compl.mpr
    intro mem
    exact one_ne_zero ((mem_filter.mp hit).2.symm.trans
      (away_iff.mp (inc (hx P m)) i ((mem_union.mp mem).resolve_right miss)))
  have sep (P) (p : P ∈ L) (Q) (q : Q ∈ L) (ne : P ≠ Q)
      (i) (a : i ∈ S P) (b' : i ∈ S Q) : i ∈ W := by
    apply mem_filter.mpr
    refine ⟨inside P p a,double_label (dim P p) (dim Q q) ne
      (unseen_iff.mpr (hd P p).ge) (unseen_iff.mpr (hd Q q).ge) ?_ ?_⟩
    · exact fun j => one_ne_zero ((mem_filter.mp (mem_sdiff.mp a).1).2.symm.trans j)
    exact fun j => one_ne_zero ((mem_filter.mp (mem_sdiff.mp b').1).2.symm.trans j)
  obtain ⟨P,p,Q,q,ne,room⟩ := six_union L N W S size cap small (filter_subset _ _) inside sep
  let T := (S P ∪ S Q) ∪ supp c z
  have sz := card_union_le (S P ∪ S Q) (supp c z)
  have fit (R) (m : S R ⊆ S P ∪ S Q) : onSet T (c (X R)) := by
    intro i h
    apply miss
    intro j
    exact h (mem_union_left _ (m (mem_sdiff.mpr ⟨j,fun t => h (mem_union_right _ t)⟩)))
  have fz : onSet T (c z) := fun i h => miss fun m => h (mem_union_right _ m)
  apply no_short_pair e n pa ind low one nv (inc (hx P p)) (inc (hx Q q)) (inc mz) uz
    wz (h1 P p) (h2 P p) (h1 Q q) (h2 Q q)
    (different_labels (dim P p) (dim Q q) ne (hd P p) (hd Q q))
    (fit P subset_union_left) (fit Q subset_union_right) fz
  change (S P ∪ S Q ∪ supp c z).card ≤ 16
  unfold weight at wz
  omega
end

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

-- SevenLoss
/-! The deficit bounds for a seven-dimensional neighbour, with one sharper branch. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

variable (f : LocalData a b c u v E)
include f

theorem LocalData.five (w : weight b (ruling u v) = 14)
    (m : x ∈ E) (h : weight c x = 8) : (groups b c u E).card ≤ 5 := by
  have ux := unseen_eight f.e f.one f.nv (f.inc m) h
  by_contra! bad
  obtain ⟨L,sub,size⟩ := exists_subset_card_eq (show 6 ≤ (groups b c u E).card by omega)
  apply six_short f.e f.n f.pa f.pb f.ind f.low f.one f.nu f.nv w f.inc m h ux L size
    (fun _ g => group_dim (sub g))
  intro P p
  have g := sub p
  obtain ⟨y,r⟩ := (mem_filter.mp g).2
  obtain ⟨my,eq⟩ := (strip_hidden (group_dim g)).mp r
  refine ⟨y,my,eq,f.outside r,?_⟩
  apply f.outside (P:=P)
  have s := strip_iff.mp r
  refine strip_iff.mpr ⟨E.add_mem my m,Submodule.add_mem _ s.2.1 (unseen_mono le_top ux),?_⟩
  intro t
  have q := Submodule.add_mem _ t ux
  rw [add_assoc,Square.twice,add_zero] at q
  exact s.2.2 q

theorem LocalData.loss_no_eight (d : finrank F E ≤ 7) (w : weight b (ruling u v) = 14)
    (no : ∀ x ∈ E, weight c x ≠ 8) : ∑ x ∈ testSet E, deficit c x ≤ 23 := by
  have top := top_loss_fourteen f.e f.n f.pb f.low f.one f.nu f.nv f.inc w
  have strips := sum_le_sum (s:=groups b c u E) fun _ g =>
    strip_loss_fourteen f.e f.n f.pb f.low f.one f.nu f.nv f.inc w g
  rw [← Finset.mul_sum] at strips
  have tail := f.tail_loss.2.2 no
  have k := group_sum b c u E
  rw [group_partition b c u E]
  omega

theorem LocalData.loss_fourteen (d : finrank F E ≤ 7) (w : weight b (ruling u v) = 14) :
    ∑ x ∈ testSet E, deficit c x ≤ 25 := by
  by_cases h : ∀ x ∈ E, weight c x ≠ 8
  · exact (f.loss_no_eight d w h).trans (by decide)
  push Not at h
  obtain ⟨x,m,h⟩ := h
  have five := f.five w m h
  have top := top_loss_fourteen f.e f.n f.pb f.low f.one f.nu f.nv f.inc w
  have line : room b c u E ⊤ ≤ 1 := unseen_line f.n f.pb f.low f.nu f.nv w E
  have nz : x ≠ 0 := by intro q; simp [weight,supp,ones,q] at h
  have pos : room b c u E ⊤ ≠ 0 := by
    intro z
    have r : x ∈ E ⊓ unseen b c u ⊤ := ⟨m,unseen_eight f.e f.one f.nv (f.inc m) h⟩
    have bot : (E ⊓ unseen b c u ⊤ : Space) = ⊥ :=
      Submodule.finrank_eq_zero.mp z
    rw [bot] at r
    exact nz r
  have bound (P) (g : P ∈ groups b c u E) : ∑ y ∈ strip b c u E P, deficit c y ≤ 2 := by
    have z := strip_loss_fourteen f.e f.n f.pb f.low f.one f.nu f.nv f.inc w g
    have max : room b c u E P ≤ 2 :=
      unseen_fourteen f.e f.n f.pb f.low f.one f.nu f.nv f.inc w (group_vec g f.inc) (group_dim g)
    omega
  have strips := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at strips
  have tail := f.tail_loss.2.1 w
  rw [group_partition b c u E]
  omega

theorem LocalData.loss_later (d : finrank F E ≤ 7) :
    ∑ x ∈ testSet E, deficit c x ≤ 37 := by
  have top := top_loss f.e f.n f.pb f.low f.one f.nu f.nv f.inc
  have strips := sum_le_sum (s:=groups b c u E) fun _ g =>
    strip_loss f.e f.n f.pb f.low f.one f.nu f.nv f.inc g
  have tail := f.tail_loss.1
  have lim := f.cap
  have count := group_count b c u E
  have k := group_sum b c u E
  rw [group_partition b c u E]
  by_cases h : room b c u E ⊤ = 0
  · simp only [ite_eq_left h,← Finset.mul_sum] at strips
    omega
  by_cases j : room b c u E ⊤ = 1
  · simp only [ite_eq_right h,ite_eq_left j,sum_const,smul_eq_mul] at strips
    omega
  have := f.unique (by omega)
  simp only [ite_eq_right h,ite_eq_right j,sum_const,smul_eq_mul] at strips
  omega
end

-- SevenPoints
/-! Point prices and column bounds in the two seven-dimensional checks. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

variable [Fintype X] {j : X →ₗ[F] M}

def target (m : ℤ) (r : ℕ) : ℤ := if r = 1 then m else if r = 2 then 6 else if r = 3 then 9 else 0

omit [Fintype X] in
theorem point_price {m : ℤ} (one : ∀ x : M, rk x = 1 → m ≤ ((weight c x + 1) / 2 : ℕ))
    (x : X) : target m (Fixed.ranks j x) ≤ Fixed.half (c.comp j) x + deficit c (j x) := by
  unfold target Fixed.ranks Fixed.half deficit
  change (if rk (j x) = 1 then m else if rk (j x) = 2 then 6 else if rk (j x) = 3 then 9 else 0)
    ≤ (((mass (c (j x))+1)/2 : ℕ) : ℤ) + _
  rw [← Block.wmass]
  have := one (j x)
  split_ifs <;> omega

omit [Fintype X] in
theorem deficit_low (c : M →ₗ[F] (I → F)) (j : X →ₗ[F] M) (x : X)
    (sm : Fixed.ranks j x < 2) : deficit c (j x) = 0 := by
  unfold Fixed.ranks at sm
  unfold deficit
  split_ifs <;> omega

theorem weighted_points {m D : ℤ} (B : Bid (Fixed.ranks j))
    (pc : Profile23 c) (one : ∀ x : M, rk x = 1 → m ≤ ((weight c x + 1) / 2 : ℕ))
    (bound : ∑ x, B.p x * (deficit c (j x) : ℤ) ≤ D) :
    B.demand (target m) D ≤ ∑ x, B.total x * Fixed.half (c.comp j) x := by
  apply B.weighted _ (plane_bounds j pc)
  have h := sum_le_sum (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (point_price (j:=j) one x) (B.nonneg x))
  simp only [mul_add,sum_add_distrib] at h
  omega

theorem column_limit (g : X →ₗ[F] (I → F)) (s : Finset I) (fit : ∀ x, onSet s (g x))
    (N : ℕ) (size : s.card + 1 ≤ N) (h : X → ℤ) (L : ℤ) (lower : ∀ l, L ≤ walsh h l) :
    4*(∑ x, h x * Fixed.half g x) ≤ N*((∑ x, h x) - L) := by
  rw [label_sum s g fit]
  have q := sum_le_sum (s:=univ)
    (fun (i : Option s) _ => sub_le_sub_left (lower (label s g i)) (∑ x, h x))
  rw [sum_const,card_univ,Fintype.card_option,Fintype.card_coe,nsmul_eq_mul] at q
  have lo := lower 0
  rw [walsh_zero] at lo
  exact q.trans (mul_le_mul_of_nonneg_right (by omega) (by omega))

theorem price_contra {m L D : ℤ} (B : Bid (Fixed.ranks j))
    (pc : Profile23 c) (one : ∀ x : M, rk x = 1 → m ≤ ((weight c x + 1) / 2 : ℕ))
    (bound : ∑ x, B.p x * (deficit c (j x) : ℤ) ≤ D)
    (s : Finset I) (fit : ∀ x, onSet s (c (j x))) (N : ℕ) (size : s.card + 1 ≤ N)
    (lower : ∀ l, L ≤ walsh B.total l)
    (gap : N*((∑ x, B.total x) - L) < 4*B.demand (target m) D) : False := by
  have z := weighted_points B pc one bound
  have k := column_limit (c.comp j) s fit N size _ _ lower
  omega
end

end Audit43.Binary.Eight.Global
end

-- WeightedLateLoss
/-! Weighted losses at the two thresholds for a seven-dimensional neighbour. -/
namespace Audit43.Binary.Eight.Global
open scoped Classical
open Finset

variable {X : Type} [Fintype X]

/-- Total positive price above the threshold on the eligible ranks. -/
def excess (r : X → ℕ) (p : X → ℤ) (t : ℤ) : ℤ :=
  ∑ x, if 2 ≤ r x then max 0 (p x - t) else 0

private theorem loss_bound (r : X → ℕ) (p : X → ℤ) (d : X → ℕ)
    (N : ℕ) (t peak : ℤ) (ht : 0 ≤ t) (hp : 0 ≤ peak)
    (zero : ∀ x, r x < 2 → d x = 0)
    (total : ∑ x, d x ≤ N) (cap : ∀ x, d x ≤ 3)
    (unique : ∀ x y, 2 < d x → 2 < d y → x = y)
    (bound : ∀ x, 2 < d x → 2 ≤ r x → p x ≤ peak) :
    ∑ x, p x * (d x : ℤ) ≤ (N:ℤ)*t + 2*excess r p t + peak := by
  have item (x : X) (_ : x ∈ univ) :
      p x * (d x : ℤ) ≤ (d x : ℤ)*t +
        2*(if 2 ≤ r x then max 0 (p x - t) else 0) + (if 2 < d x then peak else 0) := by
    by_cases r2 : 2 ≤ r x
    · rw [ite_eq_left r2]
      have hi := cap x
      by_cases big : 2 < d x
      · have top := bound x big r2
        rw [ite_eq_left big,show d x = 3 by omega]
        omega
      rw [ite_eq_right big]
      rcases show d x = 0 ∨ d x = 1 ∨ d x = 2 by omega with e|e|e <;> rw [e] <;> omega
    rw [ite_eq_right r2,zero x (by omega)]
    simp
  have small : (univ.filter fun x => 2 < d x).card ≤ 1 :=
    card_le_one.mpr fun x hx y hy =>
      unique x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have bonus : (∑ x, if 2 < d x then peak else 0) ≤ peak := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right
      (show ((univ.filter fun x => 2 < d x).card : ℤ) ≤ 1 by omega) hp).trans_eq (one_mul _)
  have base : (∑ x, (d x : ℤ))*t ≤ (N:ℤ)*t := by
    rw [← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (by omega) ht
  have cost := sum_le_sum item
  rw [sum_add_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at cost
  exact cost.trans (add_le_add (add_le_add base le_rfl) bonus)

theorem loss25 (r : X → ℕ) (p : X → ℤ) (d : X → ℕ) (t : ℤ)
    (ht : 0 ≤ t) (zero : ∀ x, r x < 2 → d x = 0)
    (total : ∑ x, d x ≤ 25) (cap : ∀ x, d x ≤ 2) :
    ∑ x, p x * (d x : ℤ) ≤ 25*t + 2*excess r p t := by
  have h := loss_bound r p d 25 t 0 ht le_rfl zero total
    (fun x => (cap x).trans (by decide))
    (fun x _ big => (not_lt_of_ge (cap x) big).elim)
    (fun x big => (not_lt_of_ge (cap x) big).elim)
  simpa using h

theorem loss40 (r : X → ℕ) (p : X → ℤ) (d : X → ℕ) (t peak : ℤ)
    (ht : 0 ≤ t) (hp : 0 ≤ peak) (zero : ∀ x, r x < 2 → d x = 0)
    (total : ∑ x, d x ≤ 40) (cap : ∀ x, d x ≤ 3)
    (unique : ∀ x y, 2 < d x → 2 < d y → x = y)
    (bound : ∀ x, 2 ≤ r x → p x ≤ peak) :
    ∑ x, p x * (d x : ℤ) ≤ 40*t + 2*excess r p t + peak := by
  simpa using loss_bound r p d 40 t peak ht hp zero total cap unique (fun x _ => bound x)

end Audit43.Binary.Eight.Global

-- SevenPrice
/-! One weighted inequality per representative can settle both lengths. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

variable [Fintype X] {j : X →ₗ[F] M}

def SevenBid (r : X → ℕ) : Prop :=
  ∃ (B : Bid r) (L t z peak : ℤ), (∀ l, L ≤ walsh B.total l) ∧
    0 ≤ t ∧ 0 ≤ z ∧ 0 ≤ peak ∧ (∀ x, 2 ≤ r x → B.p x ≤ peak) ∧
    29*((∑ x, B.total x)-L) < 4*B.demand (target 7) (25*t + 2*excess r B.p t) ∧
    28*((∑ x, B.total x)-L) < 4*B.demand (target 8) (40*z + 2*excess r B.p z + peak)

theorem transfer_loss (c : M →ₗ[F] (I → F)) (inj : Function.Injective j)
    (sub : ∀ x, j x ∈ E) : ∑ x, deficit c (j x) ≤ ∑ x ∈ testSet E, deficit c x := by
  have h : univ.image j ⊆ testSet E := by
    intro y m
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact mem_testSet.mpr (sub x)
  have k := sum_le_sum_of_subset (f:=deficit c) h
  rw [sum_image inj.injOn] at k
  exact k

variable (f : LocalData a b c u v E)
include f

theorem LocalData.priced (pc : Profile23 c) (d : finrank F E = 7)
    (mode : weight b (ruling u v) = 14 ∨ RankOneFifteen c)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ E) (bill : SevenBid (Fixed.ranks j)) :
    False := by
  obtain ⟨B,L,t,z,p,low,ht,hz,hp,lim,gap,gap'⟩ := bill
  let s := (supp b (ruling u v))ᶜ
  have fit (x) : onSet s (c (j x)) := off_fit c _ _ (f.inc (sub x))
  have size : s.card + weight b (ruling u v) ≤ 42 := (card_compl_add_card _).trans_le f.n
  have total := transfer_loss c inj sub
  by_cases w : weight b (ruling u v) = 14
  · have one (x : M) (rx : rk x = 1) : (7:ℤ) ≤ ((weight c x + 1) / 2 : ℕ) := by
      obtain ⟨r,l,nr,nl,rfl⟩ := factor_one rx
      have := f.one r l nr nl
      omega
    have loss := loss25 _ B.p (fun x => deficit c (j x)) t ht (deficit_low c j)
      (total.trans (f.loss_fourteen d.le w))
      (fun x => loss_point_fourteen f.e f.n f.pb f.low f.one f.nu f.nv f.inc w (sub x))
    exact price_contra B pc one loss s fit 29 (by omega) low gap
  have high := mode.resolve_left w
  have one (x : M) (rx : rk x = 1) : (8:ℤ) ≤ ((weight c x + 1) / 2 : ℕ) := by
    obtain ⟨r,l,nr,nl,rfl⟩ := factor_one rx
    have := high r l nr nl
    omega
  have loss := loss40 _ B.p (fun x => deficit c (j x)) z p hz hp (deficit_low c j)
    (total.trans ((f.loss_later d.le).trans (by decide)))
    (fun x => (loss_point f.e f.n f.pb f.low f.one f.nu f.nv f.inc (sub x)).1)
    (fun x y dx dy => inj (loss_unique f.e f.n f.pb f.low f.one f.nu f.nv f.inc (sub x) (sub y) dx dy)) lim
  have := f.long
  exact price_contra B pc one loss s fit 28 (by omega) low gap'

end Audit43.Binary.Eight.Global
end

-- SevenRankCap
/-! Count the rank-one and rank-three tests by rounding the weights on a seven-space. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light Finset

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {x : M} {E : Space} {S : Finset I}

def pointCount (E : Space) (i : ℕ) := ((testSet E).filter fun x => rk x = i).card

private theorem half_sum (d : finrank F E = 7) (fit : Fits c E S) :
    ∑ x ∈ testSet E, (weight c x + 1) / 2 ≤ 32 * (S.card + 1) := by
  obtain ⟨inst,ch⟩ := binary_size E
  rw [d] at ch
  have t := twice_total fit
  have p : 2 * ∑ x : E, one (parity c x.val) ≤ Fintype.card E := by
    let l : E →ₗ[F] F := (parity c).domRestrict E
    have a := weighted_bit (fun _ => 1) l
    simp only [walsh,one_mul,lin_sum,sum_const,card_univ,nsmul_eq_mul,mul_one] at a
    change 2 * ∑ x : E, one (l x) ≤ Fintype.card E
    rw [← Nat.cast_le (α:=ℤ), Nat.cast_mul, Nat.cast_sum]
    split at a <;> omega
  have point (x : M) : weight c x + one (parity c x) = 2 * ((weight c x + 1) / 2) := by
    rw [Block.wmass]
    exact Audit43.Binary.Eight.padded c x
  have raised := sum_congr (s₁:=univ) rfl (fun (x : E) _ => point x.val)
  rw [sum_add_distrib,← mul_sum] at raised
  rw [ch] at t p
  rw [sum_subtype (p:=fun x : M => x ∈ E) (testSet E) (fun _ => mem_testSet)]
  omega

private theorem point_charge (lo : RankOneFourteen c) (r : x ≠ 0 → rk x ≤ 3) :
    6 + (if rk x = 1 then 1 else 0) + (if rk x = 3 then 3 else 0) ≤
      (weight c x + 1) / 2 + deficit c x + (if x = 0 then 6 else 0) := by
  by_cases z : x = 0
  · subst x
    have zz : rk 0 = 0 := by
      rw [← height_line,show lineOf 0 = ⊥ from by simp [lineOf]]
      have w := height_le (K:=⊥) (P:=⊥)
        (fun y n t => by rw [show y = 0 from n]; ext; simp [mv])
      rw [finrank_bot] at w
      omega
    simp [zz]
  by_cases h : rk x = 1
  · obtain ⟨u,v,nu,nv,rfl⟩ := factor_one h
    have := lo u v nu nv
    split_ifs <;> omega
  simpa only [ite_eq_right z,ite_eq_right h,add_zero] using deficit_charge lo z (r z)

theorem rank_cap (lo : RankOneFourteen c) (d : finrank F E = 7) (fit : Fits c E S)
    (rank : ∀ x ∈ E, x ≠ 0 → rk x ≤ 3)
    (room : (S.card ≤ 28 ∧ ∑ x ∈ testSet E, deficit c x ≤ 25) ∨
            (S.card ≤ 27 ∧ ∑ x ∈ testSet E, deficit c x ≤ 40)) :
    pointCount E 1 + 3 * pointCount E 3 ≤ 191 := by
  have z : 0 ∈ testSet E := mem_testSet.mpr E.zero_mem
  have a := sum_le_sum (s:=testSet E) (fun x m => point_charge lo (rank x (mem_testSet.mp m)))
  simp only [sum_add_distrib,sum_ite_eq',ite_eq_left z,← sum_filter,sum_const,
    smul_eq_mul,testSet_card,d] at a
  have b := half_sum d fit
  unfold pointCount
  omega

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Rect
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light

-- PlaneFourteen
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z : Space} {x y z : M} {S : Finset I}

/-- The cost after deleting the positions of a single test. -/
theorem plane_budget (e : Exact a b c) (n : Fintype.card I ≤ 42)
    {k : ℕ} (price : Cost H k) (ht : height H ≤ 2)
    (fit : Fits c H (supp b y)ᶜ) :
    k + weight b y ≤ 42 ∧ k + 8 + weight b y ≤ 42 + finrank F (away b (supp b y)ᶜ) := by
  obtain ⟨T,hT,sub⟩ := trim fit
  have pay := Nineteen.pay_pair e hT price
  have ft : Fits c H T := fun x m => on_actual hT ⟨x,m⟩
  have spent := exact_charge_right e.cycle.cycle ft
  have saved := grow_off b sub
  have small := Finset.card_le_univ (supp b y)
  have tc := Finset.card_le_card sub
  rw [Finset.card_compl] at saved tc
  unfold weight
  omega

/-- Below sixteen a support cannot hold an independent second test. -/
theorem small_single (low : MinimumEight b) (w : weight b y < 16) :
    finrank F (away b (supp b y)ᶜ) ≤ 1 := by
  have sub : away b (supp b y)ᶜ ≤ lineOf y := by
    intro x hx
    by_cases z : x = 0
    · rw [z]; exact Submodule.zero_mem _
    by_cases eq : x = y
    · rw [eq]; exact mem_line _
    have pair := pair_hits (inside_fit b (supp b y) _ hx) (fits b y y (mem_line _))
    have a := weight_low low z
    have c := weight_low low ((Square.add_zero_iff x y).not.mpr eq)
    unfold weight at w pair a c
    omega
  apply le_trans (Submodule.finrank_mono sub)
  by_cases ny : y = 0
  · rw [ny,show lineOf 0 = ⊥ by simp [lineOf],finrank_bot]
    decide
  exact (finrank_span_singleton ny).le

theorem no_plane_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (low : MinimumEight b) (w : weight b y = 14)
    (d : finrank F H = 7) (ht : height H ≤ 2)
    (fit : Fits c H (supp b y)ᶜ) : False := by
  have rect := (rectangle H).trans (Nat.mul_le_mul_left _ ht)
  have width := dims H
  have price : Cost H 22 := weak (retain_cost H (by omega)) (by omega)
  have t := plane_budget e n price ht fit
  have q := small_single (y:=y) low (by omega)
  omega

theorem no_six_after (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (w : 15 ≤ weight b y)
    (d : finrank F H = 6) (wd : width H = 4) (ht : height H ≤ 2)
    (fit : Fits c H (supp b y)ᶜ) (r : rk x = 3) (mx : x ∈ away c (supp b y)) : False := by
  have price : Cost H 21 := weak (retain_cost H (by omega)) (by omega)
  have t := plane_budget e n price ht fit
  have big : 2 ≤ finrank F (away b (supp b y)ᶜ) := by omega
  obtain ⟨K,hK,dK⟩ := take_dim _ big
  have fk : Fits b K (supp b y) := fun z hz => inside_fit b _ _ (hK hz)
  have row := behind e.cycle.cycle (fits c x) fk (by
    intro i hi m
    exact one_ne_zero ((Finset.mem_filter.mp hi).2.symm.trans (away_iff.mp mx i m)))
  rw [height_line,r] at row
  obtain ⟨p,np,L,dl,ll⟩ := row_plane K (by omega) dK
  have hi := (pb p np).1.1 L dl _ (fun z => fk _ (ll z))
  unfold weight at t
  omega
end

-- SixFourteen
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z : Space} {x y z : M} {S : Finset I}

/-- A common subspace with dimension above four fixes the image plane
of any full two-row block that contains it. -/
theorem equal_full {J : Space} (d : 5 ≤ finrank F Z)
    (h : Z ≤ H) (j : Z ≤ J) (hh : height H ≤ 2) (hj : height J ≤ 2)
    (dh : finrank F H = 8) (dj : finrank F J = 8) : H = J := by
  have sb := (rectangle Z).trans (Nat.mul_le_mul_right _ (area Z).1)
  have eh := same_orth h (le_antisymm (height_mono h) (by omega))
  have ej := same_orth j (le_antisymm (height_mono j) (by omega))
  have high := (sum_height (eh.symm.trans ej)).trans hj
  have cap := (rectangle (H ⊔ J)).trans (Nat.mul_le_mul (area _).1 high)
  have h1 : H = H ⊔ J := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have h2 : J = H ⊔ J := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
  exact h1.trans h2.symm

/-- A second word on fifteen positions forces two eights. Their full
blocks would coincide and would be disjoint from their sum. -/
theorem through_fifteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (low : MinimumEight b) (one : RankOneFourteen b) (w : weight b y = 14)
    (d : finrank F H = 6) (m : supp b y ⊆ S) (s : S.card ≤ 15) (fit : Fits c H Sᶜ) :
    finrank F (away b Sᶜ) ≤ 1 := by
  have fy : onSet S (b y) := fun _ h => miss (fun i => h (m i))
  have ny : y ≠ 0 := by
    intro eq
    have z : supp b y = ∅ := by ext; simp [supp,ones,eq]
    unfold weight at w
    rw [z,Finset.card_empty] at w
    contradiction
  have one' : RankOneTwelve b := fun u v nu nv => le_trans (by decide) (one u v nu nv)
  have sub : away b Sᶜ ≤ lineOf y := by
    intro x hx
    by_cases z : x = 0
    · rw [z]; exact Submodule.zero_mem _
    by_cases eq : x = y
    · rw [eq]; exact mem_line _
    exfalso
    have fx := inside_fit b S _ hx
    have t := pair_hits fx fy
    have u := weight_low low z
    have nz := (Square.add_zero_iff x y).not.mpr eq
    have v := weight_low low nz
    have le {p : M} (f : onSet S (b p)) : H ≤ away c (supp b p) := by
      apply in_away
      intro q hq i l
      apply fit q hq
      intro a
      have val := (Finset.mem_filter.mp (show i ∈ supp b p by simpa using l)).2
      exact zero_ne_one ((f i (Finset.mem_compl.mp a)).symm.trans val)
    obtain ⟨h1,d1⟩ := eight_block e one' z (by omega)
    obtain ⟨h2,d2⟩ := eight_block e one' nz (by omega)
    have same := equal_full (Z:=H) (by omega) (le fx) (le (on_add fx fy)) h1 h2 d1 d2
    have all : Fits c (away c (supp b x)) (supp b y)ᶜ := by
      intro p hp i l
      have val := (Finset.mem_filter.mp (show i ∈ supp b y by simpa using l)).2
      by_cases a : i ∈ supp b x
      · exact off_fit c _ _ hp i (by simpa using a)
      rw [same] at hp
      have a' : i ∈ supp b (x+y) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [map_add,Pi.add_apply,miss a,zero_add,val]⟩
      exact off_fit c _ _ hp i (by simpa using a')
    obtain ⟨L,sub,ds⟩ := take_dim (away c (supp b x)) (show 7 ≤ _ by omega)
    exact no_plane_fourteen e n low w ds ((height_mono sub).trans h1)
      (fun p hp => all p (sub hp))
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton ny)

theorem six_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (low : MinimumEight b) (one : RankOneFourteen b) (w : weight b y = 14)
    (d : finrank F H = 6) (wd : width H = 4) (ht : height H ≤ 2)
    (fit : Fits c H S) (off : onSet Sᶜ (b y)) : 28 ≤ S.card := by
  have price : Cost H 21 := weak (retain_cost H (by omega)) (by omega)
  exact off_twelve_pay e n (t:=15) price (by decide) ht fit y (by omega) off
    (fun _ => through_fifteen e n low one w d)

theorem six_uses_all (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (low : MinimumEight b) (one : RankOneFourteen b) (w : weight b y = 14)
    (d : finrank F H = 6) (wd : width H = 4) (ht : height H ≤ 2)
    (fit : Fits c H (supp b y)ᶜ) : IsSupport (c.domRestrict H) (supp b y)ᶜ := by
  obtain ⟨T,hT,sub⟩ := trim fit
  have ft : Fits c H T := fun x m => on_actual hT ⟨x,m⟩
  have off : onSet Tᶜ (b y) := by
    intro i hi
    exact miss (Finset.mem_compl.mp (sub (by simpa using hi)))
  have lim := six_fourteen e n low one w d wd ht ft off
  have bound : (supp b y)ᶜ.card ≤ T.card := by
    rw [Finset.card_compl]
    unfold weight at w
    omega
  rwa [← Finset.eq_of_subset_of_card_le sub bound]
end

end Audit43.Binary.Eight.Rect
end

-- SixCosetCount
/-! A six-dimensional cut using all 28 positions forces a large deficit on the other coset. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Finset Light

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {x y : M} {E H : Space} {S : Finset I}

private abbrev outside (E H : Space) := testSet E \ testSet H

private theorem outside_mem : x ∈ outside E H ↔ x ∈ E ∧ x ∉ H := by
  simp [outside]

private theorem outside_shift (sub : H ≤ E) (hx : x ∈ outside E H) (hy : y ∈ H) :
    x+y ∈ outside E H := by
  obtain ⟨m,n⟩ := outside_mem.mp hx
  refine outside_mem.mpr ⟨E.add_mem m (sub hy),fun a => n ?_⟩
  have h := H.add_mem a hy
  rwa [add_assoc,twice,add_zero] at h

private theorem outside_balanced (sub : H ≤ E) (sz : (outside E H).card = 64)
    (l : M →ₗ[F] F) (hy : y ∈ H) (hit : l y = 1) :
    ∑ x ∈ outside E H, one (l x) = 32 := by
  let D := outside E H
  have perm : D.image (fun x => x+y) = D := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact outside_shift sub hz hy
    rw [card_image_of_injective _ (add_left_injective y)]
  have eq : (∑ x ∈ D, one (l (x+y))) = ∑ x ∈ D, one (l x) := by
    exact (sum_image (s:=D) (f:=fun z => one (l z)) (add_left_injective y).injOn).symm.trans
      (congrArg (fun T : Finset M => ∑ x ∈ T, one (l x)) perm)
  have t (x : M) : one (l x) + one (l (x+y)) = 1 := by
    rw [map_add,hit]
    exact (show ∀ z : F, one z + one (z+1) = 1 by decide) _
  have h := sum_congr (s₁:=D) rfl (fun x _ => t x)
  rw [sum_add_distrib,eq,sum_const,smul_eq_mul] at h
  change D.card = 64 at sz
  change ∑ x ∈ D, one (l x) = 32
  omega

private theorem outside_parity (sub : H ≤ E) (h : finrank F H = 6)
    (sz : (outside E H).card = 64) (hx : x ∈ outside E H) (l : M →ₗ[F] F) (zero : l x = 0) :
    (∑ z ∈ outside E H, one (l z)) ≤ 32 := by
  by_cases act : ∃ y ∈ H, l y = 1
  · obtain ⟨y,m,hit⟩ := act
    exact (outside_balanced sub sz l m hit).le
  have rep : (testSet H).image (fun y => x+y) = outside E H := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨y,my,rfl⟩ := mem_image.mp hz
      exact outside_shift sub hx (mem_testSet.mp my)
    rw [card_image_of_injective _ (add_right_injective x),testSet_card,h,sz]
    decide
  rw [← rep,sum_image (add_right_injective x).injOn]
  have a (y) (m : y ∈ testSet H) : one (l (x+y)) = 0 := by
    rw [map_add,zero,zero_add]
    exact ite_eq_right fun j => act ⟨y,mem_testSet.mp m,j⟩
  rw [sum_eq_zero a]
  decide

private theorem outside_weight (sub : H ≤ E) (sz : (outside E H).card = 64)
    (act : IsSupport (c.domRestrict H) S) (size : S.card = 28) (fit : Fits c E S) :
    ∑ x ∈ outside E H, weight c x = 896 := by
  have atPos (i) (mi : i ∈ S) : ∑ x ∈ outside E H, one (c x i) = 32 := by
    obtain ⟨y,hy⟩ := (act i).mp mi
    exact outside_balanced sub sz ((LinearMap.proj i).comp c) y.property
      ((binary_scalar _).resolve_left hy)
  have each (x) (mx : x ∈ outside E H) :=
    support_sum (c:=c) (x:=x) (fit x (outside_mem.mp mx).1)
  rw [sum_congr rfl each,sum_comm,sum_congr rfl atPos,sum_const,size]
  rfl

private theorem outside_target (lo : RankOneFourteen c) (sz : (outside E H).card = 64)
    (rank : ∀ x ∈ E, x ≠ 0 → rk x ≤ 3) (small : ∀ x ∈ H, x ≠ 0 → rk x ≤ 2)
    (many : 40 ≤ ((testSet E).filter fun x => rk x = 3).card) :
    504 ≤ (∑ x ∈ outside E H, (weight c x + 1) / 2) + ∑ x ∈ outside E H, deficit c x := by
  have nz (x) (m : x ∈ outside E H) : x ≠ 0 :=
    fun z => (outside_mem.mp m).2 (z.symm ▸ H.zero_mem)
  have few : 40 ≤ ((outside E H).filter fun x => rk x = 3).card := by
    apply many.trans
    apply card_le_card
    intro x mx
    obtain ⟨p,r⟩ := mem_filter.mp mx
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨p,fun q => ?_⟩,r⟩
    have ne : x ≠ 0 := by
      intro z
      have d := height_line x
      rw [r,z,show lineOf 0 = ⊥ from by simp [lineOf]] at d
      have zero : height ⊥ = 0 := by
        have w := height_le (K:=⊥) (P:=⊥)
          (fun y n t => by rw [show y = 0 from n]; ext; simp [mv])
        rw [finrank_bot] at w
        omega
      omega
    have := small x (mem_testSet.mp q) ne
    omega
  have q := sum_le_sum (s:=outside E H) (fun x m =>
    deficit_charge lo (nz x m) (rank x (outside_mem.mp m).1 (nz x m)))
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,sz] at q
  omega

theorem no_six_coset (lo : RankOneFourteen c) (d : finrank F E = 7)
    (h : finrank F H = 6) (sub : H ≤ E)
    (act : IsSupport (c.domRestrict H) S) (size : S.card = 28) (fit : Fits c E S)
    (rank : ∀ x ∈ E, x ≠ 0 → rk x ≤ 3) (small : ∀ x ∈ H, x ≠ 0 → rk x ≤ 2)
    (many : 40 ≤ ((testSet E).filter fun x => rk x = 3).card)
    (bd : ∑ x ∈ testSet E, deficit c x ≤ 25)
    (sharp : (∀ x ∈ E, weight c x ≠ 8) → ∑ x ∈ testSet E, deficit c x ≤ 23) : False := by
  have sz : (outside E H).card = 64 := by
    rw [outside,card_sdiff_of_subset (testSet_mono sub),testSet_card,testSet_card,d,h]
    decide
  have target := outside_target lo sz rank small many
  have wt := outside_weight sub sz act size fit
  have total : (∑ x ∈ outside E H, deficit c x) + ∑ x ∈ testSet H, deficit c x =
      ∑ x ∈ testSet E, deficit c x := sum_sdiff (testSet_mono sub)
  have point (x : M) : weight c x + one (parity c x) = 2 * ((weight c x + 1) / 2) := by
    rw [Block.wmass]
    exact Audit43.Binary.Eight.padded c x
  have raised := sum_congr (s₁:=outside E H) rfl (fun x _ => point x)
  rw [sum_add_distrib,wt,← mul_sum] at raised
  have cap := sum_le_sum (s:=outside E H) (fun x _ =>
    (show ∀ t : F, one t ≤ 1 by decide) (parity c x))
  rw [sum_const,smul_eq_mul,sz] at cap
  apply (show ¬ (∑ x ∈ testSet E, deficit c x) ≤ 23 by omega)
  apply sharp
  intro x mx wx
  by_cases mh : x ∈ H
  · have nz : x ≠ 0 := by intro z; simp [weight,supp,ones,z] at wx
    have hi := single_le_sum (f:=deficit c) (fun _ _ => Nat.zero_le _)
      (mem_testSet.mpr mh)
    rw [deficit_eight lo (small x mh nz) wx] at hi
    omega
  have zero : parity c x = 0 := by
    rw [← parity_cast,← Block.wmass,wx]
    decide
  have low := outside_parity sub h sz (outside_mem.mpr ⟨mx,mh⟩) (parity c) zero
  omega

end Audit43.Binary.Eight.Global
end

-- SquareLateAllocation
/-! A four-dimensional ruling. The small directions contain no four distinct
directions summing to zero. Each space of dimension d can therefore pay for
d−1 from the large directions it contains, except for a plane of small ones. -/
noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light Global
open scoped Classical
open Finset Block

variable {u v w : V} {P : Flats} {S : Finset V}

def Sparse (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u ∈ S, ∀ v ∈ S,
    x ≠ y → x ≠ u → x ≠ v → x+y = u+v → False

def live (P : Flats) := (dirs V).filter fun w => w ∈ P

theorem live_mem : w ∈ live P ↔ w ≠ 0 ∧ w ∈ P := by simp [live,mem_dirs]

theorem live_card (P : Flats) : (live P).card + 1 = 2^finrank F P := by
  have e : live P = (entries P).erase 0 := by ext; simp [Global.entry,live_mem]
  rw [e,card_erase_add_one (entry.mpr P.zero_mem),entry_count]

theorem sparse_card (h : Sparse S) (P : Flats) (pos : 0 < finrank F P) :
    2 * (live P ∩ S).card ≤ 2^finrank F P + 2 := by
  obtain ⟨w,mw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=P)
    (by intro e; rw [e,finrank_bot] at pos; omega)
  let A := live P ∩ S
  let B := A.image (w + ·)
  have ha (x) (hx : x ∈ A) : x ∈ P := (live_mem.mp (mem_inter.mp hx).1).2
  have sub : A ∪ B ⊆ entries P := by
    intro v mv
    apply entry.mpr
    rcases mem_union.mp mv with m|m
    · exact ha _ m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact P.add_mem mw (ha x hx)
  have hc : (A ∩ B).card ≤ 2 := by
    by_cases ne : (A ∩ B).Nonempty
    · obtain ⟨x,m⟩ := ne
      obtain ⟨hx,hb⟩ := mem_inter.mp m
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      have le : A ∩ B ⊆ {y,w+y} := by
        intro z hz
        obtain ⟨az,bz⟩ := mem_inter.mp hz
        obtain ⟨q,hq,rfl⟩ := mem_image.mp bz
        by_contra bad
        simp only [mem_insert,mem_singleton,not_or] at bad
        apply h y (mem_inter.mp hy).2 (w+y) (mem_inter.mp hx).2
          q (mem_inter.mp hq).2 (w+q) (mem_inter.mp az).2
        · exact fun e => nw ((add_right_cancel (e.symm.trans (zero_add y).symm)))
        · exact fun e => bad.2 (by rw [e])
        · exact Ne.symm bad.1
        · rw [add_left_comm,twice,add_zero,add_left_comm q,twice,add_zero]
      exact (card_le_card le).trans (card_le_two)
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]; decide
  have size : B.card = A.card := card_image_of_injective _ (add_right_injective w)
  have t := card_le_card sub
  rw [entry_count] at t
  have q := card_union_add_card_inter A B
  change 2 * A.card ≤ _
  omega

def picks (S : Finset V) (P : Flats) :=
  if 2 ≤ finrank F P ∧ live P ⊆ S then live P else live P \ S

def token (S : Finset V) (v : V) : ℤ :=
  if S.Nonempty then if v ∈ S then 1 else 3 else 2

theorem token_bound (S : Finset V) (s : S ⊆ dirs V) :
    (∑ v ∈ dirs V, token S v) ≤ 44 := by
  have size : (dirs V).card = 15 := total_directions (by rw [cardF,vdim]; decide)
  by_cases ne : S.Nonempty
  · obtain ⟨u,h⟩ := ne
    rw [← sum_erase_add _ _ (s h)]
    have hi (v) (_ : v ∈ (dirs V).erase u) : token S v ≤ 3 := by
      unfold token; split_ifs <;> decide
    have t := sum_le_sum hi
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (s h),size] at t
    rw [token,ite_eq_left (show S.Nonempty from ⟨u,h⟩),ite_eq_left h]
    norm_num at t
    omega
  simp [token,ne,size]

theorem pay (h : Sparse S) (P : Flats) :
    3 * ((finrank F P : ℤ) - 1) ≤ ∑ v ∈ picks S P, token S v := by
  have c := live_card P
  have dim := (Submodule.finrank_le P).trans vdim.le
  have nn (v : V) : 0 ≤ token S v := by unfold token; split_ifs <;> decide
  by_cases pos : 2 ≤ finrank F P
  · by_cases e : S.Nonempty
    · by_cases sub : live P ⊆ S
      · rw [picks,ite_eq_left ⟨pos,sub⟩]
        have a (v) (_ : v ∈ live P) : (1:ℤ) ≤ token S v := by
          unfold token; split_ifs <;> decide
        apply le_trans _ (sum_le_sum a)
        rw [sum_const,nsmul_eq_mul,mul_one]
        interval_cases t : finrank F P <;> norm_num at * <;> omega
      rw [picks,ite_eq_right (by tauto)]
      have a (v) (m : v ∈ live P \ S) : (3:ℤ) ≤ token S v := by
        rw [token,ite_eq_left e,ite_eq_right (mem_sdiff.mp m).2]
      apply le_trans _ (sum_le_sum a)
      rw [sum_const,nsmul_eq_mul]
      have count := sparse_card h P (by omega)
      have nc := card_sdiff_add_card_inter (live P) S
      have pc := card_pos.mpr (sdiff_nonempty.mpr sub)
      interval_cases t : finrank F P <;> norm_num at c count <;> omega
    rw [not_nonempty_iff_eq_empty.mp e]
    have non := card_pos.mp (show 0 < (live P).card by
      interval_cases t : finrank F P <;> norm_num at c <;> omega)
    have nsub : ¬ live P ⊆ ∅ := by obtain ⟨w,m⟩ := non; exact fun q => notMem_empty w (q m)
    simp [picks,nsub,token]
    interval_cases t : finrank F P <;> norm_num at * <;> omega
  exact le_trans (by omega : 3 * ((finrank F P : ℤ) - 1) ≤ 0)
    (sum_nonneg fun v _ => nn v)

theorem small_member (m : w ∈ picks S P) (s : w ∈ S) :
    ∃ u, u ∈ live P ∧ u ∈ S ∧ w+u ∈ S ∧ u ≠ w := by
  unfold picks at m
  split at m
  · next h =>
    obtain ⟨d,sub⟩ := h
    have size := live_card P
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) d
    obtain ⟨u,hu,ne⟩ : ∃ u ∈ live P, u ≠ w := by
      by_contra! no
      have z : (live P).card ≤ 1 :=
        card_le_one.mpr (fun _ k _ j => (no _ k).trans (no _ j).symm)
      norm_num at big; omega
    exact ⟨u,hu,sub hu,sub (live_mem.mpr ⟨(add_zero_iff _ _).not.mpr ne.symm,
      P.add_mem (live_mem.mp m).2 (live_mem.mp hu).2⟩),ne⟩
  exact ((mem_sdiff.mp m).2 s).elim

theorem picked_live (m : w ∈ picks S P) : w ∈ live P := by
  unfold picks at m
  split at m
  · exact m
  exact (mem_sdiff.mp m).1

theorem meet_plane {Q : Flats} (h : Sparse S) (m : w ∈ picks S P) (k : w ∈ picks S Q)
    (s : w ∈ S) : ∃ u, u ∈ live P ∧ u ∈ live Q ∧ u ≠ w := by
  obtain ⟨u,a,b,c,d⟩ := small_member m s
  obtain ⟨v,f,g,i,j⟩ := small_member k s
  by_cases uv : u = v
  · exact ⟨u,a,uv.symm ▸ f,d⟩
  by_cases eq : u = w+v
  · have nz := (live_mem.mp a).1
    exact ⟨u,a,live_mem.mpr ⟨nz,eq.symm ▸ Q.add_mem
      (live_mem.mp (picked_live k)).2 (live_mem.mp f).2⟩,d⟩
  have nw := (live_mem.mp (picked_live m)).1
  exfalso
  apply h u b (w+u) c v g (w+v) i _ uv eq
  · rw [add_left_comm,twice,add_zero,add_left_comm v,twice,add_zero]
  exact fun e => nw (add_right_cancel (e.symm.trans (zero_add u).symm))

theorem allocation (h : Sparse S) (sub : S ⊆ dirs V) (D : Finset M) (L : M → Flats)
    (unique : ∀ x ∈ D, ∀ y ∈ D, ∀ w ∈ live (L x), w ∈ live (L y) → x ≠ y →
      w ∈ S ∧ ∀ u ∈ live (L x), u ∈ live (L y) → u = w) :
    ∑ x ∈ D, ((finrank F (L x) : ℤ) - 1) ≤ 14 := by
  have sum := sum_le_sum (s:=D) fun x _ => pay h (L x)
  rw [← Finset.mul_sum] at sum
  have dis : Set.PairwiseDisjoint (D : Set M) (fun x => picks S (L x)) := by
    intro x mx y my ne
    apply disjoint_left.mpr
    intro w mw nw
    obtain ⟨s,e⟩ := unique x mx y my w (picked_live mw) (picked_live nw) ne
    obtain ⟨u,a,b,c⟩ := meet_plane h mw nw s
    exact c (e u a b)
  rw [← sum_biUnion dis] at sum
  have subset : D.biUnion (fun x => picks S (L x)) ⊆ dirs V := by
    intro v mv
    obtain ⟨x,_,m⟩ := mem_biUnion.mp mv
    exact mem_dirs.mpr (live_mem.mp (picked_live m)).1
  have hi := sum.trans ((sum_le_sum_of_subset_of_nonneg subset (by
    intros; unfold token; split_ifs <;> decide)).trans (token_bound S sub))
  omega

end Audit43.Binary.Eight.SquareLate
end

noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light Global
open scoped Classical
open Block InvPair

-- SquareLateProjection
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v t w : V} {H K Z : Space} {s p : Finset I} {D E : Finset M}

theorem used_at {r : V →ₗ[F] (I → F)} {s : Finset I} {A : Finset V}
     {k n : ℕ} (lo : Lower r k n) (big : 2^k ≤ 2*A.card)
    (nz : ∀ z ∈ A, z ≠ 0) : n ≤ (used r s A).card + sᶜ.card := by
  let B := used r s A ∪ sᶜ
  let P := ((readAt Bᶜ).comp r).ker
  have fit (z : V) (m : z ∈ P) : onSet B (r z) := fun i h =>
    congrFun (LinearMap.mem_ker.mp m) ⟨i,Finset.mem_compl.mpr h⟩
  have sub : A ⊆ (pts V).filter fun z => z ∈ P := by
    intro z m
    refine Finset.mem_filter.mpr ⟨mem_pts.mpr (nz z m),LinearMap.mem_ker.mpr ?_⟩
    funext i
    apply (binary_scalar (r z i.val)).resolve_right
    intro e
    have nb := Finset.mem_compl.mp i.property
    by_cases u : i.val ∈ s
    · exact nb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u,z,m,e⟩))
    exact nb (Finset.mem_union_right _ (Finset.mem_compl.mpr u))
  have d : k ≤ finrank F P := by
    by_contra! bad
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    rw [pow_succ] at p
    have l := Finset.card_le_card sub
    have h := card_in P
    omega
  obtain ⟨K,inc,dim⟩ := take_dim P d
  have x := lo K dim B (fun z => fit z.val (inc z.property))
  exact x.trans (Finset.card_union_le _ _)

theorem four_cost (r : V →ₗ[F] (I → F)) (s : Finset I) 
    (lo : Lower r 3 27) {x y u v : V} (nx : x ≠ 0) (ny : y ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0)
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v) (e : x+y = u+v) :
    54 - 2*(sᶜ.card : ℤ) ≤ ((ones r s x).card : ℤ) + (ones r s y).card + (ones r s u).card + (ones r s v).card := by
  have yu : y ≠ u := fun h => xv (add_right_cancel (e.trans (by rw [h,add_comm])))
  have yv : y ≠ v := fun h => xu (add_right_cancel (e.trans (by rw [h])))
  have uv : u ≠ v := fun h => xy ((add_zero_iff _ _).mp (e.trans ((add_zero_iff _ _).mpr h)))
  let A : Finset V := {x,y,u,v}
  have base := used_at (A:=A) (s:=s) (r:=r) lo (by simp [A,xy,xu,xv,yu,yv,uv]) (by simp [A,nx,ny,nu,nv])
  have bit : ∀ a b c d : F, a+b = c+d → (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) →
      (2:ℤ) ≤ (one a : ℤ) + one b + one c + one d := by decide
  have point (i) (m : i ∈ used r s A) : (2:ℤ) ≤ (one (r x i) : ℤ) +
      one (r y i) + one (r u i) + one (r v i) := by
    apply bit
    · simpa only [map_add,Pi.add_apply] using congrFun (congrArg r e) i
    obtain ⟨_,z,k,l⟩ := Finset.mem_filter.mp m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at k
    grind
  have z := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at z
  rw [used_sum r s A x (by simp [A]),used_sum r s A y (by simp [A]),
     used_sum r s A u (by simp [A]),used_sum r s A v (by simp [A])]
  omega
end

-- SquareLateBounds
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v t w : V} {H K Z : Space} {s p : Finset I} {D E : Finset M}

structure Frame (a b c : M →ₗ[F] (I → F)) (u v : V) : Prop where
  exact : Exact a b c
  card : Fintype.card I ≤ 42
  pa : Profile23 a
  pb : Profile23 b
  pc : Profile23 c
  low : MinimumEight c
  row : u ≠ 0
  col : v ≠ 0

namespace Frame

variable (f : Frame a b c u v) (m : x ∈ neighbour b c u v)
include f m

theorem kills : rowAction u x = 0 := by
  apply miss_row f.exact f.col
  intro i n
  exact away_iff.mp m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(binary_scalar _).resolve_left n⟩)

end Frame

theorem pair_cost22 (f : Frame a b c u v) {D : Finset M} (nt : t ≠ 0)
    (inD : ∀ x ∈ D, x ∈ neighbour b c u v ∧ rk x = 3 ∧ mv x t = 0) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ s : Finset I, onSet s (c x) → onSet s (c y) → 22 ≤ s.card := by
  intro x hx y hy ne s sx sy
  obtain ⟨mx,rx,zx⟩ := inD x hx
  obtain ⟨my,ry,zy⟩ := inD y hy
  let P := lineOf x ⊔ lineOf y
  have ix : x ∈ P := (show lineOf x ≤ P from le_sup_left) (mem_line _)
  have iy : y ∈ P := (show lineOf y ≤ P from le_sup_right) (mem_line _)
  have same := (kernel_line nt rx zx).trans (kernel_line nt ry zy).symm
  have d := pair_cost ix iy rx ry ne same
  have ku : P ≤ (rowAction u).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (f.kills mx)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (f.kills my)))
  have kt : t ∈ orth P := by
    apply mem_orth.mpr
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mv_sum,mem_orth.mp ((null_iff x t).mpr zx) _ hp,
      mem_orth.mp ((null_iff y t).mpr zy) _ hq,add_zero]
  have fit : Fits c P s := by
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    exact on_add (fit_line sx _ hp) (fit_line sy _ hq)
  exact square_support f.exact f.card f.pa f.pb nt f.row kt ku d le_rfl fit

variable (f : Frame a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H)
include f nt sub kt

theorem square_dims : width H ≤ 3 ∧ height H ≤ 3 :=
  ⟨Twenty.narrow nt (mem_orth.mp kt),
    into_three f.row fun _ m => LinearMap.mem_ker.mpr (f.kills (sub m))⟩
end

-- SquareLateMinimum
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v t w : V} {H K Z : Space} {s p : Finset I} {D E : Finset M}

variable (f : Frame a b c u v) (nt : t ≠ 0) (sub : H ≤ neighbour b c u v)
    (kt : t ∈ orth H)
include f nt sub kt

theorem four_min (fit : Fits c H s) (d : 4 ≤ finrank F H) :
    22 ≤ s.card ∧ (s.card ≤ 23 → 3 ≤ width H ∧ 3 ≤ height H) := by
  obtain ⟨w,h⟩ := square_dims f nt sub kt
  have ku : H ≤ (rowAction u).ker := fun _ m => LinearMap.mem_ker.mpr (f.kills (sub m))
  obtain ⟨pa,pb,pc⟩ :=
    automatic_four f.exact f.card (nineteen f.pa) (nineteen f.pb) (nineteen f.pc)
  have low (p) (ok : Fits c H p) : 22 ≤ p.card := by
    by_contra! bad
    have q := (pc H p ok (by omega) d).1
    have := square_support f.exact f.card f.pa f.pb nt f.row kt ku
      (width_three d q) le_rfl ok
    omega
  refine ⟨low s fit,?_⟩
  intro cap
  obtain ⟨p,hp,ps⟩ := trim fit
  have size := (Finset.card_le_card ps).trans cap
  have n := low p (fun x m => on_actual hp ⟨x,m⟩)
  obtain ⟨l,r⟩ := both_two d w h
  have left := prices f.card f.pa pa (p:=p) (by omega) l
  have right := prices f.card (flip_profile f.pb) (reverse_four pb) (p:=p)
    (by omega) (show 2 ≤ width (rev H) from r)
  have a₀ := left.2 w
  have b₀ := right.2 h
  have a₁ := left.1
  have b₁ := right.1
  change height H ≤ 2 → _ at b₁
  by_cases e : 3 ≤ width H
  · have := pay_pair f.exact hp (width_three d e)
    omega
  by_cases e' : 3 ≤ height H
  · have := pay_pair f.exact hp (height_three d e')
    omega
  have r := rectangle H
  rw [show width H = 2 by omega,show height H = 2 by omega] at r
  have := pay_pair f.exact hp (price_four (le_antisymm r d))
  omega

theorem trim_pair (hp : IsSupport (c.domRestrict H) p) (n : 20 ≤ p.card) :
    ∃ (q : Finset p) (a' b' : M →ₗ[F] (q → F)),
      q.card + 6 ≤ p.card ∧ Formula H (surviving c H p q) a' b' := by
  let h := (readAt p).comp (c.domRestrict H)
  let l := (readAt p).comp a
  let r := (readAt p).comp b
  let j := l.comp (imageRuling t)
  let k := r.comp (ruling u)
  have e (z : H) (x y : M) : tri (h z) (l x) (r y) = trABC x y z.val :=
    (restricted_identity f.exact H p hp z x y).symm
  have zero (z : H) (x : V) (y : M) : tri (h z) (j x) (r y) = 0 :=
    (e z _ _).trans (common_kills t x y z.val (mem_orth.mp kt _ z.property))
  obtain ⟨q,l',r',size,del⟩ := two_sided_elimination h l r j k
    (fun i => (hp i).mp i.property) zero
    (fun z x y => (e z _ _).trans (Audit43.kills x u y ⟨z.val,
      LinearMap.mem_ker.mpr (f.kills (sub z.property))⟩))
    (fun z x y => zero z x (ruling u y))
  rw [Fintype.card_coe] at size
  have jl : 3 ≤ finrank F j.range := (pivot_counts (f.pa t nt).2 f.card p).2 n
  have kr : 3 ≤ finrank F k.range := (pivot_counts (f.pb u f.row).1 f.card p).2 n
  refine ⟨q,(readAt q).comp l',(readAt q).comp r',by omega,?_⟩
  intro z x y
  rw [← e,del]
  exact Finset.sum_subtype q (fun _ => Iff.rfl) (fun i => h z i * l' x i * r' y i)

theorem square_base {q : Finset p} {a' b' : M →ₗ[F] (q → F)}
    (hp : IsSupport (c.domRestrict H) p) (n : p.card ≤ 25)
    (d : 5 ≤ finrank F H) (w : width H = 3) (h : height H = 3)
    (cap : q.card ≤ 19) (rep : Formula H (surviving c H p q) a' b') :
    Base H := by
  refine ⟨d,h,?_⟩
  intro K le k
  have c₀ : Fintype.card q ≤ 19 := by rw [Fintype.card_coe]; exact cap
  by_cases big : 3 ≤ width K ∨ 3 ≤ height K
  · have cost : Cost K 16 := big.elim (width_three k) (height_three k)
    have rev : Cost (rev K) 16 := cost_rev (by rw [rev_rev]; exact cost)
    exact ⟨local_width rep w c₀ le cost,local_width (opposite rep) h c₀ (rev_mono le) rev⟩
  push Not at big
  let g := (surviving c H p q).comp (Submodule.inclusion le)
  let m := Finset.univ.filter fun i => ∃ z, g z i ≠ 0
  have hm : IsSupport g m := fun i => by simp [m]
  obtain ⟨r,fit,lim⟩ := lost_positions hp le m (hits le rfl hm)
  have block := (four_min f nt (le.trans sub) (cut_orth le kt) fit k).2
  have rect := (rectangle K).trans
    (Nat.mul_le_mul (show width K ≤ 2 by omega) (show height K ≤ 2 by omega))
  have price := support_cost rep le hm (price_four (le_antisymm rect k))
  rw [Fintype.card_coe] at price
  omega

theorem keeps_nineteen {q : Finset p} {a' b' : M →ₗ[F] (q → F)}
    (hp : IsSupport (c.domRestrict H) p) (n : p.card ≤ 25)
    (d : 5 ≤ finrank F H) (w : width H = 3) (h : height H = 3)
    (rep : Formula H (surviving c H p q) a' b') : 19 ≤ q.card := by
  by_contra! bad
  have base := square_base f nt sub kt hp n d w h (by omega) rep
  by_cases tiny : q.card ≤ 17
  · exact short_square rep base w (by rw [Fintype.card_coe]; exact tiny)
  apply Square.no_distinct
  apply distinct_square
  exact ⟨q,inferInstance,H,_,_,_,base,w,by rw [Fintype.card_coe]; omega,rep,
    retain23 f.pc hp (by omega)⟩

theorem five_min (fit : Fits c H s) (d : 5 ≤ finrank F H) :
    25 ≤ s.card := by
  by_contra! bad
  obtain ⟨p,hp,ps⟩ := trim fit
  have n := Finset.card_le_card ps
  have ok : Fits c H p := fun x m => on_actual hp ⟨x,m⟩
  have low := (four_min f nt sub kt ok (by omega)).1
  obtain ⟨K,le,k,r,fr,sz⟩ := drop_label (n:=4) ok d (by omega)
  obtain ⟨l,z⟩ := (four_min f nt (le.trans sub) (cut_orth le kt) fr k).2 (by omega)
  obtain ⟨w,h⟩ := square_dims f nt sub kt
  obtain ⟨q,a',b',cap,rep⟩ := trim_pair f nt sub kt hp (by omega)
  have := keeps_nineteen f nt sub kt hp (by omega) d (le_antisymm w (l.trans (width_mono le)))
    (le_antisymm h (z.trans (height_mono le))) rep
  omega

theorem large_min (fit : Fits c H s) (d : 5 ≤ finrank F H) :
    finrank F H + 20 ≤ s.card := by
  suffices aux : ∀ n, ∀ K : Space, K ≤ H → ∀ p, Fits c K p →
      n+5 ≤ finrank F K → n+25 ≤ p.card by
    have := aux (finrank F H - 5) H le_rfl s fit (by omega)
    omega
  intro n
  induction n with
  | zero =>
    intro K le p ok k
    exact five_min f nt (le.trans sub) (cut_orth le kt) ok k
  | succ n ih =>
    intro K le p ok k
    have low := five_min f nt (le.trans sub) (cut_orth le kt) ok (by omega)
    obtain ⟨Z,l,z,r,fr,sz⟩ := drop_label (n:=n+5) ok (by omega) (by omega)
    have := ih Z (l.trans le) r fr z
    omega
end

end Audit43.Binary.Eight.SquareLate
end

noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Global
open scoped Classical
open Block InvPair Finset

-- SquareLateWindow
/-! Weight estimates on an arbitrary set of invertible neighbours in one square. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v t w : V} {H K Z : Space} {s p : Finset I} {D E : Finset M}

structure View (a b c : M →ₗ[F] (I → F)) (u v t : V) (D : Finset M) : Prop where
  frame : Frame a b c u v
  point : t ≠ 0
  long : 14 ≤ weight b (ruling u v)
  tests : ∀ x ∈ D, x ∈ neighbour b c u v ∧ rk x = 3 ∧ mv x t = 0

namespace View
variable (g : View a b c u v t D)
include g

theorem pair (mx : x ∈ D) (my : y ∈ D) (ne : x ≠ y)
    (sx : onSet s (c x)) (sy : onSet s (c y)) : 22 ≤ s.card :=
  pair_cost22 g.frame g.point g.tests x mx y my ne _ sx sy

theorem unique_dir {r : M →ₗ[F] (I → F)} {h i j : V} (lo : Lower (r.comp (ruling h)) 2 23)
    (mx : x ∈ D) (my : y ∈ D) (ne : x ≠ y) (ni : i ≠ 0) (nj : j ≠ 0)
    (ix : i ∈ hidden r c h x) (iy : i ∈ hidden r c h y)
    (jx : j ∈ hidden r c h x) (jy : j ∈ hidden r c h y) : i = j := by
  let s := supp c x ∪ supp c y
  have hi : 22 ≤ s.card := g.pair mx my ne
    (fun _ o => miss (fun k => o (mem_union_left _ k)))
    (fun _ o => miss (fun k => o (mem_union_right _ k)))
  have out (d : V) (p : d ∈ hidden r c h x) (q : d ∈ hidden r c h y) :
      onSet sᶜ ((r.comp (ruling h)) d) := by
    intro i n
    rcases mem_union.mp (show i ∈ s by simpa using n) with l|l
    · exact congrFun (LinearMap.mem_ker.mp p) ⟨i,l⟩
    exact congrFun (LinearMap.mem_ker.mp q) ⟨i,l⟩
  by_contra diff
  have bd := pair_plane lo ni nj diff (out i ix iy) (out j jx jy)
  rw [card_compl] at bd
  have n := g.frame.card
  omega

theorem seven :
    (∑ x ∈ D, ((finrank F (hidden b c u x) : ℤ) - 1)) ≤ 7 := by
  let L := hidden b c u
  have all (x : M) (m : x ∈ D) : v ∈ live (L x) :=
    live_mem.mpr ⟨g.frame.col,Setup.contains (g.tests x m).1⟩
  let cost (x : M) := (live (L x)).erase v
  have dis : Set.PairwiseDisjoint (D : Set M) cost := by
    intro x mx y my ne
    apply disjoint_left.mpr
    intro w mw nw
    obtain ⟨d,h⟩ := mem_erase.mp mw
    obtain ⟨z,k⟩ := live_mem.mp h
    exact d (g.unique_dir (g.frame.pb u g.frame.row).1.1 mx my ne z g.frame.col
      k (live_mem.mp (mem_erase.mp nw).2).2 (live_mem.mp (all _ mx)).2
        (live_mem.mp (all _ my)).2)
  have sub : D.biUnion cost ⊆ directions v := by
    intro i m
    obtain ⟨x,_,p⟩ := mem_biUnion.mp m
    obtain ⟨d,h⟩ := mem_erase.mp p
    exact mem_erase.mpr ⟨d,mem_erase.mpr ⟨(live_mem.mp h).1,mem_univ _⟩⟩
  have cnt := card_le_card sub
  rw [direction_count g.frame.col,card_biUnion dis] at cnt
  have each (x : M) (mx : x ∈ D) :
      2*((finrank F (L x) : ℤ) - 1) ≤ ((cost x).card : ℤ) := by
    have size := live_card (L x)
    have dim := (Submodule.finrank_le (L x)).trans vdim.le
    rw [show (cost x).card = (live (L x)).card - 1 from card_erase_of_mem (all x mx)]
    interval_cases w : finrank F (L x) <;> norm_num at size <;> omega
  have result := sum_le_sum each
  rw [← mul_sum,← Nat.cast_sum] at result
  change (∑ x ∈ D, ((finrank F (L x) : ℤ) - 1)) ≤ 7
  omega

theorem small_of_pair (mx : x ∈ D) (my : y ∈ D) (ne : x ≠ y)
    (hx : w ∈ partners a c t x) (hy : w ∈ partners a c t y) :
    projected a b u v t w + (weight b (ruling u v) : ℤ) ≤ 20 := by
  have fits (z : M) (mz : z ∈ D) (p : w ∈ partners a c t z) :
      onSet (free b u v \ mark a b u v t w) (c z) := by
    intro i n
    by_cases h : i ∈ free b u v
    · apply off_mark (b:=b) (u:=u) (v:=v) _ p
      exact not_not.mp fun k => n (mem_sdiff.mpr ⟨h,k⟩)
    exact away_iff.mp (g.tests z mz).1 i (by simpa using h)
  have q := g.pair mx my ne (fits x mx hx) (fits y my hy)
  rw [card_sdiff_of_subset (show mark a b u v t w ⊆ free b u v from filter_subset _ _),
    card_compl] at q
  have n := g.frame.card
  unfold projected weight
  omega

theorem fourteen : (∑ x ∈ D, ((rankA a c t x : ℤ) - 1)) ≤ 14 := by
  let S := (dirs V).filter fun w => projected a b u v t w + (weight b (ruling u v) : ℤ) ≤ 20
  have small : Sparse S := by
    intro i mi j mj k mk l ml ij ik il eq
    have h (s) (m : s ∈ S) : s ≠ 0 ∧ projected a b u v t s + (weight b (ruling u v) : ℤ) ≤ 20 :=
      ⟨mem_dirs.mp (mem_filter.mp m).1,(mem_filter.mp m).2⟩
    obtain ⟨ni,wi⟩ := h i mi
    obtain ⟨nj,wj⟩ := h j mj
    obtain ⟨nk,wk⟩ := h k mk
    obtain ⟨nl,wl⟩ := h l ml
    have r : Lower (rowA a t) 3 27 := (flip_profile g.frame.pa t g.point).1.2.1
    have bnd := four_cost _ (free b u v) r ni nj nk nl ij ik il eq
    rw [Block.free,compl_compl] at bnd
    have := g.long
    unfold projected Block.mark Block.free weight at wi wj wk wl; unfold weight at this
    omega
  apply allocation small (filter_subset _ _) D (partners a c t)
  intro x mx y my w hx hy ne
  obtain ⟨z,H⟩ := live_mem.mp hx
  have K := (live_mem.mp hy).2
  refine ⟨mem_filter.mpr ⟨mem_dirs.mpr z,g.small_of_pair mx my ne H K⟩,?_⟩
  intro i hi hj
  exact g.unique_dir (flip_profile g.frame.pa t g.point).1.1 mx my ne
    (live_mem.mp hi).1 z (live_mem.mp hi).2 (live_mem.mp hj).2 H K

theorem lower : 18*(D.card : ℤ) - 21 ≤ ∑ x ∈ D, (weight c x : ℤ) := by
  have each (x : M) (mx : x ∈ D) :
      (18:ℤ) ≤ weight c x + ((rankA a c t x : ℤ) - 1) +
        ((finrank F (hidden b c u x) : ℤ) - 1) := by
    obtain ⟨m,r,k⟩ := g.tests x mx
    have left := left_charge a c k
    have right := Light.neighbour_mask g.frame.exact g.frame.col m
    have p := exact_charge g.frame.exact.cycle.cycle (fits c x)
    have q := exact_charge_right g.frame.exact.cycle.cycle (fits c x)
    have test := test_budget g.frame.exact x
    rw [height_line,r] at q
    change finrank F (away a (supp c x)) + charge a (lineOf x) (supp c x) + 4*rk x = 16 at p
    dsimp only at test
    omega
  have cnt := sum_le_sum each
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at cnt
  have := g.seven
  have := g.fourteen
  omega

end View
end

-- SquareLateLabels
/-! In length 28, no dual label occurs more than twice and at most one
can occur twice. For a weighted bound charge the excess over a threshold
once per label, plus at most one extra copy of the largest excess. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v t w : V} {H K Z : Space} {s p : Finset I} {D E : Finset M}

theorem single_dim (dim : finrank F H = 7) (l : H →ₗ[F] F) :
    6 ≤ finrank F l.ker := by
  by_cases n : l = 0
  · rw [n,LinearMap.ker_zero,finrank_top,dim]; decide
  have := Dual.finrank_ker_add_one_of_ne_zero n
  omega

theorem copies_cap (f : Frame a b c u v) (nt : t ≠ 0)
    (sub : H ≤ neighbour b c u v) (kt : t ∈ orth H) (dim : finrank F H = 7)
    (fit : Fits c H s) (length : s.card ≤ 28) :
    (∀ l, copies c H s l ≤ 2) ∧
    (∀ l m, l ≠ m → copies c H s l + copies c H s m ≤ 3) := by
  constructor
  · intro l
    obtain ⟨r,fr,sz⟩ := reduced_fit fit l
    have d : 6 ≤ finrank F (cut l) := by
      rw [InvPair.cut,Submodule.finrank_map_subtype_eq]
      exact single_dim dim l
    have lo := large_min f nt ((cut_le l).trans sub) (cut_orth (cut_le l) kt) fr (by omega)
    omega
  intro l m ne
  let K : Submodule F H := l.ker ⊓ m.ker
  have dimK : 5 ≤ finrank F K := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq l.ker m.ker
    have lim := Submodule.finrank_le (l.ker ⊔ m.ker)
    have := single_dim dim l
    have := single_dim dim m
    unfold K; omega
  let A := s.filter fun i => label c H i = l
  let B := s.filter fun i => label c H i = m
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro i a b
    exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
  have inc : A ∪ B ⊆ s := union_subset (filter_subset _ _) (filter_subset _ _)
  let J := K.map H.subtype
  have ok : Fits c J (s \ (A ∪ B)) := by
    rintro _ ⟨x,hx,rfl⟩ i ni
    by_cases a : i ∈ s
    · have m : i ∈ A ∪ B := not_not.mp fun z => ni (mem_sdiff.mpr ⟨a,z⟩)
      rcases mem_union.mp m with h|h
      · exact (DFunLike.congr_fun (mem_filter.mp h).2 x).trans (LinearMap.mem_ker.mp hx.1)
      exact (DFunLike.congr_fun (mem_filter.mp h).2 x).trans (LinearMap.mem_ker.mp hx.2)
    exact fit _ x.property i a
  have le : J ≤ H := H.map_subtype_le K
  have dj : 5 ≤ finrank F J := by rw [Submodule.finrank_map_subtype_eq]; exact dimK
  have lo := large_min f nt (le.trans sub) (cut_orth le kt) ok dj
  have cnt := card_sdiff_add_card_eq_card inc
  rw [card_union_of_disjoint dis] at cnt
  unfold copies mult
  rw [sum_boole,sum_boole]
  change (A.card : ℤ) + B.card ≤ 3
  omega

def excess {L : Type} (price : L → ℤ) (C : ℤ) (l : L) := max 0 (price l - C)

omit [Fintype I] in
theorem priced_labels {L : Type} [Fintype L] [Zero L] (s : Finset I) (r : I → L)
    (price : L → ℤ) (C B : ℤ) (nn : 0 ≤ C)
    (len : s.card ≤ 28) (upper : ∀ l, excess price C l ≤ B)
    (one : ∀ l, mult s r l ≤ 2)
    (pair : ∀ l m, l ≠ m → mult s r l + mult s r m ≤ 3) :
    ∑ i ∈ s, price (r i) ≤ 28*C + (∑ l, excess price C l) + B := by
  let p := excess price C
  have good (l) : 0 ≤ p l := le_max_left _ _
  have select : ∃ k, ∀ l : L, l ≠ k → mult s r l ≤ 1 := by
    by_cases h : ∃ k, 2 ≤ mult s r k
    · obtain ⟨k,h⟩ := h
      exact ⟨k,fun l ne => by have := pair l k ne; omega⟩
    push Not at h
    exact ⟨0,fun l _ => by have := h l; omega⟩
  obtain ⟨k,hk⟩ := select
  have ev (l : L) (_ : l ∈ univ) :
      mult s r l * p l ≤ p l + (if l = k then B else 0) := by
    by_cases eq : l = k
    · have := mul_le_mul_of_nonneg_right (one l) (good l)
      have b : p l ≤ B := upper l
      rw [ite_eq_left eq]; omega
    have := mul_le_mul_of_nonneg_right (hk l eq) (good l)
    rw [ite_eq_right eq]; omega
  have a := sum_le_sum ev
  rw [regroup s r univ (fun _ _ => mem_univ _) p,sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ k)] at a
  have step (i : I) (_ : i ∈ s) : price (r i) ≤ C + p (r i) :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  have b := sum_le_sum step
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  have d := mul_le_mul_of_nonneg_right (show (s.card : ℤ) ≤ 28 by omega) nn
  change _ ≤ 28*C + (∑ l, p l) + B
  omega
end

end Audit43.Binary.Eight.SquareLate
end

-- SquareLateCheck
/-! The spectral test for the seventeen terminal square representatives.
It needs only their rank functions, in any coordinates. -/
noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light Global
open scoped Classical
open Block InvPair Finset

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H : Space}
variable {X : Type} [AddCommGroup X] [Module F X]

def price (D T : Finset X) (l : X →ₗ[F] F) : ℤ :=
  2 * ((∑ x ∈ D, (one (l x) : ℤ)) + ∑ x ∈ T, (one (l x) : ℤ))

/-- Arbitrary subsets of rank three and rank one suffice. -/
def Reject [Fintype (X →ₗ[F] F)] (r : X → ℕ) : Prop :=
  ∃ (D T : Finset X) (C B : ℤ),
    (∀ x ∈ D, r x = 3) ∧ (∀ x ∈ T, r x = 1) ∧ 0 ≤ C ∧
    (∀ l, excess (price D T) C l ≤ B) ∧
    28*C + (∑ l, excess (price D T) C l) + B < 36*(D.card : ℤ) - 42 + 28*T.card

theorem cost_columns (c : M →ₗ[F] (I → F)) (s : Finset I) (fit : Fits c H s)
    (j : X ≃ₗ[F] H) (D T : Finset X) :
    (∑ i ∈ s, price D T ((label c H i).comp j.toLinearMap)) =
    2*((∑ x ∈ D, (weight c (j x).val : ℤ)) + ∑ x ∈ T, (weight c (j x).val : ℤ)) := by
  have step (Y : Finset X) :
      (∑ i ∈ s, ∑ x ∈ Y, (one (((label c H i).comp j.toLinearMap) x) : ℤ)) =
      ∑ x ∈ Y, (weight c (j x).val : ℤ) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => by
      rw [support_sum (fit _ (j x).property),Nat.cast_sum]; rfl
  unfold price
  rw [← mul_sum,sum_add_distrib,step,step]

theorem exclude [Fintype (X →ₗ[F] F)] (f : Frame a b c u v) (nt : t ≠ 0)
    (sub : H ≤ neighbour b c u v) (kt : t ∈ orth H) (dim : finrank F H = 7)
    (long : 14 ≤ weight b (ruling u v)) (low : RankOneFourteen c)
    (j : X ≃ₗ[F] H) (check : Reject fun x => rk (j x).val) : False := by
  obtain ⟨D,T,C,B,rD,rT,nn,bound,gap⟩ := check
  let s := Block.free b u v
  have fit : Fits c H s := fun _ h => off_fit c _ _ (sub h)
  have length : s.card ≤ 28 := by
    unfold s Block.free
    rw [card_compl]
    have := f.card
    unfold weight at long
    omega
  let J : X → M := fun x => (j x).val
  have inj : Function.Injective J := Subtype.val_injective.comp j.injective
  have view : View a b c u v t (D.image J) := by
    refine ⟨f,nt,long,?_⟩
    intro z m
    obtain ⟨x,h,rfl⟩ := mem_image.mp m
    exact ⟨sub (j x).property,rD x h,mem_orth.mp kt _ (j x).property⟩
  have l := view.lower
  rw [card_image_of_injective _ inj,sum_image inj.injOn] at l
  have r (x : X) (m : x ∈ T) : (14 : ℤ) ≤ weight c (J x) := by
    obtain ⟨i,k,ni,nk,eq⟩ := factor_one (rT x m)
    unfold J
    rw [eq]; exact_mod_cast low i k ni nk
  have l' := sum_le_sum r
  rw [sum_const,nsmul_eq_mul] at l'
  obtain ⟨one,pair⟩ := copies_cap f nt sub kt dim fit length
  let lab (i : I) := (label c H i).comp j.toLinearMap
  let back (l : X →ₗ[F] F) := l.comp j.symm.toLinearMap
  have mult_eq (l : X →ₗ[F] F) : mult s lab l = copies c H s (back l) := by
    have iff (i : I) : lab i = l ↔ label c H i = back l := by
      constructor
      · intro h
        ext x
        simpa [lab,back] using DFunLike.congr_fun h (j.symm x)
      intro h
      ext x
      simpa [lab,back] using DFunLike.congr_fun h (j x)
    simp only [copies,mult,iff]
  have distinct : Function.Injective back := by
    intro l k eq
    ext x
    simpa [back] using DFunLike.congr_fun eq (j x)
  have h := priced_labels s lab (price D T) C B nn length bound
    (fun l => (mult_eq _).trans_le (one _))
    (fun l m ne => by rw [mult_eq,mult_eq]; exact pair _ _ (distinct.ne ne))
  unfold lab at h
  rw [cost_columns c s fit] at h
  unfold J at l l'
  omega

end Audit43.Binary.Eight.SquareLate
end

noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Global
open scoped Classical
open Finset Coverage

-- SquareLateIndex
/-! Seven-bit point names and byte-spaced masks of their dual evaluations. -/
section
abbrev Seven := Fin 7 → F

def unpack (m : ℕ) : Seven := fun i => digit i.val m

theorem unpack_xor (m n : ℕ) : unpack (m ^^^ n) = unpack m + unpack n :=
  funext fun i => digit_xor i.val m n

theorem unpack_zero : unpack 0 = 0 := funext fun i => digit_zero i.val

theorem unpack_inj {m n : ℕ} (hm : m < 128) (hn : n < 128) (h : unpack m = unpack n) :
    m = n := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 7
  · have e : digit i m = digit i n := congrFun h ⟨i,hi⟩
    unfold digit at e
    cases r : m.testBit i <;> cases s : n.testBit i <;> simp_all only [Bool.false_eq_true,
      ite_true,ite_false,zero_ne_one,one_ne_zero]
  have d : 128 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 7 ≤ i by omega)
  rw [Nat.testBit_lt_two_pow (hm.trans_le d),Nat.testBit_lt_two_pow (hn.trans_le d)]

def sevenOrder : Fin 128 ≃ Seven :=
  Equiv.ofBijective (fun t => unpack t.val) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j h => Fin.ext (unpack_inj i.isLt j.isLt h),by rw [cardF Seven,finrank_pi]; simp⟩)

def key (t : Seven) := (sevenOrder.symm t).val

theorem key_lt (t : Seven) : key t < 128 := (sevenOrder.symm t).isLt

theorem unpack_key (t : Seven) : unpack (key t) = t := sevenOrder.apply_symm_apply t

theorem key_unpack {m : ℕ} (hm : m < 128) : key (unpack m) = m :=
  unpack_inj (key_lt _) hm (unpack_key _)

theorem key_zero : key 0 = 0 := unpack_inj (key_lt _) (by decide)
  ((unpack_key _).trans unpack_zero.symm)

theorem key_add (s t : Seven) : key (s+t) = key s ^^^ key t :=
  unpack_inj (key_lt _) (Nat.xor_lt_two_pow (key_lt s) (key_lt t) (n:=7))
    (by rw [unpack_key,unpack_xor,unpack_key,unpack_key])

def frequency (t : Seven) : Geo.D Seven :=
  ∑ i, t i • (LinearMap.proj i : Geo.D Seven)

theorem frequency_eval (t u : Seven) : frequency t u = ∑ i, t i * u i := by
  simp [frequency,LinearMap.sum_apply]

theorem frequency_symm (t u : Seven) : frequency t u = frequency u t := by
  simp only [frequency_eval,mul_comm]

theorem frequency_all (l : Geo.D Seven) : ∃ t, l = frequency t := by
  let t : Seven := fun i => l (Pi.single i 1)
  refine ⟨t,LinearMap.ext fun x => ?_⟩
  have h : ∑ i, x i • (Pi.single i 1 : Seven) = x := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  have a := congrArg l h
  simp only [map_sum,map_smul,smul_eq_mul] at a
  rw [frequency_symm,frequency_eval]
  exact a.symm

scoped instance sevenDual : Fintype (Seven →ₗ[F] F) := (binary_size (Seven →ₗ[F] F)).choose
def dualOrder : Seven ≃ (Seven →ₗ[F] F) :=
  Equiv.ofBijective frequency ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨fun l => by obtain ⟨t,h⟩ := frequency_all l; exact ⟨t,h.symm⟩,
       by rw [cardF Seven,cardF,finrank_linearMap_self]⟩)

theorem at_mask (m k : ℕ) (hk : k < 128) :
    digit (8*k) (maskPart 8 m 7) = frequency (unpack m) (unpack k) := by
  rw [frequency_eval,mask_part (by decide) (by omega) _ _ (by decide)]
  rfl

theorem sum_by_key {Z : Type} [AddCommMonoid Z] (f : Seven → Z) :
    ∑ x, f x = ∑ i ∈ range 128, f (unpack i) := by
  rw [← Equiv.sum_comp sevenOrder,← Fin.sum_univ_eq_sum_range]
  rfl

theorem sum_by_dual {Z : Type} [AddCommMonoid Z]
    (f : (Seven →ₗ[F] F) → Z) :
    ∑ l, f l = ∑ i ∈ range 128, f (frequency (unpack i)) := by
  rw [← Equiv.sum_comp dualOrder,sum_by_key]
  rfl
end

-- SquareLateBits
/-! Count up to 128 selected bits by taking the byte-spaced mask modulo 255. -/
section
def pop (m : ℕ) := (m &&& stripe 8 7) % 255

private theorem lane_mod (v n : ℕ) :
    (∑ k ∈ range n, lane 8 k v) % 255 + v / 256^n % 255 ≡ v [MOD 255] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,lane_eq,pow_succ 256,← Nat.div_div_eq_div_mul]
    norm_num at *
    unfold Nat.ModEq at *
    generalize ∑ k ∈ range n, lane 8 k v = a at *
    generalize v / 256^n = b at *
    omega

theorem pop_eq (m : ℕ) :
    pop m = ∑ k ∈ range 128, (m.testBit (8*k)).toNat := by
  let v := m &&& stripe 8 7
  have lim : v < 256^128 := by
    have t := (show v ≤ stripe 8 7 from Nat.and_le_right).trans_lt (stripe_lt 8 7 (by decide))
    rw [pow_mul] at t
    exact t
  have a := lane_mod v 128
  rw [Nat.div_eq_of_lt lim,Nat.zero_mod,add_zero,Nat.ModEq,Nat.mod_mod] at a
  have step (k) (hk : k ∈ range 128) : lane 8 k v = (m.testBit (8*k)).toNat := by
    have h : k < 2^7 := mem_range.mp hk
    have t (j : ℕ) (p : 0 < j) (q : j < 8) : v.testBit (8*k+j) = false := by
      rw [show v = m &&& stripe 8 7 from rfl,Nat.testBit_and,stripe_other _ _ _ _ p q h,Bool.and_false]
    rw [lane_bits _ _ _ t (by decide),show v = m &&& stripe 8 7 from rfl,Nat.testBit_and,
      stripe_at 8 7 k (by decide) h,Bool.and_true]
  have b := sum_le_sum (s:=range 128) fun k _ => (show (m.testBit (8*k)).toNat ≤ 1 by
    cases m.testBit (8*k) <;> decide)
  rw [sum_const,smul_eq_mul,mul_one,card_range] at b
  rw [sum_congr rfl step,Nat.mod_eq_of_lt (b.trans_lt (by decide : 128 < 255))] at a
  exact a.symm

def points (m : ℕ) : Finset Seven :=
  univ.filter fun x => m.testBit (8*key x) = true

theorem mem_points (m : ℕ) (x : Seven) : x ∈ points m ↔ m.testBit (8*key x) = true := by
  simp [points]

theorem pop_card (m : ℕ) : pop m = (points m).card := by
  rw [pop_eq,points,← Nat.cast_id (card _),← sum_boole,sum_by_key]
  apply sum_congr rfl
  intro k hk
  rw [key_unpack (mem_range.mp hk)]
  cases m.testBit (8*k) <;> decide

def costBits (m i : ℕ) : ℕ := pop (m &&& maskPart 8 i 7)

theorem cost_bits (m i : ℕ) :
    (costBits m i : ℤ) = ∑ x ∈ points m, (one (frequency (unpack i) x) : ℤ) := by
  rw [costBits,pop_eq,Nat.cast_sum,points,sum_filter,sum_by_key]
  apply sum_congr rfl
  intro k hk
  have h := mem_range.mp hk
  rw [key_unpack h,Nat.testBit_and,← at_mask _ _ h]
  unfold digit
  cases m.testBit (8*k) <;> cases (maskPart 8 i 7).testBit (8*k) <;> decide
end

end Audit43.Binary.Eight.SquareLate
end

-- SquareLatePacked
/-! A direct executable check for a selected subset of each of ranks three and one. -/
noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Global
open scoped Classical
open Finset

def over (d t c i : ℕ) := 2 * (costBits d i + costBits t i) - c

def passes (d t c b : ℕ) : Bool :=
  (List.range 128).all (fun i => decide (over d t c i ≤ b)) &&
  decide (28*c + ((List.range 128).map (over d t c)).sum + b + 42 < 36*pop d + 28*pop t)

theorem over_eq (d t c i : ℕ) :
    excess (price (points d) (points t)) c (frequency (unpack i)) = (over d t c i : ℤ) := by
  rw [excess,price,← cost_bits,← cost_bits,over]
  omega

theorem checked (d t c b : ℕ) (h : passes d t c b = true)
    (r : Seven → ℕ) (rd : ∀ x ∈ points d, r x = 3) (rt : ∀ x ∈ points t, r x = 1) :
    Reject r := by
  obtain ⟨mx,gap⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨points d,points t,c,b,rd,rt,by omega,?_,?_⟩
  · intro l
    obtain ⟨x,rfl⟩ := frequency_all l
    have z := List.all_eq_true.mp mx (key x) (List.mem_range.mpr (key_lt x))
    have q := of_decide_eq_true z
    rw [← unpack_key x,over_eq]
    exact_mod_cast q
  have g := of_decide_eq_true gap
  rw [sum_by_dual]
  simp only [over_eq,← Nat.cast_sum]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,pop_card,pop_card] at g
  change 28 * (c : ℤ) + (((range 128).sum (over d t c) : ℕ) : ℤ) + b < _
  omega

theorem ready {d t : ℕ} (c b : ℕ) (h : passes d t c b = true)
    (r : Seven → ℕ)
    (rd : ∀ i < 128, d.testBit (8*i) = true → r (unpack i) = 3)
    (rt : ∀ i < 128, t.testBit (8*i) = true → r (unpack i) = 1) :
    Reject r := by
  apply checked d t c b h
  · intro x m
    simpa only [unpack_key] using rd (key x) (key_lt x) ((mem_points d x).mp m)
  intro x m
  simpa only [unpack_key] using rt (key x) (key_lt x) ((mem_points t x).mp m)

end Audit43.Binary.Eight.SquareLate
end

-- SquareLateGrid
/-! Use the first seven coordinates in an existing rank-mask chart. -/
noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Global
open scoped Classical
open Finset Coverage Geo RowEnd

def extend : Seven →ₗ[F] Ten where
  toFun x := Coverage.unpack (key x)
  map_add' x y := by rw [key_add,Coverage.unpack_xor]
  map_smul' r x := by
    rcases binary_scalar r with rfl|rfl <;> simp [key_zero,Coverage.unpack_zero]

def chart7 (g : Grid) : Seven →ₗ[F] Box := g.chart.comp extend

theorem rank_at (g : Grid) (k : ℕ) (h : k < 128) :
    rho (chart7 g (unpack k)) = countRank (g.expand 8).row (8*k) := by
  rw [chart7,LinearMap.comp_apply,← grid_rank g (w:=8) (by decide)]
  have eq : extend (unpack k) = Coverage.unpack k := by
    change Coverage.unpack (key (unpack k)) = _
    rw [key_unpack h]
  rw [eq,Coverage.key_unpack (by omega)]

def masksOK (g : Grid) (d t : ℕ) : Bool :=
  let v := (g.expand 8).row
  (d &&& high v == d) && (d &&& low v == d) && (t &&& high v == 0) && (t &&& low v == t)

theorem ranks_ok (g : Grid) (d t c b : ℕ) (ok : masksOK g d t = true)
    (pass : passes d t c b = true) : Reject fun x => rho (chart7 g x) := by
  let v := (g.expand 8).row
  obtain ⟨dh,dl,th,tl⟩ :=
    (show d &&& high v = d ∧ d &&& low v = d ∧ t &&& high v = 0 ∧ t &&& low v = t from
      by simpa only [masksOK,v,Bool.and_eq_true,beq_iff_eq,and_assoc] using ok)
  apply ready c b pass
  · intro k h hit
    have h₁ := congrArg (fun x : ℕ => x.testBit (8*k)) dh
    have h₂ := congrArg (fun x : ℕ => x.testBit (8*k)) dl
    simp only [Nat.testBit_and,hit,Bool.true_and] at h₁ h₂
    rw [rank_at _ _ h]
    change byMasks (high v) (low v) (8*k) = 3
    simp only [byMasks,digit,h₁,h₂]; decide
  intro k h hit
  have h₁ := congrArg (fun x : ℕ => x.testBit (8*k)) th
  have h₂ := congrArg (fun x : ℕ => x.testBit (8*k)) tl
  simp only [Nat.testBit_and,hit,Bool.true_and,Nat.zero_testBit] at h₁ h₂
  rw [rank_at _ _ h]
  change byMasks (high v) (low v) (8*k) = 1
  simp only [byMasks,digit,h₁,h₂]; decide

end Audit43.Binary.Eight.SquareLate
end

noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty TwentyThree Square Fixed Global
open scoped Classical
open Coverage Geo RowEnd

-- SquareLateData0
/-! Representatives are indexed by their five masks, in the order of pn7.txt. -/
section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def grid_1_2_16_512_32 : Grid := ⟨⟨0,0,16⟩,⟨0,0,0⟩,⟨1,4,32⟩,⟨2,8,64⟩⟩

theorem square_1_2_16_512_32 : Reject fun x => rho (chart7 grid_1_2_16_512_32 x) := by
  exact ranks_ok grid_1_2_16_512_32
    0x1010001000100010100000000000000000000000000000000000000000000000101000100010001010000000000000000000000000000000000000000000000010100010001000101000000000000000000000000000000000000000000000001010001000100010100000000000000000000000000000000000000000000
    0x1000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000 28 20 (by decide +kernel) (by decide +kernel)

def grid_1_2_16_1024_256 : Grid := ⟨⟨0,0,0⟩,⟨0,4,32⟩,⟨1,8,0⟩,⟨2,16,64⟩⟩

theorem square_1_2_16_1024_256 : Reject fun x => rho (chart7 grid_1_2_16_1024_256 x) := by
  exact ranks_ok grid_1_2_16_1024_256
    0x101000000010100000000000100010000010100010100000100010000000000010001000000000001000100000000000100010000000000010001000000000000010100000101000100010001000100010100000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    0x0 36 12 (by decide +kernel) (by decide +kernel)

def grid_1_2_64_1024_4 : Grid := ⟨⟨0,2,16⟩,⟨0,4,32⟩,⟨0,0,0⟩,⟨1,8,64⟩⟩

theorem square_1_2_64_1024_4 : Reject fun x => rho (chart7 grid_1_2_64_1024_4 x) := by
  exact ranks_ok grid_1_2_64_1024_4
    0x10001000000000001000100000001000000010000000100000001000000010001000000000001000100000000000000000000000000000000000000000000000100010000000000010001000000010000000100000001000000010000000100010000000000010001000000000000000000000000000000000000000000
    0x1000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000 28 20 (by decide +kernel) (by decide +kernel)

def grid_1_16_36_512_256 : Grid := ⟨⟨0,0,0⟩,⟨1,4,0⟩,⟨4,8,32⟩,⟨2,16,64⟩⟩

theorem square_1_16_36_512_256 : Reject fun x => rho (chart7 grid_1_16_36_512_256 x) := by
  exact ranks_ok grid_1_16_36_512_256
    0x10100000000010000010100010001000001010001000000010100000000000100010100010001010101000000000001000101000100010101010000000000010100010001000001010001000100010100000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000
    0x0 44 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_36_576_256 : Grid := ⟨⟨0,0,0⟩,⟨1,4,16⟩,⟨4,16,32⟩,⟨2,8,64⟩⟩

theorem square_1_16_36_576_256 : Reject fun x => rho (chart7 grid_1_16_36_576_256 x) := by
  exact ranks_ok grid_1_16_36_576_256
    0x1010000000100010001010001000001010001000000010100000000000101000001010001000001000101000101010100000000010101010000000000010001000101000000000001010000000101000100010001010000000000000000010101010000010100000101000000000000000000000000000000000000
    0x0 52 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_36_2048_256 : Grid := ⟨⟨0,0,0⟩,⟨1,4,32⟩,⟨4,8,64⟩,⟨2,16,0⟩⟩

theorem square_1_16_36_2048_256 : Reject fun x => rho (chart7 grid_1_16_36_2048_256 x) := by
  exact ranks_ok grid_1_16_36_2048_256
    0x1000100010100010000010100010000000000010100000101000000000000000101000100010000010100010001000101000000000000010100000000000000000101010100000101010100000000010100000101000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    0x0 40 8 (by decide +kernel) (by decide +kernel)
end

-- SquareLateData1
/-! Representatives are indexed by their five masks, in the order of pn7.txt. -/
section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def grid_1_16_36_2050_256 : Grid := ⟨⟨0,0,0⟩,⟨64,2,16⟩,⟨2,4,32⟩,⟨1,8,64⟩⟩

theorem square_1_16_36_2050_256 : Reject fun x => rho (chart7 grid_1_16_36_2050_256 x) := by
  exact ranks_ok grid_1_16_36_2050_256
    0x10000010101000000010001000000010000010001010100010100010000000100010000000001000001010100000000010101010000000001010101000001010100000100000000010001000000010000000100000001000000010000000001010001010000010001000000000000000000000000000000000000000000
    0x0 48 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_36_2052_256 : Grid := ⟨⟨0,0,0⟩,⟨1,64,16⟩,⟨64,4,32⟩,⟨2,8,64⟩⟩

theorem square_1_16_36_2052_256 : Reject fun x => rho (chart7 grid_1_16_36_2052_256 x) := by
  exact ranks_ok grid_1_16_36_2052_256
    0x10100000100010000010100000101010000010100000100000101000101000000000001000001010101010001000101010101000100010101010100010100010001000101000000000000010001000100010000000000000000000101000000000000010100000000000000000000000000000000000000000000
    0x0 52 16 (by decide +kernel) (by decide +kernel)

def grid_1_16_512_1026_256 : Grid := ⟨⟨0,0,0⟩,⟨32,4,0⟩,⟨1,8,32⟩,⟨2,16,64⟩⟩

theorem square_1_16_512_1026_256 : Reject fun x => rho (chart7 grid_1_16_512_1026_256 x) := by
  exact ranks_ok grid_1_16_512_1026_256
    0x1010000000000010000010101010101000001010101010001010000000000010001000000000001000100000000000100010000000000010001000000000000000101010101010000010101010101010100000000000001010000000000000000000000000000000000000000000000000000000000000000000000000000
    0x0 44 20 (by decide +kernel) (by decide +kernel)

def grid_1_16_512_1032_256 : Grid := ⟨⟨0,0,0⟩,⟨1,4,0⟩,⟨2,8,32⟩,⟨32,16,64⟩⟩

theorem square_1_16_512_1032_256 : Reject fun x => rho (chart7 grid_1_16_512_1032_256 x) := by
  exact ranks_ok grid_1_16_512_1032_256
    0x10100000000010000010100010001000001010001000000010100000000000101000100010001010000000000000001010001000100010100000000000000010001010001000001000101000100010101010000000001010101000000000000000000000000000000000000000000000000000000000000000000000000
    0x0 44 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_512_1064_256 : Grid := ⟨⟨0,0,0⟩,⟨1,4,0⟩,⟨2,8,32⟩,⟨36,16,64⟩⟩

theorem square_1_16_512_1064_256 : Reject fun x => rho (chart7 grid_1_16_512_1064_256 x) := by
  exact ranks_ok grid_1_16_512_1064_256
    0x101000000000000000101000100010000010100010001000101000000000000000101000100010001010000000000000001010001000100010100000000000001000100010001000100010001000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    0x0 36 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_516_1030_256 : Grid := ⟨⟨0,0,0⟩,⟨48,2,16⟩,⟨16,4,32⟩,⟨1,8,64⟩⟩

theorem square_1_16_516_1030_256 : Reject fun x => rho (chart7 grid_1_16_516_1030_256 x) := by
  exact ranks_ok grid_1_16_516_1030_256
    0x101000101010101000001000001000000000101010001010101000000000101000000010101000001010100000000000000000000000000000000000001010001000101010000010001000000000101010001010101000000010000000001000101010101010001000000000000000000000000000000000000000000
    0x0 52 12 (by decide +kernel) (by decide +kernel)
end

-- SquareLateData2
/-! Representatives are indexed by their five masks, in the order of pn7.txt. -/
section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def grid_1_16_516_1032_256 : Grid := ⟨⟨0,0,0⟩,⟨1,2,16⟩,⟨16,4,32⟩,⟨32,8,64⟩⟩

theorem square_1_16_516_1032_256 : Reject fun x => rho (chart7 grid_1_16_516_1032_256 x) := by
  exact ranks_ok grid_1_16_516_1032_256
    0x10001000100010000000001010000000101000001010001010000010000010000010100010100010100000100010000000000010001000000000000010100010000010000010101010000000101000001010001010000010100000101010101010101000000000000000000000000000000000000000000000000
    0x0 52 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_516_1158_256 : Grid := ⟨⟨0,0,0⟩,⟨56,2,16⟩,⟨16,4,32⟩,⟨1,8,64⟩⟩

theorem square_1_16_516_1158_256 : Reject fun x => rho (chart7 grid_1_16_516_1158_256 x) := by
  exact ranks_ok grid_1_16_516_1158_256
    0x100010000010101000001000001000000010000000001010101000000010000010000010101000001010100000101010100000000000000000000000000000100010000000000010001000000010000000100000001000000010000000001000101010101010001000000000000000000000000000000000000000000
    0x0 44 8 (by decide +kernel) (by decide +kernel)

def grid_1_16_516_2112_256 : Grid := ⟨⟨0,0,0⟩,⟨1,4,16⟩,⟨16,64,32⟩,⟨2,8,64⟩⟩

theorem square_1_16_516_2112_256 : Reject fun x => rho (chart7 grid_1_16_516_2112_256 x) := by
  exact ranks_ok grid_1_16_516_2112_256
    0x101000100010001010001010000000000000001010001000100000101000100000101000001000101000100010001000100010001000100010001000001000100010101000000000000000101000100010001010000000000000101010101010101000000000000000000000000000000000000000000000000
    0x0 52 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_516_2114_256 : Grid := ⟨⟨0,0,0⟩,⟨68,2,16⟩,⟨16,4,32⟩,⟨1,8,64⟩⟩

theorem square_1_16_516_2114_256 : Reject fun x => rho (chart7 grid_1_16_516_2114_256 x) := by
  exact ranks_ok grid_1_16_516_2114_256
    0x100010000010101000001000001000000000101010100000001000000010000010000010100010100010100000000000000000000000000000000000000000100000101010000010001000000000101010100000001000000010000000001000101010101010001000000000000000000000000000000000000000000
    0x0 44 12 (by decide +kernel) (by decide +kernel)

def grid_1_16_584_1158_256 : Grid := ⟨⟨0,0,0⟩,⟨41,2,16⟩,⟨1,4,32⟩,⟨20,8,64⟩⟩

theorem square_1_16_584_1158_256 : Reject fun x => rho (chart7 grid_1_16_584_1158_256 x) := by
  exact ranks_ok grid_1_16_584_1158_256
    0x10000010000010100010001000000010000000001000000000101000000000101010000010000000100010000000101000101000000000001000100000000000000010100000000000001010000000101000100010001010000000000000100010001000100000000000000000000000000000000000000000000000000
    0x0 40 4 (by decide +kernel) (by decide +kernel)
end

end Audit43.Binary.Eight.SquareLate
end

-- SquareLateCoverage
/-! Direct application to a seven-space whose rank profile is one of the
seventeen terminal profiles. Orbit coverage is a separate question. -/
noncomputable section
namespace Audit43.Binary.Eight.SquareLate
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Global
open scoped Classical
open Coverage Geo RowEnd

def full (g : Grid) : Bool :=
  let v := (g.expand 1).row
  ((high v ||| low v) &&& (2^128 - 1)) == 2^128 - 2

theorem full_detect {g : Grid} (ok : full g = true) (x : Seven)
    (z : rho (chart7 g x) = 0) : x = 0 := by
  let v := (g.expand 1).row
  have hx : countRank v (key x) = 0 := by
    have r := grid_rank g (w:=1) (by decide) (extend x)
    have k : Coverage.key (extend x) = key x :=
      Coverage.key_unpack ((key_lt x).trans (by decide : 128 < 1024))
    rw [k,one_mul] at r
    exact r.trans z
  have hit := (digit_nul _ _).mpr ((count_rank_zero _ _).mp hx)
  have eq := congrArg (fun m : ℕ => m.testBit (key x)) (show
    ((high v ||| low v) &&& (2^128 - 1)) = 2^128 - 2 from eq_of_beq ok)
  by_contra ne
  have pos : 0 < key x := Nat.pos_of_ne_zero fun k => ne
    ((unpack_key x).symm.trans ((congrArg unpack k).trans unpack_zero))
  have b : 2^128-2 = (2^128-1) ^^^ (1:ℕ) := by decide +kernel
  rw [Nat.testBit_and,hit,b,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (key_lt x),
      Nat.testBit_lt_two_pow (show 1 < 2^(key x) from Nat.one_lt_pow (by omega) (by decide))] at eq
  contradiction

def grids : List Grid := [
  grid_1_2_16_512_32,
  grid_1_2_16_1024_256,
  grid_1_2_64_1024_4,
  grid_1_16_36_512_256,
  grid_1_16_36_576_256,
  grid_1_16_36_2048_256,
  grid_1_16_36_2050_256,
  grid_1_16_36_2052_256,
  grid_1_16_512_1026_256,
  grid_1_16_512_1032_256,
  grid_1_16_512_1064_256,
  grid_1_16_516_1030_256,
  grid_1_16_516_1032_256,
  grid_1_16_516_1158_256,
  grid_1_16_516_2112_256,
  grid_1_16_516_2114_256,
  grid_1_16_584_1158_256]

theorem checked_all : ∀ g ∈ grids, full g = true ∧ Reject (fun x => rho (chart7 g x)) := by
  unfold grids
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_2_16_512_32⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_2_16_1024_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_2_64_1024_4⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_36_512_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_36_576_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_36_2048_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_36_2050_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_36_2052_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_512_1026_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_512_1032_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_512_1064_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_516_1030_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_516_1032_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_516_1158_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_516_2112_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_516_2114_256⟩,?_⟩
  rw [List.forall_mem_cons]
  refine ⟨⟨by decide +kernel, square_1_16_584_1158_256⟩,?_⟩
  simp

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H : Space}

theorem not_seventeen (f : Frame a b c u v) (nt : t ≠ 0)
    (long : 14 ≤ weight b (ruling u v)) (low : Light.RankOneFourteen c)
    (g : Grid) (hg : g ∈ grids) (j : Seven →ₗ[F] M)
    (sub : ∀ x, j x ∈ neighbour b c u v) (kt : ∀ x, mv (j x) t = 0)
    (rank : ∀ x, rk (j x) = rho (chart7 g x)) : False := by
  obtain ⟨ok,check⟩ := checked_all g hg
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply full_detect ok
    rw [← rank,hx,← height_line,show lineOf 0 = ⊥ from by simp [lineOf]]
    have h := height_le (K:=⊥) (P:=⊥)
      (fun y n t => by rw [show y = 0 from n]; ext; simp [mv])
    rw [finrank_bot] at h
    omega
  have le : j.range ≤ neighbour b c u v := by rintro _ ⟨x,rfl⟩; exact sub x
  have ker : t ∈ orth j.range := by
    apply mem_orth.mpr
    rintro _ ⟨x,rfl⟩
    exact kt x
  have dim : finrank F j.range = 7 := by rw [LinearMap.finrank_range_of_inj inj]; simp [Seven]
  apply exclude f nt le ker dim long low (LinearEquiv.ofInjective j inj)
  have eq : (fun x => rk (j x)) = (fun x => rho (chart7 g x)) := funext rank
  exact eq.symm ▸ check

end Audit43.Binary.Eight.SquareLate
end

-- SevenCriterion
/-! A finite covering question involving subspaces of matrices only. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

def SixBlock (E : Space) : Prop :=
  40 ≤ pointCount E 3 ∧ ∃ H : Space, H ≤ E ∧ finrank F H = 6 ∧ width H = 4 ∧ height H ≤ 2

def SquareForm (j : SquareLate.Seven →ₗ[F] M) : Prop :=
  (∃ t : V, t ≠ 0 ∧ ∀ x, mv (j x) t = 0) ∧
    ∃ g ∈ SquareLate.grids, ∀ x, rk (j x) = rho (SquareLate.chart7 g x)

/-- One statement independent of the trace identity, the formulas and their length.
A seven-space has either a large six-space, a joint price, or one of the seventeen square types. -/
def SevenCheck : Prop :=
  ∀ E : Space, finrank F E = 7 → height E = 3 → pointCount E 1 + 3 * pointCount E 3 ≤ 191 →
    SixBlock E ∨ ∃ j : SquareLate.Seven →ₗ[F] M, Function.Injective j ∧ (∀ x, j x ∈ E) ∧
      (SevenBid (Fixed.ranks j) ∨ SquareForm j)

theorem rank_in (h : x ∈ E) : rk x ≤ height E := by
  rw [← height_line]
  exact height_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr h)

theorem min_fourteen (e : Exact a b c) (one : RankOneFourteen c) : MinimumEight c :=
  minimum e (fun u v nu nv => le_trans (by decide) (one u v nu nv))

def Mode (b c : M →ₗ[F] (I → F)) (u v : V) (E : Space) :=
  weight b (ruling u v) = 14 ∨ (RankOneFifteen c ∧ ∃ x ∈ E, rk x = 3)

variable (f : LocalData a b c u v E)
include f

theorem LocalData.fits : Fits c E (supp b (ruling u v))ᶜ :=
  fun _ m => off_fit c _ _ (f.inc m)

theorem LocalData.height_le_three : height E ≤ 3 := by
  apply into_three f.nu
  intro x m
  apply LinearMap.mem_ker.mpr
  apply miss_row f.e f.nv
  intro i n
  exact away_iff.mp (f.inc m) i (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left n⟩)

theorem LocalData.avoid_block (d : finrank F E = 7) (mb : RankOneFourteen b)
    (mode : Mode b c u v E) (block : SixBlock E) : False := by
  obtain ⟨many,H,h,dim,wd,ht⟩ := block
  have fit : Fits c H (supp b (ruling u v))ᶜ := fun _ m => f.fits _ (h m)
  have l := f.long
  by_cases w : weight b (ruling u v) = 14
  · have small := min_fourteen f.e.cycle.cycle mb
    have act := Rect.six_uses_all f.e f.n small mb w dim wd ht fit
    have off : onSet (supp b (ruling u v))ᶜᶜ (b (ruling u v)) := by
      rw [compl_compl]; exact fun _ m => miss m
    have lim := Rect.six_fourteen f.e f.n small mb w dim wd ht fit off
    have size : (supp b (ruling u v))ᶜ.card = 28 := by
      have s := (card_compl_add_card (supp b (ruling u v))).trans_le f.n
      unfold weight at w
      omega
    exact no_six_coset f.one d dim h act size f.fits
      (fun _ m _ => (rank_in m).trans f.height_le_three) (fun _ m _ => (rank_in m).trans ht)
      many (f.loss_fourteen d.le w) (f.loss_no_eight d.le w)
  obtain ⟨x,mx,r⟩ := (Or.resolve_left mode w).2
  exact Rect.no_six_after f.e f.n f.pb (by omega : 15 ≤ weight b (ruling u v))
    dim wd ht fit r (f.inc mx)

theorem LocalData.not_seven (check : SevenCheck) (pc : Profile23 c) (mb : RankOneFourteen b)
    (d : finrank F E = 7) (mode : Mode b c u v E) : False := by
  have ht := f.height_le_three
  have three : height E = 3 := by
    rcases mode with w|⟨_,x,m,r⟩
    · by_contra ne
      exact Rect.no_plane_fourteen f.e f.n (min_fourteen f.e.cycle.cycle mb) w d (by omega) f.fits
    have := rank_in m
    omega
  have cap : pointCount E 1 + 3 * pointCount E 3 ≤ 191 := by
    apply rank_cap f.one d f.fits (fun _ m _ => (rank_in m).trans ht)
    have n : (supp b (ruling u v))ᶜ.card + weight b (ruling u v) ≤ 42 :=
      (card_compl_add_card _).trans_le f.n
    have l := f.long
    by_cases w : weight b (ruling u v) = 14
    · exact .inl ⟨by omega,f.loss_fourteen d.le w⟩
    exact .inr ⟨by omega,(f.loss_later d.le).trans (by decide)⟩
  rcases check E d three cap with block|⟨j,inj,sub,bill|sq⟩
  · exact f.avoid_block d mb mode block
  · exact f.priced pc d (Or.imp_right And.left mode) inj sub bill
  obtain ⟨⟨t,nt,ker⟩,g,hg,r⟩ := sq
  exact SquareLate.not_seventeen ⟨f.e,f.n,f.pa,f.pb,pc,f.low,f.nu,f.nv⟩ nt f.long f.one
    g hg j (fun x => f.inc (sub x)) ker r

end Audit43.Binary.Eight.Global
end

-- ExtendSeven
/-! Keep a chosen test when cutting a neighbour down to seven dimensions. -/
namespace Audit43.Binary.Eight.Global
open Module Costing

theorem extend_seven {E : Space} {x : M} (big : 7 ≤ finrank F E) (m : x ∈ E) :
    ∃ H : Space, H ≤ E ∧ finrank F H = 7 ∧ x ∈ H := by
  obtain ⟨K,k,d⟩ := take_dim E big
  by_cases hx : x ∈ K
  · exact ⟨K,k,d,hx⟩
  obtain ⟨L,l,f⟩ := take_dim K (show 6 ≤ finrank F K by omega)
  have nz : x ≠ 0 := fun z => hx (z ▸ K.zero_mem)
  have dis : Disjoint L (lineOf x) := by
    apply Submodule.disjoint_def.mpr
    intro y my hy
    rcases Expansion.on_line hy with e|e
    · exact e
    exact (hx (l (e ▸ my))).elim
  refine ⟨L ⊔ lineOf x, sup_le (l.trans k) ((Submodule.span_singleton_le_iff_mem _ _).mpr m),
    ?_, Submodule.mem_sup_right (mem_line x)⟩
  have count := Submodule.finrank_sup_add_finrank_inf_eq L (lineOf x)
  rw [dis.eq_bot,finrank_bot,f,show finrank F (lineOf x) = 1 from finrank_span_singleton nz]
    at count
  omega

end Audit43.Binary.Eight.Global

-- EndReverse
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light Finset

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {P Q R : Flats} {x y z : M} {S : Finset I}

theorem parity_reverse (b : M →ₗ[F] (I → F)) :
    parity (b.comp transpose4) = 0 ↔ parity b = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun h (transpose4 x)
  intro h
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun h (transpose4 x)

theorem allowance_reverse (a b c : M →ₗ[F] (I → F)) :
    allowance (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) =
      allowance a b c := by
  have t : allEven (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) ↔
      allEven a b c := by
    simp only [allEven,parity_reverse]
    tauto
  simp only [allowance,t]

theorem rank_reverse (x : M) : rk (transpose4 x) = rk x := by
  rw [← height_line x]
  unfold rk height
  rw [rev_line]

theorem fifteen_reverse (h : RankOneFifteen b) : RankOneFifteen (b.comp transpose4) := by
  intro u v nu nv
  have t : transpose4 (ruling u v) = ruling v u := by ext; exact mul_comm _ _
  change 15 ≤ weight b (transpose4 (ruling u v))
  rw [t]
  exact h _ _ nv nu

def opposite_equiv (c : M →ₗ[F] (I → F)) (s : Finset I) :
    away c s ≃ away (c.comp transpose4) s where
  toFun x := ⟨transpose4 x.val,x.property⟩
  invFun x := ⟨transpose4 x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem end_unflip {t : ℤ} (h : EndPair (b.comp transpose4) (c.comp transpose4) t) :
    EndPair b c t := by
  constructor
  · intro y r w
    rw [← flip_dim]
    exact h.1 (transpose4 y) ((rank_reverse y).trans r) w
  intro rb rc y r mx
  have m : ∃ x ∈ away (c.comp transpose4) (supp (b.comp transpose4) (transpose4 y)),
      rk x = 3 := by
    obtain ⟨x,hx,rx⟩ := mx
    exact ⟨transpose4 x,hx,(rank_reverse x).trans rx⟩
  obtain ⟨d,k⟩ := h.2 (fifteen_reverse rb) (fifteen_reverse rc)
    (transpose4 y) ((rank_reverse y).trans r) m
  constructor
  · rw [← flip_dim]
    exact d
  apply le_trans _ k
  apply le_of_eq
  let f := opposite_equiv c (supp b y)
  apply Fintype.sum_equiv f
  intro x
  change (if rk x.val = 2 then max (0:ℤ) (11 - (weight c x.val : ℤ)) else 0) =
    if rk (transpose4 x.val) = 2 then max (0:ℤ) (11 - (weight c x.val : ℤ)) else 0
  rw [rank_reverse]

end Audit43.Binary.Eight.Global
end

-- EndFromSeven
/-! Derive both local inputs from the finite seven-space statement. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

theorem from_seven (check : SevenCheck) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (least : Shortest (Fintype.card I)) (pa : Profile23 a) (pb : Profile23 b) (pc : Profile23 c)
    (mb : RankOneFourteen b) (mc : RankOneFourteen c) : EndPair b c (allowance a b c) := by
  have ind := necessary_pairs (entire e) (shortest_cost least)
  have low := min_fourteen e mc
  have localize (u v : V) (nu : u ≠ 0) (nv : v ≠ 0)
      (E : Space) (h : E ≤ neighbour b c u v) : LocalData a b c u v E :=
    ⟨e,n,pa,pb,ind,low,mc,nu,nv,h,mb u v nu nv⟩
  constructor
  · intro y r w
    obtain ⟨u,v,nu,nv,rfl⟩ := factor_one r
    by_contra! big
    obtain ⟨H,h,d⟩ := take_dim (neighbour b c u v) (show 7 ≤ _ from big)
    exact (localize u v nu nv H h).not_seven check pc mb d (.inl w)
  intro _ high y r mx
  obtain ⟨u,v,nu,nv,rfl⟩ := factor_one r
  let E := neighbour b c u v
  have dim : finrank F E ≤ 6 := by
    by_contra! big
    obtain ⟨x,m,k⟩ := mx
    obtain ⟨H,h,d,hx⟩ := extend_seven (show 7 ≤ finrank F E from big) (x:=x) m
    exact (localize u v nu nv H h).not_seven check pc mb d (.inr ⟨high,x,hx,k⟩)
  have z := (localize u v nu nv E le_rfl).savings dim
  refine ⟨dim,?_⟩
  rw [savings_cast,allowance]
  split
  · next even => exact_mod_cast z.2 even.2.2
  exact_mod_cast z.1

theorem fourteen_reverse (h : RankOneFourteen b) : RankOneFourteen (b.comp transpose4) := by
  intro u v nu nv
  have t : transpose4 (ruling u v) = ruling v u := by ext; exact mul_comm _ _
  change 14 ≤ weight b (transpose4 (ruling u v))
  rw [t]
  exact h _ _ nv nu

theorem end_both (check : SevenCheck) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (least : Shortest (Fintype.card I)) (pa : Profile23 a) (pb : Profile23 b) (pc : Profile23 c)
    (ma : RankOneFourteen a) (mb : RankOneFourteen b) (mc : RankOneFourteen c) :
    EndPair b a (allowance a b c) ∧ EndPair b c (allowance a b c) := by
  have west := from_seven check e.reverse n least (flip_profile pc) (flip_profile pb)
    (flip_profile pa) (fourteen_reverse mb) (fourteen_reverse ma)
  rw [allowance_reverse] at west
  exact ⟨end_unflip west,from_seven check e n least pa pb pc mb mc⟩

end Audit43.Binary.Eight.Global
end

-- NineBlockByRank
/-! An eight-dimensional space of height at most two contains a full two-row block. -/
noncomputable section
namespace Audit43.Binary.Eight.NinePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V} {H L : Space} {s : Finset I}

theorem block_inside (d : finrank F L = 8) (h : height L ≤ 2) :
    ∃ p q : V, p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q ∧ block p q ≤ L := by
  have r := (rectangle L).trans (Nat.mul_le_mul_right _ (area L).1)
  have ht : finrank F (Out L) = 2 := by rw [out_dim]; omega
  have sub : L ≤ (Global.byColumn (Out L)).range := by
    intro x mx
    apply (Global.in_block x _).mp
    rintro _ ⟨v,rfl⟩
    exact values L ⟨x,mx⟩ v
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    apply (LinearMap.finrank_range_le _).trans
    rw [finrank_pi_fintype,Finset.sum_const,card_univ,Fintype.card_fin,ht,d]; decide)
  have closed (p : V) (m : p ∈ Out L) (x : V) : imageRuling p x ∈ L := by
    apply eq.ge
    refine ⟨fun j => x j • (⟨p,m⟩ : Out L),?_⟩
    ext i j
    exact mul_comm _ _
  obtain ⟨p,q,hp,hq,np,nq,ne⟩ := two_members (Out L) ht
  refine ⟨p,q,np,nq,ne,?_⟩
  intro x m
  obtain ⟨x,y,rfl⟩ := block_iff.mp m
  exact L.add_mem (closed p hp x) (closed q hq y)

end Audit43.Binary.Eight.NinePrice
end

-- PencilCoordinateDefs
/-! The 24 pencils retain actual changes of basis on the input and output of the rectangle. -/
noncomputable section
namespace Audit43.Binary.Eight.Light
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage

def pencils24 : List Pencil :=
  [pencil1,pencil2,pencil3,pencil4,pencil5,pencil6,pencil7,pencil8,
    pencil9,pencil10,pencil11,pencil12,pencil13,pencil14,pencil15,pencil16,
    pencil17,pencil18,pencil19,pencil20,pencil21,pencil22,pencil23,pencil24]

def InOrbit (E : Submodule F Box) : Prop :=
  ∃ s ∈ pencils24, ∃ (e : Box ≃ₗ[F] Box) (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip),
    (∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap)) ∧
    (s.left.ker ⊓ s.right.ker : Submodule F Box).map e.toLinearMap = E

theorem InOrbit.refl {s : Pencil} (m : s ∈ pencils24) : InOrbit (s.left.ker ⊓ s.right.ker) :=
  ⟨s,m,LinearEquiv.refl F _,LinearEquiv.refl F _,LinearEquiv.refl F _,
    fun _ => rfl,Submodule.map_id _⟩

theorem InOrbit.map {E : Submodule F Box} (h : InOrbit E)
    (f : Box ≃ₗ[F] Box) (A : V ≃ₗ[F] V) (B : Block.Trip ≃ₗ[F] Block.Trip)
    (act : ∀ x : Box, f x = B.toLinearMap.comp (x.comp A.toLinearMap)) :
    InOrbit (E.map f.toLinearMap) := by
  obtain ⟨s,m,e,C,D,v,rfl⟩ := h
  refine ⟨s,m,e.trans f,A.trans C,D.trans B,?_,Submodule.map_comp _ _ _⟩
  intro x
  rw [LinearEquiv.trans_apply,act,v]
  rfl

namespace Coordinates

def EveryOrbit : Prop := ∀ E : Submodule F Box, finrank F E = 10 → InOrbit E

theorem orbit_transport (a b : Geo.D Box) (f : MatL Box Box) (e : Box ≃ₗ[F] Box)
    (C : V ≃ₗ[F] V) (D : Block.Trip ≃ₗ[F] Block.Trip)
    (act : ∀ x : Box, e x = D.toLinearMap.comp (x.comp C.toLinearMap))
    (fi : ∀ x, f (e x) = x)
    (h : InOrbit (a.ker ⊓ b.ker)) :
    InOrbit ((a.comp f).ker ⊓ (b.comp f).ker) := by
  have eq : (a.ker ⊓ b.ker : Submodule F Box).map e.toLinearMap =
      (a.comp f).ker ⊓ (b.comp f).ker := by
    apply Submodule.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    constructor
    · intro m
      obtain ⟨z,mz,t⟩ := Submodule.mem_map.mp m
      have p : z = y := e.injective t
      subst z
      exact ⟨LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,fi]; exact LinearMap.mem_ker.mp mz.1),
        LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,fi]; exact LinearMap.mem_ker.mp mz.2)⟩
    intro m
    have t : f (e y) ∈ (a.ker ⊓ b.ker : Submodule F Box) :=
      ⟨LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp m.1),
       LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp m.2)⟩
    rw [fi] at t
    exact Submodule.mem_map.mpr ⟨y,t,rfl⟩
  rw [← eq]
  exact h.map e C D act

theorem orbit_supplied_output (a b : Geo.D Box) (e : Block.Trip ≃ₗ[F] Block.Trip)
    (h : InOrbit (a.ker ⊓ b.ker)) :
    InOrbit ((a.comp (changeOut e)).ker ⊓ (b.comp (changeOut e)).ker) := by
  let f : Box ≃ₗ[F] Box := (LinearEquiv.refl F V).arrowCongr e.symm
  exact orbit_transport a b _ f (LinearEquiv.refl F V) e.symm (fun _ => rfl) (undo e.symm) h

theorem orbit_supplied_input (a b : Geo.D Box) (e : V ≃ₗ[F] V)
    (h : InOrbit (a.ker ⊓ b.ker)) :
    InOrbit ((a.comp (pre e.toLinearMap)).ker ⊓ (b.comp (pre e.toLinearMap)).ker) := by
  let f : Box ≃ₗ[F] Box := e.arrowCongr (LinearEquiv.refl F Block.Trip)
  exact orbit_transport a b _ f e.symm (LinearEquiv.refl F Block.Trip) (fun _ => rfl)
    (fun x => LinearMap.ext fun v => congrArg x (e.symm_apply_apply v)) h

theorem orbit_cover_of_pencils (h : ∀ a b : Geo.D Box,
    a ≠ 0 → b ≠ 0 → a ≠ b → InOrbit (a.ker ⊓ b.ker)) : EveryOrbit := by
  intro E d
  have dim : finrank F E.dualAnnihilator = 2 := by
    have p := Subspace.finrank_add_finrank_dualAnnihilator_eq E
    have box : finrank F Box = 12 := by
      rw [finrank_linearMap,vdim]
      simp [Block.Trip]
    omega
  obtain ⟨a,b,ma,mb,na,nb,ne⟩ := RowEnd.two_members E.dualAnnihilator dim
  have eq : a.ker ⊓ b.ker = E := by
    apply le_antisymm
    · intro x m
      exact equations dim ma mb na nb ne x (LinearMap.mem_ker.mp m.1)
        (LinearMap.mem_ker.mp m.2)
    intro x m
    exact ⟨LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp ma x m),
      LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp mb x m)⟩
  have good : InOrbit E := eq ▸ h a b na nb ne
  exact good

def orbit_Suitable (a b : Geo.D Box) : Prop :=
  a ≠ 0 → b ≠ 0 → a ≠ b → InOrbit (a.ker ⊓ b.ker)

theorem orbit_suitable_twist (a b c d : Geo.D Box) (e : Block.Trip ≃ₗ[F] Block.Trip)
    (i j : Pick) (ij : i ≠ j) (hs : orbit_Suitable a b)
    (ht : ∀ x, x ∈ relation c d ↔ twist e i j x ∈ relation a b) : orbit_Suitable c d := by
  obtain ⟨p,q,ker,mem⟩ := twist_equations a b e i j ij
  have eq : relation p q = relation c d := Submodule.ext fun x => (mem x).trans (ht x).symm
  obtain ⟨f,rfl,rfl⟩ := stack_equiv eq
  intro nc nd ne
  let K : MatL Box Box := (changeOut e).comp (pre f.toLinearMap)
  have imp (x : Box) (ax : a (K x) = 0) (bx : b (K x) = 0) :
      x ∈ (p.comp (pre f.toLinearMap)).ker ⊓ (q.comp (pre f.toLinearMap)).ker := by
    have m : pre f.toLinearMap x ∈ p.ker ⊓ q.ker := by
      rw [ker]
      exact ⟨LinearMap.mem_ker.mpr ax,LinearMap.mem_ker.mpr bx⟩
    exact ⟨LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp m.1),
      LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp m.2)⟩
  have single := pencil_ne_single nc nd ne
  have na : a ≠ 0 := fun z =>
    single (b.comp K) fun x bx => imp x (by rw [z]; rfl) bx
  have nb : b ≠ 0 := fun z =>
    single (a.comp K) fun x ax => imp x ax (by rw [z]; rfl)
  have ab : a ≠ b := fun z =>
    single (a.comp K) fun x ax => imp x ax (by rw [← z]; exact ax)
  apply orbit_supplied_input
  rw [ker]
  exact orbit_supplied_output a b e (hs na nb ab)

theorem orbit_pencil_right_zero (s : Pencil)
    (h : ∀ i, s.col i / 8 = 0) : orbit_Suitable s.left s.right := by
  intro _ n
  apply False.elim
  apply n
  apply (pull_zero _).mp
  apply LinearMap.ext
  intro x
  funext i
  simp [Pencil.pull_right,h,rowBit_apply,digit_zero]

end Coordinates

end Audit43.Binary.Eight.Light
end
