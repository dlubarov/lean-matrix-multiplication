import BinaryMM.C28ShortPlanes

/-!
# 29. Three rows and two successive squares
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.SquarePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Block

-- SqWalsh
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

def heavy {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    (x : MatL X Y) : ℤ := if 2 ≤ rho x then 1 else 0

def coeff (n d : ℕ) : ℤ :=
  (if d = 0 then (2:ℤ)^(n*3) else 0) - 2^(3-d) * 2^n + 2^n + 6

variable [Fintype (MatL X Y)]

theorem transform (hy : finrank F Y = 3) (l : D (MatL X Y)) :
    walsh heavy l = coeff (finrank F X) (rho (pull l)) := by
  have aux (x : MatL X Y) : heavy x = 1 - layer 1 x - spike x := by
    unfold heavy layer spike
    rw [← rho_zero]
    split_ifs <;> omega
  unfold walsh
  simp_rw [aux,sub_mul,one_mul]
  rw [sum_sub_distrib,sum_sub_distrib,lin_sum,sum_spike (fun x => sign (l x)),
    map_zero,cardF,Module.finrank_linearMap,hy,Nat.cast_pow,Nat.cast_ofNat]
  have s := single_formula l
  rw [hy] at s
  unfold coeff
  simp only [rho_zero,pull_zero]
  rw [show sign 0 = 1 by decide]
  unfold walsh at s
  omega

def zone (l : D (MatL X Y)) :=
  univ.filter fun x => l x = 0 ∧ 2 ≤ rho x

def hits (l k : D (MatL X Y)) :=
  ((zone l).filter fun x => k x ≠ 0).card

theorem zone_card (hy : finrank F Y = 3) (l : D (MatL X Y)) :
    2 * ((zone l).card : ℤ) =
    coeff (finrank F X) 0 + coeff (finrank F X) (rho (pull l)) := by
  let z : D (MatL X Y) := 0
  have eq : rho (pull z) = 0 := (rho_zero _).mpr ((pull_zero _).mpr rfl)
  rw [← eq,← transform hy z,← transform hy l,walsh,walsh,← sum_add_distrib]
  unfold zone
  rw [← sum_boole,mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [z,LinearMap.zero_apply,heavy]
  rcases binary_scalar (l x) with h|h <;> rw [h] <;> simp only [show sign 0 = 1 by decide,show sign 1 = -1 by decide] <;> split_ifs <;> first | decide | (exfalso; simp_all)

theorem hit_card (hy : finrank F Y = 3) (l k : D (MatL X Y)) :
    4 * (hits l k : ℤ) = 2 * ((zone l).card : ℤ) -
      coeff (finrank F X) (rho (pull k)) -
      coeff (finrank F X) (rho (pull (l+k))) := by
  rw [← transform hy k,← transform hy (l+k)]
  have expand : ∀ x : MatL X Y,
      (4:ℤ) * (if (l x = 0 ∧ 2 ≤ rho x) ∧ k x ≠ 0 then 1 else 0) =
      2 * (if l x = 0 ∧ 2 ≤ rho x then 1 else 0) -
      heavy x * sign (k x) - heavy x * sign ((l+k) x) := by
    intro x
    rw [LinearMap.add_apply]
    rcases binary_scalar (l x) with h|h <;> rcases binary_scalar (k x) with g|g <;>
      rw [h,g] <;> unfold heavy <;> simp only [sign_add,show sign 0 = 1 by decide,show sign 1 = -1 by decide] <;> split_ifs <;> first | decide | (exfalso; simp_all)
  have sum := sum_congr (s₁:=univ) rfl (fun x _ => expand x)
  rw [← mul_sum,sum_boole,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_boole] at sum
  unfold hits zone
  rw [filter_filter]
  exact sum
end

-- SqProject
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

abbrev dualRank (l : D (MatL X Y)) := rho (pull l)

abbrev lineQ (v : X) := X ⧸ (F ∙ v)
def restrictAt (l : D (MatL X Y)) (v : X) : D (MatL (lineQ v) Y) :=
  l.comp (pre (F ∙ v).mkQ)

omit [FiniteDimensional F Y] in
theorem pull_res (l : D (MatL X Y)) (v : X) :
    pull (restrictAt l v) = (F ∙ v).mkQ.comp (pull l) := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F (lineQ v)).injective
  apply LinearMap.ext
  intro x
  change x (pull (restrictAt l v) y) = (x.comp (F ∙ v).mkQ) (pull l y)
  rw [pull_apply,pull_apply]
  rfl

omit [FiniteDimensional F Y] in
theorem pull_add (l k : D (MatL X Y)) : pull (l+k) = pull l + pull k := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F X).injective
  apply LinearMap.ext
  intro b
  change b (pull (l+k) y) = b (pull l y + pull k y)
  rw [map_add,pull_apply,pull_apply,pull_apply]
  rfl

theorem loss_at (l : D (MatL X Y)) {v : X} (nv : v ≠ 0) :
    dualRank (restrictAt l v) + (if v ∈ (pull l).range then 1 else 0) = dualRank l := by
  let R := (pull l).range
  have b := ((F ∙ v).mkQ.comp R.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    Submodule.ker_mkQ,← Submodule.finrank_map_subtype_eq R,Submodule.map_comap_subtype] at b
  unfold dualRank rho
  rw [pull_res,LinearMap.range_comp]
  change finrank F (R.map _) + _ = finrank F R
  by_cases m : v ∈ R
  · rw [inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr m),
      finrank_span_singleton nv] at b
    rw [ite_eq_left m]; exact b
  have z : R ⊓ F ∙ v = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨p,t⟩
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp t
    rcases binary_scalar s with h|h
    · rw [h,zero_smul]
    rw [h,one_smul] at p
    exact (m p).elim
  rw [z,finrank_bot] at b
  rw [ite_eq_right m]; exact b

theorem dual_zero (l : D (MatL X Y)) : dualRank l = 0 ↔ l = 0 :=
  (rho_zero _).trans (pull_zero _)

omit [FiniteDimensional F Y] in theorem cap (hx : finrank F X = 3) (l : D (MatL X Y)) : dualRank l ≤ 3 :=
  (pull l).range.finrank_le.trans_eq hx

theorem three_cases (hx : finrank F X = 3) {l : D (MatL X Y)} (n : l ≠ 0) :
    dualRank l = 1 ∨ dualRank l = 2 ∨ dualRank l = 3 := by
  have := cap hx l
  have := mt (dual_zero l).mp n
  omega
end

-- SqLow
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

def low (l k : D (MatL X Y)) (v : X) : Prop :=
  let a := dualRank (restrictAt k v)
  let b := dualRank (restrictAt (l+k) v)
  a = 0 ∨ b = 0 ∨ a = 2 ∧ b = 2

def rare (l k : D (MatL X Y)) : Prop := dualRank k = 1 ∧ dualRank (l+k) = 1

variable [Fintype X]
def dirs (X : Type) [AddCommGroup X] [Fintype X] := (univ : Finset X).erase 0

def lows (l k : D (MatL X Y)) := ((dirs X).filter (low l k)).card

omit [Module F X] [FiniteDimensional F X] in
theorem dir_mem {x : X} : x ∈ dirs X ↔ x ≠ 0 := by simp [dirs]

omit [FiniteDimensional F Y] in
theorem dirs_in (l : D (MatL X Y)) :
    ((dirs X).filter fun v => v ∈ (pull l).range).card + 1 = 2^dualRank l := by
  let R := (pull l).range
  have eq : ((dirs X).filter fun v => v ∈ R) =
      (univ.filter fun v => v ∈ R).erase 0 := by ext; simp [dir_mem]
  rw [eq,card_erase_add_one (mem_filter.mpr ⟨mem_univ _,R.zero_mem⟩),
    ← Fintype.card_subtype,cardF]

theorem seven (hx : finrank F X = 3) : (dirs X).card = 7 := by
  rw [dirs,card_erase_of_mem (mem_univ _),card_univ,cardF,hx]; decide

omit [FiniteDimensional F Y] in theorem lows_swap (l k : D (MatL X Y)) : lows l (l+k) = lows l k := by
  unfold lows
  congr 1
  ext v
  simp only [mem_filter,low,← add_assoc,twice,zero_add]
  tauto

theorem small_low {l k : D (MatL X Y)} (j : dualRank k = 1) (p : l+k ≠ 0) :
    lows l k ≤ if dualRank (l+k) = 1 then 2 else 1 := by
  let F₁ := (dirs X).filter fun x => x ∈ (pull k).range
  let F₂ := (dirs X).filter fun x => x ∈ (pull (l+k)).range
  have b₁ : F₁.card + 1 = 2^1 := (dirs_in k).trans (by rw [j])
  have s : (dirs X).filter (low l k) ⊆ F₁ ∪ (if dualRank (l+k) = 1 then F₂ else ∅) := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    have t₁ := loss_at k (dir_mem.mp a)
    have t₂ := loss_at (l+k) (dir_mem.mp a)
    have := mt (dual_zero _).mp p
    dsimp only [low] at b
    split_ifs at t₁ t₂ ⊢ <;> simp only [F₁,F₂,mem_union,mem_filter,a,true_and,notMem_empty,or_false] <;> first | omega | tauto
  apply (card_le_card s).trans
  apply (card_union_le _ _).trans
  have b₂ : F₂.card + 1 = 2^dualRank (l+k) := dirs_in (l+k)
  split
  · rename_i t; rw [t] at b₂; omega
  rw [card_empty]; omega

theorem two_low (hx : finrank F X = 3) {l k : D (MatL X Y)}
    (j : dualRank k = 2) (p : 2 ≤ dualRank (l+k)) : lows l k ≤ 4 := by
  let T := (dirs X).filter fun x => x ∈ (pull k).range
  have s : (dirs X).filter (low l k) ⊆ dirs X \ T := by
    intro x m
    obtain ⟨a,b⟩ := mem_filter.mp m
    have t₁ := loss_at k (dir_mem.mp a)
    have t₂ := loss_at (l+k) (dir_mem.mp a)
    dsimp only [low] at b
    refine mem_sdiff.mpr ⟨a,fun h => ?_⟩
    have := (mem_filter.mp h).2
    rw [ite_eq_left this] at t₁
    split at t₂ <;> omega
  have sz : T.card + 1 = 2^2 := (dirs_in k).trans (by rw [j])
  have y := card_le_card s
  rw [card_sdiff_of_subset (show T ⊆ dirs X from filter_subset _ _),seven hx] at y
  unfold lows; omega
end

-- SqTally
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable [Fintype X] [Fintype (MatL X Y)]

omit [Fintype X] in theorem zone_size (hx : finrank F X = 3) (hy : finrank F Y = 3)
    {l : D (MatL X Y)} (p : dualRank l = 2 ∨ dualRank l = 3) :
    (zone l).card = if dualRank l = 2 then 230 else 234 := by
  have t := zone_card hy l
  rw [hx] at t
  change 2 * ((zone l).card : ℤ) = coeff 3 0 + coeff 3 (dualRank l) at t
  rcases p with q|q <;> rw [q] at t ⊢ <;> simp only [coeff] at t <;> norm_num at t ⊢ <;> omega

omit [Fintype (MatL X Y)] [FiniteDimensional F Y] in
theorem lows_seven (l k : D (MatL X Y)) (sz : (dirs X).card = 7) :
    lows l k ≤ 7 := (card_filter_le _ _).trans_eq sz

omit [Fintype (MatL X Y)] in theorem low_bounds (hx : finrank F X = 3) {l k : D (MatL X Y)}
    (a : k ≠ 0) (b : l+k ≠ 0) :
    (dualRank k = 1 → lows l k ≤ if dualRank (l+k) = 1 then 2 else 1) ∧
    (dualRank (l+k) = 1 → lows l k ≤ if dualRank k = 1 then 2 else 1) ∧
    (dualRank k = 2 → 2 ≤ dualRank (l+k) → lows l k ≤ 4) ∧
    (dualRank (l+k) = 2 → 2 ≤ dualRank k → lows l k ≤ 4) := by
  refine ⟨fun z => small_low z b,?_,two_low hx,?_⟩
  · intro q
    have d := small_low (l:=l) q (by rw [← add_assoc,twice,zero_add]; exact a)
    rwa [lows_swap,← add_assoc,twice,zero_add] at d
  intro q m
  have d := two_low hx (l:=l) q (by rw [← add_assoc,twice,zero_add]; exact m)
  rwa [lows_swap] at d

omit [Fintype X] [Fintype (MatL X Y)] in
theorem rare_info {l k : D (MatL X Y)}
    (p : 2 ≤ dualRank l) (h : rare l k) :
    dualRank l = 2 ∧ (pull k).range ≤ (pull l).range := by
  have sub : (pull l).range ≤ (pull k).range ⊔ (pull (l+k)).range := by
    rintro _ ⟨x,rfl⟩
    have e : pull l = pull k + pull (l+k) := by
      rw [← pull_add,add_left_comm,twice,add_zero]
    rw [e,LinearMap.add_apply]
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  have m := Submodule.finrank_mono sub
  have n := Submodule.finrank_sup_add_finrank_inf_eq (pull k).range (pull (l+k)).range
  have q : finrank F (pull k).range = 1 := h.1
  have b : finrank F (pull (l+k)).range = 1 := h.2
  unfold dualRank rho at p ⊢
  exact ⟨by omega,le_sup_left.trans (Submodule.eq_of_le_of_finrank_le sub (by omega)).ge⟩

private theorem arithmetic {r j k m d : ℕ} (a : r = 2 ∨ r = 3)
    (b : j = 1 ∨ j = 2 ∨ j = 3) (c : k = 1 ∨ k = 2 ∨ k = 3)
    (h : 4*(m:ℤ) = 2*((if r = 2 then 230 else 234 : ℕ):ℤ) - coeff 3 j - coeff 3 k)
    (rare_implies : j = 1 ∧ k = 1 → r = 2) (g : d ≤ 7)
    (y : (j = 1 → d ≤ if k = 1 then 2 else 1) ∧
      (k = 1 → d ≤ if j = 1 then 2 else 1) ∧
      (j = 2 → 2 ≤ k → d ≤ 4) ∧ (k = 2 → 2 ≤ j → d ≤ 4)) :
    3*m + 4*d ≤ if r = 2 then 364 + (if j = 1 ∧ k = 1 then 16 else 0) else 372 := by
  have w (d : ℕ) (t : d = 1 ∨ d = 2 ∨ d = 3) :
      coeff 3 d = if d = 1 then -18 else if d = 2 then -2 else 6 := by
    rcases t with rfl|rfl|rfl <;> decide
  rw [w j b,w k c] at h
  rcases a with rfl | rfl <;> rcases b with rfl|rfl|rfl <;> rcases c with rfl|rfl|rfl <;> simp at h y rare_implies ⊢ <;> omega

theorem price (hx : finrank F X = 3) (hy : finrank F Y = 3)
    {l : D (MatL X Y)} (p : dualRank l = 2 ∨ dualRank l = 3) (k : D (MatL X Y)) :
    3*hits l k + 4*lows l k ≤
       if dualRank l = 2 then 364 + (if rare l k then 16 else 0) else 372 := by
  have sz := lows_seven l k (seven hx)
  have h := hit_card hy l k
  rw [zone_size hx hy p,hx] at h
  by_cases z : k = 0
  · rw [z] at h ⊢
    simp [hits]
    rw [z] at sz
    split <;> omega
  by_cases z' : l+k = 0
  · have m : hits l k = 0 := by
      rw [← (add_zero_iff _ _).mp z']
      simp [hits,zone,filter_filter]; tauto
    rw [m]; split <;> omega
  unfold rare
  have t := arithmetic p (three_cases hx z) (three_cases hx z') h
    (fun y => (rare_info (by omega) y).1) sz (low_bounds hx z z')
  split_ifs at t ⊢ <;> omega
end

-- SqSight
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable [Fintype (MatL X Y)]

def sight (l : D (MatL X Y)) (v : X) := (zone l).filter fun x => x v = 0

def viewHits (l k : D (MatL X Y)) (v : X) :=
  ((sight l v).filter fun x => k x ≠ 0).card

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem view_card (l : D (MatL X Y)) (v : X)
    [Fintype (MatL (lineQ v) Y)] (P : MatL X Y → Prop) [DecidablePred P] :
    ((sight l v).filter P).card =
      ((zone (restrictAt l v)).filter fun x => P (pre (F ∙ v).mkQ x)).card := by
  symm
  apply card_bij (fun x _ => pre (F ∙ v).mkQ x)
  · intro x hx
    obtain ⟨s,m⟩ := mem_filter.mp hx
    obtain ⟨q,d⟩ := (mem_filter.mp s).2
    have z : pre (F ∙ v).mkQ x v = 0 := by
      change x ((F ∙ v).mkQ v) = _
      have eq : (F ∙ v).mkQ v = 0 := LinearMap.mem_ker.mp (by
        rw [Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self _)
      rw [eq,map_zero]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,q,
      by rwa [pre_rho (F ∙ v).mkQ_surjective]⟩,z⟩,m⟩
  · exact fun _ _ _ _ h => pre_inj (F ∙ v).mkQ_surjective h
  intro x hx
  obtain ⟨s,m⟩ := mem_filter.mp hx
  obtain ⟨t,n⟩ := mem_filter.mp s
  obtain ⟨q,d⟩ := (mem_filter.mp t).2
  have u : F ∙ v ≤ x.ker := (Submodule.span_singleton_le_iff_mem _ _).mpr n
  let y := (F ∙ v).liftQ x u
  have e : pre (F ∙ v).mkQ y = x := (F ∙ v).liftQ_mkQ _ _
  have a : restrictAt l v y = 0 := by
    change l (pre (F ∙ v).mkQ y) = 0
    rwa [e]
  have b : 2 ≤ rho y := by rw [← pre_rho (F ∙ v).mkQ_surjective,e]; exact d
  exact ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,a,b⟩,by rwa [e]⟩,e⟩

theorem qdim (hx : finrank F X = 3) {v : X} (nv : v ≠ 0) :
    finrank F (lineQ v) = 2 := by
  have := (F ∙ v).finrank_quotient_add_finrank
  rw [finrank_span_singleton nv,hx] at this
  unfold lineQ; omega

theorem paid_cut (hx : finrank F X = 3) (hy : finrank F Y = 3)
    {l : D (MatL X Y)} (p : 2 ≤ dualRank l) (k : D (MatL X Y))
    {v : X} (nv : v ≠ 0) (u : restrictAt k v ≠ 0) (w : restrictAt (l+k) v ≠ 0) :
    (sight l v).card + 2 ≤ 2 * viewHits l k v + if low l k v then 4 else 0 := by
  obtain ⟨inst,_⟩ := binary_size (MatL (lineQ v) Y)
  have card : (sight l v).card = (zone (restrictAt l v)).card := by
    simpa using view_card l v (fun _ => True)
  have hit : viewHits l k v = hits (restrictAt l v) (restrictAt k v) :=
    view_card l v (fun x => k x ≠ 0)
  have h := zone_card hy (restrictAt l v)
  have m := hit_card hy (restrictAt l v) (restrictAt k v)
  rw [← card,qdim hx nv] at h
  rw [← hit,← card,qdim hx nv,show restrictAt l v + restrictAt k v = restrictAt (l+k) v from rfl] at m
  have cap (q : D (MatL X Y)) : dualRank (restrictAt q v) ≤ 2 :=
    (pull _).range.finrank_le.trans_eq (qdim hx nv)
  have a : dualRank (restrictAt l v) = 1 ∨ dualRank (restrictAt l v) = 2 := by
    have e := loss_at l nv
    have := cap l
    split at e <;> omega
  have := mt (dual_zero _).mp u; have := mt (dual_zero _).mp w
  have w (t : ℕ) (d : t ≤ 2) :
      coeff 2 t = if t = 0 then 42 else if t = 1 then -6 else 2 := by
    interval_cases t <;> decide
  rw [w _ (cap l)] at h
  rw [w _ (cap k),w _ (cap (l+k))] at m
  rw [show coeff 2 0 = 42 by decide] at h
  have := cap k; have := cap (l+k)

  split <;> rename_i z <;> dsimp only [low] at z <;> split_ifs at h m <;> omega
end

-- SqPay
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

theorem local_cost (rep : Formula H h a b) (le : K ≤ H)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) s)
    {n : ℕ} (price : Cost K n) :
    n + charge a K s + charge (b.comp transpose4) (rev K) s ≤ s.card := by
  let k := h.comp (Submodule.inclusion le)
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  let g := (readAt s).comp k
  let f := (readAt s).comp a
  let j := (readAt s).comp b
  let xx := (readAt s).comp (a.comp (pack K))
  let yy := (readAt s).comp (Costing.gap K b)
  have act : ∀ i : s, ∃ z, g z i ≠ 0 := fun i => (sup i).mp i.property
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
  change n + finrank F xx.range + finrank F yy.range ≤ s.card
  omega

omit [Fintype I] in
theorem charge_le (m : v ∈ orth K) (a : M →ₗ[F] (I → F)) (s : Finset I) :
    finrank F ((readAt s).comp (a.comp (imageRuling v))).range ≤ charge a K s := by
  apply Submodule.finrank_mono
  rintro _ ⟨y,rfl⟩
  let z := fun i => y i • (⟨v,m⟩ : orth K)
  have e : pack K z = imageRuling v y := by
    ext i j
    change y j * v i = v i * y j
    exact mul_comm _ _
  refine ⟨z,?_⟩
  change readAt s (a (pack K z)) = _
  rw [e]
  rfl

def live (h : H →ₗ[F] (I → F)) (x : H) := univ.filter fun i => h x i ≠ 0
def tax (h : H →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) (x : H) :=
  charge a (lineOf x.val) (live h x)

theorem point_bound (rep : Formula H h a b) (x : H) :
    4 * rk x.val + tax h a x + charge (b.comp transpose4) (rev (lineOf x.val)) (live h x)
      ≤ (live h x).card := by
  have sub : lineOf x.val ≤ H := (Submodule.span_singleton_le_iff_mem _ _).mpr x.property
  apply local_cost rep sub _ (flat _)
  intro i
  constructor
  · intro m
    exact ⟨⟨x.val,Submodule.mem_span_singleton_self _⟩,(mem_filter.mp m).2⟩
  rintro ⟨y,ny⟩
  rcases on_line y.property with z|z
  · have t : Submodule.inclusion sub y = 0 := Subtype.ext z
    simp [t] at ny
  have t : Submodule.inclusion sub y = x := Subtype.ext z
  rw [LinearMap.comp_apply,t] at ny
  exact mem_filter.mpr ⟨mem_univ _,ny⟩
end

-- SqSupport
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

theorem line_support (rep : Formula H h a b) (v : V)
    (L : Submodule F V) (gone : ∀ t ∈ L, onSet s (a (imageRuling v t))) :
    finrank F (evaluate H v).range * finrank F L ≤ s.card := by
  let W := (evaluate H v).range
  let B := finBasis F W
  let J := Fin (finrank F W)
  choose x hx using (fun i : J => (B i).property)
  have dx : LinearIndependent F (fun i : J => mv (x i).val v) := by
    have eq : (fun i : J => mv (x i).val v) = W.subtype ∘ B :=
      funext fun i => hx i
    rw [eq]
    exact B.linearIndependent.map' W.subtype (LinearMap.ker_eq_bot.mpr W.injective_subtype)
  let g : (J → L) →ₗ[F] (s → F) :=
    ∑ i : J, (Rect.pay s h a v L (x i)).comp (LinearMap.proj i)
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y p
    have t (k : Fin 4) :
        ∑ i : J, ((y i).val k) • mv (x i).val v = 0 := by
      ext j
      let D := ruling (unit j) (unit k)
      have m : (∑ w : s, g y w * b D w.val) = 0 := by rw [p]; simp
      simp only [g,LinearMap.sum_apply,Finset.sum_apply,LinearMap.comp_apply,
        LinearMap.proj_apply,sum_mul] at m
      rw [sum_comm] at m
      simp only [Rect.pay_eq rep gone,D,Rect.trace_test] at m
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        dot,LinearMap.coe_mk,AddHom.coe_mk,unit,ite_mul,one_mul,zero_mul,sum_ite_eq',
        mem_univ,ite_true] using m
    ext i k
    exact Fintype.linearIndependent_iff.mp dx _ (t k) i
  have z := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi_fintype,finrank_pi,Fintype.card_coe,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fin] at z
  exact z

theorem eval_three (rep : Formula H h a b) (n : Fintype.card I ≤ 23)
    (d : finrank F H = 8) (u : width H = 3) (w : height H = 3)
    (nv : v ∉ orth H) :
    finrank F (evaluate H v).range = 3 ∧ finrank F (Costing.slice H v) = 5 := by
  let T := Costing.slice H v
  have small : width T ≤ 2 := by have := slice_width nv; unfold T; omega
  have ht : height T ≤ 3 := (height_mono (slice_le _ _)).trans_eq w
  have r := slice_rank H v
  have m := image_bound H v
  have bound := (rectangle T).trans (Nat.mul_le_mul_left _ ht)
  have bound2 := (rectangle T).trans (Nat.mul_le_mul_right _ small)
  change _ + finrank F T = _ at r
  have t : width T = 2 := by omega
  have e : height T = 3 := by omega
  by_cases f : finrank F T = 5
  · exact ⟨by omega,f⟩
  have ht' : height (rev T) = 2 := by rwa [height,rev_rev]
  have cost := cost_rev (growth_three (rev T) ht' (by
    rw [dim_rev]
    change height T + 3 ≤ finrank F T
    omega))
  let l := slice_le H v
  let s := univ.filter fun i => ∃ z, h (Submodule.inclusion l z) i ≠ 0
  have sup : IsSupport (h.comp (Submodule.inclusion l)) s := fun _ => by simp [s]
  have := local_pays rep l sup cost
  change 4 * height T + 8 + 4 * width H + _ ≤ Fintype.card I + 4 * width T at this
  omega
end

-- SqLine
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

structure Control (a : M →ₗ[F] (I → F)) (v : V) (s : Finset I) : Prop where
  active : sᶜ.card ≤ 1
  scale : ∀ t : Finset I, 3 * finrank F ((readAt t).comp (a.comp (imageRuling v))).ker ≤ tᶜ.card

theorem controller (rep : Formula H h a b) (n : Fintype.card I ≤ 23)
    (d : finrank F H = 8) (u : width H = 3) (w : height H = 3)
    (nv : v ∉ orth H) (sup : IsSupport (h.comp (Submodule.inclusion (slice_le H v))) s) :
    Control a v s := by
  obtain ⟨r,t⟩ := eval_three rep n d u w nv
  have scale (m : Finset I) :
      3 * finrank F ((readAt m).comp (a.comp (imageRuling v))).ker ≤ mᶜ.card := by
    rw [← r]
    apply line_support rep v
    intro x k i z
    exact congrFun (LinearMap.mem_ker.mp k) ⟨i,of_not_not fun q => z (mem_compl.mpr q)⟩
  refine ⟨?_,scale⟩
  let T := Costing.slice H v
  have low : width T ≤ 2 := by have := slice_width nv; unfold T; omega
  have uid : height T ≤ 3 := (height_mono (slice_le _ _)).trans_eq w
  have e : finrank F T = 5 := t
  have base := (rectangle T).trans (Nat.mul_le_mul_left _ uid)
  have base2 := (rectangle T).trans (Nat.mul_le_mul_right _ low)
  have ht : height (rev T) = 2 := by rw [height,rev_rev]; omega
  have cost := cost_rev (growth_two (rev T) ht (by
    rw [dim_rev]
    change height T + 2 ≤ finrank F T
    omega))
  have price := local_cost rep (slice_le H v) sup cost
  change 4 * height T + 6 + charge a T s + _ ≤ s.card at price
  have lim := charge_le (in_slice_orth H v) a s
  have z := ((readAt s).comp (a.comp (imageRuling v))).finrank_range_add_finrank_ker
  rw [vdim] at z
  have := scale s
  have := card_le_univ s
  have := card_compl s
  unfold T at price
  have : height (Costing.slice H v) = 3 := (show height T = 3 by omega)
  omega

theorem charge_point (a : M →ₗ[F] (I → F)) (h : H →ₗ[F] (I → F)) (x : H)
    (m : mv x.val v = 0) :
    finrank F ((readAt (live h x)).comp (a.comp (imageRuling v))).range ≤ tax h a x := by
  apply charge_le
  apply mem_orth.mpr
  intro z hz
  rcases on_line hz with rfl|rfl
  · ext; simp [mv]
  exact m
end

-- SqSelect
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

omit [Fintype I] in
theorem pick_high (r : V →ₗ[F] (I → F)) (u : Finset I) :
    ∃ t ⊆ u, t.card = finrank F ((readAt u).comp r).range ∧
    ∀ x, (∀ i ∈ t, r x i = 0) → x ∈ ((readAt u).comp r).ker := by
  let f := (readAt u).comp r
  obtain ⟨t,_,d,g⟩ := information f.range.subtype _ (all_detect f.range.injective_subtype)
  refine ⟨t.image Subtype.val,?_,?_,?_⟩
  · intro i h
    obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact k.property
  · rw [card_image_of_injective _ Subtype.val_injective]; exact d
  intro x hx
  have e : ⟨f x,LinearMap.mem_range_self f x⟩ = (0 : f.range) := by
    apply g.1
    rw [map_zero]
    exact funext fun i => hx _ (mem_image.mpr ⟨i.val,i.property,rfl⟩)
  exact congrArg Subtype.val e

omit [Fintype I] in
theorem subset_bound (r : V →ₗ[F] (I → F)) {t : Finset I}
    (inj : Function.Surjective ((readAt t).comp r)) (w : Finset I) :
    (t ∩ w).card ≤ finrank F ((readAt w).comp r).range := by
  let g := (readAt w).comp r
  let s := t ∩ w
  let step : g.range →ₗ[F] (s → F) :=
    LinearMap.pi fun i => (LinearMap.proj (⟨i.val,(mem_inter.mp i.property).2⟩ : w)).comp g.range.subtype
  have sur : Function.Surjective step := by
    intro y
    obtain ⟨x,e⟩ := inj (fun i => if m : i.val ∈ s then y ⟨i.val,m⟩ else 0)
    refine ⟨⟨g x,LinearMap.mem_range_self _ _⟩,?_⟩
    ext i
    exact (congrFun e ⟨i.val,(mem_inter.mp i.property).1⟩).trans (dite_eq_left i.property)
  have := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_pi,Fintype.card_coe] at this
  exact this

theorem Control.select (f : Control a v s) (B : Finset I) (outside : sᶜ ⊆ B) :
    let r := a.comp (imageRuling v)
    ∃ t ⊆ s, t.card = 4 ∧ 3 * (t ∩ B).card ≤ B.card ∧
      ∀ w : Finset I, (t ∩ w).card ≤ finrank F ((readAt w).comp r).range := by
  intro r
  let U := s \ B
  let D := ((readAt U).comp r).ker
  have detect : Detects r s := by
    intro x hx
    have a := f.scale s
    have := f.active
    have z : ((readAt s).comp r).ker = ⊥ := Submodule.finrank_eq_zero.mp (by unfold r; omega)
    have m : x ∈ ((readAt s).comp r).ker :=
      LinearMap.mem_ker.mpr (funext fun i => hx _ i.property)
    rwa [z] at m
  obtain ⟨t,l,sz,g⟩ := pick_high r U
  have d : Detects (r.domRestrict D) (s ∩ B) := by
    intro x h
    apply Subtype.ext
    apply detect
    intro i m
    by_cases b : i ∈ B
    · exact h i (mem_inter.mpr ⟨m,b⟩)
    exact congrFun (LinearMap.mem_ker.mp x.property) ⟨i,mem_sdiff.mpr ⟨m,b⟩⟩
  obtain ⟨w,j,c,p⟩ := information _ _ d
  have ds : Disjoint t B := disjoint_left.mpr fun _ k => (mem_sdiff.mp (l k)).2
  have dw : Disjoint t w := ds.mono_right (j.trans inter_subset_right)
  have q : (t ∪ w).card = 4 := by
    rw [card_union_of_disjoint dw,sz,c]
    exact ((readAt U).comp r).finrank_range_add_finrank_ker.trans vdim
  refine ⟨t ∪ w,union_subset (l.trans sdiff_subset) (j.trans inter_subset_left),q,?_,?_⟩
  · have u : Uᶜ ⊆ sᶜ ∪ B := by
      intro i m
      by_cases k : i ∈ s
      · exact mem_union_right _ (of_not_not fun b => mem_compl.mp m (mem_sdiff.mpr ⟨k,b⟩))
      exact mem_union_left _ (mem_compl.mpr k)
    have eq : (t ∪ w) ∩ B = w := by
      rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp ds,empty_union,
        inter_eq_left.mpr (j.trans inter_subset_right)]
    rw [eq,c]
    have cap : 3 * finrank F D ≤ B.card := (f.scale U).trans
      (card_le_card (u.trans (union_subset outside (Subset.refl B))))
    omega
  have hit : Detects r (t ∪ w) := by
    intro x h
    let y : D := ⟨x,g _ (fun i b => h i (mem_union_left _ b))⟩
    have t : y = 0 := p.1 (by rw [map_zero]; exact funext fun i => h i (mem_union_right _ i.property))
    exact congrArg Subtype.val t
  apply subset_bound
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank _).mp hit.inj
  rw [vdim,finrank_pi,Fintype.card_coe,q]
end

-- SqBoard
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

structure Board (H : Space) (j : MatL H (MatL X Y)) (l : D (MatL X Y)) : Prop where
  left : finrank F X = 3
  right : finrank F Y = 3
  inj : Function.Injective j
  ker : j.range = l.ker
  rank : ∀ x : H, rho (j x) = rk x.val
  reads : ∀ v : X, v ≠ 0 → ∃ p : V, p ∉ orth H ∧ ∀ x : H, j x v = 0 ↔ mv x.val p = 0

theorem make_board (d : finrank F H = 8) (u : width H = 3) (w : height H = 3) :
    ∃ (j : MatL H (Weak.Board H)) (l : D (Weak.Board H)), Board H j l := by
  let X := Weak.Source H
  let Y := ↥(Out H)
  let p := (orth H).mkQ
  have l : finrank F X = 3 := by
    have e := (orth H).finrank_quotient_add_finrank
    rw [vdim] at e
    have := dims H
    unfold X Weak.Source; omega
  have r : finrank F Y = 3 := (out_dim H).trans w
  have sur := (orth H).mkQ_surjective
  have ip : Function.Injective (pre (Y:=Y) p) := pre_inj sur
  obtain ⟨b,hb⟩ := backward _ ip
  let j : MatL H (MatL X Y) := b.comp (compress H)
  have val (x : H) : pre p (j x) = compress H x := by
    have sub : orth H ≤ (compress H x).ker :=
      fun v m => LinearMap.mem_ker.mpr (Subtype.ext (mem_orth.mp m _ x.property))
    let y := (orth H).liftQ (compress H x) sub
    have t : pre p y = compress H x := (orth H).liftQ_mkQ _ _
    change pre p (b (compress H x)) = _
    rw [← t,hb]
  have inj : Function.Injective j := by
    intro x y m
    exact compress_inj H (by rw [← val,← val,m])
  have size : finrank F (MatL X Y) = 9 := by rw [Weak.dims_map,l,r]
  have pos : j.range.dualAnnihilator ≠ ⊥ := by
    intro z
    have t := Subspace.finrank_add_finrank_dualAnnihilator_eq (K:=F) (V:=MatL X Y) j.range
    rw [z,finrank_bot,LinearMap.finrank_range_of_inj inj,d,size] at t
    contradiction
  obtain ⟨(m : D (MatL X Y)),s,t⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pos
  refine ⟨j,m,l,r,inj,?_,?_,?_⟩
  · have k := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=MatL X Y) (V₂:=F) m
    have q : finrank F m.range ≠ 0 :=
      mt Submodule.finrank_eq_zero.mp (mt LinearMap.range_eq_bot.mp t)
    refine Submodule.eq_of_le_of_finrank_le (fun x a => LinearMap.mem_ker.mpr
      ((Submodule.mem_dualAnnihilator _).mp s x a)) ?_
    rw [LinearMap.finrank_range_of_inj inj,d]
    rw [size] at k
    omega
  · intro x
    rw [compress_rank,← val,pre_rho sur]
  intro v nv
  obtain ⟨z,rfl⟩ := sur v
  refine ⟨z,fun t => nv (LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact t)),?_⟩
  intro x
  have h : (j x (p z)).val = mv x.val z := congrArg Subtype.val (DFunLike.congr_fun (val x) z)
  exact ⟨fun q => h.symm.trans (congrArg Subtype.val q),fun q => Subtype.ext (h.trans q)⟩
end

-- SqCut
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}
variable {j : MatL H (MatL X Y)} {l : D (MatL X Y)}

omit [FiniteDimensional F X] [FiniteDimensional F Y] in theorem res_vanish {x : MatL X Y} {p : X} {k : D (MatL X Y)}
    (m : x p = 0) (u : restrictAt k p = 0) : k x = 0 := by
  let y := (F ∙ p).liftQ x ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
  have eq : pre (F ∙ p).mkQ y = x := (F ∙ p).liftQ_mkQ _ _
  rw [← eq]
  exact DFunLike.congr_fun u y

namespace Board

omit [FiniteDimensional F Y] in theorem unrestricted (f : Board H j l) (rep : Formula H h a b)
    (n : Fintype.card I ≤ 23) (d : finrank F H = 8) (u : width H = 3) (w : height H = 3)
    {p : X} (np : p ≠ 0) : restrictAt l p ≠ 0 := by
  obtain ⟨v,nv,eq⟩ := f.reads _ np
  have dim := (eval_three rep n d u w nv).2
  intro z
  let P : Submodule F X := F ∙ p
  let g := pre (Y:=Y) P.mkQ
  let s := slice_le H v
  have sub : g.range ≤ (j.comp (Submodule.inclusion s)).range := by
    rintro _ ⟨x,rfl⟩
    have m : g x ∈ j.range := by
      rw [f.ker]
      exact LinearMap.mem_ker.mpr (DFunLike.congr_fun z x)
    obtain ⟨y,k⟩ := m
    have h : y.val ∈ Costing.slice H v := by
      refine mem_slice.mpr ⟨y.property,(eq y).mp ?_⟩
      rw [k]
      have a : P.mkQ p = 0 := LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self _)
      change x (P.mkQ p) = 0
      rw [a,map_zero]
    exact ⟨⟨y.val,h⟩,k⟩
  have r := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (show Function.Injective g from pre_inj P.mkQ_surjective),
    Weak.dims_map,qdim f.left np,f.right] at r
  have := r.trans (LinearMap.finrank_range_le _)
  omega

theorem ranks (f : Board H j l) (rep : Formula H h a b)
    (n : Fintype.card I ≤ 23) (d : finrank F H = 8) (u : width H = 3) (w : height H = 3) :
    dualRank l = 2 ∨ dualRank l = 3 := by
  have low : 2 ≤ dualRank l := by
    by_contra! small
    have z : dualRank l = 0 := by
      by_contra ne
      obtain ⟨p,m,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (p:=(pull l).range) (fun e => ne (Submodule.finrank_eq_zero.mpr e))
      have y := loss_at l np
      rw [ite_eq_left m] at y
      exact f.unrestricted rep n d u w np ((dual_zero _).mp (by omega))
    have pos : (⊤ : Submodule F X) ≠ ⊥ := by
      intro a
      have e := finrank_top F X
      rw [a,finrank_bot,f.left] at e
      contradiction
    obtain ⟨x,_,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot pos
    have t := loss_at l nx
    exact f.unrestricted rep n d u w nx ((dual_zero _).mp (by omega))
  have := cap f.left l
  omega

end Board
end

-- SqMark
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}
variable {j : MatL H (MatL X Y)} {l : D (MatL X Y)}

def marked (h : H →ₗ[F] (I → F)) (j : MatL H (MatL X Y)) (p : X) :=
  univ.filter fun i => ∃ x : H, j x p = 0 ∧ h x i ≠ 0

structure Register (H : Space) (j : MatL H (MatL X Y)) (l : D (MatL X Y))
    (h : H →ₗ[F] (I → F)) (a : M →ₗ[F] (I → F)) (k : I → D (MatL X Y)) : Prop
    extends Board H j l where
  number : Fintype.card I ≤ 23
  dim : dualRank l = 2 ∨ dualRank l = 3
  lift : ∀ i x, k i (j x) = h x i
  local_raw : ∀ p : X, p ≠ 0 → ∃ q : V,
     (∀ x : H, j x p = 0 ↔ mv x.val q = 0) ∧ Control a q (marked h j p)

theorem Board.register (f : Board H j l) (rep : Formula H h a b)
    (n : Fintype.card I ≤ 23) (d : finrank F H = 8) (u : width H = 3) (w : height H = 3) :
    ∃ k, Register H j l h a k := by
  obtain ⟨r,e⟩ := backward j f.inj
  let k (i : I) := (LinearMap.proj i).comp (h.comp r)
  refine ⟨k,f,n,f.ranks rep n d u w,fun i x => ?_,?_⟩
  · change h (r (j x)) i = _
    rw [e]
  intro p np
  obtain ⟨q,nq,eq⟩ := f.reads _ np
  refine ⟨q,eq,controller rep n d u w nq ?_⟩
  intro i
  constructor
  · intro m
    obtain ⟨x,u,z⟩ := (mem_filter.mp m).2
    exact ⟨⟨_,mem_slice.mpr ⟨x.property,(eq x).mp u⟩⟩,z⟩
  rintro ⟨x,m⟩
  exact mem_filter.mpr ⟨mem_univ _,_,(eq _).mpr (mem_slice.mp x.property).2,m⟩

variable {k : I → D (MatL X Y)}

namespace Register

omit [FiniteDimensional F Y] in
theorem killed (f : Register H j l h a k) (i : I) (p : X)
    (hit : i ∈ marked h j p) :
    restrictAt (k i) p ≠ 0 ∧ restrictAt (l+k i) p ≠ 0 := by
  obtain ⟨x,m,n⟩ := (mem_filter.mp hit).2
  have u : l (j x) = 0 := LinearMap.mem_ker.mp (f.ker ▸ LinearMap.mem_range_self j x)
  refine ⟨fun z => n ((f.lift i x).symm.trans (res_vanish m z)),?_⟩
  intro z
  have e := res_vanish m z
  rw [LinearMap.add_apply,u,zero_add,f.lift] at e
  contradiction

theorem outside (f : Register H j l h a k) (p : X) :
    (marked h j p)ᶜ ⊆ univ.filter fun i => low l (k i) p := by
  intro i m
  by_contra e
  have u : ¬low l (k i) p := fun y => e (mem_filter.mpr ⟨mem_univ _,y⟩)
  let T := restrictAt l p
  let B := restrictAt (k i) p
  have sub : T.ker ≤ B.ker := by
    intro y hy
    let z := pre (F ∙ p).mkQ y
    have q : z ∈ j.range := f.ker.ge hy
    obtain ⟨x,a⟩ := q
    have t : j x p = 0 := by
      rw [a]
      change y ((F ∙ p).mkQ p) = 0
      rw [show (F ∙ p).mkQ p = 0 from LinearMap.mem_ker.mp (by
        rw [Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self _),map_zero]
    have s : h x i = 0 := of_not_not fun n =>
      mem_compl.mp m (mem_filter.mpr ⟨mem_univ _,x,t,n⟩)
    exact LinearMap.mem_ker.mpr (show k i z = 0 by rw [← a,f.lift,s])
  have both : B = 0 ∨ B = T := by
    by_cases b : B = 0
    · exact .inl b
    obtain ⟨x,nx⟩ := DFunLike.ne_iff.mp b
    have tx : T x = 1 := (binary_scalar _).resolve_left (fun r => nx (sub r))
    have bx : B x = 1 := (binary_scalar _).resolve_left nx
    right
    apply LinearMap.ext
    intro y
    have z : y + T y • x ∈ T.ker := by
      simp [LinearMap.mem_ker,tx,twice]
    have ok := LinearMap.mem_ker.mp (sub z)
    rw [map_add,map_smul,bx,smul_eq_mul,mul_one] at ok
    exact (add_zero_iff _ _).mp ok
  rcases both with e|e
  · exact u (.inl ((dual_zero _).mpr e))
  exact u (.inr (.inl ((dual_zero _).mpr
    (show T + B = 0 by rw [e,twice]))))

end Register
end

-- SqRead
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}
variable {j : MatL H (MatL X Y)} {l : D (MatL X Y)}
variable {k : I → D (MatL X Y)}

def high (H : Space) [Fintype H] := univ.filter (fun x : H => 2 ≤ rk x.val)
def tests [Fintype H] (j : MatL H (MatL X Y)) (p : X) :=
  (high H).filter fun x => j x p = 0

variable [Fintype H] [Fintype (MatL X Y)]
namespace Register

omit [FiniteDimensional F Y] in theorem exact_read (f : Register H j l h a k) :
    (high H).image j = zone l := by
  ext x
  constructor
  · intro m
    obtain ⟨y,q,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_univ _,LinearMap.mem_ker.mp (f.ker ▸ LinearMap.mem_range_self j y),
      by rw [f.rank]; exact (mem_filter.mp q).2⟩
  intro m
  obtain ⟨z,d⟩ := (mem_filter.mp m).2
  obtain ⟨y,rfl⟩ := (show x ∈ j.range by rw [f.ker]; exact LinearMap.mem_ker.mpr z)
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,(f.rank y) ▸ d⟩,rfl⟩

omit [FiniteDimensional F Y] in theorem test_read (f : Register H j l h a k) (p : X) :
    (tests j p).image j = sight l p := by
  rw [sight,← f.exact_read]
  ext x
  simp only [tests,mem_image,mem_filter]
  constructor
  · rintro ⟨y,⟨u,z⟩,rfl⟩
    exact ⟨⟨y,u,rfl⟩,z⟩
  rintro ⟨⟨y,m,rfl⟩,z⟩
  exact ⟨y,⟨m,z⟩,rfl⟩

omit [FiniteDimensional F Y] [Fintype ↥H] [Fintype (MatL X Y)] in theorem hit_read (f : Register H j l h a k) (i : I) (S : Finset H) :
    ((S.image j).filter fun x => k i x ≠ 0).card =
      ((S.filter fun x => h x i ≠ 0)).card := by
  symm
  apply card_bij (fun x _ => j x)
  · intro x m
    obtain ⟨u,n⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem j u,fun z => n ((f.lift i x).symm.trans z)⟩
  · exact fun _ _ _ _ e => f.inj e
  intro x m
  obtain ⟨u,n⟩ := mem_filter.mp m
  obtain ⟨y,my,rfl⟩ := mem_image.mp u
  exact ⟨y,mem_filter.mpr ⟨my,fun z => n ((f.lift i y).trans z)⟩,rfl⟩

theorem point (f : Register H j l h a k) {p : X} (nz : p ≠ 0) {i : I}
    (m : i ∈ marked h j p) :
    (tests j p).card + 2 ≤ 2*((tests j p).filter (fun x => h x i ≠ 0)).card +
      if low l (k i) p then 4 else 0 := by
  obtain ⟨a,b⟩ := f.killed i p m
  have d := paid_cut f.left f.right (l:=l) (by have := f.dim; omega) (k i) nz a b
  rw [viewHits,← f.test_read,card_image_of_injective _ f.inj,f.hit_read] at d
  exact d

omit [FiniteDimensional F Y] in theorem weight_sum (f : Register H j l h a k) :
    (∑ i, SquarePrice.hits l (k i)) = ∑ x ∈ high H, (live h x).card := by
  simp_rw [SquarePrice.hits,← f.exact_read,f.hit_read,live]
  have val {A : Type} (P : A → Prop) [DecidablePred P] (s : Finset A) :
      (s.filter P).card = ∑ x ∈ s, if P x then (1:ℕ) else 0 := by simp
  simp_rw [val]
  rw [sum_comm]

end Register
end

-- SqInfo
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}
variable {j : MatL H (MatL X Y)} {l : D (MatL X Y)}
variable {k : I → D (MatL X Y)}

theorem count_if {Z : Type} (P : Z → Prop) [DecidablePred P] (s : Finset Z) :
    (s.filter P).card = ∑ x ∈ s, if P x then (1:ℕ) else 0 := by simp

variable [Fintype H]
namespace Register

theorem expense (f : Register H j l h a k) {p : X} (np : p ≠ 0) :
    12 * ((tests j p).card + 2) ≤ 6 * (∑ x ∈ tests j p, tax h a x) +
      4 * (univ.filter fun i => low l (k i) p).card := by
  obtain ⟨inst,_⟩ := binary_size (MatL X Y)
  let B := univ.filter fun i => low l (k i) p
  obtain ⟨q,r,c⟩ := f.local_raw p np
  obtain ⟨t,sub,n,w,e⟩ := c.select B (f.outside p)
  have y : (∑ i ∈ t, if low l (k i) p then 4 else 0 : ℕ) = 4*(t ∩ B).card := by
    have u : t ∩ B = t.filter (fun i => low l (k i) p) := by
      ext; simp [B]
    rw [u,count_if,mul_sum]
    exact sum_congr rfl (fun i _ => by split <;> simp)
  have m := sum_le_sum (s:=t) (fun i hi => f.point np (sub hi))
  rw [sum_const,smul_eq_mul,n,sum_add_distrib,← mul_sum,y] at m
  have b (x) (hx : x ∈ tests j p) :
      (∑ i ∈ t, if h x i ≠ 0 then 1 else 0 : ℕ) ≤ tax h a x := by
    have z : t ∩ live h x = t.filter (fun i => h x i ≠ 0) := by ext; simp [live]
    rw [← count_if,← z]
    exact (e _).trans (charge_point a h x ((r x).mp (mem_filter.mp hx).2))
  have d := sum_le_sum b
  rw [sum_comm] at d
  simp_rw [← count_if] at d
  change 12 * _ ≤ _ + 4 * B.card
  omega

omit [FiniteDimensional F Y] in theorem unique (f : Register H j l h a k) (x : H) (m : x ∈ high H)
    [Fintype X] : ((dirs X).filter fun v => j x v = 0).card + rk x.val = 3 := by
  let K := (j x).ker
  have eq : ((dirs X).filter fun v => j x v = 0) =
      (univ.filter fun v => v ∈ K).erase 0 := by
    ext v; simp [K,dir_mem]
  have count : ((dirs X).filter fun v => j x v = 0).card + 1 = 2^finrank F K := by
    rw [eq,card_erase_add_one (mem_filter.mpr ⟨mem_univ _,K.zero_mem⟩),
      ← Fintype.card_subtype,cardF]
  have r : rho (j x) + finrank F K = 3 :=
    (j x).finrank_range_add_finrank_ker.trans f.left
  have := (mem_filter.mp m).2
  rw [f.rank] at r
  rcases (show finrank F K = 0 ∨ finrank F K = 1 by omega) with z|z <;>
    rw [z] at count <;> omega

end Register
end

-- SqRare
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}
variable {j : MatL H (MatL X Y)} {l : D (MatL X Y)}
variable {k : I → D (MatL X Y)}

variable [Fintype X]
namespace Register

theorem active_cap (f : Register H j l h a k) (d : dualRank l = 2) :
    (univ.filter fun i => rare l (k i)).card ≤ 3 := by
  let U := univ.filter fun i => rare l (k i)
  let A := (dirs X).filter fun v => v ∈ (pull l).range
  have bound : A.card ≤ 3 := by
    have z := dirs_in l
    rw [d] at z
    unfold A; omega
  have exists_v (i) (m : i ∈ U) : ∃ p ∈ A, i ∈ (marked h j p)ᶜ := by
    have r := (mem_filter.mp m).2
    have t := (rare_info d.ge r).2
    obtain ⟨p,z,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p:=(pull (k i)).range) (fun u => by
        have eq : dualRank (k i) = 0 := Submodule.finrank_eq_zero.mpr u
        exact Nat.zero_ne_one (eq.symm.trans r.1))
    have y := loss_at (k i) n
    rw [ite_eq_left z,r.1] at y
    exact ⟨p,mem_filter.mpr ⟨dir_mem.mpr n,t z⟩,mem_compl.mpr (fun u =>
      (f.killed i p u).1 ((dual_zero _).mp (by omega)))⟩
  choose g w u using exists_v
  apply le_trans _ bound
  refine card_le_card_of_injOn (fun i => if q : i ∈ U then g i q else 0) ?_ ?_
  · intro i m
    change i ∈ U at m
    simp only [dite_eq_left m]
    exact w _ _
  intro i mi i' mi' e
  change i ∈ U at mi
  change i' ∈ U at mi'
  simp only [dite_eq_left mi,dite_eq_left mi'] at e
  obtain ⟨q,z,a⟩ := f.local_raw (g i mi) (dir_mem.mp (mem_filter.mp (w i mi)).1)
  exact card_le_one.mp a.active _ (u i mi) _ (e.symm ▸ u i' mi')

variable [Fintype H] [Fintype (MatL X Y)]

theorem upper (f : Register H j l h a k) :
    3 * (∑ x ∈ high H, (live h x).card) + 4 * (∑ i, lows l (k i)) <
      36*(high H).card + 168 := by
  have c : (high H).card = (zone l).card :=
    (card_image_of_injective _ f.inj).symm.trans (congrArg card f.exact_read)
  rw [← f.weight_sum,c,zone_size f.left f.right f.dim]
  have lim := sum_le_sum (s:=univ) (fun i _ => price f.left f.right f.dim (k i))
  rw [sum_add_distrib,← mul_sum,← mul_sum] at lim
  have n := f.number
  by_cases d : dualRank l = 2
  · have u := f.active_cap d
    have e : (∑ i, if rare l (k i) then 16 else 0 : ℕ) =
        16 * (univ.filter fun i => rare l (k i)).card := by
      rw [count_if,mul_sum]
      apply sum_congr rfl
      intro i _
      split <;> simp
    simp only [d,ite_true,sum_add_distrib,sum_const,smul_eq_mul,card_univ,e] at lim ⊢
    omega
  simp only [d,ite_false,sum_const,smul_eq_mul,card_univ] at lim ⊢
  omega

end Register
end

-- SqTotal
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}
variable {j : MatL H (MatL X Y)} {l : D (MatL X Y)}
variable {k : I → D (MatL X Y)}

variable [Fintype X] [Fintype H]
namespace Register

omit [FiniteDimensional F Y] in
theorem tally (f : Register H j l h a k) :
    (∑ p ∈ dirs X, (tests j p).card) + (∑ x ∈ high H, rk x.val) =
      3*(high H).card := by
  have s := sum_congr (s₁:=high H) rfl (fun x m => f.unique x m)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm _ 3] at s
  simp_rw [tests,count_if]
  simp_rw [count_if] at s
  rw [sum_comm]
  exact s

omit [FiniteDimensional F Y] in
theorem once (f : Register H j l h a k) :
    (∑ p ∈ dirs X, ∑ x ∈ tests j p, tax h a x) ≤ ∑ x ∈ high H, tax h a x := by
  simp_rw [tests,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x m
  rw [← sum_filter,sum_const,smul_eq_mul]
  have d := f.unique x m
  have := (mem_filter.mp m).2
  apply le_trans (Nat.mul_le_mul_right _ (show ((dirs X).filter fun v => j x v = 0).card ≤ 1 by omega))
  rw [one_mul]

theorem lower (f : Register H j l h a k) :
    36 * (high H).card + 168 ≤ 12 * (∑ x ∈ high H, rk x.val) +
      6 * (∑ x ∈ high H, tax h a x) + 4 * (∑ i, lows l (k i)) := by
  have total := sum_le_sum (s:=dirs X) (fun p m => f.expense (dir_mem.mp m))
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_add_distrib,
    sum_const,smul_eq_mul,seven f.left] at total
  have z : (∑ p ∈ dirs X, (univ.filter fun i => low l (k i) p).card) =
      ∑ i, lows l (k i) := by
    simp_rw [lows,count_if]
    rw [sum_comm]
  rw [z] at total
  have := f.tally
  have := f.once
  omega

end Register

omit [Fintype X] in
theorem need (rep : Formula H h a b) (n : Fintype.card I ≤ 23)
    (d : finrank F H = 8) (u : width H = 3) (w : height H = 3) :
    (∑ x ∈ high H, (live h x).card) <
      4 * (∑ x ∈ high H, rk x.val) + 2 * (∑ x ∈ high H, tax h a x) := by
  obtain ⟨j,l,f⟩ := make_board d u w
  obtain ⟨k,r⟩ := f.register rep n d u w
  obtain ⟨x,_⟩ := binary_size (Weak.Source H)
  obtain ⟨y,_⟩ := binary_size (Weak.Board H)
  have := r.lower
  have := r.upper
  omega
end

-- SqCost
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

theorem reverse_need [Fintype H] [Fintype (rev H)]
    (rep : Formula H h a b) (n : Fintype.card I ≤ 23)
    (d : finrank F H = 8) (u : width H = 3) (w : height H = 3) :
    (∑ x ∈ high H, (live h x).card) <
      4 * (∑ x ∈ high H, rk x.val) + 2 * (∑ x ∈ high H,
        charge (b.comp transpose4) (rev (lineOf x.val)) (live h x)) := by
  have eq := need (opposite rep) n ((dim_rev H).trans d) w (by rwa [height,rev_rev])
  let t := (turn H).symm.toEquiv
  let g := h.comp (turn H).toLinearMap
  have ranks (x : H) : rk (t x).val = rk x.val := by
    change rk (transpose4 x.val) = _
    rw [rk,← rev_line]
    exact height_line _
  have z (x : H) : x ∈ high H ↔ t x ∈ high (rev H) := by simp [high,ranks]
  have left : (∑ x ∈ high H, (live h x).card) =
      ∑ x ∈ high (rev H), (live g x).card := sum_equiv t z (fun _ _ => rfl)
  have mid : (∑ x ∈ high H, rk x.val) =
      ∑ x ∈ high (rev H), rk x.val := sum_equiv t z (fun x _ => (ranks x).symm)
  have right : (∑ x ∈ high H, charge (b.comp transpose4) (rev (lineOf x.val)) (live h x)) =
      ∑ x ∈ high (rev H), tax g (b.comp transpose4) x := by
    apply sum_equiv t z
    intro x _
    rw [rev_line]; rfl
  rw [left,mid,right]
  exact eq

theorem square24 (H : Space) (d : finrank F H = 8) (u : width H = 3) (w : height H = 3) :
    Cost H 24 := by
  intro I inst h a b rep
  by_contra! m
  obtain ⟨x,_⟩ := binary_size H
  obtain ⟨y,_⟩ := binary_size (rev H)
  have n : Fintype.card I ≤ 23 := Nat.le_of_lt_succ m
  have left := need rep n d u w
  have right := reverse_need rep n d u w
  have bound := sum_le_sum (s:=high H) (fun x _ => point_bound rep x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at bound
  omega
end

end Audit43.Binary.Eight.Early.SquarePrice
end

-- FourBinary
/-! A full-width eight-space has a surjective binary evaluation. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.FourGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset SquareGrowth Rect.Formal

private theorem small {J L : Space} (le : L ≤ J) (v : V) :
    (evaluate L v).range ≤ (evaluate J v).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨_,le x.property⟩,rfl⟩

private theorem active_eval {J : Space} {u : V} (d : 0 < finrank F (evaluate J u).range) :
    u ∉ orth J := by
  intro z
  have sub : J ≤ slice J u := fun x hx => mem_slice.mpr ⟨hx,mem_orth.mp z x hx⟩
  have := Submodule.finrank_mono sub
  have := slice_rank J u
  omega

private theorem step3 {L : Space} (d : finrank F L = 5) (w : width L ≤ 2) :
    ∃ u, 3 ≤ finrank F (evaluate L u).range := by
  by_contra! bad
  have h := eval_rigid L 0 2 w (fun u => by have := bad u; omega) (by omega) (by decide)
  have := (rectangle L).trans (Nat.mul_le_mul w h)
  omega

private theorem next3 {L : Space} {u : V} (w : width L ≤ 2) (d : finrank F L = 5)
    (hi : 3 ≤ finrank F (evaluate L u).range)
    (lo : finrank F (evaluate L u).range ≤ 3) :
    ∃ v, v ∉ orth (slice L u) ∧ 3 ≤ finrank F (evaluate L v).range := by
  let K := slice L u
  have sz : finrank F K = 2 := by unfold K; have := slice_rank L u; omega
  have wk : width K < width L := slice_width (active_eval (by omega : 0 < finrank F (evaluate L u).range))
  obtain ⟨v,hv⟩ := active (H:=K) (by omega)
  have cap := rectangle (slice K v)
  have cv := slice_width hv
  rw [show width (slice K v) = 0 by omega,zero_mul] at cap
  have rv : 2 ≤ finrank F (evaluate K v).range := by have := slice_rank K v; omega
  have hu : u ∈ orth K := in_slice_orth L u
  have huv : u+v ∉ orth K := fun e => hv (((orth K).add_mem_iff_right hu).mp e)
  by_cases a : 3 ≤ finrank F (evaluate L v).range
  · exact ⟨v,hv,a⟩
  refine ⟨u+v,huv,?_⟩
  by_contra! b
  have sub : (evaluate K v).range ≤ (evaluate L (u+v)).range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,slice_le L u x.property⟩,?_⟩
    rw [map_add,LinearMap.add_apply]
    exact (congrArg (· + evaluate K v x) (mem_slice.mp x.property).2).trans (zero_add _)
  have common := (Submodule.eq_of_le_of_finrank_le (small (slice_le L u) v)
    (show finrank F (evaluate L v).range ≤ finrank F (evaluate K v).range by omega)).ge.trans sub
  have same : (evaluate L u).range ≤ (evaluate L (u+v)).range := by
    rintro _ ⟨x,rfl⟩
    have both : evaluate L u x + evaluate L v x ∈ (evaluate L (u+v)).range :=
      ⟨x,by rw [map_add,LinearMap.add_apply]⟩
    exact ((evaluate L (u+v)).range.add_mem_iff_left (common ⟨x,rfl⟩)).mp both
  have := Submodule.finrank_mono same
  omega

theorem onto_column (J : Space) (w : width J = 3) (h : height J = 4)
    (d : finrank F J = 8) : ∃ f, finrank F (slice J f) = 4 := by
  by_contra! fail
  have cap (u : V) : finrank F (evaluate J u).range ≤ 3 := by
    have := image_bound J u
    have := slice_rank J u
    have := fail u
    omega
  obtain ⟨f,hf⟩ : ∃ f, 3 ≤ finrank F (evaluate J f).range := by
    by_contra! bad
    have := eval_rigid J 1 2 w.le (fun v => by have := bad v; omega) (by omega) (by decide)
    omega
  let U := (evaluate J f).range
  let L := slice J f
  have dl : finrank F L = 5 := by unfold L; have := cap f; have := slice_rank J f; omega
  have af := active_eval (by omega : 0 < finrank F (evaluate J f).range)
  have wl : width L < width J := slice_width af
  have bound (v : V) : finrank F (evaluate L v).range ≤ 3 :=
    (Submodule.finrank_mono (small (slice_le J f) v)).trans (cap v)
  have common (v : V) (high : 3 ≤ finrank F (evaluate L v).range) :
      (evaluate J v).range ≤ U := by
    let T := (evaluate J (f+v)).range
    have b : (evaluate L v).range ≤ T := by
      rintro _ ⟨x,rfl⟩
      refine ⟨⟨_,slice_le J f x.property⟩,?_⟩
      rw [map_add,LinearMap.add_apply]
      exact (congrArg (· + evaluate L v x) (mem_slice.mp x.property).2).trans (zero_add _)
    have eq := Submodule.eq_of_le_of_finrank_le (small (slice_le J f) v)
      ((cap v).trans high)
    have sub : (evaluate J v).range ≤ T := eq.ge.trans b
    have su : U ≤ T := by
      rintro _ ⟨x,rfl⟩
      have both : evaluate J f x + evaluate J v x ∈ T :=
        ⟨x,by rw [map_add,LinearMap.add_apply]⟩
      exact (T.add_mem_iff_left (sub ⟨x,rfl⟩)).mp both
    exact sub.trans (Submodule.eq_of_le_of_finrank_le su ((cap _).trans hf)).ge
  obtain ⟨u,hu⟩ := step3 dl (by omega)
  let K := slice L u
  obtain ⟨v,hv,hv'⟩ := next3 (by omega) dl hu (bound u)
  have au := active_eval (by omega : 0 < finrank F (evaluate L u).range)
  have wk : width K < width L := slice_width au
  have hk : 0 < width K := lt_of_le_of_lt (Nat.zero_le _) (slice_width hv)
  have := dims K
  have := dims L
  have := dims J
  have boundK : finrank F (⊤ : Submodule F V) ≤ finrank F (orth K) + 1 := by rw [finrank_top,vdim]; omega
  have boundL : finrank F (orth K) ≤ finrank F (orth L) + 1 := by omega
  have boundJ : finrank F (orth L) ≤ finrank F (orth J) + 1 := by omega
  have ht : height J ≤ finrank F U := by
    apply height_le
    intro x hx y
    apply extend_line (le_top : orth K ≤ ⊤) boundK
      (Submodule.mem_top : v ∈ (⊤ : Submodule F V)) hv _
      (common v hv' ⟨⟨x,hx⟩,rfl⟩) _ Submodule.mem_top
    exact extend_line (orth_anti (slice_le L u)) boundL
      (in_slice_orth L u) au
      (extend_line (orth_anti (slice_le J f)) boundJ
        (in_slice_orth J f) af (fun z hz => by rw [mem_orth.mp hz x hx];exact U.zero_mem)
        ⟨⟨x,hx⟩,rfl⟩)
      (common u hu ⟨⟨x,hx⟩,rfl⟩)
  exact (by omega : ¬ height J ≤ 3) (ht.trans (cap f))

end Audit43.Binary.Eight.Early.FourGrowth
end

-- FourReady
/-! A binary pair with projection ranks four and two stays free after scalar extension. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.FourGrowth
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
    (dg : finrank F (slice (slice (rev H) f) g) ≤ 2) :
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
    (dg : finrank F (slice (slice (rev H) f) g) ≤ 2) :
    ∃ π : SquareGrowth.D R H →ₗ[R] (Fin 2 → R),
      Function.Surjective ((π.comp (row R rep g)).domRestrict (row R rep f).ker) := by
  let J := slice (rev H) f
  let U := (evaluate J g).range
  have big : 2 ≤ finrank F U := by
    have t := slice_rank (slice (rev H) f) g
    unfold U J
    omega
  obtain ⟨q,y,hy⟩ := picks (R := U.subtype) U.injective_subtype big
  let π : SquareGrowth.D R H →ₗ[R] (Fin 2 → R) :=
    LinearMap.pi fun i => (LinearMap.proj (q i)).comp (SquareGrowth.D R H).subtype
  refine ⟨π,?_⟩
  refine single_surjective (K := R) (J := Fin 2) (E := ↥(row R rep f).ker) ((π.comp (row R rep g)).domRestrict (row R rep f).ker) ?_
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

theorem wide_ready (rep : Formula H h a b) (d : finrank F H = 8)
    (ht : height H = 3) (wh : width H = 4) :
    ∃ (p : Frame H) (π : SquareGrowth.D R H →ₗ[R] (Fin 2 → R)),
      Function.Surjective ((row R rep p.f).prod (π.comp (row R rep p.g))) := by
  obtain ⟨f,df⟩ := onto_column (rev H) ht (by rw [height,rev_rev,wh]) ((dim_rev H).trans d)
  let L := slice (rev H) f
  have wf : width L ≤ 2 := by
    have := active_cut (rev H) f (by rw [df,dim_rev,d];decide)
    change width (rev H) = 3 at ht
    unfold L
    omega
  obtain ⟨g,dg⟩ : ∃ g, finrank F (slice L g) ≤ 2 := by
    by_contra! no
    have dl : finrank F L = 4 := df
    have low (g : V) : finrank F (evaluate L g).range ≤ 1 := by
      have := slice_rank L g
      have := no g
      omega
    have h := eval_rigid L 0 1 wf low (by omega) (by decide)
    have := (rectangle L).trans (Nat.mul_le_mul wf h)
    omega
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

end Audit43.Binary.Eight.Early.FourGrowth
end

-- FourGain
/-! Eight visible outputs and five more hidden products. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.FourGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem output_count {L : Submodule R (I → R)} {T : Submodule R (Fin 4 → R)}
    (A B : L →ₗ[R] T) (π : T →ₗ[R] (Fin 2 → R))
    (C : Fin 4 → I → R) (Q : (I → R) →ₗ[R] Out16 R)
    (ev : ∀ y : L, ∀ k l, readRow R l (Q (C k * y.val)) =
      if l = k then (B y).val else 0)
    (li : ∀ x : L, x ≠ 0 → LinearIndependent R (fun i => C i * x.val))
    (d : finrank R L = 8) (sz : finrank R T = 4)
    (sur : Function.Surjective (A.prod (π.comp B)))
    (Z : Submodule R (I → R))
    (all : ∀ x : L, A x = 0 → ∀ i, C i * x.val ∈ Z) :
    13 ≤ finrank R Z := by
  have pos : 2 ≤ finrank R (A.prod (π.comp B)).ker := by
    have eq := (A.prod (π.comp B)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,sz,finrank_pi,
      Fintype.card_fin,d] at eq
    omega
  obtain ⟨U,hU⟩ := π.exists_extend
  let P : (I → R) →ₗ[R] (Fin 4 × Fin 2 → R) :=
    LinearMap.pi fun i => (LinearMap.proj i.2).comp
      (U.comp ((readRow R i.1).comp Q))
  have val (y : L) (k l : Fin 4) (j : Fin 2) :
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
  have low := WideGrowth.hidden_gain C _ li _ inc 1 pos
  have count := room_for_output P Z full
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at count
  omega

theorem pure_gain (rep : Formula H h a b) (p : Frame H) {v w : R} (ok : Bits v w)
    (d : finrank F H = 8) (wh : width H = 4)
    (π : SquareGrowth.D R H →ₗ[R] (Fin 2 → R))
    (sur : Function.Surjective ((U rep p v w).prod (π.comp (U rep p (v^2) (w^2)))))
    {u : I → R} {α β γ : R} (cv : Cover (Y b p v w) u)
    (pu : u = pivot (Y b p v w) α β γ) :
    13 ≤ finrank R (normalPure (SquareGrowth.start (X:=↥(U rep p v w).ker) u (vec rep p v w)) (Y b p v w) u) := by
  apply le_trans _ (Submodule.finrank_map_le (times u) _)
  apply output_count (U rep p v w) (U rep p (v^2) (w^2)) π (Y b p (v^2) (w^2))
    (proj16 a) (fun y k l => read_mix rep p _ _ y k l) (sees rep p ok.square)
    ((frame_size rep p).trans d) (WideGrowth.width_dim wh) sur
  intro x hx k
  rw [← y_square]
  have chk := pure_mem (X:=↥(U rep p v w).ker) (vec rep p v w) cv pu ⟨x,LinearMap.mem_ker.mpr hx⟩ k
  exact chk

end Audit43.Binary.Eight.Early.FourGrowth
end

noncomputable section
namespace Audit43.Growth
open Module

-- GrowthFourEdge
/-! If five pure dimensions appear after only four first dimensions, every
generator has first rank at most two unless there is a common fixed vector. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W : Submodule K E} {a b c : E →ₗ[K] E}

structure FourRisk (V : Submodule K E) (a b c : E →ₗ[K] E) : Prop where
  ab : Commute a b
  ac : Commute a c
  bc : Commute b c
  d : finrank K V = 4
  dw : finrank K (step V a b c) ≤ 8
  dp : 13 ≤ finrank K (pure V a b c)
  no : ∀ x ∈ V, a x ∈ V → b x ∈ V → c x ∈ V → x = 0

omit [FiniteDimensional K E] in
theorem FourRisk.flip (h : FourRisk V a b c) : FourRisk V b a c := by
  have s : step V a b c = step V b a c := by unfold step; rw [sup_right_comm V]
  have p : pure V a b c = pure V b a c := by
    rw [pure,pure,s,sup_right_comm (step V b a c)]
  exact ⟨h.ab.symm,h.bc,h.ac,h.d,s ▸ h.dw,p ▸ h.dp,fun x u m n => h.no x u n m⟩

omit [FiniteDimensional K E] in
theorem FourRisk.switch (h : FourRisk V a b c) : FourRisk V a c b := by
  have s : step V a b c = step V a c b := sup_right_comm _ _ _
  have p : pure V a b c = pure V a c b := by rw [pure,pure,s]; exact sup_right_comm _ _ _
  exact ⟨h.ac,h.ab,h.bc.symm,h.d,s ▸ h.dw,p ▸ h.dp,fun x u m n k => h.no x u m k n⟩

private theorem four_ordered (h : FourRisk V a b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (cb : finrank K (V₁ ⊔ V.map c : Submodule K E) ≤ finrank K V₂) :
    finrank K V₁ ≤ 6 := by
  have ab := h.ab
  have ac := h.ac
  have bc := h.bc
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bW : V.map b ≤ W := by
    apply le_trans _ inc''
    rw [bv]; exact le_sup_right
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  have decr : finrank K W + finrank K V₁ ≤ finrank K V₂ + finrank K V₂ := by
    have z := Submodule.finrank_sup_add_finrank_inf_eq V₂ (V₁ ⊔ V.map c)
    rw [← sup_assoc,sup_eq_left.mpr inc',← cv] at z
    have l := Submodule.finrank_mono
      (le_inf inc' (le_sup_left (b:=V.map c)))
    omega
  have s : V₁.map b ≤ W ⊔ W.map a := by
    rw [av,Submodule.map_sup]
    exact sup_le (bW.trans le_sup_left) ((commute_map ab bW).trans le_sup_right)
  have t : V₂.map c ≤ W ⊔ W.map a ⊔ W.map b := by
    rw [bv,av,Submodule.map_sup,Submodule.map_sup]
    exact sup_le ((sup_le (cW.trans le_sup_left) ((commute_map ac cW).trans le_sup_right)).trans
      le_sup_left) ((commute_map bc cW).trans le_sup_right)
  have m := bound i aW
  have n := bound (inc'.trans inc'') s
  have o := bound inc'' t
  have r := Submodule.finrank_mono (sup_le_sup
    (sup_le_sup (sup_le_sup (le_refl W) (Submodule.map_mono (f:=a) aW))
      (Submodule.map_mono (f:=b) bW)) (Submodule.map_mono (f:=c) cW))

  have d := h.d
  have dw := h.dw
  have dp := h.dp
  have ew : step V a b c = W := by rw [cv,bv,av,step]
  rw [ew] at dw
  rw [pure,ew] at dp
  by_contra! high
  have ta := tight i aW (by omega)
  have z : (V ⊓ V.comap a : Submodule K E) = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    exact h.no x hx.1 hx.2 (ta.le ((hits_first ab av i bW).1 ⟨x,hx,rfl⟩))
      (ta.le ((hits_first ac av i cW).1 ⟨x,hx,rfl⟩))
  have u := increment V V a
  rw [← av,z,finrank_bot] at u
  omega

theorem FourRisk.bound6 (h : FourRisk V a b c) : finrank K (V ⊔ V.map a : Submodule K E) ≤ 6 := by
  rcases le_total (finrank K (V ⊔ V.map a ⊔ V.map c : Submodule K E))
    (finrank K (V ⊔ V.map a ⊔ V.map b : Submodule K E)) with e|e
  · exact four_ordered h rfl rfl rfl e
  exact four_ordered h.switch rfl rfl rfl e
end

-- GrowthFourPair
/-! A pair of square increments cannot contribute four dimensions under the
hypothesis that the common kernel vanishes. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W : Submodule K E} {a b c : E →ₗ[K] E}

omit [FiniteDimensional K E] in
private theorem fourShear (V : Submodule K E) (a b : E →ₗ[K] E) :
    V.map (a+b) ⊔ V.map b = V.map a ⊔ V.map b := by
  apply le_antisymm
  · refine sup_le ?_ le_sup_right
    rintro _ ⟨x,m,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,m,rfl⟩,_,⟨x,m,rfl⟩,rfl⟩
  refine sup_le ?_ le_sup_right
  rintro _ ⟨x,m,rfl⟩
  exact Submodule.mem_sup.mpr ⟨_,⟨x,m,rfl⟩,_,⟨-x,V.neg_mem m,rfl⟩,
    by rw [LinearMap.add_apply,map_neg,add_neg_cancel_right]⟩

variable [CharP K 2]

omit [FiniteDimensional K E] in
private theorem fourShear_invariant (V : Submodule K E) (ab : Commute a b) (c : E →ₗ[K] E) :
    step V (a+b) b c = step V a b c ∧ pure V (a+b) b c = pure V a b c := by
  have s : step V (a+b) b c = step V a b c := by
    rw [step,step,sup_assoc V,fourShear,← sup_assoc V]
  refine ⟨s,?_⟩
  have sq : (a+b).comp (a+b) = a.comp a + b.comp b := by
    ext x
    have two (y : E) : y+y = 0 := by
      rw [← two_smul K,show (2:K) = 0 by exact CharP.cast_eq_zero K 2,zero_smul]
    simp only [LinearMap.comp_apply,LinearMap.add_apply,map_add,swap ab]
    rw [← add_assoc,add_assoc (a (a x)),two,add_zero]
  rw [pure,pure,s,← sq_image,← sq_image V b,← sq_image V a,sq,
    sup_assoc (step V a b c),fourShear,← sup_assoc (step V a b c)]

theorem FourRisk.sum_bound (h : FourRisk V a b c) :
    2 ≤ finrank K (V ⊓ V.comap (a+b) : Submodule K E) := by
  obtain ⟨s,t⟩ := fourShear_invariant V h.ab c
  have add : FourRisk V (a+b) b c := by
    refine ⟨h.ab.add_left (Commute.refl b),h.ac.add_left h.bc,h.bc,h.d,
      s.symm ▸ h.dw,t.symm ▸ h.dp,?_⟩
    intro x m u v w
    exact h.no x m ((V.add_mem_iff_left v).mp u) v w
  have k := add.bound6
  have := increment V V (a+b)
  rw [h.d] at this
  omega

omit [FiniteDimensional K E] in
private theorem add_cell (h : FourRisk V a b c) :
    V ⊓ V.comap (a+b) ≤ V ⊓
      (step V a b c ⊔ (V.map b).map b : Submodule K E).comap (a.comp a) := by
  rintro x ⟨hx,y⟩
  refine ⟨hx,Submodule.mem_comap.mpr ?_⟩
  obtain ⟨ma,mb,_⟩ := step_maps V a b c
  have m : (a+b) ((a+b) x) ∈ step V a b c :=
    Submodule.add_mem _ (ma ⟨_,y,rfl⟩) (mb ⟨_,y,rfl⟩)
  simp only [LinearMap.add_apply,map_add,swap h.ab] at m
  have two : b (a x)+b (a x) = 0 := by
    rw [← two_smul K,show (2:K) = 0 by exact CharP.cast_eq_zero K 2,zero_smul]
  rw [← add_assoc,add_assoc (a (a x)),two,add_zero] at m
  exact Submodule.mem_sup.mpr ⟨_,m,_,⟨_,⟨-x,V.neg_mem hx,rfl⟩,rfl⟩,
    by rw [map_neg,map_neg,add_neg_cancel_right]; rfl⟩

private theorem full_pair (h : FourRisk V a b c)
    (high : finrank K (step V a b c) + 4 ≤
      finrank K (step V a b c ⊔ (V.map a).map a ⊔ (V.map b).map b : Submodule K E)) :
    V ⊓ V.comap (a+b) ≤ V.comap a := by
  obtain ⟨sa,sb,_⟩ := step_maps V a b c
  have ba := h.bound6
  have bb := h.flip.bound6
  have pa := square_bound (sa.trans (le_sup_left (b:=(V.map b).map b)))
  have pb := square_bound sb
  rw [sup_right_comm] at high
  have da := increment V V a
  have d := h.d
  have eq : V ⊓ (step V a b c ⊔ (V.map b).map b : Submodule K E).comap (a.comp a) =
      V ⊓ V.comap a := by
    apply tight inf_le_left (square_le (sa.trans le_sup_left) le_rfl)
    rw [sq_image]
    omega
  exact (add_cell h).trans (eq.le.trans inf_le_right)

theorem FourRisk.pair_bound (h : FourRisk V a b c) :
    finrank K (step V a b c ⊔ (V.map a).map a ⊔ (V.map b).map b : Submodule K E) ≤
    finrank K (step V a b c) + 3 := by
  by_contra! bad
  have aa := full_pair h (by omega)
  let U := (V ⊓ V.comap (a+b) : Submodule K E)
  let L := (V ⊓ V.comap (a+c) : Submodule K E)
  have eq : U ⊓ L = ⊥ := by
    apply le_bot_iff.mp
    intro x hx
    have ma : a x ∈ V := aa hx.1
    exact h.no x hx.1.1 ma ((V.add_mem_iff_right ma).mp hx.1.2)
      ((V.add_mem_iff_right ma).mp hx.2.2)
  have top : U ⊔ L = V := by
    have du : 2 ≤ finrank K U := h.sum_bound
    have dl : 2 ≤ finrank K L := h.switch.sum_bound
    have d := Submodule.finrank_sup_add_finrank_inf_eq U L
    rw [eq,finrank_bot] at d
    exact Submodule.eq_of_le_of_finrank_le (sup_le inf_le_left inf_le_left) (by rw [h.d]; omega)
  let W := step V a b c
  obtain ⟨sa,sb,sc⟩ := step_maps V a b c
  have incl : (V.map a).map a ≤ W ⊔ (V.map c).map c := by
    rw [← sq_image]
    suffices sub : U ⊔ L ≤ (W ⊔ (V.map c).map c : Submodule K E).comap (a.comp a) by
      rw [top] at sub
      exact Submodule.map_le_iff_le_comap.mpr sub
    refine sup_le ?_ ?_
    · exact Submodule.map_le_iff_le_comap.mp (square_le (sa.trans le_sup_left)
        (le_inf inf_le_left aa))
    have q := (add_cell h.switch).trans inf_le_right
    rw [show step V a c b = W from sup_right_comm _ _ _] at q
    exact q
  have high := h.dp
  rw [pure,sup_right_comm,sup_right_comm (step V a b c),sup_eq_left.mpr incl] at high
  unfold W at high
  have pc := square_bound sc
  have pb := square_bound (sb.trans (le_sup_left (b:=(V.map c).map c)))
  have := h.switch.flip.bound6
  have := h.flip.bound6
  have := h.d
  have := h.dw
  omega

private theorem one_square (h : FourRisk V a b c) :
    finrank K (step V a b c ⊔ (V.map a).map a : Submodule K E) ≤
      finrank K (step V a b c) + 1 := by
  let W := step V a b c ⊔ (V.map a).map a
  have ab := h.pair_bound
  have ac := h.switch.pair_bound
  rw [show step V a c b = step V a b c from sup_right_comm _ _ _] at ac
  have lim := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ (V.map b).map b)
    (W ⊔ (V.map c).map c)
  rw [← sup_assoc,sup_eq_left.mpr le_sup_left] at lim
  have low := Submodule.finrank_mono (le_inf (le_sup_left (a:=W) (b:=(V.map b).map b))
    (le_sup_left (b:=(V.map c).map c)))
  have hi := h.dp
  rw [pure] at hi
  unfold W at lim low
  have := h.dw
  omega

theorem common4 (V : Submodule K E) (a b c : E →ₗ[K] E) (ab : Commute a b)
    (ac : Commute a c) (bc : Commute b c) (d : finrank K V = 4)
    (dw : finrank K (step V a b c) ≤ 8) (dp : 13 ≤ finrank K (pure V a b c)) :
    ∃ x ∈ V, x ≠ 0 ∧ a x ∈ V ∧ b x ∈ V ∧ c x ∈ V := by
  by_contra! bad
  have h : FourRisk V a b c :=
    ⟨ab,ac,bc,d,dw,dp,fun x m u q p => by
      by_contra n
      exact bad x m n u q p⟩
  let W := step V a b c
  have ha := one_square h
  have pair := h.flip.switch.pair_bound
  rw [show step V b c a = W by unfold W step; rw [sup_right_comm (V ⊔ V.map b : Submodule K E),sup_right_comm V]] at pair
  have low := Submodule.finrank_mono (le_inf (le_sup_left (a:=W) (b:=(V.map a).map a))
    ((le_sup_left (b:=(V.map b).map b)).trans (le_sup_left (b:=(V.map c).map c))))
  have lim := Submodule.finrank_sup_add_finrank_inf_eq (W ⊔ (V.map a).map a)
    (W ⊔ (V.map b).map b ⊔ (V.map c).map c)
  rw [← sup_assoc,← sup_assoc,sup_eq_left.mpr le_sup_left] at lim
  unfold W at low lim pair
  rw [pure] at dp
  omega
end

end Audit43.Growth
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FourGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

-- FourPolar
/-! Two independent derivative rows detect five polar products. -/
section
private theorem two_rows (G : Fin 4 → Fin 4 → R)
    (big : 2 ≤ finrank R (Submodule.span R (Set.range G))) :
    ∃ (P : Finset (Fin 4)) (L : Fin 4 → (Fin 4 → R) →ₗ[R] R), P.card = 2 ∧
      ∀ i j, j ∈ P → L i (G j) = if i = j then 1 else 0 := by
  obtain ⟨J,f,hf,sp,li⟩ := exists_linearIndependent' R G
  let : Fintype J := Fintype.ofInjective f hf
  rw [← sp,finrank_span_eq_card li] at big
  obtain ⟨u,_,v,_,ne⟩ := Finset.one_lt_card.mp
    (show 1 < (univ : Finset J).card by rw [card_univ]; exact big)
  let B := Basis.span li
  let F (i : Fin 4) := B.constr R (fun k => if i = f k then (1:R) else 0)
  choose L hL using fun i => (F i).exists_extend
  refine ⟨{f u,f v},L,Finset.card_pair (hf.ne ne),?_⟩
  intro i j hj
  obtain ⟨k,rfl⟩ : j ∈ Set.range f := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl <;> exact Set.mem_range_self _
  have p := DFunLike.congr_fun (hL i) (B k)
  change L i (B k).val = F i (B k) at p
  unfold F at p
  rw [Basis.constr_basis] at p
  simpa [B] using p

theorem polar_nine {I : Type} [Fintype I] (Y : Fin 4 → I → R) (l : I → R)
    (G : Fin 4 → Fin 4 → R) (A : (I → R) →ₗ[R] Out16 R) (W : Submodule R (I → R))
    (m : ∀ i j, l * (Y i * Y j) ∈ W)
    (diag : LinearIndependent R (fun i => l * (Y i ^ 2)))
    (big : 2 ≤ finrank R (Submodule.span R (Set.range G)))
    (val : ∀ i j x, readRow R x (A (l * (Y i * Y j))) =
      (if x = i then G j else 0) + (if x = j then G i else 0)) :
    9 ≤ finrank R W := by
  obtain ⟨P,L,cp,hL⟩ := two_rows G big
  obtain ⟨s,hs,t,ht,ne⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
  let B : (I → R) →ₗ[R] (↥(Pᶜ : Finset (Fin 4)) × ↥P → R) :=
    LinearMap.pi fun p => (L p.2.val).comp ((readRow R p.1.val).comp A)
  let C : (I → R) →ₗ[R] (Fin 1 → R) :=
    LinearMap.pi fun _ => (L t).comp ((readRow R s).comp A)
  have first : Function.Surjective (B.domRestrict W) := by
    apply single_surjective
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    refine ⟨⟨_,m i j⟩,?_⟩
    ext ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have e : x ≠ j := by intro k; exact Finset.mem_compl.mp hx (k.symm ▸ hj)
    change L y (readRow R x (A (l * (Y i * Y j)))) = _
    simp [val,e,hL y j hj,apply_ite (L y),Pi.single_apply,ite_and]
  have second : Function.Surjective (C.domRestrict (W ⊓ B.ker)) := by
    apply single_surjective
    intro j
    have z : l * (Y s * Y t) ∈ B.ker := by
      apply LinearMap.mem_ker.mpr
      ext ⟨x,y⟩
      have a : x.val ≠ s := by intro k; exact Finset.mem_compl.mp x.property (k.symm ▸ hs)
      have b : x.val ≠ t := by intro k; exact Finset.mem_compl.mp x.property (k.symm ▸ ht)
      change L y.val (readRow R x.val (A (l * (Y s * Y t)))) = 0
      simp [val,a,b]
    refine ⟨⟨_,m s t,z⟩,?_⟩
    ext k
    change L t (readRow R s (A (l * (Y s * Y t)))) = _
    simp [val,ne,hL t t ht,Subsingleton.elim k j]
  have sqr : Submodule.span R (Set.range (fun i => l * (Y i ^ 2))) ≤
      ((W ⊓ B.ker) ⊓ C.ker : Submodule R (I → R)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp only [sq]
    have zero (x : Fin 4) : readRow R x (A (l * (Y i * Y i))) = 0 := by
      ext j
      rw [val,Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]
    refine ⟨⟨m i i,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩
    · ext ⟨x,y⟩
      change L y.val (readRow R x.val (A (l * (Y i * Y i)))) = 0
      rw [zero,map_zero]
    · ext k
      change L t (readRow R s (A (l * (Y i * Y i)))) = 0
      rw [zero,map_zero]
  have a := room_for_output _ _ first
  have b := room_for_output _ _ second
  have c := Submodule.finrank_mono sqr
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Finset.card_compl,cp,Fintype.card_fin] at a
  rw [Fintype.card_fin] at b
  rw [finrank_span_eq_card diag,Fintype.card_fin] at c
  omega
end

-- FourFixed
/-! The first gain cannot stop at dimension eight. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

variable {X : Type} [AddCommGroup X] [Module R X]
  {C : Fin 4 → I → R} {α β γ : R} {u : I → R}

theorem common (e : X →ₗ[R] (I → R)) (cv : Cover C u)
    (p : u = pivot C α β γ) (d : finrank R X = 4)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun k => C k * e x))
    (small : finrank R (normalStep (SquareGrowth.start u e) C u) ≤ 8)
    (large : 13 ≤ finrank R (normalPure (SquareGrowth.start u e) C u)) :
    ∃ (f : X) (l : I → R) (x : Fin 4 → X), f ≠ 0 ∧ LinearIndependent R x ∧
      (∀ i, u i ≠ 0 → e f i = l i * u i) ∧
      (∀ j i, u i ≠ 0 → e (x j) i = l i * C j i) := by
  let V := SquareGrowth.start u e
  have dv : finrank R V = 4 := (LinearMap.finrank_range_of_inj (start_inj e cv li)).trans d
  obtain ⟨z,⟨f,rfl⟩,nz,q,r,s⟩ := Growth.common4 V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
    (times_comm _ _) (times_comm _ _) (times_comm _ _) dv small large
  have nf : f ≠ 0 := fun eq => nz (by rw [eq,map_zero])

  have every (j : Fin 4) : C j * e f ∈ V := by
    have aux (i) (h : times (C i / u) (((times u).comp e) f) ∈ V) : C i * e f ∈ V := by
      change C i / u * (u * e f) ∈ V at h
      rwa [cancel _ _ _ (fun t z => cv t z i)] at h
    have h1 := aux 1 q
    have h2 := aux 2 r
    have h3 := aux 3 s
    fin_cases j
    · have m : u * e f ∈ V := ⟨f,rfl⟩
      conv_rhs at m => rw [p,pivot,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
      exact (V.add_mem_iff_left (V.smul_mem α h1)).mp
        ((V.add_mem_iff_left (V.smul_mem β h2)).mp ((V.add_mem_iff_left (V.smul_mem γ h3)).mp m))
    · exact h1
    · exact h2
    exact h3
  have pre (j : Fin 4) : ∃ y, ((times u).comp e) y = C j * e f := every j
  choose x hx using pre
  refine ⟨f,e f/u,x,nf,?_,fun i n => (div_mul_cancel₀ (e f i) n).symm,?_⟩
  · apply LinearIndependent.of_comp ((times u).comp e)
    rw [show ((times u).comp e) ∘ x = (fun j => C j * e f) from funext hx]
    exact li f nf
  intro j i n
  have id : u i * e (x j) i = C j i * e f i := congrFun (hx j) i
  change e (x j) i = e f i / u i * C j i
  apply mul_left_cancel₀ n
  rw [id,← mul_assoc,mul_div_cancel₀ _ n,mul_comm]

theorem forced_nine {X : Type} [AddCommGroup X] [Module R X] (e : X →ₗ[R] (I → R))
    (C : Fin 4 → I → R) (P : Submodule R (I → R)) {u : I → R} {α β γ : R}
    (cv : Cover C u) (pu : u = pivot C α β γ)
    (d : finrank R X = 4)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun i => C i * e x))
    (li' : ∀ x : X, x ≠ 0 → LinearIndependent R (fun i => C i ^ 2 * e x))
    (blank : ∀ i, ∀ x : X, C i * e x ∈ P)
    (large : 13 ≤ finrank R (normalPure
      (SquareGrowth.start u e) C u))
    (polarizes : ∀ (l : I → R) (x : Fin 4 → X), LinearIndependent R x →
      (∀ j i, u i ≠ 0 → e (x j) i = l i * C j i) →
      LinearIndependent R (fun i => l * (C i ^ 2)) → 9 ≤ finrank R P) :
    9 ≤ finrank R P := by
  have inc := step_killed e cv pu P blank
  by_contra! low
  have small := (Submodule.finrank_mono inc).trans (show finrank R P ≤ 8 by omega)
  obtain ⟨f,l,x,nf,ind,piv,eq⟩ := common e cv pu d li small large
  exact low.not_ge (polarizes l x ind eq (diag_free C u l _ cv piv (li' f nf)))
end

-- FourCost
/-! An eight-dimensional matrix space of height three and full width costs
at least twenty-five terms. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem big_projection {L : Type} [AddCommGroup L] [Module R L] [FiniteDimensional R L]
    {T : Submodule R (Fin 4 → R)} (A B : L →ₗ[R] T) (π : T →ₗ[R] (Fin 2 → R))
    (d : finrank R A.ker = 4) (sur : Function.Surjective (A.prod (π.comp B)))
    (x : Fin 4 → A.ker) (li : LinearIndependent R x) :
    2 ≤ finrank R (Submodule.span R (Set.range (fun j => (B (x j).val).val))) := by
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
    (π : SquareGrowth.D R H →ₗ[R] (Fin 2 → R))
    (sz : finrank R (U rep p v (s^2)).ker = 4)
    (sur : Function.Surjective ((U rep p v (s^2)).prod (π.comp (row R rep p.g))))
    (l : I → R) (x : Fin 4 → (U rep p v (s^2)).ker) (li : LinearIndependent R x)
    (eq : ∀ j i, u i ≠ 0 → vec rep p v (s^2) (x j) i = l i * Y b p v (s^2) j i)
    (diag : LinearIndependent R (fun i => l * (Y b p v (s^2) i ^ 2))) :
    9 ≤ finrank R (traceMap R a).ker := by
  let C := Y b p v (s^2)
  let B := SquareGrowth.col R b p.g
  let G (j) := (row R rep p.g (x j).val).val
  have inc (i j) : l * (C i * C j) ∈ (traceMap R a).ker := by
    rw [← cancel_common (u:=u) (v:=C i) (fun k z => cv k z i) (eq j)]
    exact blank rep p _ _ _ _
  have big := big_projection _ _ _ sz sur x li
  apply polar_nine C l G (logMap a l) _ inc diag big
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

theorem wide_lower (rep : Formula H h a b) (d : finrank F H = 8)
    (ht : height H = 3) (wh : width H = 4) : 25 ≤ Fintype.card I := by
  obtain ⟨p,π,fr⟩ := wide_ready rep d ht wh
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
  have high := pure_gain rep p ok d wh π paid cv pu
  let N := (traceMap R a).ker
  have lim : finrank R N + 4 * width H ≤ Fintype.card I := room (K:=R) rep N (le_refl N)
  rw [wh] at lim
  have gain : 9 ≤ finrank R N := by
    apply forced_nine (X:=↥(U rep p v (s^2)).ker) (vec rep p v (s^2)) C N cv pu
    · exact sz
    · exact li
    · exact li'
    · exact blank rep p _ _
    · exact high
    exact polarized rep p dv cv π sz sur
  omega

theorem wide25 (H : Space) (d : finrank F H = 8) (w : width H = 4) (ht : height H = 3) :
    Cost H 25 := by
  intro I inst h a b rep
  exact wide_lower rep d ht w
end

end Audit43.Binary.Eight.Early.FourGrowth
end

-- SqForce
noncomputable section
namespace Audit43.Binary.Eight.Early.SquarePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Block

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {H K : Space} {h : H →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I} {v : V}

variable {c : M →ₗ[F] (I → F)} {S T : Finset I} {P : Submodule F V} {u : V}
open Weak

theorem one_row (e : Exact a b c) (n : Fintype.card I ≤ 42) (w : width H ≤ 1)
    (fit : Fits b H T) (t : T.card ≤ 21) : finrank F H ≤ 3 := by
  by_contra! d
  have := (rectangle H).trans (Nat.mul_le_mul w (Eighteen.area H).2)
  obtain ⟨p,np,L,r,s⟩ := row_rep H w (by omega)
  exact t.not_gt ((full22 SquareGrowth.sq22 e n _ np).1 L (r.trans (by omega)) _ (fun y => fit _ (s y)))

theorem eight26 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (d : 8 ≤ finrank F H) (r : height H ≤ 3) (fit : Fits c H T) :
    26 ≤ T.card := by
  by_contra! t
  have dim : finrank F H = 8 := by
    by_contra f
    exact t.not_ge (le_trans (by decide : 26 ≤ 27)
      (nine27 SquareGrowth.sq22 WideGrowth.wide27 e n (by omega) r fit))
  have ht : height H = 3 := by
    by_contra f
    have lo := ((WideGrowth.block_table e n).2.2 H T fit
      (.inr (show height H ≤ 2 by omega))).sixth (by omega)
    omega
  have wh : width H = 3 ∨ width H = 4 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ r)
    have := (Eighteen.area H).1
    omega
  have cost : Cost H 24 := by
    rcases wh with p|p
    · exact square24 _ dim p ht
    exact weak (FourGrowth.wide25 H dim p ht) (by decide)
  obtain ⟨U,s,m⟩ := trim fit
  have y : Fits c H U := fun x h => on_actual s ⟨x,h⟩
  have k := basic_cost e cost y
  have small : Uᶜ.card ≤ 21 := by rw [card_compl]; omega
  obtain ⟨z,g⟩ := neighbour_caps e.cycle.cycle y
  have lb := one_row e n (show width (away b U) ≤ 1 by omega) (off_fit b U) small
  have := card_le_card m
  rcases wh with w|w
  · have la := one_row e.cycle.cycle.reverse n (show width (rev (away a U)) ≤ 1 from
      show height (away a U) ≤ 1 by omega) (fits_flip (off_fit a U)) small
    rw [dim_rev] at la
    have := actual_cost e.cycle.cycle cost s
    omega
  have := (containing_cost e.cycle.cycle (FourGrowth.wide25 H dim w ht) y).2
  omega

theorem force_four (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (size : S.card = 17) :
    4 ≤ finrank F (away a S) := by
  have g := ruling_neighbours e hu (P:=P) (by omega) s
  have d := g.budget
  by_contra! f
  have lim := eight26 e n (by omega : 8 ≤ finrank F (away c S)) g.large_height (off_fit c S)
  rw [card_compl] at lim
  omega

end Audit43.Binary.Eight.Early.SquarePrice
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Advance
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth

-- Triples18
/-! Unconditional ruling triple support in both orientations. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem lower18 (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (v : V) (hv : v ≠ 0) : Lower (b.comp (ruling v)) 3 18 := by
  intro P p T t
  let h := (b.comp (ruling v)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (t x i f)
  have d : finrank F P = 3 := p
  have low := ((WideGrowth.rules e n v hv).1.1 P d S (fun x => on_actual s x))
  have r := ruling_neighbours e hv (P:=P) (by rw [d]; decide) s
  apply le_trans _ (card_le_card sub)
  by_contra! sm
  have y : S.card = 17 := by omega
  have lim := r.small_dim
  rw [d] at lim
  have f := SquarePrice.force_four e n hv d s y
  apply Weak.Seventeen.no_full e n hv d s y (by omega)
  intro v Q R nv dq z m
  exact SquarePrice.force_four e.reverse.cycle.cycle n nv dq z m

theorem triples18 (e : Exact a b c) (n : Fintype.card I ≤ 42) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 3 18 ∧ Lower (b.comp (imageRuling u)) 3 18 := by
  rw [←flip_row]
  exact ⟨lower18 e n u hu, lower18 e.reverse n u hu⟩
end

-- PlaneBelowTen
/-! Consequences for a ruling plane on at most ten positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open ShortPlane

theorem small_plane (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (sm : S.card ≤ 10) :
    8 ≤ S.card ∧
      (S.card = 10 → finrank F (away a S) = 7 ∧ finrank F (away c S) = 11) ∧
      (S.card ≤ 9 → finrank F (away a S) = 8 ∧ finrank F (away c S) + S.card = 20 ∧
        ∃ T : Finset I, FullCase a b c u P T ∧ 33 ≤ T.card ∧ T ⊆ Sᶜ) := by
  have h := ruling_neighbours e hu (P:=P) (by omega) s
  have g := h.small_dim
  have m := h.large_dim
  have w := h.budget
  rw [dp] at g
  have two := ShortPlane.two_pivots e n dp h (by omega)
  have full (f : finrank F (away a S) = 8) :
      ∃ T : Finset I, FullCase a b c u P T ∧ 33 ≤ T.card ∧ T ⊆ Sᶜ := by
    let T := univ.filter fun i => ∃ x : away a S, a x.val i ≠ 0
    have t : IsSupport (a.domRestrict (away a S)) T := fun i => by simp [T]
    have z := full_case e n hu s dp (block_table e n).1 f t
    refine ⟨T,z,Puncture.length33 e n hu z,?_⟩
    intro i hi
    exact mem_compl.mpr fun k => mem_compl.mp ((h.actual t).1 k) hi
  refine ⟨by omega,?_,fun y => ⟨by omega,by omega,full (by omega)⟩⟩
  intro y
  have cap : finrank F (away a S) ≠ 8 := by
    intro bad
    obtain ⟨T,_,lo,le⟩ := full bad
    have := card_le_card le
    rw [card_compl] at this
    omega
  clear full
  omega
end

end Audit43.Binary.Eight.Early.Advance
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FullSupport
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Boundary Finset SquareGrowth

-- FullGroups
/-! A split six-space on twenty-two positions has a word of weight at most three
when all groups have size at most four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S : Finset I}
  {u : V} {P : Submodule F V}

variable {X : Type} [AddCommGroup X] [Module F X]
    {r : X →ₗ[F] (I → F)} {J : Submodule F (I → F)} {s : Finset I}

def Far (J : Submodule F (I → F)) :=
  ∀ x ∈ J, x ≠ 0 → ∀ t : Finset I, onSet t x → 4 ≤ t.card

theorem rate4 {D : Submodule F (I → F)} (small : s.card ≤ 4)
    (dist : Far D) (fit : ∀ x ∈ D, onSet s x) :
    4 * finrank F D ≤ s.card := by
  have one : Lower D.subtype 1 4 := by
    intro P d t live
    have : Nontrivial P := (Module.finrank_pos_iff (R:=F) (M:=↥P)).mp (show 0 < finrank F P by omega)
    obtain ⟨x,nx⟩ := exists_ne (0 : P)
    exact dist x.val.val x.val.property (fun e => nx (Subtype.ext (Subtype.ext e))) _ (live x)
  have two : Lower D.subtype 2 6 :=
    next_lower one (by intro m a b; change m ≤ 3*(m-4) at b; omega)
  have cost {k p : ℕ} (lo : Lower D.subtype k p) (dim : k ≤ finrank F D) : p ≤ s.card := by
    obtain ⟨L,_,d⟩ := take_dim (⊤ : Submodule F D)
      (n:=k) (by rw [finrank_top]; exact dim)
    exact lo L d s (fun x => fit _ x.val.property)
  have := cost one
  have := cost two
  omega

theorem sum_rates4 (lim : ∀ i, (group r i).card ≤ 4)
    (dist : Far (Binary.allowed r J)) (q : Finset I) :
    4 * finrank F (locals r J q) ≤ q.card := by
  induction q using Finset.strongInductionOn with
  | _ q ih =>
    by_cases empty : q = ∅
    · have z : locals r J q ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro x ⟨_,f,_⟩
        exact funext fun i => f i (by simp [empty])
      rw [le_bot_iff.mp z,finrank_bot]; omega
    obtain ⟨i,m⟩ := Finset.ne_empty_iff_nonempty.mp empty
    let p := group r i
    let D := Binary.allowed r J ⊓ (readAt (q ∩ p)ᶜ).ker
    have fit (x) (e : x ∈ D) : onSet (q ∩ p) x := by
      intro j n
      exact congrFun (LinearMap.mem_ker.mp e.2) ⟨j,Finset.mem_compl.mpr n⟩
    have sub : locals r J q ≤ D ⊔ locals r J (q \ p) := by
      apply Submodule.span_le.mpr
      rintro x ⟨a,b,j,g⟩
      by_cases h : Same r i j
      · apply (le_sup_left : D ≤ D ⊔ locals r J (q \ p))
        refine ⟨local_allowed a j g,LinearMap.mem_ker.mpr ?_⟩
        funext l
        by_cases n : l.val ∈ q
        · apply g
          intro f
          exact Finset.mem_compl.mp l.property (Finset.mem_inter.mpr ⟨n,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun y => (h y).trans (f y)⟩⟩)
        exact b _ n
      apply (le_sup_right : locals r J (q \ p) ≤ D ⊔ locals r J (q \ p))
      refine Submodule.subset_span ⟨a,?_,j,g⟩
      intro l n
      by_cases ml : l ∈ q
      · apply g
        intro f
        exact n (Finset.mem_sdiff.mpr ⟨ml,fun t => h (fun y =>
          ((Finset.mem_filter.mp t).2 y).trans (f y).symm)⟩)
      exact b l ml
    have bd := rate4 ((Finset.card_le_card (Finset.inter_subset_right (s₁:=q))).trans (lim i))
      (D:=D) (fun x e => dist x e.1) fit
    have next := ih (q \ p) (by
      refine ⟨Finset.sdiff_subset,fun l => (Finset.mem_sdiff.mp (l m)).2 ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩)
    have a := Submodule.finrank_mono sub
    have b := Submodule.finrank_sup_add_finrank_inf_eq D (locals r J (q \ p))
    have c := Finset.card_sdiff_add_card_inter q p
    change 4 * finrank F D ≤ (q ∩ p).card at bd
    omega

theorem packed22 (act : Active r) (lim : ∀ i, (group r i).card ≤ 4)
    (n : Fintype.card I = 22) (dim : 6 ≤ finrank F (Binary.allowed r J))
    (cap : finrank F J ≤ 6) (dist : Far (Binary.allowed r J)) : False := by
  obtain ⟨_,_,_,_,_,_,top⟩ := systematic act J
  have sub : pieces r J ≤ locals r J Finset.univ := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,g⟩
    exact Submodule.subset_span ⟨m,fun i h => (h (Finset.mem_univ _)).elim,g⟩
  have d := Submodule.finrank_mono ((exact_split act (J:=J) (by omega)).trans sub)
  have bd := sum_rates4 lim dist Finset.univ
  rw [Finset.card_univ,n] at bd
  omega
end

-- FullSaturation
/-! The local decomposition at equality for full rulings. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S : Finset I}
  {u : V} {P : Submodule F V}

theorem split22 {s : Finset I} (e : Exact a b c) (cs : s.card = 22)
    (loc : IsSupport ((b.comp (ruling u)).domRestrict P) s)
    (ga : finrank F ((readAt s).comp a).ker ≤ 0)
    (zc : finrank F ((readAt s).comp c).ker = 6) :
    let x := (readAt s).comp a
    let z := project c (rowAction u).ker s
    let r := planeCode (b.comp (ruling u)) P s
    z.range = Binary.allowed r (ortho x) ∧ 6 ≤ finrank F z.range ∧
      finrank F (ortho x) ≤ 6 ∧ z.range ≤ ortho x := by
  intro x z r
  have act : Active r := fun i => (loc i).mp i.property
  have sub : z.range ≤ Binary.allowed r (ortho x) := by
    rintro _ ⟨v,rfl⟩ y A
    let w (i : I) := a A i * b (ruling u y.val) i * c v.val i
    have zero : ∑ i, w i = 0 := (e A (ruling u y.val) v.val).symm.trans (kills A u y.val v)
    calc
      _ = ∑ i : s, w i.val := Finset.sum_congr rfl (fun i _ =>
        (mul_assoc (a A i) (b (ruling u y.val) i) (c v.val i)).symm)
      _ = ∑ i ∈ s, w i := (Finset.sum_subtype s (fun _ => Iff.rfl) w).symm
      _ = ∑ i, w i := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by
        have hz : b (ruling u y.val) i = 0 := on_actual loc y i hi
        simp [w,hz])
      _ = _ := zero
  have dm : finrank F M = 16 := by simp [M,Mat,finrank_pi_fintype]
  have az : 6 ≤ finrank F z.range := by
    let U := (rowAction u).ker
    let q := (readAt s).comp c
    let inc : z.ker →ₗ[F] q.ker :=
      (U.subtype.comp z.ker.subtype).codRestrict q.ker (fun t => t.property)
    have mono : finrank F z.ker ≤ finrank F q.ker :=
      LinearMap.finrank_le_finrank_of_injective (f:=inc) fun x y h =>
        Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => z.val) h))
    have r1 := (rowAction u).finrank_range_add_finrank_ker
    rw [show finrank F (Mat F) = 16 from dm] at r1
    have r2 := Submodule.finrank_le (rowAction u).range
    rw [vdim] at r2
    have r3 := z.finrank_range_add_finrank_ker
    change finrank F q.ker = 6 at zc
    omega
  have dx : finrank F (ortho x) ≤ 6 := by
    have inc : ortho x ≤ ortho x.range.subtype := by
      rintro v hv ⟨_,y,rfl⟩
      exact hv y
    have := Submodule.finrank_mono inc
    have bnd := ortho_le x.range.subtype x.range.injective_subtype
    rw [Fintype.card_coe] at bnd
    have eq := x.finrank_range_add_finrank_ker
    change finrank F x.ker ≤ 0 at ga
    omega
  obtain ⟨_,_,_,_,_,_,lim⟩ := systematic act (ortho x)
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  have all := (Submodule.finrank_mono sub)
  refine ⟨eq,az,dx,?_⟩
  apply le_trans (sub.trans (exact_split act (by omega)))
  exact Submodule.span_le.mpr (fun _ hx => hx.1)

omit [Fintype I] in
theorem small_groups (r : V →ₗ[F] (I → F)) (low : Lower r 3 18)
    (cs : S.card = 22) (loc : IsSupport (r.domRestrict P) S)
    (dp : finrank F P = 4) (i : S) :
    (group (planeCode r P S) i).card ≤ 4 := by
  let g := group (planeCode r P S) i
  let f := (LinearMap.proj i).comp (planeCode r P S)
  have nz : f ≠ 0 := by
    obtain ⟨x,hx⟩ := (loc i).mp i.property
    exact fun e => hx (DFunLike.congr_fun e x)
  let L := f.ker.map P.subtype
  have d : finrank F L = 3 := by
    have := Dual.finrank_ker_add_one_of_ne_zero nz
    rw [show L = _ from (rfl : L = f.ker.map P.subtype),Submodule.finrank_map_subtype_eq]
    omega
  have sub : g.image Subtype.val ⊆ S := by
    intro j hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hj
    exact u.property
  have lo : 18 ≤ (S \ g.image Subtype.val).card := by
    apply low L d
    rintro ⟨_,y,m,rfl⟩ j no
    by_cases hj : j ∈ S
    · have hi : j ∈ g.image Subtype.val := of_not_not fun n => no (mem_sdiff.mpr ⟨hj,n⟩)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact ((mem_filter.mp hv).2 y).symm.trans (LinearMap.mem_ker.mp m)
    exact on_actual loc y _ hj
  have size := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at size
  change g.card ≤ 4
  omega
end

-- FullOpposite
/-! A full opposite ruling cannot share the same twenty-two positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S : Finset I}
  {u : V} {P : Submodule F V}

theorem no_opposite (e : Exact a b c) (hu : u ≠ 0) {v : V} (nv : v ≠ 0)
    (ga : ∀ y : V, ∀ i ∉ S, a (imageRuling v y) i = 0)
    (loc : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (eq : (project c (rowAction u).ker S).range =
      Binary.allowed (planeCode (b.comp (ruling u)) P S) (ortho ((readAt S).comp a)))
    (dim : 6 ≤ finrank F (project c (rowAction u).ker S).range)
    (cap : finrank F (ortho ((readAt S).comp a)) ≤ 6)
    (lim : ∀ i, (group (planeCode (b.comp (ruling u)) P S) i).card ≤ 4) : False := by
  let U := (rowAction u).ker
  let z := project c U S
  let r := planeCode (b.comp (ruling u)) P S
  let J := ortho ((readAt S).comp a)
  have act : Active r := fun i => (loc i).mp i.property
  change z.range = Binary.allowed r J at eq
  change 6 ≤ finrank F z.range at dim
  change finrank F J ≤ 6 at cap
  obtain ⟨_,_,_,_,_,_,top⟩ := systematic act J
  rw [eq] at dim
  have kill (x : U) (y : V) (ny : y ≠ 0)
      (miss : ∀ i : S, z x i ≠ 0 → a (imageRuling v y) i.val = 0) :
      evaluate U v x = 0 := by
    apply mv_zero ny
    intro B
    rw [e.cycle.cycle]
    apply sum_eq_zero
    intro i _
    by_cases p : i ∈ S
    · by_cases q : c x.val i = 0
      · rw [q,zero_mul,zero_mul]
      have dead : a (ruling y v) i = 0 := miss ⟨i,p⟩ q
      rw [dead,mul_zero,zero_mul]
    have dead : a (ruling y v) i = 0 := ga y i p
    rw [dead,mul_zero,zero_mul]
  have zero (x : U) (m : z x = 0) : evaluate U v x = 0 :=
    kill x u hu fun i bad => (bad (congrFun m i)).elim
  have inc : z.range ≤ (evaluate U v).ker.map z := by
    apply le_trans (eq.le.trans (exact_split act (by omega)))
    apply Submodule.span_le.mpr
    rintro w ⟨m,i,fit⟩
    obtain ⟨x,hx⟩ : w ∈ z.range := eq.ge (local_allowed m i fit)
    refine ⟨x,LinearMap.mem_ker.mpr ?_,hx⟩
    by_cases nw : w = 0
    · exact zero _ (hx.trans nw)
    have sp : onSet (group r i) w := fun j n => fit j fun s =>
      n (mem_filter.mpr ⟨mem_univ _,s⟩)
    obtain ⟨y,ny,hy⟩ := avoid_four m (lim i) sp nw v
    exact kill x y ny fun j h => hy _ (of_not_not fun n => h ((congrFun hx j).trans (sp j n)))
  have ov : v ∈ orth U := by
    apply mem_orth.mpr
    intro x hx
    let w : U := ⟨x,hx⟩
    obtain ⟨y,my,hy⟩ := inc (LinearMap.mem_range_self z w)
    have dead := zero (w-y) (by rw [map_sub,hy,sub_self])
    rw [map_sub,LinearMap.mem_ker.mp my,sub_zero] at dead
    exact dead
  have high : 0 < finrank F (orth U) := by
    by_contra! bad
    rw [Submodule.finrank_eq_zero.mp (by omega : finrank F (orth U) = 0)] at ov
    exact nv ov
  have := dims U
  have bound := (rectangle U).trans (Nat.mul_le_mul (show width U ≤ 3 by omega)
    (into_three hu (le_refl U)))
  have rank := (rowAction u).finrank_range_add_finrank_ker
  rw [show finrank F (Mat F) = 16 by simp [Mat,finrank_pi_fintype]] at rank
  have max := (rowAction u).range.finrank_le
  rw [vdim] at max
  have low : 12 ≤ finrank F (rowAction u).ker := le_trans (show 12 ≤ 16 - finrank F (rowAction u).range by omega) (by rw [← rank]; omega)
  exact (show ¬ 12 ≤ 3*3 by decide) (low.trans bound)
end

end Audit43.Binary.Eight.Early.FullSupport
end

-- DualGainFrame
/-! Three rows always suffice when height is at most three. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.DualGain
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

private theorem cut_row (J : Space) (m : ℕ) (w : width J ≤ m+1) :
    ∃ f : V, width (slice J f) ≤ m := by
  by_cases pos : 0 < finrank F J
  · obtain ⟨f,nf⟩ := active pos
    have := slice_width nf
    exact ⟨f,by omega⟩
  refine ⟨0,?_⟩
  have low : finrank F (slice J 0) = 0 := by
    have := Submodule.finrank_mono (slice_le J 0)
    omega
  have k : orth (slice J 0) = ⊤ := by
    rw [Submodule.finrank_eq_zero.mp low]
    apply top_unique
    intro x _
    apply mem_orth.mpr
    rintro y hy
    obtain rfl : y = 0 := hy
    ext j; simp [mv]
  have r := dims (slice J 0)
  rw [k,finrank_top,vdim] at r
  omega

theorem frame (height3 : height H ≤ 3) : Nonempty (Frame H) := by
  obtain ⟨f,wf⟩ := cut_row (rev H) 2 height3
  obtain ⟨g,wg⟩ := cut_row _ 1 wf
  obtain ⟨l,wl⟩ := cut_row _ 0 wg
  have low := rectangle (slice (slice (slice (rev H) f) g) l)
  rw [Nat.eq_zero_of_le_zero wl,zero_mul] at low
  have eq := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero low)
  refine ⟨⟨f,g,l,?_⟩⟩
  intro x p q t
  rw [← flip_eval] at p q t
  have m : ((turn H).symm x).val ∈ slice (slice (slice (rev H) f) g) l :=
    mem_slice.mpr ⟨mem_slice.mpr ⟨mem_slice.mpr ⟨((turn H).symm x).property,p⟩,q⟩,t⟩
  rw [eq] at m
  apply (turn H).symm.injective
  rw [map_zero]
  exact Subtype.ext m

end Audit43.Binary.Eight.Early.DualGain
end

noncomputable section
namespace Audit43.Binary.Eight.Early.FrobeniusRows
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal BroadGrowth

-- ThreeRows
/-! Three successive Frobenius rows and their ranks. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem dt : diff t = 1 := by
  have e := diff_tmul 1
  rw [show diff 1 = 0 by simpa using diff_bit 1,mul_zero,add_zero,mul_one] at e
  exact e

private theorem reduce {X : Type} [AddCommGroup X] [Module R X]
    {x y z : X} {r : R} (nz : (v r)^2 - v r ≠ 0)
    (e : x + v r • y + w r • z = 0)
    (f : x + (v r)^2 • y + (w r)^2 • z = 0) :
    y = r^2 • z := by
  have c : ((v r)^2 - v r) * r^2 = (w r)^2 - w r := by
    rw [sub_mul]
    have j := congrArg₂ (· - ·) (v_line_sq r) (v_line r)
    rw [add_sub_add_left_eq_sub] at j
    exact j
  have h : ((v r)^2 - v r) • (y + r^2 • z) = 0 := by
    rw [smul_add,smul_smul,c,sub_smul,sub_smul,← add_sub_add_comm,
      sub_eq_zero]
    exact add_left_cancel (a:=x) (by rw [← add_assoc,← add_assoc,f,e])
  have k := (smul_eq_zero.mp h).resolve_left nz
  rw [← add_zero y,← show r^2 • z + r^2 • z = 0 by rw [← add_smul,double,zero_smul],
    ← add_assoc,k,zero_add]

theorem total (rep : Formula H h a b) (p : Frame H) (x : E R h)
    (e : S rep p t x = 0) (f : T rep p t x = 0)
    (g : T rep p (t^2) x = 0) : x = 0 := by
  have a0 : (v (t^2))^2 - v (t^2) ≠ 0 := by
    have e2 : v (t^2) = (v t)^2 := by
      simp [v,add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2]
    rw [e2]
    exact sub_ne_zero.mpr (fun p => v_sq_ne dt (sub_eq_zero.mpr (sq_inj p)))
  have b0 : S rep p (t^2) x = 0 := by
    have h1 : v (t^2) = (v t)^2 := by
      simp [v,add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2]
    have h2 : w (t^2) = (w t)^2 := by simp [w,mul_pow]
    rw [S,h1,h2]
    exact f
  have y := reduce (x:=row R rep p.f x) (y:=row R rep p.g x)
    (z:=row R rep p.l x) (v_sq_ne dt) e f
  have yy := reduce (x:=row R rep p.f x) (y:=row R rep p.g x)
    (z:=row R rep p.l x) a0 b0 g
  have nz : t^2 - (t^2)^2 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro eq
    have q := sq_inj eq
    exact t_valid (by rw [← show t = t^2 from q,double])
  have l : row R rep p.l x = 0 :=
    (smul_eq_zero.mp (show (t^2 - (t^2)^2) • row R rep p.l x = 0 by
      exact (sub_smul _ _ _).trans (sub_eq_zero.mpr (y.symm.trans yy)))).resolve_left nz
  rw [l,smul_zero] at y
  apply detect rep p x _ y l
  change row R rep p.f x + v t • row R rep p.g x + w t • row R rep p.l x = 0 at e
  simpa [y,l] using e
end

-- RanksThree
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

private theorem compare {J : Type} [Fintype J] {L : Submodule R (J → R)}
    (X Y : Submodule R L) (inc : ∀ x ∈ X, ∃ z ∈ Y, (x:L).val^2 = (z:L).val) :
    finrank R X ≤ finrank R Y := by
  have le : X.map L.subtype ≤ roots (Y.map L.subtype) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨z,hz,e⟩ := inc x hx
    exact (show x.val^2 ∈ Y.map L.subtype from ⟨z,hz,e.symm⟩)
  have bd := (Submodule.finrank_mono le).trans (root_dim _)
  rwa [Submodule.finrank_map_subtype_eq,Submodule.finrank_map_subtype_eq] at bd

theorem eval_sq (rep : Formula H h a b) (p : Frame H) (r : R) (x : E R h) :
    (S rep p r x).val^2 = (T rep p r (squared x)).val := by
  change ((row R rep p.f x).val + v r • (row R rep p.g x).val + w r • (row R rep p.l x).val)^2 =
    (row R rep p.f (squared x)).val + (v r)^2 • (row R rep p.g (squared x)).val +
      (w r)^2 • (row R rep p.l (squared x)).val
  rw [row_sq,row_sq,row_sq]
  ext j
  simp [add_sq,mul_pow,show (2:R) = 0 from CharP.cast_eq_zero R 2]

theorem rank_step (rep : Formula H h a b) (p : Frame H)
    : 2 * finrank R ((S rep p t).prod (T rep p t)).ker ≤ finrank R (T rep p t).ker := by
  let A := S rep p t
  let B := T rep p t
  let C := T rep p (t^2)
  have k2 : finrank R (A.prod B).ker ≤ finrank R (B.prod C).ker := by
    apply compare
    intro x hx
    have x0 : A x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have x1 : B x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    refine ⟨squared x,LinearMap.mem_ker.mpr (Prod.ext ?_ ?_),rfl⟩
    · apply Subtype.ext
      change (T rep p t (squared x)).val = 0
      rw [← eval_sq,show S rep p t x = 0 from x0,Submodule.coe_zero,zero_pow (by decide : 2 ≠ 0)]
    have e : S rep p (t^2) x = 0 := by
      have h1 : v (t^2) = (v t)^2 := by
        simp [v,add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2]
      have h2 : w (t^2) = (w t)^2 := by simp [w,mul_pow]
      rw [S,h1,h2]
      exact x1
    apply Subtype.ext
    change (T rep p (t^2) (squared x)).val = 0
    rw [← eval_sq,e,Submodule.coe_zero,zero_pow (by decide : 2 ≠ 0)]
  have ub : (A.prod B).ker ⊔ (B.prod C).ker ≤ B.ker := by
    apply sup_le
    · exact fun _ hx => LinearMap.mem_ker.mpr (congrArg Prod.snd (LinearMap.mem_ker.mp hx))
    exact fun _ hx => LinearMap.mem_ker.mpr (congrArg Prod.fst (LinearMap.mem_ker.mp hx))
  have dis : (A.prod B).ker ⊓ (B.prod C).ker = ⊥ := by
    apply bot_unique
    rintro x ⟨l,m⟩
    exact total rep p x (congrArg Prod.fst (LinearMap.mem_ker.mp l))
      (congrArg Prod.snd (LinearMap.mem_ker.mp l)) (congrArg Prod.snd (LinearMap.mem_ker.mp m))
  have cap := Submodule.finrank_mono ub
  have sum := Submodule.finrank_sup_add_finrank_inf_eq (A.prod B).ker (B.prod C).ker
  rw [dis,finrank_bot] at sum
  change 2 * finrank R (A.prod B).ker ≤ finrank R B.ker
  omega
end

-- RowsPick
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

/-- Choose d visible words and one invisible word in the kernel of the squared row. -/
theorem pick (rep : Formula H h a b) (p : Frame H) {d : ℕ} (small : d ≤ 2)
    (count : width H + (d+1) ≤ finrank F H) :
    ∃ (q : Fin d → Fin 4) (x : Fin (d+1) → E R h),
    (∀ i, T rep p t (x i) = 0) ∧ x 0 ≠ 0 ∧
    (∀ i j, (S rep p t (x i)).val (q j) = if j.succ = i then 1 else 0) := by
  let A := S rep p t
  let B := T rep p t
  let D := (SquareGrowth.D R H).subtype.comp (A.domRestrict B.ker)
  have more : d + 1 ≤ finrank R B.ker := by
    have hv := B.finrank_range_add_finrank_ker
    have le := B.range.finrank_le
    rw [frame_size rep p] at hv
    have size : finrank R (SquareGrowth.D R H) = width H := by rw [SquareGrowth.D,extend,extension_dim,out_dim,height,rev_rev]
    rw [size] at le
    omega
  have large : d ≤ finrank R D.range := by
    have inc : D.ker.map B.ker.subtype ≤ (A.prod B).ker := by
      rintro _ ⟨x,hx,rfl⟩
      exact LinearMap.mem_ker.mpr (Prod.ext (Subtype.ext (LinearMap.mem_ker.mp hx))
        (LinearMap.mem_ker.mp x.property))
    have h0 := Submodule.finrank_mono inc
    rw [Submodule.finrank_map_subtype_eq] at h0
    have k : 2 * finrank R (A.prod B).ker ≤ finrank R B.ker := rank_step rep p
    have r := LinearMap.finrank_range_add_finrank_ker (K:=R) (V:=↥B.ker) (V₂:=Fin 4 → R) D
    omega
  obtain ⟨q,y,hy⟩ := picks (R:=D.range.subtype) D.range.injective_subtype large
  choose z hz using (fun i => (y i).property)
  let J : B.ker →ₗ[R] (Fin d → R) := LinearMap.pi fun j => (LinearMap.proj (q j)).comp D
  have n : J.ker ≠ ⊥ := by
    intro e
    have ij : Function.Injective J := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have m : x ∈ J.ker := LinearMap.mem_ker.mpr hx
      rw [e] at m
      exact m
    have k := LinearMap.finrank_le_finrank_of_injective (f:=J) ij
    rw [finrank_pi,Fintype.card_fin] at k
    omega
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  let x : Fin (d+1) → B.ker := Fin.cons u z
  refine ⟨q,fun i => (x i).val,fun i => LinearMap.mem_ker.mp (x i).property,?_,?_⟩
  · simpa [x] using (Submodule.coe_eq_zero.not.mpr nu)
  intro i j
  change D (x i) (q j) = _
  cases i using Fin.cases with
  | zero =>
    have e : D u (q j) = 0 := congrFun (LinearMap.mem_ker.mp hu) j
    simp [x,e]
  | succ i =>
    simp only [x,Fin.cons_succ,hz,Fin.succ_inj]
    exact hy i j
end

-- RowsPay
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem independent (rep : Formula H h a b) (p : Frame H) {d : ℕ}
    (q : Fin d → Fin 4) (x : Fin (d+1) → E R h) (nz : x 0 ≠ 0)
    (ev : ∀ i j, (S rep p t (x i)).val (q j) = if j.succ = i then 1 else 0)
    (Z : Submodule R (I → R)) (mem : ∀ j k, C b p t k * (x j).val ∈ Z) :
    4 * (d+1) ≤ finrank R Z := by
  let P : (I → R) →ₗ[R] (Fin d × Fin 4 → R) :=
    LinearMap.pi fun i => (LinearMap.proj (q i.1)).comp ((readRow R i.2).comp (proj16 a))
  have image (i : Fin (d+1)) (k : Fin 4) (j : Fin d) (l : Fin 4) :
      P (C b p t k * (x i).val) (j,l) = if l = k ∧ j.succ = i then 1 else 0 := by
    change readRow R l (proj16 a (Y b p (v t) (w t) k * (x i).val)) (q j) = _
    rw [read_mix rep]
    change (if l = k then (S rep p t (x i)).val else 0) (q j) = _
    by_cases h : l = k
    · rw [ite_eq_left h,ev]
      simp [h]
    simp [h]
  have sur : Function.Surjective (P.domRestrict Z) := by
    apply single_surjective
    rintro ⟨i,k⟩
    refine ⟨⟨_,mem i.succ k⟩,?_⟩
    ext ⟨j,l⟩
    change P (C b p t k * (x i.succ).val) (j,l) = _
    simp [image,Pi.single_apply,and_comm]
  have count := room_for_output P Z sur
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at count
  have inc : Submodule.span R (Set.range fun k => C b p t k * (x 0).val) ≤ Z ⊓ P.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨mem _ _,LinearMap.mem_ker.mpr ?_⟩
    ext ⟨j,l⟩
    simp [image]
  have cap := Submodule.finrank_mono inc
  have li := sees rep p (bits dt) (x 0) nz
  rw [finrank_span_eq_card li,Fintype.card_fin] at cap
  omega

theorem prepared (rep : Formula H h a b) (p : Frame H) {d : ℕ} (small : d ≤ 2)
    (count : width H + (d+1) ≤ finrank F H) :
    ∃ (X : Fin (d+1) → I → R) (B : Fin 4 → I → R)
      (Q : (I → R) →ₗ[R] (Fin (d+1) × Fin 4 → R)),
      (∀ j k, traceMap R a (X j * B k) = 0) ∧
      (∀ j k, Q (X j ^ 2 * B k) = Pi.single (j,k) 1) := by
  obtain ⟨q,x,k,nz,ev⟩ := pick rep p small count
  let X := fun j => (x j).val
  let B := Y b p ((v t)^2) ((w t)^2)
  let L := Fintype.linearCombination R (fun i : Fin (d+1) × Fin 4 => (X i.1)^2 * B i.2)
  have inc (j l) : C b p t l * (x j).val ∈ roots L.range := by
    change (Y b p (v t) (w t) l * (x j).val)^2 ∈ L.range
    rw [mul_pow,y_square,mul_comm]
    refine ⟨Pi.single (j,l) 1,?_⟩
    rw [show L = _ from rfl,Fintype.linearCombination_apply_single,one_smul]
  have bound := (independent rep p q x nz ev _ inc).trans (root_dim _)
  have z : L.ker = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    have eq := L.finrank_range_add_finrank_ker
    rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at eq
    omega
  obtain ⟨Q,hQ⟩ := L.exists_leftInverse_of_injective z
  refine ⟨X,B,Q,?_,?_⟩
  · intro j l
    rw [mul_comm]
    exact blank rep p _ _ l ⟨x j,LinearMap.mem_ker.mpr (k j)⟩
  intro j l
  have m : Q (L (Pi.single (j,l) 1)) = Pi.single (j,l) 1 := DFunLike.congr_fun hQ _
  unfold L at m
  rw [Fintype.linearCombination_apply_single,one_smul] at m
  exact m
end

-- RowsUnified
/-! The same growth estimate for two or three generators with height at most three. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

theorem recover (rep : Formula H h a b) {d : ℕ} (small : d ≤ 2)
    (ht : height H ≤ 3) (dim : width H + (d+1) ≤ finrank F H)
    (j₀ j₁ j₂ : Fin (d+1)) (all : ∀ j, j = j₀ ∨ j = j₁ ∨ j = j₂) :
    (d = 1 → 4 * width H + 6 ≤ Fintype.card I) ∧
    (d = 2 → 4 * width H + 8 ≤ Fintype.card I) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨p⟩ := DualGain.frame ht
  obtain ⟨X,B,Q,blank,paid⟩ := prepared rep p small dim
  have p0 := GrowthProof.from_products rep X B Q blank paid j₀ j₁ j₂ all
  exact ⟨fun h => p0.1 (by omega),fun h => p0.2 (by omega)⟩

theorem eight_extra (H : Space) (ht : height H ≤ 3) (d : width H + 3 ≤ finrank F H) :
    Cost H (4 * width H + 8) := by
  intro I inst h a b rep
  exact (recover rep (d:=2) le_rfl ht d 0 1 2 (by decide)).2 rfl

theorem six_extra (H : Space) (ht : height H ≤ 3) (d : width H + 2 ≤ finrank F H) :
    Cost H (4 * width H + 6) := by
  intro I inst h a b rep
  exact (recover rep (d:=1) (by decide) ht d 0 1 1 (by decide)).1 rfl
end

end Audit43.Binary.Eight.Early.FrobeniusRows
end
