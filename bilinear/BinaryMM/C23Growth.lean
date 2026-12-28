import BinaryMM.C22SevenChecks

/-!
# 23. Products after squaring and the two-row bound
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne
open scoped Classical

-- EarlyMessages
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

/-- Matrices whose columns lie in P. -/
def byColumns (P : Submodule F V) : (Fin 4 → P) →ₗ[F] M where
  toFun v i j := (v j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev intoP (P : Submodule F V) := (byColumns P).range

theorem intoP_dim (P : Submodule F V) : finrank F (intoP P) = 4 * finrank F P := by
  have inj : Function.Injective (byColumns P) := by
    intro x y e
    exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun e i) j)
  rw [intoP,LinearMap.finrank_range_of_inj inj]
  simp [finrank_pi_fintype]

theorem intoP_height (P : Submodule F V) : height (intoP P) ≤ finrank F P := by
  apply height_le
  rintro _ ⟨v,rfl⟩ y
  have h : mv (byColumns P v) y = ∑ j, y j • (v j).val := by
    ext i
    simp [mv,byColumns,mul_comm]
  rw [h]
  exact P.sum_mem fun j _ => P.smul_mem _ (v j).property

theorem ruling_inj (hu : u ≠ 0) (P : Submodule F V) :
    Function.Injective ((ruling u).domRestrict P) := by
  obtain ⟨j,nj⟩ := Function.ne_iff.mp hu
  intro x y eq
  exact Subtype.ext (funext fun i => mul_right_cancel₀ nj (congrFun (congrFun eq i) j))

theorem ruling_intoP (u : V) (P : Submodule F V) :
    ((ruling u).domRestrict P).range ≤ intoP P := by
  rintro _ ⟨y,rfl⟩
  refine ⟨fun j => u j • y,?_⟩
  ext i j
  exact mul_comm _ _

/-- The dimension of a restriction equals the dimensions lost on intersecting
with the space avoiding the removed positions. -/
theorem project_balance (b : M →ₗ[F] (I → F)) (H : Space) (T : Finset I) :
    finrank F (project b H T).range + finrank F ↥(H ⊓ away b T) = finrank F H := by
  have eq := (project b H T).finrank_range_add_finrank_ker
  have ker : (project b H T).ker = (away b T).comap H.subtype := rfl
  rw [ker,← Submodule.finrank_map_subtype_eq H,Submodule.map_comap_subtype] at eq
  exact eq

variable [Fintype I]

def messages (b : M →ₗ[F] (I → F)) (P : Submodule F V) (S : Finset I) :=
  project b (intoP P) Sᶜ

def Kept (b : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S : Finset I) : Prop :=
  ∀ y : P, onSet S (b (ruling u y.val))

omit [Fintype I] in
theorem kept_of_subset {T : Finset I} (s : IsSupport ((b.comp (ruling u)).domRestrict P) T)
    (le : T ⊆ S) : Kept b u P S :=
  fun y i m => on_actual s y i (fun j => m (le j))

theorem zero_messages_of (e : Exact a b c) (hu : u ≠ 0)
    (s : Kept b u P S) (hz : 3 ≤ height (away c S)) :
    intoP P ⊓ part b S = ((ruling u).domRestrict P).range := by
  have r : ((ruling u).domRestrict P).range ≤ part b S := by
    apply in_short
    rintro _ ⟨y,rfl⟩
    exact s y
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf (ruling_intoP u P) r)
  rw [LinearMap.finrank_range_of_inj (ruling_inj hu P)]
  have cap := behind e.cycle.cycle (off_fit c S) (inside_fit b S)
    (fun _ h => Finset.mem_compl.mp h)
  have w : width (part b S) ≤ 1 := by unfold part; omega
  have lim := (rectangle (intoP P ⊓ part b S)).trans
    (Nat.mul_le_mul ((width_mono inf_le_right).trans w)
      ((height_mono inf_le_left).trans (intoP_height P)))
  simpa using lim

/-- The projected code has dimension 3q, in particular six for a plane.
This calculation needs no assumption about larger ruling supports. -/
theorem messages_dim_of (e : Exact a b c) (hu : u ≠ 0)
    (s : Kept b u P S) (hz : 3 ≤ height (away c S)) :
    finrank F (messages b P S).range = 3 * finrank F P := by
  have d : finrank F (messages b P S).range + finrank F ↥(intoP P ⊓ part b S) =
      finrank F (intoP P) := project_balance b _ _
  rw [intoP_dim,zero_messages_of e hu s hz] at d
  rw [LinearMap.finrank_range_of_inj (ruling_inj hu P)] at d
  exact Nat.add_right_cancel (d.trans (show 4 * finrank F P = 3 * finrank F P + finrank F P by omega))

theorem zero_messages (e : Exact a b c) (hu : u ≠ 0)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (hz : 3 ≤ height (away c S)) :
    intoP P ⊓ part b S = ((ruling u).domRestrict P).range :=
  zero_messages_of e hu (on_actual s) hz

theorem messages_dim (e : Exact a b c) (hu : u ≠ 0)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (hz : 3 ≤ height (away c S)) :
    finrank F (messages b P S).range = 3 * finrank F P :=
  messages_dim_of e hu (on_actual s) hz
end

-- EarlyJoint
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

variable [Fintype I] {J : Finset I}

/-- Matrices into P whose messages use only the indicated positions. -/
def localBlock (b : M →ₗ[F] (I → F)) (P : Submodule F V) (S J : Finset I) : Space :=
  intoP P ⊓ part b (S ∪ J)

/-- The actual support of one message or of a subspace of messages. -/
structure Joint (b : M →ₗ[F] (I → F)) (P : Submodule F V) (S J : Finset I) : Prop where
  disjoint : Disjoint S J
  active : ∀ i ∈ J, ∃ x ∈ localBlock b P S J, b x i ≠ 0

theorem Joint.single {x : M} (mem : x ∈ intoP P)
    (supp : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0) : Joint b P S J := by
  have loc : x ∈ part b (S ∪ J) := by
    apply LinearMap.mem_ker.mpr
    ext i
    change b x i.val = 0
    have m := Finset.mem_compl.mp i.property
    by_contra n
    exact m (Finset.mem_union.mpr (.inr ((supp i).mpr
      ⟨fun h => m (Finset.mem_union.mpr (.inl h)),n⟩)))
  exact ⟨Finset.disjoint_left.mpr (fun i h k => ((supp i).mp k).1 h),
    fun i h => ⟨x,⟨mem,loc⟩,((supp i).mp h).2⟩⟩

theorem Joint.enlarged_of (h : Joint b P S J) (hu : u ≠ 0)
    (s : Kept b u P S) (n : J.Nonempty) :
    finrank F P < finrank F (localBlock b P S J) := by
  have inc : ((ruling u).domRestrict P).range ≤ localBlock b P S J := by
    apply le_inf (ruling_intoP u P)
    apply in_short
    rintro _ ⟨y,rfl⟩ i hi
    exact s y i (fun m => hi (Finset.mem_union.mpr (.inl m)))
  obtain ⟨i,hi⟩ := n
  obtain ⟨x,hx,nx⟩ := h.active i hi
  have strict : ((ruling u).domRestrict P).range < localBlock b P S J := by
    refine lt_of_le_of_ne inc ?_
    intro eq
    obtain ⟨y,rfl⟩ := (eq.symm ▸ hx : x ∈ ((ruling u).domRestrict P).range)
    exact nx (s y i (fun m => Finset.disjoint_left.mp h.disjoint m hi))
  have d := Submodule.finrank_lt_finrank_of_lt strict
  rw [LinearMap.finrank_range_of_inj (ruling_inj hu P)] at d
  exact d

theorem Joint.height_drop_of (h : Joint b P S J) (e : Exact a b c) (hu : u ≠ 0)
    (s : Kept b u P S) (n : J.Nonempty) :
    height (away c (S ∪ J)) ≤ 2 := by
  have inc : localBlock b P S J ≤ part b (S ∪ J) := inf_le_right
  have hd := (height_mono (show localBlock b P S J ≤ intoP P from inf_le_left)).trans
    (intoP_height P)
  have wd : 2 ≤ width (part b (S ∪ J)) := by
    by_contra! small
    have w : width (localBlock b P S J) ≤ 1 := (width_mono inc).trans (Nat.le_of_lt_succ small)
    have lim := (rectangle _).trans (Nat.mul_le_mul w hd)
    rw [one_mul] at lim
    exact not_le.mpr (h.enlarged_of hu s n) lim
  have sum := behind e.cycle.cycle (off_fit c (S ∪ J)) (inside_fit b (S ∪ J))
    (fun _ m => Finset.mem_compl.mp m)
  unfold part at wd
  omega

theorem Joint.height_drop (h : Joint b P S J) (e : Exact a b c) (hu : u ≠ 0)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (n : J.Nonempty) :
    height (away c (S ∪ J)) ≤ 2 :=
  Joint.height_drop_of h e hu (on_actual s) n
end

-- EarlyLoss
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

/-- Rank of the labels on J after shortening on S. -/
def loss (a : M →ₗ[F] (I → F)) (S J : Finset I) :=
  finrank F (project a (away a S) J).range

variable {J : Finset I}

theorem loss_eq (a : M →ₗ[F] (I → F)) (S J : Finset I) :
    loss a S J + finrank F (away a (S ∪ J)) = finrank F (away a S) := by
  have eq : away a S ⊓ away a J = away a (S ∪ J) := by
    ext x
    constructor
    · rintro ⟨m,n⟩
      apply LinearMap.mem_ker.mpr
      ext i
      rcases Finset.mem_union.mp i.property with h|h
      · exact congrFun (LinearMap.mem_ker.mp m) ⟨i,h⟩
      · exact congrFun (LinearMap.mem_ker.mp n) ⟨i,h⟩
    · intro m
      constructor
      · exact LinearMap.mem_ker.mpr (funext fun i =>
          congrFun (LinearMap.mem_ker.mp m) ⟨i,Finset.mem_union.mpr (.inl i.property)⟩)
      · exact LinearMap.mem_ker.mpr (funext fun i =>
          congrFun (LinearMap.mem_ker.mp m) ⟨i,Finset.mem_union.mpr (.inr i.property)⟩)
  rw [← eq]
  exact project_balance _ _ _

theorem loss_le (c : M →ₗ[F] (I → F)) (S J : Finset I) :
    loss c S J ≤ finrank F ((readAt J).comp c).range := by
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  exact ⟨x.val,rfl⟩

variable [Fintype I]

theorem local_cancel (e : Exact a b c) (left : P ≤ orth (away a S))
    (x : localBlock b P S J) (y : away a S) (z : M) :
    tri (project b (localBlock b P S J) J x) (project a (away a S) J y)
      ((readAt J).comp c z) = 0 := by
  let r (i : I) := a y.val i * b x.val i * c z i
  have vanish : trABC y.val x.val z = 0 := by
    obtain ⟨v,hv⟩ := x.property.1
    let w (j : Fin 4) : orth (away a S) := ⟨(v j).val,left (v j).property⟩
    have eq : pack (away a S) w = x.val := hv
    rw [trace_cycle,← eq]
    exact Costing.vanish _ y w z
  calc
    _ = ∑ i : J, r i := by
      apply Finset.sum_congr rfl
      intro i _
      change b x.val i * a y.val i * c z i = a y.val i * b x.val i * c z i
      rw [mul_comm (b _ _)]
    _ = ∑ i ∈ J, r i := (Finset.sum_subtype J (fun _ => Iff.rfl) r).symm
    _ = ∑ i, r i := by
      apply Finset.sum_subset (Finset.subset_univ J)
      intro i _ ni
      by_cases m : i ∈ S
      · have eq : a y.val i = 0 := congrFun (LinearMap.mem_ker.mp y.property) ⟨i,m⟩
        simp [r,eq]
      · have eq := inside_fit b (S ∪ J) x.val x.property.2 i
          (fun f => (Finset.mem_union.mp f).elim m ni)
        simp [r,eq]
    _ = 0 := (e _ _ _).symm.trans vanish

theorem Joint.rank_bound (h : Joint b P S J) (e : Exact a b c)
    (left : P ≤ orth (away a S)) :
    loss a S J + finrank F ((readAt J).comp c).range ≤ J.card := by
  have act (i : J) : ∃ x, project b (localBlock b P S J) J x i ≠ 0 := by
    obtain ⟨x,m,n⟩ := h.active _ i.property
    exact ⟨⟨x,m⟩,n⟩
  exact (rank_pair _ _ _ act (local_cancel e left)).trans_eq (Fintype.card_coe _)

/-- The two support inequalities for a nonempty joint support J.
The residual A-space lies in width two when the ruling is a plane. -/
theorem Joint.losses_of (h : Joint b P S J) (e : Exact a b c) (hu : u ≠ 0)
    (s : Kept b u P S)
    (left : P ≤ orth (away a S)) (dim : finrank F P = 2) (n : J.Nonempty) :
    width (away a (S ∪ J)) ≤ 2 ∧ height (away c (S ∪ J)) ≤ 2 ∧
    loss a S J + finrank F (away a (S ∪ J)) = finrank F (away a S) ∧
    finrank F (away c S) + loss a S J ≤ J.card + finrank F (away c (S ∪ J)) := by
  have d : width (away a S) + finrank F P ≤ 4 :=
    (Nat.add_le_add_left (Submodule.finrank_mono left) _).trans_eq (dims _)
  rw [dim] at d
  have w : width (away a S) ≤ 2 := by omega
  refine ⟨(width_mono (off_le a Finset.subset_union_left)).trans w,
    h.height_drop_of e hu s n,loss_eq a S J,?_⟩
  have rank := (Nat.add_le_add_left (loss_le c S J) _).trans (h.rank_bound e left)
  have d := loss_eq c S J
  omega

theorem Joint.losses (h : Joint b P S J) (e : Exact a b c) (hu : u ≠ 0)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (dim : finrank F P = 2) (n : J.Nonempty) :
    width (away a (S ∪ J)) ≤ 2 ∧ height (away c (S ∪ J)) ≤ 2 ∧
    loss a S J + finrank F (away a (S ∪ J)) = finrank F (away a S) ∧
    finrank F (away c S) + loss a S J ≤ J.card + finrank F (away c (S ∪ J)) :=
  Joint.losses_of h e hu (on_actual s) (ruling_neighbours e hu (P:=P) (by omega) s).orthogonal dim n
end

-- EarlyWindow
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

/-- Support requirements for a plane block. -/
structure BlockLimits (d l : ℕ) : Prop where
  cap : d ≤ 8
  first : 1 ≤ d → 4 ≤ l
  second : 2 ≤ d → 8 ≤ l
  third : 3 ≤ d → 13 ≤ l
  fourth : 4 ≤ d → 19 ≤ l
  fifth : 5 ≤ d → 23 ≤ l
  sixth : 6 ≤ d → 27 ≤ l
  seventh : 7 ≤ d → 29 ≤ l
  eighth : 8 ≤ d → 32 ≤ l

def PlaneSupports (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ (H : Space) (T : Finset I), Fits a H T → (width H ≤ 2 ∨ height H ≤ 2) →
    BlockLimits (finrank F H) T.card

/-- If g labels lose rank r on a message support, the remaining two spaces
have dimensions d = g-r and e. The l remaining positions satisfy l ≤ 14+d+e. -/
def Residual (g r l : ℕ) : Prop :=
  ∃ d e : ℕ, r + d = g ∧ BlockLimits d l ∧ BlockLimits e l ∧ l ≤ 14 + d + e

theorem Residual.max {g r l : ℕ} (h : Residual g r l) : l ≤ 24 := by
  obtain ⟨d,e,_,p,q,b⟩ := h
  obtain ⟨a,_,_,_,_,_,a6,a7,a8⟩ := p
  obtain ⟨c,_,_,_,_,_,c6,c7,c8⟩ := q
  omega

variable [Fintype I] {J : Finset I}

theorem Joint.residual_of (h : Joint b P S J) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (s : Kept b u P S) (left : P ≤ orth (away a S))
    (dim : finrank F P = 2) (ne : J.Nonempty)
    (budget : 28 ≤ S.card + finrank F (away a S) + finrank F (away c S))
    (pa : PlaneSupports a) (pc : PlaneSupports c) :
    Residual (finrank F (away a S)) (loss a S J) (S ∪ J)ᶜ.card := by
  obtain ⟨w,ht,eq,ineq⟩ := h.losses_of e hu s left dim ne
  refine ⟨_,_,eq,pa _ _ (off_fit a _) (.inl w),pc _ _ (off_fit c _) (.inr ht),?_⟩
  rw [Finset.card_compl,Finset.card_union_of_disjoint h.disjoint]
  omega

theorem Joint.distance {g r : ℕ} (h : Joint b P S J) (res : Residual g r (S ∪ J)ᶜ.card) :
    Sᶜ.card ≤ J.card + 24 := by
  have cap := res.max
  rw [Finset.card_compl,Finset.card_union_of_disjoint h.disjoint] at cap
  rw [Finset.card_compl]
  omega
end

end Audit43.Binary.Eight.Early
end

-- EarlyLevels
/-! The numerical support iteration with ruling bounds 4,8,17,22. -/
namespace Audit43.Binary.Eight.Early

structure Level where
  three : ℕ
  four : ℕ
  five : ℕ
  six : ℕ
  seven : ℕ
  eight : ℕ

def Level.allows (x : Level) (d l : ℕ) : Prop :=
  d ≤ 8 ∧ (1 ≤ d → 4 ≤ l) ∧ (2 ≤ d → 8 ≤ l) ∧
  (3 ≤ d → x.three ≤ l) ∧ (4 ≤ d → x.four ≤ l) ∧
  (5 ≤ d → x.five ≤ l) ∧ (6 ≤ d → x.six ≤ l) ∧
  (7 ≤ d → x.seven ≤ l) ∧ (8 ≤ d → x.eight ≤ l)

def Layer (x : Level) {I : Type} (a : Costing.M →ₗ[F] (I → F)) : Prop :=
  ∀ (H : Costing.Space) (T : Finset I), Fits a H T →
    (Costing.width H ≤ 2 ∨ Costing.height H ≤ 2) →
    x.allows (Module.finrank F H) T.card

/-- d is the dimension and w the wide span. The other span is exactly two. -/
def Rate (d w k : ℕ) : Prop :=
  2 ≤ w ∧ w ≤ 4 ∧ 3 ≤ d ∧ d ≤ 2*w ∧ 12 ≤ k ∧
  (4 ≤ d → 14 ≤ k) ∧ (4 ≤ d → 3 ≤ w → 16 ≤ k) ∧
  (5 ≤ d → 18 ≤ k) ∧ (5 ≤ d → 4 ≤ w → 20 ≤ k) ∧
  (6 ≤ d → 20 ≤ k) ∧ (6 ≤ d → 4 ≤ w → 22 ≤ k) ∧
  (7 ≤ d → 24 ≤ k) ∧ (8 ≤ d → 26 ≤ k)

/-- For the opposite block the short span is bounded by 4-w. -/
def Opposite (x : Level) (w p l : ℕ) : Prop :=
  p ≤ 4*(4-w) ∧ x.allows p l ∧
  (3 ≤ w → 3 ≤ p → 17 ≤ l) ∧ (3 ≤ w → 4 ≤ p → 22 ≤ l)

def Evolves (x y : Level) : Prop :=
  ∀ d w k p q m l, Rate d w k → Opposite x 2 p l → Opposite x w q l →
    m + l ≤ 42 → k + 32 ≤ m + (8 + p) + (4*w + q) → y.allows d m

def start : Level := ⟨12,14,18,20,24,26⟩
def afterFirst : Level := ⟨12,14,20,24,28,32⟩
def two : Level := ⟨13,18,22,25,28,32⟩
def done : Level := ⟨13,19,23,27,29,32⟩

def Level.cap (x : Level) (l : ℕ) : ℕ :=
  if x.eight ≤ l then 8 else if x.seven ≤ l then 7 else if x.six ≤ l then 6
  else if x.five ≤ l then 5 else if x.four ≤ l then 4 else if x.three ≤ l then 3
  else if 8 ≤ l then 2 else if 4 ≤ l then 1 else 0

def ceiling (x : Level) (w l : ℕ) : ℕ :=
  if w = 2 then x.cap l else if w = 3 then
    (if 22 ≤ l then 4 else if 17 ≤ l then 3 else if 8 ≤ l then 2 else if 4 ≤ l then 1 else 0)
  else 0

def minCost (d w : ℕ) : ℕ :=
  if 8 ≤ d then 26 else if 7 ≤ d then 24 else
  if 6 ≤ d then (if w = 4 then 22 else 20) else
  if 5 ≤ d then (if w = 4 then 20 else 18) else
  if 4 ≤ d then (if w = 2 then 14 else 16) else 12

theorem cost_bound {d w k : ℕ} (r : Rate d w k) : minCost d w ≤ k := by
  unfold Rate at r
  unfold minCost
  split_ifs <;> omega

theorem Level.cap_bound {x : Level} {d l n : ℕ} (h : x.allows d l) (le : l ≤ n) :
    d ≤ x.cap n := by
  unfold Level.allows at h
  unfold Level.cap
  split_ifs <;> omega

theorem opposite_bound {x : Level} {w p l n : ℕ} (h : Opposite x w p l) (lo : 2 ≤ w)
    (le : l ≤ n) : p ≤ ceiling x w n := by
  obtain ⟨k,s,a,b⟩ := h
  unfold ceiling
  by_cases q : w = 2
  · rw [ite_eq_left q]; exact Level.cap_bound s le
  rw [ite_eq_right q]
  have due := s.2.1
  have two := s.2.2.1
  split_ifs <;> omega

instance (x : Level) (d l : ℕ) : Decidable (x.allows d l) := by unfold Level.allows; infer_instance

def scan (x y : Level) : Bool :=
  (List.range 43).all fun m => (List.range 3).all fun i => (List.range 6).all fun j =>
    let w := 2+i
    let d := 3+j
    decide (d ≤ 2*w → minCost d w + 32 ≤ m + (8 + ceiling x 2 (42-m)) +
      (4*w + ceiling x w (42-m)) → y.allows d m)

theorem checked {x y : Level} (h : scan x y = true) : Evolves x y := by
  intro d w k p q m l r s t n pay
  have lo := r.1
  have hi := r.2.1
  have dd := r.2.2.1
  have up := r.2.2.2.1
  have cost := cost_bound r
  have p' := opposite_bound s (le_refl 2) (show l ≤ 42-m by omega)
  have q' := opposite_bound t lo (show l ≤ 42-m by omega)
  have hs := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h m
    (List.mem_range.mpr (by omega))) (w-2) (List.mem_range.mpr (by omega))) (d-3)
    (List.mem_range.mpr (by omega))
  dsimp only at hs
  rw [Nat.add_sub_of_le lo,Nat.add_sub_of_le dd] at hs
  exact of_decide_eq_true hs up (by omega)

theorem first_step : Evolves start afterFirst := checked (by decide +kernel)
theorem second_step : Evolves afterFirst two := checked (by decide +kernel)
theorem third_step : Evolves two done := checked (by decide +kernel)

end Audit43.Binary.Eight.Early

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset

-- GrowthRows
section
namespace GrowthProof
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K]

abbrev PairRows (R : Type) := Bool × Fin 4 → R

def rows (H : Space) (f : Bool → V) : H →ₗ[F] PairRows F :=
  LinearMap.pi fun p => (LinearMap.proj p.2).comp ((rowAction (f p.1)).domRestrict H)

theorem two_rows (ht : height H = 2) :
    ∃ f : Bool → V, Function.Injective (rows H f) := by
  obtain ⟨s,_,size,bij⟩ := information (Out H).subtype _ (all_detect (Out H).injective_subtype)
  rw [out_dim,ht] at size
  obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp size
  let f : Bool → V := fun p => if p then unit j else unit i
  have read (z : H) (u : Bool) (k : Fin 4) :
      rows H f z (u,k) = z.val (if u then j else i) k := by
    change ∑ l, f u l * z.val l k = _
    cases u <;> simp [f,unit]
  refine ⟨f,?_⟩
  intro x y e
  have col (k : Fin 4) : mv x.val (unit k) = mv y.val (unit k) := by
    have eq : (⟨_,values H x (unit k)⟩ : Out H) = ⟨_,values H y (unit k)⟩ := by
      apply bij.1
      funext ⟨l,hl⟩
      change mv x.val (unit k) l = mv y.val (unit k) l
      rw [Costing.entry,Costing.entry]
      simp only [mem_insert,mem_singleton] at hl
      rcases hl with rfl|rfl
      · exact (read x false k).symm.trans ((congrFun e (false,k)).trans (read y false k))
      · exact (read x true k).symm.trans ((congrFun e (true,k)).trans (read y true k))
    exact congrArg Subtype.val eq
  apply Subtype.ext
  ext l k
  have m := col k
  rw [Costing.entry,Costing.entry] at m
  exact congrFun m l

def select (R : Type) [Field R] (p : Bool) : PairRows R →ₗ[R] (Fin 4 → R) :=
  LinearMap.pi fun j => LinearMap.proj (p,j)

theorem row_space (f : Bool → V) (p : Bool) {z : PairRows K}
    (hz : z ∈ extend K (rows H f).range) : select K p z ∈ extend K (Out (rev H)) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
    have mem : rowAction (f p) x.val ∈ Out (rev H) := by
      have m := values (rev H) ((turn H).symm x) (f p)
      have eq : mv (transpose4 x.val) (f p) = rowAction (f p) x.val := by
        ext i
        simp [mv,transpose4,rowAction,mul_comm]
      exact eq ▸ (show mv (transpose4 x.val) (f p) ∈ Out (rev H) from m)
    exact Submodule.subset_span ⟨_,mem,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ x y => rw [map_add]; exact Submodule.add_mem _ x y
  | smul r _ _ x => rw [map_smul]; exact Submodule.smul_mem _ _ x

omit [Algebra F K] in
theorem picks {E : Type} [AddCommGroup E] [Module K E]
    {R : E →ₗ[K] (Fin 4 → K)} (det : Function.Injective R) {d : ℕ} (dimK : d ≤ finrank K E) :
    ∃ (p : Fin d → Fin 4) (x : Fin d → E), ∀ i j, R (x i) (p j) = if j = i then 1 else 0 := by
  obtain ⟨s,_,size,bij⟩ := information R _ (all_detect det)
  let q : Fin d → s := fun i => (Fintype.equivFin s).symm (Fin.castLE
    (show d ≤ Fintype.card s by rw [Fintype.card_coe,size]; exact dimK) i)
  have qi : Function.Injective q := (Fintype.equivFin s).symm.injective.comp
    (fun _ _ e => Fin.ext (congrArg (fun j : Fin (Fintype.card s) => j.val) e))
  have ex (i : Fin d) : ∃ y : E, ∀ j, R y (q j) = if j = i then 1 else 0 := by
    obtain ⟨y,ey⟩ := bij.2 (fun j => if j = q i then 1 else 0)
    refine ⟨y,fun j => ?_⟩
    have e := congrFun ey (q j)
    simpa only [qi.eq_iff,LinearMap.comp_apply,readAt_apply] using e
  choose x hx using ex
  exact ⟨fun i => q i,x,hx⟩

omit [Algebra F K] in
theorem pair_selection (D : Submodule K (PairRows K)) (W : Submodule K (Fin 4 → K))
    (subspace : ∀ b, ∀ z ∈ D, select K b z ∈ W) (t : K) {d : ℕ}
    (big : finrank K W + d ≤ finrank K D) :
    ∃ (p : Fin d → Fin 4) (v : Fin d → PairRows K),
      (∀ i, v i ∈ D) ∧
      (∀ i j, v i (true,j) = t * v i (false,j)) ∧
      (∀ i j, v i (false,p j) = if j = i then 1 else 0) := by
  let A : D →ₗ[K] (Fin 4 → K) := (select K false).comp D.subtype
  let B : D →ₗ[K] (Fin 4 → K) := (select K true).comp D.subtype
  let T := B - t • A
  have sub : T.range ≤ W := by
    rintro _ ⟨z,rfl⟩
    exact W.sub_mem (subspace true _ z.property) (W.smul_mem t (subspace false _ z.property))
  have dimK : d ≤ finrank K T.ker := by
    have := Submodule.finrank_mono sub
    have := T.finrank_range_add_finrank_ker
    omega
  let Q := T.ker.map D.subtype
  have le : Q ≤ D := D.map_subtype_le _
  have rel (x : Q) (j : Fin 4) : x.val (true,j) = t * x.val (false,j) := by
    obtain ⟨x,⟨v,hv,rfl⟩⟩ := x
    have eq := congrFun (LinearMap.mem_ker.mp hv) j
    simp only [T,LinearMap.sub_apply,LinearMap.smul_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq
    exact sub_eq_zero.mp eq
  let R : Q →ₗ[K] (Fin 4 → K) := (select K false).comp Q.subtype
  have det : Function.Injective R := by
    intro x y eq
    apply Subtype.ext
    funext ⟨g,j⟩
    cases g
    · exact congrFun eq j
    · rw [rel x,rel y]
      exact congrArg (t * ·) (congrFun eq j)
  have dq : d ≤ finrank K Q := by
    unfold Q
    rw [Submodule.finrank_map_subtype_eq]
    exact dimK
  obtain ⟨p,x,hx⟩ := picks (R:=R) det dq
  exact ⟨p,fun i => (x i).val,fun i => le (x i).property,
    fun i => rel (x i),hx⟩

theorem row_pairs (f : Bool → V) (inj : Function.Injective (rows H f)) (t : K) {d : ℕ}
    (big : width H + d ≤ finrank F H) :
    ∃ (p : Fin d → Fin 4) (v : Fin d → PairRows K),
      (∀ i, v i ∈ extend K (rows H f).range) ∧
      (∀ i j, v i (true,j) = t * v i (false,j)) ∧
      (∀ i j, v i (false,p j) = if j = i then 1 else 0) := by
  apply pair_selection (extend K (rows H f).range) (extend K (Out (rev H)))
    (fun b _ m => row_space f b m) t
  rw [extend,extend,extension_dim,extension_dim,out_dim,height,rev_rev,
    LinearMap.finrank_range_of_inj inj]
  exact big

end GrowthProof
end

-- GrowthPairs
section
namespace GrowthProof
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

def embed (K : Type) [Field K] [Algebra F K] (x : I → F) : I → K :=
  fun i => algebraMap F K (x i)

def traceMap (K : Type) [Field K] [Algebra F K] (a : M →ₗ[F] (I → F)) :
    (I → K) →ₗ[K] (M → K) where
  toFun z x := ∑ i, z i * algebraMap F K (a x i)
  map_add' x y := by ext i; simp [add_mul,Finset.sum_add_distrib]
  map_smul' r x := by ext i; simp [Finset.mul_sum,mul_assoc]

def column (K : Type) [Field K] [Algebra F K] (b : M →ₗ[F] (I → F))
    (f : Bool → V) (p : Bool) (k : Fin 4) : I → K :=
  embed K (b (ruling (f p) (unit k)))

omit [CharP K 2] in
theorem paired (rep : Formula H h a b) (f : Bool → V) {z : PairRows K}
    (hz : z ∈ extend K (rows H f).range) :
    ∃ X : I → K, ∀ p k A, traceMap K a (X * column K b f p k) A =
      ∑ j, z (p,j) * algebraMap F K (A j k) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
    refine ⟨embed K (h x),fun p k A => ?_⟩
    have r := rep x A (ruling (f p) (unit k))
    rw [trace_ruling,Costing.entry] at r
    have v := congrArg (algebraMap F K) r
    simp only [map_sum,map_mul,tri] at v
    refine Eq.trans ?_ (v.symm.trans ?_)
    · apply sum_congr rfl
      intro i _
      simp only [Pi.mul_apply,column,embed]
      ac_rfl
    · apply sum_congr rfl
      intro i _
      exact mul_comm _ _
  | zero => exact ⟨0,by intros; simp⟩
  | add _ _ _ _ x y =>
    obtain ⟨X,hX⟩ := x
    obtain ⟨Y,hY⟩ := y
    refine ⟨X+Y,fun p k A => ?_⟩
    simp only [add_mul,map_add,Pi.add_apply,hX,hY,sum_add_distrib]
  | smul r _ _ x =>
    obtain ⟨X,hX⟩ := x
    refine ⟨r • X,fun p k A => ?_⟩
    simp only [smul_mul_assoc,map_smul,Pi.smul_apply,smul_eq_mul,hX,mul_sum,mul_assoc]

omit [CharP K 2] in
theorem embedded_square (x : F) : (algebraMap F K x)^2 = algebraMap F K x := by
  rw [← map_pow,show x^2 = x by revert x; decide]

theorem square_trace (a : M →ₗ[F] (I → F)) (Y : I → K) (w : I → F) (A : M) :
    traceMap K a (Y^2 * embed K w) A = (traceMap K a (Y * embed K w) A)^2 := by
  rw [← frobenius_def 2 (traceMap K a (Y * embed K w) A)]
  simp only [traceMap,LinearMap.coe_mk,AddHom.coe_mk,map_sum,Pi.mul_apply,
    Pi.pow_apply,embed,frobenius_def,mul_pow,embedded_square]

omit [CharP K 2] in
theorem width_flat (rep : Formula H h a b) : 4 * width H ≤ finrank F a.range := by
  have q := Costing.directions (K:=⊥) rep
  have v : width ⊥ = 0 := by
    have eq : orth ⊥ = ⊤ := by
      apply top_unique
      intro y _
      apply mem_orth.mpr
      intro x hx
      rw [show x = 0 from hx]
      ext j
      simp [mv]
    have d := dims ⊥
    rw [eq,finrank_top,vdim] at d
    omega
  rw [v,mul_zero,add_zero] at q
  exact q.trans (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

omit [CharP K 2] in
theorem room (rep : Formula H h a b) (W : Submodule K (I → K))
    (inc : W ≤ (traceMap K a).ker) : finrank K W + 4 * width H ≤ Fintype.card I := by
  let D := extend K a.range
  let c : K →ₗ[K] (I → K) := LinearMap.pi fun _ => LinearMap.id
  have zero (x : W) (y : I → K) (m : y ∈ D) : ∑ i, x.val i * y i = 0 := by
    induction m using Submodule.span_induction with
    | mem y my =>
      obtain ⟨_,⟨v,rfl⟩,rfl⟩ := my
      exact congrFun (LinearMap.mem_ker.mp (inc x.property)) v
    | zero => simp
    | add _ _ _ _ e f => simp only [Pi.add_apply,mul_add,sum_add_distrib,e,f,add_zero]
    | smul r _ _ e => simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (x.val _),
        ← mul_sum,e,mul_zero]
  have rank := rank_pair c W.subtype D.subtype (fun _ => ⟨1,one_ne_zero⟩) (by
    intro u x y
    change (∑ i, u * x.val i * y.val i) = 0
    simp_rw [mul_assoc,← mul_sum,zero x _ y.property,mul_zero])
  rw [Submodule.range_subtype,Submodule.range_subtype] at rank
  unfold D extend at rank
  rw [extension_dim] at rank
  exact (Nat.add_le_add_left (width_flat rep) _).trans rank

end GrowthProof
end

-- GrowthRig
section
namespace GrowthProof
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem prepared (rep : Formula H h a b) (ht : height H = 2) (t : K)
    (nt : t ≠ 0) (no : t ≠ 1) {d : ℕ} (big : width H + d ≤ finrank F H) :
    ∃ (X : Fin d → I → K) (B : Fin 4 → I → K)
      (Q : (I → K) →ₗ[K] (Fin d × Fin 4 → K)),
      (∀ j k, traceMap K a (X j * B k) = 0) ∧
      (∀ j k, Q (X j ^ 2 * B k) = Pi.single (j,k) 1) := by
  obtain ⟨f,inj⟩ := two_rows ht
  obtain ⟨p,v,m,rv,id⟩ := row_pairs f inj t big
  choose X x using fun i => paired rep f (m i)
  let B (k : Fin 4) := t • column K b f false k + column K b f true k
  let test (l : Fin d × Fin 4) := imageRuling (unit (p l.1)) (unit l.2)
  let project : (M → K) →ₗ[K] (Fin d × Fin 4 → K) :=
    LinearMap.pi (fun l => LinearMap.proj (test l))
  let Q := (t + t^2)⁻¹ • project.comp (traceMap K a)
  refine ⟨X,B,Q,?_,?_⟩
  · intro j k
    ext A
    simp only [B,mul_add,mul_smul_comm,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,x,rv,mul_sum,mul_assoc,CharTwo.add_self_eq_zero,Pi.zero_apply]
  have nz : t + t^2 ≠ 0 := by
    intro zero
    have e : t^2 = t := (eq_neg_of_add_eq_zero_right zero).trans (CharTwo.neg_eq _)
    apply no
    apply mul_left_cancel₀ nt
    rw [← sq,e,mul_one]
  have out (j i : Fin d) (k l : Fin 4) (s : Bool) :
      traceMap K a (X j ^ 2 * column K b f s k) (test (i,l)) =
        if l = k then v j (s,p i)^2 else 0 := by
    unfold column
    rw [square_trace]
    change (traceMap K a (X j * column K b f s k) (test (i,l)))^2 = _
    rw [x]
    by_cases e : l = k <;> simp [test,imageRuling,unit,e,Ne.symm]
  intro j k
  ext ⟨i,l⟩
  change (t+t^2)⁻¹ * traceMap K a (X j^2 * B k) (test (i,l)) = _
  simp only [B,mul_add,mul_smul_comm,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,out,rv,id,Pi.single_apply,Prod.mk.injEq]
  by_cases e : i = j <;> by_cases r : l = k <;> simp [e,r]
  rw [← mul_add,inv_mul_cancel₀ nz]

end GrowthProof
end

end Audit43.Binary.Eight.Early
end

-- GrowthPairBound
/-! Two commuting maps. Modulo a space of dimension at least four,
a first gain of at most three adds at most four dimensions from squares. -/
noncomputable section
namespace Audit43.Growth
open Module

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    {V W : Submodule K E} {a b : E →ₗ[K] E}

private theorem mixed_pair (i : V ≤ W) (A : V.map a ≤ W) (B : V.map b ≤ W) (h : Commute a b) :
    finrank K ↥(W ⊔ (V.map a).map a ⊔ (V.map b).map b) + finrank K V +
      finrank K ↥(V ⊔ V.map a) ≤ 3 * finrank K W := by
  have s : (V ⊔ V.map a : Submodule K E).map b ≤ W ⊔ W.map a := by
    rw [Submodule.map_sup]
    exact sup_le (B.trans le_sup_left) ((commute_map h B).trans le_sup_right)
  have m := bound i A
  have n := bound (sup_le i A) s
  have p := Submodule.finrank_mono (sup_le_sup
    (sup_le_sup (le_refl W) (Submodule.map_mono (f:=a) A))
      (Submodule.map_mono (f:=b) B))
  omega

theorem pair_growth (i : V ≤ W) (A : V.map a ≤ W) (B : V.map b ≤ W) (h : Commute a b)
    (v : 4 ≤ finrank K V) :
    (finrank K W ≤ 5 → finrank K ↥(W ⊔ (V.map a).map a ⊔ (V.map b).map b) ≤ 7) ∧
    (finrank K W ≤ 7 → finrank K ↥(W ⊔ (V.map a).map a ⊔ (V.map b).map b) ≤ 11) := by
  have u := mixed_pair i A B h
  have t := mixed_pair i B A h.symm
  rw [sup_right_comm W] at t
  have p := square_bound A
  have q := square_bound (B.trans (le_sup_left (b:=(V.map a).map a)))
  have lo := Submodule.finrank_mono (show V ≤ V ⊔ V.map a from le_sup_left)
  omega

end Audit43.Growth
end

-- GrowthPairOutput
/-! Normalize on the union of the supports of the selected rows. Multiplying
the initial column space by the normalizer handles any inactive positions. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.GrowthProof
open Module Rect Finset
open scoped Classical

variable {I K : Type} [Field K] [Fintype I] {d : ℕ} {X : Fin d → I → K} {B : Fin 4 → I → K}
    {Q : (I → K) →ₗ[K] (Fin d × Fin 4 → K)}
    {u : I → K} {j₀ j₁ j₂ : Fin d} {l r : K}

omit [Fintype I] in
theorem cancel (x u B : I → K) (h : ∀ i, u i = 0 → x i = 0) :
    (x / u) * (u * B) = x * B := by
  ext i
  simp only [Pi.mul_apply,Pi.div_apply,← mul_assoc]
  by_cases z : u i = 0
  · rw [h i z,zero_div,zero_mul]
  rw [div_mul_cancel₀ _ z]

theorem dim_start (paid : ∀ j k, Q (X j ^ 2 * B k) = Pi.single (j,k) 1)
    (cover : ∀ i, u i = 0 → X j₀ i = 0) :
    4 ≤ finrank K (words ⊥ fun k => u * B k) := by
  let V := words ⊥ fun k => u * B k
  let C : (Fin d × Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
    LinearMap.pi fun k => LinearMap.proj (j₀,k)
  let L := C.comp (Q.comp (times (X j₀) |>.comp (times (X j₀ / u))))
  have sur : Function.Surjective (L.domRestrict V) := by
    apply single_surjective
    intro k
    refine ⟨⟨u * B k,words_mem _ _ k⟩,?_⟩
    change C (Q (X j₀ * ((X j₀/u) * (u * B k)))) = _
    rw [cancel _ _ _ cover,← mul_assoc,← sq,paid]
    ext i
    simp [C,Pi.single_apply]
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_surjective sur

abbrev pairStep (V : Submodule K (I → K)) (x y : I → K) :=
  V ⊔ V.map (times x) ⊔ V.map (times y)

abbrev pairPure (V : Submodule K (I → K)) (x y : I → K) :=
  pairStep V x y ⊔ (V.map (times x)).map (times x) ⊔ (V.map (times y)).map (times y)

theorem dim_finish [CharP K 2] (paid : ∀ j k, Q (X j ^ 2 * B k) = Pi.single (j,k) 1)
    (cover : ∀ i, u i = 0 → ∀ j, X j i = 0)
    (all : ∀ j, j = j₀ ∨ j = j₁ ∨ j = j₂) (eq : u = X j₀ + l • X j₁ + r • X j₂) :
    4 * d ≤ finrank K (pairPure (words ⊥ fun k => u * B k) (X j₁/u) (X j₂/u)) := by
  let V := words ⊥ fun k => u * B k
  let Z := pairPure V (X j₁/u) (X j₂/u)
  let L := Q.comp (times u)
  have sur : Function.Surjective (L.domRestrict Z) := by
    apply single_surjective
    rintro ⟨j,k⟩
    have v : u * B k ∈ V := words_mem _ _ k
    have inc : V ≤ Z := le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left))
    have step (i : Fin d) (m : (V.map (times (X i/u))).map (times (X i/u)) ≤ Z) :
        X i ^ 2 * B k ∈ Z.map (times u) := by
      refine ⟨_,m ⟨_,⟨_,v,rfl⟩,rfl⟩,?_⟩
      change u * ((X i/u) * ((X i/u) * (u * B k))) = _
      have z : ∀ t, u t = 0 → X i t = 0 := fun t e => cover t e i
      rw [cancel _ _ _ z,mul_left_comm,cancel _ _ _ z,← mul_assoc,← sq]
    have h₁ := step j₁ (le_sup_right.trans le_sup_left)
    have h₂ := step j₂ le_sup_right
    have target : X j ^ 2 * B k ∈ Z.map (times u) := by
      rcases all j with rfl|rfl|rfl
      · have m : u^2 * B k ∈ Z.map (times u) := ⟨_,inc v,by change u * _ = _; rw [sq,mul_assoc]⟩
        have eq' : u^2 = X j ^ 2 + l^2 • X j₁ ^ 2 + r^2 • X j₂ ^ 2 := by
          rw [eq,scale_sq,scale_sq]
        rw [eq',add_mul,add_mul,smul_mul_assoc,smul_mul_assoc] at m
        exact (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h₁)).mp
          ((Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h₂)).mp m)
      · exact h₁
      · exact h₂
    obtain ⟨z,hz,ez⟩ := target
    exact ⟨⟨z,hz⟩,(congrArg Q ez).trans (paid j k)⟩
  have bound := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,mul_comm] at bound
  exact bound

end Audit43.Binary.Eight.Early.GrowthProof
end

-- EarlyGrowth
noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset

namespace GrowthProof
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem from_products [Infinite K] (rep : Formula H h a b) {d : ℕ}
    (X : Fin d → I → K) (B : Fin 4 → I → K)
    (Q : (I → K) →ₗ[K] (Fin d × Fin 4 → K))
    (blank : ∀ j k, traceMap K a (X j * B k) = 0)
    (paid : ∀ j k, Q (X j ^ 2 * B k) = Pi.single (j,k) 1)
    (j₀ j₁ j₂ : Fin d) (all : ∀ j, j = j₀ ∨ j = j₁ ∨ j = j₂) :
    (d = 2 → 4 * width H + 6 ≤ Fintype.card I) ∧
    (d = 3 → 4 * width H + 8 ≤ Fintype.card I) := by
  obtain ⟨l,hl⟩ := avoid (X j₀) (X j₁)
  obtain ⟨r,hr⟩ := avoid (X j₀ + l • X j₁) (X j₂)
  let u := X j₀ + l • X j₁ + r • X j₂
  have cover (i) (h : u i = 0) (j) : X j i = 0 := by
    obtain ⟨e,z⟩ := hr i h
    obtain ⟨x,y⟩ := hl i e
    rcases all j with rfl|rfl|rfl <;> assumption
  let V := words ⊥ fun k => u * B k
  let W := pairStep V (X j₁/u) (X j₂/u)
  let Z := pairPure V (X j₁/u) (X j₂/u)
  have dv : 4 ≤ finrank K V := dim_start paid (fun i h => cover i h j₀)
  have dz : 4 * d ≤ finrank K Z := dim_finish paid cover all rfl
  have inc : V ≤ (traceMap K a).ker := by
    unfold V words
    rw [bot_sup_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [u,add_mul,smul_mul_assoc,map_add,map_smul,blank,smul_zero,add_zero]
  have step (j) : V.map (times (X j/u)) ≤ (traceMap K a).ker := by
    apply Submodule.map_le_iff_le_comap.mpr
    unfold V words
    rw [bot_sup_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change traceMap K a ((X j/u) * (u * B k)) = 0
    rw [cancel _ _ _ (fun i h => cover i h j),blank]
  have size : finrank K W + 4 * width H ≤ Fintype.card I :=
    room rep W (sup_le (sup_le inc (step j₁)) (step j₂))
  have grow : (finrank K W ≤ 5 → finrank K Z ≤ 7) ∧ (finrank K W ≤ 7 → finrank K Z ≤ 11) :=
    Growth.pair_growth (le_sup_left.trans le_sup_left) (le_sup_right.trans le_sup_left)
      le_sup_right (times_comm _ _) dv
  omega

theorem bound [Infinite K] (rep : Formula H h a b) (ht : height H = 2) (t : K)
    (nt : t ≠ 0) (no : t ≠ 1) {d : ℕ} (big : width H + d ≤ finrank F H)
    (j₀ j₁ j₂ : Fin d) (all : ∀ j, j = j₀ ∨ j = j₁ ∨ j = j₂) :
    (d = 2 → 4 * width H + 6 ≤ Fintype.card I) ∧
    (d = 3 → 4 * width H + 8 ≤ Fintype.card I) := by
  obtain ⟨X,B,Q,blank,paid⟩ := prepared rep ht t nt no big
  exact from_products rep X B Q blank paid j₀ j₁ j₂ all

end GrowthProof

/-- Two independent mixed rows already force six terms above the width bound. -/
theorem growth_two (H : Space) (ht : height H = 2) (dim : width H + 2 ≤ finrank F H) :
    Cost H (4 * width H + 6) := by
  intro I inst h a b rep
  let K := RatFunc F
  let : Infinite K := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨t,out⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have nt : t ≠ 0 := fun q => out (by simp [q])
  have no : t ≠ 1 := fun q => out (by simp [q])
  exact (GrowthProof.bound (show Formula H h a b from rep) ht t nt no dim 0 1 1 (by decide)).1 rfl

/-- Three independent mixed rows force eight terms above the width bound. -/
theorem growth_three (H : Space) (ht : height H = 2) (dim : width H + 3 ≤ finrank F H) :
    Cost H (4 * width H + 8) := by
  intro I inst h a b rep
  let K := RatFunc F
  let : Infinite K := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨t,out⟩ := Infinite.exists_notMem_finset ({0,1} : Finset K)
  have nt : t ≠ 0 := fun q => out (by simp [q])
  have no : t ≠ 1 := fun q => out (by simp [q])
  exact (GrowthProof.bound (show Formula H h a b from rep) ht t nt no dim 0 1 2 (by decide)).2 rfl

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne
open scoped Classical

-- EarlyFull
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

variable [Fintype I] {T J : Finset I}

/-- The estimates persist if we remove extra positions where the small
neighbour vanishes. The large neighbour is recomputed after removal. -/
theorem Along.enlarge (h : Along a c u P S) (st : S ⊆ T) (fit : Fits a (away a S) Tᶜ) :
    away a T = away a S ∧ Along a c u P T := by
  have eq := le_antisymm (off_le a st) (in_away fit)
  have ht := h.shorten st
  refine ⟨eq,?_⟩
  constructor
  · rw [eq]; exact h.orthogonal
  · exact (off_le c st).trans h.killed
  · rw [eq]; exact h.small_width
  · exact (height_mono (off_le c st)).trans h.large_height
  · rw [eq]; exact h.small_dim
  · exact (Submodule.finrank_mono (off_le c st)).trans h.large_dim
  · rw [eq]; exact ht.2
  · exact h.support_lb.trans (Finset.card_le_card st)

theorem Along.actual (h : Along a c u P S) (t : IsSupport (a.domRestrict (away a S)) T) :
    S ⊆ Tᶜ ∧ away a Tᶜ = away a S ∧ Along a c u P Tᶜ := by
  have st : S ⊆ Tᶜ := by
    intro i hi
    apply Finset.mem_compl.mpr
    intro m
    obtain ⟨x,n⟩ := (t i).mp m
    exact n (congrFun (LinearMap.mem_ker.mp x.property) ⟨i,hi⟩)
  exact ⟨st,h.enlarge st (by rw [compl_compl]; exact fun x hx => on_actual t ⟨x,hx⟩)⟩

/-- The full eight-dimensional small neighbour on its actual list T. -/
structure FullCase (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (T : Finset I) : Prop where
  plane : finrank F P = 2
  kept : Kept b u P Tᶜ
  estimates : Along a c u P Tᶜ
  full : finrank F (part a T) = 8
  low : 32 ≤ T.card
  high : T.card ≤ 34
  large : T.card ≤ finrank F (part c T) + 22
  height_eq : height (part c T) = 3
  six : finrank F (messages b P Tᶜ).range = 6

theorem full_case (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (dp : finrank F P = 2) (pa : PlaneSupports a) (g : finrank F (away a S) = 8)
    (t : IsSupport (a.domRestrict (away a S)) T) : FullCase a b c u P T := by
  obtain ⟨st,eq,h⟩ := (ruling_neighbours e hu (P:=P) (by omega) s).actual t
  have g' : finrank F (part a T) = 8 := by rw [part,eq,g]
  have w : width (part a T) ≤ 2 := by
    have m := h.small_width
    rw [dp] at m
    unfold part
    omega
  have low := (pa _ T (inside_fit a T) (.inl w)).eighth g'.ge
  have high : T.card ≤ 34 := by
    have m := h.support_lb
    rw [Finset.card_compl,dp] at m
    omega
  have large : T.card ≤ finrank F (part c T) + 22 := by
    have m := h.budget
    rw [Finset.card_compl,eq,g] at m
    have := Finset.card_le_univ T
    unfold part
    omega
  have ht : height (part c T) = 3 := by
    have m := (rectangle (part c T)).trans (Nat.mul_le_mul_right _ (area _).1)
    have cap : height (part c T) ≤ 3 := h.large_height
    omega
  have six := messages_dim_of e hu (kept_of_subset s st) ht.ge
  rw [dp] at six
  exact ⟨dp,kept_of_subset s st,h,g',low,high,large,ht,six⟩
end

-- EarlyPivotCost
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

variable [Fintype I] {H : Space} {k : ℕ}

/-- Both losses may be counted on an actual support. -/
theorem actual_cost (e : Exact a b c) (p : Cost H k) (s : IsSupport (a.domRestrict H) S) :
    k + 32 ≤ S.card + (4 * width H + finrank F (away b S)) +
      (4 * height H + finrank F (away c S)) := by
  have fit : Fits a H S := fun x hx => on_actual s ⟨x,hx⟩
  have := pay_pair e.cycle s p
  have := exact_charge e fit
  have := exact_charge_right e fit
  omega

/-- On a containing support, count either of the two losses separately. -/
theorem containing_cost (e : Exact a b c) (p : Cost H k) (s : Fits a H S) :
    k + 16 ≤ S.card + 4 * width H + finrank F (away b S) ∧
    k + 16 ≤ S.card + 4 * height H + finrank F (away c S) := by
  obtain ⟨T,t,st⟩ := trim s
  have fit : Fits a H T := fun x hx => on_actual t ⟨x,hx⟩
  have := pay_pair e.cycle t p
  have := exact_charge e fit
  have := exact_charge_right e fit
  have := grow_off b st
  have := grow_off c st
  omega

theorem neighbour_caps (e : Exact a b c) (fit : Fits a H S) :
    height (away b S) + width H ≤ 4 ∧ height H + width (away c S) ≤ 4 :=
  ⟨behind e.cycle (off_fit b S) fit (fun _ m => Finset.mem_compl.mp m),
    behind e fit (off_fit c S) (fun _ m f => Finset.mem_compl.mp f m)⟩
end

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Growth
open Module

-- GrowthCommon
/-! A first kernel of dimension one in the quotient still forces a common kernel. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W L : Submodule K E} {a b c : E →ₗ[K] E}

omit [FiniteDimensional K E] in
theorem hits_first (ab : Commute a b) (av : V₁ = V ⊔ V.map a)
    (_i : V ≤ W) (bw : V.map b ≤ W) :
    (V ⊓ V.comap a : Submodule K E).map b ≤ W ⊓ W.comap a ∧
    V₁.map b ≤ W ⊔ W.map a := by
  constructor
  · rintro _ ⟨x,m,rfl⟩
    refine ⟨bw ⟨x,m.1,rfl⟩,Submodule.mem_comap.mpr ?_⟩
    rw [swap ab]
    exact bw ⟨a x,m.2,rfl⟩
  rw [av,Submodule.map_sup]
  exact sup_le (bw.trans le_sup_left) ((commute_map ab bw).trans le_sup_right)

theorem intersection_small {A B : Submodule K E}
    (v : V ≤ A) (w : V ≤ B) (d : finrank K A ≤ finrank K V + 1) (n : ¬ A ≤ B) :
    A ⊓ B = V := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf v w)
  by_contra! h
  have eq : A ⊓ B = A := Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact n (inf_eq_left.mp eq)

theorem common_case (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (d₂ : finrank K V₂ = finrank K V₁ + 1)
    (d₃ : finrank K W = finrank K V₂ + 1)
    (cap : finrank K (W ⊓ W.comap a : Submodule K E) ≤ finrank K V + 1)
    (ta : V₁ ⊓ W.comap a = V)
    (tb : W ⊓ (W ⊔ W.map a : Submodule K E).comap b = V₁) :
    ∀ x ∈ V, a x ∈ V → b x ∈ V ∧ c x ∈ V := by
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bV : V.map b ≤ V₂ := by rw [bv]; exact le_sup_right
  have bW := bV.trans inc''
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  let Q := W ⊓ W.comap a
  have vq : V ≤ Q := le_inf i (Submodule.map_le_iff_le_comap.mp aW)
  have fst : Q ⊓ V₁ = V := by
    rw [inf_comm,show Q = W ⊓ W.comap a from rfl,← inf_assoc,inf_eq_left.mpr (inc'.trans inc''),ta]
  let L := V ⊓ V₁.comap b
  have l : L ≤ V := inf_le_left
  have dL : finrank K L + 1 = finrank K V := by
    have z := increment V₁ V b
    rw [← bv] at z
    change finrank K V₂ + finrank K L = finrank K V₁ + finrank K V at z
    omega
  obtain ⟨mb,_⟩ := hits_first ab av i bW
  obtain ⟨mc,small⟩ := hits_first ac av i cW
  have cl : L.map c ≤ V₁ := by
    rintro _ ⟨x,m,rfl⟩
    rw [← tb]
    refine ⟨cW ⟨x,m.1,rfl⟩,Submodule.mem_comap.mpr ?_⟩
    rw [swap bc]
    exact small ⟨b x,m.2,rfl⟩
  have lc : V ⊓ V₂.comap c = L := by
    apply tight l (cl.trans inc')
    rw [← cv]
    omega
  intro x mx ax
  have bx : b x ∈ Q := mb ⟨x,⟨mx,ax⟩,rfl⟩
  have cx : c x ∈ Q := mc ⟨x,⟨mx,ax⟩,rfl⟩
  have xl : x ∈ L := by
    by_cases q : Q ≤ V₂
    · rw [← lc]
      exact ⟨mx,q cx⟩
    have j := intersection_small vq (inc.trans inc') cap q
    have bv' : b x ∈ V := j ▸ (show b x ∈ Q ⊓ V₂ from ⟨bx,bV ⟨x,mx,rfl⟩⟩)
    exact ⟨mx,inc bv'⟩
  exact ⟨fst.le ⟨bx,xl.2⟩,fst.le ⟨cx,cl ⟨x,xl,rfl⟩⟩⟩
end

-- GrowthEqual
/-! At equality some nonzero vector is sent back into the original space by all three operators. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
variable {V V₁ V₂ W L : Submodule K E} {a b c : E →ₗ[K] E}

def fixedPart (V : Submodule K E) (a b c : E →ₗ[K] E) : Submodule K E :=
  V ⊓ V.comap a ⊓ V.comap b ⊓ V.comap c

private theorem fixed_ordered (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (big : finrank K W + 3 ≤ finrank K (W ⊔ (V.map a).map a : Submodule K E))
    (cb : finrank K (V₁ ⊔ V.map c : Submodule K E) ≤ finrank K V₂)
    (dw : finrank K W ≤ finrank K V + 5)
    (large : finrank K W + 7 ≤ finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔
      (V.map c).map c : Submodule K E)) :
    finrank K (fixedPart V a b c) + 3 = finrank K V := by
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
  have r₁ : finrank K V₁ ≤ finrank K V + 3 := by omega
  have p := increment V V a
  rw [← av] at p
  have ma : finrank K V + 3 ≤ finrank K V₁ := by
    have pa := square_bound aW
    rw [← av] at pa
    omega
  have d₁ : finrank K V₁ = finrank K V + 3 := by omega
  have enough : (∀ x ∈ V, a x ∈ V → b x ∈ V ∧ c x ∈ V) →
      finrank K (fixedPart V a b c) + 3 = finrank K V := by
    intro u
    have eq : fixedPart V a b c = V ⊓ V.comap a := by
      apply le_antisymm ((inf_le_left).trans inf_le_left)
      intro x hx
      have v := u x hx.1 hx.2
      exact ⟨⟨hx,v.1⟩,v.2⟩
    rw [eq]
    omega
  apply enough
  by_cases good : finrank K W + finrank K W ≤
      finrank K (W ⊔ W.map a : Submodule K E) + finrank K V
  · have ha := tight i aW good
    intro x mx ax
    exact ⟨ha.le ((hits_first ab av i bW).1 ⟨x,⟨mx,ax⟩,rfl⟩),
           ha.le ((hits_first ac av i cW).1 ⟨x,⟨mx,ax⟩,rfl⟩)⟩
  have lower := bound inc aW
  have first_map : W ⊔ V₁.map a = W ⊔ (V.map a).map a := by
    rw [av,Submodule.map_sup,← sup_assoc,sup_eq_left.mpr aW]
  rw [first_map] at lower
  have ta : V₁ ⊓ W.comap a = V := by
    apply tight inc aW
    rw [first_map]
    omega
  have d₂ : finrank K V₂ = finrank K V₁ + 1 := by omega
  have d₃ : finrank K W = finrank K V₂ + 1 := by omega
  have tb := tight (inc'.trans inc'') s (by omega)
  have cap := increment W W a
  exact common_case ab ac bc av bv cv d₂ d₃ (by omega) ta tb

private theorem pick_fixed (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (big : finrank K (step V a b c) + 3 ≤
      finrank K (step V a b c ⊔ (V.map a).map a : Submodule K E))
    (dw : finrank K (step V a b c) ≤ finrank K V + 5)
    (large : finrank K (step V a b c) + 7 ≤ finrank K (pure V a b c)) :
    finrank K (fixedPart V a b c) + 3 = finrank K V := by
  rcases le_total (finrank K (V ⊔ V.map a ⊔ V.map c : Submodule K E))
    (finrank K (V ⊔ V.map a ⊔ V.map b : Submodule K E)) with e|e
  · exact fixed_ordered ab ac bc rfl rfl rfl big e dw large
  have s : step V a b c = step V a c b := sup_right_comm _ _ _
  have u : pure V a b c = pure V a c b := by rw [pure,pure,s]; exact sup_right_comm _ _ _
  rw [u,s] at large
  rw [s] at dw big
  rw [show fixedPart V a b c = fixedPart V a c b from inf_right_comm _ _ _]
  exact fixed_ordered ac ab bc.symm rfl rfl rfl big e dw large

theorem common5 (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (dw : finrank K (step V a b c) ≤ finrank K V + 5)
    (large : finrank K (step V a b c) + 7 ≤ finrank K (pure V a b c)) :
    finrank K (fixedPart V a b c) + 3 = finrank K V := by
  let W := step V a b c
  by_cases ha : finrank K W + 3 ≤ finrank K (W ⊔ (V.map a).map a : Submodule K E)
  · exact pick_fixed ab ac bc ha dw large
  by_cases hb : finrank K W + 3 ≤ finrank K (W ⊔ (V.map b).map b : Submodule K E)
  · have s : step V a b c = step V b a c := by unfold step; rw [sup_right_comm V]
    have u : pure V a b c = pure V b a c := by
      rw [pure,pure,s,sup_right_comm (step V b a c)]
    unfold W at hb
    rw [u,s] at large
    rw [s] at dw hb
    rw [show fixedPart V a b c = fixedPart V b a c by unfold fixedPart; rw [inf_right_comm V]]
    exact pick_fixed ab.symm bc ac hb dw large
  have hc : finrank K W + 3 ≤ finrank K (W ⊔ (V.map c).map c : Submodule K E) := by
    have z (U Z : Submodule K E) (i : W ≤ U) :
        finrank K (U ⊔ Z : Submodule K E) + finrank K W ≤
        finrank K U + finrank K (W ⊔ Z : Submodule K E) := by
      have q := Submodule.finrank_sup_add_finrank_inf_eq U (W ⊔ Z)
      rw [← sup_assoc,sup_eq_left.mpr i] at q
      have p := Submodule.finrank_mono (le_inf i (le_sup_left (b:=Z)))
      omega
    have q := z (W ⊔ (V.map a).map a) ((V.map b).map b) le_sup_left
    have r := z (W ⊔ (V.map a).map a ⊔ (V.map b).map b) ((V.map c).map c)
      (le_sup_left.trans le_sup_left)
    change finrank K W + 7 ≤ finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔
      (V.map c).map c : Submodule K E) at large
    omega
  have s : step V a b c = step V c a b := by
    unfold step
    rw [sup_right_comm (V ⊔ V.map a : Submodule K E),sup_right_comm V]
  have u : pure V a b c = pure V c a b := by
    rw [pure,pure,s,sup_right_comm (step V c a b ⊔ (V.map a).map a : Submodule K E),
      sup_right_comm (step V c a b)]
  unfold W at hc
  rw [u,s] at large
  rw [s] at dw hc
  rw [show fixedPart V a b c = fixedPart V c a b by
    unfold fixedPart
    rw [inf_right_comm (V ⊓ V.comap a : Submodule K E),inf_right_comm V]]
  exact pick_fixed ac.symm bc.symm ab hc dw large

theorem rigid (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (dv : finrank K V = 4) (dw : finrank K (step V a b c) ≤ 9)
    (large : 16 ≤ finrank K (pure V a b c)) :
    ∃ x ∈ V, x ≠ 0 ∧ a x ∈ V ∧ b x ∈ V ∧ c x ∈ V := by
  have eq := common5 V a b c ab ac bc (by omega) (by omega)
  have pos : 0 < finrank K (fixedPart V a b c) := by omega
  have := Module.finrank_pos_iff.mp pos
  obtain ⟨x,nx⟩ := exists_ne (0 : ↥(fixedPart V a b c))
  exact ⟨x.val,x.property.1.1.1,fun h => nx (Subtype.ext h),x.property.1.1.2,
    x.property.1.2,x.property.2⟩
end

end Audit43.Growth
end

-- FormalDiff
/-! The quotient rule over the binary rational function field. -/
noncomputable section
namespace Audit43.Binary.Eight.Rect.Formal
open Polynomial

abbrev R := RatFunc F
abbrev ev := algebraMap F[X] R
def t : R := ev X
def diff (x : R) : R :=
  (ev (derivative x.num) - x * ev (derivative x.denom)) / ev x.denom

theorem nz (x : R) : ev x.denom ≠ 0 :=
  RatFunc.algebraMap_ne_zero x.denom_ne_zero

theorem den (x : R) : x * ev x.denom = ev x.num :=
  ((div_eq_iff (nz x)).mp (RatFunc.num_div_denom x)).symm

theorem calc_diff (x : R) (a b : F[X]) (h : x * ev b = ev a) :
    diff x * ev b + x * ev (derivative b) = ev (derivative a) := by
  have eq : x.num * b = a * x.denom := by
    apply RatFunc.algebraMap_injective F
    change ev (_ * _) = ev (_ * _)
    rw [map_mul,map_mul,← den,← h]
    ring
  have g := congrArg (fun z => ev (derivative z)) eq
  simp only [derivative_mul,map_add,map_mul,← den,← h] at g
  apply mul_right_cancel₀ (nz x)
  unfold diff
  rw [add_mul,mul_right_comm,div_mul_cancel₀ _ (nz x)]
  linear_combination g

theorem diff_of (x : R) (a b : F[X]) (n : ev b ≠ 0)
    (h : x * ev b = ev a) (z : R)
    (e : z * ev b + x * ev (derivative b) = ev (derivative a)) :
    diff x = z :=
  mul_right_cancel₀ n (add_right_cancel ((calc_diff x a b h).trans e.symm))

theorem diff_add (x y : R) : diff (x+y) = diff x + diff y := by
  apply diff_of _ (x.num*y.denom+y.num*x.denom) (x.denom*y.denom)
    (by rw [map_mul]; exact mul_ne_zero (nz x) (nz y))
  · rw [map_add,map_mul,map_mul,map_mul,← den,← den]
    ring
  have p := calc_diff x _ _ (den x)
  have q := calc_diff y _ _ (den y)
  simp only [derivative_mul,map_add,map_mul,← p,← q,← den]
  ring

theorem diff_tmul (x : R) : diff (t*x) = x + t*diff x := by
  apply diff_of _ (X*x.num) x.denom (nz x)
  · rw [map_mul,mul_assoc,den]; rfl
  have p := calc_diff x _ _ (den x)
  rw [derivative_mul,derivative_X,map_add,map_mul,map_mul,map_one,← p,← den,t]
  ring

theorem diff_zero : diff 0 = 0 := by
  have h := diff_add 0 0
  rw [zero_add] at h
  exact (add_left_cancel (show diff 0 + diff 0 = diff 0 + 0 by rw [← h,add_zero]))

end Audit43.Binary.Eight.Rect.Formal
end

noncomputable section
namespace Audit43.Binary.Eight.Rect.Formal
open Module Finset
open scoped Classical

-- FormalCommon
/-! A formula of length at most 25 would identify the two spaces up to scaling. -/
section
variable {K S : Type} [Field K] [Fintype S]
variable {X B : Fin 4 → S → K} {P : (S → K) →ₗ[K] Out16 K} {a b c : K}

omit [Fintype S] in
theorem words_upper (B : Fin 4 → S → K) : finrank K (words ⊥ B) ≤ 4 := by
  rw [words,bot_sup_eq]
  let T : (Fin 4 → K) →ₗ[K] (S → K) :=
    { toFun := fun r => ∑ j, r j • B j
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have le : Submodule.span K (Set.range B) ≤ T.range := by
    intro x hx
    exact (Submodule.mem_span_range_iff_exists_fun K).mp hx
  have m := T.finrank_range_le
  rw [finrank_pi,Fintype.card_fin] at m
  exact (Submodule.finrank_mono le).trans m

theorem common [CharP K 2]
    (cancel : ∀ j k, P (X j*B k) = 0)
    (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot X a b c i ≠ 0) (lim : Fintype.card S ≤ 25) :
    ∃ (l : S → K) (G : Fin 4 → Fin 4 → K),
      (∃ i, G i ≠ 0) ∧ ∀ j, ∑ k, G j k • B k = l * X j := by
  let H := words ⊥ B
  let u := pivot X a b c
  let W := normalStep H X u
  let Z := normalPure H X u
  let A := P.comp (times (u^2))
  have upper : finrank K W + 16 ≤ Fintype.card S :=
    step_dim (D:=⊥) (by simp) cancel paid hu
  have lower : finrank K H = 4 := by
    have h : finrank K (⊥ : Submodule K (S → K)) + 4 ≤ finrank K H :=
      words_dim (by simp) paid
    exact le_antisymm (words_upper B) (by omega)
  have sur : Function.Surjective (A.domRestrict Z) := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨⟨_,mul_row hu j (words_mem B ⊥ k)⟩,?_⟩
    change P (u^2 * ((X j/u)^2 * B k)) = _
    rw [cancel_square hu,paid]
  have room := room_for_output _ _ sur
  rw [Fintype.card_prod,Fintype.card_fin] at room
  have w : finrank K W ≤ 9 := by omega
  have z : 16 ≤ finrank K Z := by omega
  obtain ⟨x,mx,nx,p,q,r⟩ := Growth.rigid H (times (X 1/u)) (times (X 2/u)) (times (X 3/u))
    (times_comm _ _) (times_comm _ _) (times_comm _ _) lower w z
  let l := x / u
  have id : l * u = x := by
    ext i
    exact div_mul_cancel₀ (x i) (hu i)
  have xl (j) : l * X j = times (X j/u) x := by
    change x/u * X j = X j/u * x
    ext i
    simp only [Pi.mul_apply, Pi.div_apply]
    ring
  have e : l * X 0 + a • (l * X 1) + b • (l * X 2) + c • (l * X 3) = x := by
    simpa only [u,pivot,mul_add,mul_smul_comm] using id
  rw [← xl] at p q r
  have all (j) : l * X j ∈ H := by
    fin_cases j
    · rw [← e] at mx
      exact (H.add_mem_iff_left (H.smul_mem a p)).mp
        ((H.add_mem_iff_left (H.smul_mem b q)).mp ((H.add_mem_iff_left (H.smul_mem c r)).mp mx))
    · exact p
    · exact q
    exact r
  simp only [H,words,bot_sup_eq,Submodule.mem_span_range_iff_exists_fun] at all
  choose G g using all
  refine ⟨l,G,?_,g⟩
  by_contra! n
  simp only [n,Pi.zero_apply,zero_smul,sum_const_zero] at g
  apply nx
  rw [← e,← g,← g,← g,← g]
  simp
end

-- FormalBasis
/-! The scaled generators form a basis, by independence after squaring. -/
section
variable {K S : Type} [Field K]
variable {X B : Fin 4 → S → K} {P : (S → K) →ₗ[K] Out16 K} {a b c : K}

variable {l : S → K} {G : Fin 4 → Fin 4 → K}

theorem eval_row (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (g : ∀ j, ∑ k, G j k • B k = l * X j) (i j x y : Fin 4) :
    P (X i^2 * (l * X j)) (x,y) = if x = i then G j y else 0 := by
  rw [← g]
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,paid,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply,Prod.mk.injEq]
  by_cases e : x = i <;> simp [e]

theorem independent [CharP K 2]
    (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (g : ∀ j, ∑ k, G j k • B k = l * X j)
    (nz : ∃ i, G i ≠ 0) : LinearIndependent K G := by
  obtain ⟨p,n⟩ := nz
  obtain ⟨q,hq⟩ := Function.ne_iff.mp n
  change G p q ≠ 0 at hq
  apply Fintype.linearIndependent_iff.mpr
  intro r h j
  have z : ∑ i, r i • (l*X i) = 0 := by
    simp only [← g,smul_sum,smul_smul]
    rw [sum_comm]
    apply sum_eq_zero
    intro k _
    have := congrFun h k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at this
    rw [← sum_smul,this,zero_smul]
  have w : ∑ i, (r i)^2 • (X i^2 * (l * X p)) = 0 := by
    ext x
    by_cases e : l x = 0
    · simp [Finset.sum_apply,e]
    have v : (∑ i, r i * X i x) = 0 := by
      have f := congrFun z x
      simp only [Finset.sum_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,Pi.zero_apply] at f
      apply (mul_eq_zero.mp (show l x * ∑ i, r i * X i x = 0 from ?_)).resolve_left e
      rw [mul_sum,← f]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    have u := congrArg (frobenius K 2) v
    simp only [map_sum,map_zero,frobenius_def,mul_pow] at u
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply,
      Pi.zero_apply,← mul_assoc,← sum_mul,u,zero_mul]
  have f := congrFun (congrArg P w) (j,q)
  simp only [map_zero,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    eval_row paid g,Pi.zero_apply] at f
  simp [eq_comm,hq] at f
  exact by_contra fun n => pow_ne_zero 2 n f.symm

theorem dual (ind : LinearIndependent K G) :
    ∃ D : Fin 4 → (Fin 4 → K) →ₗ[K] K, ∀ i j, D i (G j) = if i = j then 1 else 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank ind (by rw [finrank_pi])
  refine ⟨b.coord,fun i j => ?_⟩
  have q : G j = b j := by simp [b]
  rw [q,Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]
end

-- FormalPolar
/-! Differentiating a common rescaling recovers the six alternating products. -/
section
variable {S : Type}
variable {X B X' B' : Fin 4 → S → R} {l : S → R} {G : Fin 4 → Fin 4 → R}
variable {P : (S → R) →ₗ[R] Out16 R}

def slope (X X' : Fin 4 → S → R) : Prop :=
  ∀ i s v, diff (v * X i s) = diff v * X i s + v * X' i s

theorem mixed_slope (a b : Fin 4 → S → F) :
    slope (mixed t a b) (fun i s => algebraMap F R (b i s)) := by
  intro i s v
  have pair : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases pair (a i s) with h|h <;> rcases pair (b i s) with k|k <;>
    simp [mixed,h,k,diff_zero,mul_add,diff_add,mul_comm v t,diff_tmul] <;> ring

theorem diff_sum (g : Fin 4 → R) : diff (∑ i, g i) = ∑ i, diff (g i) := by
  simp only [Fin.sum_univ_four,diff_add]

theorem derived (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (j : Fin 4) :
    (diff ∘ l) * X j + l * X' j =
      (∑ k, diff (G j k) • B k) + ∑ k, G j k • B' k := by
  ext s
  have h := congrArg diff (congrFun (g j) s)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,diff_sum,
    hx _ _ _,hb _ _ _,sum_add_distrib] at h
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Function.comp_apply,
    Pi.add_apply] using h.symm

def readRow (K : Type) [Field K] (x : Fin 4) : Out16 K →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi fun y => LinearMap.proj (x,y)

theorem plain_row (paid : ∀ j k, P (X j*B k) = Pi.single (j,k) 1)
    (i x : Fin 4) (v : Fin 4 → R) :
    readRow R x (P (X i * ∑ k, v k • B k)) = if x = i then v else 0 := by
  ext y
  change P (X i * ∑ k, v k • B k) (x,y) = _
  simp only [mul_sum,mul_smul_comm,map_sum,map_smul,paid,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.single_apply,Prod.mk.injEq]
  by_cases e : x = i <;> simp [e]

theorem polar_row (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (i j x : Fin 4) :
    readRow R x (P ((diff ∘ l) * (X i * X j))) =
      (if x = i then G j else 0) - (if x = j then G i else 0) := by
  have h := congrArg (fun y => readRow R x (P (X i * y))) (derived g hx hb j)
  have e : X i * ((diff ∘ l) * X j) = (diff ∘ l) * (X i * X j) := mul_left_comm _ _ _
  have d : X i * (l * X' j) = X' j * (∑ k, G i k • B k) := by rw [g]; ac_rfl
  have z : P (X i * ∑ k, diff (G j k) • B k) = 0 := by
    simp only [mul_sum,mul_smul_comm,map_sum,map_smul,cancel,smul_zero,sum_const_zero]
  simp only [mul_add,map_add,e,d,z,zero_add] at h
  rw [plain_row db, plain_row dx] at h
  exact eq_sub_of_add_eq h
end

-- FormalTen
/-! Six off-diagonal outputs and four independent squares cost ten dimensions. -/
section
variable {S : Type} [Fintype S]
variable {X B X' B' : Fin 4 → S → R} {l : S → R} {G : Fin 4 → Fin 4 → R}
variable {P Q : (S → R) →ₗ[R] Out16 R}
variable {D : Fin 4 → (Fin 4 → R) →ₗ[R] R}

abbrev Above := {p : Fin 4 × Fin 4 // p.1 < p.2}

def offDiag (P : (S → R) →ₗ[R] Out16 R) (l : S → R)
    (D : Fin 4 → (Fin 4 → R) →ₗ[R] R) : (S → R) →ₗ[R] (Above → R) :=
  LinearMap.pi fun p => (D p.val.2).comp
    ((readRow R p.val.1).comp (P.comp (times (diff ∘ l))))

omit [Fintype S] in
theorem off_diag (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (d : ∀ i j, D i (G j) = if i = j then 1 else 0)
    (i j : Fin 4) (le : i ≤ j) (p : Above) :
    offDiag P l D (X i * X j) p = if p.val = (i,j) then 1 else 0 := by
  obtain ⟨⟨x,y⟩,lt⟩ := p
  change x < y at lt
  change D y (readRow R x (P ((diff ∘ l) * (X i * X j)))) =
    if (x,y) = (i,j) then 1 else 0
  rw [polar_row g hx hb cancel dx db, map_sub]
  simp only [Prod.mk.injEq,apply_ite (D y),d,map_zero]
  split_ifs <;> first | omega | simp_all

theorem ten (g : ∀ j, ∑ k, G j k • B k = l * X j) (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (zero : ∀ j k, Q (X j*B k) = 0)
    (paid : ∀ j k, Q (X j^2*B k) = Pi.single (j,k) 1)
    (d : ∀ i j, D i (G j) = if i = j then 1 else 0) :
    26 ≤ Fintype.card S := by
  let A := Q.comp (times l)
  let H := A.ker
  let T := offDiag P l D
  let U := H ⊓ T.ker
  have active (i j : Fin 4) : X i * X j ∈ H := by
    change Q (l * (X i * X j)) = 0
    rw [← mul_assoc,← g, mul_comm]
    simp only [mul_sum,mul_smul_comm,map_sum,map_smul,zero,smul_zero,sum_const_zero]
  have sqr (i : Fin 4) : X i ^ 2 ∈ U := by
    rw [sq]
    refine ⟨active i i,LinearMap.mem_ker.mpr ?_⟩
    ext p
    dsimp only [T]
    rw [off_diag g hx hb cancel dx db d _ _ le_rfl]
    have n : p.val ≠ (i,i) := by
      intro e
      have := p.property
      rw [e] at this
      exact lt_irrefl _ this
    simp [n]
  have row (i j x : Fin 4) :
      readRow R x (A (X i^2*X j)) = if x = i then G j else 0 := by
    ext y
    change Q (l*(X i^2*X j)) (x,y) = _
    rw [mul_left_comm,eval_row paid g]
    split <;> rfl
  let full : (S → R) →ₗ[R] Out16 R :=
    LinearMap.pi fun p => (D p.2).comp ((readRow R p.1).comp A)
  have sur : Function.Surjective A := by
    have f : Function.Surjective full := by
      apply single_surjective
      rintro ⟨i,j⟩
      refine ⟨X i^2 * X j,?_⟩
      ext ⟨x,y⟩
      change D y (readRow R x (A _)) = _
      simp [row,apply_ite (D y),d,Pi.single_apply,Prod.mk.injEq,ite_and]
    let L : Out16 R →ₗ[R] Out16 R :=
      LinearMap.pi fun p => (D p.2).comp (readRow R p.1)
    have z : Function.Surjective L := fun y => by
      obtain ⟨v,rfl⟩ := f y
      exact ⟨A v,rfl⟩
    have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr z
    intro y
    obtain ⟨v,hv⟩ := f (L y)
    exact ⟨v,inj hv⟩
  have off : Function.Surjective (T.domRestrict H) := by
    apply single_surjective
    rintro ⟨⟨i,j⟩,lt⟩
    refine ⟨⟨_,active i j⟩,?_⟩
    ext p
    change offDiag P l D (X i * X j) p = _
    rw [off_diag g hx hb cancel dx db d _ _ (le_of_lt lt),Pi.single_apply]
    simp only [Subtype.ext_iff]
  let diag : (S → R) →ₗ[R] (Fin 4 → R) :=
    LinearMap.pi fun i => (D 0).comp ((readRow R i).comp (A.comp (times (X 0))))
  have ds : Function.Surjective (diag.domRestrict U) := by
    apply single_surjective
    intro i
    refine ⟨⟨_,sqr i⟩,?_⟩
    ext x
    change D 0 (readRow R x (A (X 0 * X i^2))) = _
    rw [mul_comm,row]
    simp [d,apply_ite (D 0),Pi.single_apply]
  have one := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,
      Fintype.card_prod,Fintype.card_fin] at one
  have two := room_for_output _ _ off
  have four := room_for_output _ _ ds
  rw [show Fintype.card Above = 6 by decide] at two
  rw [Fintype.card_fin] at four
  change 6 + finrank R U = finrank R A.ker at two
  omega
end

-- FormalCost
/-! Two independent rows and columns need at least 26 terms. -/
section
variable {S : Type} [Fintype S]
variable {X B X' B' : Fin 4 → S → R} {l : S → R} {G : Fin 4 → Fin 4 → R}
variable {P Q : (S → R) →ₗ[R] Out16 R}
variable {D : Fin 4 → (Fin 4 → R) →ₗ[R] R}

theorem t_valid : t^2 + t ≠ 0 := by
  have n : t ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have m : t ≠ 1 := by
    intro h
    have e : (Polynomial.X : Polynomial F) = 1 :=
      RatFunc.algebraMap_injective F (by change ev _ = ev _; rw [map_one]; exact h)
    have z := congrArg (fun q : Polynomial F => Polynomial.derivative q) e
    simp at z
  rw [sq,← add_one_mul]
  refine mul_ne_zero ?_ n
  intro h
  apply m
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_eq_of_add_eq_zero_left (by
    rw [one_add_one_eq_two]
    exact CharP.cast_eq_zero R 2)

theorem double (r : R) : r + r = 0 := by
  rw [← two_mul,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul]

def liftB (x : Fin 4 → S → F) (j : Fin 4) (s : S) : R := algebraMap F R (x j s)

omit [Fintype S] in
theorem mixed_eq (x y : Fin 4 → S → F) (j : Fin 4) :
    mixed t x y j = liftB x j + t • liftB y j := rfl

omit [Fintype S] in
theorem binary_sq (x y : Fin 4 → S → F) (j : Fin 4) :
    mixed t x y j ^ 2 = liftB x j + t^2 • liftB y j := by
  have idemp (x : F) : x^2 = x := by revert x; decide
  ext s
  simp only [Pi.pow_apply,mixed,add_sq,show (2:R) = 0 by exact CharP.cast_eq_zero R 2,
    zero_mul,add_zero,mul_pow,← map_pow,idemp,liftB,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem binary_cost {u v w z : Fin 4 → S → F}
    (act : ∀ s, ∃ i, u i s ≠ 0 ∨ v i s ≠ 0)
    (h00 : ∀ j k, P (liftB u j * liftB w k) = 0)
    (h01 : ∀ j k, P (liftB u j * liftB z k) = Pi.single (j,k) 1)
    (h10 : ∀ j k, P (liftB v j * liftB w k) = Pi.single (j,k) 1)
    (h11 : ∀ j k, P (liftB v j * liftB z k) = 0) : 26 ≤ Fintype.card S := by
  let X := mixed t u v
  let B := mixed t w z
  let Q := (t^2+t)⁻¹ • P
  have dx (j k) : P (liftB v j * B k) = Pi.single (j,k) 1 := by
    rw [show B k = _ from mixed_eq w z k,mul_add,mul_smul_comm,map_add,map_smul,h10,h11,
      smul_zero,add_zero]
  have db (j k) : P (X j * liftB z k) = Pi.single (j,k) 1 := by
    rw [show X j = _ from mixed_eq u v j,add_mul,smul_mul_assoc,map_add,map_smul,h01,h11,
      smul_zero,add_zero]
  have first (j k) : P (liftB u j * B k) = t • Pi.single (j,k) 1 := by
    rw [show B k = _ from mixed_eq w z k,mul_add,mul_smul_comm,map_add,map_smul,h00,h01,zero_add]
  have cancel (j k) : P (X j * B k) = 0 := by
    rw [show X j = _ from mixed_eq u v j,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,
      ← add_smul,double,zero_smul]
  have zero (j k) : Q (X j * B k) = 0 := by simp [Q,cancel]
  have pay (j k) : Q (X j^2 * B k) = Pi.single (j,k) 1 := by
    change (t^2+t)⁻¹ • P (mixed t u v j^2 * B k) = _
    rw [binary_sq,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,← add_smul,add_comm t,
      inv_smul_smul₀ t_valid]
  have active (s) : ∃ i, X i s ≠ 0 := by
    obtain ⟨i,h⟩ := act s
    have n := t_valid
    exact ⟨i,two_bits (fun e => n (by simp [e])) (fun e => n (by simp [e,double])) h⟩
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨a,b,c,hu⟩ := pivot_exists X active
  by_contra! lt
  obtain ⟨l,G,nz,g⟩ := common zero pay hu (by omega)
  obtain ⟨D,d⟩ := dual (independent pay g nz)
  exact lt.not_ge (ten g (mixed_slope u v) (mixed_slope w z) cancel dx db zero pay d)
end

end Audit43.Binary.Eight.Rect.Formal
end

-- FormalRank
/-! The unconditional two-row rank bound in binary coordinates. -/
noncomputable section
namespace Audit43.Binary.Eight.Rect.Formal
open Module Finset
open scoped Classical
open Costing RowEnd

variable {J : Type} [Fintype J]

private def matrixUnit (p : Fin 4 × Fin 4) : M := Pi.single p.1 (Pi.single p.2 1)

def evaluator (m : M →ₗ[F] (J → F)) (S : Finset J) : (S → R) →ₗ[R] Out16 R where
  toFun a p := ∑ i : S, algebraMap F R (m (matrixUnit p) i) * a i
  map_add' x y := by ext p; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by ext p; simp [Finset.mul_sum,mul_left_comm]

theorem cost26 : Rank26 := by
  intro J inst l m n e
  let S := univ.filter fun i : J => ∃ z, l z i ≠ 0
  let u (i : Fin 4) : S → F := readAt S (l (Pi.single i 1,0))
  let v (i : Fin 4) : S → F := readAt S (l (0,Pi.single i 1))
  let w (i : Fin 4) : S → F := readAt S (n (0,Pi.single i 1))
  let z (i : Fin 4) : S → F := readAt S (n (Pi.single i 1,0))
  let P := evaluator m S
  have act (s : S) : ∃ i, u i s ≠ 0 ∨ v i s ≠ 0 := by
    obtain ⟨⟨x,y⟩,on⟩ := (mem_filter.mp s.property).2
    by_contra! a
    apply on
    have e : (x,y) = ∑ i : Fin 4, (x i • (Pi.single i 1,0) + y i • (0,Pi.single i 1) : V × V) := by
      ext j <;> simp [Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum,Finset.sum_apply]
    exact sum_eq_zero (fun i _ => by
      have hi : l (Pi.single i 1,0) s.val = 0 := (a i).1
      have hj : l (0,Pi.single i 1) s.val = 0 := (a i).2
      simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,hi,hj,smul_zero,add_zero])
  let toK (a : J → F) : S → R := fun i => algebraMap F R (a i)
  have prod (r y : V × V) (i j : Fin 4) :
      P (toK (l r) * toK (n y)) (i,j) =
        algebraMap F R (y.1 j * r.1 i + y.2 j * r.2 i) := by
    let f (k : J) := l r k * m (matrixUnit (i,j)) k * n y k
    have h : y.1 j * r.1 i + y.2 j * r.2 i = ∑ k, f k := by
      simpa [matrixUnit,Pi.single_apply,ite_apply,tri,f] using e r (matrixUnit (i,j)) y
    have eq : ∑ k : S, f k = ∑ k, f k := by
      rw [← Finset.sum_subtype S (fun _ => Iff.rfl) f]
      apply Finset.sum_subset (Finset.subset_univ S)
      intro k _ hk
      have off : l r k = 0 := by
        by_contra t
        exact hk (mem_filter.mpr ⟨mem_univ _,r,t⟩)
      simp [f,off]
    rw [h,← eq,map_sum]
    change (∑ k : S, algebraMap F R (m (matrixUnit (i,j)) k) *
      (algebraMap F R (l r k) * algebraMap F R (n y k))) = _
    apply sum_congr rfl
    intro k _
    simp only [f,map_mul]; ac_rfl
  have d : 26 ≤ Fintype.card S := by
    apply binary_cost (w:=w) (z:=z) (P:=P) act
    · intro i j
      ext ⟨x,y⟩
      change P (toK (l (Pi.single i 1,0)) * toK (n (0,Pi.single j 1))) (x,y) = 0
      rw [prod]
      simp
    · intro i j
      ext ⟨x,y⟩
      have h := prod (Pi.single i 1,0) (Pi.single j 1,0) x y
      change P (toK (l (Pi.single i 1,0)) * toK (n (Pi.single j 1,0))) (x,y) = _
      rw [h]
      simp [Pi.single_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    · intro i j
      ext ⟨x,y⟩
      have h := prod (0,Pi.single i 1) (0,Pi.single j 1) x y
      change P (toK (l (0,Pi.single i 1)) * toK (n (0,Pi.single j 1))) (x,y) = _
      rw [h]
      simp [Pi.single_apply,Prod.mk.injEq]
      split_ifs <;> simp_all
    intro i j
    ext ⟨x,y⟩
    change P (toK (l (0,Pi.single i 1)) * toK (n (Pi.single j 1,0))) (x,y) = 0
    rw [prod]
    simp
  rw [Fintype.card_coe] at d
  exact d.trans (card_le_univ _)

end Audit43.Binary.Eight.Rect.Formal
end

-- FormalBlock
/-! An arbitrary eight-space of height two is a full block in some frame. -/
noncomputable section
namespace Audit43.Binary.Eight.Rect
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light Finset

theorem block_cost26 {H : Space} (d : finrank F H = 8) (ht : height H ≤ 2) : Cost H 26 := by
  have cap := (rectangle H).trans (Nat.mul_le_mul_right _ (area H).1)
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
  have lim := (rectangle (H ⊔ U)).trans (Nat.mul_le_mul (area _).1 small)
  have eq : H = H ⊔ U := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
  have sub : U ≤ H := le_sup_right.trans eq.ge
  intro J inst f g l e
  exact block_cost Formal.cost26 nx ny xy J (f.comp (Submodule.inclusion sub)) g l
    (fun u => e (Submodule.inclusion sub u))

end Audit43.Binary.Eight.Rect
end

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset

-- EarlyRate
section
variable {I : Type} {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {S : Finset I} {x y : Level}

theorem block_rate (d : 3 ≤ finrank F H) (w : 2 ≤ width H) (ht : height H = 2) :
    ∃ k, Cost H k ∧ Rate (finrank F H) (width H) k := by
  have hi := (area H).1
  have cap := rectangle H
  rw [ht] at cap
  by_cases h8 : 8 ≤ finrank F H
  · exact ⟨26,Rect.block_cost26 (by omega) ht.le,by unfold Rate; omega⟩
  by_cases h7 : 7 ≤ finrank F H
  · exact ⟨24,weak (growth_three H ht (by omega)) (by omega),by unfold Rate; omega⟩
  by_cases h6 : 6 ≤ finrank F H
  · by_cases high : 4 ≤ width H
    · exact ⟨22,weak (growth_two H ht (by omega)) (by omega),by unfold Rate; omega⟩
    exact ⟨20,weak (growth_three H ht (by omega)) (by omega),by unfold Rate; omega⟩
  by_cases h5 : 5 ≤ finrank F H
  · by_cases high : 4 ≤ width H
    · exact ⟨20,weak (retain_cost H (by omega)) (by omega),by unfold Rate; omega⟩
    exact ⟨18,weak (growth_two H ht (by omega)) (by omega),by unfold Rate; omega⟩
  by_cases h4 : 4 ≤ finrank F H
  · by_cases high : 3 ≤ width H
    · exact ⟨16,width_three h4 high,by unfold Rate; omega⟩
    exact ⟨14,price_four (by omega),by unfold Rate; omega⟩
  by_cases high : 3 ≤ width H
  · exact ⟨12,weak (flat H) (by omega),by unfold Rate; omega⟩
  exact ⟨12,weak (retain_cost H (by omega)) (by omega),by unfold Rate; omega⟩

theorem flipped_rate (d : 3 ≤ finrank F H) (w : width H = 2) (ht : 2 ≤ height H) :
    ∃ k, Cost H k ∧ Rate (finrank F H) (height H) k := by
  obtain ⟨k,c,r⟩ := block_rate (H:=rev H) (by rw [dim_rev]; exact d) ht
    (by rw [height,rev_rev,w])
  rw [dim_rev] at r
  exact ⟨k,cost_rev c,r⟩

def RulingStart (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ v : V, v ≠ 0 →
    (Lower (a.comp (ruling v)) 3 17 ∧ Lower (a.comp (ruling v)) 4 22) ∧
    (Lower (a.comp (imageRuling v)) 3 17 ∧ Lower (a.comp (imageRuling v)) 4 22)

theorem RulingStart.flip (p : RulingStart a) : RulingStart (a.comp transpose4) := by
  intro v n
  rw [flip_row,flip_col]
  exact (p v n).symm

theorem RulingStart.thin (p : RulingStart a) (fit : Fits a H S) (sm : width H ≤ 1 ∨ height H ≤ 1) :
    finrank F H ≤ 4 ∧ (3 ≤ finrank F H → 17 ≤ S.card) ∧ (4 ≤ finrank F H → 22 ≤ S.card) := by
  have bound {a : M →ₗ[F] (I → F)} {H : Space} (r : RulingStart a)
      (f : Fits a H S) (w : width H ≤ 1) :
      finrank F H ≤ 4 ∧ (3 ≤ finrank F H → 17 ≤ S.card) ∧ (4 ≤ finrank F H → 22 ≤ S.card) := by
    have use (i : ℕ) (m : ℕ) (l : ∀ v : V, v ≠ 0 → Lower (a.comp (ruling v)) i m)
        (non : 0 < i) (d : i ≤ finrank F H) : m ≤ S.card := by
      obtain ⟨L,le,ld⟩ := take_dim H d
      obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
      exact l v nv Q (dq.trans ld) S (fun z => f _ (le (inc z)))
    exact ⟨(rectangle H).trans (Nat.mul_le_mul w (area H).2),
      use 3 17 (fun v n => (r v n).1.1) (by decide),
      use 4 22 (fun v n => (r v n).1.2) (by decide)⟩
  rcases sm with h|h
  · exact bound p fit h
  have q := bound p.flip (fits_flip fit) h
  rwa [dim_rev] at q
end

-- EarlyIterate
section
variable {I : Type} {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {S : Finset I} {x y : Level}

def seed : Level := ⟨0,0,0,0,0,0⟩

theorem seed_step : Evolves seed start := checked (by decide +kernel)

theorem layer_opposite {w : ℕ} (lo : 2 ≤ w) (old : Layer x a) (r : RulingStart a)
    (fit : Fits a H S) (sm : height H + w ≤ 4 ∨ width H + w ≤ 4) :
    Opposite x w (finrank F H) S.card := by
  have cap : finrank F H ≤ 4 * (4-w) := by
    rcases sm with h|h
    · exact (rectangle _).trans (Nat.mul_le_mul (area _).1 (by omega))
    rw [mul_comm]
    exact (rectangle _).trans (Nat.mul_le_mul (by omega) (area _).2)
  have thin (m : 3 ≤ w) := r.thin fit (by omega)
  exact ⟨cap,old H S fit (by omega),fun m => (thin m).2.1,fun m => (thin m).2.2⟩

variable [Fintype I]

theorem layer_seed (e : Exact a b c) : Layer seed a := by
  intro H T fit small
  obtain ⟨s,h,sub⟩ := trim fit
  have lo (k : ℕ) (c : Cost H k) : k ≤ T.card :=
    (Nat.le_add_right k _).trans ((Nat.le_add_right _ _).trans
      ((pay_pair e.cycle h c).trans (card_le_card sub)))
  have w := lo _ (flat H)
  have t : 4 * height H ≤ T.card := lo _ (cost_rev (flat _))
  have hi : finrank F H ≤ 8 := by
    rcases small with y|y
    · exact (rectangle H).trans (Nat.mul_le_mul y (area H).2)
    exact (rectangle H).trans (Nat.mul_le_mul (area H).1 y)
  have use (m : ℕ) (x : width H ≤ m) (y : height H ≤ m) :=
    (rectangle H).trans (Nat.mul_le_mul x y)
  have one : 1 ≤ finrank F H → 4 ≤ T.card := by
    intro d
    by_contra! h
    have := use 0 (by omega) (by omega)
    omega
  have two : 2 ≤ finrank F H → 8 ≤ T.card := by
    intro d
    by_contra! h
    have := use 1 (by omega) (by omega)
    omega
  refine ⟨hi,one,two,?_⟩
  simp [seed]

theorem iterate (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ra : RulingStart a) (rb : RulingStart b) (rc : RulingStart c)
    (step : Evolves x y) (sa : Layer x a) (sb : Layer x b) (sc : Layer x c)
    (three : y.three ≤ 17) (four : y.four ≤ 22) : Layer y a := by
  intro H T fit small
  have startA := sa _ _ fit small
  have thin (sm : width H ≤ 1 ∨ height H ≤ 1) : y.allows (finrank F H) T.card := by
    obtain ⟨bound,t,f⟩ := ra.thin fit sm
    obtain ⟨_,u,v,_⟩ := startA
    unfold Level.allows
    omega
  by_cases d : 3 ≤ finrank F H
  swap
  · obtain ⟨_,u,v,_⟩ := startA
    unfold Level.allows
    omega
  by_cases low : width H ≤ 1 ∨ height H ≤ 1
  · exact thin low
  obtain ⟨S,s,sub⟩ := trim fit
  have use : Fits a H S := fun x hx => on_actual s ⟨x,hx⟩
  obtain ⟨l,r⟩ := neighbour_caps e use
  have total : S.card + Sᶜ.card ≤ 42 := by
    rw [card_compl]
    have := card_le_univ S
    omega
  have up (v : y.allows (finrank F H) S.card) : y.allows (finrank F H) T.card := by
    have := card_le_card sub
    unfold Level.allows at *
    omega
  apply up
  rcases small with sm|sm
  · have w : width H = 2 := by omega
    obtain ⟨k,cost,rate⟩ := flipped_rate d w (by omega)
    have p := layer_opposite (w:=2) (by decide) sb rb (off_fit b S) (.inl (by omega))
    have q := layer_opposite (w:=height H) (by omega) sc rc (off_fit c S) (.inr (by omega))
    have := actual_cost e cost s
    exact step _ _ _ _ _ _ _ rate p q total (by omega)
  · have h : height H = 2 := by omega
    obtain ⟨k,cost,rate⟩ := block_rate d (by omega) h
    have p := layer_opposite (w:=2) (by decide) sc rc (off_fit c S) (.inr (by omega))
    have q := layer_opposite (w:=width H) (by omega) sb rb (off_fit b S) (.inl (by omega))
    have := actual_cost e cost s
    exact step _ _ _ _ _ _ _ rate p q total (by omega)
end

end Audit43.Binary.Eight.Early
end

-- EarlyTriple
noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne
open scoped Classical

variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {P : Submodule F V} {S : Finset I}

variable [Fintype I]

/-- A ruling triple leaves a small neighbour of dimension at most three.
Only the six-dimensional plane-block bound is used here. -/
theorem triple_small (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (full : ∀ v : V, v ≠ 0 → Lower (a.comp (ruling v)) 4 24)
    (pc : PlaneSupports c) (hu : u ≠ 0)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (dp : finrank F P = 3) (lo : 18 ≤ S.card) : finrank F (away a S) ≤ 3 := by
  by_contra! g
  have h := ruling_neighbours e hu (P:=P) (by omega) s
  let G := away a S
  let Z := away c S
  have w : width G ≤ 1 := by
    have t := h.small_width
    rw [dp] at t
    unfold G
    omega
  have area4 := (rectangle G).trans (Nat.mul_le_mul_right _ w)
  rw [one_mul] at area4
  have ht := (area G).2
  change 3 < finrank F G at g
  have gg : finrank F G = 4 := by omega
  obtain ⟨v,nv,Q,dq,inc⟩ := row_rep G w (by omega)
  have long := full v nv Q (dq.trans gg) Sᶜ (fun x => off_fit a S _ (inc x))
  have cs := Finset.card_compl S
  have budget : 28 ≤ S.card + finrank F G + finrank F Z := h.budget
  have hz : 3 ≤ height Z := by
    by_contra! bad
    have size := (pc Z _ (off_fit c S) (.inr (Nat.le_of_lt_succ bad))).sixth (by omega)
    omega
  have z := behind e.cycle.cycle (off_fit c S) (inside_fit b S)
    (fun _ m => Finset.mem_compl.mp m)
  change height Z + width (part b S) ≤ 4 at z
  have w1 : width (part b S) ≤ 1 := by omega
  have r := (rectangle (part b S)).trans (Nat.mul_le_mul_right _ w1)
  rw [one_mul] at r
  have m := (neighbour_caps e (off_fit a S)).1
  change height (part b S) + width G ≤ 4 at m
  have pos : 1 ≤ width G := by
    have := (rectangle G).trans (Nat.mul_le_mul_left _ ht)
    omega
  have price : Cost G 16 := cost_rev (weak (flat _) (by change 16 ≤ 4 * height G; omega))
  have pay := (containing_cost e price (off_fit a S)).1
  change 16 + 16 ≤ Sᶜ.card + 4 * width G + finrank F (part b S) at pay
  omega

end Audit43.Binary.Eight.Early
end

-- EarlyBlocks
noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset

variable {I : Type} {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {S : Finset I} {x y : Level}

variable [Fintype I]

def Simultaneous (x : Level) (a b c : M →ₗ[F] (I → F)) :=
  Layer x a ∧ Layer x b ∧ Layer x c

theorem Simultaneous.advance (s : Simultaneous x a b c)
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ra : RulingStart a) (rb : RulingStart b) (rc : RulingStart c)
    (step : Evolves x y) (three : y.three ≤ 17) (four : y.four ≤ 22) :
    Simultaneous y a b c :=
  ⟨iterate e n ra rb rc step s.1 s.2.1 s.2.2 three four,
   iterate e.cycle n rb rc ra step s.2.1 s.2.2 s.1 three four,
   iterate e.cycle.cycle n rc ra rb step s.2.2 s.1 s.2.1 three four⟩

omit [Fintype I] in
theorem finish (h : Layer done a) : PlaneSupports a := by
  intro H S fit sm
  obtain ⟨u,v,w,x,y,z,r,s,t⟩ := h _ _ fit sm
  exact ⟨u,v,w,x,y,z,r,s,t⟩

/-- A triple of size at least seventeen and full rulings of size at least
twenty-two suffice. The seven-dimensional entry is 29 without a flag check. -/
theorem support_iteration (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ra : RulingStart a) (rb : RulingStart b) (rc : RulingStart c) :
    PlaneSupports a ∧ PlaneSupports b ∧ PlaneSupports c := by
  have s : Simultaneous seed a b c :=
    ⟨layer_seed e,layer_seed e.cycle,layer_seed e.cycle.cycle⟩
  have t := s.advance e n ra rb rc seed_step (by decide) (by decide)
  have u := t.advance e n ra rb rc first_step (by decide) (by decide)
  have v := u.advance e n ra rb rc second_step (by decide) (by decide)
  have w := v.advance e n ra rb rc third_step (by decide) (by decide)
  exact ⟨finish w.1,finish w.2.1,finish w.2.2⟩

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset

-- SquareGeneric
/-! Surjections survive a one-parameter perturbation away from finitely many values. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Polynomial
variable {E D : Type} [AddCommGroup E] [Module K E] [AddCommGroup D] [Module K D]
  [FiniteDimensional K D]

omit [Algebra F K] [CharP K 2] in
theorem generic (A B C' : E →ₗ[K] D) (sur : Function.Surjective A) :
    {s : K | ¬ Function.Surjective (A + s • B + s^2 • C')}.Finite := by
  obtain ⟨R,r⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let j := Fin (finrank K D)
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis K D)
  let T : Matrix j j K[X] := Matrix.of fun i l =>
    C (e (A.comp R) i l) + X * C (e (B.comp R) i l) + X^2 * C (e (C'.comp R) i l)
  have val (s : K) :
      eval s T.det = (e ((A + s • B + s^2 • C').comp R)).det := by
    rw [← coe_evalRingHom,RingHom.map_det]
    congr 1
    ext i l
    simp [RingHom.mapMatrix_apply,T,LinearMap.add_comp,LinearMap.smul_comp]
    ring
  have nn : T.det ≠ 0 := by
    intro z
    have m := val 0
    rw [z,eval_zero,zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero,r] at m
    change (0 : K) = (e 1).det at m
    simp at m
  apply (finite_setOfPred_isRoot nn).subset
  intro s h
  change eval s T.det = 0
  rw [val]
  by_contra bad
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr bad)
  have z := u.map e.symm
  rw [e.symm_apply_apply,LinearMap.isUnit_iff_range_eq_top] at z
  apply h
  exact LinearMap.range_eq_top.mp (top_unique (z.ge.trans (LinearMap.range_comp_le_range _ _)))
end

-- SquarePair
/-! A four-dimensional pencil with no onto evaluation has a common two-dimensional image. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem pencil (wk : width H ≤ 2) (d : finrank F H = 4)
    (small : ∀ v, finrank F (evaluate H v).range ≤ 2) : height H ≤ 2 := by
  obtain ⟨u,hu⟩ := active (H:=H) (by omega)
  let L := slice H u
  have dl : 2 ≤ finrank F L := by
    have := slice_rank H u
    have := small u
    unfold L
    omega
  obtain ⟨v,hv⟩ := active (H:=L) (by omega)
  have wu : width L < width H := slice_width hu
  have wv := slice_width hv
  have z := rectangle (slice L v)
  rw [show width (slice L v) = 0 by omega,zero_mul] at z
  have low : 2 ≤ finrank F (evaluate L v).range := by
    have := slice_rank L v
    omega
  have sub : (evaluate L v).range ≤ (evaluate H v).range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨_,slice_le H u x.property⟩,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le sub ((small v).trans low)
  let U := (evaluate H (u+v)).range
  apply (height_le (P:=U) ?_).trans (small _)
  intro x hx
  have mvx : mv x v ∈ U := by
    obtain ⟨y,ey⟩ := eq.ge (show mv x v ∈ (evaluate H v).range from ⟨⟨x,hx⟩,rfl⟩)
    refine ⟨⟨_,slice_le H u y.property⟩,?_⟩
    rw [map_add,LinearMap.add_apply]
    exact (congrArg (· + evaluate L v y) (mem_slice.mp y.property).2).trans
      ((zero_add _).trans ey)
  have mux : mv x u ∈ U := by
    have both : evaluate H u ⟨x,hx⟩ + evaluate H v ⟨x,hx⟩ ∈ U :=
      ⟨⟨x,hx⟩,by rw [map_add,LinearMap.add_apply]⟩
    exact (U.add_mem_iff_left mvx).mp both
  have k := dims H
  have l := dims L
  have vl : finrank F (orth L) = 3 := by omega
  have vh : 2 ≤ finrank F (orth H) := by omega
  apply fun y => extend_line (le_top : orth L ≤ ⊤)
    (by rw [finrank_top,vdim,vl]) (Submodule.mem_top : v ∈ (⊤ : Submodule F V))
    hv _ mvx y Submodule.mem_top
  intro _
  exact extend_line (orth_anti (slice_le H u)) (by rw [vl]; exact Nat.succ_le_succ vh) (in_slice_orth H u) hu
    (fun t ht => by rw [mem_orth.mp ht x hx]; exact U.zero_mem) mux
end

-- SquareCuts
/-! A cheap seven-space admits a pair of evaluations onto a six-space. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem cut22 {J : Space} (h : height H = 3) (w : width H = 3)
    (sub : J ≤ H) (dim : 5 ≤ finrank F J) (small : width J ≤ 2) : Cost H 22 := by
  have high := height_mono sub
  have low := (rectangle J).trans (Nat.mul_le_mul_right _ small)
  have bot := (rectangle J).trans (Nat.mul_le_mul_left _ (show height J ≤ 3 by omega))
  have cost : Cost J 18 := by
    apply cost_rev
    have hh : height (rev J) = 2 := by rw [height,rev_rev]; omega
    have ww : width (rev J) = 3 := by change height J = 3; omega
    exact weak (growth_two _ hh (by rw [dim_rev,ww]; omega)) (by omega)
  exact cut sub cost (by omega)

theorem pair_exists (h : height H = 3) (w : width H = 3) (big : 7 ≤ finrank F H)
    (bad : ¬ Cost H 22) :
    finrank F H = 7 ∧ ∃ v u, finrank F (slice (slice H v) u) = 1 := by
  have four (v : V) (hv : v ∉ orth H) : finrank F (slice H v) = 4 := by
    have wc := slice_width hv
    have dc := slice_dim H v
    by_contra nope
    exact bad (cut22 h w (slice_le H v) (by omega) (by omega))
  obtain ⟨x,hx⟩ := active (H:=H) (by omega)
  constructor
  · have := four x hx
    have := slice_dim H x
    omega
  by_contra! no
  have one (v : V) (hv : v ∉ orth H) :
      width (slice H v) ≤ 2 ∧ height (slice H v) ≤ 2 ∧ finrank F (slice H v) = 4 := by
    have wc := slice_width hv
    have dc := four v hv
    refine ⟨by omega,pencil (by omega) dc ?_,dc⟩
    intro u
    have := slice_rank (slice H v) u
    have := height_mono (slice_le H v)
    have := image_bound (slice H v) u
    have := no v u
    omega
  obtain ⟨v,hv⟩ := active (H:=H) (by omega)
  let K := slice H v
  obtain ⟨kw,kh,kd⟩ : width K ≤ 2 ∧ height K ≤ 2 ∧ finrank F K = 4 := one v hv
  obtain ⟨u,hu⟩ := active (H:=K) (by omega)
  have uh : u ∉ orth H := fun e => hu (orth_anti (slice_le H v) e)
  let J := slice H u
  obtain ⟨jw,jh,jd⟩ : width J ≤ 2 ∧ height J ≤ 2 ∧ finrank F J = 4 := one u uh
  let L := slice K u
  have lk : L ≤ K := slice_le K u
  have lj : L ≤ J := by
    intro x hx
    obtain ⟨hk,hx'⟩ := mem_slice.mp (show x ∈ slice K u from hx)
    exact mem_slice.mpr ⟨slice_le H v hk,hx'⟩
  have ll : width L < width K := slice_width hu
  have ld : finrank F K ≤ height K + finrank F L := slice_dim K u
  have sz := (rectangle L).trans (Nat.mul_le_mul_right (height L) (show width L ≤ 1 by omega))
  have ek := same_orth lk (le_antisymm (height_mono lk) (by omega))
  have ej := same_orth lj (le_antisymm (height_mono lj) (by omega))
  have sh := (sum_height (ej.symm.trans ek)).trans kh
  have lt : J < J ⊔ K := lt_of_le_not_ge le_sup_left
    (fun sub => hu (orth_anti (show K ≤ J from le_trans le_sup_right sub) (in_slice_orth H u)))
  have sd := Submodule.finrank_lt_finrank_of_lt lt
  have high : 3 ≤ width (J ⊔ K) := by
    by_contra! low
    have e := (rectangle (J ⊔ K)).trans
      (Nat.mul_le_mul (show width (J ⊔ K) ≤ 2 by omega) sh)
    omega

  have sub : J ⊔ K ≤ H := sup_le (slice_le H u) (slice_le H v)
  apply bad
  apply cost_rev
  exact cut22 (by rw [height,rev_rev]; exact w) h (rev_mono sub) (by rw [dim_rev]; omega) sh
end

-- SquareFrame
/-! Two binary rows are free. A third one detects the remaining line. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

structure Frame (H : Space) where
  f : V
  g : V
  l : V
  detect : ∀ x : H, rowAction f x.val = 0 → rowAction g x.val = 0 →
    rowAction l x.val = 0 → x = 0

def Frame.Free (p : Frame H) : Prop :=
  ∀ v ∈ Out (rev H), ∀ w ∈ Out (rev H),
    ∃ x : H, rowAction p.f x.val = v ∧ rowAction p.g x.val = w

theorem flip_eval (x : H) (v : V) :
    mv ((turn H).symm x).val v = rowAction v x.val := by
  change mv (transpose4 x.val) v = _
  ext i
  simp [mv,transpose4,rowAction,mul_comm]

theorem get_frame (h : height H = 3) (w : width H = 3) (big : 7 ≤ finrank F H)
    (bad : ¬ Cost H 22) : finrank F H = 7 ∧ ∃ p : Frame H, p.Free := by
  have hh : height (rev H) = 3 := by rw [height,rev_rev,w]
  obtain ⟨d,f,g,r⟩ := pair_exists hh h (by rw [dim_rev]; exact big) (fun c => bad (cost_rev c))
  let J := rev H
  let D := slice (slice J f) g
  let A (v : V) := (evaluate J v).codRestrict (Out J) (fun x => values J x v)
  let B := (A f).prod (A g)
  have eq : B.ker.map J.subtype = D := by
    rw [show B = _ from (rfl : B = (A f).prod (A g)),LinearMap.ker_prod]
    ext x
    rw [mem_slice,mem_slice]
    constructor
    · rintro ⟨y,⟨p,q⟩,rfl⟩
      exact ⟨⟨y.property,congrArg Subtype.val (LinearMap.mem_ker.mp p)⟩,
        congrArg Subtype.val (LinearMap.mem_ker.mp q)⟩
    · rintro ⟨⟨p,q⟩,z⟩
      exact ⟨⟨x,p⟩,⟨LinearMap.mem_ker.mpr (Subtype.ext q),LinearMap.mem_ker.mpr (Subtype.ext z)⟩,rfl⟩
  have sur : Function.Surjective B := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_prod,out_dim,show height J = 3 from hh]
    have rk := B.finrank_range_add_finrank_ker
    rw [← Submodule.finrank_map_subtype_eq J B.ker,eq,show finrank F D = 1 from r,
      show finrank F J = 7 from d] at rk
    omega
  obtain ⟨l,hl⟩ := active (H:=D) (by exact r.symm ▸ Nat.zero_lt_one)
  have z : slice D l = ⊥ := by
    have lt : slice D l < D := lt_of_le_not_ge (slice_le D l)
      (fun q => hl (orth_anti q (in_slice_orth D l)))
    have low := Submodule.finrank_lt_finrank_of_lt lt
    rw [show finrank F D = 1 from r] at low
    exact Submodule.finrank_eq_zero.mp (by omega)
  rw [dim_rev] at d
  refine ⟨d,⟨⟨f,g,l,?_⟩,?_⟩⟩
  swap
  · intro v hv w hw
    obtain ⟨y,ey⟩ := sur (⟨v,hv⟩,⟨w,hw⟩)
    refine ⟨turn H y,?_⟩
    rw [← flip_eval,← flip_eval,LinearEquiv.symm_apply_apply]
    exact ⟨congrArg (fun p : Out J × Out J => p.1.val) ey,
      congrArg (fun p : Out J × Out J => p.2.val) ey⟩
  intro x p q t
  rw [← flip_eval] at p q t
  have m : ((turn H).symm x).val ∈ slice D l :=
    mem_slice.mpr ⟨mem_slice.mpr ⟨mem_slice.mpr ⟨((turn H).symm x).property,p⟩,q⟩,t⟩
  rw [z] at m
  apply (turn H).symm.injective
  rw [map_zero]
  exact Subtype.ext m
end

end Audit43.Binary.Eight.Early.SquareGrowth
end
