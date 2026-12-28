import BinaryMM.C26ShortWords

/-!
# 27. From local estimates to support bounds
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- FirstRate
/-! A label with more than seven shared positions pays twice. At six
zero labels, a fourteen must use at least one such position. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

open Scene

namespace View
variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  {g : X →ₗ[F] (I → F)} {i j : I}

def rate (g : X →ₗ[F] (I → F)) (i : I) : ℕ :=
  1 + if (core g i).card ≤ 7 then 0 else 1

def tariff14 (z : ℕ) : ℕ :=
  if z ≤ 5 then 14-z else if z = 6 then 9 else 2*(14-z)

omit [FiniteDimensional F X] in
theorem core_single (five : (zeroes g).card = 6) (six : (core g i).card ≤ 7)
    (hi : i ∉ zeroes g) (hj : j ∉ zeroes g) (h : mark g i = mark g j) : i = j := by
  have eq : insert i (zeroes g) = core g i := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩) (core_in _ _)
    rw [card_insert_of_notMem hi,five]
    exact six
  have m : j ∈ core g i := mem_filter.mpr ⟨mem_univ _,Or.inr h.symm⟩
  rw [← eq] at m
  exact ((mem_insert.mp m).resolve_right hj).symm

theorem singleton_bound (five : (zeroes g).card = 6)
    (d : finrank F (seen g c x) = 3) :
    ((supp c x \ zeroes g).filter fun i => (core g i).card ≤ 7).card ≤ 7 := by
  obtain ⟨inst,_⟩ := binary_size (D X)
  let A := (supp c x \ zeroes g).filter fun i => (core g i).card ≤ 7
  have inj : Set.InjOn (mark g) A := by
    intro i hi j hj eq
    have m := mem_filter.mp hi
    have n := mem_filter.mp hj
    exact core_single five m.2 (mem_sdiff.mp m.1).2 (mem_sdiff.mp n.1).2 eq
  have absent : 0 ∉ A.image (mark g) := by
    intro m
    obtain ⟨i,h,e⟩ := mem_image.mp m
    exact (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have inc : insert 0 (A.image (mark g)) ⊆ univ.filter fun l => l ∈ seen g c x := by
    intro l m
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp m with rfl|n
    · exact Submodule.zero_mem _
    obtain ⟨i,h,rfl⟩ := mem_image.mp n
    exact marked (mem_sdiff.mp (mem_filter.mp h).1).1
  have size := card_le_card inc
  rw [card_insert_of_notMem absent,card_image_of_injOn inj,← Fintype.card_subtype,cardF,d] at size
  change A.card ≤ 7
  omega

theorem min_rate (d : finrank F (seen g c x) = 3)
    (wt : weight c x = 14) (sub : zeroes g ⊆ supp c x) :
    tariff14 (zeroes g).card ≤ ∑ i ∈ supp c x \ zeroes g, rate g i := by
  let A := supp c x \ zeroes g
  let p := fun i => (core g i).card ≤ 7
  have k : A.card = 14 - (zeroes g).card :=
    (card_sdiff_of_subset sub).trans (congrArg (· - (zeroes g).card) wt)
  have price : ∑ i ∈ A, rate g i = A.card + (A.filter fun i => ¬p i).card := by
    unfold rate
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
    congr 1
    have e (i : I) : (if (core g i).card ≤ 7 then 0 else 1 : ℕ) =
        if ¬p i then 1 else 0 := by unfold p; split <;> simp_all only
    simp only [e,sum_boole,Nat.cast_id]
  change _ ≤ ∑ i ∈ A, rate g i
  rw [price]
  have both := card_filter_add_card_filter_not (s:=A) p
  unfold tariff14
  split
  · omega
  split
  next h =>
    have b : (A.filter p).card ≤ 7 := singleton_bound h d
    omega
  next z =>
    have none : A.filter p = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i m
      obtain ⟨h,k⟩ := mem_filter.mp m
      have e := core_more g (mem_sdiff.mp h).2
      unfold p at k
      omega
    rw [none,card_empty] at both
    omega

theorem arithmetic14 (z n : ℕ) (h : z ≤ 9)
    (lim : n * tariff14 z ≤ (38-z)*4) : n ≤ 14 := by
  interval_cases z <;> norm_num [tariff14] at lim <;> omega

variable (f : View a b c u v) {P : Submodule F V} (p : finrank F P = 2)
  {i : I} {A : Finset M}
include f p

local notation "Λ" => leftLabels b P

theorem per_image (sub : ∀ x ∈ A, x ∈ neighbour b c u v)
    (mem : ∀ x ∈ A, Fourteen c P x) : A.card ≤ 14 := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,mx⟩
  · simp
  let Z := zeroes Λ
  let N := free b u v \ Z
  have inc (y) (m : y ∈ A) : Z ⊆ supp c y := by
    intro i mi
    rw [f.saturated p (mem y m),(mem_filter.mp mi).2]
    exact Submodule.zero_mem _
  have size : N.card ≤ 38-Z.card := by
    unfold N
    rw [card_sdiff_of_subset ((inc x mx).trans (in_free (sub x mx)))]
    exact Nat.sub_le_sub_right f.free_cap _
  let g := fun y i => if i ∈ supp c y then rate Λ i else 0
  have lo (y) (my : y ∈ A) : tariff14 Z.card ≤ ∑ i ∈ N, g y i := by
    have eq : N.filter (fun i => i ∈ supp c y) = supp c y \ Z := by
      ext i
      simp only [N,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨in_free (sub _ my) h.1,h.2⟩,h.1⟩⟩
    unfold g
    rw [← sum_filter,eq]
    exact min_rate (f.exact_dim p (mem _ my)) (mem _ my).wt (inc _ my)
  have hi (i) (mi : i ∈ N) : ∑ y ∈ A, g y i ≤ 4 := by
    have ni : mark Λ i ≠ 0 := fun h => (mem_sdiff.mp mi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    let B := A.filter fun y => i ∈ supp c y
    have uses (y) (my : y ∈ B) : usesAt c P i y := ⟨mem _ (mem_filter.mp my).1,(mem_filter.mp my).2⟩
    unfold g
    rw [← sum_filter,sum_const,smul_eq_mul]
    change B.card * rate Λ i ≤ 4
    by_cases e : (core Λ i).card ≤ 7
    · simpa only [rate,e,ite_true,add_zero,mul_one] using
        f.users4 p ni uses (fun _ h => sub _ (mem_filter.mp h).1)
    have small := f.narrow_core p ni (by omega) (by omega) uses
    rw [rate,ite_eq_right e]
    omega
  have d := sum_le_sum lo
  rw [sum_comm] at d
  have bound := d.trans (sum_le_sum hi)
  simp only [sum_const,smul_eq_mul] at bound
  have z : Z.card ≤ 9 := zero_bound (label_bound f.tb f.card p)
  exact arithmetic14 _ _ z (bound.trans (Nat.mul_le_mul_right _ size))

omit p in
theorem through_two14 (sub : U ≤ neighbour b c u v) : (batch c U 2 14).card ≤ (batch c U 2 12).card + 98 := by
  let A := batch c U 2 14
  let B := A.filter fun x => weight c x = 14
  have m (x) (h : x ∈ B) := mem_batch.mp (mem_filter.mp h).1
  have q : B.card ≤ 7*14 := by
    refine f.by_plane (fun _ h => sub (m _ h).1) (fun _ h => (m _ h).2.1) ?_
    intro P d
    apply f.per_image d (fun _ h => sub (m _ (mem_filter.mp h).1).1)
    intro x hx
    obtain ⟨n,k⟩ := mem_filter.mp hx
    exact ⟨k.ge,(m _ n).2.1,(mem_filter.mp n).2⟩
  have cover : A ⊆ batch c U 2 12 ∪ B := by
    intro x h
    obtain ⟨a,b,k⟩ := mem_batch.mp h
    have no := (f.left_rule b).impossible.1
    by_cases n : weight c x ≤ 12
    · exact mem_union_left _ (mem_batch.mpr ⟨a,b,n⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,by omega⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  exact bound.trans (Nat.add_le_add le_rfl q)

end View
end

-- FirstThree
/-! Full and nearly full disjoint rulings at rank three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

namespace View
variable (f : View a b c u v)
include f

theorem full_size (nt : t ≠ 0) : (voidAt a t ⊤).card ≤ 14 := by
  have lo := (f.fa t nt).2 ⊤ (by rw [finrank_top,vdim]) _ (void_fit a t ⊤)
  rw [card_compl] at lo
  have := f.card
  omega

theorem three_size {P : Submodule F V} (nt : t ≠ 0) (d : 3 ≤ finrank F P) :
    (voidAt a t P).card ≤ 17 := by
  obtain ⟨Q,le,e⟩ := take_dim P d
  have tri : Lower (a.comp (imageRuling t)) 3 25 := next_lower (f.pa t nt).2 (by intro p q k; omega)
  have lo := tri Q e _ (void_fit a t Q)
  rw [card_compl] at lo
  have := card_le_card (clip_inclusion a t Q P le)
  have := f.card
  omega

theorem full_free (nt : t ≠ 0) (h : weight b (ruling u v) = 4) :
    (voidAt a t ⊤ ∩ Scene.free b u v).card ≤ 13 := by
  let y := ruling u v
  let K := leftKey y
  have z := label_free f.exact.cycle.cycle (P:=K) le_rfl h
  have cost : finrank F K = 3 := by
    have n : y ≠ 0 := by
      change weight b y = 4 at h
      rintro e
      simp [e,weight,supp,ones] at h
    have r := InvPair.nz_rank n
    have q : rk y ≤ 1 := simple_bound f.col
    have d := dims (rev (lineOf y))
    change height (lineOf y) + finrank F (orth (rev (lineOf y))) = 4 at d
    rw [height_line,rev_line] at d
    unfold K leftKey nullPlane
    omega
  let Z := voidAt a t ⊤ ∩ Scene.free b u v
  have inc : Z ∪ supp b y ⊆ voidAt a t K := by
    intro i m
    rcases mem_union.mp m with mi|mi
    · exact clip_inclusion a t K ⊤ le_top (mem_inter.mp mi).1
    have l : mark (leftLabels a K) i ∈ seen (leftLabels a K) b y := marked mi
    rw [show seen (leftLabels a K) b y = ⊥ from Submodule.finrank_eq_zero.mp z] at l
    change mark (leftLabels a K) i = 0 at l
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro q k
    let X := fun j => t j • (⟨q,k⟩ : K)
    have eq : transpose4 (copy K X) = imageRuling t q := by ext; rfl
    rw [← eq]
    exact LinearMap.congr_fun l X
  have dis : Disjoint Z (supp b y) :=
    disjoint_left.mpr fun i m => mem_compl.mp (mem_inter.mp m).2
  have lim := (card_le_card inc).trans (f.three_size nt cost.ge)
  rw [card_union_of_disjoint dis,show (supp b y).card = 4 from h] at lim
  change Z.card ≤ 13
  omega

theorem large (m : x ∈ neighbour b c u v) (r : rk x = 3) :
    13 ≤ weight c x ∧
    (weight b (ruling u v) = 4 → 15 ≤ weight c x) ∧
    (weight c x ≤ 14 → depth a c x = 4) ∧
    (weight c x ≤ 15 → 2 ≤ finrank F (hidden b c u x)) ∧
    (weight c x ≤ 16 → finrank F (hidden b c u x) ≤ 1 → 3 ≤ depth a c x) := by
  have z := f.room m
  have k := f.shadow m
  have budget := test_budget f.exact x
  dsimp only at z budget
  obtain ⟨t,nt,zero⟩ := root_exists r
  have lim := clip_min f.exact r nt zero
  have ub := (Submodule.finrank_le (clip a c t x)).trans vdim.le
  have dep : depth a c x = 4 → weight c x ≤ 14 ∧
      (weight b (ruling u v) = 4 → weight c x ≤ 13) := by
    intro t'
    have top : clip a c t x = ⊤ :=
      Submodule.eq_top_of_finrank_eq (show finrank F _ = 4 by omega |>.trans vdim.symm)
    have sub := clip_in a c t x
    rw [top] at sub
    exact ⟨(card_le_card sub).trans (f.full_size nt),fun h =>
      (card_le_card (subset_inter sub (Scene.in_free m))).trans (f.full_free nt h)⟩
  unfold depth at *
  change 4*rk x ≤ weight c x ∧ _ at budget
  omega

theorem full14 (nt : t ≠ 0) (root : mv x t = 0)
    (mem : x ∈ neighbour b c u v) (r : rk x = 3) (h : weight c x ≤ 14) :
    supp c x ⊆ voidAt a t ⊤ := by
  have q := f.large mem r
  have d : finrank F (clip a c t x) = 4 := by
    have := clip_min f.exact r nt root
    have z := (Submodule.finrank_le (clip a c t x)).trans vdim.le
    omega
  have eq : clip a c t x = ⊤ := Submodule.eq_top_of_finrank_eq (d.trans vdim.symm)
  have e := clip_in a c t x
  rwa [eq] at e

end View
end

-- FirstKernel
/-! A rank-three sixteen avoiding a ruling triple has all but at most one
position of the triple's complement. For a fixed kernel line the supports
are pairwise disjoint outside the full ruling's complement. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {D : Finset M}
namespace View
variable (f : View a b c u v)
include f

theorem user_dim (nt : t ≠ 0) (m : User a c t x) :
    3 ≤ finrank F (clip a c t x) := m.deep.trans (clip_min f.exact m.rank nt m.root)

theorem fit17 (nt : t ≠ 0) (hx : User a c t x) :
    (voidAt a t (clip a c t x)).card ≤ 17 :=
  f.three_size nt (f.user_dim nt hx)

theorem joint (nt : t ≠ 0) (hx : User a c t x) (hy : User a c t y) (n : x ≠ y) :
    clip a c t x ⊔ clip a c t y = ⊤ := by
  let P := clip a c t x
  let Q := clip a c t y
  have ntlt : P < P ⊔ Q := by
    apply lt_of_le_not_ge le_sup_left
    intro back
    have inc : supp c x ⊆ voidAt a t Q :=
      (clip_in a c t x).trans (clip_inclusion a t Q P (le_sup_right.trans back))
    have j := card_le_card (union_subset inc (clip_in a c t y))
    have m := union_budget c x y
    have l := f.four _ ((Square.add_zero_iff _ _).not.mpr n)
    rw [hx.size,hy.size] at m
    have : (voidAt a t Q).card ≤ 17 := f.fit17 nt hy
    omega
  have h := Submodule.finrank_lt_finrank_of_lt ntlt
  have d : 3 ≤ finrank F P := f.user_dim nt hx
  have ub := (Submodule.finrank_le (P ⊔ Q : Submodule F V)).trans vdim.le
  change (P ⊔ Q : Submodule F V) = ⊤
  exact Submodule.eq_of_le_of_finrank_eq le_top (by rw [finrank_top,vdim]; omega)

theorem bound_users (nt : t ≠ 0) (mem : ∀ x ∈ D, User a c t x)
    (sub : ∀ x ∈ D, x ∈ neighbour b c u v) :
    D.card ≤ 12 ∧ (weight b (ruling u v) = 4 → D.card ≤ 8) := by
  let Z := voidAt a t ⊤
  let H := Scene.free b u v
  let k := (H ∩ Z).card
  let tail := fun x => supp c x \ Z
  have ub : k ≤ 14 := (card_le_card inter_subset_right).trans (f.full_size nt)
  have many : D.card * (16-k) ≤ (D.biUnion tail).card := by
    rw [card_biUnion]
    · rw [← smul_eq_mul,← sum_const]
      apply sum_le_sum
      intro x m
      have hi : (supp c x ∩ Z).card ≤ k :=
        card_le_card (inter_subset_inter_right (Scene.in_free (sub _ m)))
      have e := card_sdiff_add_card_inter (supp c x) Z
      rw [show (supp c x).card = 16 from (mem _ m).size] at e
      unfold tail
      omega
    intro x hx y hy n
    refine disjoint_left.mpr fun i mx my => (mem_sdiff.mp mx).2 ?_
    refine mem_filter.mpr ⟨mem_univ _,fun r _ => ?_⟩
    have top : r ∈ clip a c t x ⊔ clip a c t y := by
      rw [f.joint nt (mem x hx) (mem y hy) n]
      trivial
    obtain ⟨p,mp,q,mq,eq⟩ := Submodule.mem_sup.mp top
    have up := (mem_filter.mp (clip_in a c t x (mem_sdiff.mp mx).1)).2 p mp
    have uq := (mem_filter.mp (clip_in a c t y (mem_sdiff.mp my).1)).2 q mq
    rw [← eq,map_add,map_add,Pi.add_apply,up,uq,add_zero]
  have inc : D.biUnion tail ⊆ H \ Z := by
    intro i m
    obtain ⟨x,hx,mx⟩ := mem_biUnion.mp m
    obtain ⟨p,q⟩ := mem_sdiff.mp mx
    exact mem_sdiff.mpr ⟨Scene.in_free (sub _ hx) p,q⟩
  have k' := card_sdiff_add_card_inter H Z
  have z : H.card ≤ 38 := f.free_cap
  have lim : D.card * (16-k) + k ≤ 38 :=
    (Nat.add_le_add_right (many.trans (card_le_card inc)) _).trans (k'.le.trans z)
  constructor
  · by_contra! bad
    have := (Nat.add_le_add_right (Nat.mul_le_mul_right (16-k) bad) k).trans lim
    omega
  intro four
  by_contra! bad
  have := (Nat.add_le_add_right (Nat.mul_le_mul_right (16-k) bad) k).trans lim
  have hi : k ≤ 13 := by unfold k H Z; rw [inter_comm]; exact f.full_free nt four
  omega

end View
end

-- FirstVisible
/-! Cumulative rank-three counts at a four or five. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

variable {D : Finset M}

private theorem first_directions15 : (pts V).card = 15 := by
  have := pts_count (X:=V)
  rw [vdim] at this
  omega

private theorem first_root_sum (cost : V → ℕ) (rank : ∀ x ∈ D, rk x = 3)
    (cap : ∀ t : V, t ≠ 0 → (D.filter fun x => mv x t = 0).card ≤ cost t) :
    D.card ≤ ∑ t ∈ pts V, cost t := by
  let A := fun t => D.filter fun x => mv x t = 0
  have s : D ⊆ (pts V).biUnion A := by
    intro x m
    obtain ⟨t,nt,e⟩ := root_exists (rank x m)
    exact mem_biUnion.mpr ⟨t,mem_pts.mpr nt,mem_filter.mpr ⟨m,e⟩⟩
  exact (card_le_card s).trans ((card_biUnion_le).trans
    (sum_le_sum fun t m => cap t (mem_pts.mp m)))

namespace View
variable (f : View a b c u v)
include f

theorem plane_dim_le (m : w ∈ directions v) :
    finrank F (neighbour b c u v ⊓ neighbour b c u w : Space) ≤ 4 := by
  obtain ⟨ne,h⟩ := mem_erase.mp m
  exact f.small u f.row _ (plane_dim f.col (mem_erase.mp h).1 ne.symm) _
    fun z mz x mx => hidden_iff.mp ((show Submodule.span F {v} ⊔ Submodule.span F {w}
      ≤ hidden b c u x from sup_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hidden_iff.mpr mx.1))
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (hidden_iff.mpr mx.2))) mz)

theorem avail (m : w ∈ directions v) : (available b u v w).card ≤ 21 := by
  obtain ⟨ne,h⟩ := mem_erase.mp m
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
  have lower := pair_plane (f.pb u f.row).1 f.col (mem_erase.mp h).1 ne.symm z y
  have n := f.card
  change (s ∪ t)ᶜ.card ≤ 21
  rw [card_compl]
  omega

theorem visible (D : Finset M) (mem : ∀ x ∈ D, x ∈ neighbour b c u v)
    (length : ∀ x ∈ D, 15 ≤ weight c x) (seen : ∀ x ∈ D, 2 ≤ finrank F (hidden b c u x)) :
    D.card ≤ 56 := by
  let z := fun x w => if w ∈ hidden b c u x then (1:ℕ) else 0
  have low (x) (m : x ∈ D) : 2 ≤ ∑ w ∈ directions v, z x w := by
    simp only [z,sum_boole,Nat.cast_id]
    exact hidden_count x c b u v (seen x m)
  have high (w) (m : w ∈ directions v) : (∑ x ∈ D, z x w) ≤ 8 := by
    simp only [z,sum_boole,Nat.cast_id]
    let T := D.filter fun x => w ∈ hidden b c u x
    let H := neighbour b c u v ⊓ neighbour b c u w
    change T.card ≤ 8
    rcases T.eq_empty_or_nonempty with h|⟨x,hx⟩
    · rw [h]; simp
    have inH : T ⊆ InvPair.hull H := by
      intro y h
      obtain ⟨a,b⟩ := mem_filter.mp h
      exact InvPair.mem_hull.mpr ⟨mem _ a,hidden_iff.mp b⟩
    have long (y) (h : y ∈ T) : 15 ≤ weight c y := length _ (mem_filter.mp h).1
    have fit (y) (h : y ∈ T) := available_fit (mem _ (mem_filter.mp h).1) (mem_filter.mp h).2
    have dis : Disjoint T (InvPair.shift x T) := by
      refine disjoint_left.mpr fun y hy hxy => ?_
      have u := long _ hx
      have p := long _ hy
      have l := long _ (InvPair.mem_shift.mp hxy)
      have k := area (fit _ hx) (fit _ hy)
      have a := f.avail m
      omega
    have count := card_le_card (union_subset inH
      (InvPair.shift_sub (InvPair.mem_hull.mp (inH hx)) inH))
    rw [card_union_of_disjoint dis,InvPair.shift_card,InvPair.hull_card] at count
    have big : 2 ^ finrank F H ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (f.plane_dim_le m)
    omega
  have left := sum_le_sum low
  rw [sum_comm] at left
  have b := left.trans (sum_le_sum high)
  simp only [sum_const,smul_eq_mul,direction_count f.col] at b
  omega

theorem through14 (sub : U ≤ neighbour b c u v) : (batch c U 3 14).card ≤ 15 := by
  have sum := first_root_sum (D:=batch c U 3 14) (fun _ => 1)
    (fun _ h => (mem_batch.mp h).2.1) (by
      intro t nt
      apply card_le_one.mpr
      intro x mx y my
      obtain ⟨hx,rx⟩ := mem_filter.mp mx
      obtain ⟨hy,ry⟩ := mem_filter.mp my
      obtain ⟨ix,r,h⟩ := mem_batch.mp hx
      obtain ⟨iy,s,k⟩ := mem_batch.mp hy
      by_contra ne
      have lo := (f.large (sub ix) r).1
      have hi := (f.large (sub iy) s).1
      have small := card_le_card (union_subset (f.full14 nt rx (sub ix) r h)
        (f.full14 nt ry (sub iy) s k))
      have wt := f.four _ ((Square.add_zero_iff x y).not.mpr ne)
      have cost := union_budget c x y
      have := f.full_size nt
      omega)
  simpa [first_directions15] using sum

theorem through_three (sub : U ≤ neighbour b c u v) :
    (batch c U 3 15).card ≤ (batch c U 3 14).card + 56 ∧
    (batch c U 3 16).card ≤ (batch c U 3 14).card + 56 +
      (if weight b (ruling u v) = 4 then 120 else 180) := by
  let A := batch c U 3 16
  let B := A.filter fun x => 15 ≤ weight c x
  let p := fun x => 2 ≤ finrank F (hidden b c u x)
  have left : (B.filter p).card ≤ 56 := f.visible _
    (fun _ h => sub (mem_batch.mp (mem_filter.mp (mem_filter.mp h).1).1).1)
    (fun _ h => (mem_filter.mp (mem_filter.mp h).1).2)
    (fun _ h => (mem_filter.mp h).2)
  have first : batch c U 3 15 ⊆ batch c U 3 14 ∪ B.filter p := by
    intro x h
    obtain ⟨m,r,k⟩ := mem_batch.mp h
    by_cases e : weight c x ≤ 14
    · exact mem_union_left _ (mem_batch.mpr ⟨m,r,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_batch.mpr ⟨m,r,by omega⟩,by omega⟩,(f.large (sub m) r).2.2.2.1 k⟩)
  have lo := (card_le_card first).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl left))
  refine ⟨lo,?_⟩
  let C := B.filter fun x => ¬p x
  have data (x) (m : x ∈ C) : x ∈ U ∧ rk x = 3 ∧ weight c x = 16 ∧ 3 ≤ depth a c x := by
    obtain ⟨h,e⟩ := mem_filter.mp m
    obtain ⟨j,r,k⟩ := mem_batch.mp (mem_filter.mp h).1
    have z := f.large (sub j) r
    unfold p at e
    exact ⟨j,r,by omega,z.2.2.2.2 k (by omega)⟩
  let k := if weight b (ruling u v) = 4 then 8 else 12
  have right := first_root_sum (D:=C) (fun _ => k) (fun x m => (data x m).2.1) (by
    intro t nt
    have claim := f.bound_users (D:=C.filter fun x => mv x t = 0) nt (by
      intro x m
      obtain ⟨q,e⟩ := mem_filter.mp m
      obtain ⟨_,r,k,d⟩ := data x q
      exact ⟨e,r,k,d⟩) (fun x m => sub (data x (mem_filter.mp m).1).1)
    unfold k
    split
    · exact claim.2 ‹_›
    exact claim.1)
  simp only [sum_const,smul_eq_mul,first_directions15] at right
  have q : (B.filter p).card + C.card = B.card := card_filter_add_card_filter_not p
  have cover : A ⊆ batch c U 3 14 ∪ B := by
    intro x m
    obtain ⟨inc,r,l⟩ := mem_batch.mp m
    by_cases low : weight c x ≤ 14
    · exact mem_union_left _ (mem_batch.mpr ⟨inc,r,low⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,by omega⟩)
  have ub := (card_le_card cover).trans (card_union_le _ _)
  unfold k at right
  change A.card ≤ _
  split <;> split at right <;> omega

end View
end

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Start
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- FirstScore
/-! A single character test for both length 37 and length 38.
We scale the ordinary Krawtchouk combination by 24 throughout. -/
section
def tag (r : ℕ) : ℤ := if r = 0 then 735 else if r = 1 then 63 else if r = 2 then -17 else 7

def value (n r i : ℕ) : ℤ :=
  4 * score n (2309 + 18 * tag r) 513 140 (69 + 18 * tag r) (87 + 107 * tag r) i +
    12 * poly n 4 i

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F X] [FiniteDimensional F Y] [Fintype (MatL X Y)]
  {I : Type} [Fintype I] {n : ℕ}

theorem sum_rank (dx : finrank F X = 4) (dy : finrank F Y = 3) :
    (∑ x : MatL X Y, layer 1 x) = 105 ∧
    (∑ x : MatL X Y, layer 3 x) = 2520 ∧ Fintype.card (MatL X Y) = 4096 := by
  have t := three_four (0 : D (MatL X Y)) dx dy
  rw [walsh_zero,walsh_zero,(dr_zero _ dy.le).mpr rfl] at t
  rw [cardF,finrank_linearMap,dx,dy]
  exact ⟨t.1,t.2,by decide⟩

theorem rank_pos (dx : finrank F X = 4) (dy : finrank F Y = 3) :
    Pos (fun x : MatL X Y => tag (rho x)) := by
  intro l
  have w (x : MatL X Y) : tag (rho x) = -17 + 752 * spike x +
      80 * layer 1 x + 24 * layer 3 x := by
    have b := (Submodule.finrank_le x.range).trans dy.le
    change rho x ≤ 3 at b
    have e := rho_zero x
    rw [spike,← e,layer,layer,tag]
    interval_cases rho x <;> norm_num
  have e : (∑ x : MatL X Y, sign (l x)) = if dr l dy.le = 0 then 4096 else 0 := by
    simp [lin_sum,dr_zero,(sum_rank dx dy).2.2]
  have s : walsh spike l = 1 := by
    rw [walsh,sum_spike,map_zero]
    decide
  have tr : walsh (fun x => tag (rho x)) l = -17 * (∑ x, sign (l x)) +
      752 * walsh spike l + 80 * walsh (layer 1) l + 24 * walsh (layer 3) l := by
    simp only [walsh,w,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [tr,e,s,(three_four l dx dy).1,(three_four l dx dy).2]
  rcases four_ranks (dr l dy.le) with t|t|t|t <;> rw [t] <;> decide

theorem pos_linear {E : Type} [AddCommGroup E] [Module F E] [Fintype E]
    {g : E → ℤ} (p : Pos g) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Pos (fun x => a + b * g x) := by
  intro l
  have e : walsh (fun x => a + b * g x) l = walsh (fun _ => a) l + b * walsh g l := by
    simp only [walsh,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [e]
  exact add_nonneg (const_pos ha l) (mul_nonneg hb (p l))

theorem sum_value (dx : finrank F X = 4) (dy : finrank F Y = 3)
    (h : MatL X Y →ₗ[F] (I → F)) (hn : Fintype.card I ≤ n) :
    0 ≤ ∑ x, value n (rho x) (mass (h x)) := by
  have k := rank_pos dx dy
  simp only [value,sum_add_distrib,← mul_sum]
  apply add_nonneg
  · apply mul_nonneg (by decide)
    exact positive h hn (pos_linear k (by decide) (by decide)) (const_pos (by decide))
      (const_pos (by decide)) (pos_linear k (by decide) (by decide))
      (pos_linear k (by decide) (by decide))
  rw [mul_sum]
  exact nonneg 4 h hn (const_pos (by decide : (0:ℤ) ≤ 12))
end

-- FirstCharge
/-! Translate a four-dimensional ruling by a lightest nonzero word.
For each of the seven resulting pairs, use the triangle inequality and
the 21-position bound. Two weights need an extra correction by length. -/
section
def line (n : ℕ) : ℤ := 24 * (if n = 38 then 1196000 else 1000000)

def slope (m : ℕ) : ℤ := 24 * (if m = 4 then 2943 else if m = 10 then 4010 else 0)

def least (m : ℕ) : ℤ := if m = 4 then 35 else if m = 10 then 30 else 0

def price (n m i : ℕ) : ℤ := value n 1 i + slope m * i

def paired (n m i j : ℕ) : Prop :=
  price n m m + 7 * (price n m i + price n m j) ≤ line n + slope m * (8 * least m)

instance (n m i j : ℕ) : Decidable (paired n m i j) := by unfold paired; infer_instance

def testSmall (n : ℕ) : Prop :=
  ∀ m : Fin 13, 42 ≤ n + m.val → ∀ i : Fin 39, m.val ≤ i.val → ∀ j : Fin 39,
   i.val ≤ j.val → j.val ≤ n → j.val ≤ i.val + m.val → 42 ≤ m.val + i.val + j.val →
      paired n m.val i.val j.val

instance (n : ℕ) : Decidable (testSmall n) := by unfold testSmall; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small38 : testSmall 38 := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem small37 : testSmall 37 := by decide +kernel

private theorem big : ∀ i : Fin 39, 13 ≤ i.val →
    value 38 1 i.val ≤ 24 * 63000 ∧ (i.val ≤ 37 → value 37 1 i.val ≤ 24 * 63000) := by
  decide +kernel

theorem price_pair {n m i j : ℕ} (a : n = 37 ∨ n = 38) (b : 42 ≤ n+m)
    (mi : m ≤ i) (mj : m ≤ j) (ci : i ≤ n) (cj : j ≤ n)
    (t : i ≤ m+j) (u : j ≤ m+i) (h : 42 ≤ m+i+j) : paired n m i j := by
  wlog order : i ≤ j
  · unfold paired
    rw [add_comm (price n m i)]
    exact this a b mj mi cj ci u t (by omega) (by omega)
  by_cases sm : m < 13
  · have f : testSmall n := by rcases a with rfl|rfl; exact small37; exact small38
    exact f ⟨m,sm⟩ b ⟨i,by omega⟩ mi ⟨j,by omega⟩ order cj (show j ≤ i+m by omega) h
  have e : slope m = 0 := by unfold slope; split_ifs <;> omega
  have x := big ⟨m,by omega⟩ (by exact Nat.le_of_not_gt sm)
  have y := big ⟨i,by omega⟩ (show 13 ≤ i by omega)
  have z := big ⟨j,by omega⟩ (show 13 ≤ j by omega)
  simp only [paired,price,e,zero_mul,add_zero,line]
  simp only at x y z
  rcases a with rfl|rfl <;> norm_num <;> omega
end

-- FirstLine
/-! Price all 15 nonzero words in a single ruling. -/
section
variable {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  {I : Type} [Fintype I] {R : E →ₗ[F] (I → F)} {x y : E} {n : ℕ}

omit [FiniteDimensional F E] in
theorem mass_eq (x : E) : mass (R x) = (ones R univ x).card := by simp [mass,one,ones]

omit [FiniteDimensional F E] in
theorem mass_pair (lo : Lower R 2 21) (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) :
    42 ≤ mass (R x) + mass (R y) + mass (R (x+y)) ∧
    mass (R (x+y)) ≤ mass (R x) + mass (R y) ∧ mass (R y) ≤ mass (R x) + mass (R (x+y)) := by
  have sup (z : E) : onSet (ones R univ z) (R z) :=
    fun i mi => (binary_scalar _).resolve_right fun b => mi (mem_filter.mpr ⟨mem_univ _,b⟩)
  have := pair_cost lo nx ny ne
    (s := ones R univ x ∪ ones R univ y)
    (fun i m => sup x i (fun h => m (mem_union_left _ h)))
    (fun i m => sup y i (fun h => m (mem_union_right _ h)))
  have k := card_union_add_card_inter (ones R univ x) (ones R univ y)
  have count (u v : E) :
      (ones R univ (u+v)).card + 2 * (ones R univ u ∩ ones R univ v).card =
      (ones R univ u).card + (ones R univ v).card := by
    let P := ones R univ u
    let Q := ones R univ v
    have eq : ones R univ (u+v) = (P ∪ Q) \ (P ∩ Q) := by
      ext i
      rcases binary_scalar (R u i) with a|a <;>
        rcases binary_scalar (R v i) with b|b <;> simp [ones,P,Q,a,b,twice]
    have sub : P ∩ Q ⊆ P ∪ Q := inter_subset_left.trans subset_union_left
    have := card_le_card sub
    have := card_union_add_card_inter P Q
    rw [eq,card_sdiff_of_subset sub]
    change _ + 2 * (P ∩ Q).card = P.card + Q.card
    omega
  have q := count x y
  have p := count x (x+y)
  rw [← add_assoc,twice,zero_add] at p
  rw [mass_eq,mass_eq,mass_eq]
  omega

variable [Fintype E]

private theorem correction (lo : Lower R 2 21) (dim : finrank F E = 4) (nx : x ≠ 0) :
    slope (mass (R x)) * (8 * least (mass (R x))) ≤
    slope (mass (R x)) * ∑ z, (mass (R z) : ℤ) := by
  obtain ⟨S,f,t⟩ := charge_mass R
  rw [cardF,dim] at t
  have a := (residual_cost lo nx (Submodule.mem_top : x ∈ (⊤ : Submodule F E))
    (s:=S) (fun y => f y.val)).2 (by rw [finrank_top,dim])
  rw [← mass_eq] at a
  norm_num at t
  unfold slope least
  split_ifs <;> omega

theorem ruling_price (lo : Lower R 2 21) (d : finrank F E = 4) (ns : n = 37 ∨ n = 38)
    (bounds : ∀ x, x ≠ 0 → 42 ≤ n + mass (R x) ∧ mass (R x) ≤ n) :
    ∑ y ∈ pts E, value n 1 (mass (R y)) ≤ line n := by
  have sz := pts_count (X:=E)
  rw [d] at sz
  obtain ⟨x,mx,lx⟩ := exists_min_image (pts E) (fun y => mass (R y))
    (card_pos.mp (by omega))
  have nx := mem_pts.mp mx
  let S := (pts E).erase x
  let m := mass (R x)
  let p := fun y => price n m (mass (R y))
  have add (y) (h : y ∈ S) : x+y ∈ S := by
    obtain ⟨ne,my⟩ := mem_erase.mp h
    exact mem_erase.mpr ⟨fun e => mem_pts.mp my (add_left_cancel (e.trans (add_zero _).symm)),
      mem_pts.mpr ((Square.add_zero_iff x y).not.mpr ne.symm)⟩
  have cut (y) (h : y ∈ S) : p x + 7 * (p y + p (x+y)) ≤ line n + slope m * (8 * least m) := by
    obtain ⟨ne,my⟩ := mem_erase.mp h
    have ny := mem_pts.mp my
    have a := (mem_erase.mp (add y h)).2
    obtain ⟨w,q,k⟩ := mass_pair lo nx ny ne.symm
    exact price_pair ns (bounds x nx).1 (lx y my) (lx (x+y) a) (bounds y ny).2
      (bounds _ (mem_pts.mp a)).2 k q w
  have reindex : ∑ y ∈ S, p (x+y) = ∑ y ∈ S, p y := by
    refine sum_nbij' (fun y => x+y) (fun y => x+y) add add ?_ ?_ (fun _ _ => rfl)
    all_goals intro y _; simp only [← add_assoc,twice,zero_add]
  have s := sum_le_sum cut
  have z : S.card = 14 := by rw [show S = _ from rfl,card_erase_of_mem mx]; omega
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,reindex,sum_const,sum_const,z] at s
  norm_num only [nsmul_eq_mul,Nat.cast_ofNat] at s
  have total : (∑ y ∈ pts E, p y) ≤ line n + slope m * (8 * least m) := by
    rw [← add_sum_erase _ _ mx]
    unfold S at s
    omega
  have eq : (∑ y ∈ pts E, (mass (R y) : ℤ)) = ∑ y, (mass (R y) : ℤ) := by
    refine sum_subset (subset_univ _) ?_
    intro y _ h
    have e : y = 0 := of_not_not fun ny => h (mem_pts.mpr ny)
    simp [e,mass,one]
  unfold p price at total
  rw [sum_add_distrib,← mul_sum,eq] at total
  have eq' := correction lo d nx
  unfold m at total
  omega
end

-- FirstAtoms
/-! Sum the seven ruling estimates by the binary parametrization of rank one. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F X] [FiniteDimensional F Y] [Fintype (MatL X Y)]
  {I : Type} [Fintype I] {n : ℕ}

abbrev atoms (X : Type) [AddCommGroup X] [Module F X] (y : Y) :
    D X →ₗ[F] MatL X Y := LinearMap.smulRightₗ.flip y

def Rulings (h : MatL X Y →ₗ[F] (I → F)) : Prop :=
  ∀ y : Y, y ≠ 0 → Lower (h.comp (atoms X y)) 2 21

variable {h : MatL X Y →ₗ[F] (I → F)}

omit [FiniteDimensional F X] [FiniteDimensional F Y] [Fintype (MatL X Y)] in
theorem mass_le (h : MatL X Y →ₗ[F] (I → F)) (len : Fintype.card I ≤ n) (x : MatL X Y) :
    mass (h x) ≤ n := by
  rw [mass_eq]
  exact (card_le_univ _).trans len

theorem at_one (dx : finrank F X = 4) (dy : finrank F Y = 3)
    (len : Fintype.card I ≤ n) (ns : n = 37 ∨ n = 38) (ru : Rulings h)
    (mn : ∀ x, rho x = 1 → 42 ≤ n + mass (h x)) :
    ∑ x, layer 1 x * value n 1 (mass (h x)) ≤ 7 * line n := by
  obtain ⟨ix,_⟩ := binary_size (D X)
  obtain ⟨iy,_⟩ := binary_size Y
  let g := fun x => if x = (0 : MatL X Y) then (0:ℤ) else value n 1 (mass (h x))
  have z : g 0 = 0 := by simp [g]
  have repr (x : MatL X Y) : layer 1 x * value n 1 (mass (h x)) =
      ∑ y : Y, ∑ b : D X, if b.smulRight y = x then g x else 0 := by
    have t := congrArg (fun j : ℤ => j * g x) (atom_count x)
    simp only [sum_mul,ite_mul,one_mul,zero_mul] at t
    rw [t]
    by_cases e : x = 0
    · have h0 := (rho_zero x).mpr e
      simp [g,e,layer,e ▸ h0]
    simp [spike,e,g]
  have expand : ∑ x, layer 1 x * value n 1 (mass (h x)) =
      ∑ y : Y, ∑ b : D X, g (b.smulRight y) := by
    simp_rw [repr]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [sum_comm]
    simp
  rw [expand]
  let G := fun y => ∑ b : D X, g (b.smulRight y)
  have eq : (∑ y ∈ pts Y, G y) = ∑ y, G y := by
    refine sum_subset (subset_univ _) ?_
    intro y _ t
    have e : y = 0 := of_not_not fun ny => t (mem_pts.mpr ny)
    simp [e,G,z]
  rw [← eq]
  have upper (y) (ny : y ∈ pts Y) : G y ≤ line n := by
    have e (b : D X) :
        g (b.smulRight y) = if b ≠ 0 then value n 1 (mass ((h.comp (atoms X y)) b)) else 0 := by
      simp [g,mem_pts.mp ny,atoms]
    unfold G
    simp only [e,← sum_filter]
    apply ruling_price (ru y (mem_pts.mp ny)) (by rw [finrank_linearMap_self,dx]) ns
    intro b nb
    exact ⟨mn _ (atom_rho nb (mem_pts.mp ny)),mass_le h len _⟩
  have cnt := pts_count (X:=Y)
  rw [dy] at cnt
  simpa only [sum_const,nsmul_eq_mul,show (pts Y).card = 7 by omega,Nat.cast_ofNat]
    using sum_le_sum upper
end

-- FirstBill
/-! Charge each rank separately. The seven surcharges use cumulative counts. -/
section
structure Bill where
  base : ℤ
  zero : ℤ
  one : ℤ
  three : ℤ
  i8 : ℤ
  i10 : ℤ
  i12 : ℤ
  i14 : ℤ
  j14 : ℤ
  j15 : ℤ
  j16 : ℤ

def bill (n : ℕ) : Bill :=
  if n = 38 then ⟨-3461,3605496,3461,-2584,96582,157928,128826,28544,46920,7650,10248⟩
  else ⟨-3166,3370902,3166,-2568,86062,140260,111210,19290,38724,5334,6422⟩

def Bill.total (s : Bill) (r i : ℕ) (z o u : ℤ) :=
  s.base + s.zero * z + s.one * o + s.three * u +
  s.i8 * below r i 2 8 + s.i10 * below r i 2 10 + s.i12 * below r i 2 12 +
  s.i14 * below r i 2 14 + s.j14 * below r i 3 14 + s.j15 * below r i 3 15 +
  s.j16 * below r i 3 16

def test (n r i : ℕ) := value n r i ≤
  24 * (bill n).total r i (if r = 0 then 1 else 0) (if r = 1 then 1 else 0)
    (if r = 3 then 1 else 0) + (if r = 1 then 1 else 0) * value n 1 i

instance (n r i : ℕ) : Decidable (test n r i) := by unfold test; infer_instance

private theorem point : ∀ j : Fin 39,
    (j.val ≤ 37 → ((8 ≤ j.val → j.val ≠ 13 → j.val ≠ 15 → test 37 2 j.val) ∧
      (13 ≤ j.val → test 37 3 j.val))) ∧
    ((8 ≤ j.val → j.val ≠ 13 → j.val ≠ 15 → test 38 2 j.val) ∧
      (13 ≤ j.val → test 38 3 j.val)) := by decide +kernel

def Ready (r i : ℕ) : Prop :=
  (r = 0 → i = 0) ∧ (r = 2 → 8 ≤ i ∧ i ≠ 13 ∧ i ≠ 15) ∧ (r = 3 → 13 ≤ i)

private theorem each {n r i : ℕ} (hn : n = 37 ∨ n = 38) (hr : r ≤ 3) (hi : i ≤ n)
    (ok : Ready r i) : test n r i := by
  have u := point ⟨i,by omega⟩
  obtain ⟨z,t,b⟩ := ok
  interval_cases r
  · have eq := z rfl
    subst i
    rcases hn with rfl|rfl <;> decide +kernel
  · rcases hn with rfl|rfl <;> simp [test,bill,Bill.total,below]
  · obtain ⟨w,a,d⟩ := t rfl
    rcases hn with rfl|rfl
    · exact (u.1 hi).1 w a d
    · exact u.2.1 w a d
  rcases hn with rfl|rfl
  · exact (u.1 hi).2 (b rfl)
  · exact u.2.2 (b rfl)

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  [FiniteDimensional F X] [FiniteDimensional F Y] [Fintype (MatL X Y)]
  {I : Type} [Fintype I] {n : ℕ}

structure Bounds (n : ℕ) (h : MatL X Y →ₗ[F] (I → F)) : Prop where
  local_ok : ∀ x, Ready (rho x) (mass (h x))
  one : ∀ x, rho x = 1 → 42 ≤ n + mass (h x)
  i8 : ∑ x, below (rho x) (mass (h x)) 2 8 ≤ if n = 38 then 0 else 1
  i10 : ∑ x, below (rho x) (mass (h x)) 2 10 ≤ if n = 38 then 7 else 8
  i12 : ∑ x, below (rho x) (mass (h x)) 2 12 ≤ if n = 38 then 14 else 22
  i14 : ∑ x, below (rho x) (mass (h x)) 2 14 ≤ if n = 38 then 112 else 120
  j14 : ∑ x, below (rho x) (mass (h x)) 3 14 ≤ if n = 38 then 0 else 15
  j15 : ∑ x, below (rho x) (mass (h x)) 3 15 ≤ if n = 38 then 56 else 71
  j16 : ∑ x, below (rho x) (mass (h x)) 3 16 ≤ if n = 38 then 176 else 251

theorem impossible {h : MatL X Y →ₗ[F] (I → F)} (dx : finrank F X = 4)
    (dy : finrank F Y = 3) (len : Fintype.card I ≤ n) (ns : n = 37 ∨ n = 38)
    (ru : Rulings h) (b : Bounds n h) : False := by
  have a (x : MatL X Y) (_ : x ∈ univ) :
      value n (rho x) (mass (h x)) ≤
      24 * (bill n).total (rho x) (mass (h x)) (spike x) (layer 1 x) (layer 3 x) +
      layer 1 x * value n 1 (mass (h x)) := by
    have k := each ns ((Submodule.finrank_le _).trans dy.le) (mass_le h len x) (b.local_ok x)
    simp only [test,rho_zero] at k
    exact k
  have t := (sum_value dx dy h len).trans (sum_le_sum a)
  have one := at_one dx dy len ns ru b.one
  obtain ⟨o,u,z⟩ := sum_rank dx dy
  have q : (∑ x : MatL X Y, spike x) = 1 := by simp [spike]
  simp only [Bill.total,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,o,u,z,q] at t
  obtain ⟨_,_,d,e,f,g,i,j,k⟩ := b
  rcases ns with rfl|rfl <;> norm_num [bill,line] at one d e f g i j k t <;> omega
end

-- FirstAmbient
/-! Transfer the character test to an arbitrary twelve-dimensional space of
matrices of collective height three. -/
section
variable {U : Space} {I : Type} [Fintype I] {s : Finset I} {c : M →ₗ[F] (I → F)}
  (e : U ≃ₗ[F] MatL V (Out U)) (ce : ∀ x, e x = compress U x)

abbrev packed (c : M →ₗ[F] (I → F)) (s : Finset I) :=
  ((readAt s).comp (c.domRestrict U)).comp e.symm.toLinearMap

theorem value_at (fit : Fits c U s) (x : MatL V (Out U)) :
    mass (packed e c s x) = weight c (e.symm x).val := read_weight fit _

include ce

theorem rank_at (x : MatL V (Out U)) : rho x = rk (e.symm x).val := by
  rw [compress_rank,← ce,e.apply_symm_apply]

omit [Fintype I] in
theorem transfer (p : Planes c) (fit : Fits c U s) : Rulings (packed e c s) := by
  intro y ny P d t ht
  let T := e.symm.toLinearMap.comp (atoms V y)
  let G : Space := (P.map T).map U.subtype
  have inj : Function.Injective T := by
    intro b f h
    have eq : b.smulRight y = f.smulRight y := e.symm.injective h
    exact LinearMap.ext fun x => smul_left_injective F ny (DFunLike.congr_fun eq x)
  have dim : finrank F G = 2 := by
    unfold G
    rw [Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict]
    rw [LinearMap.finrank_range_of_inj (show Function.Injective (T.domRestrict P) from
      fun _ _ h => Subtype.ext (inj h)),d]
  have thin : height G ≤ 1 := by
    apply compress_thin U ny
    rintro _ ⟨x,⟨z,h,rfl⟩,rfl⟩
    refine ⟨T z,rfl,z,?_⟩
    rw [← ce]
    exact (e.apply_symm_apply _).symm
  have fits : Fits c G (t.image Subtype.val) := by
    rintro _ ⟨x,⟨z,h,rfl⟩,rfl⟩ i mi
    by_cases m : i ∈ s
    · exact ht ⟨z,h⟩ ⟨i,m⟩ (fun z => mi (mem_image.mpr ⟨⟨i,m⟩,z,rfl⟩))
    exact fit _ (T z).property i m
  obtain ⟨v,nv,L,k,le⟩ := row_rep (rev G) thin (by rw [dim_rev,dim]; decide)
  have u := (p v nv).2
  rw [← flip_row] at u
  rw [dim_rev,dim] at k
  exact (u L k _ (fun x => fits_flip fits _ (le x))).trans card_image_le

variable [Fintype (MatL V (Out U))]

theorem batch_le (fit : Fits c U s) {r k b : ℕ} (h : (batch c U r k).card ≤ b) :
    (∑ x, below (rho x) (mass (packed e c s x)) r k) ≤ (b:ℤ) := by
  have t : (univ.filter fun x => rho x = r ∧ mass (packed e c s x) ≤ k).card ≤
      (batch c U r k).card := by
    apply card_le_card_of_injOn (fun x => (e.symm x).val)
    · intro x hx
      obtain ⟨q,j⟩ := (mem_filter.mp hx).2
      exact mem_batch.mpr ⟨(e.symm x).property,(rank_at e ce x).symm.trans q,
        (value_at e fit x).symm.trans_le j⟩
    exact (Subtype.val_injective.comp e.symm.injective).injOn
  simp only [below,sum_boole]
  exact_mod_cast t.trans h
end

end Audit43.Binary.Eight.Early.Start
end

noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- FirstSide
/-! A lightest rank-one word cannot leave an entire twelve-space in either
neighboring slot. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

namespace View
variable (f : View a b c u v)
include f

theorem count8 (sub : U ≤ neighbour b c u v) (w : weight b (ruling u v) = 4) :
    (batch c U 2 8).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨m,r,k⟩ := mem_batch.mp hx
  have := f.no_eight (sub m) r w
  omega

theorem count14 (sub : U ≤ neighbour b c u v) (w : weight b (ruling u v) = 4) :
    (batch c U 3 14).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨m,r,k⟩ := mem_batch.mp hx
  have := (f.large (sub m) r).2.1 w
  omega

theorem census [Fintype (MatL V (Out U))] (e : U ≃ₗ[F] MatL V (Out U))
    (ce : ∀ x, e x = compress U x) (sub : U ≤ neighbour b c u v)
    (fit : Fits c U s) (n : ℕ) (size : n + weight b (ruling u v) = 42) :
    Start.Bounds n (Start.packed e c s) := by
  have t (r k : ℕ) :
      (∑ x, below (rho x) (mass (Start.packed e c s x)) r k) ≤
        ((batch c U r k).card : ℤ) := Start.batch_le e ce fit le_rfl
  have d8 := f.eight_limit sub
  have d10 := f.ten_limit sub
  have d12 := f.through12 sub
  have d14 := f.through_two14 sub
  have e14 := f.through14 sub
  have e16 := f.through_three sub
  have h := f.window
  have a := f.count8 sub
  have b' := f.tight12 (U:=U)
  have d := f.count14 sub
  have z : weight b (ruling u v) = 4 → (batch c U 2 12).card ≤ 14 := fun q => b' q sub
  clear b'
  have window : weight b (ruling u v) = 4 ∨ weight b (ruling u v) = 5 := by omega
  refine ⟨?_,?_,(t 2 8).trans ?_,(t 2 10).trans ?_,(t 2 12).trans ?_,(t 2 14).trans ?_,
    (t 3 14).trans ?_,(t 3 15).trans ?_,(t 3 16).trans ?_⟩
  · intro x
    have m := (e.symm x).property
    rw [Start.value_at e fit,Start.rank_at e ce]
    refine ⟨?_,fun r => ⟨(f.left_rule r).low,(f.left_rule r).impossible⟩,
      fun r => (f.large (sub m) r).1⟩
    rw [← Start.rank_at e ce,rho_zero]
    rintro rfl
    simp [weight,supp,ones]
  · intro x r
    have nz : (e.symm x).val ≠ 0 := by
      intro m
      have eq : e.symm x = 0 := Subtype.ext m
      rw [map_eq_zero_iff _ e.symm.injective] at eq
      have := (rho_zero _).mpr eq
      omega
    rw [Start.value_at e fit]
    have := f.low _ nz
    omega
  all_goals
    rcases window with w|w <;> simp only [w,ite_true,show (5:ℕ) ≠ 4 by decide,ite_false] at e16 <;>
      split <;> omega

omit f in
private theorem abstract_equiv {X Y Z : Type} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    [FiniteDimensional F X] [FiniteDimensional F Y] [FiniteDimensional F Z]
    (j : X →ₗ[F] MatL Y Z) (i : Function.Injective j) (d : finrank F X = 12)
    (dy : finrank F Y = 4) (dz : finrank F Z = 3) :
    ∃ e : X ≃ₗ[F] MatL Y Z, ∀ x, e x = j x := by
  have dim : finrank F X = finrank F (MatL Y Z) := by
    rw [finrank_linearMap,dy,dz,d]
  have h : Function.Surjective j :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=j) dim).mp i
  exact ⟨LinearEquiv.ofBijective j ⟨i,h⟩, fun _ => rfl⟩

omit f in
theorem full_equiv (d : finrank F U = 12) (ht : finrank F (Out U) = 3) :
    ∃ e : U ≃ₗ[F] MatL V (Out U), ∀ x, e x = compress U x :=
  abstract_equiv (compress U) (compress_inj U) d vdim ht

theorem contradiction (ht : finrank F (Out U) = 3) (e : U ≃ₗ[F] MatL V (Out U))
    (ce : ∀ x, e x = compress U x) (sub : U ≤ neighbour b c u v)
    (fit : Fits c U s) (n : ℕ) (ns : n = 37 ∨ n = 38)
    (size : n + weight b (ruling u v) = 42) (len : Fintype.card s ≤ n) : False := by
  obtain ⟨inst,_⟩ := binary_size (MatL V (Out U))
  have q := f.census e ce sub fit n size
  exact Start.impossible (h:=Start.packed e c s) vdim ht len ns (Start.transfer e ce f.pc fit) q

theorem side : finrank F (neighbour b c u v) ≤ 11 := by
  by_contra! big
  obtain ⟨U,sub,d⟩ := take_dim (neighbour b c u v) (show 12 ≤ _ from big)
  have mu : u ∈ orth (rev U) := by
    apply mem_orth.mpr
    rintro _ ⟨y,h,rfl⟩
    rw [see_row]
    exact f.kills (sub h)
  have pos : 0 < finrank F (orth (rev U)) := by
    by_contra! no
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)] at mu
    exact f.row mu
  have ht : finrank F (Out U) = 3 := by
    have := dims (rev U)
    have w : width U ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
    have q := (rectangle U).trans (Nat.mul_le_mul_right _ w)
    rw [out_dim]
    unfold height at *
    omega
  obtain ⟨e,ce⟩ := full_equiv d ht
  let t := supp b (ruling u v)
  have fit : Fits c U tᶜ := fun x hx => off_fit c t x (sub hx)
  let n := 42 - weight b (ruling u v)
  have card := f.card
  have win := f.window
  have ns : n = 37 ∨ n = 38 := by unfold n; omega
  have len : Fintype.card (↥(tᶜ)) ≤ n := by
    rw [Fintype.card_coe,card_compl]
    exact Nat.sub_le_sub_right card _
  exact f.contradiction ht e ce sub fit n ns (by unfold n; omega) len

end View
end

-- FirstSix
/-! Advance the minimum weight from four to six. This uses the ruling
bounds at 21 and 28, and the low-height support table in each orientation. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

def Floor (c : M →ₗ[F] (I → F)) (d : ℕ) : Prop := ∀ x : M, x ≠ 0 → d ≤ weight c x

theorem four_any (e : Exact a b c) : Floor c 4 := by
  intro x m
  have := InvPair.nz_rank m
  have := (test_budget e x).1
  omega

theorem bump (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Starter a) (pb : Starter b) (pc : Starter c) {d : ℕ} (lo : 4 ≤ d) (hi : d ≤ 5)
    (ma : Floor a d) (mb : Floor b d) (mc : Floor c d) : Floor b (d+1) := by
  intro x nz
  by_contra! bad
  have mx := mb x nz
  have cost := (test_budget e.cycle.cycle x).1
  have r := InvPair.nz_rank nz
  obtain ⟨u,v,nu,nv,rfl⟩ := factor_one (show rk x = 1 by omega)
  have eq : transpose4 (ruling v u) = ruling u v := by ext; exact mul_comm _ _
  have same : supp (b.comp transpose4) (ruling v u) = supp b (ruling u v) := by
    unfold supp ones
    simp only [LinearMap.comp_apply,eq]
  have wt : weight (b.comp transpose4) (ruling v u) = weight b (ruling u v) :=
    congrArg Finset.card same

  have p : View a b c u v :=
    ⟨e,n,pa.plane,pb.plane,pc.plane,pa.full,fun y h => (show weight b (ruling u v) ≤ d by omega).trans
      (mc y h),pa.table,pb.other,Starter.plane_room e n pa.plane pb.plane pc,nu,nv,by omega⟩
  have q : View (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) v u := by
    refine ⟨e.reverse,n,pc.flip.plane,pb.flip.plane,pa.flip.plane,pc.flip.full,?_,
      pc.flip.table,pb.flip.other,
      Starter.plane_room e.reverse n pc.flip.plane pb.flip.plane pa.flip,nv,nu,by omega⟩
    intro y h
    apply (show weight (b.comp transpose4) (ruling v u) ≤ d by omega).trans
    exact ma (transpose4 y) (fun t => h (congrArg transpose4 t))
  have l := q.side
  have r' := p.side
  unfold neighbour at l r'
  rw [same,flip_dim] at l
  have t := test_budget e.cycle.cycle (ruling u v)
  dsimp only at t
  have k := simple_bound (u:=u) nv
  omega

theorem six_from_four (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Starter a) (pb : Starter b) (pc : Starter c) : Six a ∧ Six b ∧ Six c := by
  have a₄ := four_any e.cycle
  have b₄ := four_any e.cycle.cycle
  have c₄ := four_any e
  have a₅ := bump e.cycle.cycle n pc pa pb le_rfl (by decide) c₄ a₄ b₄
  have b₅ := bump e n pa pb pc le_rfl (by decide) a₄ b₄ c₄
  have c₅ := bump e.cycle n pb pc pa le_rfl (by decide) b₄ c₄ a₄
  exact ⟨bump e.cycle.cycle n pc pa pb (d:=5) (by decide) le_rfl c₅ a₅ b₅,
    bump e n pa pb pc (d:=5) (by decide) le_rfl a₅ b₅ c₅,
    bump e.cycle n pb pc pa (d:=5) (by decide) le_rfl b₅ c₅ a₅⟩
end

end Audit43.Binary.Eight.Early
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Raise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

-- RaiseTally
/-! Three supports cover the active positions. Restrictions of B to the
irrelevant block give simultaneous relations for C on all three supports. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

abbrev rankOn (c : M →ₗ[F] (I → F)) (s : Finset I) :=
  finrank F ((readAt s).comp c).range

abbrev Rel (c : M →ₗ[F] (I → F)) (s : Finset I) :=
  ortho ((readAt s).comp c)

omit [Fintype I] in
theorem rank_rel (c : M →ₗ[F] (I → F)) (s : Finset I) :
    rankOn c s + finrank F (Rel c s) ≤ s.card := by
  let g := (readAt s).comp c
  have inc : Rel c s ≤ ortho g.range.subtype := by
    rintro v hv ⟨_,x,rfl⟩
    exact hv x
  have t := ortho_le g.range.subtype g.range.injective_subtype
  rw [Fintype.card_coe] at t
  exact (Nat.add_le_add le_rfl (Submodule.finrank_mono inc)).trans t

omit [Fintype I] in
theorem full_rank (c : M →ₗ[F] (I → F)) (s : Finset I) :
    rankOn c s + finrank F (away c s) = 16 := by
  exact ((readAt s).comp c).finrank_range_add_finrank_ker.trans
    (by simp [M,Mat,finrank_pi_fintype])

theorem local_rel (e : Exact a b c) (x : M) (B : M) (van : ∀ C, trABC B C x = 0) :
    readAt (supp a x) (b B) ∈ Rel c (supp a x) := by
  intro C
  have h := van C
  rw [e.cycle] at h
  unfold tri at h
  rw [← sum_subset (subset_univ (supp a x)) (fun i _ hi => by rw [miss hi,mul_zero]),
    sum_subtype _ (fun _ => Iff.rfl)] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro i _
  change c C i * b B i = b B i * c C i * a x i
  rw [(mem_filter.mp i.property).2,mul_one,mul_comm]

theorem action_rel (e : Exact a b c) {B : M} (h : action x B = 0) :
    readAt (supp a x.val) (b B) ∈ Rel c (supp a x.val) := by
  apply local_rel e
  intro C
  rw [trace_cycle]
  have eq (u w) : ∑ r, x.val w r * B r u = 0 := congrFun (congrFun h u) w
  unfold trABC
  simp [eq]

def project (e : Exact a b c) (x : G) :
    (Fin 4 → orth G) →ₗ[F] Rel c (supp a x.val) :=
  ((readAt (supp a x.val)).comp (b.comp (pack G))).codRestrict _
    (fun v => local_rel e x.val (pack G v) (vanish _ x v))

def tally (e : Exact a b c) (x y z : G) :=
  (project e x).prod ((project e y).prod (project e z))

theorem tally_rank (e : Exact a b c) (x y z : G)
    (cover : p ⊆ supp a x.val ∪ supp a y.val ∪ supp a z.val) :
    charge b G p ≤ finrank F (tally e x y z).range := by
  let r := (readAt p).comp (b.comp (pack G))
  have sub : (tally e x y z).ker ≤ r.ker := by
    intro v mv
    have eq := LinearMap.mem_ker.mp mv
    have ex : project e x v = 0 := congrArg Prod.fst eq
    have ey : project e y v = 0 := congrArg Prod.fst (congrArg Prod.snd eq)
    have ez : project e z v = 0 := congrArg Prod.snd (congrArg Prod.snd eq)
    apply LinearMap.mem_ker.mpr
    ext i
    rcases mem_union.mp (cover i.property) with h|h
    · rcases mem_union.mp h with h|h
      · exact congrFun (congrArg Subtype.val ex) ⟨i.val,h⟩
      exact congrFun (congrArg Subtype.val ey) ⟨i.val,h⟩
    exact congrFun (congrArg Subtype.val ez) ⟨i.val,h⟩
  have s := Submodule.finrank_mono sub
  have q := r.finrank_range_add_finrank_ker
  have t := (tally e x y z).finrank_range_add_finrank_ker
  change finrank F r.range ≤ _
  omega
end

-- RaiseJoint
/-! Every intersection makes the simultaneous relation map nonsurjective.
The proof separates the two rank-one actions at an active position. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

def Joint (s t : Finset I) : ℕ := if (s ∩ t).card = 0 then 0 else 1

theorem not_full (e : Exact a b c) (ind : IndependentPairs b c)
    (nr : NoRuling G) (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (lx : xr x ≤ 1) (ly : xr y ≤ 1) (z : G)
    {i : I} (mx : i ∈ supp a x.val) (my : i ∈ supp a y.val) :
    (tally e x y z).range < ⊤ := by
  refine lt_of_le_not_ge le_top ?_
  intro h
  have left (v : Rel c (supp a x.val)) : v.val ⟨i,mx⟩ = 0 := by
    obtain ⟨r,t⟩ := h (show (v,0,0) ∈ ⊤ from trivial)
    have tx : project e x r = v := congrArg Prod.fst t
    have ty : project e y r = 0 := congrArg Prod.fst (congrArg Prod.snd t)
    rw [← tx]
    exact congrFun (congrArg Subtype.val ty) ⟨i,my⟩
  have right (v : Rel c (supp a y.val)) : v.val ⟨i,my⟩ = 0 := by
    obtain ⟨r,t⟩ := h (show (0,v,0) ∈ ⊤ from trivial)
    have tx : project e x r = 0 := congrArg Prod.fst t
    have ty : project e y r = v := congrArg Prod.fst (congrArg Prod.snd t)
    rw [← ty]
    exact congrFun (congrArg Subtype.val tx) ⟨i,mx⟩
  obtain ⟨B,n⟩ := (ind.live i).1
  obtain ⟨D,ex,ey⟩ := separate_actions nr nx ny ne lx ly B
  have zero : action x (B+D) = 0 := by
    funext u
    change ev _ _ (col G (B+D) u) = 0
    rw [col_add,map_add]
    exact (Square.add_zero_iff _ _).mpr (congrFun ex.symm u)
  have l : b (B+D) i = 0 := left ⟨_,action_rel e zero⟩
  have r : b D i = 0 := right ⟨_,action_rel e ey⟩
  rw [map_add,Pi.add_apply,r,add_zero] at l
  exact n l

theorem tally_bill (e : Exact a b c) (ind : IndependentPairs b c)
    (nr : NoRuling G) (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (lx : xr x ≤ 1) (ly : xr y ≤ 1) (z : G)
    (cover : p ⊆ supp a x.val ∪ supp a y.val ∪ supp a z.val) :
    charge b G p + Joint (supp a x.val) (supp a y.val) +
      (rankOn c (supp a x.val) + rankOn c (supp a y.val) + rankOn c (supp a z.val)) ≤
      (supp a x.val).card + (supp a y.val).card + (supp a z.val).card := by
  have lim : finrank F (tally e x y z).range + Joint (supp a x.val) (supp a y.val) ≤
      finrank F (Rel c (supp a x.val) × Rel c (supp a y.val) × Rel c (supp a z.val)) := by
    unfold Joint
    split
    · rw [add_zero]
      exact Submodule.finrank_le _
    next h =>
      obtain ⟨i,m⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have t := Submodule.finrank_lt_finrank_of_lt
        (not_full e ind nr nx ny ne lx ly z (mem_inter.mp m).1 (mem_inter.mp m).2)
      rw [finrank_top] at t
      exact t
  rw [finrank_prod,finrank_prod] at lim
  have q := tally_rank e x y z cover
  have u := rank_rel c (supp a x.val)
  have v := rank_rel c (supp a y.val)
  have w := rank_rel c (supp a z.val)
  omega
end

-- RaiseUnion
/-! A union of two supports leaves only a plane block in C. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

theorem two_out (e : Exact a b c) (nr : NoRuling G)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) :
    width (away c (supp a x.val ∪ supp a y.val)) ≤ 2 := by
  let P := lineOf x.val ⊔ lineOf y.val
  have sub : P ≤ G := sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr x.property)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr y.property)
  have lt : lineOf x.val < P := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have m : y.val ∈ lineOf x.val := h
      ((le_sup_right : lineOf y.val ≤ P) (mem_line _))
    rcases on_line m with z|z
    · exact ny (Subtype.ext z)
    exact ne (Subtype.ext z.symm)
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [lineOf,finrank_span_singleton (show x.val ≠ 0 from fun z => nx (Subtype.ext z))] at d
  have h : 2 ≤ height P := by
    by_contra! h
    unfold height at h
    have := (nr.sub sub).reverse.wide (by rw [dim_rev]; omega)
    omega
  have fit : Fits a P (supp a x.val ∪ supp a y.val) := by
    intro z m
    obtain ⟨u,mu,v,mv,rfl⟩ := Submodule.mem_sup.mp m
    intro i no
    rw [map_add,Pi.add_apply,fits a x.val u mu i (fun t => no (mem_union_left _ t)),
      fits a y.val v mv i (fun t => no (mem_union_right _ t)),zero_add]
  have := (back e fit).2
  omega

theorem cost_plane (n : Fintype.card I ≤ 42) (tab : Table (c.comp transpose4))
    (w : width (away c p) ≤ 2) (k : p.card ≤ 17) :
    p.card + 7 ≤ 2 * rankOn c p := by
  have fit := fits_flip (off_fit c p)
  have ht : height (rev (away c p)) ≤ 2 := by unfold height; rwa [rev_rev]
  have low := tab _ _ fit ht
  rw [dim_rev,card_compl] at low
  have hh : height (away c p) ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
  have hi := (rectangle (away c p)).trans (Nat.mul_le_mul w hh)
  have size := full_rank c p
  unfold floorD at low
  split at low <;> omega

theorem rank_union (ind : IndependentPairs b c) (s t : Finset I) :
    rankOn c (s ∪ t) + Joint s t ≤ rankOn c s + rankOn c t := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (marks c s) (marks c t)
  rw [← marks_union,marks_rank,marks_rank,marks_rank] at h
  have k : Joint s t ≤ finrank F (marks c s ⊓ marks c t : Submodule F _) := by
    unfold Joint
    split
    · exact Nat.zero_le _
    next q =>
      obtain ⟨i,m⟩ := card_pos.mp (Nat.pos_of_ne_zero q)
      have mem : mark c i ∈ marks c s ⊓ marks c t :=
        ⟨marked (mem_inter.mp m).1,marked (mem_inter.mp m).2⟩
      by_contra! bad
      rw [Submodule.finrank_eq_zero.mp (by omega : finrank F
        (marks c s ⊓ marks c t : Submodule F _) = 0)] at mem
      obtain ⟨B,nz⟩ := (ind.live i).2
      exact nz (LinearMap.congr_fun (show mark c i = 0 from mem) B)
  exact (Nat.add_le_add le_rfl k).trans h.le

theorem pair_bill (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ind : IndependentPairs b c) (tab : Table (c.comp transpose4)) (nr : NoRuling G)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (size : (supp a x.val ∪ supp a y.val).card ≤ 17) :
    (supp a x.val ∪ supp a y.val).card + 7 + 2 * Joint (supp a x.val) (supp a y.val) ≤
      2 * (rankOn c (supp a x.val) + rankOn c (supp a y.val)) := by
  have := cost_plane n tab (two_out e nr nx ny ne) size
  have := rank_union ind (supp a x.val) (supp a y.val)
  omega
end

-- RaiseBalance
/-! Three simple words covering twenty or twenty-one positions cannot
respect both the mixed-label bounds and the ranks of the pair unions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

omit [Fintype I] in
theorem price_joint (X Y : Finset I) :
    Joint X Y ≤ 1 ∧ ((X ∩ Y).card ≤ 1 → (X ∩ Y).card ≤ Joint X Y) := by
  unfold Joint
  split <;> omega

def Sparse (X Y Z : Finset I) : Prop :=
  (X ∩ Y ∩ Z).card ≤ 1 ∧
    (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card ≤
      Joint X Y + Joint X Z + Joint Y Z + (X ∩ Y ∩ Z).card

omit [Fintype I] in
theorem disjoint_sparse {X Y Z : Finset I}
    (a : Disjoint X Y) (b : Disjoint X Z) (c : Disjoint Y Z) : Sparse X Y Z := by
  simp [Sparse,Joint,disjoint_iff_inter_eq_empty.mp a,disjoint_iff_inter_eq_empty.mp b,
    disjoint_iff_inter_eq_empty.mp c]

omit [Fintype I] in
theorem sparse {X Y Z : Finset I}
    (a : (X ∩ Y).card ≤ 2) (b : (X ∩ Z).card ≤ 2) (c : (Y ∩ Z).card ≤ 2)
    (t : (X ∩ Y ∩ Z).card ≤ 1)
    (small : (X ∩ Y ∩ Z).card = 0 → (X ∩ Y).card ≤ 1 ∧ (X ∩ Z).card ≤ 1 ∧
      (Y ∩ Z).card ≤ 1)
    (n₁ : ¬ Fork X Y Z) (n₂ : ¬ Fork X Z Y) (n₃ : ¬ Fork Y Z X) : Sparse X Y Z := by
  refine ⟨t,?_⟩
  have h := price_joint X Y
  have j := price_joint X Z
  have k := price_joint Y Z
  by_cases q : (X ∩ Y ∩ Z).card = 0
  · obtain ⟨_,_,_⟩ := small q
    omega
  have tr : (X ∩ Y ∩ Z).card = 1 := by omega
  have f₁ : ¬(2 ≤ (Y ∩ Z).card ∧ 2 ≤ (X ∩ Z).card) := fun e =>
    n₁ (fork_of_two tr e.1 e.2)
  have f₂ : ¬(2 ≤ (Y ∩ Z).card ∧ 2 ≤ (X ∩ Y).card) := by
    rintro ⟨x,y⟩
    apply n₂
    apply fork_of_two
    · rwa [inter_right_comm]
    · rwa [inter_comm]
    exact y
  have f₃ : ¬(2 ≤ (X ∩ Z).card ∧ 2 ≤ (X ∩ Y).card) := by
    rintro ⟨x,y⟩
    apply n₃
    apply fork_of_two
    · rwa [inter_comm _ X,← inter_assoc]
    · rwa [inter_comm]
    rwa [inter_comm]
  unfold Joint
  split_ifs <;> omega

omit [Fintype I] in
theorem rank_contradiction (X Y Z : Finset I) (r s t d : ℕ)
    (count : (X ∪ Y ∪ Z).card = 20 ∧ 5 ≤ d ∨
      (X ∪ Y ∪ Z).card = 21 ∧ 6 ≤ d ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z)
    (w₁ : 6 ≤ X.card) (w₂ : 6 ≤ Y.card) (w₃ : 6 ≤ Z.card) (sp : Sparse X Y Z)
    (a : d + Joint X Y + (r+s+t) ≤ X.card + Y.card + Z.card)
    (b : d + Joint X Z + (r+s+t) ≤ X.card + Y.card + Z.card)
    (c : d + Joint Y Z + (r+s+t) ≤ X.card + Y.card + Z.card)
    (p : (X ∪ Y).card ≤ 17 → (X ∪ Y).card + 7 + 2 * Joint X Y ≤ 2 * (r+s))
    (q : (X ∪ Z).card ≤ 17 → (X ∪ Z).card + 7 + 2 * Joint X Z ≤ 2 * (r+t))
    (u : (Y ∪ Z).card ≤ 17 → (Y ∪ Z).card + 7 + 2 * Joint Y Z ≤ 2 * (s+t)) : False := by
  have e := card_union_add_card_inter X Y
  have f := card_union_add_card_inter X Z
  have g := card_union_add_card_inter Y Z
  have h := card_union_add_card_inter (X ∪ Y) Z
  have i := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have eq : X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by ext; simp only [mem_inter]; tauto
  rw [eq,← union_inter_distrib_right] at i
  have j := (price_joint X Y).1
  have k := (price_joint X Z).1
  have l := (price_joint Y Z).1
  obtain ⟨tr,sp⟩ := sp
  rcases count with ⟨len,bd⟩|⟨len,bd,xy,xz,yz⟩
  · have w : X.card + Y.card + Z.card ≤ 23 := by omega
    specialize p (by omega)
    specialize q (by omega)
    specialize u (by omega)
    by_cases m : Joint X Y + Joint X Z + Joint Y Z = 0
    · have z : (X ∩ Y ∩ Z).card ≤ (X ∩ Y).card := card_le_card inter_subset_left
      have n : Joint X Y = 0 := by omega
      unfold Joint at n
      split at n <;> omega
    have step : d + 1 + (r+s+t) ≤ X.card + Y.card + Z.card := by omega
    omega
  have hxy : (X ∩ Y).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp xy)
  have hxz : (X ∩ Z).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp xz)
  have hyz : (Y ∩ Z).card = 0 := card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp yz)
  specialize p (by omega)
  specialize q (by omega)
  specialize u (by omega)
  omega
end

-- RaiseWords
/-! Apply the rank count to any three nonzero simple tests that cover
the active positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

theorem impossible (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ind : IndependentPairs b c) (min6 : Six a) (tab : Table (c.comp transpose4))
    (nr : NoRuling G) 
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (lx : xr x ≤ 1) (ly : xr y ≤ 1) (lz : xr z ≤ 1)
    (cover : p = supp a x.val ∪ supp a y.val ∪ supp a z.val)
    (sz : p.card = 20 ∧ 5 ≤ charge b G p ∨ p.card = 21 ∧ 6 ≤ charge b G p ∧
      Disjoint (supp a x.val) (supp a y.val) ∧ Disjoint (supp a x.val) (supp a z.val) ∧
      Disjoint (supp a y.val) (supp a z.val))
    (sp : Sparse (supp a x.val) (supp a y.val) (supp a z.val)) : False := by
  have low (w : G) (nw : w ≠ 0) : 6 ≤ (supp a w.val).card :=
    min6 _ (fun h => nw (Subtype.ext h))
  have t := tally_bill e ind nr nx ny xy lx ly z (p:=p) cover.le
  have i := tally_bill e ind nr nx nz xz lx lz y (p:=p)
    (by rw [cover,union_right_comm])
  have j := tally_bill e ind nr ny nz yz ly lz x (p:=p)
    (by rw [cover,union_comm (supp a y.val ∪ supp a z.val),union_assoc])
  refine rank_contradiction (supp a x.val) (supp a y.val) (supp a z.val)
    (rankOn c (supp a x.val)) (rankOn c (supp a y.val)) (rankOn c (supp a z.val))
    (charge b G p) ?_ (low _ nx) (low _ ny) (low _ nz) sp t (by omega) (by omega)
    (pair_bill e n ind tab nr nx ny xy) (pair_bill e n ind tab nr nx nz xz)
    (pair_bill e n ind tab nr ny nz yz)
  rw [← cover]
  exact sz

theorem support_eq (live : IsSupport (a.domRestrict G) p) (z : G) :
    ones (a.domRestrict G) p z = supp a z.val := by
  ext i
  rw [show ones (a.domRestrict G) p z = p.filter (fun j => a z.val j = 1) from rfl]
  rw [mem_filter]
  exact ⟨fun m => mem_filter.mpr ⟨mem_univ _,m.2⟩,fun m =>
    ⟨(live i).mpr ⟨z,fun h => one_ne_zero ((mem_filter.mp m).2.symm.trans h)⟩,(mem_filter.mp m).2⟩⟩

theorem basis_cover {J : Type} [Fintype J] (v : Basis J F G)
    (live : IsSupport (a.domRestrict G) p) {r s t : J} (all : (univ : Finset J) = {r,s,t}) :
    p = supp a (v r).val ∪ supp a (v s).val ∪ supp a (v t).val := by
  let h := a.domRestrict G
  apply Subset.antisymm
  · intro i m
    by_contra n
    obtain ⟨x,nx⟩ := (live i).mp m
    have eq : (LinearMap.proj i).comp h = 0 := by
      apply v.ext
      intro k
      have mk : k ∈ ({r,s,t} : Finset J) := all ▸ mem_univ k
      change a (v k).val i = 0
      apply miss
      simp only [mem_insert,mem_singleton] at mk
      simp only [mem_union] at n
      rcases mk with rfl|rfl|rfl <;> tauto
    exact nx (LinearMap.congr_fun eq x)
  rw [← support_eq live,← support_eq live,← support_eq live]
  exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
end

-- RaisePure
/-! Close the tight twelve-term case by the pair-union rank argument. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

def Local (a c : M →ₗ[F] (I → F)) :=
  Six a ∧ Table (a.comp transpose4) ∧ Table (c.comp transpose4)

theorem no_flat (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) (ht : height H = 3) (d : finrank F H = 3)
    (cap : leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) ≤ 12)
    (n : Fintype.card I ≤ 42) (cp : p.card ≤ 21) (nr : NoRuling H) (loc : Local a c)
    (bd : finrank F (away b p) + p.card ≤ 23)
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

  have dis (j k : J) (ne : j ≠ k) : Disjoint (supp a (v j).val) (supp a (v k).val) := by
    apply disjoint_left.mpr
    intro i m l
    have z := no_mix form nr (mask_closed e sup w ht cap) (ind.read p) (v.ne_zero j)
      (v.ne_zero k) (fun h => ne (v.injective h)) (low j) (low k)
    have ip : i ∈ p := (sup i).mpr ⟨v j,fun e =>
      one_ne_zero ((mem_filter.mp m).2.symm.trans e)⟩
    have q := congrFun z ⟨i,ip⟩
    change a (v j).val i * a (v k).val i = 0 at q
    rw [(mem_filter.mp m).2,(mem_filter.mp l).2,one_mul] at q
    exact one_ne_zero q
  have count : (univ : Finset J).card = 3 := by
    rw [card_univ,← finrank_eq_card_basis v,d]
  obtain ⟨r,s,t,rs,rt,st,all⟩ := card_eq_three.mp count
  have q := exact_charge e (H:=H) (p:=p) (fun x hx => on_actual sup ⟨x,hx⟩)
  have lowp := loc.2.1 _ _ (fits_flip (show Fits a H p from fun x hx => on_actual sup ⟨x,hx⟩))
    (by unfold height; rw [rev_rev]; exact w.le)
  rw [dim_rev,d,show floorD 3 = 20 from rfl] at lowp
  exact impossible e n ind loc.1 loc.2.2 nr (v.ne_zero r) (v.ne_zero s) (v.ne_zero t)
    (fun m => rs (v.injective m)) (fun m => rt (v.injective m)) (fun m => st (v.injective m))
    (low r) (low s) (low t) (basis_cover v sup all) (by
      by_cases u : p.card = 20
      · exact .inl ⟨u,by omega⟩
      exact .inr ⟨by omega,by omega,dis _ _ rs,dis _ _ rt,dis _ _ st⟩)
    (disjoint_sparse (dis _ _ rs) (dis _ _ rt) (dis _ _ st))

theorem only_twenty (e : Exact a b c) (sup : IsSupport (a.domRestrict H) p)
    (w : width H = 2) (ht : 2 ≤ height H ∧ height H ≤ 3) (d : finrank F H = 3)
    (outcome : TwentyOne.Shape p.card pᶜ.card (height H) (finrank F (away b p)) (finrank F (away c p)))
    (n : Fintype.card I ≤ 42) (cp : p.card ≤ 21) (nr : NoRuling H) (loc : Local a c)
    (bd : finrank F (away b p) + p.card ≤ 23)
    (ind : IndependentPairs b c) :
    p.card = 20 ∧ pᶜ.card = 22 ∧ height H = 3 ∧
      finrank F (away b p) = 3 ∧ finrank F (away c p) = 2 ∧
      ∃ (t : Finset p) (f g : M →ₗ[F] (t → F)),
        t.card = 13 ∧ Formula H (surviving a H p t) f g := by
  obtain ⟨t,f,g,rep,size⟩ := actual_terms e sup w
  obtain ⟨lower,upper,small,at13⟩ := outcome
  have twelve := surplus H (by omega) t _ _ _ rep
  rw [Fintype.card_coe] at twelve
  have m := loc.2.1 _ _ (fits_flip (show Fits a H p from fun x hx => on_actual sup ⟨x,hx⟩))
    (by unfold height; rw [rev_rev]; exact w.le)
  rw [dim_rev,d,show floorD 3 = 20 from rfl] at m
  have hh : height H = 3 := by omega
  have full : leftOver p.card (height H) (finrank F (away b p)) (finrank F (away c p)) = 13 := by
    by_contra low
    exact no_flat e sup w hh d (by omega) n cp nr loc bd ind
  obtain ⟨a1,a2,a3,a4,a5⟩ := (at13 full).resolve_right (by omega)
  exact ⟨a1,a2,a3,a4,a5,t,f,g,by omega,rep⟩
end

-- RaiseReduced
/-! Only one original twenty-position configuration remains. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

theorem residual21 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 21)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (act : IsSupport (a.domRestrict (away a s)) p)
    (lc : Local a c) (ind : IndependentPairs b c) :
    TwentyOne.Residual a b c s p := by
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
  have bd := grow_in b sub
  rw [st.plane,cs] at bd
  unfold part at bd
  rw [compl_compl,card_compl] at bd
  have pm := card_le_univ p
  obtain ⟨m,t,hg,db,dc,red⟩ := only_twenty e act w h d (st.budget d w h act).1 n len nr lc (by omega) ind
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
  have cr := (rectangle (away c p)).trans (Nat.mul_le_mul_left _ (show height (away c p) ≤ 4 from (LinearMap.finrank_range_le _).trans vdim.le))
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

-- RaiseMixed
/-! At distance six, the repeated labels detect every word. At most four
linear forms on a three-space can take value one on a fixed vector. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

variable {h : G →ₗ[F] (I → F)} {E : Submodule F (G →ₗ[F] V)}

omit [Fintype I] in
theorem detect (d : finrank F G = 3) (fit : ∀ x : G, onSet p (h x))
    (lo : ∀ x : G, x ≠ 0 → ∀ t, onSet t (h x) → 6 ≤ t.card)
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

  obtain ⟨i,mi⟩ := card_pos.mp (show 0 < s.card by omega)
  let w := lab ⟨i,mi⟩
  have onel (j : s) : lab j x = 1 := (binary_scalar _).resolve_left (mem_filter.mp j.property).2
  have one : w x = 1 := onel _
  let T := fun (a : F × s) => lab a.2 + a.1 • w
  have ti : Function.Injective T := by
    rintro ⟨c,j⟩ ⟨d,k⟩ e
    have eq : c = d := by
      have u := LinearMap.congr_fun e x
      change lab j x + c * w x = lab k x + d * w x at u
      simp [one,onel] at u
      exact u
    subst d
    have : j = k := inj (add_right_cancel (show lab j + c • w = lab k + c • w from e))
    rwa [Prod.mk.injEq,eq_self_iff_true,true_and]
  have k := Fintype.card_le_of_injective T ti
  rw [Fintype.card_prod,Fintype.card_coe,show Fintype.card F = 2 from ZMod.card _] at k
  have dd : finrank F W = 3 := by unfold W; rw [Module.finrank_linearMap_self,d]
  rw [dd] at n
  omega

theorem mixed (f : TwentyOne.Scene a b c p) (lc : Local a c)
    (ind : IndependentPairs b c) : False := by
  let G := part a p
  let h := flippedList a G
  let E := (evaluate (rev G)).range
  have fit : Fits a G p := inside_fit _ _
  have fitH (x : rev G) : onSet p (h x) := fit _ (turn G x).property
  have lo (x : rev G) (nx : x ≠ 0) (t : Finset I) (hit : onSet t (h x)) : 6 ≤ t.card :=
    (lc.1 _ (fun k => nx ((turn G).injective (Subtype.ext k)))).trans (fit_le hit)
  have d : finrank F (rev G) = 3 := (dim_rev _).trans f.ad
  have det := detect (E:=E) d fitH lo (fun i m => (f.dichotomy m).imp_right And.left)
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
  have stop (j k l : J) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l)
      (fork : Fork (ones h p (v j)) (ones h p (v k)) (ones h p (v l))) : False := by
    refine isolated_fork ind f.eqn fit f.clean (x:=turn G (v j)) (y:=turn G (v k))
      (z:=turn G (v l)) (fun e => jk (v.injective ((turn G).injective e)))
      (turn_rank (v.ne_zero j) (thin j)) (turn_rank (v.ne_zero k) (thin k)) ?_ fork
    rintro i m (⟨hj,hl⟩|⟨hk,hl⟩)
    · exact (pair _ _ jl i m hj hl).2
    exact (pair _ _ kl i m hk hl).2

  obtain ⟨a₁,t₁,k₁⟩ := pair_cap (unique r s rs) ids
  obtain ⟨a₂,_,k₂⟩ := pair_cap (unique r t rt) (z:=v s) (fun i j l n u => ids i j l u n)
  obtain ⟨a₃,_,k₃⟩ := pair_cap (unique s t st) (z:=v r) (fun i j l n u => ids i j u l n)
  have sp : Sparse (ones h p (v r)) (ones h p (v s)) (ones h p (v t)) := by
    refine sparse a₁ a₂ a₃ t₁ ?_ (stop r s t rs rt st)
      (stop r t s rt rs st.symm) (stop s t r st rs.symm rt.symm)
    intro m
    refine ⟨k₁ m,k₂ ?_,k₃ ?_⟩
    · rwa [inter_right_comm]
    rwa [inter_comm _ (ones h p (v r)),← inter_assoc]
  let b' := v.map (turn G)
  have eq (j) : ones h p (v j) = supp a (b' j).val :=
    support_eq f.live (turn G (v j))
  rw [eq,eq,eq] at sp
  have fee := exact_charge f.eqn fit
  have rows : width G = 2 := f.rows
  rw [rows,f.bd] at fee
  have low (j : J) : xr (b' j) ≤ 1 := turn_rank (v.ne_zero j) (thin j)
  exact impossible f.eqn f.cap ind lc.1 lc.2.2 f.clean (b'.ne_zero r) (b'.ne_zero s) (b'.ne_zero t)
    (fun m => rs (b'.injective m)) (fun m => rt (b'.injective m)) (fun m => st (b'.injective m))
    (low r) (low s) (low t) (basis_cover b' f.live all) (.inl ⟨f.sz,by unfold G at fee; omega⟩) sp
end

end Audit43.Binary.Eight.Early.Raise
end

-- RaiseEight
/-! Exclude 21-position ruling planes already at minimum six.
The two support tables needed in one orientation concern row spaces. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.Raise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v : V} {H G : Space} {x y z : G} {s p q t : Finset I}

theorem no_plane (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    {u : V} (hu : u ≠ 0) {P : Submodule F V} (dp : finrank F P = 2)
    (cs : s.card = 21)
    (loc : ∀ i, i ∈ s ↔ ∃ y : P, b (ruling u y.val) i ≠ 0)
    (lc : Local a c) (ind : IndependentPairs b c) : False := by
  let p := Finset.univ.filter fun i => ∃ x : away a s, a x.val i ≠ 0
  have act : IsSupport (a.domRestrict (away a s)) p := fun i => by simp [p]
  have r := residual21 e n pa pb pc hu dp cs loc act lc ind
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
  have base : TwentyOne.Frame a b c p :=
    ⟨e,r.size,r.off,by rw [eq,r.dim],by rwa [eq],r.bdim,br,r.brows,r.cd,
      st.avoid.sub (off_le c sr)⟩
  have scene : TwentyOne.Scene a b c p := ⟨base,pa,pb,pc,n,by rw [eq,r.rows],by rw [eq,r.images],
    by rwa [eq],r.cdim⟩
  exact mixed scene lc ind

theorem plane_row (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Planes a) (pb : Planes b) (pc : Planes c)
    (lc : Local a c) (ind : IndependentPairs b c)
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
  exact no_plane e n pa pb pc hu dp (s:=t) (by omega) loc lc ind

theorem plane_both (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Starter a) (pb : Starter b) (pc : Starter c)
    (ma : Six a) (mc : Six c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) : Plane22 b := by
  intro v nv
  refine ⟨plane_row e n pa.plane pb.plane pc.plane ⟨ma,pa.other,pc.other⟩ ib nv,?_⟩
  rw [← flip_row]
  exact plane_row e.reverse n pc.flip.plane pb.flip.plane pa.flip.plane
    ⟨mc.flip,pc.flip.other,pa.flip.other⟩ ia.flip nv

end Audit43.Binary.Eight.Early.Raise
noncomputable section
namespace Audit43.Binary.Eight.Early
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo Finset
open Fixed
open scoped Classical

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {u v t w : V} {x y z : M} {U H : Space} {s : Finset I}

theorem eight_from_table (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Starter a) (pb : Starter b) (pc : Starter c)
    (ia : IndependentPairs a b) (ib : IndependentPairs b c) (ic : IndependentPairs c a) :
    RankOneEight a ∧ RankOneEight b ∧ RankOneEight c := by
  obtain ⟨sa,sb,sc⟩ := six_from_four e n pa pb pc
  have ra := Raise.plane_both e.cycle.cycle n pc pa pb sc sb ic ia
  have rb := Raise.plane_both e n pa pb pc sa sc ia ib
  have rc := Raise.plane_both e.cycle n pb pc pa sb sa ib ic
  exact eight_from_six e n ⟨ra,sa,pa.table,pa.other⟩ ⟨rb,sb,pb.table,pb.other⟩
    ⟨rc,sc,pc.table,pc.other⟩

end Audit43.Binary.Eight.Early
end
