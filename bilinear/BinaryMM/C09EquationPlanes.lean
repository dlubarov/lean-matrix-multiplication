import BinaryMM.C08Light

/-!
# 9. Equation planes in a three-row space
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Geo
open Module Expansion Costing Square
open scoped Classical

-- PlanePairs
/-! Each binary plane has six ordered bases. A basis belongs to only one plane. -/
section
variable {K L : Submodule F V}

def inside (K : Submodule F V) := (pts V).filter (· ∈ K)

theorem plane_pairs (T : Finset (Submodule F V)) (d : ∀ K ∈ T, finrank F K = 2) :
    T.card ≤ 35 := by
  let pairs := fun K => (inside K).offDiag
  have h : (T : Set (Submodule F V)).PairwiseDisjoint pairs := by
    intro K m L n ne
    apply Finset.disjoint_left.mpr
    intro p k l
    obtain ⟨x,y,w⟩ := Finset.mem_offDiag.mp k
    obtain ⟨x',y',_⟩ := Finset.mem_offDiag.mp l
    have sub : ({p.1,p.2} : Finset V) ⊆ inside (K ⊓ L) := by
      apply Finset.insert_subset
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp x).1,
          (Finset.mem_filter.mp x).2,(Finset.mem_filter.mp x').2⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp y).1,(Finset.mem_filter.mp y).2,(Finset.mem_filter.mp y').2⟩)
    have bnd := Finset.card_le_card sub
    rw [Finset.card_pair w] at bnd
    have dim : 2 ≤ finrank F ↥(K ⊓ L) := by
      have count : (inside (K ⊓ L)).card + 1 = 2 ^ finrank F ↥(K ⊓ L) := card_in _
      by_contra no
      have q := (show finrank F ↥(K ⊓ L) = 0 ∨ finrank F ↥(K ⊓ L) = 1 by omega)
      rcases q with e|e <;> rw [e] at count <;> omega
    have k1 : K ⊓ L = K := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (le_antisymm (Submodule.finrank_mono inf_le_left) ((d _ m).le.trans dim))
    have l1 : K ⊓ L = L := Submodule.eq_of_le_of_finrank_eq inf_le_right
      (le_antisymm (Submodule.finrank_mono inf_le_right) ((d _ n).le.trans dim))
    exact ne (k1.symm.trans l1)
  have sub : T.biUnion pairs ⊆ (pts V).offDiag := by
    intro p m
    obtain ⟨K,_,e⟩ := Finset.mem_biUnion.mp m
    exact Finset.offDiag_mono (Finset.filter_subset _ _) e
  have count := Finset.card_le_card sub
  have six (K) (m : K ∈ T) : (pairs K).card = 6 := by
    have k : (inside K).card + 1 = 2 ^ finrank F K := card_in K
    rw [d _ m] at k
    unfold pairs
    rw [Finset.offDiag_card,show (inside K).card = 3 by omega]
  have tot := pts_count (X:=V)
  rw [vdim] at tot
  rw [Finset.card_biUnion h, Finset.sum_congr rfl six,Finset.sum_const,smul_eq_mul,
    Finset.offDiag_card,show (pts V).card = 15 by omega] at count
  omega
end

-- FivePlanes
/-! The two coordinate planes and the graphs of 1, ω, ω² over the four-element field. -/
section
variable {K L : Submodule F V}

def cell (i : Fin 5) (x y : F) (j : Fin 4) : F :=
  let t := if j = 0 ∨ j = 2 then x else y
  if j < 2 then (if i = 0 then 0 else t)
  else if i = 0 ∨ i = 2 then t
  else if i = 1 then 0
  else if i = 3 then (if j = 2 then y else x+y)
  else if j = 2 then x+y else x

set_option maxHeartbeats 1000000 in
theorem cell_add : ∀ (i : Fin 5) (j : Fin 4) (x y z w : F),
    cell i (x+z) (y+w) j = cell i x y j + cell i z w j := by decide

set_option maxHeartbeats 1000000 in
theorem cell_mul : ∀ (i : Fin 5) (j : Fin 4) (r x y : F),
    cell i (r*x) (r*y) j = r * cell i x y j := by decide

def grid (i : Fin 5) : (F × F) →ₗ[F] V where
  toFun p := cell i p.1 p.2
  map_add' x y := funext fun j => cell_add i j x.1 x.2 y.1 y.2
  map_smul' r x := funext fun j => cell_mul i j r x.1 x.2

def base (i : Fin 5) := (grid i).range

set_option maxHeartbeats 1000000 in
theorem base_dim (i) : finrank F (base i) = 2 := by
  have h : ∀ (k : Fin 5) (x y z w : F),
      (∀ j, cell k x y j = cell k z w j) → x = z ∧ y = w := by decide
  have inj : Function.Injective (grid i) := by
    rintro ⟨x,y⟩ ⟨z,w⟩ e
    exact Prod.ext (h i x y z w (congrFun e)).1 (h i x y z w (congrFun e)).2
  unfold base
  rw [LinearMap.finrank_range_of_inj inj]
  simp

set_option maxHeartbeats 1000000 in
theorem base_disjoint {i k} (ne : i ≠ k) : Disjoint (base i) (base k) := by
  have h : ∀ (a b : Fin 5), a ≠ b → ∀ (x y z w : F),
      (∀ j, cell a x y j = cell b z w j) → x = 0 ∧ y = 0 := by decide
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨⟨x,y⟩,rfl⟩ ⟨⟨z,w⟩,e⟩
  obtain ⟨rfl,rfl⟩ := h i k ne x y z w (congrFun e.symm)
  exact map_zero (grid i)
end

-- MovingPlanes
/-! Invertible linear changes of variables act transitively on the planes. -/
section
variable {K L : Submodule F V}

abbrev Change := V ≃ₗ[F] V

def move (g : Change) (K : Submodule F V) := K.map g.toLinearMap

theorem move_dim (g : Change) (K : Submodule F V) :
    finrank F (move g K) = finrank F K := by
  unfold move
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj]
  exact fun _ _ e => Subtype.ext (g.injective e)

theorem move_move (h g : Change) (K : Submodule F V) :
    move h (move g K) = move (g.trans h) K := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,m,rfl⟩,rfl⟩
    exact ⟨x,m,rfl⟩
  rintro _ ⟨x,m,rfl⟩
  exact ⟨_,⟨x,m,rfl⟩,rfl⟩

theorem move_indep (g : Change) (d : Disjoint K L) :
    Disjoint (move g K) (move g L) := by
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,h,rfl⟩ ⟨y,m,e⟩
  have : y = x := g.injective e
  subst y
  rw [Submodule.disjoint_def.mp d _ h m,map_zero]

theorem move_to (d : finrank F K = 2) (e : finrank F L = 2) :
    ∃ g : Change, move g K = L := by
  obtain ⟨C,c⟩ := Submodule.exists_isCompl K
  obtain ⟨D,f⟩ := Submodule.exists_isCompl L
  have a := Submodule.finrank_add_eq_of_isCompl c
  have b := Submodule.finrank_add_eq_of_isCompl f
  let i := LinearEquiv.ofFinrankEq K L (d.trans e.symm)
  have z : finrank F C = finrank F D := by omega
  let j := LinearEquiv.ofFinrankEq C D z
  let l := Submodule.prodEquivOfIsCompl K C c
  let r := Submodule.prodEquivOfIsCompl L D f
  let g := l.symm.trans ((i.prodCongr j).trans r)
  refine ⟨g,Submodule.eq_of_le_of_finrank_eq ?_ ((move_dim g K).trans (d.trans e.symm))⟩
  rintro _ ⟨x,m,rfl⟩
  have hx : l (⟨x,m⟩,0) = x := add_zero x
  have he : l.symm x = (⟨x,m⟩,0) := l.symm_apply_eq.mpr hx.symm
  change r ((i.prodCongr j) (l.symm x)) ∈ L
  rw [he]
  change (i ⟨x,m⟩).val + (j 0).val ∈ L
  rw [map_zero,Submodule.coe_zero,add_zero]
  exact (i ⟨x,m⟩).property
end

-- SpreadVisits
/-! Every plane occurs equally often among the images of a fixed five-plane spread. -/
section
variable {K L : Submodule F V}

def spread (g : Change) := Finset.univ.image fun i => move g (base i)

theorem spread_dim {g} (m : K ∈ spread g) : finrank F K = 2 := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  rw [move_dim,base_dim]

theorem spread_disjoint {g} (m : K ∈ spread g) (n : L ∈ spread g) (ne : K ≠ L) :
    Disjoint K L := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp n
  exact move_indep g (base_disjoint (fun e => ne (e ▸ rfl)))

theorem spread_size (g) : (spread g).card = 5 := by
  unfold spread
  rw [Finset.card_image_iff.mpr,Finset.card_univ,Fintype.card_fin]
  intro i _ k _ e
  by_contra ne
  have d := move_indep g (base_disjoint ne)
  change move g (base i) = move g (base k) at e
  rw [e,disjoint_self] at d
  have x := (move_dim g (base k)).trans (base_dim k)
  rw [d,finrank_bot] at x
  contradiction

local instance changeCount : Fintype Change := by
  letI : Finite Change := Finite.of_injective (fun g : Change => (g : V → V))
    (fun _ _ e => LinearEquiv.ext (congrFun e))
  exact Fintype.ofFinite _

def frequency (K : Submodule F V) := (Finset.univ.filter fun g => K ∈ spread g).card

theorem frequency_le (d : finrank F K = 2) (e : finrank F L = 2) :
    frequency K ≤ frequency L := by
  obtain ⟨h,rfl⟩ := move_to d e
  apply Finset.card_le_card_of_injOn (fun g : Change => g.trans h)
  · intro g m
    obtain ⟨i,n,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp m).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr
      ⟨i,n,(move_move h g (base i)).symm⟩⟩
  intro g _ f _ w
  apply LinearEquiv.ext
  intro x
  exact h.injective (congrArg (fun j : Change => j x) w)

theorem visits (T : Finset (Submodule F V)) (d : ∀ K ∈ T, finrank F K = 2) :
    (∑ g : Change, (T ∩ spread g).card) = T.card * frequency (base 0) := by
  have h (g : Change) : (T ∩ spread g).card =
      ∑ K ∈ T, if K ∈ spread g then (1:ℕ) else 0 := by
    rw [Finset.sum_boole]
    congr 1
  have e (K) (m : K ∈ T) :
      (∑ g : Change, if K ∈ spread g then (1:ℕ) else 0) = frequency (base 0) := by
    rw [Finset.sum_boole]
    exact le_antisymm (frequency_le (d _ m) (base_dim 0)) (frequency_le (base_dim 0) (d _ m))
  simp_rw [h]
  rw [Finset.sum_comm,Finset.sum_congr rfl e,Finset.sum_const,smul_eq_mul]

theorem spread_bound (A : Finset (Submodule F V)) (d : ∀ K ∈ A, finrank F K = 2)
    (lim : ∀ g, (A ∩ spread g).card ≤ 3) : A.card ≤ 21 := by
  let T := Finset.univ.biUnion spread
  have t (K) (m : K ∈ T) : finrank F K = 2 := by
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp m
    exact spread_dim h
  have full (g) : (T ∩ spread g).card = 5 := by
    rw [Finset.inter_eq_right.mpr (show spread g ⊆ T from
      fun _ m => Finset.mem_biUnion.mpr ⟨g,Finset.mem_univ _,m⟩),spread_size]
  have all := visits T t
  simp_rw [full] at all
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at all
  have left := all.le.trans (Nat.mul_le_mul_right _ (plane_pairs T t))
  have right := Finset.sum_le_sum (s:=Finset.univ) (fun g _ => lim g)
  rw [visits A d,Finset.sum_const,Finset.card_univ,smul_eq_mul] at right
  have pos : 0 < Fintype.card Change := Fintype.card_pos_iff.mpr ⟨LinearEquiv.refl F V⟩
  apply Nat.le_of_mul_le_mul_right (c:=frequency (base 0)) <;> omega
end

end Audit43.Binary.Eight.Geo
end

-- ShortCount
/-! At most 28 short rank-two tests in the ten-dimensional neighbour. -/
noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {H G Z : Space} {s p q : Finset I} {x y z : M} {u v w : V}

namespace Setup
variable (f : Setup a b c u v) (ind : IndependentPairs a b)
include f ind

theorem tight_count (A : Finset M) (t : ∀ x ∈ A, TightTwo b c u v x) : A.card ≤ 21 := by
  have inj : Set.InjOn nullPlane ↑A := fun _ m _ n e => f.distinct (t _ m) (t _ n) e
  rw [← Finset.card_image_iff.mpr inj]
  apply Geo.spread_bound
  · intro K m
    obtain ⟨x,n,rfl⟩ := Finset.mem_image.mp m
    exact (t x n).dim
  intro g
  let B := A.filter fun x => nullPlane x ∈ Geo.spread g
  have sub : A.image nullPlane ∩ Geo.spread g ⊆ B.image nullPlane := by
    intro K m
    obtain ⟨k,s⟩ := Finset.mem_inter.mp m
    obtain ⟨x,n,rfl⟩ := Finset.mem_image.mp k
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨n,s⟩,rfl⟩
  refine (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (f.three_tens ind B (fun x m => t x (Finset.mem_filter.mp m).1) ?_))
  intro x m y n ne
  obtain ⟨mx,hx⟩ := Finset.mem_filter.mp m
  obtain ⟨my,hy⟩ := Finset.mem_filter.mp n
  exact Geo.spread_disjoint hx hy (fun eq => ne (inj mx my eq))

theorem short_count (A : Finset M) (t : ∀ x ∈ A, Short b c u v x) : A.card ≤ 28 := by
  let p := fun x => finrank F (hidden b c u x) = 2
  have two := f.tight_count ind (A.filter p) (fun x m =>
    ⟨t _ (Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2⟩)
  have three := f.triple_count (A.filter fun x => ¬p x)
    (fun x m => t _ (Finset.mem_filter.mp m).1) (by
      intro x m
      obtain ⟨mx,ne⟩ := Finset.mem_filter.mp m
      have a := t x mx
      have b1 := f.room a.mem
      dsimp only at b1
      have b2 := f.middle a.mem a.rank
      have low := b2.2 a.size
      unfold p at ne
      omega)
  have eq := Finset.card_filter_add_card_filter_not (s:=A) p
  omega

end Setup

end Audit43.Binary.Eight
end

noncomputable section
namespace Audit43.Binary.Eight.Fixed
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

-- LossCap
/-! Upper bounds for sums over unknown exceptional points. Thresholds avoid a sorting algorithm. -/
section
variable {X : Type} {I : Type} [Fintype I]

def Cap (h : X → ℤ) (pool : X → Prop) (k : ℕ) (b : ℤ) : Prop :=
  ∀ A : Finset X, (∀ x ∈ A, pool x) → A.card ≤ k → (∑ x ∈ A, h x) ≤ b

variable [Fintype X]

def price (h : X → ℤ) (pool : X → Prop) (k : ℕ) (t : ℤ) : ℤ :=
  k * t + ∑ x ∈ Finset.univ.filter pool, max (h x - t) 0

theorem threshold (h : X → ℤ) (pool : X → Prop) (k : ℕ) (t : ℤ) (lo : 0 ≤ t) :
    Cap h pool k (price h pool k t) := by
  intro A mem small
  have sep (x : X) (_ : x ∈ A) : h x ≤ t + max (h x - t) 0 := by omega
  have sub : A ⊆ Finset.univ.filter pool :=
    fun x m => Finset.mem_filter.mpr ⟨Finset.mem_univ _,mem x m⟩
  have b := Finset.sum_le_sum sep
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at b
  exact b.trans (add_le_add (mul_le_mul_of_nonneg_right (by omega) lo)
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)))
end

-- PointFloor
/-! Pointwise floors for the padded half-weights, retaining the parity of the proposed quadratic. -/
section
variable {X : Type} {I : Type} [Fintype I]

def floorAt (r : ℕ) (q : F) : ℤ :=
  if r = 1 then 4 + (one q : ℤ) else if r = 2 then 6 + (one q : ℤ)
  else if r = 3 then 10 - (one q : ℤ) else 0

def loss2 (r : X → ℕ) (q : X → F) (x : X) : Prop := r x = 2 ∧ q x = 1
def loss3 (r : X → ℕ) (q : X → F) (x : X) : Prop := r x = 3 ∧ q x = 0

theorem bit_mod (n : ℕ) : one (n : F) = n % 2 := by
  rw [show ∀ x : F, one x = x.val by decide,ZMod.val_natCast]

theorem point_floor (r m : ℕ) (q : F) (e : q = (((m+1)/2 : ℕ) : F))
    (l : r = 1 → 8 ≤ m) (a : r = 2 → 9 ≤ m) (b : r = 3 → 15 ≤ m) :
    floorAt r q ≤ (((m+1)/2 : ℕ) : ℤ) +
      (if r = 2 ∧ q = 1 ∧ m ≤ 10 then 2 else 0) +
      (if r = 3 ∧ q = 0 ∧ m ≤ 16 then 2 else 0) := by
  have t : one q = ((m+1)/2)%2 := e ▸ bit_mod _
  rcases binary_scalar q with h|h
  · rw [h,show one 0 = 0 by decide] at t
    simp only [h,floorAt,zero_ne_one,one,ite_false,
      true_and,false_and,and_false,Nat.cast_zero]
    split_ifs <;> omega
  rw [h,show one 1 = 1 by decide] at t
  simp only [h,floorAt,one_ne_zero,one,ite_true,true_and,false_and,
    and_false,ite_false,Nat.cast_one]
  split_ifs <;> omega

variable [AddCommGroup X] [Module F X] (g : X →ₗ[F] (I → F))

def half (x : X) : ℤ := ((mass (g x)+1)/2 : ℕ)

theorem sum_floor [Fintype X] (r : X → ℕ) (q : X → F) (e : ∀ x, q x = quadBit g x)
    (l : ∀ x, r x = 1 → 8 ≤ mass (g x)) (a : ∀ x, r x = 2 → 9 ≤ mass (g x))
    (b : ∀ x, r x = 3 → 15 ≤ mass (g x))
    (two : ∀ A : Finset X, (∀ x ∈ A, r x = 2 ∧ mass (g x) ≤ 10) → A.card ≤ 28)
    (three : ∀ A : Finset X, (∀ x ∈ A, r x = 3 ∧ mass (g x) ≤ 16) → A.card ≤ 11)
    (h : X → ℤ) (hn : ∀ x, 0 ≤ h x) {M₂ M₃ : ℤ}
    (p : Cap h (loss2 r q) 28 M₂) (s : Cap h (loss3 r q) 11 M₃) :
    (∑ x, h x * floorAt (r x) (q x)) ≤ (∑ x, h x * half g x) + M₂*2 + M₃*2 := by
  let m := fun x => mass (g x)
  let P := fun x => r x = 2 ∧ q x = 1 ∧ m x ≤ 10
  let S := fun x => r x = 3 ∧ q x = 0 ∧ m x ≤ 16
  have line (x) (_ : x ∈ Finset.univ) :
      h x * floorAt (r x) (q x) ≤ h x * half g x +
      (if P x then h x * 2 else 0) + (if S x then h x * 2 else 0) := by
    have v := mul_le_mul_of_nonneg_left (point_floor (r x) (m x) (q x) (e x)
      (l x) (a x) (b x)) (hn x)
    rw [mul_add,mul_add,mul_ite,mul_zero,mul_ite,mul_zero] at v
    exact v
  have z := Finset.sum_le_sum line
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter,← Finset.sum_filter,
    ← Finset.sum_mul,← Finset.sum_mul] at z
  have u := p (Finset.univ.filter P)
    (fun x i => let j := (Finset.mem_filter.mp i).2; ⟨j.1,j.2.1⟩)
    (two _ (fun x i => let j := (Finset.mem_filter.mp i).2; ⟨j.1,j.2.2⟩))
  have v := s (Finset.univ.filter S)
    (fun x i => let j := (Finset.mem_filter.mp i).2; ⟨j.1,j.2.1⟩)
    (three _ (fun x i => let j := (Finset.mem_filter.mp i).2; ⟨j.1,j.2.2⟩))
  exact z.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right u (by decide)))
    (mul_le_mul_of_nonneg_right v (by decide)))
end

-- PlaneFloor
/-! Support and parity on a weighted ruling plane, in either orientation. -/
section
variable {X : Type} {I : Type} [Fintype I]

variable [AddCommGroup X] [Module F X]

def RulingPair (x y : M) : Prop :=
  ∃ u v w : V, u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧
    ((x = ruling u v ∧ y = ruling u w) ∨ (x = imageRuling u v ∧ y = imageRuling u w))

def Triple (j : X →ₗ[F] M) (P : Finset X) : Prop :=
  ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ P = {x,y,x+y} ∧ RulingPair (j x) (j y)

theorem ruling_sum {c : M →ₗ[F] (I → F)} (pc : Profile23 c)
    {x y : M} (d : RulingPair x y) :
    46 ≤ weight c x + weight c y + weight c (x+y) := by
  let s := supp c x ∪ supp c y
  have mx : onSet s (c x) := fun _ n => miss fun t => n (Finset.mem_union_left _ t)
  have my : onSet s (c y) := fun _ n => miss fun t => n (Finset.mem_union_right _ t)
  have lo : 23 ≤ s.card := by
    obtain ⟨u,v,w,nu,nv,nw,ne,eq⟩ := d
    rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair_plane (pc u nu).1.1 nv nw ne mx my
    exact pair_plane (pc u nu).2.1 nv nw ne mx my
  have b := Finset.card_union_add_card_inter (supp c x) (supp c y)
  have k := (TwentyOne.hit_pair (c.domRestrict ⊤) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩).1
  change weight c (x+y) + 2 * (supp c x ∩ supp c y).card = weight c x + weight c y at k
  unfold s at lo
  unfold weight at *
  omega

def planePay (q : X → F) (P : Finset X) : ℤ := 24 - (one (∑ x ∈ P, q x) : ℤ)

theorem plane_floor {j : X →ₗ[F] M} {c : M →ₗ[F] (I → F)}
    (pc : Profile23 c) {P : Finset X} (d : Triple j P)
    {q : X → F} (e : ∀ x, q x = quadBit (c.comp j) x) :
    planePay q P ≤ ∑ x ∈ P, half (c.comp j) x := by
  let g := c.comp j
  have low : 46 ≤ ∑ x ∈ P, mass (g x) := by
    obtain ⟨x,y,nx,ny,ne,rfl,ok⟩ := d
    have h1 : x ∉ ({y,x+y} : Finset X) := by simp [ne,ny]
    have h2 : y ∉ ({x+y} : Finset X) := by simp [nx]
    rw [Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton,← add_assoc]
    have k := ruling_sum pc ok
    rw [← map_add] at k
    have z (x) : mass (g x) = weight c (j x) := by
      simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl
    rw [z,z,z]; exact k
  let total := ∑ x ∈ P, (mass (g x)+1)/2
  have m : (∑ x ∈ P, mass (g x)) ≤ 2*total := by
    unfold total
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by omega
  have bit : (∑ x ∈ P, q x) = (total : F) := by
    unfold total
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun x _ => e x)
  have z : (∑ x ∈ P, half (c.comp j) x) = (total : ℤ) := by
    unfold total; rw [Nat.cast_sum]; rfl
  rw [planePay,bit,z,bit_mod]
  omega
end

-- WeightedPlanes
/-! Pay for all plane constraints simultaneously, including overlaps. One more column accounts for parity. -/
section
variable {X : Type} {I : Type} [Fintype I]

def totalWeight (h : X → ℤ) (B : Finset (Finset X)) (z : Finset X → ℤ) (x : X) :=
  h x + ∑ P ∈ B, if x ∈ P then z P else 0

variable [AddCommGroup X] [Module F X] [Fintype X]

theorem sum_planes {c : M →ₗ[F] (I → F)} {j : X →ₗ[F] M} (pc : Profile23 c)
    {q : X → F} (e : ∀ x, q x = quadBit (c.comp j) x)
    (h : X → ℤ) (B : Finset (Finset X)) (z : Finset X → ℤ)
    (planes : ∀ P ∈ B, Triple j P) (nonneg : ∀ P ∈ B, 0 ≤ z P) :
    (∑ x, h x * half (c.comp j) x) + (∑ P ∈ B, z P * planePay q P) ≤
      ∑ x, totalWeight h B z x * half (c.comp j) x := by
  let w := half (c.comp j)
  have k (P : Finset X) (m : P ∈ B) :
      z P * planePay q P ≤ ∑ x, (if x ∈ P then z P else 0) * w x := by
    apply (mul_le_mul_of_nonneg_left (plane_floor pc (planes _ m) e) (nonneg _ m)).trans_eq
    rw [Finset.mul_sum]
    simp_rw [ite_mul,zero_mul]
    rw [Finset.sum_ite_mem,Finset.univ_inter]
  have t := Finset.sum_le_sum k
  rw [Finset.sum_comm] at t
  simp only [totalWeight,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  exact add_le_add le_rfl t

theorem thirty_five (g : X →ₗ[F] (I → F)) (s : Finset I)
    (fit : ∀ x, onSet s (g x)) (size : s.card ≤ 34)
    (H : X → ℤ) (L : ℤ) (bound : ∀ l, L ≤ walsh H l) :
    4 * (∑ x, H x * half g x) ≤ 35 * ((∑ x, H x) - L) := by
  have x := weighted_length g H s fit size L bound
  have y := weighted_bit H (parity g)
  have z := bound (parity g)
  have p (i : X) (_ : i ∈ Finset.univ) :
      H i * (mass (g i) : ℤ) + H i * (one (parity g i) : ℤ) = 2 * (H i * half g i) := by
    have s : (mass (g i) : ℤ) + one (parity g i) = 2 * half g i := by
      have := padded g i
      unfold half
      omega
    rw [← mul_add,s,mul_left_comm]
  have eq := Finset.sum_congr rfl p
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at eq
  omega
end

-- SingleColumns
/-! Recognize an outer product from the rank alone and compare columns when the sum also has rank one. -/
section
variable {X : Type} {I : Type} [Fintype I]

open Geo

theorem nz_of_one {x : M} (d : rk x = 1) : x ≠ 0 := by
  intro z
  have e := height_line x
  rw [d,z,show lineOf 0 = ⊥ from by simp [lineOf]] at e
  have h : height ⊥ = 0 := by
    have w := height_le (K:=⊥) (P:=⊥) (fun y n t => by rw [show y = 0 from n]; ext; simp [mv])
    rw [finrank_bot] at w
    omega
  omega

theorem factor_one {x : M} (d : rk x = 1) :
    ∃ a u : V, a ≠ 0 ∧ u ≠ 0 ∧ x = ruling a u := by
  have dim : finrank F (Out (lineOf x)) = 1 :=
    (out_dim _).trans ((height_line _).trans d)
  obtain ⟨u,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=Out (lineOf x)) (by intro h; rw [h,finrank_bot] at dim; contradiction)
  have line : Submodule.span F {u} = Out (lineOf x) :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      ((finrank_span_singleton n).trans dim.symm)
  let a : V := fun j => if mv x (unit j) = 0 then 0 else 1
  have v (j) : mv x (unit j) = a j • u := by
    have h := values (lineOf x) ⟨x,mem_line x⟩ (unit j)
    rw [← line] at h
    change mv x (unit j) ∈ Submodule.span F {u} at h
    rcases on_line h with t|t <;> simp [a,t,n]
  have eq : x = ruling a u := by
    ext i j
    have r := v j
    rw [Costing.entry] at r
    exact (congrFun r i).trans (mul_comm _ _)
  refine ⟨a,u,?_,n,eq⟩
  intro z
  apply nz_of_one d
  rw [eq,z]
  ext; simp [ruling]

theorem column_order {a b c u v w : V} (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : b ≠ 0) (ne : u ≠ v)
    (eq : ruling a u + ruling b v = ruling c w) (j : Fin 4) (h : a j = 1) :
    b j = 1 := by
  have col (k : Fin 4) : a k • u + b k • v = c k • w := by
    ext i
    have e := congrFun (congrFun eq i) k
    change a k * u i + b k * v i = c k * w i
    rw [mul_comm (a k),mul_comm (b k),mul_comm (c k)]
    exact e
  apply (binary_scalar _).resolve_left
  intro z
  have m := col j
  rw [h,z,one_smul,zero_smul,add_zero] at m
  rcases binary_scalar (c j) with k|k
  · rw [k,zero_smul] at m; exact hu m
  rw [k,one_smul] at m
  subst w
  obtain ⟨i,r⟩ : ∃ i, b i = 1 := by
    by_contra! no
    exact hb (funext fun i => (binary_scalar _).resolve_right (no i))
  have t := col i
  rw [r,one_smul] at t
  rcases binary_scalar (a i) with e|e <;> rcases binary_scalar (c i) with f|f <;>
    simp [e,f,add_zero_iff,ne,ne.symm,hv] at t
end

-- RankTriples
/-! Three rank-one points summing to zero belong to one ruling. -/
section
variable {X : Type} {I : Type} [Fintype I]

theorem common_factor {x y : M} (p : rk x = 1) (q : rk y = 1) (r : rk (x+y) = 1) :
    RulingPair x y := by
  have n := (add_zero_iff x y).not.mp (nz_of_one r)
  obtain ⟨c,w,_,_,eq⟩ := factor_one r
  obtain ⟨a,u,ha,hu,rfl⟩ := factor_one p
  obtain ⟨b,v,hb,hv,rfl⟩ := factor_one q
  by_cases ne : u = v
  · subst v
    exact ⟨u,a,b,hu,ha,hb,fun h => n (h ▸ rfl),Or.inr ⟨rfl,rfl⟩⟩
  have same : a = b := by
    funext j
    have l := column_order hu hv hb ne eq j
    have t := column_order hv hu ha (Ne.symm ne) ((add_comm _ _).trans eq) j
    rcases binary_scalar (a j) with h|h
    · exact h.trans ((binary_scalar (b j)).resolve_right (fun z => zero_ne_one (h.symm.trans (t z)))).symm
    exact h.trans (l h).symm
  subst b
  exact ⟨a,u,v,ha,hu,hv,ne,Or.inl ⟨rfl,rfl⟩⟩

variable [AddCommGroup X] [Module F X]

def RankTriple (r : X → ℕ) (P : Finset X) : Prop :=
  ∃ x y, P = {x,y,x+y} ∧ r x = 1 ∧ r y = 1 ∧ r (x+y) = 1

theorem as_triple {j : X →ₗ[F] M} {P : Finset X}
    (h : RankTriple (fun x => rk (j x)) P) : Triple j P := by
  obtain ⟨x,y,e,a,b,d⟩ := h
  have nx : x ≠ 0 := fun z => nz_of_one a (by rw [z,map_zero])
  have ny : y ≠ 0 := fun z => nz_of_one b (by rw [z,map_zero])
  have ne : x ≠ y := fun z => nz_of_one d (by rw [z,twice,map_zero])
  change rk (j (x+y)) = 1 at d
  rw [map_add] at d
  exact ⟨x,y,nx,ny,ne,e,common_factor a b d⟩
end

-- FixedCheck
/-! The fixed quadratic inequality for any linear coordinates on a subspace of the neighbour. -/
section
variable {X : Type} {I : Type} [Fintype I]

variable [AddCommGroup X] [Module F X] [Fintype X]
variable {a b c : M →ₗ[F] (I → F)} {u v : V}

def ranks (j : X →ₗ[F] M) (x : X) := rk (j x)

theorem point_estimate (f : Setup a b c u v) (ind : IndependentPairs a b)
    {j : X →ₗ[F] M} (inj : Function.Injective j)
    (sub : ∀ x, j x ∈ neighbour b c u v)
    {q : X → F} (e : ∀ x, q x = quadBit (c.comp j) x)
    (h : X → ℤ) (hn : ∀ x, 0 ≤ h x) {M₂ M₃ : ℤ}
    (p : Cap h (loss2 (ranks j) q) 28 M₂) (s : Cap h (loss3 (ranks j) q) 11 M₃) :
    (∑ x, h x * floorAt (ranks j x) (q x)) ≤
      (∑ x, h x * half (c.comp j) x) + M₂*2 + M₃*2 := by
  have eq (x) : mass ((c.comp j) x) = weight c (j x) := by
    simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl
  refine sum_floor (c.comp j) (ranks j) q e ?_ ?_ ?_ ?_ ?_ h hn p s
  · intro x rank
    rw [eq]
    exact weight_low f.low (nz_of_one rank)
  · intro x r
    rw [eq]
    exact (f.middle (sub x) r).1
  · intro x r
    rw [eq]
    exact (f.high (sub x) r).1
  · intro A t
    rw [← Finset.card_image_of_injective A inj]
    apply f.short_count ind
    intro y m
    obtain ⟨x,n,rfl⟩ := Finset.mem_image.mp m
    exact ⟨sub x,(t _ n).1,(eq x) ▸ (t _ n).2⟩
  intro A t
  rw [← Finset.card_image_of_injective A inj]
  have cases (y) (m : y ∈ A.image j) :
      y ∈ neighbour b c u v ∧ rk y = 3 ∧ weight c y ≤ 16 := by
    obtain ⟨x,n,rfl⟩ := Finset.mem_image.mp m
    exact ⟨sub x,(t _ n).1,(eq x) ▸ (t _ n).2⟩
  exact (f.long_count (A.image j) (fun y m => (cases y m).1)
    (fun y m => (cases y m).2.1) (fun y m => (cases y m).2.2)).1

/-- Inequality (96). The only dependence on the chosen coordinates is through j and q. -/
theorem necessary (f : Setup a b c u v) (ind : IndependentPairs a b)
    {j : X →ₗ[F] M} (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    {q : X → F} (e : ∀ x, q x = quadBit (c.comp j) x)
    (h : X → ℤ) (hn : ∀ x, 0 ≤ h x) {M₂ M₃ : ℤ}
    (p : Cap h (loss2 (ranks j) q) 28 M₂) (s : Cap h (loss3 (ranks j) q) 11 M₃)
    (B : Finset (Finset X)) (z : Finset X → ℤ)
    (planes : ∀ P ∈ B, RankTriple (ranks j) P) (nonneg : ∀ P ∈ B, 0 ≤ z P)
    (L : ℤ) (bound : ∀ l, L ≤ walsh (totalWeight h B z) l) :
    4 * ((∑ x, h x * floorAt (ranks j x) (q x)) + (∑ P ∈ B, z P * planePay q P)
       - 2*M₂ - 2*M₃) ≤ 35 * ((∑ x, totalWeight h B z x) - L) := by
  let t := (supp b (ruling u v))ᶜ
  have size : t.card ≤ 34 := by
    have lim := f.card
    have sz : (supp b (ruling u v)).card = 8 := f.eight
    rw [Finset.card_compl]; omega
  have fit (x) : onSet t ((c.comp j) x) :=
    fun i n => away_iff.mp (sub x) i (by simpa [t] using n)
  have pt := point_estimate f ind inj sub e h hn p s
  have pl := sum_planes f.pc e h B z (fun P m => as_triple (planes P m)) nonneg
  have up := thirty_five _ t fit size _ L bound
  omega
end

end Audit43.Binary.Eight.Fixed
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- DifferenceRows
/-! Differencing a weighted quadratic sum. Retain a linear term before taking row bounds. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

def corr (g : X → ℤ) (q : X → F) : ℤ := ∑ x, g x * sign (q x)

def row (g : X → ℤ) (i : X) := walsh (fun x => g x * g (x+i))
end

-- ShiftedTest
/-! One integer comparison removes every quadratic with small bias, independent of its polar map. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

theorem shift_corr (h : X → ℤ) (q : X → F) (b : ℤ) :
    corr (fun x => h x-b) q = corr h q - b * walsh (sign ∘ q) 0 := by
  simp only [corr,sub_mul,Finset.sum_sub_distrib,walsh_zero,Function.comp_apply,Finset.mul_sum]
end

-- PolarSupport
/-! When the coefficient at zero survives, the support is exactly the image of the polar map. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

variable {q : X → F}

omit [Fintype X] in
theorem symmetry (a : Quadratic q) (i x : X) : a.diff i x = a.diff x i := by
  have t := a.shift x i
  rw [add_comm x i,a.shift,← add_assoc,← add_assoc,add_comm (q i)] at t
  exact (add_left_cancel t).symm

omit [Fintype X] in
def polar (a : Quadratic q) : X →ₗ[F] (X →ₗ[F] F) where
  toFun := a.diff
  map_add' i j := by
    ext x
    rw [LinearMap.add_apply,symmetry a (i+j),map_add,symmetry a x i,symmetry a x j]
  map_smul' b i := by
    ext x
    rw [LinearMap.smul_apply,symmetry a (b • i),map_smul,symmetry a x i]
    rfl

theorem at_polar (a : Quadratic q) (i : X) :
    walsh (sign ∘ q) (a.diff i) = sign (q i) * walsh (sign ∘ q) 0 := by
  rw [walsh_zero,← Equiv.sum_comp (Equiv.addRight i) (sign ∘ q),Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change sign (q x)*sign (a.diff i x) = sign (q i)*sign (q (x+i))
  rw [a.shift,sign_add,sign_add,mul_left_comm (sign (q i)),← mul_assoc (sign (q i)),
      sign_sq,one_mul]

theorem support (a : Quadratic q) (nz : walsh (sign ∘ q) 0 ≠ 0)
    (l : X →ₗ[F] F) : walsh (sign ∘ q) l ≠ 0 ↔ l ∈ LinearMap.range (polar a) := by
  constructor
  · intro nonzero
    by_contra missing
    have vanish (x : X) : (∑ i, sign (l i)*sign (a.diff i x)) = 0 := by
      have d : l+a.diff x ≠ 0 := fun e => missing ⟨x, by
        change a.diff x = l
        have s := congrArg (fun y => y + a.diff x) e
        simpa only [add_assoc,twice,add_zero,zero_add] using s.symm⟩
      simp_rw [symmetry a _ x,← sign_add]
      exact (lin_sum (l+a.diff x)).trans (ite_eq_right d)
    apply mul_ne_zero nonzero nz
    calc
      _ = ∑ i, sign (l i)*walsh (sign ∘ q) (a.diff i) := by
        simp_rw [at_polar,← mul_assoc,← Finset.sum_mul]
        simp only [walsh,Function.comp_apply,mul_comm (sign (l _))]
      _ = ∑ x, sign (q x)*(∑ i, sign (l i)*sign (a.diff i x)) := by
        simp only [walsh,Function.comp_apply,Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      _ = 0 := by simp_rw [vanish,mul_zero,Finset.sum_const_zero]
  rintro ⟨i,rfl⟩
  change walsh _ (a.diff i) ≠ 0
  rw [at_polar]
  exact mul_ne_zero (by unfold sign; split <;> decide) nz
end

-- TenInversion
/-! Inversion and Parseval for the ten-dimensional case. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]
variable [FiniteDimensional F X] [Fintype (X →ₗ[F] F)]

theorem dual_count (d : finrank F X = 10) : Fintype.card (X →ₗ[F] F) = 1024 := by
  rw [cardF,finrank_linearMap_self,d]; decide

theorem orthogonal (d : finrank F X = 10) (x : X) :
    (∑ l : X →ₗ[F] F, sign (l x)) = if x = 0 then 1024 else 0 := by
  by_cases h : x = 0
  · simp [h,sign,dual_count d]
  obtain ⟨f,e⟩ := Projective.exists_dual_eq_one F h
  have t := Equiv.sum_comp (Equiv.addLeft f) (fun l : X →ₗ[F] F => sign (l x))
  have flip (l : X →ₗ[F] F) : sign (Equiv.addLeft f l x) = - sign (l x) := by
    change sign (f x + l x) = _
    rw [e]
    exact (show ∀ a : F, sign (1+a) = - sign a by decide) _
  simp_rw [flip] at t
  rw [Finset.sum_neg_distrib] at t
  rw [ite_eq_right h]
  exact (show ∀ n : ℤ, -n = n → n = 0 from fun n hn => by omega) _ t

variable [Fintype X]

theorem invert (d : finrank F X = 10) (h : X → ℤ) (y : X) :
    ∑ l : X →ₗ[F] F, walsh h l * sign (l y) = 1024 * h y := by
  have iden (l : X →ₗ[F] F) x :
      h x * sign (l x) * sign (l y) = h x * sign (l (x+y)) := by
    rw [map_add,sign_add,mul_assoc]
  simp only [walsh,Finset.sum_mul,iden]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal d,add_zero_iff]
  simp [mul_ite,mul_comm]

theorem duality (d : finrank F X = 10) (h g : X → ℤ) :
    ∑ l : X →ₗ[F] F, walsh h l * walsh g l = 1024 * ∑ x, h x * g x := by
  have eq (l : X →ₗ[F] F) :
      walsh h l * walsh g l = ∑ x, walsh h l * sign (l x) * g x := by
    conv => lhs; rhs; unfold walsh
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc,mul_comm (g x)]
  simp_rw [eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,invert d,mul_assoc]
  rw [Finset.mul_sum]
end

-- LowSpectrum
/-! Integer spectral alternatives forced by the shifted test. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

variable [FiniteDimensional F X] [Fintype (X →ₗ[F] F)] {q : X → F}

theorem alternatives (a : Quadratic q) (dim : finrank F X = 10)
    (bias : walsh (sign ∘ q) 0 < -128) :
    ∃ (d : ℤ) (P N : Finset (X →ₗ[F] F)), (d = 2 ∨ d = 4) ∧
      (P.card : ℤ) - N.card = d ∧ (P.card : ℤ) + N.card = d*d ∧
      0 ∈ N ∧ Disjoint P N ∧ (∀ l, l ∈ P ∪ N ↔ l ∈ LinearMap.range (polar a)) ∧
      (∀ x, d * sign (q x) = (∑ l ∈ P, sign (l x)) - ∑ l ∈ N, sign (l x)) ∧
      ∀ h : X → ℤ, d * corr h q =
        (∑ l ∈ P, walsh h l) - ∑ l ∈ N, walsh h l := by
  let w := walsh (sign ∘ q)
  have first : ∑ l, w l = 1024 := by
    simpa [a.zero,sign] using invert dim (sign ∘ q) 0
  have sz : Fintype.card X = 1024 := by rw [cardF,dim]; decide
  let c : ℤ := - w 0
  have big : 128 < c := by change 128 < - walsh (sign ∘ q) 0; omega
  have pos : 0 < c := by omega
  have nz : w 0 ≠ 0 := by unfold c at big; omega
  have sq : c*c = a.scale := by
    rw [show c = - w 0 from rfl,neg_mul_neg]
    exact a.nonzero_square _ nz
  let P := Finset.univ.filter fun l => w l = c
  let N := Finset.univ.filter fun l => w l = -c
  have split (g : (X →ₗ[F] F) → ℤ) :
      (∑ l, g l * w l) = c * ((∑ l ∈ P, g l) - ∑ l ∈ N, g l) := by
    unfold P N
    rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    by_cases z : w l = 0
    · simp [z,ne_of_lt pos,pos.ne']
    have diff : c ≠ -c := by omega
    have e : w l ^ 2 = c ^ 2 := by
      rw [pow_two,pow_two,sq]; exact a.nonzero_square l z
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq <;>
      simp [eq,diff,Ne.symm diff,mul_comm]
  let d : ℤ := (P.card : ℤ) - N.card
  have prod : c*d = 1024 := by
    simpa [first,d] using (split fun _ => 1).symm
  have zero : 0 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(neg_neg _).symm⟩
  have size : (P.card : ℤ) + N.card = d*d := by
    have second : (∑ l, w l * w l) = 1024 * 1024 := by
      unfold w
      rw [duality dim]
      simp only [Function.comp_apply,sign_sq,Finset.sum_const,Finset.card_univ,sz,
        nsmul_eq_mul,mul_one]
      rfl
    have pp : ∑ l ∈ P, w l = (P.card : ℤ) * c := by
      rw [Finset.sum_eq_card_nsmul (b := c) (fun l h => (Finset.mem_filter.mp h).2),nsmul_eq_mul]
    have nn : ∑ l ∈ N, w l = (N.card : ℤ) * (-c) := by
      rw [Finset.sum_eq_card_nsmul (b := -c) (fun l h => (Finset.mem_filter.mp h).2),nsmul_eq_mul]
    have eq := (split w).symm.trans second
    rw [pp,nn,mul_neg (N.card : ℤ) c,sub_neg_eq_add,← add_mul,← prod,mul_mul_mul_comm c d c d,
      mul_assoc c c] at eq
    exact mul_left_cancel₀ pos.ne' (mul_left_cancel₀ pos.ne' (by
      rw [mul_comm _ c] at eq
      exact eq))
  have dp : 0 < d := pos_of_mul_pos_right (prod.symm ▸ (by decide : (0:ℤ) < 1024)) pos.le
  have small : d < 8 := by
    by_contra! bad
    have h := mul_le_mul (show (129:ℤ) ≤ c by omega) bad (by decide : (0:ℤ) ≤ 8) pos.le
    omega
  have one : d ≠ 1 := by
    intro e
    have n := Finset.card_pos.mpr (show N.Nonempty from ⟨0,zero⟩)
    have r : d = (P.card : ℤ) - N.card := rfl
    rw [e] at size
    omega
  have cases : d = 2 ∨ d = 4 := by
    have pool : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
    rcases pool with e|e|e|e|e|e <;> rw [e] at prod <;> omega
  refine ⟨d,P,N, cases, rfl,size,zero,?_,?_,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun l m n => by
      have := (Finset.mem_filter.mp m).2
      have := (Finset.mem_filter.mp n).2
      omega
  · intro l
    rw [← support a nz,Finset.mem_union]
    by_cases z : w l = 0
    · simp [P,N,z,ne_of_lt pos,pos.ne',show walsh (sign ∘ q) l = 0 from z]
    have e : w l ^ 2 = c ^ 2 := by
      rw [pow_two,pow_two,sq]; exact a.nonzero_square l z
    exact iff_of_true (by simpa [P,N] using sq_eq_sq_iff_eq_or_eq_neg.mp e) z
  · intro x
    have t := (invert dim (sign ∘ q) x).symm
    have u := split (fun l => sign (l x))
    have swap (l : X →ₗ[F] F) : sign (l x) * w l = w l * sign (l x) := mul_comm _ _
    simp only [swap] at u
    have v := t.trans u
    rw [← prod,mul_assoc] at v
    exact mul_left_cancel₀ pos.ne' v
  · intro h
    have t := (duality dim h (sign ∘ q)).symm.trans (split (walsh h))
    rw [← prod,mul_assoc] at t
    exact mul_left_cancel₀ pos.ne' t
end

-- AddPlanes
/-! Expand weighted incidence sums and keep the 34 ordinary columns separate from parity. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

omit [AddCommGroup X] [Module F X] in
theorem distribute (h : X → ℤ) (B : Finset (Finset X)) (z : Finset X → ℤ) (w : X → ℤ) :
    ∑ x, totalWeight h B z x * w x =
      (∑ x, h x * w x) + ∑ P ∈ B, z P * ∑ x ∈ P, w x := by
  simp only [totalWeight,add_mul,Finset.sum_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P _ => ?_
  simp_rw [ite_mul,zero_mul]
  rw [Finset.sum_ite_mem,Finset.univ_inter,Finset.mul_sum]

theorem weight_at_zero (h : X → ℤ) (B : Finset (Finset X)) (z : Finset X → ℤ)
    (planes : ∀ P ∈ B, Triple j P) :
    (∑ x, totalWeight h B z x) = (∑ x, h x) + 3*(∑ P ∈ B, z P) := by
  have eq (P) (m : P ∈ B) : z P * (P.card : ℤ) = 3*z P := by
    obtain ⟨x,y,nx,ny,ne,rfl,_⟩ := planes P m
    have h1 : x ∉ ({y,x+y} : Finset X) := by simp [ne,ny]
    have h2 : y ∉ ({x+y} : Finset X) := by simp [nx]
    rw [Finset.card_insert_of_notMem h1,Finset.card_insert_of_notMem h2,
      Finset.card_singleton,mul_comm]
    rfl
  have t := distribute h B z (fun _ => 1)
  simp only [mul_one,Finset.sum_const,nsmul_eq_mul] at t
  rw [t,Finset.sum_congr rfl eq,Finset.mul_sum]

omit [Fintype X] in
theorem raw_plane (pc : Profile23 c) {P : Finset X} (d : Triple j P) :
    46 ≤ ∑ x ∈ P, (mass ((c.comp j) x) : ℤ) := by
  obtain ⟨x,y,nx,ny,ne,rfl,ok⟩ := d
  have h1 : x ∉ ({y,x+y} : Finset X) := by simp [ne,ny]
  have h2 : y ∉ ({x+y} : Finset X) := by simp [nx]
  rw [Finset.sum_insert h1,Finset.sum_insert h2,Finset.sum_singleton]
  have k := ruling_sum pc ok
  rw [← map_add] at k
  have e (x) : mass ((c.comp j) x) = weight c (j x) := by
    simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl
  rw [e,e,e]; omega
end

-- ThreePrices
/-! Tests supported on rank three give uniform bounds before q is known. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

structure Prices (r : X → ℕ) where
  h : X → ℤ
  B : Finset (Finset X)
  z : Finset X → ℤ
  budget : ℤ
  J : ℤ
  K : ℤ
  high : ∀ x, r x ≠ 3 → h x = 0
  points : ∀ x, 0 ≤ h x
  cap : Cap h (fun _ => True) 11 budget
  planes : ∀ P ∈ B, RankTriple r P
  coefficients : ∀ P ∈ B, 0 ≤ z P
  combined : ∀ l, J ≤ walsh (totalWeight h B z) l
  bare : ∀ l, K ≤ walsh h l

namespace Prices
variable {r : X → ℕ} (w : Prices r)

def T := ∑ x, w.h x
def Z := ∑ P ∈ w.B, w.z P
def G₀ := 3*w.T - 13*w.Z - 8*w.budget + 35*w.J

theorem cap_two (q : X → F) : Cap w.h (loss2 r q) 28 0 := by
  intro A m _
  exact le_of_eq (Finset.sum_eq_zero (fun x t => w.high x (by rw [(m x t).1]; decide)))

theorem cap_three (q : X → F) : Cap w.h (loss3 r q) 11 w.budget :=
  fun A _ n => w.cap A (fun _ _ => trivial) n

theorem floor_sum (q : X → F) :
    4*(∑ x, w.h x * floorAt (r x) (q x)) = 38*w.T + 2*corr w.h q := by
  unfold T corr
  rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases e : r x = 3
  · rw [e]
    rcases binary_scalar (q x) with h|h
    · rw [h,show floorAt 3 0 = 10 by decide,show sign 0 = 1 by decide]; omega
    rw [h,show floorAt 3 1 = 9 by decide,show sign 1 = -1 by decide]; omega
  simp [w.high x e]

end Prices
end

-- ForcedSign
/-! The bonus in a signed correlation bound. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

namespace Prices
variable (w : Prices (ranks j))

def bonus (q : X → F) :=
  ∑ P ∈ w.B, w.z P * (planePay q P - 23)

theorem force_bonus
    (f : Setup a b c u v) (ind : IndependentPairs a b)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (e : ∀ x, q x = quadBit (c.comp j) x) : w.G₀ + 4*w.bonus q ≤ -2*corr w.h q := by
  have t := necessary f ind inj sub e w.h w.points (w.cap_two q) (w.cap_three q)
    w.B w.z w.planes w.coefficients w.J w.combined
  rw [weight_at_zero _ _ _ (fun _ m => as_triple (w.planes _ m))] at t
  have lhs := w.floor_sum q
  unfold G₀ T Z bonus
  unfold T at lhs
  simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  omega

end Prices
end

-- ChartSpectrum
/-! The weighted spectral gain of a chart. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

def gain {r : X → ℕ} (P N : Finset (X →ₗ[F] F)) (w : Prices r) :=
  (∑ l ∈ N, walsh w.h l) - ∑ l ∈ P, walsh w.h l
end

-- ColumnList
/-! Retain the individual labels of the ordinary and parity columns. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

def label (s : Finset I) (g : X →ₗ[F] (I → F)) : Option s → (X →ₗ[F] F)
  | none => parity g
  | some i => (LinearMap.proj i.val).comp g

omit [Fintype X] in
theorem count_label (s : Finset I) (g : X →ₗ[F] (I → F)) (fit : ∀ x, onSet s (g x))
    (x : X) : ∑ i, (one (label s g i x) : ℤ) = 2*half g x := by
  have r : mass (g x) = ∑ i : s, one (g x i) := by
    rw [← Finset.sum_subtype s (fun _ => Iff.rfl) (fun i => one (g x i))]
    exact (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ n => by simp [fit x i n,one])).symm
  rw [Fintype.sum_option]
  change (one (parity g x) : ℤ) + (∑ i : s, (one (g x i) : ℤ)) = _
  rw [← Nat.cast_sum,← r]
  have := padded g x
  unfold half
  omega

theorem label_sum (s : Finset I) (g : X →ₗ[F] (I → F)) (fit : ∀ x, onSet s (g x))
    (H : X → ℤ) :
    4*(∑ x, H x*half g x) = ∑ i, ((∑ x, H x) - walsh H (label s g i)) := by
  simp_rw [← weighted_bit]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [← Finset.mul_sum,count_label s g fit]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [mul_left_comm (H x)]; omega

omit [AddCommGroup X] [Module F X] in
theorem allowance (f : X → ℤ) (cap : Fintype.card X ≤ 35) (T L : ℤ)
    (le : L ≤ T) (lower : ∀ i, L ≤ f i) (i : X) :
    (∑ k, (T-f k)) + (f i-L) ≤ 35*(T-L) := by
  have x := Finset.single_le_sum (f := fun j => f j - L)
    (fun j _ => sub_nonneg.mpr (lower j)) (Finset.mem_univ i)
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => show (T-f j)+(f j-L) = T-L by omega)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at eq
  have y := mul_le_mul_of_nonneg_right (show (Fintype.card X : ℤ) ≤ 35 by omega)
    (sub_nonneg.mpr le)
  omega
end

-- ColumnPrice
/-! A charge for one specified column and the total cost of the remaining columns. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

structure Cut (r : X → ℕ) (q : X → F) where
  h : X → ℤ
  B : Finset (Finset X)
  z : Finset X → ℤ
  M₂ : ℤ
  M₃ : ℤ
  points : ∀ x, 0 ≤ h x
  planes : ∀ P ∈ B, RankTriple r P
  coefficients : ∀ P ∈ B, 0 ≤ z P
  two : Cap h (loss2 r q) 28 M₂
  three : Cap h (loss3 r q) 11 M₃

namespace Cut
variable {r : X → ℕ} (w : Cut r q)

def H := totalWeight w.h w.B w.z
def T := ∑ x, w.H x
def cost :=
    4 * ((∑ x, w.h x * floorAt (r x) (q x)) + (∑ P ∈ w.B, w.z P * planePay q P)
       - 2*w.M₂ - 2*w.M₃)

omit [Fintype X] [Module F X] in
theorem nonnegative (x : X) : 0 ≤ w.H x := by
  refine add_nonneg (w.points _) (Finset.sum_nonneg fun P m => ?_)
  split
  · exact w.coefficients P m
  exact le_rfl

theorem at_most (l : X →ₗ[F] F) : walsh w.H l ≤ w.T := by
  have t := weighted_bit w.H l
  have n := Finset.sum_nonneg (s := Finset.univ)
    (fun x _ => mul_nonneg (w.nonnegative x) (show 0 ≤ (one (l x) : ℤ) by omega))
  unfold T
  omega

end Cut

def positions (b : M →ₗ[F] (I → F)) (u v : V) := (supp b (ruling u v))ᶜ

theorem charge (w : Cut (ranks j) q)
    (f : Setup a b c u v) (ind : IndependentPairs a b)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (e : ∀ x, q x = quadBit (c.comp j) x)
    (L : ℤ) (bound : ∀ i, L ≤ walsh w.H (label (positions b u v) (c.comp j) i))
    (i : Option (positions b u v)) :
    w.cost + (walsh w.H (label (positions b u v) (c.comp j) i) - L) ≤ 35*(w.T-L) := by
  let t := positions b u v
  have size : Fintype.card (Option t) ≤ 35 := by
    have lim := f.card
    have sz : (supp b (ruling u v)).card = 8 := f.eight
    rw [Fintype.card_option,Fintype.card_coe]
    unfold t positions
    rw [Finset.card_compl]; omega
  have fit (x) : onSet t ((c.comp j) x) :=
    fun i n => away_iff.mp (sub x) i (by simpa [t,positions] using n)
  have pt := point_estimate f ind inj sub e w.h w.points w.two w.three
  have pl := sum_planes f.pc e w.h w.B w.z (fun P m => as_triple (w.planes P m)) w.coefficients
  have lo : w.cost ≤ 4*(∑ x, w.H x * half (c.comp j) x) := by
    unfold Cut.cost Cut.H
    omega
  rw [label_sum t _ fit] at lo
  exact le_trans (add_le_add lo le_rfl)
    (allowance _ size _ L ((bound i).trans (w.at_most _)) bound i)
end

-- MoveColumns
/-! A forbidden column label stays forbidden under verified symmetries of the two point labels. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

variable {r : X → ℕ} {l : X →ₗ[F] F}

def Occurs (b c : M →ₗ[F] (I → F)) (u v : V) (r : X → ℕ) (q : X → F)
    (l : X →ₗ[F] F) : Prop :=
  ∃ j : X →ₗ[F] M, Function.Injective j ∧ (∀ x, j x ∈ neighbour b c u v) ∧
    r = ranks j ∧ (∀ x, q x = quadBit (c.comp j) x) ∧
    ∃ i, l = label (positions b u v) (c.comp j) i

omit [Fintype X] in
theorem move_label (s : Finset I) (g : X →ₗ[F] (I → F)) (m : X →ₗ[F] X) (i : Option s) :
    (label s g i).comp m = label s (g.comp m) i := by
  cases i <;> rfl

omit [Fintype X] in
theorem move (m : X →ₗ[F] X) (inj : Function.Injective m)
    (rank : ∀ x, r (m x) = r x) (quad : ∀ x, q (m x) = q x)
    (o : Occurs b c u v r q l) : Occurs b c u v r q (l.comp m) := by
  obtain ⟨j,jin,sub,rfl,e,i,rfl⟩ := o
  refine ⟨j.comp m,jin.comp inj,fun x => sub (m x),funext fun x => (rank x).symm,
    fun x => (quad x).symm.trans (e (m x)),i,?_⟩
  exact move_label _ _ _ _

omit [Fintype X] in
theorem propagate (m : X ≃ₗ[F] X)
    (rank : ∀ x, r (m x) = r x) (quad : ∀ x, q (m x) = q x)
    (bad : ¬ Occurs b c u v r q l) : ¬ Occurs b c u v r q (l.comp m.toLinearMap) := by
  intro o
  have k := move m.symm.toLinearMap m.symm.injective
    (fun x => (rank (m.symm x)).symm.trans (congrArg r (m.apply_symm_apply x)))
    (fun x => (quad (m.symm x)).symm.trans (congrArg q (m.apply_symm_apply x))) o
  apply bad
  have e : (l.comp m.toLinearMap).comp m.symm.toLinearMap = l := by
    ext x
    exact congrArg l (m.apply_symm_apply x)
  rwa [e] at k
end

-- RestrictColumns
/-! First reject individual labels, then bound every surviving column at once. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
variable {j : X →ₗ[F] M} {q : X → F}

variable {r : X → ℕ} (f : Setup a b c u v) (ind : IndependentPairs a b)
include f ind

theorem forbid (w : Cut r q) (L : ℤ) (bound : ∀ k, L ≤ walsh w.H k)
    (l : X →ₗ[F] F) (gap : 35*w.T - 34*L - walsh w.H l < w.cost) :
    ¬ Occurs b c u v r q l := by
  rintro ⟨k,inj,sub,rfl,e,i,rfl⟩
  have h := charge w f ind inj sub e L (fun _ => bound _) i
  omega

theorem restrict_columns (w : Cut r q) (L : ℤ)
    (bound : ∀ k, Occurs b c u v r q k → L ≤ walsh w.H k)
    (gap : 35*(w.T - L) < w.cost)
    (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (eq : r = ranks j) : q ≠ quadBit (c.comp j) := by
  subst r
  intro e
  have keep (i) : L ≤ walsh w.H (label (positions b u v) (c.comp j) i) :=
    bound _ ⟨j,inj,sub,rfl,congrFun e,i,rfl⟩
  have h := charge w f ind inj sub (congrFun e) L keep none
  have := keep none
  omega
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- BiasBudget
/-! An integer comparison for repeated frequencies, with the zero frequency separated. -/
section
variable {L : Type} {B : Finset L} {r Q : ℤ} {b m : L → ℤ}

structure Moments (B : Finset L) (r Q : ℤ) (b m : L → ℤ) : Prop where
  count : (B.card : ℤ) = Q - 1
  sum : ∑ i ∈ B, b i = -r
  energy : ∑ i ∈ B, b i*b i = Q*r - r*r
  ok : ∀ i ∈ B, 0 ≤ m i

def Limit (B : Finset L) (r n : ℤ) (b m : L → ℤ) : Prop :=
  (∑ i ∈ B, m i) ≤ n ∧ (∑ i ∈ B, m i*b i) ≤ (n-36)*r+28

theorem compare (facts : Moments B r Q b m) {n : ℤ} (budget : Limit B r n b m)
    (c u v w z : ℤ) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (bound : ∀ i ∈ B, u*b i - v*(m i*b i) + w - z*m i ≤ c*(b i*b i)) :
    u*(-r) - v*((n-36)*r+28) + (Q-1)*w - z*n ≤ c*(Q*r-r*r) := by
  have h := Finset.sum_le_sum bound
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,facts.energy,facts.sum,facts.count] at h
  exact le_trans (sub_le_sub (add_le_add
    (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left budget.2 hv)) le_rfl)
    (mul_le_mul_of_nonneg_left budget.1 hz)) h

theorem tangent (x a : ℤ) : 2*a*x-a*a ≤ x*x := by
  have t := sq_nonneg (x-a)
  rw [show (x-a)^2 = x*x - 2*a*x + a*a by ring] at t
  omega

theorem between (x a : ℤ) (gap : x ≤ a ∨ a+4 ≤ x) :
    (2*a+4)*x-a*(a+4) ≤ x*x := by
  have h : 0 ≤ (x-a)*(x-a-4) := by
    rcases gap with k|k
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    exact mul_nonneg (by omega) (by omega)
  rw [show (x-a)*(x-a-4) = x*x - (2*a+4)*x + a*(a+4) by ring] at h
  omega
end

-- FiveBias
/-! Two straight lines for each congruence class suffice in dimension five. -/
section
variable {L : Type} {B : Finset L} {r : ℤ} {b m : L → ℤ}

theorem four_zero (x k M : ℤ) (lo : 0 ≤ k) (hi : k ≤ M) (step : x % 4 = 0) :
    4*M*x-8*(k*x) ≤ M*(x*x) := by
  have u := mul_le_mul_of_nonneg_left (between x 0 (by omega)) (sub_nonneg.mpr hi)
  have v := mul_le_mul_of_nonneg_left (between x (-4) (by omega)) lo
  calc
    _ = (M-k)*((2*0+4)*x-0*(0+4))+k*((2*(-4)+4)*x-(-4)*(-4+4)) := by ring
    _ ≤ (M-k)*(x*x)+k*(x*x) := add_le_add u v
    _ = _ := by ring

theorem four_two (x k M : ℤ) (lo : 0 ≤ k) (hi : k ≤ M) (step : x % 4 = 2) :
    -8*(k*x)+4*M-16*k ≤ M*(x*x) := by
  have u := mul_le_mul_of_nonneg_left (between x (-2) (by omega)) (sub_nonneg.mpr hi)
  have v := mul_le_mul_of_nonneg_left (between x (-6) (by omega)) lo
  calc
    _ = (M-k)*((2*(-2)+4)*x-(-2)*(-2+4))+k*((2*(-6)+4)*x-(-6)*(-6+4)) := by ring
    _ ≤ (M-k)*(x*x)+k*(x*x) := add_le_add u v
    _ = _ := by ring

theorem fifth (facts : Moments B r 32 b m) {n M : ℤ}
    (budget : Limit B r n b m) (copies : ∀ i ∈ B, m i ≤ M)
    (step : ∀ i ∈ B, b i % 4 = r % 4) (even : r % 2 = 0) :
    (r % 4 = 0 ∧ 4*M*(-r)-8*((n-36)*r+28) ≤ M*(32*r-r*r)) ∨
    (r % 4 = 2 ∧ 0-8*((n-36)*r+28)+31*(4*M)-16*n ≤ M*(32*r-r*r)) := by
  rcases (show r % 4 = 0 ∨ r % 4 = 2 by omega) with z|z
  · refine Or.inl ⟨z,?_⟩
    have t := compare facts budget M (4*M) 8 0 0 (by decide) (by decide)
      (fun i h => by simpa using four_zero _ _ _ (facts.ok i h) (copies i h) ((step i h).trans z))
    simpa using t
  refine Or.inr ⟨z,?_⟩
  have t := compare facts budget M 0 8 (4*M) 16 (by decide) (by decide)
    (fun i h => by simpa using four_two _ _ _ (facts.ok i h) (copies i h) ((step i h).trans z))
  rw [zero_mul] at t
  exact t
end

-- LocalBias
/-! Local upper bounds on the number of invertibles from the two moments. -/
section
variable {L : Type} {B : Finset L} {r : ℤ} {b m : L → ℤ}

theorem five25 (facts : Moments B r 32 b m) (budget : Limit B r 25 b m)
    (copies : ∀ i ∈ B, m i ≤ 2)
    (step : ∀ i ∈ B, b i % 4 = r % 4) (even : r % 2 = 0) : r ≤ 6 := by
  have g := fifth facts budget copies step even
  have h := tangent r 8
  have k := tangent r 10
  omega

theorem six26 (facts : Moments B r 64 b m) (budget : Limit B r 26 b m)
    (copies : ∀ i ∈ B, m i ≤ 1) (even : r % 2 = 0) : r ≤ 12 := by
  have g := compare facts budget 1 4 12 (-4) 12 (by decide) (by decide) (by
    intro i h
    have z : m i = 0 ∨ m i = 1 := by have := facts.ok i h; have := copies i h; omega
    have y := tangent (b i) 2
    have x := tangent (b i) (-4)
    rcases z with k|k <;> rw [k] <;> omega)
  have h := tangent r 14
  omega

theorem six27 (facts : Moments B r 64 b m) (budget : Limit B r 27 b m)
    (copies : ∀ i ∈ B, m i ≤ 2)
    (twice : ∀ i ∈ B, m i = 2 → b i ≤ 12-r) : r ≤ 23 := by
  by_contra! high
  have g := compare facts budget 4 0 28 0 49 (by decide) (by decide) (by
    intro i h
    have a := facts.ok i h
    have z := copies i h
    have sq := sq_nonneg (b i)
    rw [pow_two] at sq
    have gap := sq_nonneg (2*b i+7)
    rw [show (2*b i+7)^2 = 4*(b i*b i)+28*b i+49 by ring] at gap
    rcases (show m i = 0 ∨ m i = 1 ∨ m i = 2 by omega) with k|k|k
    · rw [k]; omega
    · rw [k]; omega
    have := twice i h k
    have := tangent (b i) (-12)
    rw [k]; omega)
  have h := tangent r 24
  omega

theorem seven27 (facts : Moments B r 128 b m) (budget : Limit B r 27 b m)
    (copies : ∀ i ∈ B, m i ≤ 1) (step : ∀ i ∈ B, b i % 4 = 0) : r ≤ 31 := by
  have g := compare facts budget 1 4 24 0 100 (by decide) (by decide) (by
    intro i h
    have z : m i = 0 ∨ m i = 1 := by have := facts.ok i h; have := copies i h; omega
    have x := tangent (b i) (-10)
    have y := between (b i) 0 (by have := step i h; omega)
    rcases z with k|k <;> rw [k] <;> omega)
  have h := tangent r 32
  omega
end

-- BlockMoments
/-! The bias moment hypotheses follow from character cancellation in every dimension. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]
  [Fintype (X →ₗ[F] F)]

theorem character {Q : ℕ} (d : Fintype.card (X →ₗ[F] F) = Q) (x : X) :
    (∑ l : X →ₗ[F] F, sign (l x)) = if x = 0 then (Q : ℤ) else 0 := by
  by_cases h : x = 0
  · simp [h,sign,d]
  obtain ⟨f,e⟩ := Projective.exists_dual_eq_one F h
  have t := Equiv.sum_comp (Equiv.addLeft f) (fun l : X →ₗ[F] F => sign (l x))
  have flip (l : X →ₗ[F] F) : sign (Equiv.addLeft f l x) = - sign (l x) := by
    change sign (f x + l x) = _
    rw [e]
    exact (show ∀ a : F, sign (1+a) = - sign a by decide) _
  simp_rw [flip] at t
  rw [Finset.sum_neg_distrib] at t
  rw [ite_eq_right h]
  exact (show ∀ n : ℤ, -n = n → n = 0 from fun n hn => by omega) _ t

theorem first_moment {S : Finset X} (nz : 0 ∉ S) :
    ∑ l : X →ₗ[F] F, bias S l = 0 := by
  unfold bias
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  rw [character rfl,ite_eq_right (show x ≠ 0 by rintro rfl; exact nz hx)]

theorem second_moment {Q : ℕ} (d : Fintype.card (X →ₗ[F] F) = Q) (S : Finset X) :
    ∑ l : X →ₗ[F] F, bias S l * bias S l = (Q : ℤ) * S.card := by
  have pair (l : X →ₗ[F] F) (x y : X) : sign (l x) * sign (l y) = sign (l (x+y)) := by
    rw [map_add]
    exact (show ∀ a b : F, sign a * sign b = sign (a+b) by decide) _ _
  have row (x : X) (m : x ∈ S) :
      ∑ l : X →ₗ[F] F, ∑ y ∈ S, sign (l (x+y)) = (Q : ℤ) := by
    rw [Finset.sum_comm]
    simp_rw [character d,add_zero_iff]
    rw [Finset.sum_ite_eq _ x (fun _ => ((Q : ℤ):ℤ)),ite_eq_left m]
  unfold bias
  simp_rw [Finset.sum_mul_sum,pair]
  rw [Finset.sum_comm,Finset.sum_eq_card_nsmul row,nsmul_eq_mul,mul_comm]

theorem of_bias (S : Finset X) (nz : 0 ∉ S) (m : (X →ₗ[F] F) → ℤ)
    (good : ∀ i, 0 ≤ m i) {Q : ℕ} (d : Fintype.card (X →ₗ[F] F) = Q) :
    Moments (Finset.univ.erase 0) S.card Q (bias S) m := by
  have o : bias S 0 = S.card := by simp [bias,sign]
  have k := Finset.sum_erase_add _ (bias S) (Finset.mem_univ 0)
  have u := Finset.sum_erase_add _ (fun l => bias S l * bias S l) (Finset.mem_univ 0)
  rw [first_moment nz,o] at k
  rw [second_moment d S,o] at u
  refine ⟨?_,by omega,by omega,fun i _ => good _⟩
  have t := Finset.card_erase_add_one (Finset.mem_univ (0 : X →ₗ[F] F))
  rw [Finset.card_univ,d] at t
  omega
end

-- BiasColumns
/-! Pass from actual linear forms and a loss of fourteen to the normalized budget. -/
section
variable {L I : Type}

def mult (A : Finset I) (g : I → L) (l : L) : ℤ := ∑ i ∈ A, if g i = l then 1 else 0

theorem regroup (A : Finset I) (g : I → L) (B : Finset L)
    (into : ∀ i ∈ A, g i ∈ B) (b : L → ℤ) :
    ∑ l ∈ B, mult A g l * b l = ∑ i ∈ A, b (g i) := by
  simp only [mult,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i t => by simp [into i t]

theorem mult_total (A : Finset I) (g : I → L) (B : Finset L)
    (into : ∀ i ∈ A, g i ∈ B) : ∑ l ∈ B, mult A g l = (A.card : ℤ) := by
  simpa using regroup A g B into (fun _ => 1)

variable {X : Type} [AddCommGroup X] [Module F X]
    (S : Finset X) (A : Finset I) (g : I → (X →ₗ[F] F))

def hits (x : X) : ℤ := ∑ i ∈ A, (one (g i x) : ℤ)

theorem lower_to_limit {n : ℤ} (length : (A.card : ℤ) ≤ n)
    (B : Finset (X →ₗ[F] F)) (into : ∀ i ∈ A, g i ∈ B)
    (loss : 18*(S.card : ℤ)-14 ≤ ∑ x ∈ S, hits A g x) :
    Limit B S.card n (bias S) (mult A g) := by
  refine ⟨(mult_total A g B into).trans_le length,?_⟩
  rw [regroup A g B into]
  have e (t : F) : sign t = 1 - 2 * (one t : ℤ) :=
    (show ∀ t : F, sign t = 1 - 2 * (one t : ℤ) by decide) _
  unfold bias
  rw [Finset.sum_comm]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.mul_sum]
  have r := mul_le_mul_of_nonneg_left length (show 0 ≤ (S.card : ℤ) by omega)
  unfold hits at loss
  rw [sub_mul,mul_comm n]
  omega

variable [Fintype (X →ₗ[F] F)]

theorem reduced (nz : 0 ∉ S) (active : ∀ i ∈ A, g i ≠ 0)
    {n : ℤ} (length : (A.card : ℤ) ≤ n)
    (loss : 18*(S.card : ℤ)-14 ≤ ∑ x ∈ S, hits A g x)
    {Q : ℕ} (d : Fintype.card (X →ₗ[F] F) = Q) :
    Moments (Finset.univ.erase 0) S.card Q (bias S) (mult A g) ∧
    Limit (Finset.univ.erase 0) S.card n (bias S) (mult A g) := by
  refine ⟨of_bias S nz _ (fun i => ?_) d, lower_to_limit S A g length _ ?_ loss⟩
  · exact Finset.sum_nonneg (fun _ _ => by split <;> decide)
  exact fun i t => Finset.mem_erase.mpr ⟨active i t,Finset.mem_univ _⟩
end

-- PairTotals
/-! Pair the fourteen other directions and count incidences. Lengths and weights here are integers. -/
section
variable {D : Type} [AddCommGroup D] [Module F D] [Fintype D]

def dirs (D : Type) [AddCommGroup D] [Fintype D] : Finset D := Finset.univ.erase 0

omit [Module F D] in
theorem mem_dirs {x : D} : x ∈ dirs D ↔ x ≠ 0 := by simp [dirs]

/-- The largest weights required by the incidence argument. -/
structure Bounds (m c : D → ℤ) : Prop where
  size : Fintype.card D = 16
  pair : ∀ x ∈ dirs D, ∀ y ∈ dirs D, x ≠ y →
    15 ≤ m x + m y ∧ 30 ≤ m x + m y + m (x+y)
  four : ∀ x ∈ dirs D, ∀ y ∈ dirs D, ∀ u ∈ dirs D, ∀ v ∈ dirs D,
    x ≠ y → x ≠ u → x ≠ v → x+y = u+v → 38 ≤ m x+m y+m u+m v
  total : 168 ≤ ∑ x ∈ dirs D, m x
  limits : ∀ x ∈ dirs D, (8 ≤ m x → c x ≤ 12) ∧ (9 ≤ m x → c x ≤ 6) ∧
    (11 ≤ m x → c x ≤ 4) ∧ (12 ≤ m x → c x ≤ 3) ∧ (13 ≤ m x → c x ≤ 1)

variable {m c : D → ℤ} {a : D}

theorem flip_sum (f : D → ℤ) (_ha : a ∈ dirs D) :
    (∑ x ∈ (dirs D).erase a, f (a+x)) = ∑ x ∈ (dirs D).erase a, f x := by
  have t (x : D) (h : x ∈ (dirs D).erase a) : a+x ∈ (dirs D).erase a := by
    simp only [Finset.mem_erase,mem_dirs,Ne,add_eq_left,add_zero_iff] at *
    exact ⟨h.2,Ne.symm h.1⟩
  exact Finset.sum_bij (fun x _ => a+x) t
    (fun _ _ _ _ h => add_left_cancel h)
    (fun x h => ⟨a+x,t x h,by rw [← add_assoc,twice,zero_add]⟩) (fun _ _ => rfl)

theorem paired (f : D → ℤ) (ha : a ∈ dirs D) (size : Fintype.card D = 16) (b : ℤ)
    (row : ∀ x ∈ (dirs D).erase a, f x + f (a+x) ≤ b) :
    (∑ x ∈ dirs D, f x) ≤ f a + 7*b := by
  have card : ((dirs D).erase a).card = 14 := by
    rw [Finset.card_erase_of_mem ha,dirs,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,size]
  have t := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,flip_sum f ha,Finset.sum_const,card,nsmul_eq_mul] at t
  rw [← Finset.sum_erase_add _ _ ha]
  omega

theorem pair_data (h : Bounds m c) (ha : a ∈ dirs D) {x : D}
    (hx : x ∈ (dirs D).erase a) :
    x ∈ dirs D ∧ a+x ∈ dirs D ∧ 15 ≤ m a + m x ∧
    15 ≤ m a + m (a+x) ∧ 30 ≤ m a + m x + m (a+x) := by
  obtain ⟨e,u⟩ := Finset.mem_erase.mp hx
  have v : a+x ∈ dirs D := mem_dirs.mpr (fun y => e ((add_zero_iff _ _).mp y).symm)
  have w : a ≠ a+x := fun y => mem_dirs.mp u (add_left_cancel (y.symm.trans (add_zero a).symm))
  exact ⟨u,v,(h.pair _ ha _ u e.symm).1,(h.pair _ ha _ v w).1,(h.pair _ ha _ u e.symm).2⟩

theorem high_other (h : Bounds m c) (ha : a ∈ dirs D) (hi : m a ≤ 6) :
    (∑ x ∈ dirs D, c x) ≤ c a + (if m a ≤ 4 then 35 else 49) := by
  let b : ℤ := if m a ≤ 4 then 5 else 7
  have eq : 7*b = if m a ≤ 4 then 35 else 49 := by unfold b; split <;> decide
  rw [← eq]
  refine paired c ha h.size b ?_
  intro x hx
  obtain ⟨u,v,r,s,t⟩ := pair_data h ha hx
  have i := h.limits x u
  have j := h.limits _ v
  unfold b
  split <;> omega
end

-- PairCount
/-! An unordered pair of small directions has a large sum, which determines the pair. -/
section
variable {D : Type} [AddCommGroup D] [Module F D] [Fintype D]

variable {m c : D → ℤ}

def smalls (m : D → ℤ) := (dirs D).filter fun x => m x ≤ 8
def large (m : D → ℤ) := (dirs D).filter fun x => 13 ≤ m x

omit [Module F D] in
theorem unique_pair (h : Bounds m c) (x y u v : D)
    (a : x ∈ smalls m) (b : y ∈ smalls m) (s : u ∈ smalls m) (t : v ∈ smalls m)
    (e : x ≠ y) (sum : x+y = u+v) : x = u ∨ x = v := by
  obtain ⟨i,p⟩ := Finset.mem_filter.mp a
  obtain ⟨j,q⟩ := Finset.mem_filter.mp b
  obtain ⟨l,r⟩ := Finset.mem_filter.mp s
  obtain ⟨k,w⟩ := Finset.mem_filter.mp t
  by_contra! bad
  have := h.four _ i _ j _ l _ k e bad.1 bad.2 sum
  omega

theorem difference_large (h : Bounds m c) (x y : D)
    (a : x ∈ smalls m) (b : y ∈ smalls m) (e : x ≠ y) : x+y ∈ large m := by
  obtain ⟨i,p⟩ := Finset.mem_filter.mp a
  obtain ⟨j,q⟩ := Finset.mem_filter.mp b
  have := (h.pair x i y j e).2
  exact Finset.mem_filter.mpr ⟨mem_dirs.mpr (fun z => e ((add_zero_iff _ _).mp z)),by omega⟩

theorem count_pairs (h : Bounds m c) :
    ((smalls m).card : ℤ) * ((smalls m).card - (1 : ℤ)) ≤ 2 * (large m).card := by
  let S := smalls m
  let T := large m
  let hit (x z : D) : ℤ := if x+z ∈ S then 1 else 0
  have one (x) (a : x ∈ S) : (∑ z ∈ T, hit x z) = (S.card : ℤ)-1 := by
    have eq : T.filter (fun z => x+z ∈ S) = (S.erase x).image (fun y => x+y) := by
      ext z
      constructor
      · intro m'
        obtain ⟨t,q⟩ := Finset.mem_filter.mp m'
        have nz : z ≠ 0 := mem_dirs.mp (Finset.mem_filter.mp t).1
        have k : x+z ≠ x := fun e => nz (add_left_cancel (e.trans (add_zero x).symm))
        exact Finset.mem_image.mpr ⟨x+z,Finset.mem_erase.mpr ⟨k,q⟩,by rw [← add_assoc,twice,zero_add]⟩
      intro m'
      obtain ⟨y,q,rfl⟩ := Finset.mem_image.mp m'
      obtain ⟨k,t⟩ := Finset.mem_erase.mp q
      exact Finset.mem_filter.mpr ⟨difference_large h _ _ a t k.symm,by rw [← add_assoc,twice,zero_add]; exact t⟩
    unfold hit
    rw [Finset.sum_boole,eq,Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)]
    have := Finset.card_erase_add_one a
    omega
  have two (z) (b : z ∈ T) : (∑ x ∈ S, hit x z) ≤ 2 := by
    let P := S.filter fun x => x+z ∈ S
    unfold hit
    rw [Finset.sum_boole]
    change (P.card : ℤ) ≤ 2
    by_cases emp : P.Nonempty
    · obtain ⟨u,w⟩ := emp
      obtain ⟨i,j⟩ := Finset.mem_filter.mp w
      have nz : z ≠ 0 := mem_dirs.mp (Finset.mem_filter.mp b).1
      have sub : P ⊆ {u,u+z} := by
        intro x a
        obtain ⟨s,t⟩ := Finset.mem_filter.mp a
        have k : x ≠ x+z := fun e => nz (add_left_cancel (e.symm.trans (add_zero x).symm))
        have e : x+(x+z) = u+(u+z) := by rw [← add_assoc,twice,zero_add,← add_assoc,twice,zero_add]
        simpa only [Finset.mem_insert,Finset.mem_singleton] using unique_pair h _ _ _ _ s t i j k e
      have csub := Finset.card_le_card sub
      have := Finset.card_insert_le u ({u+z} : Finset D)
      rw [Finset.card_singleton] at this
      omega
    rw [Finset.not_nonempty_iff_eq_empty.mp emp]; simp
  have t := Finset.sum_le_sum two
  rw [Finset.sum_comm,Finset.sum_congr rfl one,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,mul_comm _ (2:ℤ)] at t
  exact t
end

-- PairRows
/-! Two bounds on the sum of the fifteen counts for minima of seven and eight. -/
section
variable {D : Type} [AddCommGroup D] [Module F D] [Fintype D]

variable {m c : D → ℤ} {a : D}

omit [Module F D] in
theorem sum_indicator (m : D → ℤ) :
    (∑ x ∈ dirs D, (if m x ≤ 8 then (1:ℤ) else 0)) = (smalls m).card := by
  rw [Finset.sum_boole]; rfl

omit [Module F D] in
theorem total_directions (sz : Fintype.card D = 16) : (dirs D).card = 15 := by
  rw [dirs,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,sz]

theorem by_pairs (h : Bounds m c) (ha : a ∈ dirs D)
    (min : ∀ x ∈ dirs D, m a ≤ m x) (z : m a = 7 ∨ m a = 8) :
    (∑ x ∈ dirs D, c x) ≤ c a + (if m a = 7 then 49 else 63) +
      (if m a = 7 then 6 else 4)*((smalls m).card - (1:ℤ)) := by
  let k : ℤ := if m a = 7 then 6 else 4
  let d : ℤ := if m a = 7 then 7 else 9
  let f x := c x - k*(if m x ≤ 8 then (1:ℤ) else 0)
  have eq : 7*d = (if m a = 7 then 49 else (63:ℤ)) := by unfold d; split <;> decide
  have s : (∑ x ∈ dirs D, f x) ≤ f a + 7*d := by
    refine paired f ha h.size d ?_
    intro x hx
    obtain ⟨u,v,r,w,t⟩ := pair_data h ha hx
    have i := h.limits x u
    have j := h.limits _ v
    have x₀ := min _ u
    have y₀ := min _ v
    unfold f k d
    split_ifs <;> omega
  unfold f at s
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,sum_indicator,eq,ite_eq_left (show m a ≤ 8 by omega),
    mul_one] at s
  change _ ≤ _ + _ + k*_
  rw [mul_sub,mul_one]
  omega

theorem by_size (h : Bounds m c) (ha : a ∈ dirs D)
    (min : ∀ x ∈ dirs D, m a ≤ m x) (z : m a = 7 ∨ m a = 8) :
    (∑ x ∈ dirs D, c x) ≤ 90 + (c a-12) + 6*((smalls m).card : ℤ) - 5*(large m).card := by
  let f (x : D) : ℤ := 6 + 6*(if m x ≤ 8 then (1:ℤ) else 0) -
    5*(if 13 ≤ m x then (1:ℤ) else 0)
  have e (x) (u : x ∈ (dirs D).erase a) : c x ≤ f x := by
    have t := pair_data h ha u
    have w := h.limits x t.1
    have y := min _ t.1
    unfold f
    split_ifs <;> omega
  have s := Finset.sum_le_sum e
  have t : f a = 12 := by unfold f; split_ifs <;> omega
  have r := Finset.sum_erase_add _ f ha
  have v := Finset.sum_erase_add _ c ha
  have j : (∑ x ∈ dirs D, f x) =
      90 + 6*((smalls m).card : ℤ) - 5*(large m).card := by
    unfold f
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      sum_indicator,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,total_directions h.size]
    rfl
  omega
end

-- PairSweep
/-! The incidence sum forces a large intersection on the least projected support. -/
section
variable {D : Type} [AddCommGroup D] [Module F D] [Fintype D]

variable {m c : D → ℤ} {a : D}

theorem many_small (h : Bounds m c) (ha : a ∈ dirs D)
    (min : ∀ x ∈ dirs D, m a ≤ m x) (z : m a = 7 ∨ m a = 8)
    (k : 5 ≤ (smalls m).card) (low : 90 ≤ ∑ x ∈ dirs D, c x) : 32 ≤ c a := by
  have size := by_size h ha min z
  have cnt := count_pairs h
  have t := tangent ((smalls m).card : ℤ) 5
  rw [mul_sub,mul_one] at cnt
  omega

theorem seven_eight (h : Bounds m c) (ha : a ∈ dirs D)
    (min : ∀ x ∈ dirs D, m a ≤ m x) (z : m a = 7 ∨ m a = 8)
    (low : 90 ≤ ∑ x ∈ dirs D, c x)
    (seven : m a = 7 → c a ≤ 22 ∨ (c a ≤ 24 ∧ 92 ≤ ∑ x ∈ dirs D, c x)) : False := by
  have sz := many_small h ha min z
  have b := by_pairs h ha min z
  have high := h.limits a ha
  split_ifs at b <;> omega

omit [Module F D] in
theorem above_eight (h : Bounds m c) (_ha : a ∈ dirs D)
    (min : ∀ x ∈ dirs D, m a ≤ m x) (z : 9 ≤ m a)
    (low : 90 ≤ ∑ x ∈ dirs D, c x) : False := by
  have cap (x) (hx : x ∈ dirs D) : c x ≤ 6 :=
    (h.limits _ hx).2.1 (z.trans (min _ hx))
  have eq := Finset.sum_le_sum cap
  rw [Finset.sum_const,nsmul_eq_mul,total_directions h.size] at eq
  have tight := (Finset.sum_eq_sum_iff_of_le cap).mp (show
    (∑ x ∈ dirs D, c x) = ∑ _x ∈ dirs D, (6:ℤ) by
    rw [Finset.sum_const,nsmul_eq_mul,total_directions h.size]; omega)
  have mx (x) (hx : x ∈ dirs D) : m x ≤ 10 := by
    have t := tight x hx
    have := h.limits x hx
    omega
  have w := Finset.sum_le_sum mx
  rw [Finset.sum_const,nsmul_eq_mul,total_directions h.size] at w
  have := h.total
  omega

theorem least_direction (h : Bounds m c) (ha : a ∈ dirs D)
    (min : ∀ x ∈ dirs D, m a ≤ m x)
    (low : 90 ≤ ∑ x ∈ dirs D, c x)
    (seven : m a = 7 → c a ≤ 22 ∨ (c a ≤ 24 ∧ 92 ≤ ∑ x ∈ dirs D, c x)) :
    m a ≤ 6 ∧ 41 ≤ c a ∧ (∑ x ∈ dirs D, c x) ≤ c a + 49 ∧
      (m a ≤ 4 → 55 ≤ c a) := by
  have high := above_eight h ha min
  have middle := seven_eight h ha min
  have small : m a ≤ 6 := by
    by_contra! lt
    by_cases t : 9 ≤ m a
    · exact high t low
    exact middle (by omega) low seven
  have t := high_other h ha small
  split at t <;> omega
end

-- SingleCase
/-! Constant and pairwise bounds for the exceptional points. -/
section
variable {L : Type} {B : Finset L} {f : L → ℤ}

theorem constant_bound (cap : (B.card : ℤ) ≤ 31) (hi : ∀ i ∈ B, f i ≤ 32) :
    (∑ i ∈ B, f i) < 18*56-14 := by
  have t := Finset.sum_le_sum hi
  rw [Finset.sum_const,nsmul_eq_mul] at t
  omega

theorem two_bound (cap : (B.card : ℤ) ≤ 31) (miss : L → ℤ)
    (few : ∑ i ∈ B, miss i ≤ 52)
    (hi : ∀ i ∈ B, 5*f i ≤ 240 + 8*miss i)
    (multiple : ∀ i ∈ B, 4 ∣ f i) :
    (∑ i ∈ B, f i) < 18*88-14 := by
  have t := Finset.sum_le_sum hi
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at t
  have d : 4 ∣ ∑ i ∈ B, f i := Finset.dvd_sum multiple
  omega
end

-- EquationSums
/-! Count common zeros on the invertible locus by averaging characters over the equations. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] (S : Finset X)
variable (K : Submodule F (X →ₗ[F] F)) [Fintype K]

def zeros := S.filter fun x => ∀ l : K, l.val x = 0

theorem common :
    (Fintype.card K : ℤ)*(zeros S K).card = ∑ l : K, bias S l.val := by
  have t (x : X) : ∑ l : K, sign (l.val x) =
      if ∀ l : K, l.val x = 0 then (Fintype.card K : ℤ) else 0 := by
    by_cases all : ∀ l : K, l.val x = 0
    · simp [all,sign]
    rw [ite_eq_right all]
    push Not at all
    obtain ⟨j,e⟩ := all
    have flip (l : K) : sign ((Equiv.addLeft j l).val x) = -sign (l.val x) := by
      change sign (j.val x + l.val x) = _
      rw [(binary_scalar _).resolve_left e]
      exact (show ∀ y : F, sign (1+y) = -sign y by decide) _
    have z := Equiv.sum_comp (Equiv.addLeft j) (fun l : K => sign (l.val x))
    simp_rw [flip, Finset.sum_neg_distrib] at z
    omega
  unfold bias
  rw [Finset.sum_comm]
  simp_rw [t]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rfl

theorem subspace_cap (size : S.card = 168)
    (hi : ∀ l : K, l ≠ 0 → bias S l.val ≤ 8) :
    (Fintype.card K : ℤ)*(zeros S K).card ≤ 168 + 8*((Fintype.card K : ℤ)-1) := by
  rw [common,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
  have t := Finset.sum_le_sum (s := Finset.univ.erase (0 : K))
    (fun i h => hi i (Finset.mem_erase.mp h).1)
  rw [Finset.sum_const,nsmul_eq_mul] at t
  have c := Finset.card_erase_add_one (Finset.mem_univ (0 : K))
  rw [Finset.card_univ] at c
  have z : bias S (0:K).val = 168 := by simp [bias,sign,size]
  rw [z]
  omega

theorem three_equations (size : S.card = 168)
    (hi : ∀ l : K, l ≠ 0 → bias S l.val ≤ 8)
    (dim : 8 ≤ Fintype.card K) : (zeros S K).card ≤ 28 := by
  have t := subspace_cap S K size hi
  by_contra! bad
  have u := mul_le_mul_of_nonneg_left (show (29:ℤ) ≤ (zeros S K).card by omega)
    (by omega : 0 ≤ (Fintype.card K : ℤ))
  omega

theorem two_equations {l j : X →ₗ[F] F}
    (size : S.card = 168) :
    let P := S.filter (fun x => l x = 0 ∧ j x = 0)
    4*(P.card : ℤ) = 168+bias S l+bias S j+bias S (l+j) := by
  intro P
  have t (x : X) (_ : x ∈ S) :
      4*(if l x = 0 ∧ j x = 0 then (1:ℤ) else 0) =
        1+sign (l x)+sign (j x)+sign ((l+j) x) := by
    rw [LinearMap.add_apply]
    exact (show ∀ a b : F, 4*(if a = 0 ∧ b = 0 then (1:ℤ) else 0) =
      1+sign a+sign b+sign (a+b) by decide) _ _
  have u := Finset.sum_congr rfl t
  rw [← Finset.mul_sum,Finset.sum_boole,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,size] at u
  exact u
end

end Audit43.Binary.Eight.Block
end
