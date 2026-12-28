import BinaryMM.C34Flags

/-!
# 35. Shortened codes and repeated messages
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.ThirtyFour
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Finset

-- RowsRotate
/-! Changing the ordered basis of the two-dimensional row space. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem cancel_l {X : Type} [AddCommGroup X] [Module F X] (a b : X) : a+(a+b) = b := by
  rw [← add_assoc,twice,zero_add]

theorem cancel_r {X : Type} [AddCommGroup X] [Module F X] (a b : X) : (a+b)+b = a := by
  rw [add_assoc,twice,add_zero]

theorem nzsum (d : x ≠ y) : x+y ≠ 0 := mt (Square.add_zero_iff x y).mp d

theorem left_sum (h : y ≠ 0) : x+y ≠ x :=
  fun eq => h (add_left_cancel (eq.trans (add_zero _).symm))

theorem right_sum (h : x ≠ 0) : x+y ≠ y :=
  fun eq => h (add_right_cancel (eq.trans (zero_add _).symm))

omit [Fintype I] in
theorem block_id (u v : Row I) (x y : V) :
    u (x+y) + (u+v) y = u x + v y := by
  rw [LinearMap.add_apply,map_add,add_assoc,cancel_l]

theorem used_add (u v : Row I) : used (u+v) ⊆ used u ∪ used v := by
  intro i hi
  obtain ⟨_,x,n⟩ := mem_filter.mp hi
  by_contra s
  rw [mem_union,not_or] at s
  have a : u x i = 0 := by
    by_contra bad
    exact s.1 (mem_filter.mpr ⟨mem_univ _,x,bad⟩)
  have b : v x i = 0 := by
    by_contra bad
    exact s.2 (mem_filter.mpr ⟨mem_univ _,x,bad⟩)
  exact n (by simp [a,b])

theorem Rows.swap (h : Rows T u v) : Rows T v u := by
  refine ⟨h.size,by rw [union_comm,h.cover],h.right,h.left,by rw [add_comm];exact h.third,
    fun x n => ?_,fun x y a b d => ?_,?_⟩
  · rw [add_comm v u,add_comm (mass (v x)) (mass (u x))]
    exact h.col _ n
  · rw [add_comm]
    exact h.low _ _ b a (Ne.symm d)
  intro x y a b d e
  rw [add_comm] at e
  rw [add_comm v u,add_comm (mass (v x)) (mass (u y)),add_comm x y]
  exact (h.split y x b a (Ne.symm d) e).imp_right Or.symm

theorem Rows.shift (h : Rows T u v) : Rows T u (u+v) := by
  refine ⟨h.size,?_,h.left,h.third,by rw [cancel_l];exact h.right,
    fun x n => ?_,fun x y a b d => ?_,?_⟩
  · rw [← h.cover]
    have e := used_add u (u+v)
    rw [cancel_l] at e
    exact Subset.antisymm
      (union_subset subset_union_left (used_add u v))
      (union_subset subset_union_left e)
  · rw [cancel_l,add_right_comm]
    exact h.col _ n
  · rw [← show u (x+y) + v y = u x + (u+v) y by rw [← block_id u v (x+y),cancel_r]]
    exact h.low (x+y) y (nzsum d) b (right_sum a)
  intro x y a b d e
  have t := h.split (x+y) y (nzsum d) b (right_sum a)
  rw [← block_id u v (x+y),cancel_r] at t
  rw [cancel_l]
  rcases t e with m|m|m
  · exact Or.inr (Or.inl m)
  · exact Or.inl m
  exact Or.inr (Or.inr ((add_comm _ _).trans m))

theorem mass_tri (p q : I → F) : mass (p+q) ≤ mass p + mass q := by
  have t : ∀ a b : F, bitN (a+b) ≤ bitN a + bitN b := by decide
  have h := sum_le_sum (s:=univ) (fun i _ => t (p i) (q i))
  rw [sum_add_distrib] at h
  exact h

theorem Rows.pair (h : Rows T u v) (a : x ≠ 0) (b : y ≠ 0) :
    16 ≤ mass (u x) + mass (v y) := by
  by_cases d : x = y
  · subst y
    have t := h.col _ a
    rw [LinearMap.add_apply] at t
    have q := mass_tri (u x) (v x)
    omega
  exact (h.low _ _ a b d).trans (mass_tri _ _)

theorem zero_mass : mass (0 : I → F) = 0 := by simp [mass,TwentyThree.one]

theorem bit_par (u : Row I) (x : V) :
    bitN (parity u x) = mass (u x) % 2 := by
  rw [← parity_cast,show ∀ t : F, bitN t = t.val by decide,ZMod.val_natCast]
end

-- RowCosets
/-! Coset masses and parities for the partition by a fixed row. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

def W (u v : Row I) (x y : V) := mass (u x + v y)
def total (u v : Row I) (y : V) := ∑ x, W u v x y
def odd (u v : Row I) (y : V) := ∑ x, W u v x y % 2

theorem W_zero (u v : Row I) (y : V) : W u v 0 y = mass (v y) := by simp [W]
theorem W_diag (u v : Row I) (y : V) : W u v y y = mass ((u+v) y) := rfl

theorem W_scale (u v : Row I) (x y : V) :
    W u v x y % 2 = bitN (parity u x + parity v y) := by
  have e : (mass (u x + v y) : F) = parity u x + parity v y := by
    simp [mass,bit_cast,parity,sum_add_distrib]
  rw [W,← e,show ∀ a : F, bitN a = a.val by decide,ZMod.val_natCast]

theorem odd_eq (u v : Row I) (y : V) :
    odd u v y = if parity u = 0 then 16 * bitN (parity v y) else 8 := by
  unfold odd
  simp_rw [W_scale]
  split
  · next e => simp [e]
  · next n => exact balance _ _ n

theorem affine (u v : Row I) (y : V) :
    total u v y = 8 * (used u).card + 16 * countOn (used v \ used u) (v y) := by
  let cost := fun i : I => ∑ x, bitN (u x i + v y i)
  have expr : total u v y = ∑ i, cost i := by
    unfold total W mass
    rw [sum_comm]
    rfl
  have sub : used u ∪ (used v \ used u) ⊆ univ := subset_univ _
  have a (i : I) (m : i ∈ used u) : cost i = 8 :=
    balance (atPos u i) _ ((use_iff _ _).mp m)
  have b (i : I) (m : i ∉ used u) : cost i = 16 * bitN (v y i) := by
    have z (x : V) : u x i = 0 := by
      by_contra j
      exact m (mem_filter.mpr ⟨mem_univ _,x,j⟩)
    simp [cost,z]
  rw [expr,← sum_subset sub (f:=cost) (by
    intro i _ m
    have n : i ∉ used u := fun a => m (mem_union_left _ a)
    have z : v y i = 0 := by
      by_contra nz
      exact m (mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,y,nz⟩,n⟩))
    simp [b i n,z,bitN,TwentyThree.one]),
    sum_union disjoint_sdiff_self_right,sum_congr rfl a,sum_const,smul_eq_mul,
    sum_congr rfl (fun i (m : i ∈ used v \ used u) => b i (mem_sdiff.mp m).2),
    ← mul_sum,mul_comm (used u).card]
  rfl

theorem row_total (u : Row I) : (∑ x, mass (u x)) = 8 * (used u).card := by
  simpa [total,W,countOn,bitN,TwentyThree.one] using affine u u 0

theorem inactive (h : Rows T u v) :
    (used u).card + (used v \ used u).card = 34 := by
  rw [← card_union_of_disjoint disjoint_sdiff_self_right,union_sdiff_self_eq_union,h.cover,h.size]

theorem Rows.total_sum (h : Rows T u v) :
    (∑ y ∈ pts V, total u v y) + 8 * (used u).card = 4352 := by
  have first := moment1 (sdiff_subset (s:=used v) (t:=used u))
  have eq := sum_off (total u v)
  simp only [affine,sum_add_distrib,sum_const,card_univ,sizeV,smul_eq_mul,
    ← mul_sum,first] at eq
  have zero : countOn (used v \ used u) (v 0) = 0 := by
    simp [countOn,bitN,TwentyThree.one]
  rw [zero] at eq
  have est := inactive h
  simp only [affine,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
  omega

theorem sum_odd (u v : Row I) :
    (∑ y ∈ pts V, odd u v y) + (if parity u = 0 then 0 else 8) =
    if parity u = 0 ∧ parity v = 0 then 0 else 128 := by
  have eq := sum_off (odd u v)
  by_cases a : parity u = 0
  · simp only [odd_eq,a,ite_true,map_zero,show bitN 0 = 0 by decide,mul_zero,add_zero,
      ← mul_sum,balance_code] at eq
    simp only [odd_eq,a,ite_true,add_zero,true_and,← mul_sum,eq]
    split <;> decide
  simp [odd_eq,a,count15]
end

-- RowFour
/-! A weight-four entry fixes every disjoint splitting of a sixteen. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

structure Four (T : Finset I) (u v : Row I) (z : V) : Prop extends Rows T u v where
  four : mass (u z) = 4

theorem Four.shift (h : Four T u v z) : Four T u (u+v) z := ⟨h.toRows.shift,h.four⟩

theorem Four.nz (h : Four T u v z) : z ≠ 0 := by
  rintro rfl
  have e := h.four
  rw [map_zero,zero_mass] at e
  contradiction

theorem Four.twelve (h : Four T u v z) (b : y ≠ 0) : 12 ≤ mass (v y) := by
  have := h.pair h.nz b
  have := h.four
  omega

theorem Four.nine (h : Four T u v z) (a : x ≠ 0) (d : x ≠ z) : 9 ≤ mass (u x) := by
  have h1 := h.left.plane x z a h.nz d
  have h2 := mass_tri (u x) (u z)
  rw [map_add] at h1
  have := h.four
  omega

theorem Four.high (h : Four T u v z) (a : x ≠ 0) (b : y ≠ 0) (d : x ≠ y)
    (e : x ≠ z) (f : x+y ≠ z) : 17 ≤ W u v x y := by
  have l := h.low x y a b d
  have i := h.nine a e
  have j := h.nine (nzsum d) f
  have k := h.twelve b
  have m := h.twelve (nzsum d)
  have p := h.shift.twelve b
  have q := h.shift.twelve a
  have no : mass (u x + v y) ≠ 16 := fun t => by
    rcases h.split _ _ a b d t with t|t|t <;> omega
  unfold W
  omega

theorem Four.edge (h : Four T u v z) (b : y ≠ 0) (d : y ≠ z)
    (low : W u v z y = 16) : mass (v y) = 12 := by
  have i := h.nine (nzsum (Ne.symm d)) (left_sum b)
  have k := h.twelve (nzsum (Ne.symm d))
  have p := h.shift.twelve b
  have q := h.shift.twelve h.nz
  have := h.four
  rcases h.split z y h.nz b (Ne.symm d) low with t|t|t <;> omega

def marked (u : Row I) (z : V) : Finset I := univ.filter (fun i => u z i = 1)
def hits (u : Row I) (z : V) (w : I → F) := countOn (marked u z) w

theorem Four.size_marked (h : Four T u v z) : (marked u z).card = 4 := by
  simpa only [marked,mass,TwentyThree.one,sum_boole,Nat.cast_id] using h.four

theorem marked_sub (u : Row I) (z : V) : marked u z ⊆ used u := by
  intro i mi
  exact mem_filter.mpr ⟨mem_univ _,z,by rw [(mem_filter.mp mi).2];decide⟩

theorem Four.max_hit (h : Four T u v z) (w : I → F) : hits u z w ≤ 4 :=
  (count_le _ w).trans h.size_marked.le

theorem Four.hits_total (h : Four T u v z) (w : I → F) :
    hits u z w + hits u z (u z + w) = 4 := by
  unfold hits countOn
  rw [← sum_add_distrib]
  have bit : ∀ x : F, bitN x + bitN (1+x) = 1 := by decide
  have per (i : I) (m : i ∈ marked u z) : bitN (w i) + bitN ((u z + w) i) = 1 := by
    rw [Pi.add_apply,(mem_filter.mp m).2,bit]
  rw [sum_congr rfl per,sum_const,h.size_marked]
  decide

theorem Four.cross (h : Four T u v z) (w : I → F) :
    mass (u z + w) + 2 * hits u z w = 4 + mass w := by
  conv => rhs; lhs; rw [← h.four]
  unfold hits countOn marked
  rw [sum_filter]
  have per : ∀ x y : F, bitN (x+y) + 2*(if x = 1 then bitN y else 0) =
      bitN x + bitN y := by decide
  have e := sum_congr (s₁:=univ) rfl fun i _ => per (u z i) (w i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at e
  exact e
end

-- RowDeviation
/-! The contribution of a four-point support to coset deviations. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

def dev (d : ℕ) := (d - 2) + (2 - d)
def discrepancy (u : Row I) (z : V) := ∑ x, dev (hits u z (u x))
def zeros (u : Row I) (z : V) := univ.filter fun x => hits u z (u x) = 0

theorem dev_flip {a b : ℕ} (h : a+b = 4) : dev a = dev b := by
  unfold dev;omega

theorem Four.reflection (h : Four T u v z) (x : V) :
    hits u z (u x) + hits u z (u (z+x)) = 4 := by rw [map_add,h.hits_total]

theorem Four.deviation (h : Four T u v z) (x : V) :
    16 + hits u z (u x) % 2 ≤ 2 * discrepancy u z := by
  let d := fun x => hits u z (u x)
  have first : (∑ x, d x) = 32 :=
    (moment1 (marked_sub u z)).trans (by rw [h.size_marked])
  have second : 80 ≤ ∑ x, d x*d x := by
    have e := moment2 (marked_sub u z)
    rw [h.size_marked] at e
    exact e
  have per (y : V) (_ : y ∈ univ) : d y*d y + 4 + d y%2 ≤ 4*d y + 2*dev (d y) := by
    have dd : d y ≤ 4 := h.max_hit (u y)
    interval_cases d y <;> decide
  have a := sum_le_sum per
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,sizeV,smul_eq_mul,sum_add_distrib,
    ← mul_sum,← mul_sum,first] at a
  have t := single_le_sum (f:=fun y => d y % 2) (fun y _ => Nat.zero_le _) (mem_univ x)
  change 16 + d x % 2 ≤ 2 * ∑ y, dev (d y)
  omega

theorem Four.zero_caps (h : Four T u v z) :
    (zeros u z).card ≤ 8 ∧ 4*(zeros u z).card ≤ discrepancy u z := by
  let b := fun x => if hits u z (u x) = 0 then 1 else (0:ℕ)
  have count : (∑ x, b x) = (zeros u z).card := by
    simp only [b,zeros,sum_boole,Nat.cast_id]
  have shift : (∑ x, b (z+x)) = (zeros u z).card :=
    (Equiv.sum_comp (Equiv.addLeft z) b).trans count
  have per (x : V) (_ : x ∈ univ) :
      b x + b (z+x) ≤ 1 ∧ 2 * (b x + b (z+x)) ≤ dev (hits u z (u x)) := by
    have e := h.reflection x
    unfold b dev
    split_ifs <;> omega
  have f := sum_le_sum (fun x m => (per x m).1)
  have g := sum_le_sum (fun x m => (per x m).2)
  rw [sum_add_distrib,count,shift,sum_const,card_univ,sizeV,smul_eq_mul] at f
  rw [← mul_sum,sum_add_distrib,count,shift] at g
  unfold discrepancy
  omega

theorem agree_hits (a : I → F) (d : hits u z a = 0) (b : I → F) :
    hits u z (b+a) = hits u z b := by
  have zero (i : I) (m : i ∈ marked u z) : a i = 0 := by
    have k := single_le_sum (s:=marked u z) (f:=fun j => bitN (a j))
      (fun j _ => Nat.zero_le _) m
    change bitN (a i) ≤ hits u z a at k
    rcases binary_scalar (a i) with h|h
    · exact h
    rw [h,show bitN 1 = 1 by decide] at k
    omega
  exact sum_congr rfl fun i m => by rw [Pi.add_apply,zero i m,add_zero]

theorem base_hit (u : Row I) (z : V) : hits u z 0 = 0 := by
  simp [hits,countOn,bitN,TwentyThree.one]

def harm (u v : Row I) (z y : V) := ∑ x, dev (hits u z (u x + v y))

theorem harm_eq (h : hits u z (v y) = 0 ∨ hits u z ((u+v) y) = 0) :
    harm u v z y = discrepancy u z := by
  rcases h with a|a
  · exact sum_congr rfl fun i _ => congrArg dev (agree_hits _ a _)
  have e := Equiv.sum_comp (Equiv.addRight y) (fun x => dev (hits u z (u x)))
  refine Eq.trans ?_ e
  refine sum_congr rfl fun i _ => ?_
  change dev (hits u z (u i + v y)) = dev (hits u z (u (i+y)))
  rw [← block_id,agree_hits _ a]
end

-- RowPairing
/-! Adding a four-point word pairs the entries in every coset. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

def paddedW (u v : Row I) (x y : V) := W u v x y + W u v x y % 2

def scorePair (u v : Row I) (z y x : V) := paddedW u v x y + paddedW u v (z+x) y

theorem score_total (u v : Row I) (z y : V) :
    (∑ x, scorePair u v z y x) = 2*(total u v y + odd u v y) := by
  have eq := Equiv.sum_comp (Equiv.addLeft z) (fun x => paddedW u v x y)
  change (∑ x, paddedW u v (z+x) y) = _ at eq
  unfold scorePair
  rw [sum_add_distrib,eq,← two_mul]
  simp only [paddedW,sum_add_distrib,total,odd]

theorem score_shift (u v : Row I) (z y x : V) :
    scorePair u (u+v) z y (x+y) = scorePair u v z y x := by
  simp only [scorePair,paddedW,W,← add_assoc z x y,block_id]

theorem score_flip (u v : Row I) (z y x : V) :
    scorePair u v z y (z+x) = scorePair u v z y x := by
  unfold scorePair
  rw [cancel_l,add_comm]

theorem Four.change (h : Four T u v z) (x y : V) :
    W u v (z+x) y + 2 * hits u z (u x + v y) = 4 + W u v x y := by
  unfold W
  rw [map_add,add_assoc,h.cross]

theorem Four.score_high (h : Four T u v z) (b : y ≠ 0) (a : x ≠ 0) (e : x ≠ z)
    (i : x ≠ y) (k : x ≠ z+y) :
    36 + 2 * dev (hits u z (u x + v y)) ≤ scorePair u v z y x := by
  have l := h.high a b i e (fun q => k (by rw [← q,cancel_r]))
  have r := h.high (nzsum (Ne.symm e)) b
    (fun q => k (by rw [← q,cancel_l])) (left_sum a)
    (fun q => i ((Square.add_zero_iff _ _).mp (add_left_cancel
      (show z+(x+y) = z+0 by rw [← add_assoc,q,add_zero]))))
  have j := h.change x y
  unfold scorePair paddedW dev
  omega

def refund (a p : ℕ) : ℕ :=
  if a = 0 then if p = 0 then 12 else 8 else if a = 1 then 4 else 0

private theorem edge_arith {w w' a : ℕ} (t : 12 ≤ w) (k : w' + 2*a = 4+w)
    (l : 16 ≤ w') (q : w' = 16 → w = 12) (max : a ≤ 4) :
    36 + 2 * dev a ≤ w+w%2+(w'+w'%2)+refund a (w%2) := by
  unfold dev refund
  split_ifs <;> omega

theorem Four.score_edge (h : Four T u v z) (b : y ≠ 0) (d : y ≠ z) :
    36 + 2 * dev (hits u z (v y)) ≤
    scorePair u v z y 0 + refund (hits u z (v y)) (mass (v y) % 2) := by
  unfold scorePair paddedW
  rw [W_zero,add_zero]
  exact edge_arith (h.twelve b) (h.cross _) (h.low _ _ h.nz b (Ne.symm d))
    (h.edge b d) (h.max_hit _)

theorem Four.at_column (h : Four T u v z) : 284 ≤ total u v z + odd u v z := by
  have raw : 32 ≤ scorePair u v z z 0 := by
    unfold scorePair paddedW
    rw [add_zero,W_zero,W_diag]
    have c := h.col _ h.nz
    have := h.four
    omega
  have per (x : V) (_ : x ∈ univ) : 36 ≤ scorePair u v z z x +
      (if x=0 then 4 else 0) + (if x=z then 4 else 0) := by
    by_cases a : x = 0
    · subst x;rw [ite_eq_left rfl];omega
    by_cases e : x = z
    · subst x
      have q : scorePair u v z z z = scorePair u v z z 0 := by
        simpa using score_flip u v z z 0
      rw [q,ite_eq_left rfl];omega
    have := h.score_high h.nz a e e (by rwa [twice])
    omega
  have k := sum_le_sum per
  rw [sum_const,card_univ,sizeV,smul_eq_mul,sum_add_distrib,sum_add_distrib,score_total,
    sum_ite_eq' univ 0,sum_ite_eq' univ z,ite_eq_left (mem_univ _),ite_eq_left (mem_univ _)] at k
  omega
end

-- RowRefund
/-! Account for the two exceptional pairs in an ordinary coset. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem Four.account (h : Four T u v z) (b : y ≠ 0) (d : y ≠ z) :
    288 + harm u v z y ≤ total u v y + odd u v y +
    refund (hits u z (v y)) (mass (v y)%2) +
    refund (hits u z ((u+v) y)) (mass ((u+v) y)%2) := by
  let a := refund (hits u z (v y)) (mass (v y)%2)
  let c := refund (hits u z ((u+v) y)) (mass ((u+v) y)%2)
  have tip (x : V) (e : x = 0 ∨ x = z) :
      36 + 2*dev (hits u z (u x + v y)) ≤ scorePair u v z y x + a := by
    rcases e with ex|ex <;> subst x
    · rw [map_zero,zero_add]
      exact h.score_edge b d
    have q : scorePair u v z y z = scorePair u v z y 0 := by
      simpa using score_flip u v z y 0
    rw [q,← dev_flip (h.hits_total _)]
    exact h.score_edge b d
  have other (x : V) (e : x = y ∨ x = z+y) :
      36 + 2*dev (hits u z (u x + v y)) ≤ scorePair u v z y x + c := by
    have m := h.shift.score_edge b d
    have q : scorePair u (u+v) z y 0 = scorePair u v z y y := by
      simpa only [twice] using score_shift u v z y y
    rw [q] at m
    rcases e with ex|ex <;> subst x
    · exact m
    rw [map_add,add_assoc,← dev_flip (h.hits_total _),score_flip]
    exact m
  have per (x : V) (_ : x ∈ univ) :
      36+2*dev (hits u z (u x + v y)) ≤ scorePair u v z y x +
        (if x=0 then a else 0) + (if x=z then a else 0) +
        (if x=y then c else 0) + (if x=z+y then c else 0) := by
    by_cases q : x = 0
    · have := tip _ (.inl q);rw [ite_eq_left q];omega
    by_cases r : x = z
    · have := tip _ (.inr r);rw [ite_eq_left r];omega
    by_cases s : x = y
    · have := other _ (.inl s);rw [ite_eq_left s];omega
    by_cases t : x = z+y
    · have := other _ (.inr t);rw [ite_eq_left t];omega
    have := h.score_high b q r s t
    omega
  have est := sum_le_sum per
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,sizeV,smul_eq_mul,score_total,
    sum_ite_eq',mem_univ,ite_true] at est
  change 288 + (∑ x,dev (hits u z (u x + v y))) ≤ total u v y + odd u v y + a + c
  omega

theorem Four.harm_caps (h : Four T u v z) (y : V) :
    let a := hits u z (v y)
    let c := hits u z ((u+v) y)
    let k := hits u z (u y)
    (a=1 → 1 ≤ harm u v z y) ∧
    (a=0 ∨ c=0 → 8 ≤ harm u v z y ∧ discrepancy u z = harm u v z y ∧
      (a=1 ∨ c=1 → 9 ≤ harm u v z y)) ∧
    (a=0 → c=k) ∧ (c=0 → a=k) := by
  have l (a : hits u z (v y) = 0) : hits u z ((u+v) y) = hits u z (u y) :=
    agree_hits _ a _
  have r (c : hits u z ((u+v) y) = 0) : hits u z (v y) = hits u z (u y) := by
    have e := agree_hits _ c (u y)
    rw [LinearMap.add_apply,cancel_l] at e
    exact e
  refine ⟨?_,?_,l,r⟩
  · intro a
    have e := single_le_sum (f:=fun x => dev (hits u z (u x + v y)))
      (fun x _ => Nat.zero_le _) (mem_univ 0)
    rw [map_zero,zero_add,a] at e
    exact e
  intro p
  rw [harm_eq p]
  have q := h.deviation y
  refine ⟨by omega,rfl,fun t => ?_⟩
  rcases p with p|p
  · have := l p
    omega
  have := r p
  omega
end

-- RowThreshold
/-! Three lower bounds for the coset sums in the presence of a four. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

private theorem min_cost (a b p q d t n : ℕ) (h : 288+t ≤ n+refund a p+refund b q)
    (s : a=1 → 1 ≤ t)
    (r : a=0 ∨ b=0 → 8 ≤ t ∧ d = t ∧ (a=1 ∨ b=1 → 9 ≤ t)) :
    272 ≤ n ∧ (0<a+b ∨ 8<d → 273 ≤ n) ∧ (0<a+b → 281 ≤ n) ∧
    (p=1 → q=1 → 280 ≤ n ∧ (0<a+b ∨ 8<d → 281 ≤ n)) := by
  by_cases m : a = 0 ∨ b = 0
  · obtain ⟨i,e,k⟩ := r m
    unfold refund at h
    split_ifs at h <;> omega
  unfold refund at h
  rw [ite_eq_right (not_or.mp m).1,ite_eq_right (not_or.mp m).2] at h
  split_ifs at h <;> omega

theorem odd_class (u v : Row I) (y : V) :
    (odd u v y = 0 ∨ odd u v y = 8) ∨
    (odd u v y = 16 ∧ mass (v y)%2=1 ∧ mass ((u+v) y)%2=1) := by
  rw [odd_eq]
  split
  · next e =>
    have t : mass ((u+v) y)%2 = mass (v y)%2 := by
      rw [← W_diag u v, W_scale,e,LinearMap.zero_apply,zero_add,bit_par]
    rw [bit_par,t]
    omega
  exact Or.inl (.inr rfl)

theorem Four.bounds (h : Four T u v z) (b : y ≠ 0) :
    264 ≤ total u v y ∧
    (0 < hits u z (u y) ∨ 8 < discrepancy u z → 265 ≤ total u v y) ∧
    (odd u v y ≤ 8 → 0 < hits u z (u y) → 273 ≤ total u v y) ∧
    (odd u v y = 0 → 8 < discrepancy u z → 273 ≤ total u v y) := by
  have o := odd_class u v y
  by_cases d : y = z
  · subst y;have := h.at_column;omega
  obtain ⟨a,c,l,_⟩ := h.harm_caps y
  have k := min_cost _ _ _ _ _ _ _ (h.account b d) a c
  omega

theorem zero_count (u : Row I) :
    8 ≤ (univ.filter fun y => parity u y = 0).card := by
  have m := balance_code (parity u)
  simp only [bitN,TwentyThree.one,sum_boole,Nat.cast_id] at m
  have r := card_filter_add_card_filter_not (s:=univ) (fun x => parity u x = 0)
  have eq : (univ.filter fun y => ¬parity u y = 0) = (univ.filter fun y => parity u y = 1) := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ z : F, z ≠ 0 ↔ z = 1 by decide) _
  rw [eq,card_univ,sizeV] at r
  split at m <;> omega

theorem Four.near (h : Four T u v z) :
    13 ≤ ((pts V).filter fun y => 265 ≤ total u v y).card := by
  by_cases c : 8 < discrepancy u z
  · have d := card_le_card (show pts V ⊆ (pts V).filter fun y => 265 ≤ total u v y from
      fun y m => mem_filter.mpr ⟨m,(h.bounds (mem_pts.mp m)).2.1 (Or.inr c)⟩)
    rw [count15] at d;omega
  have t : (pts V) \ zeros u z ⊆ (pts V).filter fun y => 265 ≤ total u v y := by
    intro y m
    obtain ⟨l,r⟩ := mem_sdiff.mp m
    have e : hits u z (u y) ≠ 0 := fun q => r (mem_filter.mpr ⟨mem_univ _,q⟩)
    exact mem_filter.mpr ⟨l,(h.bounds (mem_pts.mp l)).2.1 (.inl (Nat.pos_of_ne_zero e))⟩
  have k := card_le_card t
  have zc := h.zero_caps.2
  have lo := le_card_sdiff (t:=pts V) (s:=zeros u z)
  rw [count15] at lo
  omega

theorem pos_hit (m : x ∉ zeros u z) : x ≠ 0 ∧ 0 < hits u z (u x) := by
  have a : hits u z (u x) ≠ 0 := fun q => m (mem_filter.mpr ⟨mem_univ _,q⟩)
  refine ⟨?_,Nat.pos_of_ne_zero a⟩
  rintro rfl
  exact a (by rw [map_zero,base_hit])

theorem Four.far (h : Four T u v z) :
    6 ≤ ((pts V).filter fun y => 273 ≤ total u v y).card := by
  by_cases p : parity u = 0
  · let A := univ.filter fun y => parity v y = 0
    have d : 8 ≤ A.card := zero_count v
    have good (y) (n : y ≠ 0) (m : y ∈ A) (q : 0 < hits u z (u y) ∨ 8 < discrepancy u z) :
        y ∈ (pts V).filter fun y => 273 ≤ total u v y := by
      have t : odd u v y = 0 := by
        rw [odd_eq,ite_eq_left p,(mem_filter.mp m).2]
        decide
      refine mem_filter.mpr ⟨mem_pts.mpr n,?_⟩
      rcases q with q|q
      · exact (h.bounds n).2.2.1 (by omega) q
      exact (h.bounds n).2.2.2 t q
    by_cases r : 8 < discrepancy u z
    · have k := card_le_card (show A.erase 0 ⊆ (pts V).filter fun y => 273 ≤ total u v y from
        fun y m => good y (mem_erase.mp m).1 (mem_erase.mp m).2 (.inr r))
      have hz : (0:V) ∈ A := by simp [A]
      rw [card_erase_of_mem hz] at k
      omega
    have k := card_le_card (show A \ zeros u z ⊆ (pts V).filter fun y => 273 ≤ total u v y from
      fun y m => good y (pos_hit (mem_sdiff.mp m).2).1 (mem_sdiff.mp m).1
        (.inl (pos_hit (mem_sdiff.mp m).2).2))
    have := le_card_sdiff (t:=A) (s:=zeros u z)
    have := h.zero_caps.2
    omega
  have sub : univ \ zeros u z ⊆ (pts V).filter fun y => 273 ≤ total u v y := by
    intro y m
    obtain ⟨n,r⟩ := pos_hit (mem_sdiff.mp m).2
    exact mem_filter.mpr ⟨mem_pts.mpr n,(h.bounds n).2.2.1 (by rw [odd_eq,ite_eq_right p]) r⟩
  have k := card_le_card sub
  have c := h.zero_caps.1
  have lo := le_card_sdiff (t:=univ) (s:=zeros u z)
  rw [card_univ,sizeV] at lo
  omega
end

-- RowsNoFour
/-! Coset sums are congruent modulo sixteen. This rules out a four-point entry. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem Rows.not_four (r : Rows T u v) (z : V) : mass (u z) ≠ 4 := by
  intro e
  have h : Four T u v z := ⟨r,e⟩
  have b := r.left.full
  have s := r.total_sum
  by_cases d : (used u).card % 2 = 0
  · have per (y : V) (m : y ∈ pts V) :
        272 + 16 * (if 273 ≤ total u v y then 1 else 0) ≤ total u v y := by
      have q := (h.bounds (mem_pts.mp m)).1
      have a := affine u v y
      split <;> omega
    have t := sum_le_sum per
    rw [sum_add_distrib,sum_const,smul_eq_mul,count15,← mul_sum,sum_boole,Nat.cast_id] at t
    have := h.far
    omega
  have per (y : V) (m : y ∈ pts V) :
      264 + 16 * (if 265 ≤ total u v y then 1 else 0) ≤ total u v y := by
    have q := (h.bounds (mem_pts.mp m)).1
    have a := affine u v y
    split <;> omega
  have t := sum_le_sum per
  rw [sum_add_distrib,sum_const,smul_eq_mul,count15,← mul_sum,sum_boole,Nat.cast_id] at t
  have := h.near
  omega
end

end Audit43.Binary.Eight.Early.ThirtyFour
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance ShortFour FullThirtyThree ThirtyFour

-- BlockAxes
/-! Coordinates for the full block using any two different nonzero row directions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

def mix (p q : V) : (V × V) →ₗ[F] M := (ruling p).coprod (ruling q)

theorem mix_apply (p q x y : V) : mix p q (x,y) = ruling p x + ruling q y := rfl

theorem sum_rule (p q x : V) : ruling (p+q) x = ruling p x + ruling q x := by
  ext i j
  exact mul_add _ _ _

structure Axes (p q : V) : Prop where
  a : p ≠ 0
  b : q ≠ 0
  n : p ≠ q

namespace Axes
variable (r : Axes p q)
include r

theorem no_outer (nx : x ≠ 0) (ny : y ≠ 0) (d : x ≠ y)
    (v w : V) : mix p q (x,y) ≠ ruling v w := by
  intro eq
  rw [mix_apply] at eq
  apply r.n
  funext j
  have l := column_order nx ny r.b d eq j
  have t := column_order ny nx r.a (Ne.symm d) ((add_comm _ _).trans eq) j
  rcases binary_scalar (p j) with h|h
  · exact h.trans ((binary_scalar (q j)).resolve_right (fun z => zero_ne_one (h.symm.trans (t z)))).symm
  exact h.trans (l h).symm

theorem high (nx : x ≠ 0) (ny : y ≠ 0) (d : x ≠ y) : 2 ≤ rk (mix p q (x,y)) := by
  by_contra! sm
  have nz : mix p q (x,y) ≠ 0 := by simpa using r.no_outer nx ny d p 0
  have := positive nz
  obtain ⟨v,w,_,_,e⟩ := factor_one (show rk (mix p q (x,y)) = 1 by omega)
  exact r.no_outer nx ny d v w e

theorem inj : Function.Injective (mix p q) := by
  apply (injective_iff_map_eq_zero _).2
  rintro ⟨s,t⟩ e
  rw [mix_apply] at e
  by_cases m : s = 0
  · rw [m,map_zero,zero_add] at e
    exact Prod.ext m (Global.inj_rule r.b (e.trans (map_zero _).symm))
  by_cases n : t = 0
  · rw [n,map_zero,add_zero] at e
    exact Prod.ext (Global.inj_rule r.a (e.trans (map_zero _).symm)) n
  have ne : s ≠ t := by
    rintro rfl
    rw [← sum_rule] at e
    exact m (Global.inj_rule (ThirtyFour.nzsum r.n) (e.trans (map_zero _).symm))
  apply False.elim
  have h := r.no_outer m n ne p 0
  rw [mix_apply,e,map_zero] at h
  exact h rfl

end Axes
end

-- BlockRepresent
/-! Writing the eight-space as the direct sum of two rulings. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

theorem choose_axes (H : Space) (d : finrank F H = 8) (sm : width H ≤ 2) :
    ∃ p q : V, Axes p q ∧ (mix p q).range = H := by
  let U := Out (rev H)
  have w : width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have dim : finrank F U = 2 := by unfold U; rw [out_dim,height,rev_rev,w]
  have eq : rev H = intoP U := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro A hA
      have col (j : Fin 4) : (fun i => A i j) ∈ U := by
        have t : mv A (unit j) ∈ U := values (rev H) ⟨A,hA⟩ (unit j)
        simpa [Costing.entry] using t
      exact ⟨fun j => ⟨_,col j⟩,rfl⟩
    · rw [dim_rev,intoP_dim,d,dim]
  obtain ⟨p,mp,np⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=U) (by intro h; rw [h,finrank_bot] at dim; contradiction)
  have lt : Submodule.span F {p} < U := lt_of_le_of_ne
    ((Submodule.span_singleton_le_iff_mem _ _).mpr mp)
    (fun z => by rw [← z,finrank_span_singleton np] at dim; contradiction)
  obtain ⟨q,mq,nq⟩ := exists_mem_notMem_of_lt lt
  have r : Axes p q := ⟨np,fun h => nq (h.symm ▸ Submodule.zero_mem _),
    fun e => nq (e ▸ Submodule.subset_span (Set.mem_singleton p))⟩
  have half (t : V) (m : t ∈ U) (x : V) : ruling t x ∈ H := by
    have v : transpose4 (ruling t x) ∈ rev H := by
      rw [eq]
      refine ⟨fun j => ⟨x j • t,U.smul_mem _ m⟩,?_⟩
      rfl
    have y := rev_mem v
    rw [rev_rev] at y
    exact y
  refine ⟨p,q,r,Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨⟨x,y⟩,rfl⟩
    exact H.add_mem (half _ mp x) (half _ mq y)
  rw [LinearMap.finrank_range_of_inj r.inj,finrank_prod,vdim,d]

namespace Axes
variable (r : Axes p q)
include r

theorem low {s t : V} (h : rk (mix p q (s,t)) = 1) : s = 0 ∨ t = 0 ∨ s = t := by
  by_contra! bad
  have := r.high bad.1 bad.2.1 bad.2.2
  omega

omit r in
theorem rows (k : (mix p q).range = H) (x : V) :
    ruling p x ∈ H ∧ ruling q x ∈ H ∧ ruling (p+q) x ∈ H := by
  rw [← k]
  exact ⟨⟨(x,0),by rw [mix_apply,map_zero,add_zero]⟩,
    ⟨(0,x),by rw [mix_apply,map_zero,zero_add]⟩,⟨(x,x), (sum_rule _ _ _).symm⟩⟩

end Axes
end

-- BlockSplits
/-! The rank-one summands of a sixteen lie on two of the three rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

theorem row_mass (a : M →ₗ[F] (I → F)) (p q x y : V) :
    weight a (mix p q (x,y)) = mass (a (ruling p x) + a (ruling q y)) := by
  rw [mix_apply]
  have e : ∀ m : M, weight a m = mass (a m) := by
    intro m
    simp only [mass,TwentyThree.one,sum_boole,Nat.cast_id]; rfl
  rw [e,map_add]

omit [Fintype I] in
theorem add_rows (a : M →ₗ[F] (I → F)) (p q : V) :
    a.comp (ruling (p+q)) = a.comp (ruling p) + a.comp (ruling q) := by
  apply LinearMap.ext
  intro w
  simp [sum_rule]

omit [Fintype I] in
theorem Axes.point (eq : (mix p q).range = H) (x y : V) : mix p q (x,y) ∈ H := by
  rw [← eq]; exact ⟨_,rfl⟩

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem large (r : Axes p q) (eq : (mix p q).range = part a T)
    (nx : x ≠ 0) (ny : y ≠ 0) (d : x ≠ y) :
    16 ≤ mass (a (ruling p x) + a (ruling q y)) := by
  rw [← row_mass]
  exact (z.rank_test (Axes.point eq x y) (r.high nx ny d)).1

theorem split_rows (r : Axes p q) (eq : (mix p q).range = part a T) :
    ThirtyFour.Split (a.comp (ruling p)) (a.comp (ruling q)) := by
  intro x y nx ny d w
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← row_mass] at w
  obtain ⟨A,B,mA,mB,hA,hB,add,len⟩ := z.split (Axes.point eq x y) (r.high nx ny d) w
  rw [← eq] at mA mB
  obtain ⟨⟨s,t⟩,rfl⟩ := mA
  obtain ⟨⟨v,k⟩,rfl⟩ := mB
  have m : (s+v,t+k) = (x,y) := r.inj ((map_add (mix p q) (s,t) (v,k)).trans add)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj m
  rw [row_mass,row_mass] at len
  have l := r.low hA
  have j := r.low hB
  have x1 (a b : V) : a+(b+a) = b := by rw [add_comm b, cancel_l]
  have x2 (a b : V) : (a+b)+a = b := by rw [add_comm, cancel_l]
  rcases l with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;>
    simp only [LinearMap.add_apply,LinearMap.comp_apply,zero_add,add_zero,map_zero,
      cancel_l,cancel_r,x1,x2,ne_eq,not_true_eq_false] at nx ny d len ⊢ <;> omega

end EightCase
end

-- BlockPairs
/-! The sum of the three weights of a plane equals twice its support size. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

variable {A B : M}

def pairS (a : M →ₗ[F] (I → F)) (A B : M) := supp a A ∪ supp a B

abbrev pairH (A B : M) := lineOf A ⊔ lineOf B

theorem pair_active (a : M →ₗ[F] (I → F)) (A B : M) :
    IsSupport (a.domRestrict (pairH A B)) (pairS a A B) := by
  intro i
  constructor
  · intro m
    rcases mem_union.mp m with x|y
    · obtain ⟨t,h⟩ := (support a A i).mp x
      exact ⟨⟨t.val,(le_sup_left : lineOf A ≤ pairH A B) t.property⟩,h⟩
    obtain ⟨t,h⟩ := (support a B i).mp y
    exact ⟨⟨t.val,(le_sup_right : lineOf B ≤ pairH A B) t.property⟩,h⟩
  rintro ⟨⟨z,hz⟩,hi⟩
  obtain ⟨x,m,y,n,rfl⟩ := Submodule.mem_sup.mp hz
  by_contra bad
  rw [pairS,mem_union,not_or] at bad
  apply hi
  change a (x+y) i = 0
  rw [map_add,Pi.add_apply,fits a A _ m i bad.1,fits a B _ n i bad.2,zero_add]

omit [Fintype I] in
theorem pair_big (na : A ≠ 0) (nb : B ≠ 0) (d : A ≠ B) :
    2 ≤ finrank F (pairH A B) := by
  have lt : lineOf A < pairH A B := by
    refine lt_of_le_not_ge le_sup_left ?_
    intro h
    have mem := h ((le_sup_right : lineOf B ≤ pairH A B) (mem_line B))
    exact (on_line mem).elim nb d.symm
  have h := Submodule.finrank_lt_finrank_of_lt lt
  rw [show finrank F (lineOf A) = 1 from finrank_span_singleton na] at h
  exact h

theorem count_pair (a : M →ₗ[F] (I → F)) (A B : M) :
    mass (a A) + mass (a B) + mass (a (A+B)) = 2 * (pairS a A B).card := by
  have eq : pairS a A B = univ.filter (fun i => a A i = 1 ∨ a B i = 1) := by
    ext; simp [pairS,supp,ones]
  have bit : ∀ x y : F, TwentyThree.one x + TwentyThree.one y + TwentyThree.one (x+y) =
      2 * (if x = 1 ∨ y = 1 then 1 else 0) := by decide
  simp only [eq,map_add,mass,Pi.add_apply,← sum_add_distrib,bit,← mul_sum,sum_boole,Nat.cast_id]

theorem axis_height (nx : x ≠ 0) (p q : V) : height (pairH (ruling p x) (ruling q x)) ≤ 1 := by
  rw [← finrank_span_singleton (K:=F) nx]
  apply height_le
  intro v m t
  obtain ⟨A,hA,B,hB,rfl⟩ := Submodule.mem_sup.mp m
  have line {w : V} {X : M} (k : X ∈ lineOf (ruling w x)) :
      mv X t ∈ Submodule.span F {x} := by
    rcases on_line k with rfl|rfl
    · exact (show mv 0 t = 0 by ext; simp [mv]).symm ▸ Submodule.zero_mem _
    rw [mv_simple]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  rw [mv_sum]
  exact Submodule.add_mem _ (line hA) (line hB)
end

-- BlockRows
/-! Supports of a pair in one row and a pair in one column. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

theorem axis_pair (r : Axes p q) (nx : x ≠ 0) :
    2 ≤ finrank F (pairH (ruling p x) (ruling q x)) := by
  apply pair_big
  · exact fun y => nx (Global.inj_rule r.a (y.trans (map_zero _).symm))
  · exact fun y => nx (Global.inj_rule r.b (y.trans (map_zero _).symm))
  intro e
  exact nx (Global.inj_rule (ThirtyFour.nzsum r.n)
    ((sum_rule p q x).trans (((Square.add_zero_iff _ _).mpr e).trans (map_zero _).symm)))

theorem axis_fits (eq : (mix p q).range = part a T) (x : V) :
    pairS a (ruling p x) (ruling q x) ⊆ T := by
  obtain ⟨j,k,_⟩ := Axes.rows eq x
  exact union_subset (within j) (within k)

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem axis (r : Axes p q) (eq : (mix p q).range = part a T) (nx : x ≠ 0) :
    18 ≤ (pairS a (ruling p x) (ruling q x)).card ∧
    ((pairS a (ruling p x) (ruling q x)).card ≤ 19 →
      3 ≤ finrank F (away b (pairS a (ruling p x) (ruling q x)))) := by
  have d := axis_pair r nx
  have h := axis_height nx p q
  apply z.column (axis_fits eq x) (pair_active _ _ _) _ d h
  have le := in_short (H:=pairH (ruling p x) (ruling q x))
    (a:=a) (fun _ m => on_actual (pair_active a (ruling p x) (ruling q x)) ⟨_,m⟩)
  have v := width_mono le
  have := (rectangle _).trans (Nat.mul_le_mul_left _ h)
  unfold part
  omega

theorem row_bound (np : p ≠ 0) (f : ∀ x, ruling p x ∈ part a T) :
    RowBounds (a.comp (ruling p)) := by
  constructor
  · have full := (NextFull.full24 z.exact.cycle.cycle z.n p np).1
    refine full ⊤ (by rw [finrank_top,vdim]) _ ?_
    intro x i ni
    exact of_not_not fun h => ni (mem_filter.mpr ⟨mem_univ _,x.val,h⟩)
  intro x y nx ny ne
  have d := pair_big (A:=ruling p x) (B:=ruling p y)
    (fun h => nx (Global.inj_rule np (h.trans (map_zero _).symm)))
    (fun h => ny (Global.inj_rule np (h.trans (map_zero _).symm)))
    (fun h => ne (Global.inj_rule np h))
  have sub : pairS a (ruling p x) (ruling p y) ⊆ T :=
    union_subset (within (f x)) (within (f y))
  have lo := z.any_plane sub (fun _ m => on_actual (pair_active _ _ _) ⟨_,m⟩) d
  simp only [LinearMap.comp_apply,map_add (ruling p),count_pair]
  omega

end EightCase
end

-- BlockRealize
/-! All hypotheses for the row census follow from the actual two-slot geometry. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem frame (r : Axes p q) (eq : (mix p q).range = part a T)
    (act : IsSupport (a.domRestrict (part a T)) T) :
    Rows T (a.comp (ruling p)) (a.comp (ruling q)) := by
  have j := fun x => (Axes.rows eq x).1
  have k := fun x => (Axes.rows eq x).2.1
  have l := fun x => (Axes.rows eq x).2.2
  refine ⟨z.size,?_,z.row_bound r.a j,z.row_bound r.b k,?_,?_,
    fun _ _ nx ny d => z.large r eq nx ny d,z.split_rows r eq⟩
  · ext i
    constructor
    · intro m
      apply (act i).mpr
      rcases mem_union.mp m with y|y
      · obtain ⟨_,x,hx⟩ := mem_filter.mp y
        exact ⟨⟨_,j x⟩,hx⟩
      obtain ⟨_,x,hx⟩ := mem_filter.mp y
      exact ⟨⟨_,k x⟩,hx⟩
    intro m
    obtain ⟨w,hw⟩ := (act i).mp m
    have inc : w.val ∈ (mix p q).range := eq.ge w.property
    obtain ⟨⟨x,y⟩,hy⟩ := inc
    by_contra missing
    apply hw
    rw [mem_union,not_or] at missing
    have g : a (ruling p x) i = 0 :=
      of_not_not fun e => missing.1 (mem_filter.mpr ⟨mem_univ _,x,e⟩)
    have h : a (ruling q y) i = 0 :=
      of_not_not fun e => missing.2 (mem_filter.mpr ⟨mem_univ _,y,e⟩)
    change a w.val i = 0
    rw [← hy,mix_apply,map_add,Pi.add_apply,g,h,zero_add]
  · rw [← add_rows]
    exact z.row_bound (ThirtyFour.nzsum r.n) l
  intro x nx
  have lo := (z.axis r eq nx).1
  rw [← add_rows,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,sum_rule,count_pair]
  omega

end EightCase
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.ThirtyFour
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Finset

-- RowShorts
/-! The charged words and columns, independently of the choice of row basis. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

def shorts (u v : Row I) : Finset (V × V) :=
  (RowEnd.pairs V).filter fun p => W u v p.1 p.2 ≤ 17

def columns (u v : Row I) : Finset V :=
  (pts V).filter fun y => mass (u y) + mass (v y) + mass ((u+v) y) ≤ 38

def Charged (u v : Row I) := (shorts u v).card + (columns u v).card ≤ 63

def fiber (u v : Row I) (y : V) := ((pts V).erase y).filter fun x => W u v x y ≤ 17

theorem short_iff (u v : Row I) (x y : V) : (x,y) ∈ shorts u v ↔
    (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y) ∧ W u v x y ≤ 17 := by
  simp [shorts,RowEnd.pairs]

theorem column_iff (u v : Row I) (x : V) : x ∈ columns u v ↔
    x ≠ 0 ∧ mass (u x) + mass (v x) + mass ((u+v) x) ≤ 38 := by
  simp [columns]

theorem fiber_sum (u v : Row I) : (∑ y ∈ pts V, (fiber u v y).card) = (shorts u v).card := by
  let f := fun y : V => fun x : V => if (x,y) ∈ shorts u v then 1 else (0:ℕ)
  have eq : (∑ y, ∑ x, f y x) = (shorts u v).card := by
    rw [sum_comm]
    change (∑ x, ∑ y, (fun p : V × V => if p ∈ shorts u v then 1 else (0:ℕ)) (x,y)) = _
    rw [← Fintype.sum_prod_type (fun p : V × V => if p ∈ shorts u v then 1 else (0:ℕ)),sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
  have z : ∑ x, f 0 x = 0 := by simp [f,short_iff]
  have per (y : V) (b : y ∈ pts V) : (fiber u v y).card = ∑ x, f y x := by
    unfold f
    rw [sum_boole,Nat.cast_id]
    apply congrArg Finset.card
    ext x
    simp [fiber,short_iff,mem_pts.mp b,and_comm]
  rw [sum_congr rfl per,← eq,← sum_off (fun y => ∑ x, f y x),z,add_zero]

theorem swap_shorts (u v : Row I) : (shorts v u).card = (shorts u v).card := by
  apply card_bij' (fun p _ => (p.2,p.1)) (fun p _ => (p.2,p.1))
  · rintro ⟨x,y⟩ m
    rw [short_iff] at m ⊢
    refine ⟨⟨m.1.2.1,m.1.1,Ne.symm m.1.2.2⟩,?_⟩
    simpa only [W,add_comm] using m.2
  · exact fun _ _ => rfl
  · exact fun _ _ => rfl
  · rintro ⟨x,y⟩ m
    rw [short_iff] at m ⊢
    refine ⟨⟨m.1.2.1,m.1.1,Ne.symm m.1.2.2⟩,?_⟩
    simpa only [W,add_comm] using m.2

theorem shift_shorts (u v : Row I) : (shorts u (u+v)).card = (shorts u v).card := by
  apply card_bij' (fun p _ => (p.1+p.2,p.2)) (fun p _ => (p.1+p.2,p.2))
  · exact fun p _ => Prod.ext (cancel_r _ _) rfl
  · exact fun p _ => Prod.ext (cancel_r _ _) rfl
  · rintro ⟨x,y⟩ m
    rw [short_iff] at m ⊢
    refine ⟨⟨nzsum m.1.2.2,m.1.2.1,right_sum m.1.1⟩,?_⟩
    rw [W,← block_id u v (x+y),cancel_r]
    exact m.2
  · rintro ⟨x,y⟩ m
    rw [short_iff] at m ⊢
    refine ⟨⟨nzsum m.1.2.2,m.1.2.1,right_sum m.1.1⟩,?_⟩
    rw [W,block_id]
    exact m.2

theorem Charged.swap (m : Charged u v) : Charged v u := by
  have e : columns v u = columns u v := by
    ext x
    rw [column_iff,column_iff,add_comm v u,add_comm (mass (v x)) (mass (u x))]
  rwa [Charged,swap_shorts,e]

theorem Charged.shift (m : Charged u v) : Charged u (u+v) := by
  have e : columns u (u+v) = columns u v := by
    ext x
    rw [column_iff,column_iff,cancel_l,add_right_comm]
  rwa [Charged,shift_shorts,e]
end

-- RowMessages
/-! Abstract shortening data for the 63 nonzero messages. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type}

def cell (u v : Row I) (p : V × V) := u p.1 + v p.2

structure Incident (u v : Row I) (R : B → Finset I)
    (S : B → Submodule F (V × V)) : Prop where
  vanishes : ∀ b p, p ∈ S b ↔ onSet (R b) (cell u v p)
  cap : ∀ b, finrank F (S b) ≤ 3
  small : ∀ b, ∀ p ∈ shorts u v, p ∈ S b → (R b).card ≤ 20
  three : ∀ b, ∀ p ∈ shorts u v, p ∈ S b → (R b).card = 20 → 3 ≤ finrank F (S b)
  misses : ∀ p ∈ shorts u v, ∃ b, p ∈ S b
  misses_col : ∀ x ∈ columns u v, ∃ b, (x,0) ∈ S b ∧ (0,x) ∈ S b
  first : ∀ x, x ≠ 0 → 4 ≤ mass (u x)
  second : ∀ x, x ≠ 0 → 4 ≤ mass (v x)
  third : ∀ x, x ≠ 0 → 4 ≤ mass ((u+v) x)
end

end Audit43.Binary.Eight.Early.ThirtyFour
end

noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance ShortFour FullThirtyThree ThirtyFour

-- BlockIndex
/-! One index for each nonzero projected message, including all possible supports. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

abbrev DCode (b : M →ₗ[F] (I → F)) (P : Submodule F V) (T : Finset I) :=
  (project b (intoP P) T).range

abbrev Tickets (b : M →ₗ[F] (I → F)) (P : Submodule F V) (T : Finset I) :=
  ↥(pts (DCode b P T))

def touched (t : Tickets b P T) : Finset I :=
  (univ.filter fun i : T => t.val.val i ≠ 0).image Subtype.val

def reserve (t : Tickets b P T) : Finset I := (Tᶜ ∪ touched t)ᶜ

theorem reserve_sub (t : Tickets b P T) : reserve t ⊆ T :=
  (compl_subset_compl.mpr subset_union_left).trans_eq (compl_compl T)

theorem hit_eq (t : Tickets b P T) (y : intoP P)
    (eq : project b (intoP P) T y = t.val.val) (i : I) :
    i ∈ touched t ↔ i ∉ Tᶜ ∧ b y.val i ≠ 0 := by
  unfold touched
  rw [← eq]
  constructor
  · intro m
    obtain ⟨j,g,rfl⟩ := mem_image.mp m
    exact ⟨notMem_compl.mpr j.property,(mem_filter.mp g).2⟩
  rintro ⟨k,l⟩
  exact mem_image.mpr ⟨⟨i,notMem_compl.mp k⟩,mem_filter.mpr ⟨mem_univ _,l⟩,rfl⟩

theorem active_ticket (t : Tickets b P T) : Joint b P Tᶜ (touched t) ∧ (touched t).Nonempty := by
  obtain ⟨y,hy⟩ := t.val.property
  refine ⟨Joint.single y.property (hit_eq t y hy),?_⟩
  by_contra h
  apply mem_pts.mp t.property
  apply Subtype.ext
  rw [← hy]
  exact funext fun i => of_not_not fun n => h ⟨i.val,(hit_eq t y hy _).mpr
    ⟨notMem_compl.mpr i.property,n⟩⟩

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem exactly : Fintype.card (Tickets b P T) = 63 := by
  have d := z.whole.six
  unfold messages at d
  rw [compl_compl] at d
  have cnt := pts_count (X:=DCode b P T)
  change finrank F (DCode b P T) = 6 at d
  rw [d] at cnt
  unfold Tickets
  rw [Fintype.card_coe]
  omega

theorem ticket (st : S ⊆ T) (w : 2 ≤ width (part a S))
    (d : 3 ≤ finrank F (away b S)) : ∃ t : Tickets b P T, S ⊆ reserve t := by
  have i := z.confined st w
  have j := z.zero i
  obtain ⟨Y,m,n⟩ := exists_mem_notMem_of_lt
    (show away b S ⊓ away b T < away b S from lt_of_le_of_ne inf_le_left
      (by intro h; rw [h] at j; omega))
  let y : intoP P := ⟨Y,i m⟩
  let p : DCode b P T := ⟨project b (intoP P) T y,⟨y,rfl⟩⟩
  have np : p ≠ 0 := fun e => n ⟨m,LinearMap.mem_ker.mpr (congrArg Subtype.val e)⟩
  let t : Tickets b P T := ⟨p,mem_pts.mpr np⟩
  refine ⟨t,fun k mk => mem_compl.mpr ?_⟩
  intro a
  rcases mem_union.mp a with g|g
  · exact mem_compl.mp g (st mk)
  exact ((hit_eq t y rfl _).mp g).2 (away_iff.mp m _ mk)

end EightCase
end

-- BlockReserve
/-! A residual on twenty positions has exactly three dimensions in the full block. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

def keptPair (a : M →ₗ[F] (I → F)) (p q : V) (t : Tickets b P T) : Submodule F (V × V) :=
  (part a (reserve t)).comap (mix p q)

theorem kept_iff (t : Tickets b P T) (v : V × V) :
    v ∈ keptPair a p q t ↔ onSet (reserve t)
      (cell (a.comp (ruling p)) (a.comp (ruling q)) v) := by
  have e : cell (a.comp (ruling p)) (a.comp (ruling q)) v = a (mix p q v) :=
    (map_add a (ruling p v.1) (ruling q v.2)).symm
  rw [e]
  exact ⟨fun h => inside_fit a _ _ h,fun h => away_iff.mpr (fun i m => h i (mem_compl.mp m))⟩

theorem Axes.kept_dim (r : Axes p q) (eq : (mix p q).range = part a T) (t : Tickets b P T) :
    finrank F (keptPair a p q t) = finrank F (part a (reserve t)) := by
  have h := part_le a (reserve_sub t)
  have e : (keptPair a p q t).map (mix p q) = part a (reserve t) := by
    rw [keptPair,Submodule.map_comap_eq,eq,inf_eq_right.mpr h]
  have d := congrArg (fun s : Space => finrank F s) e
  change finrank F ((keptPair a p q t).map (mix p q)) = _ at d
  rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
    (show Function.Injective ((mix p q).domRestrict (keptPair a p q t)) from
      fun _ _ m => Subtype.ext (r.inj m))] at d
  exact d

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem bounds (t : Tickets b P T) :
    finrank F (part a (reserve t)) ≤ 3 ∧
    ((reserve t).card = 20 → 3 ≤ finrank F (part a (reserve t))) := by
  obtain ⟨j,ne⟩ := active_ticket t
  have bd := remaining21 z.exact z.n z.toReady.act z.hu z.whole j ne
  refine ⟨at_most_three z.exact z.n z.toReady.act z.hu z.whole (reserve_sub t) (bd.trans (by decide)),?_⟩
  intro sz
  have x := z.whole.full
  have y := z.whole.large
  unfold part at x y
  obtain ⟨_,hc,l,m⟩ := j.losses_of z.exact z.hu z.whole.kept z.whole.estimates.orthogonal z.whole.plane ne
  have upper := card_le_univ (Tᶜ ∪ touched t)
  rw [card_union_of_disjoint j.disjoint,card_compl] at upper
  have d := z.toReady.cycle.cycle.four (off_fit c (Tᶜ ∪ touched t)) (.inr hc)
  unfold part reserve
  rw [compl_compl]
  unfold reserve at sz
  have len : (touched t).card = 14 := by
    rw [card_compl,card_union_of_disjoint j.disjoint,card_compl] at sz
    have := card_le_univ T
    have := z.size
    omega
  have := z.size
  omega

end EightCase
end

-- BlockMiss
/-! Every short rank-two test and every short column requests a nonzero message. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

theorem widened (r : Axes p q) (nx : x ≠ 0) :
    2 ≤ width (part a (pairS a (ruling p x) (ruling q x))) := by
  have d := axis_pair r nx
  have h := axis_height nx p q
  have le := in_short (H:=pairH (ruling p x) (ruling q x))
    (a:=a) (fun _ m => on_actual (pair_active a (ruling p x) (ruling q x)) ⟨_,m⟩)
  have v := width_mono le
  have := (rectangle _).trans (Nat.mul_le_mul_left _ h)
  unfold part
  omega

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem at_least_four (np : p ≠ 0) (x : V) (nx : x ≠ 0) : 4 ≤ mass (a (ruling p x)) := by
  have m := positive (show ruling p x ≠ 0 from fun y =>
    nx (Global.inj_rule np (y.trans (map_zero _).symm)))
  have d := (test_budget z.exact.cycle (ruling p x)).1
  have e : weight a (ruling p x) = mass (a (ruling p x)) := by
    simp only [mass,TwentyThree.one,sum_boole,Nat.cast_id]; rfl
  omega

theorem short_miss (r : Axes p q) (eq : (mix p q).range = part a T)
    (h : (x,y) ∈ ThirtyFour.shorts (a.comp (ruling p)) (a.comp (ruling q))) :
    ∃ t : Tickets b P T, (x,y) ∈ keptPair a p q t := by
  obtain ⟨⟨nx,ny,d⟩,v⟩ := (ThirtyFour.short_iff _ _ _ _).mp h
  have big := r.high nx ny d
  have pt := Axes.point eq x y
  have sm : weight a (mix p q (x,y)) ≤ 17 := by rw [row_mass]; exact v
  have c := ((z.rank_test pt big).2 sm).1
  have w := width_mono (in_short (fits a (mix p q (x,y))))
  obtain ⟨t,st⟩ := z.ticket (within pt) (big.trans w) c.ge
  exact ⟨t,part_le a st (in_short (fits a _) (mem_line _))⟩

theorem col_miss (r : Axes p q) (eq : (mix p q).range = part a T)
    (h : x ∈ ThirtyFour.columns (a.comp (ruling p)) (a.comp (ruling q))) :
    ∃ t : Tickets b P T, (x,0) ∈ keptPair a p q t ∧ (0,x) ∈ keptPair a p q t := by
  obtain ⟨nx,l⟩ := (ThirtyFour.column_iff _ _ _).mp h
  rw [← add_rows,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,sum_rule,count_pair] at l
  have d := (z.axis r eq nx).2 (by omega)
  obtain ⟨t,st⟩ := z.ticket (axis_fits eq x) (widened r nx) d
  refine ⟨t,?_,?_⟩
  · change mix p q (x,0) ∈ part a (reserve t)
    rw [mix_apply,map_zero,add_zero]
    exact part_le a (subset_union_left.trans st) (in_short (fits a _) (mem_line _))
  change mix p q (0,x) ∈ part a (reserve t)
  rw [mix_apply,map_zero,zero_add]
  exact part_le a (subset_union_right.trans st) (in_short (fits a _) (mem_line _))

end EightCase
end

-- BlockIncident
/-! All incidence inequalities with the 63 messages follow from the multiplication formula. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

namespace EightCase
variable (z : EightCase a b c u P T)
include z

theorem incident (r : Axes p q) (eq : (mix p q).range = part a T) :
    Incident (a.comp (ruling p)) (a.comp (ruling q))
      (reserve (b:=b) (P:=P) (T:=T)) (keptPair a p q) := by
  refine ⟨fun t v => kept_iff t v,?_,?_,?_,?_,fun x h => z.col_miss r eq h,
    z.at_least_four r.a,z.at_least_four r.b,?_⟩
  · intro t
    rw [r.kept_dim eq]
    exact (z.bounds t).1
  · rintro t ⟨x,y⟩ h m
    obtain ⟨⟨nx,ny,nd⟩,_⟩ := (ThirtyFour.short_iff _ _ x y).mp h
    obtain ⟨j,ne⟩ := active_ticket t
    apply z.remains j ne
    have le : lineOf (mix p q (x,y)) ≤ part a (reserve t) :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr m
    exact (r.high nx ny nd).trans (width_mono le)
  · intro t _ _ _ n
    rw [r.kept_dim eq]
    exact (z.bounds t).2 n
  · rintro ⟨x,y⟩ h
    exact z.short_miss r eq h
  rw [← add_rows]
  exact z.at_least_four (ThirtyFour.nzsum r.n)

theorem data (act : IsSupport (a.domRestrict (part a T)) T) :
    ∃ (l m : Row I) (R : Tickets b P T → Finset I)
      (L : Tickets b P T → Submodule F (V × V)), Rows T l m ∧ Incident l m R L := by
  obtain ⟨p,q,r,eq⟩ := choose_axes _ z.whole.full (z.narrow (Subset.refl T))
  exact ⟨_,_,_,_,z.frame r eq act,z.incident r eq⟩

end EightCase
end

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.ThirtyFour
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Finset

-- RowCensus
/-! Two ways to charge each row coset. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem split_sum (f : V → ℕ) (n : y ≠ 0) :
    (∑ x ∈ (pts V).erase y, f x) + f y + f 0 = ∑ x, f x := by
  rw [sum_erase_add _ _ (mem_pts.mpr n),sum_off]

theorem Rows.local_sum (h : Rows T u v) (n : y ≠ 0) :
    252 + odd u v y + mass (v y) + mass ((u+v) y) ≤
    total u v y + 2*(fiber u v y).card + mass (v y)%2 + mass ((u+v) y)%2 := by
  have per (x) (m : x ∈ (pts V).erase y) :
      18 + W u v x y % 2 ≤ W u v x y + 2*(if W u v x y ≤ 17 then 1 else 0) := by
    obtain ⟨d,a⟩ := mem_erase.mp m
    have q : 16 ≤ W u v x y := h.low _ _ (mem_pts.mp a) n d
    split <;> omega
  have a := sum_le_sum per
  rw [sum_add_distrib,sum_const,card_erase_of_mem (mem_pts.mpr n),count15,smul_eq_mul,
    sum_add_distrib,← mul_sum,sum_boole,Nat.cast_id] at a
  have b := split_sum (fun x => W u v x y) n
  have c := split_sum (fun x => W u v x y % 2) n
  rw [W_diag,W_zero] at b c
  unfold odd total fiber
  omega

theorem Rows.frequency (h : Rows T u v) :
    3780 + (if parity u = 0 ∧ parity v = 0 then 0 else 128)
      + 8*((used u).card+(used v).card+(used (u+v)).card) ≤
    4352 + 2*(shorts u v).card +
      (if parity u = 0 then 0 else 8) + (if parity v = 0 then 0 else 8) +
      (if parity (u+v) = 0 then 0 else 8) := by
  have a := sum_le_sum (fun y m => h.local_sum (y:=y) (mem_pts.mp m))
  simp only [sum_add_distrib,sum_const,count15,smul_eq_mul,← mul_sum,fiber_sum] at a
  have w (t : Row I) : (∑ y ∈ pts V, mass (t y)) = 8*(used t).card := by
    have e := sum_off (fun y => mass (t y))
    rwa [map_zero,zero_mass,add_zero,row_total] at e
  have p (t : Row I) :
      (∑ y ∈ pts V, mass (t y)%2) = if parity t = 0 then 0 else 8 := by
    have e := sum_off (fun y => bitN (parity t y))
    rw [map_zero,show bitN 0 = 0 by decide,add_zero,balance_code] at e
    simpa only [bit_par] using e
  rw [w,w,p,p] at a
  have s := h.total_sum
  have t := sum_odd u v
  omega

theorem align (u v : Row I) (y : V) :
    mass (u y) + 2*countOn (used v \ used u) (v y) ≤ mass (v y) + mass ((u+v) y) := by
  have per (i) (_ : i ∈ univ) : bitN (u y i) +
      2*(if i ∈ used v \ used u then bitN (v y i) else 0) ≤
      bitN (v y i) + bitN ((u+v) y i) := by
    rw [LinearMap.add_apply,Pi.add_apply]
    split
    · next h =>
      have z : u y i = 0 := by
        by_contra bad
        exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,y,bad⟩)
      rw [z,zero_add,show bitN 0 = 0 by decide];omega
    rw [mul_zero,add_zero]
    exact (show ∀ a b : F, bitN a ≤ bitN b + bitN (a+b) by decide) _ _
  have a := sum_le_sum per
  rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter,sum_add_distrib] at a
  exact a

def localCost (u v : Row I) (y : V) := (fiber u v y).card + (if y ∈ columns u v then 1 else 0)

theorem charge_sum (u v : Row I) :
    (∑ y ∈ pts V, localCost u v y) = (shorts u v).card + (columns u v).card := by
  unfold localCost
  rw [sum_add_distrib,fiber_sum,sum_boole,Nat.cast_id,filter_mem_eq_inter,
    inter_eq_right.mpr (show columns u v ⊆ pts V from filter_subset _ _)]

theorem Rows.local_lower (h : Rows T u v) (b : y ≠ 0) :
    let t := (used v \ used u).card
    let d := countOn (used v \ used u) (v y)
    8*t ≤ 30 + 15*d ∧
    8*t ≤ 2 + 15*d + 2*(fiber u v y).card ∧
    (parity u ≠ 0 → 8*t + 6 ≤ 15*d + 2*localCost u v y) := by
  have d := align u v y
  have l := h.local_sum b
  have c := h.col y b
  have sz := inactive h
  have mx : (fiber u v y).card ≤ 14 := by
    have e := card_le_card (show fiber u v y ⊆ (pts V).erase y from filter_subset _ _)
    rwa [card_erase_of_mem (mem_pts.mpr b),count15] at e
  rw [affine] at l
  have p : mass (v y)%2 + mass ((u+v) y)%2 ≤ odd u v y := by
    have q := split_sum (fun x => W u v x y % 2) b
    rw [W_zero,W_diag] at q
    unfold odd;omega
  dsimp only
  refine ⟨by omega,by omega,fun f => ?_⟩
  rw [odd_eq,ite_eq_right f] at l
  unfold localCost
  split
  · omega
  next q =>
    have neg : ¬ mass (u y) + mass (v y) + mass ((u+v) y) ≤ 38 := fun e => q ((column_iff _ _ _).mpr ⟨b,e⟩)
    omega
end

-- RowsActive
/-! The inactive positions force large charges when a row is too short. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem off_moments (h : J ⊆ used u) :
    (∑ x ∈ pts V, countOn J (u x)) = 8*J.card ∧
    4*J.card*(J.card+1) ≤ ∑ x ∈ pts V, countOn J (u x)*countOn J (u x) := by
  have a := sum_off (fun x => countOn J (u x))
  have b := sum_off (fun x => countOn J (u x) * countOn J (u x))
  have e : countOn J (u 0) = 0 := by simp [countOn,bitN,TwentyThree.one]
  rw [e,add_zero] at a
  rw [e,mul_zero,add_zero] at b
  rw [a,b]
  exact ⟨moment1 h,moment2 h⟩

private theorem nine (d r : ℕ) (lo : 8*9 ≤ 30+15*d) (hi : d ≤ 9)
    (b : 8*9 ≤ 2+15*d+2*r) : d*d+45 ≤ r+14*d := by
  have : 3 ≤ d := by omega
  interval_cases d <;> omega

private theorem ten (d r : ℕ) (lo : 8*10 ≤ 30+15*d) (hi : d ≤ 10)
    (b : 8*10 ≤ 2+15*d+2*r) : 2*(d*d)+120 ≤ 5*r+32*d := by
  have : 4 ≤ d := by omega
  interval_cases d <;> omega

private theorem ten_odd (d r : ℕ) (lo : 8*10 ≤ 30+15*d) (hi : d ≤ 10)
    (b : 8*10+6 ≤ 15*d+2*r) : 13*(d*d)+780 ≤ 12*r+208*d := by
  have : 4 ≤ d := by omega
  interval_cases d <;> omega

theorem Rows.big_even (h : Rows T u v) (cap : (shorts u v).card ≤ 23) :
    26 ≤ (used u).card := by
  have size := inactive h
  have a := h.left.full
  let j := used v \ used u
  let d := fun y => countOn j (v y)
  obtain ⟨p,q⟩ := off_moments (show j ⊆ used v from sdiff_subset)
  by_contra! e
  have cases : j.card = 9 ∨ j.card = 10 := by unfold j;omega
  rcases cases with m|m
  · have per (y) (t : y ∈ pts V) :
        d y*d y+45 ≤ (fiber u v y).card+14*d y := by
      have k := h.local_lower (mem_pts.mp t)
      unfold j at m
      rw [m] at k
      exact nine _ _ k.1 ((count_le _ _).trans m.le) k.2.1
    have t := sum_le_sum per
    unfold d at t
    rw [sum_add_distrib,sum_const,count15,smul_eq_mul,sum_add_distrib,
      fiber_sum,← mul_sum,p,m] at t
    rw [m] at q
    omega
  have per (y) (t : y ∈ pts V) :
      2*(d y*d y)+120 ≤ 5*(fiber u v y).card+32*d y := by
    have k := h.local_lower (mem_pts.mp t)
    unfold j at m
    rw [m] at k
    exact ten _ _ k.1 ((count_le _ _).trans m.le) k.2.1
  have t := sum_le_sum per
  unfold d at t
  rw [sum_add_distrib,sum_const,count15,smul_eq_mul,sum_add_distrib,← mul_sum,
    ← mul_sum,fiber_sum,← mul_sum,p,m] at t
  rw [m] at q
  omega

theorem Rows.big_odd (h : Rows T u v) (charged : Charged u v) (p : parity u ≠ 0) :
    25 ≤ (used u).card := by
  have size := inactive h
  have a := h.left.full
  by_contra! e
  have m : (used v \ used u).card = 10 := by omega
  obtain ⟨r,s⟩ := off_moments (show used v \ used u ⊆ used v from sdiff_subset)
  let d := fun y => countOn (used v \ used u) (v y)
  have per (y) (t : y ∈ pts V) :
      13*(d y*d y)+780 ≤ 12*localCost u v y+208*d y := by
    have k := h.local_lower (mem_pts.mp t)
    rw [m] at k
    exact ten_odd _ _ k.1 ((count_le _ _).trans m.le) (k.2.2 p)
  have t := sum_le_sum per
  unfold d at t
  rw [sum_add_distrib,sum_const,count15,smul_eq_mul,sum_add_distrib,← mul_sum,
    ← mul_sum,charge_sum,← mul_sum,r,m] at t
  rw [m] at s
  unfold Charged at charged
  omega
end

-- RowsEven
/-! After charging, all three rows are even and at least twenty-four sixteens remain. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem Rows.net (h : Rows T u v) (m : Charged u v) :
    192 + (if parity u = 0 then 0 else 8) ≤ 8 * (used u).card := by
  split
  · have := h.left.full;omega
  next p => have := h.big_odd m p;omega

theorem Rows.even (h : Rows T u v) (m : Charged u v) : parity u = 0 ∧ parity v = 0 := by
  have a := h.net m
  have b := h.swap.net m.swap
  have c := h.shift.swap.net m.shift.swap
  have f := h.frequency
  by_contra n
  rw [ite_eq_right n] at f
  unfold Charged at m
  omega

theorem Rows.many (h : Rows T u v) (m : Charged u v) : 24 ≤ (shorts u v).card := by
  by_contra! n
  have a := h.big_even (by omega)
  have b := h.swap.big_even (by rw [swap_shorts];omega)
  have c := h.shift.swap.big_even (by rw [swap_shorts,shift_shorts];omega)
  have f := h.frequency
  rw [ite_eq_left (h.even m),ite_eq_left (h.even m).1,ite_eq_left (h.even m).2,
    ite_eq_left (h.shift.even m.shift).2] at f
  omega

theorem Rows.is16 (h : Rows T u v) (m : Charged u v) (t : (x,y) ∈ shorts u v) :
    W u v x y = 16 := by
  obtain ⟨⟨a,b,d⟩,s⟩ := (short_iff _ _ _ _).mp t
  have p := h.even m
  have o := W_scale u v x y
  rw [p.1,p.2,LinearMap.zero_apply,LinearMap.zero_apply,zero_add,show bitN 0 = 0 by decide] at o
  have f : 16 ≤ W u v x y := h.low _ _ a b d
  omega

theorem Rows.parity_left (h : Rows T u v) (m : Charged u v) (x : V) :
    mass (u x)%2 = 0 := by
  rw [← bit_par,(h.even m).1,LinearMap.zero_apply]
  decide
end

-- RowsSplits
/-! Cover the short words by disjoint splittings along the three possible pairs of rows. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

def joiners (u v : Row I) : Finset (V × V) :=
  (pts V ×ˢ pts V).filter fun p => mass (u p.1) + mass (v p.2) = 16

theorem join_iff (u v : Row I) (x y : V) :
    (x,y) ∈ joiners u v ↔ x ≠ 0 ∧ y ≠ 0 ∧ mass (u x) + mass (v y) = 16 := by
  simp [joiners,and_assoc]

theorem Rows.cover_shorts (h : Rows T u v) (m : Charged u v) :
    (shorts u v).card ≤ (joiners u v).card + (joiners u (u+v)).card + (joiners v (u+v)).card := by
  let A := joiners u v
  let B := (joiners u (u+v)).image (fun p => (p.1+p.2,p.2))
  let C := (joiners v (u+v)).image (fun p => (p.2,p.1+p.2))
  have t : shorts u v ⊆ A ∪ B ∪ C := by
    rintro ⟨x,y⟩ q
    obtain ⟨⟨a,b,d⟩,_⟩ := (short_iff _ _ _ _).mp q
    rcases h.split x y a b d (h.is16 m q) with r|r|r
    · exact mem_union_left _ (mem_union_left _ ((join_iff _ _ _ _).mpr ⟨a,b,r⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨(x+y,y),(join_iff _ _ _ _).mpr ⟨nzsum d,b,r⟩,Prod.ext (cancel_r _ _) rfl⟩))
    exact mem_union_right _ (mem_image.mpr ⟨(x+y,x),(join_iff _ _ _ _).mpr
      ⟨nzsum d,a,r⟩,Prod.ext rfl (show x+y+x = y by rw [add_right_comm,twice,zero_add])⟩)
  have b : B.card ≤ (joiners u (u+v)).card := card_image_le
  have c : C.card ≤ (joiners v (u+v)).card := card_image_le
  exact (card_le_card t).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add Nat.le.refl b)) c))

theorem Rows.join_count (h : Rows T u v) (m : Charged u v) :
    24 ≤ (joiners u v).card + (joiners u (u+v)).card + (joiners v (u+v)).card := by
  exact (h.many m).trans (h.cover_shorts m)

theorem Rows.no_overlap (h : Rows T u v) (q : (x,y) ∈ joiners u v) (i : I)
    (e : u x i ≠ 0) : v y i = 0 := by
  obtain ⟨a,b,m⟩ := (join_iff _ _ _ _).mp q
  have d : x ≠ y := by
    rintro rfl
    have p := h.col _ a
    rw [LinearMap.add_apply] at p
    have := mass_tri (u x) (v x)
    omega
  have c := h.low x y a b d
  have s := sum_congr (s₁:=univ) rfl fun j _ => bit_add (u x j) (v y j)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib] at s
  change mass (u x+v y) + 2*(∑ j, bitN (u x j*v y j)) = mass (u x)+mass (v y) at s
  have k := single_le_sum (f:=fun j => bitN (u x j*v y j))
    (fun j _ => Nat.zero_le _) (mem_univ i)
  by_contra r
  rw [(binary_scalar _).resolve_left e,(binary_scalar _).resolve_left r,
    one_mul,show bitN 1 = 1 by decide] at k
  omega

theorem zeros_on_live {i : I} (live : i ∈ used u) :
    (univ.filter fun y => u y i = 0).card = 8 := by
  have a := (balance_code (atPos u i)).trans (ite_eq_right ((use_iff _ _).mp live))
  change (∑ y, bitN (u y i)) = 8 at a
  simp only [bitN,TwentyThree.one,sum_boole,Nat.cast_id] at a
  have r := card_filter_add_card_filter_not (s:=univ) (fun x => u x i = 0)
  have eq : (univ.filter fun y => ¬u y i = 0) = (univ.filter fun y => u y i = 1) := by
    ext y
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ z : F, z ≠ 0 ↔ z = 1 by decide) _
  rw [eq,card_univ,sizeV,a] at r
  omega
end

-- RowsSmall
/-! No row contains an entry of weight below eight. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem Rows.join_focus (h : Rows T u v) (n : z ≠ 0) (s : mass (u z) ≤ 6)
    (e : (x,y) ∈ joiners u v) : x = z := by
  obtain ⟨a,b,f⟩ := (join_iff _ _ _ _).mp e
  have p := h.pair n b
  by_contra d
  have t := h.left.plane _ _ a n d
  rw [map_add] at t
  have := mass_tri (u x) (u z)
  omega

theorem Rows.join_few (h : Rows T u v) (n : z ≠ 0) (s : mass (u z) ≤ 6) :
    (joiners u v).card ≤ 15 ∧
    (9 ≤ (joiners u v).card → ∀ i, u z i ≠ 0 → i ∉ used v) := by
  let B := (pts V).filter fun y => (z,y) ∈ joiners u v
  have t : joiners u v ⊆ ({z} : Finset V) ×ˢ B := by
    rintro ⟨x,y⟩ e
    have p := h.join_focus n s e
    subst x
    exact mem_product.mpr ⟨mem_singleton_self _,mem_filter.mpr
      ⟨mem_pts.mpr ((join_iff _ _ _ _).mp e).2.1,e⟩⟩
  have a := card_le_card t
  rw [card_product,card_singleton,one_mul] at a
  have l : B.card ≤ 15 := (card_le_card (show B ⊆ pts V from filter_subset _ _)).trans count15.le
  refine ⟨a.trans l,?_⟩
  intro big i k live
  have b : B ⊆ univ.filter fun y => v y i = 0 := by
    intro y m
    exact mem_filter.mpr ⟨mem_univ _,h.no_overlap (mem_filter.mp m).2 _ k⟩
  have f := card_le_card b
  rw [zeros_on_live live] at f
  omega

theorem Rows.no_small (h : Rows T u v) (m : Charged u v) (n : z ≠ 0) :
    8 ≤ mass (u z) := by
  by_contra! bad
  have s : mass (u z) ≤ 6 := by have := h.parity_left m z;omega
  obtain ⟨a,e⟩ := h.join_few n s
  obtain ⟨b,f⟩ := h.shift.join_few n s
  have c : joiners v (u+v) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro ⟨x,y⟩ r
    obtain ⟨p,q,d⟩ := (join_iff _ _ _ _).mp r
    have := h.pair n p
    have := h.shift.pair n q
    omega
  have j := h.join_count m
  rw [c,card_empty] at j
  have zero : u z = 0 := by
    ext i
    by_contra d
    have p : v z i = 0 := by
      by_contra k
      exact e (by omega) i d (mem_filter.mpr ⟨mem_univ _,z,k⟩)
    exact f (by omega) i d (mem_filter.mpr ⟨mem_univ _,z,by simpa [p] using d⟩)
  have high (w : Row I) (hh : Rows T u w) : 30 ≤ (used w).card := by
    have per (x) (p : x ∈ pts V) : 16 ≤ mass (w x) := by
      have := hh.pair n (mem_pts.mp p)
      rwa [zero,zero_mass,zero_add] at this
    have l := sum_le_sum per
    have d := sum_off (fun x => mass (w x))
    rw [map_zero,zero_mass,add_zero,row_total] at d
    rw [sum_const,count15,smul_eq_mul,d] at l
    omega
  have H := high v h
  have K := high _ h.shift
  have L := h.left.full
  have cap := h.frequency
  rw [ite_eq_left (h.even m),ite_eq_left (h.even m).1,ite_eq_left (h.even m).2,
    ite_eq_left (h.shift.even m.shift).2] at cap
  have bigger := h.cover_shorts m
  rw [c,card_empty] at bigger
  omega
end

-- RowsEights
/-! The eight-point entries of one row form a sum-free set. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

def eights (u : Row I) : Finset V := (pts V).filter fun x => mass (u x) = 8
def occupied (u : Row I) : Finset I := univ.filter fun i => ∃ x ∈ eights u, u x i ≠ 0

theorem eights_iff (u : Row I) (x : V) : x ∈ eights u ↔ x ≠ 0 ∧ mass (u x) = 8 := by
  simp [eights]

theorem occ_iff (u : Row I) (i : I) :
    i ∈ occupied u ↔ ∃ x ∈ eights u, u x i ≠ 0 := by simp [occupied]

theorem occ_sub (u : Row I) : occupied u ⊆ used u := by
  intro i m
  obtain ⟨x,_,h⟩ := (occ_iff _ _).mp m
  exact mem_filter.mpr ⟨mem_univ _,x,h⟩

theorem Rows.cross_occ (h : Rows T u v) : Disjoint (occupied u) (occupied v) := by
  rw [disjoint_left]
  intro i mi ni
  obtain ⟨x,a,b⟩ := (occ_iff _ _).mp mi
  obtain ⟨y,c,d⟩ := (occ_iff _ _).mp ni
  obtain ⟨nx,e⟩ := (eights_iff _ _).mp a
  obtain ⟨ny,f⟩ := (eights_iff _ _).mp c
  exact d (h.no_overlap ((join_iff _ _ _ _).mpr ⟨nx,ny,by omega⟩) _ b)

theorem Rows.occ_sum (h : Rows T u v) :
    (occupied u).card + (occupied v).card + (occupied (u+v)).card ≤ 34 := by
  have r := h.swap.shift.cross_occ
  rw [add_comm v u] at r
  rw [← card_union_of_disjoint h.cross_occ,
    ← card_union_of_disjoint (disjoint_union_left.mpr ⟨h.shift.cross_occ,r⟩)]
  have t : occupied u ∪ occupied v ∪ occupied (u+v) ⊆ used u ∪ used v :=
    union_subset (union_subset_union (occ_sub _) (occ_sub _))
      ((occ_sub _).trans (used_add _ _))
  exact (card_le_card t).trans ((congrArg Finset.card h.cover).trans h.size).le

theorem Rows.available (h : Rows T u v) (m : Charged u v) :
    (joiners u v).card ≤ (eights u).card*(eights v).card := by
  rw [← card_product]
  apply card_le_card
  rintro ⟨x,y⟩ t
  obtain ⟨a,b,c⟩ := (join_iff _ _ _ _).mp t
  have := h.no_small m a
  have := h.swap.no_small m.swap b
  exact mem_product.mpr ⟨(eights_iff u x).mpr ⟨a,by omega⟩,
    (eights_iff v y).mpr ⟨b,by omega⟩⟩

theorem RowBounds.diff (h : RowBounds u) (a : x ∈ eights u) (b : y ∈ eights u)
    (d : x ≠ y) : 10 ≤ mass (u (x+y)) := by
  obtain ⟨nx,e⟩ := (eights_iff _ _).mp a
  obtain ⟨ny,f⟩ := (eights_iff _ _).mp b
  have := h.plane x y nx ny d
  omega

theorem RowBounds.packing (h : RowBounds u) (a : z ∈ eights u) :
    ∃ D : Finset V, D.card = 2*(eights u).card ∧
      ∀ i ∉ occupied u, ∀ x ∈ D, u x i = 0 := by
  let E := (eights u).image (fun x => x+z)
  have d : Disjoint (eights u) E := by
    rw [disjoint_left]
    intro x m n
    obtain ⟨y,b,rfl⟩ := mem_image.mp n
    obtain ⟨l,f⟩ := (eights_iff _ _).mp m
    have := h.diff b a (mt (Square.add_zero_iff _ _).mpr l)
    omega
  have j : E.card = (eights u).card :=
    card_image_of_injective _ (fun _ _ eq => add_right_cancel eq)
  refine ⟨eights u ∪ E,by rw [card_union_of_disjoint d,j,two_mul],?_⟩
  intro i k x m
  have zero (y : V) (n : y ∈ eights u) : u y i = 0 := by
    by_contra q
    exact k ((occ_iff _ _).mpr ⟨y,n,q⟩)
  rcases mem_union.mp m with n|n
  · exact zero x n
  obtain ⟨y,b,rfl⟩ := mem_image.mp n
  rw [map_add,Pi.add_apply,zero _ a,zero _ b,add_zero]

theorem RowBounds.cap (h : RowBounds u) :
    (eights u).card ≤ 8 ∧ (5 ≤ (eights u).card → 24 ≤ (occupied u).card) := by
  by_cases s : (eights u).Nonempty
  · obtain ⟨z,a⟩ := s
    obtain ⟨D,d,l⟩ := h.packing a
    have mx := card_le_univ D
    rw [sizeV] at mx
    refine ⟨by omega,fun q => h.full.trans (card_le_card ?_)⟩
    intro i m
    by_contra k
    have e := card_le_card (show D ⊆ univ.filter fun x => u x i = 0 from fun x n =>
      mem_filter.mpr ⟨mem_univ _,l i k x n⟩)
    rw [zeros_on_live m] at e
    omega
  rw [not_nonempty_iff_eq_empty.mp s,card_empty]
  omega
end

-- RowsOccupied
/-! Three eight-point entries have pairwise distances at least ten and hence occupy at least fifteen positions. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

theorem mass_on {w : I → F} (h : onSet J w) : mass w = countOn J w := by
  symm
  apply sum_subset (subset_univ _)
  intro i _ n
  rw [h i n]
  decide

theorem occ_fit (a : x ∈ eights u) : onSet (occupied u) (u x) := by
  intro i m
  by_contra e
  exact m ((occ_iff _ _).mpr ⟨x,a,e⟩)

theorem occ_one (h : 1 ≤ (eights u).card) : 8 ≤ (occupied u).card := by
  obtain ⟨x,m⟩ := card_pos.mp h
  have p := ((eights_iff _ _).mp m).2
  rw [mass_on (occ_fit m)] at p
  exact p.ge.trans (count_le _ _)

theorem RowBounds.occ_three (h : RowBounds u) (b : 3 ≤ (eights u).card) :
    15 ≤ (occupied u).card := by
  obtain ⟨x,a⟩ := card_pos.mp (show 0 < (eights u).card by omega)
  have p : 2 ≤ ((eights u).erase x).card := by rw [card_erase_of_mem a];omega
  obtain ⟨y,d⟩ := card_pos.mp (show 0 < ((eights u).erase x).card by omega)
  have q : 0 < (((eights u).erase x).erase y).card := by rw [card_erase_of_mem d];omega
  obtain ⟨z,e⟩ := card_pos.mp q
  obtain ⟨zy,g⟩ := mem_erase.mp e
  obtain ⟨zx,c⟩ := mem_erase.mp g
  obtain ⟨yx,f⟩ := mem_erase.mp d
  have lower {j k : V} (m : j ∈ eights u) (n : k ∈ eights u) (s : j ≠ k) :
      10 ≤ countOn (occupied u) (u j + u k) := by
    have l := h.diff m n s
    rw [map_add,mass_on (J:=occupied u) (by
      intro i t
      rw [Pi.add_apply,occ_fit m i t,occ_fit n i t,add_zero])] at l
    exact l
  have uv := lower c f zy
  have uw := lower c a zx
  have vw := lower f a yx
  have per : ∀ r s t : F, bitN (r+s) + bitN (r+t) + bitN (s+t) ≤ 2 := by decide
  have l := sum_le_sum (s:=occupied u)
    (fun i _ => per (u z i) (u y i) (u x i))
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at l
  change countOn (occupied u) (u z+u y) + countOn (occupied u) (u z+u x) +
    countOn (occupied u) (u y+u x) ≤ (occupied u).card * 2 at l
  omega

def coverage (a : ℕ) := if 5 ≤ a then 24 else if 3 ≤ a then 15 else if 1 ≤ a then 8 else 0

theorem RowBounds.occ_cost (h : RowBounds u) : coverage (eights u).card ≤ (occupied u).card := by
  unfold coverage
  split
  · next m => exact h.cap.2 m
  split
  · next m => exact h.occ_three m
  split
  · next m => exact occ_one m
  exact Nat.zero_le _

private theorem ceilings (a b c : ℕ) (x : a ≤ 8) (y : b ≤ 8) (z : c ≤ 8)
    (low : coverage a + coverage b + coverage c ≤ 34) :
    a*b + a*c + b*c ≤ 20 := by
  have f : ∀ i j k : Fin 9, coverage i.val + coverage j.val + coverage k.val ≤ 34 →
      i.val*j.val + i.val*k.val + j.val*k.val ≤ 20 := by decide +kernel
  exact f ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ low

theorem Rows.impossible (h : Rows T u v) (m : Charged u v) : False := by
  have a := h.left
  have b := h.right
  have c := h.third
  have lim := ceilings _ _ _ a.cap.1 b.cap.1 c.cap.1
    ((Nat.add_le_add (Nat.add_le_add a.occ_cost b.occ_cost) c.occ_cost).trans h.occ_sum)
  have j := h.join_count m
  have e := h.available m
  have f := h.shift.available m.shift
  have g := h.swap.shift.available m.swap.shift
  rw [add_comm v u] at g
  omega
end

-- RowCell
/-! Mass bounds in the shortening associated with one message. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

def wtC (u v : Row I) (p : V × V) := mass (cell u v p)

def mixed (p : V × V) := p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2

omit [Fintype I] in
theorem cell_add (u v : Row I) (p q : V × V) :
    cell u v (p+q) = cell u v p + cell u v q := by
  simp only [cell,Prod.fst_add,Prod.snd_add,map_add]
  ac_rfl

theorem wt_tri (u v : Row I) (p q : V × V) : wtC u v (p+q) ≤ wtC u v p + wtC u v q := by
  unfold wtC
  rw [cell_add]
  exact mass_tri _ _

theorem short_test (m : p ∈ shorts u v) : mixed p ∧ wtC u v p ≤ 17 :=
  (short_iff u v p.1 p.2).mp m

theorem Rows.heavy (h : Rows T u v) (m : mixed p) : 16 ≤ wtC u v p :=
  h.low _ _ m.1 m.2.1 m.2.2

theorem axes (m : ¬ mixed p) :
    (∃ x, p = (x,0)) ∨ (∃ x, p = (0,x)) ∨ (∃ x, p = (x,x)) := by
  obtain ⟨x,y⟩ := p
  unfold mixed at m
  change ¬ (x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y) at m
  by_cases b : y = 0
  · exact Or.inl ⟨x,Prod.ext rfl b⟩
  by_cases a : x = 0
  · exact Or.inr (.inl ⟨y,Prod.ext a rfl⟩)
  exact Or.inr (.inr ⟨x,Prod.ext rfl (show y=x from Classical.byContradiction fun d => m ⟨a,b,Ne.symm d⟩)⟩)

theorem wt_l (u v : Row I) (x : V) : wtC u v (x,0) = mass (u x) := by
  simp [wtC,cell]

theorem wt_r (u v : Row I) (x : V) : wtC u v (0,x) = mass (v x) := by
  simp [wtC,cell]

theorem wt_d (u v : Row I) (x : V) : wtC u v (x,x) = mass ((u+v) x) := rfl

theorem Incident.low (i : Incident u v R S) (h : Rows T u v) (n : p ≠ 0) :
    5 ≤ wtC u v p := by
  by_cases m : mixed p
  · exact le_trans (by decide : 5 ≤ 16) (h.heavy m)
  rcases axes m with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  · have z : x ≠ 0 := fun e => n (by rw [e];rfl)
    have := i.first _ z
    have := h.not_four x
    rw [wt_l];omega
  · have z : x ≠ 0 := fun e => n (by rw [e];rfl)
    have := i.second _ z
    have := h.swap.not_four x
    rw [wt_r];omega
  have z : x ≠ 0 := fun e => n (by rw [e];rfl)
  have := i.third _ z
  have := h.shift.swap.not_four x
  rw [wt_d];omega

theorem Incident.pair (i : Incident u v R S) (l : p ∈ S b) (r : q ∈ S b) :
    wtC u v p + wtC u v q + wtC u v (p+q) ≤ 2*(R b).card := by
  have per : ∀ a b : F, bitN a + bitN b + bitN (a+b) ≤ 2 := by decide
  have k := sum_le_sum (s:=R b) fun j _ => per (cell u v p j) (cell u v q j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_comm] at k
  unfold wtC
  rw [mass_on ((i.vanishes b _).mp l),mass_on ((i.vanishes b _).mp r),
    mass_on ((i.vanishes b _).mp ((S b).add_mem l r)),cell_add]
  exact k
end

-- RowSupport
/-! Pair and triple estimates inside a shortening. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

theorem Incident.plane (i : Incident u v R S) (h : Rows T u v)
    (a : p ≠ 0) (c : q ≠ 0) (d : p ≠ q) :
    26 ≤ wtC u v p + wtC u v q + wtC u v (p+q) := by
  have r := i.low h a
  have s := i.low h c
  have l := i.low h (mt (Square.add_zero_iff p q).mp d)
  by_cases e : mixed p
  · have := h.heavy e;omega
  by_cases f : mixed q
  · have := h.heavy f;omega
  by_cases k : mixed (p+q)
  · have := h.heavy k;omega
  clear r s l
  rcases axes e with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩ <;>
    rcases axes f with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
  all_goals
    have nx : x ≠ 0 := fun n => a (by rw [n];rfl)
    have ny : y ≠ 0 := fun n => c (by rw [n];rfl)
    simp only [mixed,Prod.fst_add,Prod.snd_add,zero_add,add_zero] at k
    simp only [Prod.mk_add_mk,zero_add,add_zero,wt_l,wt_r,wt_d]
  · exact h.left.plane _ _ nx ny (fun n => d (by rw [n]))
  · have t : x=y := Classical.byContradiction fun n => k ⟨nx,ny,n⟩
    subst y
    have := h.col _ nx
    rw [wt_d];omega
  · have t : x=y := Classical.byContradiction fun n => k ⟨nzsum n,ny,right_sum nx⟩
    subst y
    have := h.col _ nx
    rw [twice,wt_r];omega
  · have t : y=x := Classical.byContradiction fun n => k ⟨ny,nx,n⟩
    subst y
    have := h.col _ nx
    rw [wt_d];omega
  · exact h.right.plane _ _ nx ny (fun n => d (by rw [n]))
  · have t : x=y := Classical.byContradiction fun n => k ⟨ny,nzsum n,Ne.symm (right_sum nx)⟩
    subst y
    have := h.col _ nx
    rw [twice,wt_l];omega
  · have t : x=y := Classical.byContradiction fun n => k ⟨nzsum n,nx,left_sum ny⟩
    subst y
    have := h.col _ nx
    rw [twice,wt_r];omega
  · have t : x=y := Classical.byContradiction fun n => k ⟨nx,nzsum n,Ne.symm (left_sum ny)⟩
    subst y
    have := h.col _ nx
    rw [twice,wt_l];omega
  exact h.third.plane _ _ nx ny (fun n => d (by rw [n]))

theorem Incident.pair_min (i : Incident u v R S) (h : Rows T u v)
    (a : p ≠ 0) (c : q ≠ 0) (d : p ≠ q) : 13 ≤ wtC u v p + wtC u v q := by
  have := i.plane h a c d
  have := wt_tri u v p q
  omega

theorem Incident.seven (i : Incident u v R S) (a : p ∈ S b) (c : q ∈ S b) (d : t ∈ S b) :
    wtC u v p + wtC u v q + wtC u v (p+q) +
    wtC u v t + wtC u v (t+p) + wtC u v (t+q) + wtC u v (t+(p+q)) ≤ 4*(R b).card := by
  have per : ∀ a b c : F, bitN a + bitN b + bitN (a+b) + bitN c +
      bitN (c+a) + bitN (c+b) + bitN (c+(a+b)) ≤ 4 := by decide
  have k := sum_le_sum (s:=R b) fun j _ => per (cell u v p j) (cell u v q j) (cell u v t j)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at k
  rw [mul_comm] at k
  have w {z : V × V} (m : z ∈ S b) : wtC u v z = countOn (R b) (cell u v z) :=
    mass_on ((i.vanishes _ _).mp m)
  have j := (S b).add_mem a c
  rw [w a,w c,w j,w d,w ((S b).add_mem d a),w ((S b).add_mem d c),
    w ((S b).add_mem d j),cell_add u v t,cell_add u v t,cell_add u v t,cell_add u v p]
  exact k
end

-- RowNoColumn
/-! A shortening on twenty positions cannot contain both a full column and a mixed entry. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

def holds (H : Submodule F (V × V)) (x : V) := (x,0) ∈ H ∧ (0,x) ∈ H

theorem another (m : mixed p) (x : V) :
    mixed (p+(x,0)) ∨ mixed (p+(0,x)) ∨ mixed (p+(x,x)) := by
  by_cases a : p.1 = x
  · refine Or.inr (.inl ?_)
    have d := m.2.2
    rw [a] at d
    simp only [mixed,Prod.fst_add,Prod.snd_add,add_zero]
    exact ⟨m.1,nzsum (Ne.symm d),by rw [a];exact Ne.symm (right_sum m.2.1)⟩
  by_cases b : p.2 = x
  · refine Or.inl ?_
    simp only [mixed,Prod.fst_add,Prod.snd_add,add_zero]
    exact ⟨nzsum a,m.2.1,by rw [b];exact right_sum m.1⟩
  exact Or.inr (.inr ⟨nzsum a,nzsum b,fun e => m.2.2 (add_right_cancel
    (show p.1+x = p.2+x from e))⟩)

theorem Incident.no_column (i : Incident u v R S) (h : Rows T u v)
    (r : (R b).card ≤ 20) (m : mixed p) (w : p ∈ S b)
    (n : x ≠ 0) (j : holds (S b) x) : False := by
  have c := i.seven j.1 j.2 w
  rw [show (x,(0:V)) + (0,x) = (x,x) by simp,wt_l,wt_r,wt_d] at c
  have l := h.col x n
  have hp := h.heavy m
  have nz (q : V × V) (bad : ¬mixed q) : p+q ≠ 0 :=
    fun e => bad (((Square.add_zero_iff p q).mp e) ▸ m)
  have na := nz (x,0) (fun k => k.2.1 rfl)
  have nb := nz (0,x) (fun k => k.1 rfl)
  have nd := nz (x,x) (fun k => k.2.2 rfl)
  rcases another m x with a|a|a
  · have := h.heavy a
    have := i.pair_min h nb nd
      (fun e => n (congrArg Prod.fst (add_left_cancel e)).symm)
    omega
  · have := h.heavy a
    have := i.pair_min h na nd
      (fun e => n (congrArg Prod.snd (add_left_cancel e)).symm)
    omega
  have := h.heavy a
  have := i.pair_min h na nb
    (fun e => n (congrArg Prod.fst (add_left_cancel e)))
  omega

theorem Incident.no_line (i : Incident u v R S) (h : Rows T u v)
    (s : p ∈ shorts u v) (w : p ∈ S b) (n : x ≠ 0) (j : holds (S b) x) : False :=
  i.no_column h (i.small b p s w) (short_test s).1 w n j
end

-- RowAxis
/-! Three thin directions with a common thin sum lie on one row unless they fill a column. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

variable {H : Submodule F (V × V)}

theorem holds_l {x : V} (a : (x,0) ∈ H) (c : (x,x) ∈ H) : holds H x :=
  ⟨a,by simpa only [Prod.mk_add_mk,twice,zero_add] using H.add_mem a c⟩

theorem holds_r {x : V} (a : (0,x) ∈ H) (c : (x,x) ∈ H) : holds H x :=
  ⟨by simpa only [Prod.mk_add_mk,twice,zero_add] using H.add_mem a c,a⟩

theorem aligned_first (ex : ∀ x ≠ 0, ¬ holds H x) (a : (x,0) ∈ H) (nx : x ≠ 0)
    (r : p ∈ H) (m : ¬mixed p) (n : ¬mixed (p+(x,0))) : p.2 = 0 := by
  rcases axes m with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
  · rfl
  · by_contra bad
    simp only [mixed,Prod.fst_add,Prod.snd_add,zero_add,add_zero] at n
    by_cases e : x=y
    · subst y;exact ex x nx ⟨a,r⟩
    exact n ⟨nx,bad,e⟩
  by_contra bad
  simp only [mixed,Prod.fst_add,Prod.snd_add,add_zero] at n
  by_cases e : y=x
  · subst y;exact ex x nx (holds_l a r)
  exact n ⟨nzsum e,bad,left_sum nx⟩

theorem aligned_second (ex : ∀ x ≠ 0, ¬ holds H x) (a : (0,x) ∈ H) (nx : x ≠ 0)
    (r : p ∈ H) (m : ¬mixed p) (n : ¬mixed (p+(0,x))) : p.1 = 0 := by
  rcases axes m with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
  · by_contra bad
    simp only [mixed,Prod.fst_add,Prod.snd_add,zero_add,add_zero] at n
    by_cases e : y=x
    · subst y;exact ex x nx ⟨r,a⟩
    exact n ⟨bad,nx,e⟩
  · rfl
  by_contra bad
  simp only [mixed,Prod.fst_add,Prod.snd_add,add_zero] at n
  by_cases e : y=x
  · subst y;exact ex x nx (holds_r a r)
  exact n ⟨bad,nzsum e,Ne.symm (left_sum nx)⟩

theorem aligned_diag (ex : ∀ x ≠ 0, ¬ holds H x) (a : (x,x) ∈ H) (nx : x ≠ 0)
    (r : p ∈ H) (m : ¬mixed p) (n : ¬mixed (p+(x,x))) : p.1 = p.2 := by
  rcases axes m with ⟨y,rfl⟩|⟨y,rfl⟩|⟨y,rfl⟩
  · by_contra bad
    simp only [mixed,Prod.fst_add,Prod.snd_add,zero_add] at n
    by_cases e : y=x
    · subst y;exact ex x nx (holds_l r a)
    exact n ⟨nzsum e,nx,right_sum (show y≠0 from bad)⟩
  · by_contra bad
    simp only [mixed,Prod.fst_add,Prod.snd_add,zero_add] at n
    by_cases e : y=x
    · subst y;exact ex x nx (holds_r r a)
    exact n ⟨nx,nzsum e,Ne.symm (right_sum (Ne.symm (show (0:V)≠y from bad)))⟩
  rfl

theorem forces_mixed (ex : ∀ x ≠ 0, ¬ holds H x) (a : p ∈ H) (c : q ∈ H) (k : t ∈ H)
    (l : ¬mixed p) (r : ¬mixed q) (m : mixed (p+q)) (n : t ≠ 0) (s : ¬mixed t) :
    mixed (p+t) ∨ mixed (q+t) := by
  by_contra! d
  rcases axes s with ⟨x,rfl⟩|⟨x,rfl⟩|⟨x,rfl⟩
  all_goals have nx : x ≠ 0 := fun e => n (by rw [e];rfl)
  · exact m.2.1 (by rw [Prod.snd_add,aligned_first ex k nx a l d.1,
      aligned_first ex k nx c r d.2,add_zero])
  · exact m.1 (by rw [Prod.fst_add,aligned_second ex k nx a l d.1,
      aligned_second ex k nx c r d.2,add_zero])
  exact m.2.2 (by rw [Prod.fst_add,Prod.snd_add,aligned_diag ex k nx a l d.1,
    aligned_diag ex k nx c r d.2])
end

-- RowSixteen
/-! A sixteen and any second short mixed entry would violate a plane bound. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

theorem separated {f g : I → F} (fit : onSet J (f+g))
    (e : mass f + mass g = mass (f+g)) : onSet J f ∧ onSet J g := by
  have a := sum_congr (s₁:=univ) rfl fun i _ => bit_add (f i) (g i)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at a
  change mass (f+g)+2*(∑ i, bitN (f i*g i)) = mass f + mass g at a
  have L (i) (m : i ∉ J) : f i = 0 ∧ g i = 0 := by
    have p := single_le_sum (f:=fun j => bitN (f j*g j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have d := fit i m
    rw [Pi.add_apply] at d
    have q : bitN (f i*g i) = 0 := by omega
    exact (show ∀ x y : F, x+y = 0 → bitN (x*y) = 0 → x=0 ∧ y=0 by decide) _ _ d q
  exact ⟨fun _ m => (L _ m).1,fun _ m => (L _ m).2⟩

theorem Rows.witness (h : Rows T u v) (m : mixed w) (e : wtC u v w = 16) :
    ∃ p q : V × V, p + q = w ∧ ¬ mixed p ∧ ¬ mixed q ∧ wtC u v p + wtC u v q = 16 := by
  obtain ⟨x,y⟩ := w
  rcases h.split x y m.1 m.2.1 m.2.2 e with l|l|l
  · exact ⟨(x,0),(0,y),by simp,fun z => z.2.1 rfl,fun z => z.1 rfl,
      by rw [wt_l,wt_r,l]⟩
  · exact ⟨(x+y,0),(y,y),by simp [cancel_r],fun z => z.2.1 rfl,fun z => z.2.2 rfl,
      by rw [wt_l,wt_d,l]⟩
  exact ⟨(0,x+y),(x,x),by simp [add_right_comm,twice],fun z => z.1 rfl,fun z => z.2.2 rfl,
    by rw [wt_r,wt_d,l]⟩

theorem Incident.parts (i : Incident u v R S) (w : p+q ∈ S b)
    (e : wtC u v p + wtC u v q = wtC u v (p+q)) : p ∈ S b ∧ q ∈ S b := by
  have r := (i.vanishes _ _).mp w
  unfold wtC at e
  rw [cell_add] at e r
  rw [i.vanishes,i.vanishes]
  exact separated r e

theorem pair_shift (p q t : V × V) : p+t+(q+t) = p+q := by
  rw [add_add_add_comm,twice,add_zero]

private theorem edge_false (i : Incident u v R S) (h : Rows T u v)
    (a : (R b).card ≤ 20) (l : p ∈ S b) (r : q ∈ S b) (k : t ∈ S b)
    (z : ¬mixed q) (m : mixed (p+q)) (f : mixed (p+q+t))
    (s : wtC u v (p+q) = 16) (d : wtC u v p + wtC u v q = 16)
    (e : wtC u v t ≤ 8) (n : t ≠ 0) (y : mixed (q+t)) : False := by
  have np : p ≠ 0 := fun j => z (by simpa [j] using m)
  have ne : p ≠ t := by
    rintro rfl
    rw [add_right_comm,twice,zero_add] at f
    exact z f
  have A := i.plane h np n ne
  have B := i.pair ((S b).add_mem l k) ((S b).add_mem r k)
  rw [pair_shift] at B
  have C := h.heavy y
  have D := wt_tri u v q t
  omega

theorem Incident.sixteen (i : Incident u v R S) (h : Rows T u v)
    (a : w ∈ shorts u v) (ma : w ∈ S b) (c : q ∈ shorts u v) (mc : q ∈ S b)
    (d : w ≠ q) (s : wtC u v w = 16) : False := by
  have cap := i.small _ _ a ma
  obtain ⟨m,_⟩ := short_test a
  obtain ⟨j,k⟩ := short_test c
  have low := h.heavy j
  let t := w+q
  have nt : t ≠ 0 := mt (Square.add_zero_iff _ _).mp d
  have mem : t ∈ S b := (S b).add_mem ma mc
  have e : wtC u v t ≤ 8 := by unfold t; have := i.pair ma mc;omega
  have z : ¬mixed t := fun o => by have := h.heavy o;omega
  have f : mixed (w+t) := by unfold t;rw [cancel_l];exact j
  obtain ⟨P,Q,eq,x,y,l⟩ := h.witness m s
  have eqs : wtC u v (P+Q) = 16 := by rw [eq,s]
  have mm : P+Q ∈ S b := by rw [eq];exact ma
  obtain ⟨mp,mq⟩ := i.parts mm (l.trans eqs.symm)
  rw [← eq] at f m
  have ex (z) (n : z ≠ 0) := i.no_line h a ma n
  rcases forces_mixed ex mp mq mem x y m nt z with r|r
  · rw [add_comm P Q] at f m eqs
    rw [add_comm] at l
    exact edge_false i h cap mq mp mem x m f eqs l e nt r
  exact edge_false i h cap mp mq mem y m f eqs l e nt r
end

-- RowCard
/-! A shortening of dimension three contains at least eight words and at most one full column. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

variable {H : Submodule F (V × V)}

def points (H : Submodule F (V × V)) := univ.filter fun p => p ∈ H

theorem card_points (H : Submodule F (V × V)) :
    (points H).card = 2^finrank F H := by
  rw [← cardF H,Fintype.card_subtype]
  rfl

theorem extra_point (p q : V × V) (big : 3 ≤ finrank F H) :
    ∃ t ∈ H, t ≠ 0 ∧ t ≠ p ∧ t ≠ q ∧ t ≠ p+q := by
  let K : Finset (V × V) := {0,p,q,p+q}
  by_contra! d
  have sub : points H ⊆ K := by
    intro t m
    have h := d t (mem_filter.mp m).2
    simp only [K,mem_insert,mem_singleton]
    tauto
  have j : 8 ≤ (points H).card := by
    rw [card_points]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) big
  have z := card_le_card sub
  have a := card_insert_le (0:V × V) ({p,q,p+q} : Finset _)
  have b := card_insert_le p ({q,p+q} : Finset _)
  have c := card_insert_le q ({p+q} : Finset _)
  rw [card_singleton] at c
  unfold K at z
  omega

theorem holds_unique (cap : finrank F H ≤ 3) (a : holds H x) (c : holds H y)
    (nx : x ≠ 0) (ny : y ≠ 0) : x = y := by
  by_contra d
  let K : Finset V := {0,x,y,x+y}
  have e : K.card = 4 := by
    have ne : (0:V) ∉ ({x,y,x+y} : Finset V) := by
      simp [Ne.symm nx,Ne.symm ny,Ne.symm (nzsum d)]
    have m : x ∉ ({y,x+y} : Finset V) := by simp [d,Ne.symm (left_sum ny)]
    have k : y ∉ ({x+y} : Finset V) := by simp [Ne.symm (right_sum nx)]
    unfold K
    rw [card_insert_of_notMem ne,card_insert_of_notMem m,card_insert_of_notMem k,card_singleton]
  have split (z : V) (mz : z ∈ K) : holds H z := by
    simp only [K,mem_insert,mem_singleton] at mz
    rcases mz with rfl|rfl|rfl|rfl
    · exact ⟨H.zero_mem,H.zero_mem⟩
    · exact a
    · exact c
    exact ⟨by simpa using H.add_mem a.1 c.1,by simpa using H.add_mem a.2 c.2⟩
  have L : K ×ˢ K ⊆ points H := by
    rintro ⟨u,v⟩ m
    obtain ⟨l,r⟩ := mem_product.mp m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simpa using H.add_mem (split u l).1 (split v r).2
  have h := card_le_card L
  rw [card_product,e,card_points] at h
  have := Nat.pow_le_pow_right (by decide : 0 < 2) cap
  omega
end

-- RowSeventeen
/-! Two seventeens paired by their sum would force an entire coset into a single row. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

theorem even_sum (u v : Row I) (p q : V × V)
    (a : wtC u v p = 17) (c : wtC u v q = 17) : wtC u v (p+q)%2 = 0 := by
  have e := sum_congr (s₁:=univ) rfl fun j _ => bit_add (cell u v p j) (cell u v q j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum] at e
  change mass (cell u v p + cell u v q) +
    2*(∑ i, bitN (cell u v p i * cell u v q i)) = wtC u v p + wtC u v q at e
  rw [← cell_add] at e
  unfold wtC at *
  omega

private theorem no_mixed (h : Rows T u v) (e : wtC u v (p+q) = 6)
    (s : wtC u v p + wtC u v q ≤ 20) : ¬ mixed p ∧ ¬ mixed q := by
  have f := wt_tri u v (p+q) q
  have g := wt_tri u v p (p+q)
  rw [cancel_r] at f
  rw [cancel_l] at g
  exact ⟨fun a => by have := h.heavy a;omega,fun a => by have := h.heavy a;omega⟩

theorem Incident.seventeen (i : Incident u v R S) (h : Rows T u v)
    (a : p ∈ shorts u v) (ma : p ∈ S b) (mc : q ∈ S b)
    (d : p ≠ q) (e : wtC u v p = 17) (f : wtC u v q = 17) : False := by
  have k := i.small _ _ a ma
  have t : p+q ≠ 0 := mt (Square.add_zero_iff _ _).mp d
  have lo := i.low h t
  have sum := i.pair ma mc
  have par := even_sum u v p q e f
  have sz : (R b).card = 20 := by omega
  have diff : wtC u v (p+q) = 6 := by omega
  have thin : ¬ mixed (p+q) := fun c => by have := h.heavy c;omega
  have dim := i.three _ _ a ma sz
  obtain ⟨z,m,n,x,y,w⟩ := extra_point p q dim
  have za : z+p ≠ 0 := mt (Square.add_zero_iff _ _).mp x
  have zb : z+q ≠ 0 := mt (Square.add_zero_iff _ _).mp y
  have zc : z+(p+q) ≠ 0 := mt (Square.add_zero_iff _ _).mp w
  have E : z+(z+(p+q)) = p+q := cancel_l _ _
  have F : z+p+(z+q) = p+q := by rw [add_add_add_comm,twice,zero_add]
  have A := i.plane h n zc (fun eq => t (add_left_cancel (eq.symm.trans (add_zero z).symm)))
  have D := i.plane h za zb (fun eq => d (add_left_cancel eq))
  rw [E] at A
  rw [F] at D
  have G := i.seven ma mc m
  have l := no_mixed (p:=z) (q:=z+(p+q)) h (by rw [E,diff]) (by omega)
  have r := no_mixed (p:=z+p) (q:=z+q) h (by rw [F,diff]) (by omega)
  have ex (x) (nx : x ≠ 0) := i.no_line h a ma nx
  have mx : mixed (z+(z+p)) := by rw [cancel_l];exact (short_test a).1
  have gg := forces_mixed ex m ((S b).add_mem m ma) ((S b).add_mem ma mc) l.1 r.1 mx t thin
  rw [add_assoc z p (p+q),cancel_l] at gg
  exact gg.elim l.2 r.2

theorem Incident.unique (i : Incident u v R S) (h : Rows T u v)
    (a : p ∈ shorts u v) (ma : p ∈ S b) (c : q ∈ shorts u v) (mc : q ∈ S b) : p = q := by
  by_contra d
  have e := short_test a
  have f := short_test c
  have l := h.heavy e.1
  have r := h.heavy f.1
  by_cases x : wtC u v p = 16
  · exact i.sixteen h a ma c mc d x
  by_cases y : wtC u v q = 16
  · exact i.sixteen h c mc a ma (Ne.symm d) y
  exact i.seventeen h a ma mc d (by omega) (by omega)
end

-- RowCharge
/-! Charge all short mixed entries and small columns to distinct messages. -/
section
variable {I : Type} [Fintype I] {u v : Row I} {T J : Finset I} {x y z : V}

variable {B : Type} {R : B → Finset I} {S : B → Submodule F (V × V)} {b : B}
    {p q t w : V × V}

theorem Incident.charged [Fintype B] (i : Incident u v R S) (h : Rows T u v)
    (n : Fintype.card B = 63) : Charged u v := by
  let P := {p // p ∈ shorts u v}
  let C := {x // x ∈ columns u v}
  have a (p : P) := i.misses _ p.property
  have c (x : C) := i.misses_col _ x.property
  choose f r using a
  choose g l using c
  have j : Function.Injective (Sum.elim f g : P ⊕ C → B) := by
    rintro (p|x) (q|y) e
    · change f p = f q at e
      exact congrArg Sum.inl (Subtype.ext
        (i.unique h p.property (r p) q.property (e.symm ▸ r q)))
    · change f p = g y at e
      exact (i.no_line h p.property (r p) ((column_iff _ _ _).mp y.property).1
        (e.symm ▸ l y)).elim
    · change g x = f q at e
      exact (i.no_line h q.property (r q) ((column_iff _ _ _).mp x.property).1 (e ▸ l x)).elim
    change g x = g y at e
    exact congrArg Sum.inr (Subtype.ext
      (holds_unique (i.cap (g x)) (l x) (e.symm ▸ l y)
        ((column_iff _ _ _).mp x.property).1 ((column_iff _ _ _).mp y.property).1))
  have b := Fintype.card_le_of_injective _ j
  rw [Fintype.card_sum,n] at b
  simpa only [P,C,Fintype.card_coe,Charged] using b

theorem Incident.impossible [Fintype B] (i : Incident u v R S) (h : Rows T u v)
    (n : Fintype.card B = 63) : False :=
  h.impossible (i.charged h n)
end

end Audit43.Binary.Eight.Early.ThirtyFour
end

-- BlockTen
/-! The full two-row neighbour is impossible. Every ruling plane uses at least ten positions. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance ShortFour FullThirtyThree ThirtyFour

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {p q x y : V}

theorem Ready.plane10 (r : Ready a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 2 10 := by
  intro P d S f
  let T := univ.filter fun i => ∃ x : P, b (ruling u x.val) i ≠ 0
  have t : IsSupport ((b.comp (ruling u)).domRestrict P) T := fun i => by simp [T]
  have le : T ⊆ S := by
    intro i hi
    obtain ⟨x,nx⟩ := (t i).mp hi
    exact by_contra fun m => nx (f x i m)
  apply le_trans _ (card_le_card le)
  by_contra! sm
  obtain ⟨_,_,size,_,_,full,act⟩ := FullThirtyThree.below_ten r.exact r.n r.act hu d t (by omega)
  have z : EightCase a b c u P Tᶜ := ⟨r,hu,full,size⟩
  obtain ⟨l,m,R,L,h,k⟩ := z.data act
  exact k.impossible h z.exactly

end Audit43.Binary.Eight.Early.PlaneRise
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Edge
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset WideGrowth

-- RiseSetting
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

structure Strong (a b c : M →ₗ[F] (I → F)) : Prop extends Setting a b c where
  ac : IndependentPairs a c
  ba : IndependentPairs b a
  cb : IndependentPairs c b

theorem Strong.next (r : Strong a b c) : Strong b c a :=
  ⟨r.cycle,r.ba,r.cb,r.ac⟩

theorem Strong.back (r : Strong a b c) :
    Strong (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) :=
  ⟨r.reverse,r.ac.flip,r.cb.flip,r.ba.flip⟩

theorem Setting.thin19 (r : Setting a b c) (fit : Fits b H S)
    (sm : width H ≤ 1 ∨ height H ≤ 1) (d : 3 ≤ finrank F H) : 19 ≤ S.card := by
  have bound {a b c : M →ₗ[F] (I → F)} {H : Space} (p : Setting a b c)
      (f : Fits b H S) (w : width H ≤ 1) (m : 3 ≤ finrank F H) : 19 ≤ S.card := by
    obtain ⟨L,le,ld⟩ := take_dim H m
    obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
    exact p.lower19 v nv Q (dq.trans ld) S (fun z => f _ (le (inc z)))
  rcases sm with w|h
  · exact bound r fit w d
  exact bound r.reverse (fits_flip fit) h (by rwa [dim_rev])

theorem Setting.five25_side (r : Setting a b c) (s : IsSupport (a.domRestrict H) S)
    (w : width H ≤ 2) (d : 5 ≤ finrank F H) : 25 ≤ S.card := by
  have f : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  have lo := r.five f (.inl w) d
  have n := r.n
  have w2 : width H = 2 := by
    have := (rectangle H).trans (Nat.mul_le_mul_left _ (Eighteen.area H).2)
    omega
  have h3 : 3 ≤ height H := by have := (rectangle H).trans (Nat.mul_le_mul_right _ w); omega
  obtain ⟨bw,cw⟩ := neighbour_caps r.exact f
  have high := r.cycle.four (off_fit b S) (.inr (by omega))
  have low := r.cycle.thin19 (off_fit c S) (.inl (by omega))
  have size := card_compl S
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 (by omega)
  have y := actual_cost r.exact j s
  have c18 := k.2.2.2.2.2.2.2.1 d
  have c20 := k.2.2.2.2.2.2.2.2.1 d
  have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem Setting.five25 (r : Setting a b c) (f : Fits a H S) (sm : width H ≤ 2 ∨ height H ≤ 2)
    (d : 5 ≤ finrank F H) : 25 ≤ S.card := by
  rcases sm with w|h
  · obtain ⟨T,t,m⟩ := trim f
    exact (r.five25_side t w d).trans (card_le_card m)
  obtain ⟨T,t,m⟩ := trim (fits_flip f)
  exact (r.reverse.cycle.cycle.five25_side t h (by rwa [dim_rev])).trans (card_le_card m)
end

-- RiseTriple
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Strong.near (r : Strong a b c) (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : Kept b u P S) (size : S.card ≤ 21) :
    20 ≤ S.card ∧ 4 ≤ finrank F (away c S) ∧
      (finrank F (away c S) ≤ 4 → 3 ≤ finrank F (away a S)) := by
  let h := (b.comp (ruling u)).domRestrict P
  let T := univ.filter fun i => ∃ x, h x i ≠ 0
  have t : IsSupport h T := fun i => by simp [T]
  have sub : T ⊆ S := by
    intro i hi
    obtain ⟨x,m⟩ := (t i).mp hi
    exact of_not_not fun f => m (s x i f)
  have tlen := card_le_card sub
  have low := r.lower20 r.ac u hu P dp T (on_actual t)
  have g := ruling_neighbours r.exact hu (P:=P) (by omega) t
  have cap := triple_small r.exact r.n (fun v nv => (r.left.full v nv).1)
    (block_table r.exact r.n).2.2 hu t dp (by omega)
  have y := g.budget
  have := grow_off a sub
  have := grow_off c sub
  by_cases l : T.card = 20
  · have := r.twenty r.ac hu dp t l
    omega
  omega

theorem Strong.near_row (r : Strong a b c) (f : Fits b H S)
    (w : width H ≤ 1) (d : 3 ≤ finrank F H) (size : S.card ≤ 21) :
    20 ≤ S.card ∧ 4 ≤ finrank F (away c S) ∧
      (finrank F (away c S) ≤ 4 → 3 ≤ finrank F (away a S)) := by
  obtain ⟨L,le,ld⟩ := take_dim H d
  obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
  exact r.near nv (dq.trans ld) (fun z => f _ (le (inc z))) size

theorem Strong.small21 (r : Strong a b c) (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (size : S.card ≤ 21) : finrank F (away a S) ≤ 2 := by
  by_cases l : S.card ≤ 20
  · exact r.small_twenty r.ac hu dp s l
  by_contra! big
  have n := r.n
  have g := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have wh := g.small_width
  have little : Sᶜ.card ≤ 21 := by rw [card_compl]; omega
  obtain ⟨lo,z,_⟩ := r.near hu dp (on_actual s) size
  have y : 2 ≤ height (away c S) := by
    by_contra! h
    have := (r.cycle.thin (off_fit c S) (.inr (by omega))).2.2.2 z
    omega
  obtain ⟨_,bz⟩ := neighbour_caps r.exact.cycle.cycle (off_fit c S)
  have bcap := r.cycle.five25 (off_fit b Sᶜ) (.inl (by omega))
  rw [compl_compl] at bcap
  have cg := (r.next.next.near_row (off_fit a S) (by omega) big little).2.2 (by omega)
  obtain ⟨_,cw⟩ := neighbour_caps r.exact (off_fit a S)
  have high := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ (show width (away a S) ≤ 1 by omega))
  have h := r.next.near_row (off_fit c Sᶜ) (by omega) cg (by rwa [compl_compl])
  rw [compl_compl] at h
  have cap := triple_small r.exact r.n (fun v nv => (r.left.full v nv).1)
    (block_table r.exact r.n).2.2 hu s dp (by omega)
  omega

theorem Strong.five21 (r : Strong a b c) (f : Fits b H S)
    (w : width H ≤ 1) (d : 3 ≤ finrank F H) (size : S.card ≤ 21) :
    5 ≤ finrank F (away c S) := by
  obtain ⟨L,le,ld⟩ := take_dim H d
  obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
  let h := (b.comp (ruling v)).domRestrict Q
  let T := univ.filter fun i => ∃ x, h x i ≠ 0
  have t : IsSupport h T := fun i => by simp [T]
  have sub : T ⊆ S := by
    intro i hi
    obtain ⟨x,m⟩ := (t i).mp hi
    exact of_not_not fun q => m (f _ (le (inc x)) i q)
  have bound := r.small21 nv (dq.trans ld) t ((card_le_card sub).trans size)
  have y := (ruling_neighbours r.exact nv (P:=Q) (by omega) t).shorten sub
  omega
end

-- RiseFour
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Strong.wide4_actual (r : Strong a b c) (s : IsSupport (a.domRestrict H) S)
    (size : S.card ≤ 21) (w : width H ≤ 2) (d : 4 ≤ finrank F H) :
    height H = 4 := by
  have f : Fits a H S := fun x m => on_actual s ⟨x,m⟩
  have n := r.n
  have large := r.four f (.inl w) d
  have h : 3 ≤ height H := by
    by_contra! sm
    have := r.cycle.cycle.no_square f w (by omega) d
    omega
  have w2 : width H = 2 := by
    by_contra! sm
    have := (r.cycle.cycle.thin f (.inl (by omega))).2.2.2 d
    omega
  obtain ⟨bw,cw⟩ := neighbour_caps r.exact f
  have short : Sᶜ.card ≤ 21 := by rw [card_compl]; omega
  have high := r.cycle.five25 (off_fit b S) (.inr (by omega))
  obtain ⟨q,j,k⟩ := flipped_rate (H:=H) (by omega) w2 (by omega)
  have y := actual_cost r.exact j s
  have c16 := k.2.2.2.2.2.2.1 d
  have cdim := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  by_contra! l
  have cap := (r.cycle.thin (off_fit c S) (.inl (by omega))).2.2.2
  have bdim : finrank F (away b S) = 4 := by omega
  have h2 : 2 ≤ height (away b S) := by
    by_contra! l
    have := (r.thin (off_fit b S) (.inr (by omega))).2.2.2 bdim.ge
    omega
  have back := (neighbour_caps r.exact.cycle (off_fit b S)).2
  have upper := r.five25 (off_fit a Sᶜ) (.inl (by omega))
  rw [compl_compl] at upper
  have := r.next.five21 (off_fit c S) (by omega) (by omega) short
  omega

theorem Strong.wide4 (r : Strong a b c) (f : Fits a H S)
    (size : S.card ≤ 21) (w : width H ≤ 2) (d : 4 ≤ finrank F H) :
    height H = 4 := by
  obtain ⟨T,t,p⟩ := trim f
  have n := r.four (H:=H) (S:=T) (fun x m => on_actual t ⟨x,m⟩) (.inl w) d
  have eq : T = S := eq_of_subset_of_card_le p (size.trans n)
  subst T
  exact r.wide4_actual t size w d
end

-- RiseEight
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Setting.eight_high (r : Setting a b c) (fit : Fits c H S)
    (size : S.card ≤ 31) (d : 8 ≤ finrank F H) (h : height H ≤ 3) :
    27 ≤ S.card ∧ (9 ≤ finrank F H → 20 + finrank F H ≤ S.card) ∧
      (width H ≤ 3 → 20 + finrank F H ≤ S.card) ∧ height H = 3 := by
  have n := r.n
  obtain ⟨T,t,m⟩ := trim fit
  have f : Fits c H T := fun x y => on_actual t ⟨x,y⟩
  have y := card_le_card m
  have hh : height H = 3 := by
    by_contra n'
    have := (block_table r.exact n).2.2 _ _ f (.inr (show height H ≤ 2 by omega))
    have := this.eighth d
    omega
  obtain ⟨x,z⟩ := neighbour_caps r.exact.cycle.cycle f
  have lo := SquarePrice.eight26 r.exact r.n d h f
  have b' := r.thin19 (off_fit b T) (.inl (by omega))
  rw [card_compl] at b'
  have dw := (rectangle H).trans (Nat.mul_le_mul_left _ h)
  have := (Eighteen.area H).1
  by_cases wide : width H = 4
  · by_cases hi : 9 ≤ finrank F H
    · have e := (containing_cost r.exact.cycle.cycle (all_wide wide27 H hi wide h) f).2
      omega
    have e := (containing_cost r.exact.cycle.cycle
      (FourGrowth.wide25 H (by omega) wide hh) f).2
    omega
  have a' := r.cycle.cycle.thin19 (off_fit a T) (.inr (by omega))
  rw [card_compl] at a'
  have cost := raise_cost 3 8 16 (by decide) (by decide) SquarePrice.square24 H
    d (by omega) h
  have := actual_cost r.exact.cycle.cycle cost t
  omega
end

-- RisePlane
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

theorem Setting.planes (r : Setting a b c) (hu : u ≠ 0) (dp : finrank F P = 2)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (hi : S.card ≤ 14) :
    13 ≤ S.card ∧ finrank F (away a S) = 6 ∧
    S.card + finrank F (away c S) = 22 ∧
    width (away a S) = 2 ∧ height (away c S) = 3 ∧
    finrank F (part b S) ≤ 2 ∧ finrank F (messages b P S).range = 6 := by
  have g := ruling_neighbours r.exact hu (P:=P) (by omega) s
  have sz := r.middle.planes u hu |>.1 P dp S (on_actual s)
  have n := r.n
  have l := g.budget
  have w := g.small_width
  have s' := card_compl S
  have k := (block_table r.exact n).1 _ _ (off_fit a S) (.inl (show width (away a S) ≤ 2 by omega))
  have y := k.seventh
  have x := k.eighth
  have z : 8 ≤ finrank F (away c S) := by omega
  obtain ⟨_,q,_,h⟩ := r.eight_high (off_fit c S) (by omega) z g.large_height
  have cap := (neighbour_caps r.exact.cycle.cycle (off_fit c S)).2
  have small := r.thin19 (off_fit b Sᶜ) (.inl (by omega))
  rw [compl_compl] at small
  have aw : width (away a S) = 2 := by
    have := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
    omega
  have ah : 2 ≤ height (away a S) := by
    have := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ aw.le)
    omega
  obtain ⟨cost,j,m⟩ := flipped_rate (H:=away a S) (by omega) aw ah
  have op := (containing_cost r.exact j (off_fit a S)).1
  have p := messages_dim r.exact hu s h.ge
  have c24 := m.2.2.2.2.2.2.2.2.2.2.2.1
  have ds : finrank F (away a S) = 6 := by omega
  exact ⟨sz,ds,by omega,aw,h,by unfold part; omega,by omega⟩

structure Pair (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S : Finset I)
    : Prop extends Setting a b c where
  nonzero : u ≠ 0
  dim : finrank F P = 2
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  small : S.card ≤ 14

namespace Pair
theorem along (f : Pair a b c u P S) : Along a c u P S :=
  ruling_neighbours f.exact f.nonzero (show 0 < finrank F P by rw [f.dim]; decide) f.supp

theorem size (f : Pair a b c u P S) : 13 ≤ S.card :=
  (f.planes f.nonzero f.dim f.supp f.small).1

theorem six (f : Pair a b c u P S) : finrank F (away a S) = 6 :=
  (f.planes f.nonzero f.dim f.supp f.small).2.1

theorem big (f : Pair a b c u P S) : S.card + finrank F (away c S) = 22 :=
  (f.planes f.nonzero f.dim f.supp f.small).2.2.1

theorem two (f : Pair a b c u P S) : width (away a S) = 2 :=
  (f.planes f.nonzero f.dim f.supp f.small).2.2.2.1

theorem three (f : Pair a b c u P S) : height (away c S) = 3 :=
  (f.planes f.nonzero f.dim f.supp f.small).2.2.2.2.1

theorem few (f : Pair a b c u P S) : finrank F (part b S) ≤ 2 :=
  (f.planes f.nonzero f.dim f.supp f.small).2.2.2.2.2.1

theorem count (f : Pair a b c u P S) : finrank F (messages b P S).range = 6 :=
  (f.planes f.nonzero f.dim f.supp f.small).2.2.2.2.2.2

end Pair
end

-- RiseDistances
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Pair
variable (f : Pair a b c u P S)
include f

theorem small_c : finrank F (part c S) ≤ 1 := by
  by_contra! high
  have z := (neighbour_caps f.exact (off_fit a S)).2
  have y := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ f.two.le)
  have l := f.six
  obtain ⟨K,m,d⟩ := take_dim (part c S) high
  have p := (width_mono m).trans (show width (part c S) ≤ 1 by unfold part; omega)
  obtain ⟨v,nv,Q,q,t⟩ := row_rep K p (by omega)
  let h := (c.comp (ruling v)).domRestrict Q
  let U := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h U := fun i => by simp [U]
  have sub : U ⊆ S := by
    intro i hi
    obtain ⟨x,hx⟩ := (s i).mp hi
    exact of_not_not fun r => hx (inside_fit c S _ (m (t x)) i r)
  have a' := f.cycle.planes nv (q.trans d) s ((card_le_card sub).trans f.small)
  have := grow_off a sub
  have := f.small
  omega

theorem joint_bound {J : Finset I} (j : Joint b P S J) (ne : J.Nonempty) :
    20 ≤ S.card + J.card := by
  obtain ⟨w,h,la,lc⟩ := j.losses f.exact f.nonzero f.supp f.dim ne
  have n := f.n
  have y := f.six
  have x := f.big
  have g := f.size
  have s := f.small
  have l := card_union_of_disjoint j.disjoint
  have m := card_compl (S ∪ J)
  have u := card_le_univ (S ∪ J)
  have hi := card_pos.mpr ne
  have ac := f.five25 (off_fit a (S ∪ J)) (.inl w)
  have cc := f.cycle.cycle.five25 (off_fit c (S ∪ J)) (.inr h)
  have q := (block_table f.exact n).1 _ _ (off_fit a (S ∪ J)) (.inl w)
  have r := (block_table f.exact n).2.2 _ _ (off_fit c (S ∪ J)) (.inr h)
  have a6 := q.sixth
  have c6 := r.sixth
  have a7 := q.seventh
  have c7 := r.seventh
  omega

theorem distance {x : M} (m : x ∈ intoP P) (J : Finset I) (go : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0)
    (j : J.Nonempty) : 20 ≤ S.card + J.card :=
  f.joint_bound (Joint.single m go) j

end Pair
end

-- RiseTwentyEight
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

namespace Pair
variable (f : Pair a b c u P S)
include f

theorem packed {H : Space} (sub : H ≤ away a S) (w : width H = 2) :
    (pack H).range = intoP P := by
  have q : P = orth H := by
    refine Submodule.eq_of_le_of_finrank_le (f.along.orthogonal.trans (orth_anti sub)) ?_
    have e := Costing.dims H
    rw [w] at e
    rw [f.dim]
    exact Nat.le_of_add_le_add_left (a:=2) e.le
  rw [q]
  rfl

theorem few_off (fit : Fits a (away a S) T) (p : T ⊆ Sᶜ) (t : 23 ≤ T.card) :
    finrank F (away b T) ≤ 2 := by
  have m := packed_off f.exact fit
  rw [f.packed le_rfl f.two] at m
  apply le_trans _ f.few
  apply Submodule.finrank_mono
  intro x y
  apply away_iff.mpr
  intro i mi
  by_contra h
  let J := univ.filter fun j => j ∉ S ∧ b x j ≠ 0
  have go (i) : i ∈ J ↔ i ∉ S ∧ b x i ≠ 0 := by simp [J]
  have lo := f.distance (m y) J go ⟨i,(go i).mpr ⟨mem_compl.mp mi,h⟩⟩
  have sub : J ⊆ Sᶜ \ T := by
    intro j hj
    obtain ⟨a,b⟩ := (go j).mp hj
    exact mem_sdiff.mpr ⟨mem_compl.mpr a,fun z => b (away_iff.mp y j z)⟩
  have z := card_le_card sub
  rw [card_sdiff_of_subset p,card_compl] at z
  have := f.n
  have := f.small
  omega

theorem full_length (l : S.card = 14) (fit : Fits a (away a S) T)
    (p : T ⊆ Sᶜ) : T = Sᶜ ∧ T.card = 28 ∧ height (away a S) = 4 := by
  obtain ⟨U,r,z⟩ := trim fit
  have w := f.two
  have d := f.six
  have h := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ w.le)
  have m := f.n
  have q := (block_table f.exact m).1 _ _ fit (.inl w.le)
  have y := q.sixth d.ge
  have b' := f.few_off fit p (by omega)
  have c' := f.small_c
  unfold part at c'
  have v := grow_off c (z.trans p)
  have x := card_compl S
  have t := card_le_card z
  have j := card_le_card p
  obtain ⟨k,o,g⟩ := flipped_rate (H:=away a S) (by omega) w (by omega)
  have high := g.2.2.2.2.2.2.2.2.2.2.1 d.ge
  have low := g.2.2.2.2.2.2.2.2.2.1 d.ge
  have sec := (containing_cost f.exact o fit).1
  have f' : Fits a (away a S) U := fun _ m => on_actual r ⟨_,m⟩
  have b'' := f.few_off f' (z.trans p)
    (by have := ((block_table f.exact m).1 _ _ f' (.inl w.le)).sixth d.ge; omega)
  have cost := actual_cost f.exact o r
  have lim := (Eighteen.area (away a S)).2
  exact ⟨eq_of_subset_of_card_le p (by omega),by omega,by omega⟩

theorem actual (l : S.card = 14) : IsSupport (a.domRestrict (away a S)) Sᶜ := by
  obtain ⟨T,t,p⟩ := trim (off_fit a S)
  rwa [← (f.full_length l (fun _ m => on_actual t ⟨_,m⟩) p).1]

end Pair
end

-- RiseDense
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof TableProof.Board
structure Dense (a b c : M →ₗ[F] (I → F)) (H : Space) (S : Finset I)
    : Prop extends Setting a b c where
  actual : IsSupport (a.domRestrict H) S
  narrow : width H = 2
  tall : height H = 4
  dim : finrank F H = 6
  number : finrank F (echoes b H S) = 6
  distance : ∀ d ∈ echoes b H S, d ≠ 0 → ∀ W, onSet W d → 6 ≤ W.card

namespace Dense
variable (g : Dense a b c H S)
include g

theorem keep (W : Finset S) :
    Fits a (Change.tail (front a H S) W) (S \ original a H S W) := by
  intro x m i ni
  by_cases h : i ∈ S
  · have p : i ∈ original a H S W := of_not_not fun u => ni (mem_sdiff.mpr ⟨h,u⟩)
    obtain ⟨j,q,rfl⟩ := mem_image.mp p
    obtain ⟨k,mk,e⟩ := mem_biUnion.mp q
    obtain ⟨z,rfl,zero⟩ := Change.tail_iff.mp m
    have same : Same (front a H S) k j := (mem_filter.mp e).2
    exact (same z).symm.trans (zero _ mk)
  exact on_actual g.actual ⟨x,Change.tail_le _ _ m⟩ i h

omit g [Fintype I] in
theorem length (W : Finset S) :
    (S \ original a H S W).card + (clusters a H S W).card = S.card ∧
      W.card ≤ (clusters a H S W).card := by
  have sub : original a H S W ⊆ S := by
    intro i m
    obtain ⟨j,_,rfl⟩ := mem_image.mp m
    exact j.property
  have n := card_le_card sub
  rw [card_sdiff_of_subset sub]
  unfold original at n ⊢
  rw [card_image_of_injective _ Subtype.val_injective] at n ⊢
  refine ⟨by omega,card_le_card ?_⟩
  intro i mi
  exact mem_biUnion.mpr ⟨i,mi,mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩⟩

theorem initial (n : S.card ≤ 29) :
    Change.LowerStep (Change.start (front a H S)) (echoes b H S) ∅ 2 := by
  intro e _ d md nz
  let W := Change.hit ∅ (e.f d)
  have k : d ≠ 0 := fun z => nz (by rw [z,map_zero]; exact fun _ _ => rfl)
  have fit : onSet (clusters a H S W) d := by
    intro i mi
    by_contra bad
    obtain ⟨j,eq,u⟩ := e.left d i bad
    exact mi (mem_biUnion.mpr ⟨j,Change.has.mpr ⟨notMem_empty _,u⟩,
      mem_filter.mpr ⟨mem_univ _,fun x => (eq x).symm⟩⟩)
  have z := g.distance d md k _ fit
  have q := g.five25 (g.keep W) (.inl ((width_mono (Change.tail_le _ _)).trans g.narrow.le))
  have f := (length (a:=a) (H:=H) W).1
  have l := Change.tail_size (front a H S) W
  have lim : Change.readRank (front a H S) W ≤ W.card := by
    have m := ((readAt W).comp (front a H S)).range.finrank_le
    rwa [finrank_pi,Fintype.card_coe] at m
  have := g.dim
  change 2 ≤ W.card
  omega

end Dense
end

-- RiseLeft
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof TableProof.Board
namespace Dense
variable (g : Dense a b c H S)
include g

theorem last (e : Change (front a H S)) (T : Finset S)
    (pay : S.card ≤ 16 + e.spent ((readAt S).comp c) T) :
    21 ≤ T.card := by
  let K := Change.tail (front a H S) Tᶜ
  have low (W : Finset S) (sub : W ⊆ Tᶜ) (len : W.card = 0 + 1) :
      height (Change.tail (front a H S) W) < height H := by
    let B := e.back ((readAt S).comp c)
    let L := away B Wᶜ
    have fit : Fits c L (Sᶜ ∪ original a H S W) := fit_back e W
    have h := behind g.exact (g.keep W) fit (by
      intro i mi ni
      obtain ⟨inside,out⟩ := mem_sdiff.mp mi
      exact (mem_union.mp ni).elim (fun u => mem_compl.mp u inside) out)
    have d : finrank F (away B T) + T.card = 16 + e.spent ((readAt S).comp c) T := away_rank e T
    have dis : T ⊆ Wᶜ := fun i m => mem_compl.mpr fun z => mem_compl.mp (sub z) m
    have le := grow_off B dis
    have size := card_le_univ W
    rw [Fintype.card_coe] at size
    rw [card_compl,Fintype.card_coe] at le
    have high : 1 ≤ finrank F L := by unfold L; omega
    have lim := (rectangle L).trans (Nat.mul_le_mul_left _ (Eighteen.area L).2)
    have := g.tall
    omega
  have w := (width_mono (Change.tail_le (front a H S) Tᶜ)).trans g.narrow.le
  have p := Change.compressed _ _ _ low
  have t := Change.tail_size (front a H S) Tᶜ
  have d := g.dim
  have h := g.tall
  have m := (rectangle K).trans (Nat.mul_le_mul_right _ w)
  unfold K at m
  have l := g.four (g.keep Tᶜ) (.inl w) (by omega)
  obtain ⟨q,z⟩ := length (a:=a) (H:=H) Tᶜ
  rw [card_compl,Fintype.card_coe] at z
  omega

theorem rate : Cost H 22 := by
  obtain ⟨k,m,r⟩ := flipped_rate (H:=H) (by rw [g.dim]; decide) g.narrow (by rw [g.tall];decide)
  exact weak m (r.2.2.2.2.2.2.2.2.2.2.1 g.dim.ge g.tall.ge)

theorem form : Formula H (front a H S) ((readAt S).comp b) ((readAt S).comp c) :=
  restricted_identity g.exact.cycle H S g.actual

theorem ort (x : H) (p : echoes b H S) (y : M) :
    tri (front a H S x) p.val ((readAt S).comp c y) = 0 := by
  obtain ⟨_,z,rfl⟩ := p
  exact (g.form x (pack H z) y).symm.trans (Costing.vanish H x z y)

theorem c_full : finrank F ((readAt S).comp c).range = 16 := by
  have z := (neighbour_caps g.exact (H:=H) (S:=S)
    (fun x m => on_actual g.actual ⟨x,m⟩)).2
  have m := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have := g.tall
  have d := Board.rank (s:=S) (c:=c)
  omega

end Dense
end

-- RiseFourteen
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof TableProof.Board
namespace Dense
variable (g : Dense a b c H S)
include g

theorem run {t : Test} (sz : S.card = t.positions) (sl : S.card ≤ 28 + t.slack)
    (rel : t.relations = 6) (cnt : t.forms ≤ 16)
    (high : ∀ (v : Finset S) (k : ℕ), t.more k v.card ≤ Change.readRank (front a H S) v)
    (done : ∀ (e : Change (front a H S)) (v : Finset S) (r : ℕ),
      r ≤ e.spent ((readAt S).comp c) v →
      finrank F (e.inside (echoes b H S) v) = t.relations → t.exit v.card r ≠ true) :
    Run t (front a H S) ((readAt S).comp c) (echoes b H S) := by
  have act : Active (front a H S) := fun i => (g.actual i).mp i.property
  refine ⟨act,g.ort,(Fintype.card_coe _).trans sz,g.number.trans rel.symm,
    cnt.trans_eq g.c_full.symm,?_,high,done⟩
  intro e v
  have h := e.reprice g.narrow g.form g.rate act g.ort (0 : M →ₗ[F] M)
    (fun z x y => by rw [LinearMap.zero_apply]; simp [trABC]) v
  rw [Fintype.card_coe,g.number] at h
  omega

theorem no28 (sz : S.card = 28) : False := by
  have q := g.run (t:=z28) sz (by rw [sz];decide) rfl (by decide)
    (fun _ _ => Nat.zero_le _) (by
      intro e v r high _ out
      change decide (v.card ≤ 18 ∧ 12 ≤ r) = true at out
      obtain ⟨l,big⟩ := of_decide_eq_true out
      have := g.last e v (by omega)
      omega)
  exact q.refined (g.initial (by omega)) check_z28

end Dense
namespace Pair
variable (f : Pair a b c u P S)
include f

theorem dense (s : IsSupport (a.domRestrict (away a S)) Sᶜ)
    (h : height (away a S) = 4) : Dense a b c (away a S) Sᶜ := by
  refine ⟨f.toSetting,s,f.two,h,f.six,?_,?_⟩
  · unfold echoes
    rw [← LinearMap.comp_assoc,LinearMap.range_comp,f.packed le_rfl f.two]
    have y := f.count
    change finrank F (((readAt Sᶜ).comp b).domRestrict (intoP P)).range = 6 at y
    rwa [LinearMap.range_domRestrict] at y
  intro d md nd W fit
  obtain ⟨v,rfl⟩ := md
  let x := pack (away a S) v
  have t : x ∈ intoP P := by rw [← f.packed le_rfl f.two]; exact LinearMap.mem_range_self _ v
  let J := univ.filter fun i => i ∉ S ∧ b x i ≠ 0
  have go (i) : i ∈ J ↔ i ∉ S ∧ b x i ≠ 0 := by simp [J]
  have n : J.Nonempty := by
    obtain ⟨j,m⟩ := Function.ne_iff.mp nd
    exact ⟨j.val,(go j).mpr ⟨mem_compl.mp j.property,m⟩⟩
  have sub : J ⊆ W.image Subtype.val := by
    intro i hi
    obtain ⟨l,m⟩ := (go i).mp hi
    exact mem_image.mpr ⟨⟨i,mem_compl.mpr l⟩,of_not_not fun z => m (fit _ z),rfl⟩
  have := card_le_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at this
  have := f.distance t J go n
  have := f.small
  omega

theorem thirteen : S.card = 13 := by
  have := f.size
  have := f.small
  by_contra h
  obtain ⟨_,t,q⟩ := f.full_length (by omega) (off_fit a S) (Subset.refl _)
  exact (f.dense (f.actual (by omega)) q).no28 t

end Pair
end

-- CutSplit
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem Setting.no_split (r : Setting a b c) (s : IsSupport (a.domRestrict (part a S)) S)
    (h : height (part a S) = 4) (w : width (part a S) = 2)
    (d : finrank F (part a S) = 4) (sm : S.card ≤ 22)
    (q : relations c S ≤ pieces (project a (part a S) S) (relations c S)) : False := by
  have lo := r.four (inside_fit a S) (.inl w.le) d.ge
  have z := weak_labels r.exact r.right.active s h q
  obtain ⟨v,hv,L,p,J,l,fit,_,sub⟩ := row_bucket_of_weak r.exact z s h w d
  exact no_part r.exact r.n s h d lo sm q l hv p fit sub

theorem echo_allowed (f : FullFive.Local a b c H S) :
    echoes b H S ≤ Binary.allowed (front a H S) (relations c S) := by
  intro d m y
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  exact f.ort y ⟨d,m⟩ z

theorem Setting.gap (r : Setting a b c) (s : IsSupport (a.domRestrict (part a S)) S)
    (h : height (part a S) = 4) (w : width (part a S) = 2)
    (d : finrank F (part a S) = 4) (sm : S.card ≤ 22) :
    25 ≤ S.card + finrank F (away b S) ∧
    finrank F (Binary.allowed (front a (part a S) S) (relations c S)) + 17 ≤ S.card := by
  have f : FullFive.Local a b c (part a S) S := ⟨r.exact,r.n,w,s⟩
  have z := (neighbour_caps r.exact f.fits).2
  have y := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  have c' := relations_high (c:=c) (T:=S) (by omega)
  have x := f.dim
  have l := Submodule.finrank_mono (echo_allowed f)
  have act := f.act
  let L := relations c S
  obtain ⟨_,_,_,_,_,_,g⟩ := systematic act L
  have m : finrank F L ≠ finrank F (Binary.allowed (front a (part a S) S) L) := by
    intro eq
    have p := exact_split act eq
    have inc : pieces (front a (part a S) S) L ≤ L := Submodule.span_le.mpr fun _ m => m.1
    exact r.no_split s h w d sm ((Submodule.eq_of_le_of_finrank_le (p.trans inc) eq.le).ge.trans p)
  unfold L at g m
  omega

omit [Fintype I] in
theorem rev_off (b : M →ₗ[F] (I → F)) (T : Finset I) :
    rev (away b T) = away (b.comp transpose4) T := by
  apply le_antisymm
  · rintro _ ⟨x,m,rfl⟩
    exact m
  exact fun x m => ⟨transpose4 x,m,rfl⟩

theorem Strong.opposite (r : Strong a b c) (w : width (part a S) ≤ 2)
    (d : 4 ≤ finrank F (part a S)) (sm : S.card ≤ 21) :
    4 ≤ finrank F (away b S) := by
  have fit : Fits a (part a S) S := inside_fit a S
  have h := r.wide4 fit sm w d
  have w' : width (part a S) = 2 := by
    by_contra k
    have := (r.cycle.cycle.thin fit (.inl (by omega))).2.2.2 d
    omega
  have l := r.five25 fit (.inl w)
  obtain ⟨T,t,p⟩ := trim fit
  have z := r.four (H:=part a S) (S:=T) (fun _ m => on_actual t ⟨_,m⟩) (.inl w) d
  have eq := eq_of_subset_of_card_le p (sm.trans z)
  subst T
  have := (r.gap t h w' (by omega) (by omega)).1
  omega

theorem Strong.opposite' (r : Strong a b c) (h : height (part c S) ≤ 2)
    (d : 4 ≤ finrank F (part c S)) (sm : S.card ≤ 21) :
    4 ≤ finrank F (away b S) := by
  change width (rev (away c Sᶜ)) ≤ 2 at h
  rw [rev_off] at h
  have y := r.back.opposite (S:=S) h (by
    rw [part,← rev_off,dim_rev]; exact d) sm
  rwa [←rev_off,dim_rev] at y
end

-- CutJoint
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

theorem Strong.no_live (r : Strong a b c) (s : S.card ≤ 21)
    (w : height (part c S) ≤ 2) (d : 4 ≤ finrank F (part c S)) :
    finrank F (part a S) = 0 := by
  have n := r.n
  have fit : Fits c (part c S) S := inside_fit c S
  have l := r.cycle.cycle.four fit (.inr w) d
  have v : 2 ≤ height (part c S) := by
    by_contra! h
    have := (r.cycle.thin fit (.inr (by omega))).2.2.2 d
    omega
  have full := r.opposite' w d s
  have y := (neighbour_caps r.exact.cycle.cycle fit).2
  have e := r.next.wide4 (off_fit b S) (by rw [card_compl]; omega) (by omega) full
  have t := (neighbour_caps r.exact.cycle (off_fit b S)).2
  unfold part
  have := (rectangle (away a Sᶜ)).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

theorem Strong.no_live' (r : Strong a b c) (s : S.card ≤ 21)
    (w : width (part a S) ≤ 2) (d : 4 ≤ finrank F (part a S)) :
    finrank F (part c S) = 0 := by
  have h := r.back.no_live s (by
    rw [part,← rev_off,height,rev_rev]; exact w)
    (by rw [part,← rev_off,dim_rev]; exact d)
  rw [part,←rev_off,dim_rev] at h
  exact h

namespace Pair
variable (f : Pair a b c u P S)
include f

theorem short_rank (r : Strong a b c) {J : Finset I} (j : Joint b P S J)
    (ne : J.Nonempty) (short : J.card ≤ 8) : loss a S J ≤ 2 := by
  obtain ⟨w,h,la,lc⟩ := j.losses f.exact f.nonzero f.supp f.dim ne
  have n := f.n
  have y := f.six
  have x := f.big
  have g := f.thirteen
  have l := card_union_of_disjoint j.disjoint
  have m := card_compl (S ∪ J)
  have lo := f.joint_bound j ne
  have cc := f.cycle.cycle.five25 (off_fit c (S ∪ J)) (.inr h)
  by_contra! big
  have k : (S ∪ J)ᶜ.card ≤ 21 := by omega
  have d : 4 ≤ finrank F (away c (S ∪ J)) := by omega
  have := r.no_live k (by rwa [part,compl_compl]) (by rwa [part,compl_compl])
  rw [part,compl_compl] at this
  omega

theorem not_eight (r : Strong a b c) {J : Finset I} (j : Joint b P S J)
    (eight : J.card = 8) : False := by
  have ne := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨w,h,la,lc⟩ := j.losses f.exact f.nonzero f.supp f.dim ne
  have n := f.n
  have y := f.six
  have x := f.big
  have g := f.thirteen
  have l := card_union_of_disjoint j.disjoint
  have m := card_compl (S ∪ J)
  have lo := f.short_rank r j ne eight.le
  have ac := f.five25 (off_fit a (S ∪ J)) (.inl w)
  have k : (S ∪ J)ᶜ.card ≤ 21 := by omega
  have d : 4 ≤ finrank F (away a (S ∪ J)) := by omega
  have := r.no_live' k (by rwa [part,compl_compl]) (by rwa [part,compl_compl])
  rw [part,compl_compl] at this
  omega

theorem seven_both (r : Strong a b c) {J : Finset I} (j : Joint b P S J)
    (seven : J.card = 7) :
    (S ∪ J)ᶜ.card = 22 ∧ finrank F (away a (S ∪ J)) = 4 ∧
      finrank F (away c (S ∪ J)) = 4 := by
  have ne := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨w,h,la,lc⟩ := j.losses f.exact f.nonzero f.supp f.dim ne
  have n := f.n
  have y := f.six
  have x := f.big
  have g := f.thirteen
  have l := card_union_of_disjoint j.disjoint
  have m := card_compl (S ∪ J)
  have lo := f.short_rank r j ne (by omega)
  have ac := f.five25 (off_fit a (S ∪ J)) (.inl w)
  have cc := f.cycle.cycle.five25 (off_fit c (S ∪ J)) (.inr h)
  by_cases k : (S ∪ J)ᶜ.card ≤ 21
  · have d : 4 ≤ finrank F (away a (S ∪ J)) := by omega
    have := r.no_live' k (by rwa [part,compl_compl]) (by rwa [part,compl_compl])
    rw [part,compl_compl] at this
    omega
  omega

end Pair
end

-- CutCore
section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

open Weak Weak.Fifteen Boundary
variable {I : Type} [Fintype I] {H K : Space} {a b c : M →ₗ[F] (I → F)} {u : V}
    {P : Submodule F V} {S T : Finset I}

open TableProof ShortFour

structure Core (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V)
    (S J : Finset I) (x : M) : Prop where
  env : Strong a b c
  pair : Pair a b c u P S
  member : x ∈ intoP P
  on : ∀ i, i ∈ J ↔ i ∉ S ∧ b x i ≠ 0
  seven : J.card = 7

def tail (S J : Finset I) := (S ∪ J)ᶜ

variable {J : Finset I} {x : M}

namespace Core
variable (g : Core a b c u P S J x)
include g

theorem joint : Joint b P S J := Joint.single g.member g.on

theorem len : (tail S J).card = 22 := (g.pair.seven_both g.env g.joint g.seven).1

theorem four : finrank F (part a (tail S J)) = 4 := by
  rw [part,tail,compl_compl]
  exact (g.pair.seven_both g.env g.joint g.seven).2.1

theorem other : finrank F (part c (tail S J)) = 4 := by
  rw [part,tail,compl_compl]
  exact (g.pair.seven_both g.env g.joint g.seven).2.2

omit g [Fintype I] in
theorem sub_alt [Fintype I] : part a (tail S J) ≤ away a S := by
  rw [part,tail,compl_compl]
  exact off_le a subset_union_left

theorem narrow : width (part a (tail S J)) = 2 := by
  have f : Fits a (part a (tail S J)) (tail S J) := inside_fit a _
  have w := (width_mono (sub_alt (J:=J) (S:=S))).trans g.pair.two.le
  by_contra bad
  have := (g.env.cycle.cycle.thin f (.inl (by omega))).2.2.2 g.four.ge
  rw [g.len] at this
  omega

theorem actual : IsSupport (a.domRestrict (part a (tail S J))) (tail S J) := by
  let T := tail S J
  obtain ⟨R,s,p⟩ := trim (inside_fit a T)
  have eq : part a T = part a R := le_antisymm
    (in_short (show Fits a (part a T) R from fun x hx => on_actual s ⟨x,hx⟩)) (part_le a p)
  have d : finrank F (part a T) = 4 := g.four
  have w : width (part a T) = 2 := g.narrow
  rw [eq] at d w
  have q : R = T := by
    have len : T.card = 22 := g.len
    by_contra ne
    have k := card_lt_card (ssubset_of_subset_of_ne p ne)
    have y := g.env.no_live' (S:=R) (by omega) w.le d.ge
    have z := g.env.four (H:=part a R) (inside_fit a R) (.inl w.le) d.ge
    have m : finrank F (part c T) = 4 := g.other
    unfold part at y m
    have t := grow_off c (compl_subset_compl.mpr p)
    rw [card_compl,card_compl] at t
    omega
  rw [q] at s
  exact s

theorem b_small : finrank F (away b (tail S J)) ≤ 3 := by
  have y := (neighbour_caps g.env.exact
    (H:=part a (tail S J)) (S:=tail S J) (inside_fit a _)).1
  have w := g.narrow
  have l := g.env.cycle.four (off_fit b (tail S J)) (.inr (by omega))
  rw [card_compl,g.len] at l
  have := g.env.n
  omega

end Core
end

-- CutCoreHeight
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

theorem tall : height (part a (tail S J)) = 4 := by
  let H := part a (tail S J)
  have f : Fits a H (tail S J) := inside_fit a _
  have h : 3 ≤ height H := by
    by_contra! sm
    have := g.env.cycle.cycle.no_square f g.narrow.le (by omega) g.four.ge
    rw [g.len] at this
    omega
  have cw := (neighbour_caps g.env.exact f).2
  have q := g.env.next.five21 (off_fit c (tail S J)) (by omega)
  have n := g.env.n
  have l := g.len
  have b' := g.b_small
  have d : finrank F H = 4 := g.four
  have w : width H = 2 := g.narrow
  unfold H part at d
  have t := q (size:=show (tail S J)ᶜ.card ≤ 21 by rw [card_compl]; omega)
  obtain ⟨k,price,r⟩ := flipped_rate (H:=H) (by exact le_trans (by decide) g.four.ge) w (by omega)
  have cost := actual_cost g.env.exact price g.actual
  have use := r.2.2.2.2.2.2.1 g.four.ge h
  have := (Eighteen.area H).2
  change height H = 4
  omega

theorem local_board : FullFive.Local a b c (part a (tail S J)) (tail S J) :=
  ⟨g.env.exact,g.env.n,g.narrow,g.actual⟩

theorem allowed_eq :
    echoes b (part a (tail S J)) (tail S J) =
      Binary.allowed (front a (part a (tail S J)) (tail S J)) (relations c (tail S J)) := by
  have d := g.local_board.dim
  have e := g.env.gap g.actual g.tall g.narrow g.four (by rw [g.len])
  have n := g.len
  have u := g.b_small
  exact Submodule.eq_of_le_of_finrank_le (echo_allowed g.local_board) (by omega)

theorem full_c : finrank F (away c (tail S J)) = 0 := by
  have y := (neighbour_caps g.env.exact g.local_board.fits).2
  have w := g.tall
  have := (rectangle (away c (tail S J))).trans (Nat.mul_le_mul_left _ (Eighteen.area _).2)
  omega

end Core
end

-- CutLift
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

theorem lifts {y : M} (m : y ∈ intoP P) (non : ∃ i ∈ tail S J, b y i ≠ 0) :
    5 ≤ ((tail S J).filter fun i => b y i ≠ 0).card := by
  let U := (tail S J).filter fun i => b y i ≠ 0
  let W := J.filter fun i => b y i ≠ 0
  have ne : U.Nonempty := by
    obtain ⟨i,mi,bi⟩ := non
    exact ⟨i,mem_filter.mpr ⟨mi,bi⟩⟩
  have dis : Disjoint U J := by
    apply disjoint_left.mpr
    intro i mi ni
    exact mem_compl.mp (mem_filter.mp mi).1 (mem_union_right _ ni)
  have t1 (i : I) : i ∈ U ∪ W ↔ i ∉ S ∧ b y i ≠ 0 := by
    by_cases j : i ∈ J
    · simp [W,j,U,tail,(g.on i).mp j |>.1]
    simp [U,W,tail,j]
  have t2 (i : I) : i ∈ U ∪ (J \ W) ↔ i ∉ S ∧ b (x+y) i ≠ 0 := by
    by_cases j : i ∈ J
    · obtain ⟨a,b'⟩ := (g.on i).mp j
      rcases binary_scalar (b y i) with e|e <;>
        simp [U,W,tail,j,a,e,(binary_scalar _).resolve_left b',show (1:F) + 1 = 0 by decide]
    by_cases l : i ∈ S
    · simp [U,W,tail,j,l]
    have n : b x i = 0 := of_not_not fun q => j ((g.on i).mpr ⟨l,q⟩)
    simp [U,W,tail,j,l,n]
  have test {y : M} {V : Finset I} (m : y ∈ intoP P) (s : Disjoint U V)
      (t : ∀ i, i ∈ U ∪ V ↔ i ∉ S ∧ b y i ≠ 0) :
      7 ≤ U.card + V.card ∧ U.card + V.card ≠ 8 := by
    have h := g.pair.distance m _ t (ne.mono subset_union_left)
    have q := g.pair.not_eight g.env (Joint.single m t)
    rw [card_union_of_disjoint s] at h q
    rw [g.pair.thirteen] at h
    exact ⟨by omega,q⟩
  have sub : W ⊆ J := filter_subset _ _
  have k := test m (dis.mono_right sub) t1
  have l := test ((intoP P).add_mem g.member m) (dis.mono_right sdiff_subset) t2
  rw [card_sdiff_of_subset sub] at l
  have := g.seven
  have := card_le_card sub
  change 5 ≤ U.card
  omega

theorem distance (y : tail S J → F)
    (m : y ∈ Binary.allowed (front a (part a (tail S J)) (tail S J)) (relations c (tail S J)))
    (n : y ≠ 0) (U) (on : onSet U y) : 5 ≤ U.card := by
  rw [← g.allowed_eq] at m
  obtain ⟨w,rfl⟩ := m
  let z := pack (part a (tail S J)) w
  have p : z ∈ intoP P := by
    rw [← g.pair.packed sub_alt g.narrow]
    exact LinearMap.mem_range_self _ _
  have h := g.lifts p (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp n
    exact ⟨i.val,i.property,hi⟩)
  apply (h.trans (card_le_card ?_)).trans (card_image_le (f:=Subtype.val))
  intro i hi
  obtain ⟨m,q⟩ := mem_filter.mp hi
  exact mem_image.mpr ⟨⟨i,m⟩,of_not_not fun r => q (on _ r),rfl⟩

end Core
end

end Audit43.Binary.Eight.Early.Edge
end
