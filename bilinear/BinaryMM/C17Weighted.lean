import BinaryMM.C16Local

/-!
# 17. Weighted counts and the global inequality
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.NinePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset Coverage Geo RowEnd

-- NinePriceBits
/-! Count selected points by reducing a sparse bit mask modulo the lane radix minus one. -/
section
private theorem lane_mod (v n : ℕ) :
    (∑ k ∈ range n, lane 64 k v) % 18446744073709551615 + v / 18446744073709551616^n % 18446744073709551615 ≡ v [MOD 18446744073709551615] := by
  induction n with
  | zero => simp [Nat.ModEq]
  | succ n ih =>
    rw [sum_range_succ,lane_eq,pow_succ 18446744073709551616,← Nat.div_div_eq_div_mul]
    norm_num at *
    unfold Nat.ModEq at *
    generalize ∑ k ∈ range n, lane 64 k v = a at *
    generalize v / 18446744073709551616^n = b at *
    omega

set_option exponentiation.threshold 512 in
theorem pop_eq (m : ℕ) :
    pop m = ∑ k ∈ range 512, (m.testBit (64*k)).toNat := by
  let v := m &&& stripe 64 9
  have lim : v < 18446744073709551616^512 := by
    have t := (show v ≤ stripe 64 9 from Nat.and_le_right).trans_lt (stripe_lt 64 9 (by decide))
    rw [pow_mul] at t
    exact t
  have a := lane_mod v 512
  rw [Nat.div_eq_of_lt lim,Nat.zero_mod,add_zero,Nat.ModEq,Nat.mod_mod] at a
  have step (k) (hk : k ∈ range 512) : lane 64 k v = (m.testBit (64*k)).toNat := by
    have h : k < 2^9 := mem_range.mp hk
    have t (j : ℕ) (p : 0 < j) (q : j < 64) : v.testBit (64*k+j) = false := by
      rw [show v = m &&& stripe 64 9 from rfl,Nat.testBit_and,stripe_other _ _ _ _ p q h,Bool.and_false]
    rw [lane_bits _ _ _ t (by decide),show v = m &&& stripe 64 9 from rfl,Nat.testBit_and,
      stripe_at 64 9 k (by decide) h,Bool.and_true]
  have b := sum_le_sum (s:=range 512) fun k _ => (show (m.testBit (64*k)).toNat ≤ 1 by
    cases m.testBit (64*k) <;> decide)
  rw [sum_const,smul_eq_mul,mul_one,card_range] at b
  rw [sum_congr rfl step,Nat.mod_eq_of_lt (b.trans_lt (by decide : 512 < 18446744073709551615))] at a
  exact a.symm

def points (m : ℕ) : Finset Nine :=
  univ.filter fun x => m.testBit (64*key x) = true

theorem mem_points (m : ℕ) (x : Nine) : x ∈ points m ↔ m.testBit (64*key x) = true := by
  simp [points]

theorem pop_card (m : ℕ) : pop m = (points m).card := by
  rw [pop_eq,points,← Nat.cast_id (card _),← sum_boole,sum_by_key]
  apply sum_congr rfl
  intro k hk
  rw [key_unpack (mem_range.mp hk)]
  cases m.testBit (64*k) <;> decide
end

-- NinePriceLayers
/-! Each layer costs at most the lesser of its rank-three count and the cap size. -/
section
def rank (h l : ℕ) (x : Nine) : ℕ := byMasks h l (64*key x)

def point (m : ℕ) (x : Nine) : ℤ := if x ∈ points m then 1 else 0

def combined (L : List ℕ) (x : Nine) : ℤ := (L.map (fun m => point m x)).sum

theorem combined_nonneg (L : List ℕ) (x : Nine) : 0 ≤ combined L x := by
  apply List.sum_nonneg
  intro y h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
  unfold point
  split <;> decide

theorem point_cap (h l k m : ℕ) :
    Cap (point m) (fun x => rank h l x = 3) k (loss h l k m) := by
  intro A sub size
  let U := A.filter (fun x => x ∈ points m)
  have inc : U ⊆ points (m &&& (h &&& l)) := by
    intro x mem
    obtain ⟨hx,b⟩ := mem_filter.mp mem
    have d := sub x hx
    rw [mem_points,Nat.testBit_and,Nat.testBit_and,(mem_points _ _).mp b,Bool.true_and]
    unfold rank byMasks digit at d
    cases a : h.testBit (64*key x) <;> cases c : l.testBit (64*key x) <;>
      simp only [a,c] at d ⊢ <;> first | rfl | contradiction
  have u : U.card ≤ k := (card_le_card (filter_subset _ _)).trans size
  unfold point loss
  rw [sum_boole,pop_card]
  exact le_min (Int.ofNat_le.mpr u) (Int.ofNat_le.mpr (card_le_card inc))

theorem combined_cap (h l k : ℕ) (L : List ℕ) :
    Cap (combined L) (fun x => rank h l x = 3) k (L.map (loss h l k)).sum := by
  intro A sub size
  induction L with
  | nil => simp [combined]
  | cons m L ih =>
    have eq (x) : combined (m :: L) x = point m x + combined L x := rfl
    rw [List.map_cons,List.sum_cons]
    simp only [eq,sum_add_distrib]
    exact add_le_add (point_cap h l k m A sub size) ih

theorem point10 (h l m : ℕ) : cost10 h l m = ∑ x, point m x * baseAt (rank h l x) := by
  simp only [cost10,pop_eq,Nat.cast_sum,mul_sum,← sum_add_distrib,sum_by_key]
  apply sum_congr rfl
  intro k hk
  simp only [point,mem_points,rank,byMasks,key_unpack (mem_range.mp hk),Nat.testBit_and,digit]
  cases m.testBit (64*k) <;> cases h.testBit (64*k) <;> cases l.testBit (64*k) <;> decide

theorem point11 (h l m : ℕ) : cost11 h l m = ∑ x, point m x * laterBase (rank h l x) := by
  simp only [cost11,cost10,pop_eq,Nat.cast_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,sum_by_key]
  apply sum_congr rfl
  intro k hk
  simp only [point,mem_points,rank,byMasks,key_unpack (mem_range.mp hk),Nat.testBit_and,digit]
  cases m.testBit (64*k) <;> cases h.testBit (64*k) <;> cases l.testBit (64*k) <;> decide

theorem combined_cost (L : List ℕ) (C : ℕ → ℤ) (a : Nine → ℤ)
    (c : ∀ m, C m = ∑ x, point m x * a x) :
    (L.map C).sum = ∑ x, combined L x * a x := by
  induction L with
  | nil => simp [combined]
  | cons m L ih =>
    have eq (x) : combined (m :: L) x = point m x + combined L x := rfl
    simp only [List.map_cons,List.sum_cons,c,ih,eq,add_mul,sum_add_distrib]
end

-- NinePricePieces
/-! Verify each ruling subspace and combine weights of repeated subspaces. -/
section
def Piece.set (s : Piece) : Finset Nine := s.xs.toFinset.image unpack

theorem Piece.props {s : Piece} {h l : ℕ} (p : s.ok h l = true) :
    s.xs.Nodup ∧ (s.xs.length = 3 ∨ s.xs.length = 7 ∨ s.xs.length = 15) ∧
    ∀ i ∈ s.xs, (0 < i ∧ i < 512) ∧ h.testBit (64*i) = false ∧ l.testBit (64*i) = true ∧
      ∀ j ∈ s.xs, i = j ∨ (i ^^^ j) ∈ s.xs := by
  simpa only [Piece.ok,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,
    List.all_eq_true,Bool.not_eq_true',List.contains_iff_mem,and_assoc,or_assoc] using p

theorem Piece.mem {s : Piece} {h l : ℕ} (p : s.ok h l = true) (x : Nine) :
    x ∈ s.set ↔ key x ∈ s.xs := by
  simp only [Piece.set,mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨i,t,rfl⟩
    rwa [key_unpack ((Piece.props p).2.2 _ t).1.2]
  exact fun a => ⟨_,a,unpack_key _⟩

theorem Piece.card {s : Piece} {h l : ℕ} (p : s.ok h l = true) :
    s.set.card = s.xs.length := by
  have b (i) (m : i ∈ s.xs.toFinset) := ((Piece.props p).2.2 i (List.mem_toFinset.mp m)).1.2
  rw [Piece.set,card_image_of_injOn (fun i hi j hj => unpack_inj (b _ hi) (b _ hj)),
    List.toFinset_card_of_nodup (Piece.props p).1]

theorem Piece.kind {s : Piece} {h l : ℕ} (p : s.ok h l = true) :
    Kind (rank h l) s.set := by
  obtain ⟨_,c,t⟩ := Piece.props p
  refine ⟨⟨?_,?_⟩,by rw [Piece.card p]; exact c,?_⟩
  · rw [Piece.mem p,key_zero]
    intro m
    exact Nat.lt_irrefl _ (t _ m).1.1
  · intro x mx y my n
    rw [Piece.mem p,key_add]
    apply ((t _ ((Piece.mem p _).mp mx)).2.2.2 _ ((Piece.mem p _).mp my)).resolve_left
    intro e
    exact n (by simpa only [unpack_key] using congrArg unpack e)
  intro x m
  obtain ⟨_,a,b,_⟩ := t _ ((Piece.mem p _).mp m)
  simp only [rank,byMasks,digit,a,b]
  decide

def parts (L : List Piece) : Finset (Finset Nine) := (L.map Piece.set).toFinset

def fees (L : List Piece) (S : Finset Nine) : ℤ :=
  ((L.map (fun s => if S = s.set then s.w else 0)).sum : ℕ)

theorem aggregate_in (S : Finset (Finset Nine)) (L : List Piece) (f : Finset Nine → ℤ)
    (sub : ∀ s ∈ L, s.set ∈ S) :
    (∑ A ∈ S, fees L A * f A) = (L.map (fun s => (s.w:ℤ) * f s.set)).sum := by
  induction L with
  | nil => simp [fees]
  | cons s L ih =>
    have eq (A) : fees (s::L) A = (if A = s.set then (s.w:ℤ) else 0) + fees L A := by
      simp [fees,apply_ite]
    simp only [eq,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
      ite_eq_left (sub s List.mem_cons_self),List.map_cons,List.sum_cons]
    rw [ih (fun x m => sub x (List.mem_cons_of_mem _ m))]

theorem aggregate (L : List Piece) (f : Finset Nine → ℤ) :
    (∑ A ∈ parts L, fees L A * f A) = (L.map (fun s => (s.w:ℤ) * f s.set)).sum :=
  aggregate_in _ L f (fun s m => List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,m,rfl⟩))

theorem Offer.props {o : Offer} {h l : ℕ} (p : o.ok h l = true) :
    (∀ s ∈ o.pieces, s.ok h l = true) ∧
    o.layers.length + (o.pieces.map Piece.w).sum < 2^52 := by
  simpa only [Offer.ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] using p

def bid {o : Offer} {h l : ℕ} (p : o.ok h l = true) : Bid (rank h l) where
  p := combined o.layers
  nonneg := combined_nonneg o.layers
  A := parts o.pieces
  z := fees o.pieces
  subspaces S m := by
    obtain ⟨s,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
    exact Piece.kind ((Offer.props p).1 s t)
  good _ _ := Int.natCast_nonneg _

theorem fees_cost {o : Offer} {h l : ℕ} (p : o.ok h l = true) :
    (∑ A ∈ parts o.pieces, fees o.pieces A * due A.card) = (o.pieces.map Piece.cost).sum := by
  rw [aggregate o.pieces (fun A => due A.card)]
  congr 1
  apply List.map_congr_left
  intro s m
  rw [Piece.card ((Offer.props p).1 s m)]
  rfl

theorem demand10 {o : Offer} {h l : ℕ} (p : o.ok h l = true) :
    (bid p).demand baseAt (1*(o.layers.map (loss h l 11)).sum) = o.value10 h l := by
  unfold Bid.demand Offer.value10
  rw [one_mul,combined_cost _ _ _ (point10 h l),← fees_cost p]
  rfl

theorem demand11 {o : Offer} {h l : ℕ} (p : o.ok h l = true) :
    (bid p).demand laterBase (2*(o.layers.map (loss h l 14)).sum) = o.value11 h l := by
  unfold Bid.demand Offer.value11
  rw [combined_cost _ _ _ (point11 h l),← fees_cost p]
  rfl
end

-- NinePricePack
/-! A padded vector in the ten-coordinate Walsh routine gives one packed transform for the complete offer. -/
section
def pad (k : ℕ) (f : Nine → ℤ) : ℤ := if k < 512 then f (unpack k) else 0

theorem layer_lane (m k : ℕ) :
    lane 64 k (m &&& stripe 64 9) ≤ 1 ∧
    (lane 64 k (m &&& stripe 64 9) : ℤ) = pad k (point m) := by
  have e (j) (p : 0 < j) (q : j < 64) :
      (m &&& stripe 64 9).testBit (64*k+j) = false := by
    have t : (stripe 64 9).testBit (64*k+j) = false :=
      Bool.eq_false_iff.mpr fun a => p.ne' ((stripeBuild_bit 64 9 9 k j q).mp a).2.1
    rw [Nat.testBit_and,t,Bool.and_false]
  rw [lane_bits _ _ _ e (by decide),Nat.testBit_and,pad]
  by_cases d : k < 512
  · rw [stripe_at 64 9 _ (by decide) d,Bool.and_true,ite_eq_left d]
    simp only [point,mem_points,key_unpack d]
    cases m.testBit (64*k) <;> decide
  have out : (stripe 64 9).testBit (64*k) = false :=
    Bool.eq_false_iff.mpr fun a => d ((stripeBuild_bit 64 9 9 k 0 (by decide)).mp a).1
  rw [ite_eq_right d,out,Bool.and_false]
  decide

def indicator (xs : List ℕ) := (xs.map (fun i => 1 <<< (64*i))).sum

theorem ind_lane (xs : List ℕ) (nd : xs.Nodup) :
    ∀ k < 1024, lane 64 k (indicator xs) = if k ∈ xs then 1 else 0 := by
  induction xs with
  | nil => simp [indicator,lane_eq]
  | cons x xs ih =>
    rw [List.nodup_cons] at nd
    have tail := ih nd.2
    have bound (k : ℕ) (hk : k < 1024) :
        lane 64 k (1 <<< (64*x)) + lane 64 k (indicator xs) < 2^64 := by
      rw [lane_bit (by decide),tail k hk]
      split_ifs <;> decide
    intro k hk
    change lane 64 k ((1 <<< (64*x)) + indicator xs) = _
    rw [lane_add bound k hk,lane_bit (by decide),tail k hk]
    by_cases e : k = x
    · subst k; simp [nd.1]
    simp [e]

def Piece.contribution (s : Piece) (x : Nine) : ℤ := s.w * (if x ∈ s.set then 1 else 0)

theorem piece_lane {s : Piece} {h l : ℕ} (p : s.ok h l = true) (b : s.w < 2^64)
    (k : ℕ) (hk : k < 1024) :
    lane 64 k s.pack ≤ s.w ∧ (lane 64 k s.pack : ℤ) = pad k s.contribution := by
  have t := ind_lane _ (Piece.props p).1
  have mul (i : ℕ) (hi : i < 1024) :
      s.w * lane 64 i (indicator s.xs) < 2^64 := by
    rw [t _ hi]
    split
    · simpa
    · simp
  change lane 64 k (s.w * indicator s.xs) ≤ _ ∧ (lane 64 k (s.w * indicator s.xs) : ℤ) = _
  rw [lane_mul mul k hk,t _ hk,pad]
  by_cases d : k < 512
  · rw [ite_eq_left d]
    simp only [Piece.contribution,Piece.mem p,key_unpack d]
    split <;> simp
  have miss : k ∉ s.xs := fun a => d ((Piece.props p).2.2 _ a).1.2
  simp [miss,d]

theorem sum_lanes {X : Type} (L : List X) (u c : X → ℕ) (f : X → Nine → ℤ)
    (small : (L.map c).sum < 2^64)
    (each : ∀ t ∈ L, ∀ k < 1024, lane 64 k (u t) ≤ c t ∧
      (lane 64 k (u t) : ℤ) = pad k (f t)) (k : ℕ) (hk : k < 1024) :
    lane 64 k (L.map u).sum ≤ (L.map c).sum ∧
    (lane 64 k (L.map u).sum : ℤ) = pad k (fun x => (L.map (fun t => f t x)).sum) := by
  have b (t) (m : t ∈ L) (i) (hi : i < 1024) := (each t m i hi).1
  refine ⟨lane_sum_le L _ _ b small _ hk,?_⟩
  rw [lane_sum L _ _ b small _ hk,Nat.cast_list_sum,List.map_map]
  have e := List.map_congr_left (l:=L) (fun t m => (each t m k hk).2)
  rw [Function.comp_def,e]
  by_cases d : k < 512 <;> simp [pad,d]

theorem load_fees (L : List Piece) (x : Nine) :
    FourSpace.load (parts L) (fees L) x = (L.map (fun s => s.contribution x)).sum := by
  unfold Piece.contribution FourSpace.load
  rw [← aggregate L (fun A => if x ∈ A then 1 else 0)]
  apply sum_congr rfl
  intro A _
  by_cases m : x ∈ A <;> simp [m]

theorem packed {o : Offer} {h l : ℕ} (p : o.ok h l = true) :
    Stores o.pack (2^52) (fun x => pad (Coverage.key x) (bid p).total) := by
  obtain ⟨ok,b⟩ := Offer.props p
  have z : (o.layers.map (fun _ => 1 : ℕ → ℕ)).sum = o.layers.length := by
    simp [List.map_const',List.sum_replicate]
  have layers := sum_lanes o.layers (fun m => m &&& stripe 64 9) (fun _ => 1) point
    (by omega) (fun m _ k _ => layer_lane m k)
  rw [z] at layers
  have pieces := sum_lanes o.pieces Piece.pack Piece.w Piece.contribution
    (by omega) (fun s m => piece_lane (ok _ m)
      (lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.mpr ⟨s,m,rfl⟩)) (by omega)))
  have bias (k : ℕ) (hk : k < 1024) := const64 (by decide : 2^52 < (2:ℕ)^64) k hk
  have bound (k : ℕ) (hk : k < 1024) : lane 64 k (2^52 * stripe 64 10) +
      lane 64 k (o.layers.map (fun m => m &&& stripe 64 9)).sum < 2^64 := by
    rw [bias _ hk]
    have := (layers _ hk).1
    omega
  have step (k : ℕ) (hk : k < 1024) :
      lane 64 k (2^52 * stripe 64 10 + (o.layers.map (fun m => m &&& stripe 64 9)).sum) +
      lane 64 k (o.pieces.map Piece.pack).sum < 2*2^52 := by
    rw [lane_add bound _ hk,bias _ hk]
    have := (layers _ hk).1
    have := (pieces _ hk).1
    omega
  have fit (k) (hk : k < 1024) := (step k hk).trans (by decide : 2*2^52 < (2:ℕ)^64)
  constructor
  · intro k hk
    rw [Offer.pack,lane_add fit _ hk]
    exact step _ hk
  intro x
  have hk := Coverage.key_lt x
  rw [Offer.pack,lane_add fit _ hk,lane_add bound _ hk,bias _ hk,Nat.cast_add,Nat.cast_add,
    (layers _ hk).2,(pieces _ hk).2]
  unfold Bid.total
  simp only [bid,combined,load_fees,pad]
  split <;> ring
end

-- NinePriceWalsh
/-! Padding the point vector by zeros leaves every original Walsh coefficient unchanged. -/
section
theorem freq9 (k i : ℕ) (hk : k < 512) :
    Coverage.frequency (Coverage.unpack k) (Coverage.unpack i) = frequency (unpack k) (unpack i) := by
  have d : digit 9 k = 0 := (digit_nul _ _).mp (Nat.testBit_lt_two_pow hk)
  rw [Coverage.frequency_eval,frequency_eval,Fin.sum_univ_castSucc]
  change _ + digit 9 k * digit 9 i = _
  rw [d,zero_mul,add_zero]
  rfl

theorem pad_walsh (f : Nine → ℤ) (k : ℕ) (hk : k < 512) :
    walsh (fun x => pad (Coverage.key x) f) (Coverage.frequency (Coverage.unpack k)) =
      walsh f (frequency (unpack k)) := by
  simp only [walsh,pad,ite_mul,zero_mul,← sum_filter]
  apply sum_bij (fun x _ => unpack (Coverage.key x)) (fun _ _ => mem_univ _)
  · intro x m y n eq
    have a := unpack_inj (mem_filter.mp m).2 (mem_filter.mp n).2 eq
    simpa only [Coverage.unpack_key] using congrArg Coverage.unpack a
  · intro y _
    have q : key y < 1024 := (key_lt y).trans (by decide)
    refine ⟨Coverage.unpack (key y),?_,?_⟩
    · simp [Coverage.key_unpack q,key_lt]
    rw [Coverage.key_unpack q,unpack_key]
  intro x _
  rw [← freq9 k _ hk,Coverage.unpack_key]

theorem at_lane {o : Offer} {h l : ℕ} (p : o.ok h l = true) (k : ℕ) (hk : k < 512) :
    coefficient (walsh64 o.pack) k = walsh (bid p).total (frequency (unpack k)) := by
  have t := (walsh_stores (packed p)).2 (Coverage.unpack k)
  dsimp only at t
  rw [Coverage.key_unpack (show k < 1024 by omega),pad_walsh _ k hk] at t
  rw [coefficient,t]
  push_cast
  ring

theorem total_eq {o : Offer} {h l : ℕ} (p : o.ok h l = true) :
    o.total = ∑ x, (bid p).total x := by
  rw [Offer.total,at_lane p 0 (by decide),unpack_zero,
    show frequency 0 = 0 by simp [frequency],walsh_zero]

theorem floor_all {o : Offer} {h l b : ℕ} (p : o.ok h l = true) (v : o.floor b = true) :
    ∀ L, -(b:ℤ) ≤ walsh (bid p).total L := by
  intro L
  obtain ⟨x,rfl⟩ := frequency_all L
  have hk := key_lt x
  have e := at_lane p _ hk
  rw [unpack_key] at e
  rw [← e]
  exact lower_guard v (walsh_stores (packed p)).1 _ (by omega)

def NoPrice (r : Nine → ℕ) (N : ℕ) (base : ℕ → ℤ) (k : ℕ) (scale : ℤ) : Prop :=
  ∀ (I : Type) [Fintype I] (g : Nine →ₗ[F] (I → F)) (s : Finset I),
    s.card + 1 ≤ N → (∀ x, onSet s (g x)) →
    PlaneBounds r (Fixed.half g) → Prices r base k scale (Fixed.half g) → False

def Reject (r : Nine → ℕ) := NoPrice r 33 baseAt 11 1 ∧ NoPrice r 32 laterBase 14 2

theorem ranks_eq (g : Grid) :
    (fun x => rho (chart9 g x)) = rank (high (g.expand 64).row) (low (g.expand 64).row) := by
  funext x
  have e := rank_at g (key x) (key_lt x)
  rw [unpack_key] at e
  exact e

theorem direct (g : Grid) (o : Offer) (b : ℕ) (test : passes g o b = true) :
    Reject fun x => rho (chart9 g x) := by
  rw [ranks_eq]
  simp only [passes,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at test
  obtain ⟨p,v,t,u⟩ := test
  constructor
  · intro I inst f s size fit _ pay
    have z := pay.basic (bid p) (combined_cap _ _ _ _) s fit 33 size _ (floor_all p v)
    rw [demand10 p,← total_eq p,sub_neg_eq_add] at z
    exact (not_lt_of_ge z) t
  intro I inst f s size fit _ pay
  have z := pay.basic (bid p) (combined_cap _ _ _ _) s fit 32 size _ (floor_all p v)
  rw [demand11 p,← total_eq p,sub_neg_eq_add] at z
  exact (not_lt_of_ge z) u
end

-- NinePriceSplit
/-! Split on the active columns of a union of ruling triples. A single triple supplies the weaker bound of twenty-eight. -/
section
def region (T : List Piece) := (parts T).biUnion id

def triples (h l : ℕ) (T : List Piece) : Bool :=
  decide (0 < T.length) && T.all (fun s => s.ok h l && s.xs.length == 7)

def off (k : ℕ) (s : Piece) : Bool :=
  s.xs.all fun i => !(maskPart 64 k 9).testBit (64*i)

def exempt (T : List Piece) (k : ℕ) := T.all (off k)
def barred (T : List Piece) (k : ℕ) := T.any (off k) && !exempt T k

def exceptAt (o : Offer) (b : ℕ) (check : ℕ → Bool) : Bool :=
  let v := walsh64 o.pack
  (List.range 512).all fun k => decide (-(b:ℤ) ≤ coefficient v k) || check k

theorem triple_ok {T : List Piece} {h l : ℕ} (p : triples h l T = true)
    {s : Piece} (m : s ∈ T) : s.ok h l = true ∧ tripleIn (rank h l) (region T) s.set := by
  simp only [triples,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at p
  obtain ⟨a,b⟩ := p.2 _ m
  refine ⟨a,?_,Piece.kind a,(Piece.card a).trans b⟩
  have i : s.set ∈ parts T := List.mem_toFinset.mpr (List.mem_map.mpr ⟨s,m,rfl⟩)
  exact fun x hx => mem_biUnion.mpr ⟨s.set,i,hx⟩

theorem off_iff {s : Piece} {h l : ℕ} (p : s.ok h l = true) (k : ℕ) :
    off k s = true ↔ idle s.set (frequency (unpack k)) := by
  simp only [off,List.all_eq_true,Bool.not_eq_true',digit_nul]
  constructor
  · intro z x m
    obtain ⟨i,t,rfl⟩ := mem_image.mp m
    have a := List.mem_toFinset.mp t
    rw [← at_mask k i ((Piece.props p).2.2 _ a).1.2]
    exact z _ a
  intro z i m
  rw [at_mask k i ((Piece.props p).2.2 _ m).1.2]
  exact z _ (mem_image.mpr ⟨_,List.mem_toFinset.mpr m,rfl⟩)

theorem exempt_iff {T : List Piece} {h l : ℕ} (p : triples h l T = true) (k : ℕ) :
    exempt T k = true ↔ idle (region T) (frequency (unpack k)) := by
  rw [exempt,List.all_eq_true]
  constructor
  · intro z x m
    obtain ⟨A,d,hx⟩ := mem_biUnion.mp m
    obtain ⟨s,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp d)
    exact (off_iff (triple_ok p t).1 k).mp (z _ t) x hx
  intro z s t
  apply (off_iff (triple_ok p t).1 k).mpr
  exact fun x hx => z x ((triple_ok p t).2.1 hx)

theorem barred_false {T : List Piece} {h l : ℕ} (p : triples h l T = true) (k : ℕ)
    (a : ∀ A, tripleIn (rank h l) (region T) A → idle A (frequency (unpack k)) →
      idle (region T) (frequency (unpack k))) : barred T k ≠ true := by
  simp only [barred,Bool.and_eq_true,List.any_eq_true,Bool.not_eq_true',ne_eq]
  rintro ⟨⟨s,t,e⟩,n⟩
  have bad := (exempt_iff p k).mpr
    (a _ (triple_ok p t).2 ((off_iff (triple_ok p t).1 k).mp e))
  rw [n] at bad
  contradiction

theorem except_ok {o : Offer} {h l b : ℕ} (p : o.ok h l = true)
    {check : ℕ → Bool} (test : exceptAt o b check = true) (k : ℕ) (hk : k < 512)
    (good : check k ≠ true) : -(b:ℤ) ≤ walsh (bid p).total (frequency (unpack k)) := by
  simp only [exceptAt,List.all_eq_true,List.mem_range,Bool.or_eq_true,decide_eq_true_eq] at test
  rw [← at_lane p _ hk]
  exact (test k hk).resolve_right good

theorem strong_large {o : Offer} {h l b : ℕ} (p : o.ok h l = true)
    {T : List Piece} (q : triples h l T = true) (test : exceptAt o b (exempt T) = true) :
    ∀ L, ¬ idle (region T) L → -(b:ℤ) ≤ walsh (bid p).total L := by
  intro L
  obtain ⟨x,rfl⟩ := frequency_all L
  rw [← unpack_key x]
  exact fun a => except_ok p test _ (key_lt x) (fun e => a ((exempt_iff q _).mp e))

theorem strong_small {o : Offer} {h l b : ℕ} (p : o.ok h l = true)
    {T : List Piece} (q : triples h l T = true) (test : exceptAt o b (barred T) = true) :
    ∀ L, (∀ A, tripleIn (rank h l) (region T) A → idle A L → idle (region T) L) →
      -(b:ℤ) ≤ walsh (bid p).total L := by
  intro L
  obtain ⟨x,rfl⟩ := frequency_all L
  rw [← unpack_key x]
  exact fun a => except_ok p test _ (key_lt x) (barred_false q _ a)

def fork (g : Grid) (T : List Piece) (o u : Offer) (B b c : ℕ) : Bool :=
  let h := high (g.expand 64).row
  let l := low (g.expand 64).row
  triples h l T && o.ok h l && u.ok h l &&
    decide (b ≤ B) && o.floor B && exceptAt o b (exempt T) && exceptAt u c (barred T) &&
    decide (33*(o.total+B) - 29*((B:ℤ)-b) < 4*o.value10 h l) &&
    decide (32*(o.total+B) - 28*((B:ℤ)-b) < 4*o.value11 h l) &&
    decide (33*(u.total+c) < 4*u.value10 h l)

theorem split_ok (g : Grid) (T : List Piece) (o u : Offer) (B b c : ℕ)
    (test : fork g T o u B b c = true) : Reject fun x => rho (chart9 g x) := by
  rw [ranks_eq]
  simp only [fork,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at test
  obtain ⟨q,p,pu,le,v,L,S,ten,eleven,small⟩ := test
  have lo : -(B:ℤ) ≤ -(b:ℤ) := by omega
  constructor
  · intro I inst f s size fit planes pay
    by_cases d : (active s f (region T)).card ≤ 28
    · have z := pay.small_block (bid pu) (combined_cap _ _ _ _) fit 33 size planes _
        d _ (strong_small pu q S)
      rw [demand10 pu,← total_eq pu,sub_neg_eq_add] at z
      exact (not_lt_of_ge z) small
    have z := pay.large_block (bid p) (combined_cap _ _ _ _) fit 33 29 size
      (region T) (by omega) _ _ lo (floor_all p v) (strong_large p q L)
    rw [demand10 p,← total_eq p,sub_neg_eq_add,neg_sub_neg] at z
    exact (not_lt_of_ge z) ten
  intro I inst f s size fit planes pay
  have len : 0 < T.length := of_decide_eq_true (Bool.and_eq_true_iff.mp q).1
  obtain ⟨t,m⟩ := List.exists_mem_of_length_pos len
  obtain ⟨inc,kind,card⟩ := (triple_ok q m).2
  have d := (kind.triple_active card s fit planes).trans (card_le_card (active_sub inc))
  have z := pay.large_block (bid p) (combined_cap _ _ _ _) fit 32 28 size
    (region T) d _ _ lo (floor_all p v) (strong_large p q L)
  rw [demand11 p,← total_eq p,sub_neg_eq_add,neg_sub_neg] at z
  exact (not_lt_of_ge z) eleven
end

end Audit43.Binary.Eight.NinePrice
end

noncomputable section
namespace Audit43.Binary.Eight.NinePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Coverage Geo RowEnd

-- NinePriceData0
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def grid_1_2_16 : Grid := ⟨⟨0,0,32⟩,⟨0,4,64⟩,⟨1,8,128⟩,⟨2,16,256⟩⟩

theorem ok_1_2_16 : Reject fun x => rho (chart9 grid_1_2_16 x) :=
  direct grid_1_2_16
  ⟨[0xe6eaece006caac60e6eaece060606060e6eaece0c60a6ca0e6eaece0a0a0a0a0e6eaece0a66a0cc0e6eaece0c0c0c0c0e6eaece066aacc00e6eaece000000000,
    0x6caac60000000006060606000000000c60a6ca000000000a0a0a0a000000000a66a0cc000000000c0c0c0c00000000066aacc000000000000000000].map (expand 9),
    [⟨2,[8,16,24]⟩, ⟨2,[8,128,136]⟩, ⟨2,[16,256,272]⟩, ⟨2,[24,384,408]⟩, ⟨1,[128,256,384]⟩, ⟨2,[136,272,408]⟩, ⟨3,[32,64,96,128,160,192,224,256,288,320,352,384,416,448,480]⟩]⟩ 18 (by decide +kernel)

def grid_1_2_20 : Grid := ⟨⟨0,1,32⟩,⟨0,4,64⟩,⟨1,8,128⟩,⟨2,16,256⟩⟩

theorem ok_1_2_20 : Reject fun x => rho (chart9 grid_1_2_20 x) :=
  direct grid_1_2_20
  ⟨[0x4ecaee6aaeeaaeeae4e8eee262626262ce4a6eeaeeaaeeaaece0e6eaaaaaaaaaee6a4ecaaeeaaeeaeee2e4e8c8c8c8c86eeace4aeeaaeeaae6eaece000000000,
    0x4ecaee6aaeeaaeeae4e8eee262626262ce4a6eeaeeaaeeaaece0e6eaaaaaaaaaee6a4ecaaeeaaeeaeee2e4e8c8c8c8c86eeace4aeeaaeeaae6eaece000000000,
    0x44c0e4600440044044484e4262626262c44064e0440044004c40464aaaaaaaaae46044c0044004404e424448c8c8c8c864e0c44044004400464a4c4000000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨2,[4,16,20]⟩, ⟨1,[4,24,28]⟩, ⟨1,[4,64,68]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,20,28]⟩, ⟨1,[8,128,136]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,20,24]⟩, ⟨1,[12,192,204]⟩, ⟨3,[16,256,272]⟩, ⟨1,[20,320,340]⟩, ⟨1,[24,384,408]⟩, ⟨1,[28,448,476]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨1,[68,136,204]⟩, ⟨2,[68,272,340]⟩, ⟨1,[68,408,476]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨2,[136,272,408]⟩, ⟨1,[136,340,476]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨2,[204,272,476]⟩, ⟨1,[204,340,408]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 40 (by decide +kernel)

def grid_1_2_24 : Grid := ⟨⟨0,2,32⟩,⟨0,4,64⟩,⟨1,8,128⟩,⟨2,16,256⟩⟩

theorem ok_1_2_24 : Reject fun x => rho (chart9 grid_1_2_24 x) :=
  direct grid_1_2_24
  ⟨[0x2eeeac6cceceecece2eee8e464646464ee2e6cacceceececeee2e4e8a8a8a8a8ae6e2ceceeeecccceae6e0eccccccccc6eaeec2ceeeecccce6eaece000000000,
    0x2eeeac6cceceecece2eee8e464646464ee2e6cacceceececeee2e4e8a8a8a8a8ae6e2ceceeeecccceae6e0eccccccccc6eaeec2ceeeecccce6eaece000000000,
    0x22e2a06002022020222e282464646464e22260a0020220202e222428a8a8a8a8a26220e0222200002a26202ccccccccc62a2e02022220000262a2c2000000000].map (expand 9),
    [⟨2,[4,8,12]⟩, ⟨1,[4,16,20]⟩, ⟨1,[4,24,28]⟩, ⟨1,[4,64,68]⟩, ⟨2,[8,16,24]⟩, ⟨2,[8,20,28]⟩, ⟨3,[8,128,136]⟩, ⟨1,[12,16,28]⟩, ⟨1,[12,20,24]⟩, ⟨1,[12,192,204]⟩, ⟨1,[16,256,272]⟩, ⟨1,[20,320,340]⟩, ⟨1,[24,384,408]⟩, ⟨1,[28,448,476]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨2,[68,136,204]⟩, ⟨1,[68,272,340]⟩, ⟨1,[68,408,476]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨2,[136,272,408]⟩, ⟨2,[136,340,476]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[204,272,476]⟩, ⟨1,[204,340,408]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 40 (by decide +kernel)

def grid_1_2_64 : Grid := ⟨⟨0,4,32⟩,⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,256⟩⟩

theorem ok_1_2_64 : Reject fun x => rho (chart9 grid_1_2_64 x) :=
  direct grid_1_2_64
  ⟨[0xceea6ee0eceae6e0eecaee60666066600eeaaee0e0eaeae0ee0aeea0aaa0aaa06eeacee0e6eaece0ee6aeec0ccc0ccc0aeea0ee0eaeae0e0eeaaee0000000000,
    0xcee06ee0ece0e6e0eec0ee60666066600ee0aee0e0e0eae0ee00eea0aaa0aaa06ee0cee0e6e0ece0ee60eec0ccc0ccc0aee00ee0eae0e0e0eea0ee0000000000,
    0x844024404840424044804420222022200440a44040404a40440044a0aaa0aaa024408440424048404420448088808880a44004404a40404044a0440000000000].map (expand 9),
    [⟨2,[4,16,20]⟩, ⟨1,[4,32,36]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,64,72]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,96,108]⟩, ⟨3,[16,256,272]⟩, ⟨1,[20,288,308]⟩, ⟨1,[24,320,344]⟩, ⟨1,[28,352,380]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨2,[36,272,308]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨2,[72,272,344]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨2,[108,272,380]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 29 (by decide +kernel)

def grid_1_2_72 : Grid := ⟨⟨0,4,32⟩,⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩⟩

theorem ok_1_2_72 : Reject fun x => rho (chart9 grid_1_2_72 x) :=
  direct grid_1_2_72
  ⟨[0xee2aeece0e2eaecee02eeac66606660cee26eecece2e6eceec2ee6caaa0aaa0aee20eeceae2e0eceea2ee0cccc0ccc06ee2ceece6e2ececee62eecc00000000,
    0xee0aee4e0e0eae4ee00eea466606660cee06ee4ece0e6e4eec0ee64aaa0aaa0aee00ee4eae0e0e4eea0ee04ccc0ccc06ee0cee4e6e0ece4ee60eec400000000,
    0xa00000000a00000000a066606660c00060000c00060000c00060aaa0aaa0a00000000a00000000a00000ccc0ccc06000c00006000c00006000c000000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨2,[4,16,20]⟩, ⟨1,[4,24,28]⟩, ⟨1,[4,32,36]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,20,28]⟩, ⟨1,[8,64,72]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,20,24]⟩, ⟨1,[12,96,108]⟩, ⟨1,[16,256,272]⟩, ⟨1,[20,288,308]⟩, ⟨1,[24,320,344]⟩, ⟨1,[28,352,380]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[36,72,108]⟩, ⟨2,[36,272,308]⟩, ⟨1,[36,344,380]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨2,[72,272,344]⟩, ⟨1,[72,308,380]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨2,[108,272,380]⟩, ⟨1,[108,308,344]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 32 (by decide +kernel)

def grid_1_2_128 : Grid := ⟨⟨0,4,32⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,0,256⟩⟩

theorem ok_1_2_128 : Reject fun x => rho (chart9 grid_1_2_128 x) :=
  direct grid_1_2_128
  ⟨[0xaeec6ee0eaece6e0eeacee60666066606eecaee0e6eceae0ee6ceea0aaa0aaa00eeccee0e0ecece0ee0ceec0ccc0ccc0ceec0ee0ecece0e0eeccee0000000000,
    0xaee06ee0eae0e6e0eea0ee60666066606ee0aee0e6e0eae0ee60eea0aaa0aaa00ee0cee0e0e0ece0ee00eec0ccc0ccc0cee00ee0ece0e0e0eec0ee0000000000,
    0x82204220282024202280224044404440422082202420282022402280888088800220c22020202c20220022c0ccc0ccc0c22002202c20202022c0220000000000].map (expand 9),
    [⟨2,[4,16,20]⟩, ⟨1,[4,32,36]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,64,72]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,96,108]⟩, ⟨3,[16,128,144]⟩, ⟨1,[20,160,180]⟩, ⟨1,[24,192,216]⟩, ⟨1,[28,224,252]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨2,[36,144,180]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨2,[72,144,216]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨2,[108,144,252]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 29 (by decide +kernel)

def grid_1_2_132 : Grid := ⟨⟨0,4,32⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,1,256⟩⟩

theorem ok_1_2_132 : Reject fun x => rho (chart9 grid_1_2_132 x) :=
  direct grid_1_2_132
  ⟨[0xee4ceeae0e4eceaee04eeca66606660cee40eeaece4e0eaeec4ee0aaaa0aaa0aee46eeaeae4e6eaeea4ee6accc0ccc06ee4aeeae6e4eaeaee64eeaa00000000,
    0xee0cee2e0e0ece2ee00eec266606660cee00ee2ece0e0e2eec0ee02aaa0aaa0aee06ee2eae0e6e2eea0ee62ccc0ccc06ee0aee2e6e0eae2ee60eea200000000,
    0xc00000000c00000000c066606660c00000000c00000000c00000aaa0aaa0a00060000a00060000a00060ccc0ccc06000a00006000a00006000a000000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨2,[4,16,20]⟩, ⟨1,[4,24,28]⟩, ⟨1,[4,32,36]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,20,28]⟩, ⟨1,[8,64,72]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,20,24]⟩, ⟨1,[12,96,108]⟩, ⟨1,[16,128,144]⟩, ⟨1,[20,160,180]⟩, ⟨1,[24,192,216]⟩, ⟨1,[28,224,252]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[36,72,108]⟩, ⟨2,[36,144,180]⟩, ⟨1,[36,216,252]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨2,[72,144,216]⟩, ⟨1,[72,180,252]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨2,[108,144,252]⟩, ⟨1,[108,180,216]⟩, ⟨1,[128,256,384]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 32 (by decide +kernel)

def grid_1_2_288 : Grid := ⟨⟨0,4,8⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_288 : Reject fun x => rho (chart9 grid_1_2_288 x) :=
  direct grid_1_2_288
  ⟨[0xee6ceeaaeec6ee0ee60ee60ee60ee60cee60eea6eecaee0eea0eea0eea0eea0aee66eea0eeccee0eec0eec0eec0eec06ee6aeeaceec0ee0ee00ee00ee00ee00,
    0xee6ceeaaeec6ee0ee60ee60ee60ee60cee60eea6eecaee0eea0eea0eea0eea0aee66eea0eeccee0eec0eec0eec0eec06ee6aeeaceec0ee0ee00ee00ee00ee00,
    0xee6ceeaaeec6ee0e060e060e060e060cee60eea6eecaee0e0a0e0a0e0a0e0a0aee66eea0eeccee0e0c0e0c0e0c0e0c06ee6aeeaceec0ee0e000e000e000e000].map (expand 9),
    [⟨3,[4,16,20]⟩, ⟨3,[4,32,36]⟩, ⟨3,[4,48,52]⟩, ⟨3,[16,32,48]⟩, ⟨3,[16,36,52]⟩, ⟨3,[16,128,144]⟩, ⟨3,[20,32,52]⟩, ⟨3,[20,36,48]⟩, ⟨3,[32,256,288]⟩, ⟨3,[48,384,432]⟩, ⟨3,[64,128,192]⟩, ⟨3,[64,256,320]⟩, ⟨3,[64,384,448]⟩, ⟨3,[76,144,220]⟩, ⟨3,[76,288,364]⟩, ⟨3,[76,432,508]⟩, ⟨3,[128,256,384]⟩, ⟨3,[128,320,448]⟩, ⟨3,[144,288,432]⟩, ⟨3,[144,364,508]⟩, ⟨3,[192,256,448]⟩, ⟨3,[192,320,384]⟩, ⟨3,[220,288,508]⟩, ⟨3,[220,364,432]⟩]⟩ 48 (by decide +kernel)

def grid_1_2_292 : Grid := ⟨⟨0,4,9⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_292 : Reject fun x => rho (chart9 grid_1_2_292 x) :=
  direct grid_1_2_292
  ⟨[0xa4e6eceaaeece6e0664266ca66e86660ece6a4eae6ecaee0ee82ee0aee28eea0aee6e6eaa4ecece0cce2cc6acc48ccc0e6e6aeeaececa4e0442244aa44884400].map (expand 9),
    [⟨1,[4,16,20]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,48,52]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,36,52]⟩, ⟨1,[16,128,144]⟩, ⟨1,[20,32,52]⟩, ⟨1,[20,36,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[76,144,220]⟩, ⟨1,[76,288,364]⟩, ⟨1,[76,432,508]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[144,364,508]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[220,288,508]⟩, ⟨1,[220,364,432]⟩]⟩ 16 (by decide +kernel)

def grid_1_2_296 : Grid := ⟨⟨0,4,10⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_296 : Reject fun x => rho (chart9 grid_1_2_296 x) :=
  direct grid_1_2_296
  ⟨[0xc2e6ceeaeaece6e0662466e866ac6660cee6c2eae6eceae0aae4aa28aa6caaa0eae6e6eac2eccee0ee84ee48ee0ceec0e6e6eaeaceecc2e02244228822cc2200].map (expand 9),
    [⟨1,[4,16,20]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,48,52]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,36,52]⟩, ⟨1,[16,128,144]⟩, ⟨1,[20,32,52]⟩, ⟨1,[20,36,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[76,144,220]⟩, ⟨1,[76,288,364]⟩, ⟨1,[76,432,508]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[144,364,508]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[220,288,508]⟩, ⟨1,[220,364,432]⟩]⟩ 16 (by decide +kernel)

def grid_1_2_320 : Grid := ⟨⟨0,4,16⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_320 : Reject fun x => rho (chart9 grid_1_2_320 x) :=
  direct grid_1_2_320
  ⟨[0xee6ece0aeece6e0ee066660eeac6660cee6e0e06eeceae0eec6aaa0ee6caaa0aee6e6e00eecece0eea6ccc0ee0cccc06ee6eae0ceece0e0ee660000eecc0000,
    0xee6ece0aeece6e0ee066660eeac6660cee6e0e06eeceae0eec6aaa0ee6caaa0aee6e6e00eecece0eea6ccc0ee0cccc06ee6eae0ceece0e0ee660000eecc0000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨2,[4,32,36]⟩, ⟨1,[4,40,44]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,36,44]⟩, ⟨1,[8,64,72]⟩, ⟨2,[12,32,44]⟩, ⟨1,[12,36,40]⟩, ⟨3,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨2,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[72,148,220]⟩, ⟨1,[72,288,360]⟩, ⟨1,[72,436,508]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[148,288,436]⟩, ⟨1,[148,360,508]⟩, ⟨1,[192,256,448]⟩, ⟨2,[192,320,384]⟩, ⟨2,[220,288,508]⟩, ⟨1,[220,360,436]⟩, ⟨3,[4,8,12,32,36,40,44]⟩, ⟨3,[64,128,192,256,320,384,448]⟩, ⟨3,[72,148,220,288,360,436,508]⟩]⟩ 32 (by decide +kernel)

def grid_1_2_328 : Grid := ⟨⟨0,4,18⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_328 : Reject fun x => rho (chart9 grid_1_2_328 x) :=
  direct grid_1_2_328
  ⟨[0xc2e6edeafaec6fe06642efe86670ef60cee62cebe6ecaee0aa82fe39aaa0feb1fae66feac2ecede0eef2cd48eec0cdc0e6e6aeebceec2ce02222cc892200cc00,
    0xc2e6e8eae2ec68e06642e8e86660e860c6e628eae6eca8e0a282e828a2a0e8a0e2e668eac2ece8e0e6e2c848e6c0c8c0e6e6a8eac6ec28e02222c8882200c800,
    0xc2e2e8eae2ec68e06642e8e86660e860c6e228eae6eca8e0a282e828a2a0e8a0e2e268eac2ece8e0e6e2c848e6c0c8c0e6e2a8eac6ec28e02222c8882200c800,
    0x4242c84862444840464268e84660686046420848664488408282682882a068a0624248484244c840c6e24848c6c048c066428848464408400222488802004800,
    0x2024808020448004642084846400840060208080604080002020808020008000202480802044800464208484640084006020808060408000202080802000800,
    0x2024808020448004242084842400840020208080204080002020808020008000202480802044800424208484240084002020808020408000202080802000800].map (expand 9),
    [⟨2,[4,8,12]⟩, ⟨1,[4,32,36]⟩, ⟨2,[4,40,44]⟩, ⟨4,[8,32,40]⟩, ⟨2,[8,36,44]⟩, ⟨2,[8,64,72]⟩, ⟨1,[12,32,44]⟩, ⟨2,[12,36,40]⟩, ⟨1,[32,256,288]⟩, ⟨2,[40,320,360]⟩, ⟨3,[64,128,192]⟩, ⟨3,[64,384,448]⟩, ⟨2,[72,148,220]⟩, ⟨4,[72,288,360]⟩, ⟨2,[72,436,508]⟩, ⟨4,[128,256,384]⟩, ⟨3,[128,320,448]⟩, ⟨1,[148,288,436]⟩, ⟨2,[148,360,508]⟩, ⟨2,[192,256,448]⟩, ⟨3,[192,320,384]⟩, ⟨1,[220,288,508]⟩, ⟨2,[220,360,436]⟩, ⟨5,[4,8,12,32,36,40,44]⟩, ⟨6,[64,128,192,256,320,384,448]⟩, ⟨5,[72,148,220,288,360,436,508]⟩]⟩ 54 (by decide +kernel)

def grid_1_2_384 : Grid := ⟨⟨0,4,32⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_384 : Reject fun x => rho (chart9 grid_1_2_384 x) :=
  direct grid_1_2_384
  ⟨[0xee6ceeaeae0e6e0ee06eeca66606660cee60eeae6e0eae0eec6ee0aaaa0aaa0aee66eeae0e0ece0eea6ee6accc0ccc06ee6aeeaece0e0e0ee66eeaa00000000,
    0xee6ceeaeae0e6e0ee06eeca66606660cee60eeae6e0eae0eec6ee0aaaa0aaa0aee66eeae0e0ece0eea6ee6accc0ccc06ee6aeeaece0e0e0ee66eeaa00000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨2,[4,16,20]⟩, ⟨1,[4,24,28]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,20,28]⟩, ⟨1,[8,64,72]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,20,24]⟩, ⟨3,[16,128,144]⟩, ⟨1,[24,192,216]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[72,144,216]⟩, ⟨1,[72,292,364]⟩, ⟨1,[72,436,508]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[144,292,436]⟩, ⟨2,[144,364,508]⟩, ⟨2,[192,256,448]⟩, ⟨2,[192,320,384]⟩, ⟨1,[216,292,508]⟩, ⟨1,[216,364,436]⟩, ⟨3,[4,8,12,16,20,24,28]⟩, ⟨3,[64,128,192,256,320,384,448]⟩, ⟨3,[72,144,216,292,364,436,508]⟩]⟩ 32 (by decide +kernel)

def grid_1_2_388 : Grid := ⟨⟨0,4,33⟩,⟨0,8,64⟩,⟨1,16,128⟩,⟨2,32,256⟩⟩

theorem ok_1_2_388 : Reject fun x => rho (chart9 grid_1_2_388 x) :=
  direct grid_1_2_388
  ⟨[0xa4e6fceaebec6fe066246670efe8ef60fce6a4ea6fecebe0eef4eea0ab28aba0aee6e6ea4aedcee0cc84ccc0fe59fed1e6e6aeeaceed4ae044444400aa89aa00,
    0xa4e6e4eae8ec68e066246660e8e8e860e4e6a4ea68ece8e0e6e4e6a0a828a8a0a6e6e6ea48ecc8e0c484c4c0e848e8c0e6e6a6eac8ec48e044444400a888a800,
    0xa4e4e4eae8ec68e066246660e8e8e860e4e4a4ea68ece8e0e6e4e6a0a828a8a0a6e4e6ea48ecc8e0c484c4c0e848e8c0e6e4a6eac8ec48e044444400a888a800,
    0x24246422a82828202624266068e86860642424222828a820a6e4a6a0282828a02624662208288820848484c0684868c066242622882808200444040028882800,
    0x4040402280828002624262008280820040404022808280026242620082808200604060208080800040404000808080006040602080808000404040008080800,
    0x4040402280828002424242008280820040404022808280024242420082808200404040208080800040404000808080004040402080808000404040008080800].map (expand 9),
    [⟨2,[4,8,12]⟩, ⟨1,[4,16,20]⟩, ⟨2,[4,24,28]⟩, ⟨4,[8,16,24]⟩, ⟨2,[8,20,28]⟩, ⟨2,[8,64,72]⟩, ⟨1,[12,16,28]⟩, ⟨2,[12,20,24]⟩, ⟨1,[16,128,144]⟩, ⟨2,[24,192,216]⟩, ⟨3,[64,256,320]⟩, ⟨3,[64,384,448]⟩, ⟨4,[72,144,216]⟩, ⟨2,[72,292,364]⟩, ⟨2,[72,436,508]⟩, ⟨4,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨1,[144,292,436]⟩, ⟨1,[144,364,508]⟩, ⟨3,[192,256,448]⟩, ⟨3,[192,320,384]⟩, ⟨2,[216,292,508]⟩, ⟨2,[216,364,436]⟩, ⟨5,[4,8,12,16,20,24,28]⟩, ⟨6,[64,128,192,256,320,384,448]⟩, ⟨5,[72,144,216,292,364,436,508]⟩]⟩ 54 (by decide +kernel)

def grid_1_2_1152 : Grid := ⟨⟨0,4,64⟩,⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,256⟩⟩

theorem ok_1_2_1152 : Reject fun x => rho (chart9 grid_1_2_1152 x) :=
  split_ok grid_1_2_1152
  [⟨0,[64, 128, 192, 256, 320, 384, 448]⟩, ⟨0,[4, 8, 12, 16, 20, 24, 28]⟩, ⟨0,[68, 136, 204, 304, 372, 440, 508]⟩]
  ⟨[0xee6ceea6eecaee0e0e6eceae6eceae0ee06eecaee6ceea066606660aaa0aaa0aee66eeaceec0ee0eae6e6eaecece0e0eea6ee6aeeccee00ccc0ccc000000000,
    0x666c44a688caaa060664c4a868caaa0660644ca886caaa066606660aaa0aaa0a2266eeacccc0ee02a26e6eacccce0e022a6ee6accccee00ccc0ccc000000000,
    0x6444a6888a0000006444a86880a000006444a886800a0666044408880aaa02222600ac00c0ee02222060a0c0ce0e02222006a00ccee00ccc0ccc000000000,
    0x600a000000000000060a000000000000006a000000000000ccc000000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨2,[4,16,20]⟩, ⟨1,[4,64,68]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,128,136]⟩, ⟨2,[12,16,28]⟩, ⟨1,[12,192,204]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[68,136,204]⟩, ⟨2,[68,304,372]⟩, ⟨2,[128,256,384]⟩, ⟨2,[136,304,440]⟩, ⟨2,[192,256,448]⟩, ⟨2,[204,304,508]⟩, ⟨2,[4,8,12,16,20,24,28]⟩, ⟨2,[64,128,192,256,320,384,448]⟩, ⟨2,[68,136,204,304,372,440,508]⟩]⟩
  ⟨[0xee00eea6ee00ee0e0e0e0eae6e0e0e0ee00ee0aee60ee0000000000000000000ee06eea0ee00ee0e0e0e6eae0e0e0e0ee00ee6aee00ee00ccc0ccc000000000].map (expand 9),
    [⟨1,[4,16,20]⟩, ⟨1,[8,16,24]⟩, ⟨1,[12,16,28]⟩, ⟨1,[64,256,320]⟩, ⟨1,[68,304,372]⟩, ⟨1,[128,256,384]⟩, ⟨1,[136,304,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[204,304,508]⟩, ⟨1,[4,8,12,16,20,24,28]⟩, ⟨1,[64,128,192,256,320,384,448]⟩, ⟨1,[68,136,204,304,372,440,508]⟩]⟩ 84 36 12 (by decide +kernel)

def grid_1_16_36 : Grid := ⟨⟨0,0,32⟩,⟨1,2,64⟩,⟨2,8,128⟩,⟨4,16,256⟩⟩

theorem ok_1_16_36 : Reject fun x => rho (chart9 grid_1_16_36 x) :=
  direct grid_1_16_36
  ⟨[0x7eeef6cc306a560c7eeef6cc0ca6a60c7eeef6cc5a0096cc7eeef6cc66cc66cc7eeef6cc56a630c07eeef6cc6a6ac0c07eeef6cc3cccf0007eeef6cc00000000,
    0x7eeef6cc306a560c7eeef6cc0ca6a60c7eeef6cc5a0096cc7eeef6cc66cc66cc7eeef6cc56a630c07eeef6cc6a6ac0c07eeef6cc3cccf0007eeef6cc00000000,
    0x7eaaf688306a560c7eaaf6880ca6a60c7eaaf6885a0096cc7eaaf68866cc66cc7eaaf68856a630c07eaaf6886a6ac0c07eaaf6883cccf0007eaaf68800000000,
    0x18229000306a560c182290000ca6a60c182290005a0096cc1822900066cc66cc1822900056a630c0182290006a6ac0c0182290003cccf0001822900000000000,
    0x18229000306a560c182290000ca6a60c182290005a0096cc1822900066cc66cc1822900056a630c0182290006a6ac0c0182290003cccf0001822900000000000,
    0x18229000106210041822900008268004182290001800904418229000004400441822900010261040182290000862804018229000184490001822900000000000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨3,[1,64,65]⟩, ⟨3,[5,320,325]⟩, ⟨2,[8,16,24]⟩, ⟨3,[8,128,136]⟩, ⟨2,[11,20,31]⟩, ⟨3,[11,192,203]⟩, ⟨3,[24,384,408]⟩, ⟨3,[31,448,479]⟩, ⟨2,[32,256,288]⟩, ⟨1,[64,256,320]⟩, ⟨2,[65,260,325]⟩, ⟨2,[96,256,352]⟩, ⟨1,[128,256,384]⟩, ⟨2,[136,272,408]⟩, ⟨2,[160,256,416]⟩, ⟨1,[192,256,448]⟩, ⟨2,[203,276,479]⟩, ⟨2,[224,256,480]⟩, ⟨3,[32,64,96,128,160,192,224,256,288,320,352,384,416,448,480]⟩]⟩ 80 (by decide +kernel)

def grid_1_16_256 : Grid := ⟨⟨0,0,0⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_16_256 : Reject fun x => rho (chart9 grid_1_16_256 x) :=
  direct grid_1_16_256
  ⟨[0x3c5a66665a3c003c0096aa96aa3c005a9600cc965acc0066aacc0066aacc006696966600f0f0005aaa5aaaf000f0003c3cccccf0f000000000000000000000,
    0x3c5a66665a3c003c0096aa96aa3c005a9600cc965acc0066aacc0066aacc006696966600f0f0005aaa5aaaf000f0003c3cccccf0f000000000000000000000,
    0x3c5a66665a3c003c0096aa96aa3c005a9600cc965acc0066aacc0066aacc006696966600f0f0005aaa5aaaf000f0003c3cccccf0f000000000000000000000].map (expand 9),
    [⟨2,[1,2,3,4,5,6,7]⟩, ⟨2,[8,16,24,32,40,48,56]⟩, ⟨2,[9,18,27,36,45,54,63]⟩, ⟨2,[64,128,192,256,320,384,448]⟩, ⟨2,[65,130,195,260,325,390,455]⟩, ⟨2,[72,144,216,288,360,432,504]⟩, ⟨2,[73,146,219,292,365,438,511]⟩]⟩ 38 (by decide +kernel)

def grid_1_16_258 : Grid := ⟨⟨0,0,1⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_16_258 : Reject fun x => rho (chart9 grid_1_16_258 x) :=
  direct grid_1_16_258
  ⟨[0x2abedaeee6fabc003eaa9eaab6aabc007abe8aeeb6faec006eaaceaae6aaec006ebe9eeea2faf8007aaadaaaf2aaf8003ebeceeef2faa8002aaa8aaaa2aaa800,
    0x145044445014001400140014001400501400441450440044004400440044004414144400505000500050005000500014144444505000000000000000000000].map (expand 9),
    [⟨1,[2,128,130]⟩, ⟨1,[4,256,260]⟩, ⟨1,[6,384,390]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[18,128,146]⟩, ⟨1,[32,256,288]⟩, ⟨1,[36,256,292]⟩, ⟨1,[48,384,432]⟩, ⟨1,[54,384,438]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 23 (by decide +kernel)

def grid_1_16_292 : Grid := ⟨⟨0,0,10⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_16_292 : Reject fun x => rho (chart9 grid_1_16_292 x) :=
  direct grid_1_16_292
  ⟨[0x32bc5aee76da3c003e8c96eeb6ea3c007a9e12ccb6dafc0076aedecc76eafc00769e96ee32f8f0007aae5aeef2c8f0003ebcdeccf2f83000328c12cc32c83000,
    0x4000000004000000040000000400000000000000440000004400000044000000040000004000000040000000400000004400000000000000000000000000].map (expand 9),
    [⟨1,[1,64,65]⟩, ⟨1,[5,320,325]⟩, ⟨1,[16,128,144]⟩, ⟨1,[27,192,219]⟩, ⟨1,[48,384,432]⟩, ⟨1,[63,448,511]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[64,128,192,256,320,384,448]⟩]⟩ 18 (by decide +kernel)

def grid_1_16_512 : Grid := ⟨⟨0,0,64⟩,⟨1,8,0⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_16_512 : Reject fun x => rho (chart9 grid_1_16_512 x) :=
  direct grid_1_16_512
  ⟨[0x7ebedeeef6fafc003c0096aa96aa3c007ebedeeef6fafc0066aacc0066aacc007ebedeeef6fafc005aaa5aaaf000f0007ebedeeef6fafc000000000000000000,
    0x3c0096aa96aa3c00000000000000000066aacc0066aacc0000000000000000005aaa5aaaf000f00000000000000000000000000000000000].map (expand 9),
    [⟨2,[2,4,6]⟩, ⟨2,[2,16,18]⟩, ⟨2,[4,32,36]⟩, ⟨2,[6,48,54]⟩, ⟨2,[16,32,48]⟩, ⟨2,[18,36,54]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 20 (by decide +kernel)

def grid_1_16_516 : Grid := ⟨⟨0,0,64⟩,⟨1,8,2⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_16_516 : Reject fun x => rho (chart9 grid_1_16_516 x) :=
  direct grid_1_16_516
  ⟨[0x7ebedeeef6fafc00300c5a66566a3c007ebedeeef6fafc006aa600cca66acc007ebedeeef6fafc0056a6966630c0f0007ebedeeef6fafc000c0cccccc0c00000,
    0x76aedc4476eadc00300c5a66566a3c0076aedc4476eadc006aa600cca66acc0076aedc4476eadc0056a6966630c0f00076aedc4476eadc000c0cccccc0c00000,
    0x32aa980032aa9800300c5a66566a3c0032aa980032aa98002aa600cca26a880032aa980032aa980056a6966630c0f00032aa980032aa9800080c88cc80c00000,
    0x1000100010001000100c5a6654483c0010001000100010002a2600cca262000010001000100010005484966610c0f0001000100010001000080400cc80400000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[9,36,45]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨3,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨3,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨3,[128,320,448]⟩, ⟨1,[131,260,391]⟩, ⟨2,[144,288,432]⟩, ⟨1,[155,292,447]⟩, ⟨2,[192,256,448]⟩, ⟨3,[192,320,384]⟩]⟩ 52 (by decide +kernel)

def grid_1_16_584 : Grid := ⟨⟨0,0,64⟩,⟨1,8,20⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_16_584 : Reject fun x => rho (chart9 grid_1_16_584 x) :=
  direct grid_1_16_584
  ⟨[0x7ebedeeef6fafc00300c566a96aa3c007ebedeeef6fafc006aa60cc066aacc007ebedeeef6fafc0056a69a6af000f0007ebedeeef6fafc000c0cc0c000000000,
    0x1204184030ba90001004166814aa18001204184030ba90006226084022aa84001204184030ba900012841842f000f0001204184030ba90000c0cc0c000000000,
    0x406680400080000000000000000006026004002000400000000000000000000840042c000600000000000000000000c0cc0c000000000].map (expand 9),
    [⟨1,[1,2,3]⟩, ⟨1,[1,8,9]⟩, ⟨1,[2,128,130]⟩, ⟨1,[3,152,155]⟩, ⟨1,[8,32,40]⟩, ⟨1,[9,54,63]⟩, ⟨1,[32,256,288]⟩, ⟨1,[40,261,301]⟩, ⟨1,[54,384,438]⟩, ⟨1,[63,391,440]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[130,261,391]⟩, ⟨1,[152,288,440]⟩, ⟨1,[155,301,438]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 24 (by decide +kernel)

def grid_1_18_32 : Grid := ⟨⟨0,1,32⟩,⟨1,0,64⟩,⟨2,8,128⟩,⟨4,16,256⟩⟩

theorem ok_1_18_32 : Reject fun x => rho (chart9 grid_1_18_32 x) :=
  direct grid_1_18_32
  ⟨[0xbce6da2a3e6e7a2a14eefaaaaaaaaaaab6ec7a8a9eceda8abe44faaaaaaaaaaa9e6ef8a2b6e6f2a2beee50aaaaaaaaaa3ecef2a8bcecf8a8beeefa0000000000,
    0xbce6da2a3e6e7a2a14eefaaaaaaaaaaab6ec7a8a9eceda8abe44faaaaaaaaaaa9e6ef8a2b6e6f2a2beee50aaaaaaaaaa3ecef2a8bcecf8a8beeefa0000000000,
    0x14445000144450001444500000000000144450001444500014445000000000001444500014445000144450000000000014445000144450001444500000000000].map (expand 9),
    [⟨1,[2,4,6]⟩, ⟨1,[2,8,10]⟩, ⟨1,[2,128,130]⟩, ⟨1,[2,136,138]⟩, ⟨1,[4,16,20]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,272,276]⟩, ⟨1,[6,24,30]⟩, ⟨1,[6,384,390]⟩, ⟨1,[6,408,414]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,128,136]⟩, ⟨1,[8,130,138]⟩, ⟨1,[10,20,30]⟩, ⟨1,[10,128,138]⟩, ⟨1,[10,130,136]⟩, ⟨1,[16,256,272]⟩, ⟨1,[16,260,276]⟩, ⟨1,[20,256,276]⟩, ⟨1,[20,260,272]⟩, ⟨1,[24,384,408]⟩, ⟨1,[24,390,414]⟩, ⟨1,[30,384,414]⟩, ⟨1,[30,390,408]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,384,416]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,384,480]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[130,260,390]⟩, ⟨1,[136,272,408]⟩, ⟨1,[138,276,414]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,352,384]⟩]⟩ 30 (by decide +kernel)

def grid_1_18_36 : Grid := ⟨⟨0,1,32⟩,⟨1,2,64⟩,⟨2,8,128⟩,⟨4,16,256⟩⟩

theorem ok_1_18_36 : Reject fun x => rho (chart9 grid_1_18_36 x) :=
  direct grid_1_18_36
  ⟨[0x74eedeee3a6a7e2edce6fe6eaeaeaeaefe64feceda8a9ecef6cc7eeeeeeeeeeedeee74eef6a6b2e2fe6edce6eaeaeaeafecefe64bcecf8a87eeef6cc00000000,
    0x54ee54ee32627626dc66dc66aeaeaeaefe44fe44d8889ccc76cc76cc4444444454ee54ee76263262dc66dc66eaeaeaeafe44fe449cccd88876cc76cc00000000].map (expand 9),
    [⟨2,[4,16,20]⟩, ⟨1,[4,256,260]⟩, ⟨2,[4,272,276]⟩, ⟨2,[8,16,24]⟩, ⟨2,[8,128,136]⟩, ⟨2,[16,256,272]⟩, ⟨2,[16,260,276]⟩, ⟨1,[20,256,276]⟩, ⟨2,[20,260,272]⟩, ⟨2,[24,384,408]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨2,[136,272,408]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 37 (by decide +kernel)

def grid_1_18_64 : Grid := ⟨⟨0,1,32⟩,⟨1,8,64⟩,⟨2,0,128⟩,⟨4,16,256⟩⟩

theorem ok_1_18_64 : Reject fun x => rho (chart9 grid_1_18_64 x) :=
  direct grid_1_18_64
  ⟨[0xfee6fe2a7a6e3e2af6ee7eaabeaabeaa54ecfe8a8acece8afc44deaaeeaaeeaafe6efea2b6e6f2a27eeef6aafaaafaaafece54a8ececa8a8deeefc0000000000,
    0xfe66fe223266322276ee76aabaaabaaa54ec768a8ace8a8afc44de2222222222fe66fe223266322276ee76aabaaabaaa76ce54a8a8eca8a8de66fc0000000000,
    0x440000104410000044000010001000104410000044000010441000000000000044000010441000004400001000100010441000004400001044100000000000].map (expand 9),
    [⟨2,[2,4,6]⟩, ⟨1,[2,128,130]⟩, ⟨2,[4,16,20]⟩, ⟨3,[4,256,260]⟩, ⟨2,[4,272,276]⟩, ⟨1,[6,384,390]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,64,72]⟩, ⟨3,[16,256,272]⟩, ⟨2,[16,260,276]⟩, ⟨2,[20,260,272]⟩, ⟨1,[24,320,344]⟩, ⟨1,[32,256,288]⟩, ⟨1,[64,160,224]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,416,480]⟩, ⟨2,[72,272,344]⟩, ⟨1,[96,256,352]⟩, ⟨1,[128,256,384]⟩, ⟨2,[130,260,390]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,320,480]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,320,416]⟩]⟩ 37 (by decide +kernel)

def grid_1_18_72 : Grid := ⟨⟨0,1,32⟩,⟨1,8,64⟩,⟨2,4,128⟩,⟨4,16,256⟩⟩

theorem ok_1_18_72 : Reject fun x => rho (chart9 grid_1_18_72 x) :=
  direct grid_1_18_72
  ⟨[0x5eb6feda2a3e6e7af61edefabeaabeaaf4bcfe7ada9e9edafcb47efaeeaaeeaafe9e5ef2e6b6a2f2debef65afaaafaaafe3ef4f8bcbcf8f87ebefcf000000000,
    0x4e96ceda2a3e6e7ac61ecedaaeaaaeaae4bcec78c89c8cd8ecb46cf8cc88cc88ce9e4ed2e6b6a2f2ce9ec65aeaaaeaaaec3ce4f88c9cc8d86cbcecf000000000,
    0x100000000000000000000000000000001000000000000000000000000000000010000000000000000000000000000000100000000000000000].map (expand 9),
    [⟨2,[2,128,130]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,64,72]⟩, ⟨2,[16,256,272]⟩, ⟨2,[22,384,406]⟩, ⟨2,[24,320,344]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,272,344]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,352,384]⟩]⟩ 38 (by decide +kernel)

def grid_1_18_260 : Grid := ⟨⟨0,1,2⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_260 : Reject fun x => rho (chart9 grid_1_18_260 x) :=
  direct grid_1_18_260
  ⟨[0x66aefee6eeeafe2afe26e6eefeea6eaace8646cece4ace8ae6aeee666eeaeeaaeeaefe6e66eafea2feae6eeefe62e6aaec2cececece064a84c8cccccc4c8cc00].map (expand 9),
    [⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[16,128,144]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[24,192,216]⟩, ⟨2,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[48,384,432]⟩, ⟨1,[56,448,504]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[72,144,216]⟩, ⟨1,[72,288,360]⟩, ⟨1,[72,432,504]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[144,360,504]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[216,288,504]⟩, ⟨1,[216,360,432]⟩]⟩ 17 (by decide +kernel)

def grid_1_18_288 : Grid := ⟨⟨0,1,8⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_288 : Reject fun x => rho (chart9 grid_1_18_288 x) :=
  direct grid_1_18_288
  ⟨[0x543efe6efe7afe2afcaaf6aadeaa7eaafe9e54cefedafe8af6aafcaa7eaadeaafeb6fee654f2fea2deaa7eaafcaaf6aafebcfeecfef854a87e00de00f600fc00].map (expand 9),
    [⟨1,[2,16,18]⟩, ⟨1,[2,128,130]⟩, ⟨1,[2,144,146]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[6,48,54]⟩, ⟨1,[6,384,390]⟩, ⟨1,[6,432,438]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[16,130,146]⟩, ⟨1,[18,128,146]⟩, ⟨1,[18,130,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[48,390,438]⟩, ⟨1,[54,384,438]⟩, ⟨1,[54,390,432]⟩, ⟨1,[128,256,384]⟩, ⟨1,[144,288,432]⟩]⟩ 16 (by decide +kernel)

def grid_1_18_292 : Grid := ⟨⟨0,1,10⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_292 : Reject fun x => rho (chart9 grid_1_18_292 x) :=
  direct grid_1_18_292
  ⟨[0x18be7ae67efa3e2abc26beee9eeabeaafa9698cebe5afe8afeaefc66feeadeaaf6beb66e90faf2a2daaefaeef862faaabe3cfeecfaf098a8328c12cc32c83000,
    0x10be726654fa36229c26beee9c62beaafa1498ccbe50dc88768c544476c8540054be366610fa7222d826faeed862faaabe14dcccfa509888328c104432c81000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[16,32,48]⟩, ⟨2,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[48,384,432]⟩, ⟨2,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_1_18_320 : Grid := ⟨⟨0,1,16⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_320 : Reject fun x => rho (chart9 grid_1_18_320 x) :=
  direct grid_1_18_320
  ⟨[0x54bc7a6efeda3e2afc14beaadefabeaafeb68acefe7ace8af6beeeaa7efaeeaafe9eb6e654f8f2a2debefaaafc50faaafe3eececfef2a8a87ebe0000f6fa0000].map (expand 9),
    [⟨1,[2,4,6]⟩, ⟨1,[2,128,130]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[6,384,390]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,64,72]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[130,260,390]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 21 (by decide +kernel)

def grid_1_18_328 : Grid := ⟨⟨0,1,20⟩,⟨1,8,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_328 : Reject fun x => rho (chart9 grid_1_18_328 x) :=
  direct grid_1_18_328
  ⟨[0x243cfaee6e7afe2abca4feeabeaa7eaade965aee9edafe8ae6aefe4aeeaadeaaeebef666a4f8f2a2feae7aeafca0faaabebefcccfef258a80e0ed0e0060af000,
    0x41040001010000004104000001000000410400010100000041040000010000004104000101000000410400000100000041040001010000004104000001000].map (expand 9),
    [⟨1,[2,128,130]⟩, ⟨2,[8,32,40]⟩, ⟨1,[8,64,72]⟩, ⟨1,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[54,384,438]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 24 (by decide +kernel)

def grid_1_18_512 : Grid := ⟨⟨0,1,64⟩,⟨1,8,0⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_512 : Reject fun x => rho (chart9 grid_1_18_512 x) :=
  direct grid_1_18_512
  ⟨[0xfc14f6eedefa7eaabeaabeaabeaabeaaf6befc447efadeaaeeaaeeaaeeaaeeaadebe7eeefc50f6aafaaafaaafaaafaaa7ebedeeef6fafc000000000000000000,
    0xfc14f6eedefa7eaabeaabeaabeaabeaaf6befc447efadeaaeeaaeeaaeeaaeeaadebe7eeefc50f6aafaaafaaafaaafaaa7ebedeeef6fafc000000000000000000,
    0x54005400540054000000000000000000540054005400540000000000000000005400540054005400000000000000000054005400540054000000000000000000].map (expand 9),
    [⟨1,[2,4,6]⟩, ⟨2,[2,16,18]⟩, ⟨1,[2,128,130]⟩, ⟨1,[2,144,146]⟩, ⟨2,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[6,48,54]⟩, ⟨1,[6,384,390]⟩, ⟨1,[6,432,438]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨3,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨2,[16,128,144]⟩, ⟨1,[16,130,146]⟩, ⟨1,[18,36,54]⟩, ⟨1,[18,128,146]⟩, ⟨1,[18,130,144]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[48,384,432]⟩, ⟨1,[48,390,438]⟩, ⟨1,[54,384,438]⟩, ⟨1,[54,390,432]⟩, ⟨2,[128,256,384]⟩, ⟨2,[144,288,432]⟩]⟩ 42 (by decide +kernel)

def grid_1_18_516 : Grid := ⟨⟨0,1,64⟩,⟨1,8,2⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_516 : Reject fun x => rho (chart9 grid_1_18_516 x) :=
  direct grid_1_18_516
  ⟨[0x749cfee6defafe2a3a2e7a6e7e6a3e2afeb674ccfe7adeaaeaaeaaeeaeeaeeaadebefe6e74d8fea2f6a6b6e6b2e2f2a2fe3edeeefef274888c8cccccc8c88888,
    0x749cfee6defafe2a3a2e7a6e7e6a3e2afeb674ccfe7adeaaaaaeaaeeaaeaaaaadebefe6e74d8fea2f6a6b6e6b2e2f2a2fe3edeeefef27488888c88cc88c88888,
    0x10101000101010000004404444400400101010001010100000040044004000001010100010101000440404440040400010101000101010000004004400400000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨2,[8,48,56]⟩, ⟨1,[16,32,48]⟩, ⟨2,[16,40,56]⟩, ⟨2,[16,128,144]⟩, ⟨1,[24,32,56]⟩, ⟨2,[24,40,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 47 (by decide +kernel)

def grid_1_18_576 : Grid := ⟨⟨0,1,64⟩,⟨1,8,16⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_576 : Reject fun x => rho (chart9 grid_1_18_576 x) :=
  direct grid_1_18_576
  ⟨[0x54bcf6aafeda7eaa2a3ebeaa6e7abeaafeb6fc44fe7adeaada9eeeaa9edaeeaafe9e7eaa54f8f6aae6b6faaaa2f2faaafe3edeeefef2fc00bcbc0000f8f80000,
    0x44000000440000000004000000400000000444000040440000140000005000004400000044000000000400000040000000044400004044000014000000500000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨2,[8,32,40]⟩, ⟨1,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 21 (by decide +kernel)

def grid_1_18_584 : Grid := ⟨⟨0,1,64⟩,⟨1,8,20⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_18_584 : Reject fun x => rho (chart9 grid_1_18_584 x) :=
  direct grid_1_18_584
  ⟨[0xf41cf6eedefafe2abaae7e6abeaa3e2afeb65ce47efafe8aeaae8ecaeeaace8adebefe6ef458f6aaf6a6baeaf2a2faaa7ebefecefef25ca00c0ce0e00808a0a0,
    0x100432e618d03a2290845c4894801c08b2261044327a90086a2e86c26e2ac68218843a66105032a2d4841848d0805808322e904cb27210000c0ce0e00808a0a0,
    0x40040000000001004544014001400000400400000000040040440440044000004004000000000540410405000500000040040000000000404404000000000].map (expand 9),
    [⟨2,[2,128,130]⟩, ⟨3,[8,32,40]⟩, ⟨3,[32,256,288]⟩, ⟨2,[54,384,438]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨3,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[64,128,192,256,320,384,448]⟩]⟩ 33 (by decide +kernel)

def grid_1_18_1024 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,0⟩,⟨4,32,256⟩⟩

theorem ok_1_18_1024 : Reject fun x => rho (chart9 grid_1_18_1024 x) :=
  direct grid_1_18_1024
  ⟨[0xfe3654ecfe72768ada9e8ace9edace8a76befc4476fade22eeaaeeaaeeaaeeaafe3676cefe7254a8bcbcececf8f8a8a876bede6676fafc000000000000000000,
    0xfe3654ecfe72768aca9e8ace8edace8a76befc4476fade22cc88eeaacc88eeaafe3676cefe7254a8acbcecece8f8a8a876bede6676fafc000000000000000000,
    0x100000001000000010000000100000001000000010000000000000000000000010000000100000001000000010000000100000001000000000000000000000].map (expand 9),
    [⟨1,[2,4,6]⟩, ⟨1,[2,16,18]⟩, ⟨2,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[6,48,54]⟩, ⟨2,[8,16,24]⟩, ⟨2,[8,32,40]⟩, ⟨2,[8,48,56]⟩, ⟨1,[16,32,48]⟩, ⟨2,[16,40,56]⟩, ⟨1,[18,36,54]⟩, ⟨1,[24,32,56]⟩, ⟨2,[24,40,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,256,320]⟩, ⟨1,[136,288,424]⟩, ⟨1,[192,256,448]⟩]⟩ 35 (by decide +kernel)

def grid_1_18_1026 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,1⟩,⟨4,32,256⟩⟩

theorem ok_1_18_1026 : Reject fun x => rho (chart9 grid_1_18_1026 x) :=
  direct grid_1_18_1026
  ⟨[0x54bcfee6fedafe2a7a3e2a6e3e7a6e2afc14f6eedefa7eaaeeaaeeaaeeaaeeaafe9efe6e54f8fea2b6b6e6e6f2f2a2a2debe7eeefc50f6aaaaaaaaaaaaaaaaaa,
    0x549cdc4454d8dc002236004422720000dc1454ccdc5054884400440044004400549cdc4454d8dc002236004422720000dc1454ccdc5054880000000000000000].map (expand 9),
    [⟨1,[2,4,6]⟩, ⟨1,[2,16,18]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[6,48,54]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,128,136]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[18,36,54]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[40,384,424]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[136,288,424]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 32 (by decide +kernel)

def grid_1_18_1032 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,4⟩,⟨4,32,256⟩⟩

theorem ok_1_18_1032 : Reject fun x => rho (chart9 grid_1_18_1032 x) :=
  direct grid_1_18_1032
  ⟨[0x5eb6f4ecfedafe2a2a3e7a6e6e7a3e2af61efce4defa7eaabeaabeaabeaabeaafe9efe6e5ef2f4a8ecbcbceca8f8f8a8debe7eeef65afca0f0a0f0a0f0a0f0a0,
    0x206004402420000021670644652342002060044024200008282b0a08282b0a002060044024200004c1c0c4c0858480802060044024200000000100000001000].map (expand 9),
    [⟨1,[2,16,18]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,128,136]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[40,384,424]⟩, ⟨1,[48,262,310]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[136,288,424]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_1_18_1056 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,8⟩,⟨4,32,256⟩⟩

theorem ok_1_18_1056 : Reject fun x => rho (chart9 grid_1_18_1056 x) :=
  direct grid_1_18_1056
  ⟨[0x54b6feec767afe8a2a9c6acc6ed82e88fcbe7644defa76aabeaabeaabeaabeaa763efece54f2fea8e69ca6cca2d8e288debe76eefcfa7600fa00fa00fa00fa00].map (expand 9),
    [⟨1,[2,16,18]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[6,48,54]⟩, ⟨1,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 18 (by decide +kernel)

def grid_1_18_1064 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,12⟩,⟨4,32,256⟩⟩

theorem ok_1_18_1064 : Reject fun x => rho (chart9 grid_1_18_1064 x) :=
  direct grid_1_18_1064
  ⟨[0xf4b65eecfedafe2ada3e8a6e9e7ace2afc1ef6e47efadeaaeeaaeeaaeeaaeeaafe9efe6ef4f25ea8b6bce6ecf2f8a2a87ebedeeefc5af6a00aa00aa00aa00aa0,
    0x103418c49ad89008503e024e147a460a981490c412f8180866226402662264029a9c904c10701880b614e464f250a02012bc184c9850908008800aa008800aa0,
    0x100000001000101c004c10580008000010000000100044004400440044000000100000001000901480449050800000001000000010000880088008800880].map (expand 9),
    [⟨2,[2,16,18]⟩, ⟨3,[16,32,48]⟩, ⟨2,[32,256,288]⟩, ⟨2,[48,262,310]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨3,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 36 (by decide +kernel)

def grid_1_18_1152 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,32⟩,⟨4,32,256⟩⟩

theorem ok_1_18_1152 : Reject fun x => rho (chart9 grid_1_18_1152 x) :=
  direct grid_1_18_1152
  ⟨[0x54bcfee6fe7afe8a2a3e7a6e9edace8afc14f6ee7efadeaaaeaabeaaeeaaeeaafe9efe6efef254a8e6b6b6e6e8f8a8a8debe7eeef6fafc00faaafaaa00000000,
    0x1434766448588888203430641450c888341474664858888828283222c4808c880c143246f0704480c494164620700808041c126670f0c400d080722200000000].map (expand 9),
    [⟨1,[2,16,18]⟩, ⟨1,[4,256,260]⟩, ⟨1,[6,304,310]⟩, ⟨2,[8,16,24]⟩, ⟨2,[8,128,136]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[136,304,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_1_32_68 : Grid := ⟨⟨0,8,32⟩,⟨1,0,64⟩,⟨2,2,128⟩,⟨4,16,256⟩⟩

theorem ok_1_32_68 : Reject fun x => rho (chart9 grid_1_32_68 x) :=
  direct grid_1_32_68
  ⟨[0xfeaefec87e2e7e4832aefec8be22be88f4ae5ec8de84de48c8aeaec8ee88ee88feaefec8f6a6f6c0feae32c8faaafa005eaef4c8fc0cfcc0aeaec8c800000000,
    0xfeaefec87e2e7e4832aefec8be22be88f4ae5ec8de84de48c8aeaec8ee88ee88feaefec8f6a6f6c0feae32c8faaafa005eaef4c8fc0cfcc0aeaec8c800000000,
    0x76ae76c87626764032ae32c83222320054ae54c85404544000ae00c80000000076ae76c87626764032ae32c83222320054ae54c85404544000ae00c800000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,64,65]⟩, ⟨1,[2,20,22]⟩, ⟨1,[2,128,130]⟩, ⟨2,[4,16,20]⟩, ⟨2,[4,256,260]⟩, ⟨2,[4,272,276]⟩, ⟨1,[5,320,325]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨2,[16,256,272]⟩, ⟨2,[16,260,276]⟩, ⟨2,[20,256,276]⟩, ⟨2,[20,260,272]⟩, ⟨1,[22,384,406]⟩, ⟨1,[24,288,312]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[40,272,312]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨1,[65,260,325]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[130,276,406]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨2,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 46 (by decide +kernel)

def grid_1_32_72 : Grid := ⟨⟨0,8,32⟩,⟨1,0,64⟩,⟨2,4,128⟩,⟨4,16,256⟩⟩

theorem ok_1_32_72 : Reject fun x => rho (chart9 grid_1_32_72 x) :=
  direct grid_1_32_72
  ⟨[0xf6bedef07e367e500abeeef0be0abea0fcbe7ef0de9cde50f0bebef0eea0eea0debef6f0f696f6f0eebe0af0faaafa007ebefcf0fc3cfcf0bebef0f000000000,
    0x40a246004622465000ba4e100e0a0e0040a84c004c884c5040b0041044a0440046a24000408240504eba001040aa40004ca840004028405004b0401000000000].map (expand 9),
    [⟨1,[1,2,3]⟩, ⟨1,[1,64,65]⟩, ⟨1,[2,128,130]⟩, ⟨1,[3,192,195]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[16,256,272]⟩, ⟨1,[22,384,406]⟩, ⟨1,[24,288,312]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,384,416]⟩, ⟨1,[40,272,312]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[65,130,195]⟩, ⟨1,[96,384,480]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[224,352,384]⟩]⟩ 28 (by decide +kernel)

def grid_1_32_320 : Grid := ⟨⟨0,8,16⟩,⟨1,0,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_320 : Reject fun x => rho (chart9 grid_1_32_320 x) :=
  direct grid_1_32_320
  ⟨[0xfcbe7e66defa7e0000bebeaaeefabe00f6bedecc7efade00fabeee00befaee00debef666fcfaf600eebefaaa00fafa007ebefcccf6fafc00bebe0000fafa0000,
    0x648c4c6646c84c00000414aaee401400c42646cc4c62460050beee0014faee00468cc46664c8c400ee0450aa004050004c2664ccc462640014be000050fa0000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,64,65]⟩, ⟨1,[2,4,6]⟩, ⟨1,[2,128,130]⟩, ⟨1,[3,4,7]⟩, ⟨1,[3,192,195]⟩, ⟨1,[4,32,36]⟩, ⟨2,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[5,320,325]⟩, ⟨1,[6,384,390]⟩, ⟨1,[7,448,455]⟩, ⟨1,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[65,260,325]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[130,260,390]⟩, ⟨1,[152,288,440]⟩, ⟨2,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[195,260,455]⟩]⟩ 25 (by decide +kernel)

def grid_1_32_322 : Grid := ⟨⟨0,8,17⟩,⟨1,0,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_322 : Reject fun x => rho (chart9 grid_1_32_322 x) :=
  direct grid_1_32_322
  ⟨[0x7e3cf6ee7e5a7e00aa04beaaeeeabe00de96fceede5ade00fabe44aabefaee00f6967eeef6f0f600eeaefaaaaa40fa00fc3cdeeefcf0fc001414aaaa50500000,
    0x7e3cf6aa7e5a7e00aa04baaaaaeaba00de96fcaade5ade00babe00aabafaaa00f6967eaaf6f0f600aaaebaaaaa40ba00fc3cdeaafcf0fc001014aaaa10500000,
    0x40000004000000004000000400000000400000040000000140000005000000004000000400000000400000040000000040000004000000014000000500000].map (expand 9),
    [⟨2,[2,4,6]⟩, ⟨2,[2,128,130]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[6,384,390]⟩, ⟨3,[8,32,40]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[130,260,390]⟩, ⟨3,[152,288,440]⟩, ⟨2,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 30 (by decide +kernel)

def grid_1_32_324 : Grid := ⟨⟨0,8,18⟩,⟨1,0,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_324 : Reject fun x => rho (chart9 grid_1_32_324 x) :=
  direct grid_1_32_324
  ⟨[0x5c3ef6ee5c7a7e008c32faee8cbabe00fea6dcccfe6adc00feba00ccfebacc00d4b67eeed4f2f600c8babeeec832fa00fe2edcccfee2dc003232cccc32320000,
    0x5c3ee6665c7a6e008c32fa668cbabe00eea6dc44ee6adc00feba0044febacc00d4b66e66d4f2e600c8babe66c832fa00ee2edc44eee2dc003232cc4432320000,
    0x5c3ac4665c3a4c008c32d8668cba9c00cca2dc44cc2adc00dcba0044dcbacc00d4b24c66d4b2c400c8ba9c66c832d800cc2adc44cca2dc001032cc4410320000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,64,65]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[5,320,325]⟩, ⟨2,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[65,260,325]⟩, ⟨3,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 50 (by decide +kernel)

def grid_1_32_328 : Grid := ⟨⟨0,8,20⟩,⟨1,0,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_328 : Reject fun x => rho (chart9 grid_1_32_328 x) :=
  direct grid_1_32_328
  ⟨[0x7c3efee67e5a7e00b00efeeabeaabe00d69efeecde5ade00eaae0ee0eeaaee00fe9e76e6fcfaf600feaebaeaf00afa00fe3edcecf6fafc000e0ee0e00a0a0000,
    0x303c96e43c5a36001004fee014aa1e0090963ce4965a9c00e0ae04e0eeaae4009c9c30e490fa9000f4a410e0f00af000363690e430fa30000e0ee0e0000a0000,
    0xc00400018000010045440140014000006004000120000400e0440440a4400000c00400018000054041040500050000006004000120000040e4040000a0000].map (expand 9),
    [⟨2,[1,2,3]⟩, ⟨1,[1,64,65]⟩, ⟨2,[2,128,130]⟩, ⟨1,[3,192,195]⟩, ⟨2,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨2,[54,384,438]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[65,130,195]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 37 (by decide +kernel)

def grid_1_32_768 : Grid := ⟨⟨0,8,64⟩,⟨1,0,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_768 : Reject fun x => rho (chart9 grid_1_32_768 x) :=
  direct grid_1_32_768
  ⟨[0xfcbef6eedefa7e00be00beaabeaabe00f6befcee7efade00eeaaee00eeaaee00debe7eeefcfaf600faaafaaafa00fa007ebedeeef6fafc000000000000000000,
    0xfcbef6eedefa7e00be00beaabeaabe00f6befcee7efade00eeaaee00eeaaee00debe7eeefcfaf600faaafaaafa00fa007ebedeeef6fafc000000000000000000,
    0x54be54ee54fa5400be00beaabeaabe0054be54ee54fa5400eeaaee00eeaaee0054be54ee54fa5400faaafaaafa00fa0054be54ee54fa54000000000000000000].map (expand 9),
    [⟨1,[1,2,3]⟩, ⟨1,[1,4,5]⟩, ⟨1,[1,6,7]⟩, ⟨2,[2,4,6]⟩, ⟨1,[2,5,7]⟩, ⟨2,[2,16,18]⟩, ⟨2,[2,128,130]⟩, ⟨1,[2,144,146]⟩, ⟨1,[3,4,7]⟩, ⟨1,[3,5,6]⟩, ⟨2,[4,32,36]⟩, ⟨2,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[6,48,54]⟩, ⟨2,[6,384,390]⟩, ⟨1,[6,432,438]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨2,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨2,[16,128,144]⟩, ⟨1,[16,130,146]⟩, ⟨1,[18,36,54]⟩, ⟨1,[18,128,146]⟩, ⟨1,[18,130,144]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[48,384,432]⟩, ⟨1,[48,390,438]⟩, ⟨1,[54,384,438]⟩, ⟨1,[54,390,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[130,260,390]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 45 (by decide +kernel)

def grid_1_32_772 : Grid := ⟨⟨0,8,64⟩,⟨1,0,66⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_772 : Reject fun x => rho (chart9 grid_1_32_772 x) :=
  direct grid_1_32_772
  ⟨[0x30befaeedefabe007e0c7e667e6a7e00fabe30eebefade00eea6eeccee6aee00debebeee30fafa00f6a6f666f6c0f600bebedeeefafa3000cc0cccccccc0cc00].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[36,260,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[131,260,391]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 20 (by decide +kernel)

def grid_1_32_836 : Grid := ⟨⟨0,8,64⟩,⟨1,0,82⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_836 : Reject fun x => rho (chart9 grid_1_32_836 x) :=
  direct grid_1_32_836
  ⟨[0xccbafaeeeebabe00be307e66be9a7e00f6be30ee7efade00de9aeeccde9aee00eebabeeeccbafa00fa9af666fa30f6007ebedeeef6fa30003030cccc3030cc00,
    0xccbaea44ccbaae00ae306644ae9a660066be004466fa4400449acc44449acc00ccbaae44ccbaea00ea9a6644ea30660066be444466fa00000030cc440030cc00].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[8,32,40]⟩, ⟨1,[18,128,146]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[54,384,438]⟩, ⟨2,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨3,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨1,[131,260,391]⟩, ⟨1,[192,256,448]⟩, ⟨2,[192,320,384]⟩, ⟨1,[216,288,504]⟩]⟩ 34 (by decide +kernel)

def grid_1_32_840 : Grid := ⟨⟨0,8,64⟩,⟨1,0,84⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_32_840 : Reject fun x => rho (chart9 grid_1_32_840 x) :=
  direct grid_1_32_840
  ⟨[0xf0bef6eedefabe00be0c7e6abeaa7e00fabe0cee7efaee00eea6dec0eeaade00debebeeef0faf600f6a6fa6af600fa007ebeeeeefafa0c000c0cf0c00c00f000,
    0xf0bef6eedefa1c001c0c7e6a1caa7e00fabe0cee7efae600e6a6dec0e6aade00debe1ceef0faf600f6a6fa6af600fa007ebee6eefafa0c000c0cf0c00c00f000,
    0x9004504004901000100c0e6a10aa0e00300400400e3a400040a604c040aa0400040410409090500050a6306a500030000e044040303a0000000c90c000009000].map (expand 9),
    [⟨2,[1,2,3]⟩, ⟨2,[2,128,130]⟩, ⟨2,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨2,[54,384,438]⟩, ⟨2,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[130,261,391]⟩, ⟨2,[192,256,448]⟩, ⟨2,[192,320,384]⟩, ⟨2,[216,288,504]⟩]⟩ 40 (by decide +kernel)

def grid_1_32_1024 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,0⟩,⟨4,32,256⟩⟩

theorem ok_1_32_1024 : Reject fun x => rho (chart9 grid_1_32_1024 x) :=
  direct grid_1_32_1024
  ⟨[0xf6befcee7efade00de96deccde5ade00fabe00eebefaee00eeaaee00eeaaee007ebedeeef6fafc00fc3cfcccfcf0fc00bebeeeeefafa00000000000000000000,
    0xf6befcee7efade00de96deccde5ade00fabe00eebefaee00eeaaee00eeaaee007ebedeeef6fafc00fc3cfcccfcf0fc00bebeeeeefafa00000000000000000000,
    0x10104400101000001000660010000000226600002266000000000000000000001010440010100000100066001000000000000000000000].map (expand 9),
    [⟨1,[1,2,3]⟩, ⟨1,[1,4,5]⟩, ⟨1,[1,6,7]⟩, ⟨1,[1,128,129]⟩, ⟨1,[2,4,6]⟩, ⟨1,[2,5,7]⟩, ⟨1,[2,16,18]⟩, ⟨1,[3,4,7]⟩, ⟨1,[3,5,6]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[5,384,389]⟩, ⟨1,[6,48,54]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[18,36,54]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[36,260,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[129,260,389]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 38 (by decide +kernel)

def grid_1_32_1026 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,1⟩,⟨4,32,256⟩⟩

theorem ok_1_32_1026 : Reject fun x => rho (chart9 grid_1_32_1026 x) :=
  direct grid_1_32_1026
  ⟨[0xfcbe76eedefa76007e3c7e667e5a7e0050beaaee9cfaee00ee00eeaaeeaaee00debe76eefcfa7600f696f666f6f0f6009cbeeeee50faaa00aaaaaaaaaa00aa00,
    0xdcbe7600dcfa76007e346e667e526e0050beaacc14faee00cc00aaaacc88aa00dcbe7600dcfa7600f616e666f670e60014beeecc50faaa008888aaaa8800aa00,
    0xdc980000dc9800006614222266502200403688cc0472cc004400002244880000dc980000dc98000066142222665022000436cccc407288000088002200000000].map (expand 9),
    [⟨3,[2,4,6]⟩, ⟨1,[4,32,36]⟩, ⟨2,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[72,288,360]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[131,260,391]⟩, ⟨2,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 45 (by decide +kernel)

def grid_1_32_1032 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,4⟩,⟨4,32,256⟩⟩

theorem ok_1_32_1032 : Reject fun x => rho (chart9 grid_1_32_1032 x) :=
  direct grid_1_32_1032
  ⟨[0xf6bef4eedefa7e007e367e6c7e5a7e000abef0eeeefa3e00be0abea0beaabe00debe7eeef6faf400dc9cfc6cdcf0fc00eebe3eee0afaf000d0a0f0a0d000f000,
    0x460e706ecec23e005e267a605e487a00021ef0e6ced236009e08b2209eaab200ce0e3e6e46c27000dc9c0c24dcf00c00ce1e36e602d2f000d0a09020d0009000,
    0x4302088c008000006706000087000001cb0208850000010082020100a20008804082000c030000090042400f00400881c00200050b00010a0002010000000].map (expand 9),
    [⟨2,[1,2,3]⟩, ⟨2,[1,128,129]⟩, ⟨1,[2,16,18]⟩, ⟨1,[8,64,72]⟩, ⟨1,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[48,262,310]⟩, ⟨2,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[72,288,360]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[129,262,391]⟩, ⟨2,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 38 (by decide +kernel)

def grid_1_32_1042 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,9⟩,⟨4,32,256⟩⟩

theorem ok_1_32_1042 : Reject fun x => rho (chart9 grid_1_32_1042 x) :=
  direct grid_1_32_1042
  ⟨[0xe6befc666efade00de3cdc66de5adc00aabe50eeeefa9c00be00beaabeaabe006ebede66e6fafc00fc96dc66fcf0dc00eebe9ceeaafa500050aa50aa50005000,
    0x66aefc2266eade00cc34dc66cc52dc00aabe5066aafa14008c0014228caa140066aede2266eafc00cc16dc66cc70dc00aabe1466aafa500040aa502240005000].map (expand 9),
    [⟨2,[2,4,6]⟩, ⟨1,[2,16,18]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[6,48,54]⟩, ⟨2,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨2,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[88,288,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[131,260,391]⟩, ⟨2,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 33 (by decide +kernel)

def grid_1_32_1048 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,12⟩,⟨4,32,256⟩⟩

theorem ok_1_32_1048 : Reject fun x => rho (chart9 grid_1_32_1048 x) :=
  direct grid_1_32_1048
  ⟨[0xfcbef6ee7efade00de36de6cde5ade00f0be0aeebefaee00ee0aeea0eeaaee007ebedeeefcfaf600f69cf66cf6f0f600bebeeeeef0fa0a000aa00aa00a000a00,
    0x74ac46ec7ce2ce005e36de685e18de00f03e02ec34f8ce00c408cea0c4aace007cacceec74e24600d498922cd4f09200343eceecf0f802000aa00aa00a000a00,
    0x700000201c80080010008a6810088a00b01c00201050c4004400ce204480ce001c000820708000001018822410308200101cc420b050000000a00aa000000a00].map (expand 9),
    [⟨2,[1,2,3]⟩, ⟨2,[1,128,129]⟩, ⟨2,[2,16,18]⟩, ⟨2,[16,32,48]⟩, ⟨2,[32,256,288]⟩, ⟨2,[48,262,310]⟩, ⟨2,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨2,[88,288,376]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[129,262,391]⟩, ⟨3,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 41 (by decide +kernel)

def grid_1_32_1160 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,36⟩,⟨4,32,256⟩⟩

theorem ok_1_32_1160 : Reject fun x => rho (chart9 grid_1_32_1160 x) :=
  direct grid_1_32_1160
  ⟨[0xfcbec6cedefa7e00de9ccec67e5a3800f0bc0aceeef8bc00eea0ce0abeaabe007ebcdeeef6f8b800f636f6c6fcf0fc00bebeeeee0afaf0000a0a0a0af000f000,
    0xd08c068646783a00c494ce861c4a3000f0a4024a2cf8340040a04e022e283a0076b4d6e204e8b00060247242f4f030000cbcee2e00483000020a020a5000f000,
    0x80000002000010008084048608401000d004000208701000000000020e08180042a04000000080000004204204c0000004142000004810000008000a50001000].map (expand 9),
    [⟨1,[1,2,3]⟩, ⟨1,[1,128,129]⟩, ⟨1,[2,16,18]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,64,72]⟩, ⟨1,[36,256,292]⟩, ⟨1,[54,262,304]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[72,304,376]⟩, ⟨2,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨1,[129,262,391]⟩, ⟨2,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 33 (by decide +kernel)

def grid_1_36_70 : Grid := ⟨⟨0,8,32⟩,⟨1,2,64⟩,⟨2,3,128⟩,⟨4,16,256⟩⟩

theorem ok_1_36_70 : Reject fun x => rho (chart9 grid_1_36_70 x) :=
  direct grid_1_36_70
  ⟨[0xb8eedeee7e287e4ed4ee7eeebe84be2e72eebeeede42de8eeeeeeeeeeeeeeeeedeeeb8eef6c6f6a07eeed4eefa6afac0beee72eefcacfc60eeeeeeee00000000,
    0xb8eedeee7e287e4ed4ee7eeebe84be2e72eebeeede42de8eeeeeeeeeeeeeeeeedeeeb8eef6c6f6a07eeed4eefa6afac0beee72eefcacfc60eeeeeeee00000000,
    0x980098007628764e54005400ba84ba2e32003200dc42dc8eee00ee0000ee00ee9800980076c676a054005400ba6abac032003200dcacdc60ee00ee0000000000].map (expand 9),
    [⟨2,[4,16,20]⟩, ⟨2,[4,272,276]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,32,40]⟩, ⟨3,[16,256,272]⟩, ⟨2,[16,260,276]⟩, ⟨2,[20,260,272]⟩, ⟨2,[24,288,312]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨3,[40,272,312]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 53 (by decide +kernel)

def grid_1_36_72 : Grid := ⟨⟨0,8,32⟩,⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩⟩

theorem ok_1_36_72 : Reject fun x => rho (chart9 grid_1_36_72 x) :=
  direct grid_1_36_72
  ⟨[0x3a7edefc3e3a3e5c867eeefcbe06beacf07ebefcde50de9cfc7e3efcee6cee6cde7e3afcf656f630ee7e86fcfa6afac0be7ef0fcbc3cbcf03e7efcfc00000000,
    0x1a7e5a54363a361c866ec6c4aa06aaacf07cb0d4dc50dc9c6c6c2c44406c402c5a7e1a5476567630c66e86c4ea6aea80b07cf0d49c3c9cb02c6c6c4400000000,
    0x24202000212021882428280820282a8804080808050809800400000004000280242020002520230824282808242828080408080801080b00040000000000000].map (expand 9),
    [⟨2,[1,64,65]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,32,40]⟩, ⟨2,[16,256,272]⟩, ⟨2,[23,448,471]⟩, ⟨2,[24,288,312]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,320,352]⟩, ⟨3,[40,272,312]⟩, ⟨1,[96,288,320]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩]⟩ 41 (by decide +kernel)

def grid_1_36_130 : Grid := ⟨⟨0,8,32⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,1,256⟩⟩

theorem ok_1_36_130 : Reject fun x => rho (chart9 grid_1_36_130 x) :=
  direct grid_1_36_130
  ⟨[0x747ebeee7674762ecc7ef6eebe0cbea6be7e74eede1ede44f67ecceee666e6cc927efaeef612f6e2ee7e76eefa6afa6afa7e92eefc78fc88767eeeee00000000,
    0x347e3c0e56745626cc6ec48eae0caea63c7e340e5e1e5e44c46ecc8ea666a6c4927a9a8af012f0e26a6a620a086a08629a7a928af878f880626a6a0a00000000,
    0x101810001014102480088080800c80a410181000101c104480088080800480c490189080901090e0000800000008006090189080901890800008000000000000].map (expand 9),
    [⟨2,[4,256,260]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,32,40]⟩, ⟨2,[16,128,144]⟩, ⟨2,[23,448,471]⟩, ⟨2,[24,160,184]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨3,[40,144,184]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[192,320,384]⟩]⟩ 41 (by decide +kernel)

def grid_1_36_320 : Grid := ⟨⟨0,8,16⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_320 : Reject fun x => rho (chart9 grid_1_36_320 x) :=
  direct grid_1_36_320
  ⟨[0x307e7e6adef67e0ccc7ebea6eef6be0cfa7ede00bef6deccf66eeecc7ee6eeccde7ef6a630f6f6c0ee7efa6accf6fac0be7efcccfaf6fc007e6e0000f6e60000,
    0x103a764810b2760ccc2aba84cca2ba0cba2adc00baa2dccc762a00cc76a200cc103a768410b276c0cc2aba48cca2bac0ba2adcccbaa2dc00762a000076a20000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,64,65]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[5,320,325]⟩, ⟨2,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[65,260,325]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 32 (by decide +kernel)

def grid_1_36_324 : Grid := ⟨⟨0,8,18⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_324 : Reject fun x => rho (chart9 grid_1_36_324 x) :=
  direct grid_1_36_324
  ⟨[0x7c32faaa5e76be888c3ef6aaaeb67e88fe7a1288feb6de88fe66ee88fe66ee88d676beaaf432fa88ea7a7eaac8f2f688fe3efc88fef230883222cc883222cc88,
    0x5432faaa5476be888c3e76aa8cb67688fe7a1088feb654887666cc887666cc885476beaa5432fa88c87a76aac8f27688fe3e5488fef210883222cc883222cc88,
    0x4400000014000000140000004000000004000000440000004400000044000000000000005000000050000000040000004000000000000000000000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[64,128,192]⟩, ⟨3,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨2,[128,320,448]⟩, ⟨2,[152,288,440]⟩, ⟨3,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_1_36_326 : Grid := ⟨⟨0,8,19⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_326 : Reject fun x => rho (chart9 grid_1_36_326 x) :=
  direct grid_1_36_326
  ⟨[0x76387a6efed63e4cae1cfee6aeb6fe4cde5ab866de96deccf67eccee7ef6eeccfe5eb6e676b0f2c4ea7afe6eead0fec4fc3cdeeefcf0b8441818666690904444,
    0x7638326e76d6324caa0cfee6aaa6fe4cdc5a9866dc9698cc107e44ee10f644cc765e32e676b032c4aa6afe6eaac0fec4dc3c98eedcf098441018446610904444].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[8,32,40]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨2,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 38 (by decide +kernel)

def grids0 : List Grid := [
  grid_1_2_16,
  grid_1_2_20,
  grid_1_2_24,
  grid_1_2_64,
  grid_1_2_72,
  grid_1_2_128,
  grid_1_2_132,
  grid_1_2_288,
  grid_1_2_292,
  grid_1_2_296,
  grid_1_2_320,
  grid_1_2_328,
  grid_1_2_384,
  grid_1_2_388,
  grid_1_2_1152,
  grid_1_16_36,
  grid_1_16_256,
  grid_1_16_258,
  grid_1_16_292,
  grid_1_16_512,
  grid_1_16_516,
  grid_1_16_584,
  grid_1_18_32,
  grid_1_18_36,
  grid_1_18_64,
  grid_1_18_72,
  grid_1_18_260,
  grid_1_18_288,
  grid_1_18_292,
  grid_1_18_320,
  grid_1_18_328,
  grid_1_18_512,
  grid_1_18_516,
  grid_1_18_576,
  grid_1_18_584,
  grid_1_18_1024,
  grid_1_18_1026,
  grid_1_18_1032,
  grid_1_18_1056,
  grid_1_18_1064,
  grid_1_18_1152,
  grid_1_32_68,
  grid_1_32_72,
  grid_1_32_320,
  grid_1_32_322,
  grid_1_32_324,
  grid_1_32_328,
  grid_1_32_768,
  grid_1_32_772,
  grid_1_32_836,
  grid_1_32_840,
  grid_1_32_1024,
  grid_1_32_1026,
  grid_1_32_1032,
  grid_1_32_1042,
  grid_1_32_1048,
  grid_1_32_1160,
  grid_1_36_70,
  grid_1_36_72,
  grid_1_36_130,
  grid_1_36_320,
  grid_1_36_324,
  grid_1_36_326]

theorem checked0 : ∀ g ∈ grids0, Reject fun x => rho (chart9 g x) := by
  unfold grids0
  refine List.forall_mem_cons.mpr ⟨ok_1_2_16,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_20,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_24,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_64,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_72,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_128,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_132,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_288,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_292,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_296,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_320,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_328,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_384,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_388,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_2_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_36,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_256,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_258,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_292,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_512,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_516,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_16_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_32,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_36,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_64,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_72,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_260,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_288,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_292,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_320,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_328,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_512,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_516,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_576,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_1024,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_1026,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_1056,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_1064,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_18_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_68,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_72,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_320,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_322,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_324,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_328,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_768,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_772,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_836,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_840,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_1024,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_1026,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_1042,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_1048,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_32_1160,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_70,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_72,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_130,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_320,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_324,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_326,?_⟩
  simp
end

-- NinePriceData1
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def grid_1_36_328 : Grid := ⟨⟨0,8,20⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_328 : Reject fun x => rho (chart9 grid_1_36_328 x) :=
  direct grid_1_36_328
  ⟨[0x303efeea3e56beccbc0efee6bea63eccda5e3ee0de96decce66e8eecee66eeccfe5eb6e6f036f6c0fe6e3aeafcc6fac0be3edcecbaf63cc00e0ee0e0060680c0,
    0x303cfeea3c14bec8bc0c7e62bca43e48da1e3c60de965c48662e8ce86e26ecc87c1cb6e27034f6c0fc2c3a6afc847a40be3e5c68bab63c400e0ee0e0060680c0,
    0x101090c01010100800000040002000089210104090121008020000c000228008101012c01030920080000240800002001010104012321000000080c002020000].map (expand 9),
    [⟨2,[1,64,65]⟩, ⟨3,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨2,[55,448,503]⟩, ⟨2,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨2,[128,320,448]⟩, ⟨3,[152,288,440]⟩, ⟨1,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 43 (by decide +kernel)

def grid_1_36_384 : Grid := ⟨⟨0,8,32⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_384 : Reject fun x => rho (chart9 grid_1_36_384 x) :=
  direct grid_1_36_384
  ⟨[0x307efaae7e567e0ccc5ef68ebea6be0cfa7e30aede96deccf65ecc8eee66eeccde5abe8af630f6c0ee7a7eaafac0fac0be5ade8afcf0fc007e7aeeaa00000000,
    0x3e300650405004c00e0006a000a004303e000600000084000ec00600400084001a900230003080002a600200400080901a0002c040c000602a000200000000].map (expand 9),
    [⟨2,[8,16,24]⟩, ⟨2,[16,128,144]⟩, ⟨1,[19,192,211]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[144,296,440]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_1_36_386 : Grid := ⟨⟨0,8,33⟩,⟨1,2,64⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_386 : Reject fun x => rho (chart9 grid_1_36_386 x) :=
  direct grid_1_36_386
  ⟨[0x3a747a6edef6fe8cee5cfee6bea63e8cda5e9a44feb6deccfe76eecc6ee6eeccf656b6e674b2fec8ee7efe6ed8e2f2c8bc7cfcccfef2748854544444a2a28888,
    0x185418629eb69c8ca85ce8e22ea62c0c1a5e1a40dcb6de8cea56aac02ca62e0cb656b6e670b27a084e5e0e6688a28288bc5cbcc43ab230080454444482a28888,
    0x10500022001008802848282228002000085818001810108020402000200028003054202220102000004c002200000080205c3000301030000044000000000080].map (expand 9),
    [⟨2,[4,256,260]⟩, ⟨3,[8,16,24]⟩, ⟨2,[16,128,144]⟩, ⟨2,[55,448,503]⟩, ⟨2,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,384,448]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨3,[144,296,440]⟩, ⟨2,[192,256,448]⟩, ⟨2,[192,320,384]⟩]⟩ 41 (by decide +kernel)

def grid_1_36_520 : Grid := ⟨⟨0,8,64⟩,⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_520 : Reject fun x => rho (chart9 grid_1_36_520 x) :=
  direct grid_1_36_520
  ⟨[0x3c7ef6eedef6becc7e3c7e667e567e0cf67e3ceebef6deccde56de0cde96deccde7ebeee3cf6f6ccfa5afaaafa30fac0be7edeeef6f63cccf030f0c0f0f0f000].map (expand 9),
    [⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[16,128,144]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[24,192,216]⟩, ⟨1,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[48,384,432]⟩, ⟨1,[56,448,504]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[72,144,216]⟩, ⟨1,[72,288,360]⟩, ⟨1,[72,432,504]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[144,360,504]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[216,288,504]⟩, ⟨1,[216,360,432]⟩]⟩ 20 (by decide +kernel)

def grid_1_36_528 : Grid := ⟨⟨0,8,64⟩,⟨1,2,8⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_528 : Reject fun x => rho (chart9 grid_1_36_528 x) :=
  direct grid_1_36_528
  ⟨[0x307efaeedef6becc7e0c7ea67ea67e0cfa7e30eebef6deccde66deccde66deccde7ebeee30f6faccf66af66af6c0f6c0be7edeeefaf630ccfc00fc00fc00fc00,
    0x1008ba221080ba00000c00a200a60008ba081022ba801000002200cc002200cc1008ba221080ba00006a002a00c00080ba081022ba8010000000000000000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨2,[16,32,48]⟩, ⟨2,[16,128,144]⟩, ⟨1,[19,36,55]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 28 (by decide +kernel)

def grid_1_36_536 : Grid := ⟨⟨0,8,64⟩,⟨1,2,12⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_536 : Reject fun x => rho (chart9 grid_1_36_536 x) :=
  direct grid_1_36_536
  ⟨[0xc07efaeeeaf67accbe3cbe66be56be0cfa7ec0ee7af6eaccae56ae0cae96aeccea7e7aeec0f6faccb65ab6aab630b6c07a7eeaeefaf6c0cc0c300cc00cf00c00,
    0xc018d0666a907a441c1c1c221c101c04d018c0667a906a44a610a604a694a6006a187a66c090d044b658b622b610b6407a186a66d090c0440c100c400cd00c00,
    0x10000000000000000000000010000000000000].map (expand 9),
    [⟨3,[16,32,48]⟩, ⟨2,[16,128,144]⟩, ⟨3,[32,256,288]⟩, ⟨2,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,320,448]⟩, ⟨3,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 33 (by decide +kernel)

def grid_1_36_576 : Grid := ⟨⟨0,8,64⟩,⟨1,2,16⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_576 : Reject fun x => rho (chart9 grid_1_36_576 x) :=
  direct grid_1_36_576
  ⟨[0x307ee6eedef66ecc7e30aea67e56ae0cfa3acceebeb2eeccde5aeeccde96eeccde7e6eee30f6e6ccf656ea6af630eac0be3aeeeefab2ccccfc3c0000fcf00000,
    0x107666ee547666cc7630aaa67656aa0cba18cc44ba90cc44985a00cc989600cc547666ee107666cc7656aa6a7630aac0ba18cc44ba90cc44983c000098f00000,
    0x442222444422000010222200542200880800008880000088180000889000004444222200442200005422220010220088080000888000008818000088900000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨3,[8,32,40]⟩, ⟨2,[8,64,72]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 36 (by decide +kernel)

def grid_1_36_584 : Grid := ⟨⟨0,8,64⟩,⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_584 : Reject fun x => rho (chart9 grid_1_36_584 x) :=
  direct grid_1_36_584
  ⟨[0xc07ef6eee6f6beccb6007e66b6a67e0c7a7e1cee7ef6dccc6e6adc0c6e22dccce67ebeeec0f6f6ccf622faaaf6c0fac07e7edcee7af61ccc0c0cd0c00c00d000,
    0xc018f622a6d4be00b6007e66b6a67e0c7a5c1c223e90dc006a6adc0c6a22dccca618be22c0d4f600f222faaaf2c0fac03e5cdc227a901c000c0cd0c00c00d000,
    0x81022008000000000106600a6100c0008102200800000006a000c002200cc0008002200801000002200aa00c000c00008002200801000000c10c000001000].map (expand 9),
    [⟨3,[8,32,40]⟩, ⟨1,[8,64,72]⟩, ⟨3,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 41 (by decide +kernel)

def grid_1_36_640 : Grid := ⟨⟨0,8,64⟩,⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_640 : Reject fun x => rho (chart9 grid_1_36_640 x) :=
  direct grid_1_36_640
  ⟨[0x307efaeeeef67ecc7e307e6abea6be0cfa7e30ee7ef6eeccde5ade00ee66eeccde7ebeeeccf6f6ccf656f6a6fac0fac0be7edeeef6f6ccccfc3cfccc00000000,
    0x10583a0800a622003230326a22a622043a58100822a60000585a58000826080c900c1000c0c000801014102680c080c0100c900000c0c080101c108400000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,256,260]⟩, ⟨2,[8,16,24]⟩, ⟨2,[8,64,72]⟩, ⟨2,[16,128,144]⟩, ⟨2,[24,192,216]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[72,144,216]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 27 (by decide +kernel)

def grid_1_36_772 : Grid := ⟨⟨0,8,64⟩,⟨1,2,66⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_772 : Reject fun x => rho (chart9 grid_1_36_772 x) :=
  direct grid_1_36_772
  ⟨[0xfc7ef6eedef67ecc7e007e6a7e667e0cf67efcee7ef6deccee6aee00eea6eeccde7e7eeefcf6f6ccf666f6a6f600f6c07e7edeeef6f6fccccc0cccccccc0cc00,
    0xdc2a76eedca276cc2a002a2a2a662a08762adcee76a2dcccee2aee00eea2eeccdc2a76eedca276cca266a2a2a200a280762adcee76a2dccccc08cccccc80cc00,
    0x10081022108010000800082a080008081008102210801000222a220022a222001008102210801000800080a28000808010081022108010000008000000800000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨2,[16,128,144]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[144,288,432]⟩, ⟨1,[147,292,439]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 38 (by decide +kernel)

def grid_1_36_776 : Grid := ⟨⟨0,8,64⟩,⟨1,2,68⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_776 : Reject fun x => rho (chart9 grid_1_36_776 x) :=
  direct grid_1_36_776
  ⟨[0xc07efaeeeef67ecc7e3c7e667e567e0cfa7ec0ee7ef6eeccde56de0cde96deccee7e7eeec0f6faccfa5afaaafa30fac07e7eeeeefaf6c0ccf030f0c0f0f0f000,
    0xc00cea26ea846a04303c302630143004ea0cc0266a84ea049014900490949084ea0c6a26c084ea041a1a1a2a1a101a006a0cea26ea84c0041010100010901000,
    0x14002000000000000000000000000000000000009400000000000000000000000800020000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨2,[16,128,144]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨3,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_1_36_832 : Grid := ⟨⟨0,8,64⟩,⟨1,2,80⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_832 : Reject fun x => rho (chart9 grid_1_36_832 x) :=
  direct grid_1_36_832
  ⟨[0xcc6efaaaeee6be887e30baa67e56ba0c767e10ee76f6dcccde5aaaccde96aaccee6ebeaacce6fa88f656ba6af630bac0767edcee76f610ccfc3c0000fcf00000,
    0xcc2abaaacca2ba887630baa27656ba08762a10ee76a254ccde5a8888de968888cc2abaaacca2ba887656ba2a7630ba80762a54ee76a210ccfc3c0000fcf00000,
    0x44000000440000002200882222448800440000444400444400080000008000004400000044000000224488222200880044004444440000440008000000800000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨3,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨2,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨3,[216,288,504]⟩]⟩ 38 (by decide +kernel)

def grid_1_36_840 : Grid := ⟨⟨0,8,64⟩,⟨1,2,84⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_840 : Reject fun x => rho (chart9 grid_1_36_840 x) :=
  direct grid_1_36_840
  ⟨[0x1c7e7aee9cf67accb6007a66b6a67a0cb67ec0eebef6e2cc2e6ad80c2e22d8cc9c7e7aee1cf67accb622faaab6c0fac0be7ee2eeb6f6c0cc0c0cd0c00c00d000,
    0x1c186222149008002600786626a6780cb418c02216900000006a500c002250cc141808221c906200802252aa80c052c016180022b490c0000c0cd0c00c00d000,
    0x2000000000000000000000000000000000000000000000000000000000000000020080000000000000000000000008000000000000].map (expand 9),
    [⟨3,[8,32,40]⟩, ⟨2,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,320,384]⟩, ⟨3,[216,288,504]⟩, ⟨1,[64,128,192,256,320,384,448]⟩]⟩ 29 (by decide +kernel)

def grid_1_36_896 : Grid := ⟨⟨0,8,64⟩,⟨1,2,96⟩,⟨2,16,128⟩,⟨4,32,256⟩⟩

theorem ok_1_36_896 : Reject fun x => rho (chart9 grid_1_36_896 x) :=
  direct grid_1_36_896
  ⟨[0xcc7ef6ee9ef6becc7e307e6abea6be04f67ecceebef69eccde5ade00ae26aecc6e7e7eee30f6faccf616f626fac0fac07e7e6eeefaf630ccf43cf4cc00000000,
    0xc4500062988098803210322aaaa6aa040050c462988098805e585e00882688cc4808662a30507a4054145426c0c0c0806608482a7a503040d01cd0cc00000000,
    0x100000000000000000000000820004001000000000000000000000002000000000000000000000000000260000000000000000000000000008000000000000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨3,[8,16,24]⟩, ⟨2,[16,128,144]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨3,[144,360,504]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 32 (by decide +kernel)

def grid_1_36_1026 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,1⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1026 : Reject fun x => rho (chart9 grid_1_36_1026 x) :=
  direct grid_1_36_1026
  ⟨[0x707ebaee9ef6fecc7e707e2a7e167e4cdc7ee6eefef66eccee4ceee6eee6ee4c9e7efeee70f6baccf616f6e6f670f680fe7e6eeedcf6e6ccaa2aaa2aaa80aa80,
    0x707ebacc9ef6fecc7e707e2a7e167e4cdc7ee6eefef66eccaa4ceee6aae6ee4c9e7efecc70f6baccf616f6e6f670f680fe7e6eeedcf6e6ccaa2aaa2aaa80aa80,
    0x10108800101088001010082a101008088808000088800000004c006600c400441010880010108800101080a21010808088080000888000000008002200800000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨2,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨2,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[147,292,439]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 48 (by decide +kernel)

def grid_1_36_1032 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,4⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1032 : Reject fun x => rho (chart9 grid_1_36_1032 x) :=
  direct grid_1_36_1032
  ⟨[0x3a7af0eedeb6becc7e3a7e607e567e0cc67efceeeef67eccae06beacaea6be0cde7abeee3ab6f0ccfc5cfcacfc30fcc0ee7e7eeec6f6fcccf060f060f0c0f0c0,
    0x218002002921000101a102010521008020e002046c00000800280a48086800c0218102002920000181c082818100880460e002002c0000000400060008000c0,
    0x20000000000000000000000000000000a0000000000000000000000000000000080000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[40,320,360]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨2,[72,288,360]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 27 (by decide +kernel)

def grid_1_36_1040 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,8⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1040 : Reject fun x => rho (chart9 grid_1_36_1040 x) :=
  direct grid_1_36_1040
  ⟨[0x107efaee54f6becc7e5a7e007e967ecccc7ef6eeccf67eccba66aeccba66aecc547ebeee10f6faccf63cf6ccf6f0f600cc7e7eeeccf6f6ccba00ea00ba00ea00,
    0x1018fa881090be8832522a0032162acccc2a6644cca26644ba00aa44ba00aa441018be881090fa883234a2cc3270a200cc2a6644cca26644ba00aa00ba00aa00].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,288,292]⟩, ⟨1,[5,384,389]⟩, ⟨2,[16,32,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,256,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[88,288,376]⟩, ⟨2,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 31 (by decide +kernel)

def grid_1_36_1042 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,9⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1042 : Reject fun x => rho (chart9 grid_1_36_1042 x) :=
  direct grid_1_36_1042
  ⟨[0xba3a70eebab216ccde70de2ade16de4c667eccee66f6eeccbe4c9c66bee69c44ba3a16eebab270ccfc16fce6fc70fc80667eeeee66f6cccc502a502250805000,
    0xba2a1000baa21000cc401022cc04100022088822228088001008142210a21400ba2a1000baa21000cc041022cc4010002208882222808800102a502210805000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,288,292]⟩, ⟨3,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,260,292]⟩, ⟨1,[36,260,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨3,[88,288,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[147,292,439]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_1_36_1048 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,12⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1048 : Reject fun x => rho (chart9 grid_1_36_1048 x) :=
  direct grid_1_36_1048
  ⟨[0xf07e3aeebcf6deccde38d660de56d60cfc6ec6ee7ce6eeccee064eaceea44e0cbc7edeeef0f63accf65cd6acf630d6c07c6eeeeefce6c6cc0a600a600ac00ac0,
    0x3034122038701200981092209850920cb02402203060460088040aa488840a083834122030701200901cd6289030d6c030244620b060020008600a6008400a80,
    0x10000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨3,[16,32,48]⟩, ⟨2,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[88,288,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 28 (by decide +kernel)

def grid_1_36_1152 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,32⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1152 : Reject fun x => rho (chart9 grid_1_36_1152 x) :=
  direct grid_1_36_1152
  ⟨[0x307efaeebed6cecc3e307e6a9e96cecccc7cf6ee7ef6eeccbe0cbea6ee66eeccde5ebeeefaf630ccf656f6a6fcf0fc00ea7e7eeef2f4ccccfa6afa6a00000000,
    0x1038fae49a90c0403030726280904cc48c1c344e2696c4040c0cbc2604060c4c40581a2af0f0108c525096a6d8f09800081a7aa2009088c8aa0ab26a00000000,
    0x1030001000800000003062000000c00000000000000000040000260400080c4000100040100000100090a00000000000000a00000000000000020a00000000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[5,384,389]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,64,72]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 36 (by decide +kernel)

def grid_1_36_1154 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,33⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1154 : Reject fun x => rho (chart9 grid_1_36_1154 x) :=
  direct grid_1_36_1154
  ⟨[0xba7e50aa1ef6fe8cde1adc407e167e4ce67edcaafef666c8b6269484eee6ee44fe7e1cee70f6bac8fc7cdc0c76707600667edceedcf6e68c50405040aa80aa80,
    0xba5a10a202c62e885a1a184066162a4c222a98a2e2e2220022269084aae6ea442a2c1c2a30b0aa00ac7cd80c32706200664c942a8c84a68800405040a280a280,
    0x800000000000800080000000004000c000090008000000000001080804000400000100000000000000c180c0000000000001000000000000040104000808080].map (expand 9),
    [⟨2,[4,256,260]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,64,72]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 35 (by decide +kernel)

def grid_1_36_1160 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,36⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1160 : Reject fun x => rho (chart9 grid_1_36_1160 x) :=
  direct grid_1_36_1160
  ⟨[0xf07c3aeadef6bcccde50de0a7e567c0cfc7ec6eee6f67ccc4c6ceec6bea6bc0cbe7edeee18b6f0ccf236f6c6bc30fcc07a7aeeae86f4fccc0a0a0a0af0c0f0c0,
    0xd058182a1c94b08090409a0a3c543c04604002a202243c08404c804624a6300cb0708a82181090089232a2c63800584028082a0a0084408000080202808080c0].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,64,72]⟩, ⟨1,[36,256,292]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 31 (by decide +kernel)

def grid_1_36_1216 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,48⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1216 : Reject fun x => rho (chart9 grid_1_36_1216 x) :=
  direct grid_1_36_1216
  ⟨[0xfa5efaeeded6ceccda5a7e6a7e56ceccf67ef6eeaef6eeccee66bea6bea6eeccbe7ebeee30f630ccfc3cf6a6f230fc003e7c7eeeccf4cccc0000fa6afac00000,
    0x9a1892a204940c0408185a6a1614c44c625ab62a80924c4040423aa6aa82c0c43c3cbe6c10b010c89c3c362630309800001870c6c8d0888c0000f862c0c00000,
    0x1000100004000800000018281000000c000082000000000040000282000080c00410300000100000000030260000000000000000000000000000006240000000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[5,384,389]⟩, ⟨3,[8,48,56]⟩, ⟨2,[8,64,72]⟩, ⟨3,[16,72,88]⟩, ⟨1,[64,128,192]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 36 (by decide +kernel)

def grid_1_36_1218 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,49⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1218 : Reject fun x => rho (chart9 grid_1_36_1218 x) :=
  direct grid_1_36_1218
  ⟨[0x707e50eefef6fec87670dc40ded67644dc7edcee6ef66e8cee4c1c0c3e26ee4c967e94aabaf6ba8cf616dc84fcb0f680fe7edcaa66f666c8aa2a50405040aa00,
    0x206c502aaac2ea0066709440c2d622448c0cd82a66e62a882a4c1c0c22262e4c121a90a2b2b4a28832169884bcb0a6806a6a18a222806200aa2a10400040aa00,
    0x10008000000000401040804000400000180000000000000c100c0004080c0000000000008000000080800080008008001000000000000800100000000000].map (expand 9),
    [⟨2,[4,256,260]⟩, ⟨3,[8,48,56]⟩, ⟨2,[8,64,72]⟩, ⟨3,[16,72,88]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 35 (by decide +kernel)

def grid_1_36_1224 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,52⟩,⟨4,32,256⟩⟩

theorem ok_1_36_1224 : Reject fun x => rho (chart9 grid_1_36_1224 x) :=
  direct grid_1_36_1224
  ⟨[0x3a7a3aaebef6bccc7a3ade0ad6967c0cc27ec6ee7ef67cccbe06eec6ee66bc0c5e7cdeeef0f6f0ccfc5cf6c694f0fcc0cc7eeeeabcb4fcccf0600a0a0a00f0c0,
    0x1238220a34143008383a0a0210943c0c804082822ca43c80a000aac60e66b004505092a2b0949080504c1046108050c08048882a08004808e0400a0a08008040].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨3,[8,48,56]⟩, ⟨2,[8,64,72]⟩, ⟨3,[16,72,88]⟩, ⟨1,[36,256,292]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 31 (by decide +kernel)

def grid_1_36_2050 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,1⟩⟩

theorem ok_1_36_2050 : Reject fun x => rho (chart9 grid_1_36_2050 x) :=
  direct grid_1_36_2050
  ⟨[0x747ebeee9af2facc7c747c2e7e127e48cc7ef6eeeef67eccfa48fae2fae2fa48be7e74eefaf29accd61ed644ded2de88f67eccee7ef6eeccaa22aa88aa22aa88,
    0x1004102410801a00243424263210320800040420008000004040406040c24048100410241a801000941c94048892888004040020008000000020008000220088,
    0x40002000c000000000000000000000000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[16,256,272]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[24,320,344]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[72,272,344]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 27 (by decide +kernel)

def grid_1_36_2052 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,2⟩⟩

theorem ok_1_36_2052 : Reject fun x => rho (chart9 grid_1_36_2052 x) :=
  direct grid_1_36_2052
  ⟨[0x127efaeefcf6becc7e127e6a7e747e0cee7ef6eeccf67eccbe2ebea6be84be0cfa7e12eebef6fcccfc78fc00fcb4fcccf67eeeee7ef6cccccc44cccccc44cccc,
    0x1228482084b03800600060683414340c8426628200f63600a206a2a2be84be0c4828122038b084002068200090b090c06226848236f6000000440088004400c8].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨1,[8,16,24]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,48,56]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,40,56]⟩, ⟨1,[16,256,272]⟩, ⟨1,[24,32,56]⟩, ⟨1,[24,40,48]⟩, ⟨1,[24,320,344]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[72,272,344]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 33 (by decide +kernel)

def grid_1_36_2064 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩⟩

theorem ok_1_36_2064 : Reject fun x => rho (chart9 grid_1_36_2064 x) :=
  direct grid_1_36_2064
  ⟨[0x307efaeedef4bec43e563ea63e303ec0cc7ef6eeeef67eccbe6abe6abac0bac0fa7e30eebef4dec49e3c9ecc9ef09e00f67eccee7ef6eeccae00ae00ae00ae00,
    0x3074b06090d0bac4165616a4122012c0c03c44a24cb066801a681a621ac01ac0b0743060bad090c41c241ccc18f01800443cc0a266b04c808e008e002a002a00,
    0x14002400000040000000000000000000400040004000400000000000000000000400440090000000000000000000000000000000000000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨3,[16,32,48]⟩, ⟨2,[16,256,272]⟩, ⟨1,[19,384,403]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[104,272,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_1_36_2066 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,9⟩⟩

theorem ok_1_36_2066 : Reject fun x => rho (chart9 grid_1_36_2066 x) :=
  direct grid_1_36_2066
  ⟨[0x1a7eba6e14d6bec8f654f62ef612f648ee7e6e6ec8d6e6c8be48bee2b4e2b448ba7e1a6ebed614c8fc1efc44fcd2fc086e7eee6ee6d6c8c84422448844224488,
    0x10441a2014c21e0816001626341234004c40422040c2440880088022248224081a4410201ec214089c189c041480140842404c2044c240080022008800220088].map (expand 9),
    [⟨2,[4,32,36]⟩, ⟨3,[16,32,48]⟩, ⟨1,[16,256,272]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[104,272,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 28 (by decide +kernel)

def grid_1_36_2068 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,10⟩⟩

theorem ok_1_36_2068 : Reject fun x => rho (chart9 grid_1_36_2068 x) :=
  direct grid_1_36_2068
  ⟨[0xfc7ebeee12f6faccf612f66af674f60ccc7e7eeeeef6f6ccfa2cfaa6fa84fa0cbe7efceefaf612ccde78de00deb4decc7e7ecceef6f6eecc224422cc224422cc,
    0x1c2a1c221070780052005220d234d2080c280e4880b0c208b20cb222a804a80c1c2a1c2278701000d028d000d284d20c0e280c48c2b080080044008c020402cc].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨2,[16,32,48]⟩, ⟨2,[16,256,272]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨2,[104,272,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_1_36_2112 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,16⟩⟩

theorem ok_1_36_2112 : Reject fun x => rho (chart9 grid_1_36_2112 x) :=
  direct grid_1_36_2112
  ⟨[0x307eb2ae5ef6fac87630b6a67e56f0c0cc6e72eecee6f2c8ae0cfa62ae86fac0ba3edeecbeb630ccdc58fcccde967c00f27ecc8e7ef688ccea660000ee660000,
    0x103402001016b080303000223016d0c0080822008c06f0c0080832208a86a0c010185c281214004018184c4c0806400040108800200288000042000000660000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨3,[8,32,40]⟩, ⟨2,[8,64,72]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_1_36_2114 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,17⟩⟩

theorem ok_1_36_2114 : Reject fun x => rho (chart9 grid_1_36_2114 x) :=
  direct grid_1_36_2114
  ⟨[0x9a36beee34b6faccd6127626f6747e48ec6e72eecce67ac8ae2cfa62ae84fa48f87e50eebef69a88fc78dc44f4b49a88727e8cee7676ea8c4044aa884444aa88,
    0x12120442109458000202460610144248a820724284040208a820226280841a08b8341000101400883038d0401094808822008000621000080040008800440008].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨3,[8,32,40]⟩, ⟨2,[8,64,72]⟩, ⟨1,[19,384,403]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_1_36_2116 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,18⟩⟩

theorem ok_1_36_2116 : Reject fun x => rho (chart9 grid_1_36_2116 x) :=
  direct grid_1_36_2116
  ⟨[0xf47cfa2e10f6be8cf6747e6af6123e0ccc7af6eeeaf67eccfa48bea6fae2be0cbe7e10a6fad6f48cde1ebc00ded2fccc767ee8aaf6f6cc882222c8cc2222cccc,
    0x5050aa2210d01a00707030623012300c800894262082340cc248bc22e2c23c0c1a581020fad0000090189000d0d290cc4046800866460c08000200480002004c].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨3,[8,32,40]⟩, ⟨2,[8,64,72]⟩, ⟨1,[19,384,403]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 28 (by decide +kernel)

def grid_1_36_2118 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,19⟩⟩

theorem ok_1_36_2118 : Reject fun x => rho (chart9 grid_1_36_2118 x) :=
  direct grid_1_36_2118
  ⟨[0x565ebaea38f0becc7656f6a27a30f684ea6e7eaec8e6f68cea6aba2aeac0be84be7e98eafaf21644fc3cdc88f8f0de04f67accee7af6eecc8800664488006644,
    0x1050aaa21050ae04165682a2101084840a4a0aaa08e006048a6a8a2a28c02284ba580000baf004043c3c080830f00404100840e210a040440800424408004644,
    0xa2000000000010100020001000040800020000000000000800020000000408000000a0000000001000001090000400000000000000000000004400000444].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨3,[8,32,40]⟩, ⟨2,[8,64,72]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨3,[72,304,376]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 29 (by decide +kernel)

def grid_1_288_560 : Grid := ⟨⟨0,8,16⟩,⟨1,16,24⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_288_560 : Reject fun x => rho (chart9 grid_1_288_560 x) :=
  direct grid_1_288_560
  ⟨[0xfc7e7e00f6de7eaadef67eaa7efc7e00f67edeaafcdede007ef6deaadefcde00de7ef6aa7edef6aafcf6f600f6fcf6007e7efc00dedefc00f6f6fc00fcfcfc00].map (expand 9),
    [⟨2,[2,4,6]⟩, ⟨1,[2,32,34]⟩, ⟨1,[2,128,130]⟩, ⟨1,[2,160,162]⟩, ⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨1,[6,96,102]⟩, ⟨1,[6,384,390]⟩, ⟨1,[6,480,486]⟩, ⟨2,[32,64,96]⟩, ⟨2,[32,128,160]⟩, ⟨2,[64,256,320]⟩, ⟨2,[96,384,480]⟩, ⟨2,[128,256,384]⟩, ⟨2,[160,320,480]⟩]⟩ 19 (by decide +kernel)

def grid_1_288_564 : Grid := ⟨⟨0,8,16⟩,⟨1,16,26⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_288_564 : Reject fun x => rho (chart9 grid_1_288_564 x) :=
  direct grid_1_288_564
  ⟨[0x3076be0cfadcbe66de76be6abedcbe00fa76dea630dcdeccbe76de6adedcde00de76faa6bedcfa663076fac0fadcfa00be76300cdedc30ccfa7630c030dc3000,
    0x2054aa04aa54aa668a54aa40aa54aa00aa548a0420548accaa548a408a548a008a54aa04aa54aa662054aa40aa54aa00aa5420048a5420ccaa54204020542000,
    0x4000000000000004000000000000000040000004400000040000000000000000400000000000000400000000000000004000000440000004000000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,64,68]⟩, ⟨1,[4,320,324]⟩, ⟨2,[32,64,96]⟩, ⟨3,[32,128,160]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨3,[96,384,480]⟩, ⟨3,[128,256,384]⟩, ⟨1,[131,260,391]⟩, ⟨2,[160,320,480]⟩]⟩ 33 (by decide +kernel)

def grid_1_288_576 : Grid := ⟨⟨0,8,16⟩,⟨1,16,32⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_288_576 : Reject fun x => rho (chart9 grid_1_288_576 x) :=
  direct grid_1_288_576
  ⟨[0x767e3cf6debeaaee767e5a7efcbe00fa7ede96fcdeee00bef6de5adefcee00ee76f6967edefaaa0076f6f0f6fcfa00be7efc3cdede0000faf6fcf0fcfc0000,
    0x44000c000022000044004800002200222288848800000022228848880000000044008400002200004400c0000022002222880c88000000222288c088000000].map (expand 9),
    [⟨1,[2,4,6]⟩, ⟨1,[2,128,130]⟩, ⟨1,[4,256,260]⟩, ⟨1,[6,384,390]⟩, ⟨2,[8,64,72]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨2,[128,256,384]⟩, ⟨2,[184,320,504]⟩]⟩ 27 (by decide +kernel)

def grid_1_288_580 : Grid := ⟨⟨0,8,16⟩,⟨1,16,34⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_288_580 : Reject fun x => rho (chart9 grid_1_288_580 x) :=
  direct grid_1_288_580
  ⟨[0xcc7eba30bade7e66eef6ba9abafc7e00f67ede9a30deeecc7ef6de9adefcee00ee7eba9abadef666ccf6ba30bafcf6007e7e3030dedeccccf6f6303030fccc00,
    0xcc10aa30aa460044cc10aa9aaa64000000448a9a2046cc4400448a9a8a64cc00cc10aa9aaa460044cc10aa30aa640000004420308a46cc44004420302064cc00].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨3,[8,64,72]⟩, ⟨1,[34,128,162]⟩, ⟨3,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨1,[102,384,486]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 28 (by decide +kernel)

def grid_1_288_584 : Grid := ⟨⟨0,8,16⟩,⟨1,16,36⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_288_584 : Reject fun x => rho (chart9 grid_1_288_584 x) :=
  direct grid_1_288_584
  ⟨[0xf05ebe0cb6de7a6adaf4beaabefc7a00fa7eaea60cdedac07af6aeaaaefcda00da5eb6a6bedefa6af0f4b600b6fcfa007a7e0c0caedef0c0faf60c000cfcf000,
    0xd016be0cb65e4a6a50f4beaabef44a00707eaea60c5e50c04a36aeaaaef450005016b6a6be5e706ad0f4b600b6f470004a7e0c0cae5ed0c070360c000cf4d000,
    0xd000be0cb6500a400004beaabe500a006006aea60c5000400a20aeaaae5000000000b6a6be506040d004b600b65060000a060c0cae50d04060200c000c50d000,
    0x400000000000000000000000000000004000000000000000000000000000000040000000000000000000000000000000400000000000000000].map (expand 9),
    [⟨3,[2,128,130]⟩, ⟨5,[8,64,72]⟩, ⟨5,[64,256,320]⟩, ⟨7,[128,256,384]⟩, ⟨5,[184,320,504]⟩]⟩ 49 (by decide +kernel)

def grid_1_288_1040 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,8⟩,⟨4,64,256⟩⟩

theorem ok_1_288_1040 : Reject fun x => rho (chart9 grid_1_288_1040 x) :=
  direct grid_1_288_1040
  ⟨[0x767696badc6eccee76765abadc6e00dc6ebaaaf6ceae00dce6baaa7eecae00ee76763cbadce6cc007676f0badce600dc6eba007eceea00dce6ba00f6ecea00].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨2,[32,64,96]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨2,[128,256,384]⟩, ⟨1,[184,320,504]⟩]⟩ 19 (by decide +kernel)

def grid_1_288_1042 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,9⟩,⟨4,64,256⟩⟩

theorem ok_1_288_1042 : Reject fun x => rho (chart9 grid_1_288_1042 x) :=
  direct grid_1_288_1042
  ⟨[0xaa7ede3c10dede66aaf6de5abafcde00766ebe00fccebeaa76e6beaadeecbe00aa7efc96badefc66aaf6fcf010fcfc00766e50aadece50aa76e65000fcec5000,
    0xaa22cc3000449800aa22cc120044980022448800640098222244882246009800aa22cc1200449800aa22cc300044980022440022460010222244000064001000].map (expand 9),
    [⟨1,[2,32,34]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨1,[6,96,102]⟩, ⟨3,[32,64,96]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 29 (by decide +kernel)

def grid_1_288_1048 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,12⟩,⟨4,64,256⟩⟩

theorem ok_1_288_1048 : Reject fun x => rho (chart9 grid_1_288_1048 x) :=
  direct grid_1_288_1048
  ⟨[0xb07ede360adede6cb876de58aa7cde00fc76ce08f6ceeea07cf6ceaadef4ee00b87ed69caadef66cb076d6f00a7cf6007c760aa0dece0aa0fcf60a00f6f40a00,
    0xb034c632025c82683050c6588a54820070040a0002800a202c600aaa8a440a003034829c8a5cc624b05082300254c6002c040aa08a800aa070600a0002440a00].map (expand 9),
    [⟨1,[2,32,34]⟩, ⟨3,[32,64,96]⟩, ⟨3,[64,256,320]⟩, ⟨1,[96,262,358]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 30 (by decide +kernel)

def grid_1_288_1152 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,64⟩,⟨4,64,256⟩⟩

theorem ok_1_288_1152 : Reject fun x => rho (chart9 grid_1_288_1152 x) :=
  direct grid_1_288_1152
  ⟨[0x7e3e3cbade3e66bef6da5aeedcde00fc78ba00f2dcbaab7ad2eeaadedcee00ee7eb696bedcb666baf6fcf000fcf8009e1efaaa7adefaaaf2b40000bcfc0000,
    0x32000c0210086400004848044448000c00200080440222080040008444400004008084004400462032c0c00010c00084000000000000aa000000000c000000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨3,[8,32,40]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 25 (by decide +kernel)

def grid_1_288_1154 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,65⟩,⟨4,64,256⟩⟩

theorem ok_1_288_1154 : Reject fun x => rho (chart9 grid_1_288_1154 x) :=
  direct grid_1_288_1154
  ⟨[0xaa7ede9610dedeccbef65e5aaefc7e00d67ebaaafcdeba00def6eaaa7cfcea00ae7efc3cbedefccc10f6f6f0aafcf4007e7e5000dede5000fcf6aa00f6fcaa00,
    0x2100006001080c40444024220004000060000aa00000000000002aa24002000024408240400004c001040602010200000004000080040008000020000002000,
    0x800000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[2,32,34]⟩, ⟨1,[4,256,260]⟩, ⟨1,[6,352,358]⟩, ⟨3,[8,32,40]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 24 (by decide +kernel)

def grid_1_288_1160 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,68⟩,⟨4,64,256⟩⟩

theorem ok_1_288_1160 : Reject fun x => rho (chart9 grid_1_288_1160 x) :=
  direct grid_1_288_1160
  ⟨[0xf07cce9c08deccc6eef63e5bbefc3a00f07eeea0e6deea03def63eaa7efc3e00be7ef637aedef6460af6fcf0f0ecfc007e7e0a0adede0a0ae6f4f000b0fcf000,
    0x10408c8400408c86a8940042840400009008022086140202421018282000280090106024a8146042000018e00040080000100a0a42500a0a8600100080004000,
    0x40000000000000000000000000000000000000000000000000000000000000042000000000000000000000000000000020000000000000000].map (expand 9),
    [⟨1,[2,32,34]⟩, ⟨3,[8,32,40]⟩, ⟨1,[102,262,352]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 26 (by decide +kernel)

def grid_1_292_568 : Grid := ⟨⟨0,8,18⟩,⟨1,16,28⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_292_568 : Reject fun x => rho (chart9 grid_1_292_568 x) :=
  direct grid_1_292_568
  ⟨[0x4c323ebc7e9af6ec6e36feda7e3cbe00fe72e69eccd22eccfe32aecaeefcee00ea32fe8efa56becec8f23ef8faf0f600f23e8cbce21eccccf232c4f8c0300c00].map (expand 9),
    [⟨2,[32,64,96]⟩, ⟨2,[32,128,160]⟩, ⟨2,[64,256,320]⟩, ⟨2,[96,384,480]⟩, ⟨2,[128,256,384]⟩, ⟨2,[160,320,480]⟩]⟩ 18 (by decide +kernel)

def grid_1_292_576 : Grid := ⟨⟨0,8,18⟩,⟨1,16,32⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_292_576 : Reject fun x => rho (chart9 grid_1_292_576 x) :=
  direct grid_1_292_576
  ⟨[0x4422feb8be96faaa4466fe9abe3cbe00ee3a469eecde00cceeb246dacefc44004466fe9afa5abeaa4422feb8faf0fa00ee3a64bc021244cceeb264f820300000].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨2,[8,64,72]⟩, ⟨1,[64,256,320]⟩, ⟨1,[68,256,324]⟩, ⟨2,[128,256,384]⟩, ⟨2,[184,320,504]⟩]⟩ 18 (by decide +kernel)

def grid_1_292_584 : Grid := ⟨⟨0,8,18⟩,⟨1,16,36⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_292_584 : Reject fun x => rho (chart9 grid_1_292_584 x) :=
  direct grid_1_292_584
  ⟨[0x94323e8c7e567a6e94b6feea7e3c7e007e7ac4aecc1ed0c47e328ceaccfcd400d432feaefa9a7e6ed4f23ec8faf07a003e3e8c8cc0d2d4c43e32c4c8c030d000,
    0x40000000000000004000000000000000000000000000000000000000000000040000000000000004000000000000000000000].map (expand 9),
    [⟨2,[8,64,72]⟩, ⟨2,[64,256,320]⟩, ⟨2,[128,256,384]⟩, ⟨2,[184,320,504]⟩]⟩ 20 (by decide +kernel)

def grid_1_292_640 : Grid := ⟨⟨0,8,18⟩,⟨1,16,64⟩,⟨2,32,128⟩,⟨4,64,256⟩⟩

theorem ok_1_292_640 : Reject fun x => rho (chart9 grid_1_292_640 x) :=
  direct grid_1_292_640
  ⟨[0x4c32f6bc4c5af6ee9eb4feeabe3cbe00cc7ad69ecc12d6ccbe74aeea9efcee00e676fe9ee68676aef0f222c8f2f06a00ee3e74bceecefc8c323248c830300000,
    0x12c698004a028a8824aa008814ae00485a00984802c4880024ae200054aa0040064498620644aee0f00008f07048006202449840c6448c3030480820300000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨3,[8,32,40]⟩, ⟨3,[32,128,160]⟩, ⟨3,[128,256,384]⟩, ⟨3,[160,344,504]⟩]⟩ 30 (by decide +kernel)

def grid_1_292_1042 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,9⟩,⟨4,64,256⟩⟩

theorem ok_1_292_1042 : Reject fun x => rho (chart9 grid_1_292_1042 x) :=
  direct grid_1_292_1042
  ⟨[0xee72d6bcdc1adeeeee365edafe7cde00be7eba8cbcd650aabef6feea9e7c9c00ee367c9efed6fceeee72f4f8dcb0fc00723adcae521a9caa72b298c870b05000,
    0xee32d69ccc1adeaaee325ed8cc7cde00ae7e988cacd650aaaef698ea8e7c9c00ee327c9cccd6fcaaee32f4d8ccb0fc00623a98ae421a9caa62b298c860b05000,
    0xee32568ccc02dc22ee3256c8cc64dc002676888804561022267688aa04749800ee32748ccc46dc22ee3274c8cc20dc00623288aa401298226232888840301000,
    0xee224488cc009822ee224488cc00980000768888045610220076888804741000ee224488cc009822ee224488cc00980000328888401210220032888840301000,
    0x402000000000000042000000000000000000000000000000000000000000000400200000000000040200000].map (expand 9),
    [⟨2,[4,64,68]⟩, ⟨2,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨7,[32,64,96]⟩, ⟨3,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨7,[128,256,384]⟩, ⟨1,[179,324,503]⟩, ⟨6,[184,320,504]⟩]⟩ 64 (by decide +kernel)

def grid_1_292_1048 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,12⟩,⟨4,64,256⟩⟩

theorem ok_1_292_1048 : Reject fun x => rho (chart9 grid_1_292_1048 x) :=
  direct grid_1_292_1048
  ⟨[0xfc32debcce5256a8fc725edaee3cde00ec36c28efe9e02a8fcb68ee8de3cce00f43e5e9ce69edea8f432def8c6f0560038728eac1a52cea82872c2c83af00200,
    0xa0200008c44002a0b0220080c404c60028364208181402282834068018140a00302002184404c68020220290444002002072040810500a082070408010500200].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨3,[32,64,96]⟩, ⟨2,[64,256,320]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 26 (by decide +kernel)

def grid_1_292_1152 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,64⟩,⟨4,64,256⟩⟩

theorem ok_1_292_1152 : Reject fun x => rho (chart9 grid_1_292_1152 x) :=
  direct grid_1_292_1152
  ⟨[0x4c32febc7e4af6eefeb65cdaccecdc009c3e328cbe94faeffe768eeadcfccc00c676fe9ef6867eeefef2d4f8cc00fc10d87afeaefa5abeee3232c8c830300000,
    0xc02302c004030a822224c4084c448001c3402843014008a003688428c4cc800c4620004028622a80242d068cc00dc00883222062248028a3030c0c010300000,
    0x1000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨1,[4,256,260]⟩, ⟨1,[5,384,389]⟩, ⟨3,[8,32,40]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 30 (by decide +kernel)

def grid_1_292_1154 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,65⟩,⟨4,64,256⟩⟩

theorem ok_1_292_1154 : Reject fun x => rho (chart9 grid_1_292_1154 x) :=
  direct grid_1_292_1154
  ⟨[0xe62ad69adc52dccc5e267eda6e7c7610b6369aaabc9770ccdef62aaa3e75ea00ee6e5cb8fc0efcccd462feb86620f6003272dc8c50529ccd98b26288bab0a200,
    0x20214924842948844066282264c60002234082a10940088d064022a207428000e4c54a84c0ed4c8404082b82000200002400c885050048c90900288a0b02200,
    0x8000000000000000000000000000000000000000000000080000000000000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨3,[8,32,40]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 26 (by decide +kernel)

def grid_1_292_1160 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,68⟩,⟨4,64,256⟩⟩

theorem ok_1_292_1160 : Reject fun x => rho (chart9 grid_1_292_1160 x) :=
  direct grid_1_292_1160
  ⟨[0xfc72de9cce1ad6ce6e76feda7e3c7e00fc7ec2acfed62ace9eb6feeab43cbc00f6367ebee6d6fece4e32f4f8ecf07c003a3a868e1a1aceced2f238c8f0f0e000,
    0xc480480004824e463008042408004054c0084054000a0c3014a02038200030200a204044040a0000000020206000101a0080021086828090000880e00000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨3,[8,32,40]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 27 (by decide +kernel)

def grid_1_292_2066 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,9⟩⟩

theorem ok_1_292_2066 : Reject fun x => rho (chart9 grid_1_292_2066 x) :=
  direct grid_1_292_2066
  ⟨[0xe676fe8ce6167eaec432fa9ae678f600967a388cb6d2f8ae94f274aab678bc00ee3e7c9cee56fc8ceef2f48acc38f8007632c8ae569a088c76328caa54b84400,
    0x40006080401464004430780246087000805a00888212880a0470240224182400c0005480c0145000c6304002c40848000212888a001a00082430040204180400].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨3,[32,64,96]⟩, ⟨2,[32,256,288]⟩, ⟨3,[128,256,384]⟩, ⟨3,[216,288,504]⟩]⟩ 26 (by decide +kernel)

def grid_1_292_2068 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,10⟩⟩

theorem ok_1_292_2068 : Reject fun x => rho (chart9 grid_1_292_2068 x) :=
  direct grid_1_292_2068
  ⟨[0xc4327e9ef65a7eaee634fee8e60cf600f836eeacf896aeacc83632c8fa3c7a00f67a5ebcc4125e8ce6b4d6e8e6ccde0030768c8c30decc8c32766ac800fc2200,
    0x40025c08600a148866205280660c5200b012280cb016288880302280a0042200e0421408c0025c88e2245280e20452003056080c3016088820340080004c0000,
    0x480000].map (expand 9),
    [⟨3,[32,64,96]⟩, ⟨2,[32,256,288]⟩, ⟨3,[128,256,384]⟩, ⟨3,[216,288,504]⟩]⟩ 29 (by decide +kernel)

def grid_1_292_2112 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,32⟩⟩

theorem ok_1_292_2112 : Reject fun x => rho (chart9 grid_1_292_2112 x) :=
  direct grid_1_292_2112
  ⟨[0x4c32febcf69676ea4e76fe9af6f0f600bc3e328cfa5aacea9eb6eec2f8f0fa007e7ad698ceceeccceeb65e9acc30fc007e76eaae1212ccc86e76a6e230300000,
    0x203018a00000000004909000f0400004302208020000a80814040280f000000c284008400e84086c0400020c2000000050400000120c48025400a200300000].map (expand 9),
    [⟨1,[1,128,129]⟩, ⟨3,[8,64,72]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 26 (by decide +kernel)

def grid_1_292_2116 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,34⟩⟩

theorem ok_1_292_2116 : Reject fun x => rho (chart9 grid_1_292_2116 x) :=
  direct grid_1_292_2116
  ⟨[0xc466febc2e52f66ee632feda760c7e00d07a668cbe96f86ed0f032e2be1cbc00ee2e5c9cae12fc4cfef2d6daccccfc0032328eae18de00cc2232eaeac8fc4400,
    0x2018a000421020000030800004040040200000281690080010028000040000002014000000100802a0108080c4000002220808005400002212888a00480000].map (expand 9),
    [⟨3,[8,64,72]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 24 (by decide +kernel)

def grid_1_292_2118 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,35⟩⟩

theorem ok_1_292_2118 : Reject fun x => rho (chart9 grid_1_292_2118 x) :=
  direct grid_1_292_2118
  ⟨[0x6666fe9ef6d27eaa4c22fed8b6b4f600da7a66afbe1afaeed8f22ac8beb4ae00fe3ef4b8cc0adeccfef27cb8ae64dc00ba328c88545622c8ba32c8c854746600,
    0x662441064820228402250980484040008582422a01a8a4a4852004802940600002004b84402c0084cc218b80404440022308480445600082032888804540400,
    0x40000].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨3,[8,64,72]⟩, ⟨3,[128,256,384]⟩, ⟨3,[152,352,504]⟩]⟩ 29 (by decide +kernel)

def grid_1_576_1120 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,48⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1120 : Reject fun x => rho (chart9 grid_1_576_1120 x) :=
  direct grid_1_576_1120
  ⟨[0xfa7efcbef6de00eebef6defa7efcee00de5a7e3cbe96ee00de967e5abe3cee00be7edebe7edeeeeefaf6fcfaf6fc0000fc3cf696fa5a0000fcf0f6f0faf00000,
    0xba76dcba76dc00eeba76dcba76dcee00dc4a762cba86ee00dc86764aba2cee00ba76dcba76dceeeeba76dcba76dc0000dc2c7686ba4a0000dce076e0bae00000,
    0xee000000000000ee00004a002c0086ee000086004a002cee00000000000000eeee0000000000000000002c0086004a000000e000e000e00000].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨3,[8,64,72]⟩, ⟨3,[8,128,136]⟩, ⟨2,[64,256,320]⟩, ⟨2,[64,260,324]⟩, ⟨2,[68,256,324]⟩, ⟨2,[68,260,320]⟩, ⟨3,[72,384,456]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,320,456]⟩]⟩ 42 (by decide +kernel)

def grid_1_576_1122 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,49⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1122 : Reject fun x => rho (chart9 grid_1_576_1122 x) :=
  direct grid_1_576_1122
  ⟨[0x4066f6beecccaaee26667efaceccaa006e50de968c9caaaa6e36de5a8c9caa0026667ebececcaaee4066f6faecccaa00e636fc3c4050aaaae650fcf04050aa00,
    0x224404888800002222444088880000221044048898000022324440889800002222440488880000002244408888000022324404001000002210444000100000].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨2,[8,64,72]⟩, ⟨2,[8,128,136]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨2,[72,384,456]⟩, ⟨2,[128,256,384]⟩, ⟨2,[136,320,456]⟩]⟩ 18 (by decide +kernel)

def grid_1_576_1128 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,52⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1128 : Reject fun x => rho (chart9 grid_1_576_1128 x) :=
  direct grid_1_576_1128
  ⟨[0xa7e7c1ed6deb0aa6e761ebadedcb6007e0a1e1ccec6bca07e661e1aceccbc006e7e1e1ededeb6aa0a767cbad6dcb0007c6cd6160a0ab0a07c00d6f00a00b000,
    0x86c181ec0c6a0a06c641a10cec4a0006e0a1a1cc6c6a0a06e661a1ac6cca0006c6c1a1ecec6a0a008641810c0c4a000606c1216020aa0a0600012f00200a000,
    0x8000810c000a0a06064100000c4000000081018c0c000a000641010c0c4000060001010000000a008640800c0c4a000606002120202a0a0600002e00200a000].map (expand 9),
    [⟨3,[8,64,72]⟩, ⟨3,[8,128,136]⟩, ⟨3,[64,256,320]⟩, ⟨3,[72,384,456]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,320,456]⟩]⟩ 30 (by decide +kernel)

def grid_1_576_1136 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,56⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1136 : Reject fun x => rho (chart9 grid_1_576_1136 x) :=
  direct grid_1_576_1136
  ⟨[0x7ef6befcdefaeeeef67efadefcbe007e5ade3cee96be007e96de5aee3cbe00ee7e7ebededebeee00f6f6fafcfcfa00f63cfc96005afa00f6f0fcf000f0fa00,
    0x2244aacc888800002244aacc88880066104410001022006610441000102200002244aacc888800002244aacc88880066104410001022006610441000102200].map (expand 9),
    [⟨1,[1,2,3]⟩, ⟨1,[1,6,7]⟩, ⟨1,[2,5,7]⟩, ⟨1,[3,5,6]⟩, ⟨3,[24,64,88]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 30 (by decide +kernel)

def grids1 : List Grid := [
  grid_1_36_328,
  grid_1_36_384,
  grid_1_36_386,
  grid_1_36_520,
  grid_1_36_528,
  grid_1_36_536,
  grid_1_36_576,
  grid_1_36_584,
  grid_1_36_640,
  grid_1_36_772,
  grid_1_36_776,
  grid_1_36_832,
  grid_1_36_840,
  grid_1_36_896,
  grid_1_36_1026,
  grid_1_36_1032,
  grid_1_36_1040,
  grid_1_36_1042,
  grid_1_36_1048,
  grid_1_36_1152,
  grid_1_36_1154,
  grid_1_36_1160,
  grid_1_36_1216,
  grid_1_36_1218,
  grid_1_36_1224,
  grid_1_36_2050,
  grid_1_36_2052,
  grid_1_36_2064,
  grid_1_36_2066,
  grid_1_36_2068,
  grid_1_36_2112,
  grid_1_36_2114,
  grid_1_36_2116,
  grid_1_36_2118,
  grid_1_288_560,
  grid_1_288_564,
  grid_1_288_576,
  grid_1_288_580,
  grid_1_288_584,
  grid_1_288_1040,
  grid_1_288_1042,
  grid_1_288_1048,
  grid_1_288_1152,
  grid_1_288_1154,
  grid_1_288_1160,
  grid_1_292_568,
  grid_1_292_576,
  grid_1_292_584,
  grid_1_292_640,
  grid_1_292_1042,
  grid_1_292_1048,
  grid_1_292_1152,
  grid_1_292_1154,
  grid_1_292_1160,
  grid_1_292_2066,
  grid_1_292_2068,
  grid_1_292_2112,
  grid_1_292_2116,
  grid_1_292_2118,
  grid_1_576_1120,
  grid_1_576_1122,
  grid_1_576_1128,
  grid_1_576_1136]

theorem checked1 : ∀ g ∈ grids1, Reject fun x => rho (chart9 g x) := by
  unfold grids1
  refine List.forall_mem_cons.mpr ⟨ok_1_36_328,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_384,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_386,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_520,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_528,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_536,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_576,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_640,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_772,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_776,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_832,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_840,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_896,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1026,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1040,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1042,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1048,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1154,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1160,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1216,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1218,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_1224,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2050,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2052,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2064,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2066,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2068,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2112,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2114,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2116,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_36_2118,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_560,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_564,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_576,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_580,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_1040,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_1042,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_1048,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_1154,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_288_1160,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_568,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_576,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_640,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_1042,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_1048,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_1154,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_1160,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_2066,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_2068,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_2112,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_2116,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_292_2118,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1120,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1122,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1128,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1136,?_⟩
  simp
end

-- NinePriceData2
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def grid_1_576_1138 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,57⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1138 : Reject fun x => rho (chart9 grid_1_576_1138 x) :=
  direct grid_1_576_1138
  ⟨[0xaa7efcbef6de50eeeef6defa7efcbe00de507e96ee9cbeaade367e5aee9cbe00ee7edebe7edebeeeaaf6fcfaf6fc5000fc36f63caa5050aafc50f6f0aa505000,
    0x4000000000000004000002200000000000000880000000000000088000000000400002200000000400000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨1,[4,256,260]⟩, ⟨1,[4,320,324]⟩, ⟨3,[24,64,88]⟩, ⟨2,[64,256,320]⟩, ⟨1,[64,260,324]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 21 (by decide +kernel)

def grid_1_576_1140 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,58⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1140 : Reject fun x => rho (chart9 grid_1_576_1140 x) :=
  direct grid_1_576_1140
  ⟨[0xc87efebef4de32eeaef6fefa5efcfe00fe125eb4aedefe88fe565e5aaefcfe00ae7efebe5edefeeec8f6fefaf4fc3200fe74f41ec8123288fe30f4f0c8303200,
    0x8866668844cc22888866668844cc6600aa12461088102288aa564610881022008866668844cc66888866668844cc2200aa74641088102288aa30641088102200,
    0x1000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000000].map (expand 9),
    [⟨1,[4,64,68]⟩, ⟨3,[24,64,88]⟩, ⟨3,[64,256,320]⟩, ⟨1,[68,256,324]⟩, ⟨1,[68,260,320]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 35 (by decide +kernel)

def grid_1_576_1144 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,60⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1144 : Reject fun x => rho (chart9 grid_1_576_1144 x) :=
  direct grid_1_576_1144
  ⟨[0xb07ef4befcde0aaebcf65eba7efc6e00de0a5e1cb6c4cea0de665e1ab6ccce00bc7e5ebe7ede6eaeb0f6f4bafcfc0a00f664f416b00a0aa0f600f4f0b0000a00,
    0x804000a43c400a00804040a02c404a00860a401c20c04a808666401020cc4a00804040a42c404a00804000a03c400a0096600016200a0a20960000f020000a00,
    0x8000400010004000000000000000000000000000000000000000000000000000200000001000000000].map (expand 9),
    [⟨3,[24,64,88]⟩, ⟨3,[64,256,320]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,320,504]⟩]⟩ 28 (by decide +kernel)

def grid_1_576_1152 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,64⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1152 : Reject fun x => rho (chart9 grid_1_576_1152 x) :=
  direct grid_1_576_1152
  ⟨[0x7efcbef6defaeebef67efadefcee007e007e3cbe96beaade96de5aeeccee00ee7edebe7edebeeefaf6f6fafcfc0000f666f696fa5afaaafcf0fcf000000000,
    0x762c3c62c880c238623210cc4ce6003e002c2c389228a2c89248524c4cce0064644c2c324828c280606010bcdc000066646400021a028a98b098d000000000].map (expand 9),
    [⟨2,[1,16,17]⟩, ⟨2,[4,256,260]⟩, ⟨2,[7,368,375]⟩, ⟨3,[8,16,24]⟩, ⟨3,[8,128,136]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 34 (by decide +kernel)

def grid_1_576_1154 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,65⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1154 : Reject fun x => rho (chart9 grid_1_576_1154 x) :=
  direct grid_1_576_1154
  ⟨[0xaa6ad6badcdc50eeb6764ed26cecea008e0ad6969e9cbe0076367252ee6cea00ee6e7cbededebeee50f6d8d2a6e8aa006c6c7c2c50505000f650e4d0aaa0aa00,
    0x80010109c8010a202024202044c08000a0a10108090000036120252242c20000c6464284000008a00008080a0000000042c4c2c005010004050c0d020a00000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨3,[8,16,24]⟩, ⟨2,[8,128,136]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 25 (by decide +kernel)

def grid_1_576_1156 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,66⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1156 : Reject fun x => rho (chart9 grid_1_576_1156 x) :=
  direct grid_1_576_1156
  ⟨[0xc87e94bcfede32eefef6fef21eecac00ce48fcb4cedeee225e565e5aae0ca800ae7e1ebedad6f6ee32f6fef2c4ecc800ae2efe1e32123222f430f4f0c8c0c800,
    0x8080010c8c422e2545050520c04880008088890ce5e2622445440520c0c880026261434c04062e2200070a280c08800242e3c1e001022222020003088808800].map (expand 9),
    [⟨1,[1,16,17]⟩, ⟨3,[8,16,24]⟩, ⟨3,[8,128,136]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 30 (by decide +kernel)

def grid_1_576_1160 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,68⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1160 : Reject fun x => rho (chart9 grid_1_576_1160 x) :=
  direct grid_1_576_1160
  ⟨[0xd074fc9cd6de0aeeeef6dad87cfcb600de509e9ceec6ee0a7e667e5abc3cbc00b67e36bececeeeee0ae6d6f8fcf8f000f636f6360a0a0a0aec00fcf0b0f0b000,
    0xc0508484c4c40a4868641808242400000050840480c40a0a6c66185a0c24000032323434cac0cac8086400c020000000b232b63600020a0a280008d0b0301000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨3,[8,128,136]⟩, ⟨1,[68,256,324]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 30 (by decide +kernel)

def grid_1_576_1164 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,70⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1164 : Reject fun x => rho (chart9 grid_1_576_1164 x) :=
  direct grid_1_576_1164
  ⟨[0x387ef4befedec2eeaef65efafefcfe005e185e14ae8eae82fea6fe5afefcfe00fe7efebe5edeaeeec2f6fefaf4fc3800fe7efebec242c282f4c0f4f038303800,
    0x381050929c8c82e6a6260c58e0580200181850108e8ea68236a65e5ae8f880006a70e0aa0c4c8ece4064f470301020004a7a4abe4042828224c024f038300800].map (expand 9),
    [⟨1,[1,16,17]⟩, ⟨1,[7,368,375]⟩, ⟨3,[8,16,24]⟩, ⟨3,[8,128,136]⟩, ⟨1,[68,256,324]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 37 (by decide +kernel)

def grid_1_576_1166 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,71⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1166 : Reject fun x => rho (chart9 grid_1_576_1166 x) :=
  direct grid_1_576_1166
  ⟨[0x9256febee4de28aeaef6fa7a5cfcfa00b612febeae84ae284e065a5afe5cfa00fe7e4cbeeeceaeae68e6f0f89ed492007474641468482828ee60faf092909200,
    0x2028a82808c2822022652504c5400001010a2be8084222802064252485c000060540404c08888882022c0501080000064740404084828284260d0d080100000,
    0x100000002000000000000000000000000000000000000000000000000000000004000000080000000000000000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨3,[8,128,136]⟩, ⟨1,[68,256,324]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 27 (by decide +kernel)

def grid_1_576_1408 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,192⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1408 : Reject fun x => rho (chart9 grid_1_576_1408 x) :=
  direct grid_1_576_1408
  ⟨[0x7a76763ebcde00eee6e6ceea7edcbe003e003c3cbc92beaade92dc5acecccc003e667ebcdcce66ee00f63c78f6cce8007666e696f85a6aaafcf0fcf000000000].map (expand 9),
    [⟨1,[1,16,17]⟩, ⟨1,[4,256,260]⟩, ⟨1,[7,368,375]⟩, ⟨2,[8,16,24]⟩, ⟨2,[128,256,384]⟩, ⟨2,[184,368,456]⟩]⟩ 20 (by decide +kernel)

def grid_1_576_1410 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,193⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1410 : Reject fun x => rho (chart9 grid_1_576_1410 x) :=
  direct grid_1_576_1410
  ⟨[0x506edcbab6dcaaeeee7664eacaecaa009e0adc92b69caa0076367652ee6cee009e7edeba6edceeeeaa7676d2dcfc4000ec6c4c2c50504000e250f6d0aaa0aa00,
    0xa0020402440080000000000001010900000221200520824200010000000044008440000000088000000040c0c2c00100000201000d00000a000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨3,[8,16,24]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,368,456]⟩]⟩ 22 (by decide +kernel)

def grid_1_576_1412 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,194⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1412 : Reject fun x => rho (chart9 grid_1_576_1412 x) :=
  direct grid_1_576_1412
  ⟨[0x323efebcc0dcc8eeaeb65eb2fcfcfe00fa486ab0fedefe225e565e5aac0ca600f67cfebc5e9eaeeec8d6d4fafeec3000e62eae1e32123222f430f4f0c8c0c000,
    0x200c2820004808c0020204b2c8888000c0080880065e4e22445254520004a0004024e830140080a20000400008042000220e001c301000020010103000808000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,368,456]⟩]⟩ 28 (by decide +kernel)

def grid_1_576_1416 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,196⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1416 : Reject fun x => rho (chart9 grid_1_576_1416 x) :=
  direct grid_1_576_1416
  ⟨[0xa78d6beeccef0eebaf63cbadefcee00ce50d69ceec6e60a76666e5a9c3cbe00ee70debc7e9eaeaef0f6fc7ad6fc0a00f632f6360a0a020aec00ecf0b0f0f000,
    0x83000084004c0080226249010000800445004044082800a6046085a10140400c85000002c8680aae044600800000000a21290340002020a200028c01030a000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,368,456]⟩]⟩ 28 (by decide +kernel)

def grid_1_576_1420 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,198⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1420 : Reject fun x => rho (chart9 grid_1_576_1420 x) :=
  direct grid_1_576_1420
  ⟨[0xc27ef6bef4de38eabef6fed25afcae005e185e10ae8eae827ea6de5abef8ee00ae7e5ebefedeeeee38f6f478fcfcc200fe7afebec242c282f0c0f4f038303800,
    0x40204422400c08280204000008080c0040100010048424821406445080a0200004000088e004080000240050140000004a0a00aa400000822000005000102000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,368,456]⟩]⟩ 24 (by decide +kernel)

def grid_1_576_1422 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,199⟩,⟨4,64,256⟩⟩

theorem ok_1_576_1422 : Reject fun x => rho (chart9 grid_1_576_1422 x) :=
  direct grid_1_576_1422
  ⟨[0x283ea4aefade82eaf2e64efadebcae00fa12f0beae84ae2816060e5ada5cfe00ae7ef6ae5ecefe6c92f65a5094fc2800f474e41428482828f660def092908200,
    0x281080001a820282106448c210102000b010009228800828020202521054c4002800c4000c4c466c10820050800020002454600428080828102046d010108000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨1,[68,256,324]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,368,456]⟩]⟩ 26 (by decide +kernel)

def grid_1_584_1158 : Grid := ⟨⟨0,8,128⟩,⟨1,16,36⟩,⟨2,32,67⟩,⟨4,64,256⟩⟩

theorem ok_1_584_1158 : Reject fun x => rho (chart9 grid_1_584_1158 x) :=
  direct grid_1_584_1158
  ⟨[0xf276263e90d8584a4ee6fedaaeacb000b272fe2e58144e48ae06aeaaaeaca400b416aebedade5c4ef0f694fa6ef0720094149484d8d8d8486e600a00f2607200,
    0x30322626101058480646c2ca8c8820003032a226181048480602828aacac2000100484845810084a60600008606020000414848498d848486060080040600000,
    0x4000000000000000000000000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨2,[8,128,136]⟩, ⟨3,[128,256,384]⟩, ⟨3,[136,368,504]⟩]⟩ 27 (by decide +kernel)

def grid_1_584_1414 : Grid := ⟨⟨0,8,128⟩,⟨1,16,36⟩,⟨2,32,195⟩,⟨4,64,256⟩⟩

theorem ok_1_584_1414 : Reject fun x => rho (chart9 grid_1_584_1414 x) :=
  direct grid_1_584_1414
  ⟨[0xd85e94be6edaf2eafef6aebafaec5e00fe72fa2e5e145a48a606aeaafcacf6005e7efeae8e9edaeef2f66efa10b8700094149484f8d8f84862602e00f060f200,
    0x40280024000a00e884000000010321026080400480000008a00a42000000000040c00000020602280000000001414040408d800480040000050204000,
    0x4000000000000000000000000].map (expand 9),
    [⟨3,[8,16,24]⟩, ⟨3,[128,256,384]⟩, ⟨3,[184,368,456]⟩]⟩ 24 (by decide +kernel)

def grid_18_35_72 : Grid := ⟨⟨1,2,32⟩,⟨2,3,64⟩,⟨4,8,128⟩,⟨8,16,256⟩⟩

theorem ok_18_35_72 : Reject fun x => rho (chart9 grid_18_35_72 x) :=
  direct grid_18_35_72
  ⟨[0x2bde7dee8d7eb7ee47bedbeeeeeeeeeee7b8d7eeebd47beeed72bdeeeeeeeeeeed7ebb4ee7bedd2eebde778eeeeeeeeecff6ffa06ffaffc0affcff6000000000,
    0x2bde7dee8d7eb7ee47bedbeeeeeeeeeee7b8d7eeebd47beeed72bdeeeeeeeeeeed7ebb4ee7bedd2eebde778eeeeeeeeecff6ffa06ffaffc0affcff6000000000,
    0x1101000011010000110100000000000011010000110100001101000000000000110100001101000011010000000000001101000011010000110100000000000].map (expand 9),
    [⟨1,[4,128,132]⟩, ⟨1,[16,256,272]⟩, ⟨1,[28,384,412]⟩]⟩ 55 (by decide +kernel)

def grid_18_35_260 : Grid := ⟨⟨1,2,4⟩,⟨2,3,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_35_260 : Reject fun x => rho (chart9 grid_18_35_260 x) :=
  direct grid_18_35_260
  ⟨[0x2db47ede77ee4eee4e7edebedeee8eeeebdeb8b4dbeee2eeeebe7e7ebeeeeeeee77ede7ebd24ee4eeedebede7e4eee8ecffaf6faffcaaca0a0f0f0f0f0a06060,
    0x1101010110000000010101010000000010010100100000000100000100000000110101011000000001010101000000001001010010000000010000010000000].map (expand 9),
    [⟨1,[8,32,40]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,288,296]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,256,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_18_35_264 : Grid := ⟨⟨1,2,8⟩,⟨2,3,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_35_264 : Reject fun x => rho (chart9 grid_18_35_264 x) :=
  direct grid_18_35_264
  ⟨[0x2bd47e7e7dee4eee47eedeeedbee8eeee77eb2d4d7eee4eeedee74eebdeee8eeedbedebebb84ee2eebeebeee77eeeeeecffafcfaff6aaac0af00fa00ff006600,
    0x1101010110000000100100011000000011010101100000001001000110000000010001011000000010010000000000000100010110000000100100000000000].map (expand 9),
    [⟨1,[4,16,20]⟩, ⟨1,[4,128,132]⟩, ⟨1,[4,144,148]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[16,132,148]⟩, ⟨1,[20,128,148]⟩, ⟨1,[20,132,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_18_35_328 : Grid := ⟨⟨1,2,24⟩,⟨2,3,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_35_328 : Reject fun x => rho (chart9 grid_18_35_328 x) :=
  direct grid_18_35_328
  ⟨[0x8db87e7eb7ee4eeeee72deeeeeee8eeeebdeb2d47beee4eeeebe74eeeeeee8eee77edebedd28ee2eeedebeeeee42eeee6ff6fcfaffc6aac000fcfa0000ac6600,
    0x101000010000000010100000000000001010000100000000101000000000000010100001000000001010000000000000101000010000000010100000000000].map (expand 9),
    [⟨1,[4,128,132]⟩, ⟨1,[32,256,288]⟩, ⟨1,[60,384,444]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 26 (by decide +kernel)

def grid_18_35_1025 : Grid := ⟨⟨1,2,64⟩,⟨2,3,128⟩,⟨4,16,1⟩,⟨8,32,256⟩⟩

theorem ok_18_35_1025 : Reject fun x => rho (chart9 grid_18_35_1025 x) :=
  direct grid_18_35_1025
  ⟨[0x6ffc3a9a7dee4eeec9d4fa7ef3ee6aee4736defa9feecaeeeeeee4e4eeeee4e4ed7ede7eff6caa0ae7fa7efaddc0ee6aafdefade7706eecaaaaaa0a0aaaaa0a0,
    0x1101010110000000110101011000000011010101100000000000404000004040110101011000000011010101100000001101010110000000000000000000000].map (expand 9),
    []⟩ 28 (by decide +kernel)

def grid_18_35_1032 : Grid := ⟨⟨1,2,64⟩,⟨2,3,128⟩,⟨4,16,8⟩,⟨8,32,256⟩⟩

theorem ok_18_35_1032 : Reject fun x => rho (chart9 grid_18_35_1032 x) :=
  direct grid_18_35_1032
  ⟨[0x2b9e7e987dce4eae8d5ebe54b76e2ece473ede32dbae8e6eeeeeeeeeeeeeeeeea9f69ef699c6cea0c5fa5efa556a6ec063fc3efc33acae60ee00ee00ee00ee00,
    0x19010901188008001501050114400400130103011220020e00e00000000e00001101016118000800110101a114000400110101c11200020e000e000e000e000].map (expand 9),
    [⟨2,[4,16,20]⟩, ⟨1,[16,32,48]⟩, ⟨2,[32,256,288]⟩, ⟨2,[48,268,316]⟩]⟩ 29 (by decide +kernel)

def grid_18_35_2049 : Grid := ⟨⟨1,2,64⟩,⟨2,3,128⟩,⟨4,16,256⟩,⟨8,32,1⟩⟩

theorem ok_18_35_2049 : Reject fun x => rho (chart9 grid_18_35_2049 x) :=
  direct grid_18_35_2049
  ⟨[0x6ffc7ede39aa4eeecd94fe3ef7ae6eae43769efedfeaceaeeeeeeeeeee44ee44e7def6fcd7eea0aaef7adcd07feae6eaadfe7076fdaeeceaaaaaaaaaaa00aa00,
    0x1101010110000000110101011000000011010101100000000000000004400440110101011000000011010101100000001101010110000000000000000000000].map (expand 9),
    []⟩ 28 (by decide +kernel)

def grid_18_35_2052 : Grid := ⟨⟨1,2,64⟩,⟨2,3,128⟩,⟨4,16,256⟩,⟨8,32,4⟩⟩

theorem ok_18_35_2052 : Reject fun x => rho (chart9 grid_18_35_2052 x) :=
  direct grid_18_35_2052
  ⟨[0x29be7cde79e84aee85deb67eb5e42cee437edabed3e286eeeeeeeeeeeeeeeeeeaf969c969fe6cae0cf5a565a5fea6ce06f3c3a3c3feca6e0e0e0e0e0e0e0e0e0,
    0x91018181900080005101414150004000310121213000200e00e00000000e000011018101106080001101410110a040001101210110c0200e000e000e000e000].map (expand 9),
    [⟨2,[8,32,40]⟩, ⟨1,[16,32,48]⟩, ⟨2,[16,256,272]⟩, ⟨2,[48,268,316]⟩]⟩ 29 (by decide +kernel)

def grid_18_36_67 : Grid := ⟨⟨1,2,32⟩,⟨2,4,64⟩,⟨4,3,128⟩,⟨8,16,256⟩⟩

theorem ok_18_36_67 : Reject fun x => rho (chart9 grid_18_36_67 x) :=
  direct grid_18_36_67
  ⟨[0x3eba7afe9eceaefedaf8dcfeec7c6efe765ed6feeae6f2fef4b6bcfefefefefefa7ebe3aeebede8efcdefad87eeefc6cdef67e56f6faeee2befcf6b400000000,
    0x3a3a3a3a8e8e8e8ed8d8d8d86c6c6c6c56565656e2e2e2e2b4b4b4b4000000003a3a3a3a8e8e8e8ed8d8d8d86c6c6c6c56565656e2e2e2e2b4b4b4b400000000].map (expand 9),
    [⟨1,[8,16,24]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,272,280]⟩, ⟨1,[16,256,272]⟩, ⟨1,[16,264,280]⟩, ⟨1,[24,256,280]⟩, ⟨1,[24,264,272]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,192,224]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[32,448,480]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,160,192]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[160,352,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,288,480]⟩, ⟨1,[192,320,384]⟩, ⟨1,[192,352,416]⟩, ⟨1,[224,256,480]⟩, ⟨1,[224,288,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 38 (by decide +kernel)

def grid_18_36_72 : Grid := ⟨⟨1,2,32⟩,⟨2,4,64⟩,⟨4,8,128⟩,⟨8,16,256⟩⟩

theorem ok_18_36_72 : Reject fun x => rho (chart9 grid_18_36_72 x) :=
  direct grid_18_36_72
  ⟨[0x3fde7bfc0feeb7fc53beddfc6c7eeefc773ad7fc7bc6ebfc7df0bdfc7efc7efc7b7e3f5c77becfac7ddef39c7eeefc6c5ff6ff306ffaffc03ffcfff000000000,
    0xb4e735c0feeb7fc41bedddc4c7eec7c7722d77c7bc2e3dc7df0bdfc78707c5c7b7e3f5c77becfac79cef19c7c6ef46c4f72ff304bf2ffc00de0f5f000000000,
    0x20000000280000000400000004000000040000000400040008000400000004002000040028000000040000000400000004000000040000000800000000000].map (expand 9),
    [⟨2,[1,32,33]⟩, ⟨2,[16,256,272]⟩, ⟨2,[31,480,511]⟩, ⟨1,[32,320,352]⟩, ⟨1,[32,384,416]⟩, ⟨1,[64,160,224]⟩, ⟨1,[64,288,352]⟩, ⟨1,[64,384,448]⟩, ⟨1,[64,416,480]⟩, ⟨1,[96,128,224]⟩, ⟨1,[96,256,352]⟩, ⟨1,[96,288,320]⟩, ⟨1,[96,416,448]⟩, ⟨1,[128,288,416]⟩, ⟨1,[128,320,448]⟩, ⟨1,[128,352,480]⟩, ⟨1,[160,256,416]⟩, ⟨1,[160,288,384]⟩, ⟨1,[160,352,448]⟩, ⟨1,[224,320,416]⟩, ⟨1,[224,352,384]⟩]⟩ 48 (by decide +kernel)

def grid_18_36_260 : Grid := ⟨⟨1,2,4⟩,⟨2,4,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_260 : Reject fun x => rho (chart9 grid_18_36_260 x) :=
  direct grid_18_36_260
  ⟨[0x3f367ede777e5cfc5cfcdebede7e9cfc7bde3a36db7ef0fc7ebefcfcbe7efcfc777ede7e3f36fc5c7edebedefc5cfc9c5ffaf6faff5a3c3030f0f0f0f030f0f0,
    0x3f367ede777e5cfc5cfc9ebede7e9cbc7bde2a26db7ee0ec2eaebcbcae2ebcbc777ede7e3f36fc5c7edebe9efc5cbc9c5ffae6eaff5a2c2020a0b0b0a020b0b0,
    0x8082828000808043c20202c342404000000000000000000000000000000000008082828000808043c24242c34200000000000000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,288,296]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,256,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[215,296,511]⟩]⟩ 52 (by decide +kernel)

def grid_18_36_264 : Grid := ⟨⟨1,2,8⟩,⟨2,4,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_264 : Reject fun x => rho (chart9 grid_18_36_264 x) :=
  direct grid_18_36_264
  ⟨[0x3fc67eee7b7e5cfc53fcde7edd7e9cfc77ee36c6d77ef0fc7d7ef0fcbd7efcfc7bbedebe3f06fcac7deebeeef36cfc6c5ffafafaff6a3cc03f00fc00ff00f000,
    0x3c202823a021c8011809e02c910801063820282970230803c00b0008178801043be0696030600ac40ec822ea14484040fd20292c26a008001008000c5008000].map (expand 9),
    [⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 36 (by decide +kernel)

def grid_18_36_320 : Grid := ⟨⟨1,2,16⟩,⟨2,4,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_320 : Reject fun x => rho (chart9 grid_18_36_320 x) :=
  direct grid_18_36_320
  ⟨[0x3f3abeee7b7eacfc53f0ee7edd7e6cfc77decac6d77ef0fc7dbefcfcbd7efcfc7b7eeebe3f3afcac7dde7eeef350fc6c5ff6f6faff56ccc03ffc0000ff3c0000,
    0x3b3aa6a63b3aa4a451d02e3edd5c2c3c57dec2c6d75ef0f44d8cd4d48d4cd4d43b3aa6a63b3aa4a45ddc3e2ed1503c2c5fd6f6f2df56c4c00dcc0000cd0c0000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,288,296]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,256,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[215,296,511]⟩]⟩ 44 (by decide +kernel)

def grid_18_36_328 : Grid := ⟨⟨1,2,24⟩,⟨2,4,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_328 : Reject fun x => rho (chart9 grid_18_36_328 x) :=
  direct grid_18_36_328
  ⟨[0xf3a7eeea77e5cec6cf0de6eee7e9cec6bde36c6eb7ef0ec6ebef0ec6e7efcec677edeaecf3afcac6edebeeeec50fc6c6ff6faeaef563cc000fcfc00003cf000,
    0xf3a3eaea77e1cac6cf09e2eee7a9cac6bde3282eb7eb08c6ebeb08c2a3eb0a0273a9eaecf3a9cac6ede9eaeec50bc2c6bf6b2a2ef563c8000fcbc00003cb000,
    0x31210828312108040509202c050900043d21082435210800090900000109000031212800312108040d09202c050900043d21280c35210800010900000109000].map (expand 9),
    [⟨7,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,320,384]⟩]⟩ 51 (by decide +kernel)

def grid_18_36_384 : Grid := ⟨⟨1,2,32⟩,⟨2,4,64⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_384 : Reject fun x => rho (chart9 grid_18_36_384 x) :=
  direct grid_18_36_384
  ⟨[0x3f3a7edeb77eacfc53f0debeee7e6cfc77de363aeb7ef0fc7dbef0f07e7efcfc7b7ede7ecf06fcac7ddebedefc6cfc6c5ff6faf6ff6accc03ffcfcfc00000000,
    0x15185edea32aa02c51d0529eee6e24a855d8161aa366a0205d9cd0d06262202051549a06cf02ec2c01c01e82ec6ce86449c01212ef62ccc01d9c109000000000,
    0x830280000180028280000000008000108302800001800090000000000100020283028000018000808000000001800202830280000180008000000000].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨2,[8,256,264]⟩, ⟨2,[16,128,144]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 43 (by decide +kernel)

def grid_18_36_513 : Grid := ⟨⟨1,2,64⟩,⟨2,4,1⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_513 : Reject fun x => rho (chart9 grid_18_36_513 x) :=
  direct grid_18_36_513
  ⟨[0x7b7a7e9e7f7e1cfc4ed6eefee67eecfc779e727a977ef4fc7efeded6fe7ef4fc7f7e9e7e7b7afc1c76eefeeede46fcec1ff6fef6ff1678702aaaa2aaaa2a8880,
    0x7b7a3e1e7f7e1c3c46d6eefee676ecfc779e727a977ef4fc7efe9696fe7eb4b47f7e1e3e7b7a3c1c76e6feeed646fcec1ff6fef6ff1678702aaaa2a2aa2a8080,
    0x1000808010008084040828240408080018802028108000000808080800080800100080801000808404082824040808009800202890000000080808080008080].map (expand 9),
    [⟨1,[8,32,40]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,288,296]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,256,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[215,296,511]⟩]⟩ 55 (by decide +kernel)

def grid_18_36_520 : Grid := ⟨⟨1,2,64⟩,⟨2,4,8⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_520 : Reject fun x => rho (chart9 grid_18_36_520 x) :=
  direct grid_18_36_520
  ⟨[0x3ff07ebe7b7e5cfc0ffcbe7eb77eacfc77be36f0d77ef0fc7b7ecafceb7ef0fc7bdedede3f50fc9c77eeeeeecf6cfc6c5ffcfafcff3c3cf06f00f600ff00cc00,
    0x3ff03eb23b3a1cdc0fecae22a72aac4c37ba36d0d73e70fc2b2a8a4ceb2ee06c3bde52de19105c9c27eec24e890ccc2c199c5abcff3c1c900900c600ef008c00,
    0x80000200000000000000028000000000800200c000000000000200c100000000c000020000000001c000028000000000800200000000000000020080000000].map (expand 9),
    [⟨1,[1,64,65]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,384,432]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[144,288,432]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 47 (by decide +kernel)

def grid_18_36_577 : Grid := ⟨⟨1,2,64⟩,⟨2,4,17⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_577 : Reject fun x => rho (chart9 grid_18_36_577 x) :=
  direct grid_18_36_577
  ⟨[0x17b07e9ed97e1cfc2daceefebf3eecfc7dfe727afd7e747c7b6eded66b7ef4fc79de9e7eb710fc1c3fbefeeead2cfcec7ffc7e76ff7c78704550a2aa55408880,
    0x1800202810000000180000081000000008002028000000001000202010000000180020281000000018000008100000000800202800000000100020201000000].map (expand 9),
    [⟨1,[8,32,40]⟩, ⟨1,[8,288,296]⟩, ⟨1,[23,40,63]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,320,384]⟩]⟩ 25 (by decide +kernel)

def grid_18_36_584 : Grid := ⟨⟨1,2,64⟩,⟨2,4,24⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_584 : Reject fun x => rho (chart9 grid_18_36_584 x) :=
  direct grid_18_36_584
  ⟨[0x533a7ebcdd3e5cfc6c46be7cee3eacfc3dde36f03d7ef0fc3eeecafc7e7ef0fc7d7ededcf33afc9c7e3eeeecfc06fc6c3ff6fafc7f563cf000faf600006acc00,
    0x1021e90c12a0c880042ae20cc0600a42dc602a0050630b000ca0280400280000142028cc10280040406820ce002ac0801c2a2004102008000e2820000028000].map (expand 9),
    [⟨2,[1,64,65]⟩, ⟨3,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,320,384]⟩]⟩ 33 (by decide +kernel)

def grid_18_36_648 : Grid := ⟨⟨1,2,64⟩,⟨2,4,40⟩,⟨4,16,128⟩,⟨8,32,256⟩⟩

theorem ok_18_36_648 : Reject fun x => rho (chart9 grid_18_36_648 x) :=
  direct grid_18_36_648
  ⟨[0x533adede7b7e5cfc6cc6eeeeb77eacfc7ddef03ad77ef0fc7eeefcc6eb7ef0fc7d7ebe7e3f50fc9c7ebe7ebecf6cfc6c3ff6fcf6ff3c3cf000fa00faff00cc00,
    0x4102820a1340008040800202814000000180800281000080008200028300000051008a0201400080428002028140000003808002810000800080000281000000].map (expand 9),
    [⟨1,[1,64,65]⟩, ⟨1,[16,128,144]⟩, ⟨1,[23,40,63]⟩, ⟨1,[40,256,296]⟩, ⟨1,[192,320,384]⟩]⟩ 31 (by decide +kernel)

def grid_18_36_1793 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,193⟩,⟨8,32,256⟩⟩

theorem ok_18_36_1793 : Reject fun x => rho (chart9 grid_18_36_1793 x) :=
  direct grid_18_36_1793
  ⟨[0x7f7e3e9a7f7e58fc2fee9ec6bf7ea4fc79faf4b4fd7ebcfc7cfcfe7efe7e7cfc7f7eda7e7f7ebc187fbee6beef2edc847ffcbcfcfb78f4b42aaa2aaaa828a828,
    0x77763a9a777658f807c696c6975684d459daf4b4d95abcfc44c4ee6ec6466cec7776da7a7776b8185796c696c706d4845bd8bcfcdb58f4b402822aaa8000a828,
    0x4242000042420000038282c2830280c04040808040408080000000000000000042420000424200000382c2828302c08040408080404080800000000000000000].map (expand 9),
    [⟨1,[8,32,40]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,288,296]⟩, ⟨1,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,256,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[65,264,329]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[215,296,511]⟩]⟩ 45 (by decide +kernel)

def grid_18_36_1794 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,194⟩,⟨8,32,256⟩⟩

theorem ok_18_36_1794 : Reject fun x => rho (chart9 grid_18_36_1794 x) :=
  direct grid_18_36_1794
  ⟨[0x3f1a7efe5b7e7cfc4bcefae6fb7ee0fc5fbcd2f29d7edcfc7efefc7cfe7e7cfc5b7efe7e3f1afc7c7ffae6facf4afce03ddefedeff1cf0d04ccc4ccccc4ccc4c,
    0x3020e0e03020c0c43c2a2a6f372a0a415b492b2953494b470f02020f070202003020e0e03020c0c73f2a6a2c342a4a03594b696b514b09040c00000c0400000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,32,40]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,288,296]⟩, ⟨1,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[32,264,296]⟩, ⟨1,[40,256,296]⟩, ⟨1,[40,264,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[215,296,511]⟩]⟩ 37 (by decide +kernel)

def grid_18_36_1800 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,200⟩,⟨8,32,256⟩⟩

theorem ok_18_36_1800 : Reject fun x => rho (chart9 grid_18_36_1800 x) :=
  direct grid_18_36_1800
  ⟨[0x3fde7e3a7b7e5cfc7bc6caeeeb7ef0fc7df0f0bebd7efcfc6c7eeefcee7e6cfc7bf6def63f56fc306fbef6beff06ccac3fdefcdeff50f09c7e007e00fc00fc00,
    0xbc252221b52500803c0c2028304c02c31c0d08ab140c0b02c02c6a8ae50441049c282b219520030038682ae830680ac21d2108ae350009828001600bc000000].map (expand 9),
    [⟨2,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 34 (by decide +kernel)

def grid_18_36_2049 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩,⟨8,32,1⟩⟩

theorem ok_18_36_2049 : Reject fun x => rho (chart9 grid_18_36_2049 x) :=
  direct grid_18_36_2049
  ⟨[0x7b7e7e5e3f3a5c7c5f96ee96e72efcac55f49efed97adcbc7cec6e6eec6e7cec77de727ed77e34b86fd2ded2ff6ae4c03dfcf4f4fd3cf8f82a2aa8a82a2aa8a8,
    0x63420256130a104847860686c506848451c09a94896888a848406a40e040686823562202d36a302847924692c542c4c011d490c0c92080e02800080028282000].map (expand 9),
    [⟨3,[8,32,40]⟩, ⟨1,[16,32,48]⟩, ⟨2,[16,256,272]⟩, ⟨1,[64,384,448]⟩]⟩ 37 (by decide +kernel)

def grid_18_36_2050 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩,⟨8,32,2⟩⟩

theorem ok_18_36_2050 : Reject fun x => rho (chart9 grid_18_36_2050 x) :=
  direct grid_18_36_2050
  ⟨[0x3f3a5efe7b7e7cdc3ff6aefe874ebcec71d2fe9eff5cbcdc7eeefe6efc6c7cec57fe363af75ef0fc6bfefaf6fb6ec0cc7fbcf0f0bf7cfcfc4c4ccccc4c4ccccc,
    0x1f3a4e3e3b7e3cdc3ff68ebe830ebcac71d2fe9eff5cbc9c7eeafe2efc6c3cac47fe163af75ef07c6bf2b2f2f36ec0c47fbcf0b0bf7cb8bc4c4ccc8c4c4c8c8c,
    0xa020e020300000803020a8283020000018002128110100000800222b020302046c20012c340000003a20282c340008000908080a10020800000000000000000].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨1,[1,64,65]⟩, ⟨2,[8,32,40]⟩, ⟨2,[16,32,48]⟩, ⟨1,[16,256,272]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 55 (by decide +kernel)

def grid_18_36_2054 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩,⟨8,32,6⟩⟩

theorem ok_18_36_2054 : Reject fun x => rho (chart9 grid_18_36_2054 x) :=
  direct grid_18_36_2054
  ⟨[0x7f7afe5e3b3edc7c4f86feaef73eecbc51f29efedf7cdcbc6efe6efeec7cec7c77def6fad77e303c7beecac6eb7ef0fc3ffcf0f0ff3cfcfc3c3c3c3c3c3c3c3c,
    0x3f7a7e5e3b12dc480f86feaeb72eecac51f09efedd78dc9c6efc6e7eec44ec4477de767ad77e30307bee8a86eb3cb07c3ffcf0f0bd00fcf02c38201028000c00,
    0x302020203020000038000020100800001c002008000800040c00202c04000000240020281000000018002028100000001808080810080800000000000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[1,64,65]⟩, ⟨1,[8,32,40]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,256,272]⟩, ⟨1,[23,40,63]⟩, ⟨1,[23,448,471]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 52 (by decide +kernel)

def grid_18_36_2055 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩,⟨8,32,7⟩⟩

theorem ok_18_36_2055 : Reject fun x => rho (chart9 grid_18_36_2055 x) :=
  direct grid_18_36_2055
  ⟨[0x7f7a5efe3b3e7cdc67aefeaedf16ecbc7bd8bedef556fc9c6cfcee7eee7e6cfc5ff67e72ff56b8b47beee2eeeb7ed8943dfef8f8fd3ef4f41616949416169494,
    0x5b4a1aca0912181423a82a2a8906a8ac63c81acaf150b09464ec066ecc5604945be21a62d956a01063ea82eacb46808431e220e0f114b0900400040004160494,
    0x1000202010000000100022881000000014000008100000004000200800004000140020001000000018002028140000001800000810000000000000000000000].map (expand 9),
    [⟨2,[8,32,40]⟩, ⟨2,[16,32,48]⟩, ⟨1,[16,256,272]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_36_2115 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩,⟨8,32,19⟩⟩

theorem ok_18_36_2115 : Reject fun x => rho (chart9 grid_18_36_2115 x) :=
  direct grid_18_36_2115
  ⟨[0x7b7efe5e3f3adc7c6fa6aebed71ebcec75d69ebefb589cfc6efe7eeeec7cfc6c57febeb2f75e38747fead2deef7ae8e43ffcf8f8ff3cf4f41818646418186464,
    0x6312d21e2b1a1c444386aeaac302ace441d29e96d35094c46ce22acac4482c6457d6a2a2d752106069aa8282eb5a00a415bcb090e718c0e01808446418186064].map (expand 9),
    [⟨3,[8,32,40]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 41 (by decide +kernel)

def grid_18_72_260 : Grid := ⟨⟨1,2,4⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_260 : Reject fun x => rho (chart9 grid_18_72_260 x) :=
  direct grid_18_72_260
  ⟨[0x3cde6fbe7ef677cc5fbe0cded7f6decc7b3cebf6dbf6bbcc7ef6ee3cbef6decc7e7ee77e3c56ff0c77deeedeff963ccc5ffaaffaff30ffc030f0c0f0f0f0f000,
    0x800020200d000404812000010d040080000a100008000000800220000a40000581822401040000050006208000200000c002320000080000020000080800000].map (expand 9),
    [⟨1,[16,32,48]⟩, ⟨1,[16,64,80]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,320,368]⟩, ⟨1,[80,288,368]⟩, ⟨1,[192,256,448]⟩]⟩ 30 (by decide +kernel)

def grid_18_72_264 : Grid := ⟨⟨1,2,8⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_264 : Reject fun x => rho (chart9 grid_18_72_264 x) :=
  direct grid_18_72_264
  ⟨[0x33ee6f7e7df67bcc5f7e03eedbf6ddcc77cce7f6d7f6b7cc7df6edccbdf6ddcc7dbeebbe33a6ff0c7beeedeeff6633cc5ffaaffaffc0ffc03f00cf00ff00ff00,
    0x232a002200004c2a0200183218080000a21080d480000010800080528080503a223200020008482820080000000800b0003280c000000000000000008000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,128,132]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,64,80]⟩, ⟨1,[32,256,288]⟩, ⟨1,[48,320,368]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,384,448]⟩, ⟨1,[80,288,368]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 31 (by decide +kernel)

def grid_18_72_288 : Grid := ⟨⟨1,2,16⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_288 : Reject fun x => rho (chart9 grid_18_72_288 x) :=
  direct grid_18_72_288
  ⟨[0x33deaf7e7df6b7cc5fbecceedbf6eecc7730ebf6d7f67bcc7dfaeeccbdf6eecc7d7ee7be3356ff0c7bdeeeeeff96cccc5ff66ffaff30ffc03ffc0000fff00000,
    0x104ea72a08e6a34c08ba842e88b2e2485430e322d4f6234c08bae24888b2840c5c7ea32e1056e708189ae26a9882840c4ca2236ad420e70018a8000098b00000,
    0x44000000000000000000004400000000000000000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,128,132]⟩, ⟨1,[32,256,288]⟩, ⟨1,[44,384,428]⟩, ⟨1,[64,256,320]⟩, ⟨1,[83,428,511]⟩]⟩ 38 (by decide +kernel)

def grid_18_72_292 : Grid := ⟨⟨1,2,20⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_292 : Reject fun x => rho (chart9 grid_18_72_292 x) :=
  direct grid_18_72_292
  ⟨[0x3ee6fbebdf677cc6f7e0cdeebf6decc77c0ebf6e7f6bbcc7dfaee3c7df6decc7dbee77ec3a6ff0c7beeeedeff663ccc6ff6affaffc0ffc00f0cc0f00f00f000,
    0x16a67bc05a650086f2a0c5ae3a2984c0140a3f481e699c80d22ee3c61a2d048092ae35a81a6d40c6b22ea5ee7221cc82966a7da03c0d1c00f0cc0300100d000,
    0x102231801a2000049020000012000000100a20001c000000800800000001000002221180020000840000008000000000000020000c000000900800001009000].map (expand 9),
    [⟨2,[32,256,288]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 45 (by decide +kernel)

def grid_18_72_296 : Grid := ⟨⟨1,2,24⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_296 : Reject fun x => rho (chart9 grid_18_72_296 x) :=
  direct grid_18_72_296
  ⟨[0xc5e6f7ebe767bcc66be03ee66f6ddcc7a30e7f6eaf6b7cc7efacdcc36f6ddcc7e76ebbecc56ff0c77deedeef69633cc6e36affaff30ffc000fccd0000f0dd00,
    0xc524d2e3e763b8c66b601cc62f6d98c7a30a7e66a36b7c836f28dcc32f49cc87e52aa3ecc12fb0c32decd8c7296118c6e32a7aafe30bf8000fccd0000f09d00,
    0x400002a084000086080010000449188000081220200910800000808000088084400000804008008000481800004110000008000400091000040000000001000].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[4,128,132]⟩, ⟨3,[32,256,288]⟩]⟩ 48 (by decide +kernel)

def grid_18_72_384 : Grid := ⟨⟨1,2,32⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_384 : Reject fun x => rho (chart9 grid_18_72_384 x) :=
  direct grid_18_72_384
  ⟨[0x33de6fbebef6b7cc5fbe03dee6f6eecc7730e7faebe67bcc7dfaed307ef6eecc7d7eeb7ecca6ff0c7bdeeddeff66cccc5ff6aff6ffc0ff001ffccffc00000000,
    0x139a07bebae6b2c857be039ea2e6eecc7730e7b8aae632c475f8653032e6e8c4555eab3ecc26fe04519ecddc9c26cc4455702be2fc00fa001fe80d4800000000,
    0x10080008800090000000008020008080210000080200108000800000002080000000000048000600000800489002080004000000180018001040000800000000].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[4,128,132]⟩, ⟨3,[16,64,80]⟩, ⟨1,[192,320,384]⟩]⟩ 48 (by decide +kernel)

def grid_18_72_392 : Grid := ⟨⟨1,2,40⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_392 : Reject fun x => rho (chart9 grid_18_72_392 x) :=
  direct grid_18_72_392
  ⟨[0xcdeafbe7df67bcc6fbeccdedbf6ddcc7b30ebfad7f6b7cc7efaee30bdf6ddcc7e7ee77e33a6ff0c77deeedeff6633cc6ff66ff6ffc0ffc000fc00fcff00ff00,
    0xc162b3e40f610800d3a881890f6c0882830a37a94a69488623a88309466d4887e32a36a10849008774ea21c902610084f022b3200c040000008004880001000,
    0x8002200000000000000000000220000000000000000000000000000000000000800020000800000000080000000000844000000004000000000000000000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,128,132]⟩, ⟨1,[16,64,80]⟩, ⟨1,[19,44,63]⟩, ⟨1,[44,384,428]⟩, ⟨1,[64,256,320]⟩, ⟨1,[192,256,448]⟩]⟩ 40 (by decide +kernel)

def grid_18_72_396 : Grid := ⟨⟨1,2,44⟩,⟨2,16,64⟩,⟨4,8,128⟩,⟨8,32,256⟩⟩

theorem ok_18_72_396 : Reject fun x => rho (chart9 grid_18_72_396 x) :=
  direct grid_18_72_396
  ⟨[0x1c6e2f3ebdf6b9cc1e7e0c6eebf6e9cc7ac0ebfae5f675cc7efaeec075f6e5cc7ebee7bec3169b0c76eeeeeed796c30c5e362ff6bf30dfc0300cc00c0fd00f00,
    0x1c2a262a98d481841c2e0c2e8194a1c05840626ac19441c438aa628021d4a1443c3e662e8114810476aa262a80948300182226228f1085001008000805900f00].map (expand 9),
    [⟨3,[16,64,80]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,320,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_72_1537 : Grid := ⟨⟨1,2,64⟩,⟨2,16,128⟩,⟨4,8,129⟩,⟨8,32,256⟩⟩

theorem ok_18_72_1537 : Reject fun x => rho (chart9 grid_18_72_1537 x) :=
  direct grid_18_72_1537
  ⟨[0x3374e3aed7f6f3cc2eccaff6bef63fcc5ffa479a9ff6ddc86e66cceee666eccc5f76e3f6b374f3847ebe6fbeee84ff841fdeeddadfd24588222aa88aaa228888,
    0x1374e3221274e3040e0427041c54058c5c9a01889cd201886c648008442600085a34a322107423004c246584068465041cda61889dd045080022200800208808].map (expand 9),
    [⟨3,[16,32,48]⟩, ⟨3,[32,256,288]⟩]⟩ 37 (by decide +kernel)

def grid_18_72_1538 : Grid := ⟨⟨1,2,64⟩,⟨2,16,128⟩,⟨4,8,130⟩,⟨8,32,256⟩⟩

theorem ok_18_72_1538 : Reject fun x => rho (chart9 grid_18_72_1538 x) :=
  direct grid_18_72_1538
  ⟨[0x7712e7faf5f6b7cc48eeebf6faf67bcc7dbe21fcf9f6ddcc7e7eeeccf6f6eecc7df6aff2ff12ffc07efa6ffacce2ffc07bfccffcffb433cc44cccccccc44cccc,
    0x7712c7f2f5f6b7cc48eaebf2faf67bcc7dbe21bc71f6d98c3e3eae0c32f6cc4c7df2aff2fd12ff807ef22ff2cce2ff801bfc8bfcfbb413cc04cc8c8cc404800c,
    0x1010850000c4024040220a3210c223403028010411b6000016320208323204000c008e30d002c40018420b92400032000088012811000008000c000800000000].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[1,64,65]⟩, ⟨3,[16,32,48]⟩, ⟨3,[32,256,288]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,320,384]⟩]⟩ 55 (by decide +kernel)

def grid_18_72_1546 : Grid := ⟨⟨1,2,64⟩,⟨2,16,128⟩,⟨4,8,138⟩,⟨8,32,256⟩⟩

theorem ok_18_72_1546 : Reject fun x => rho (chart9 grid_18_72_1546 x) :=
  direct grid_18_72_1546
  ⟨[0x33126ffa5ff67bcc3feeaff6aff6b7cc5fbecffc9ff6ddcc6f7ecccc6ff6eecc5ff6ebf63312ffc06ffae7faffe2ffc03ffcedfcffb4ffcc33cc22cc334400cc,
    0x101263325cf660880c2aa5328cf690081d3e812810f090084c3ec00c005660484c36e3321112fa004caae3789cc2f0001828a1309c349008300c220812440008].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,64,65]⟩, ⟨1,[16,32,48]⟩, ⟨1,[32,256,288]⟩, ⟨1,[63,448,511]⟩, ⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩, ⟨1,[211,300,511]⟩]⟩ 39 (by decide +kernel)

def grid_18_72_1547 : Grid := ⟨⟨1,2,64⟩,⟨2,16,128⟩,⟨4,8,139⟩,⟨8,32,256⟩⟩

theorem ok_18_72_1547 : Reject fun x => rho (chart9 grid_18_72_1547 x) :=
  direct grid_18_72_1547
  ⟨[0x31b8e3faf1f6f3c81dccaf7aaff43fc87dbe6554bdf655cc4e76aaee66f6eacc7d3aeb7abb30f3484ffa6f7addc0bf483f9ecfdcff9655441066886610668844,
    0x3130e30891b4f2080c8026480cd42e087d9064141d96400c4c26a246006608047d30e2081130e2084ca023081cc02a483d964504599444000026000000668840].map (expand 9),
    [⟨2,[16,32,48]⟩, ⟨3,[32,256,288]⟩]⟩ 35 (by decide +kernel)

def grid_18_72_1667 : Grid := ⟨⟨1,2,64⟩,⟨2,16,128⟩,⟨4,8,163⟩,⟨8,32,256⟩⟩

theorem ok_18_72_1667 : Reject fun x => rho (chart9 grid_18_72_1667 x) :=
  direct grid_18_72_1667
  ⟨[0x3356e7be5ff63fcc1deeaff6faf6f3cc7dfa65b8dbf6ddcc6f7eeecc7ef6eecc7df6ebf67730ff486fbe6fbeeec0ff483ffccffcff96bb441188888866664444,
    0x3156e7be5ef61b4c1daaa3b6f2f6d0487d3a65b8d2f6994c6d7eae8c5af6a2485df2abb27630f6484dba6fbaeec0bd483d3cc3bc9696ba441188808842664440,
    0x10a09240c610480c02a02000069000480a01b010369040040a2200421680005d22a0b0400090000c0a22bac20000000d0880b0900090001108808002660040].map (expand 9),
    [⟨1,[64,128,192]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,384,448]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,320,448]⟩, ⟨1,[192,256,448]⟩, ⟨1,[192,320,384]⟩]⟩ 56 (by decide +kernel)

def grid_18_260_576 : Grid := ⟨⟨1,2,4⟩,⟨2,16,32⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_576 : Reject fun x => rho (chart9 grid_18_260_576 x) :=
  direct grid_18_260_576
  ⟨[0x3c3c6ff6d7bedede7e7e77ee9ff6cccc7bdeebbef6f63c3cdb7ebbeef6f6cccc7e7ee77eb7dedede3c3cff66ff96cccc5ffaaffaf0f0f0f0ff5affaaf0f00000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,64,80]⟩, ⟨1,[19,72,91]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[133,264,397]⟩, ⟨1,[176,320,496]⟩, ⟨1,[183,328,511]⟩]⟩ 18 (by decide +kernel)

def grid_18_260_577 : Grid := ⟨⟨1,2,4⟩,⟨2,16,33⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_577 : Reject fun x => rho (chart9 grid_18_260_577 x) :=
  direct grid_18_260_577
  ⟨[0x14144554551454545454554415544444515441145454141451541144545444445454455415545454141455445514444455500550505050505550550050500000,
    0x1000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000,
    0x1000000000000000100000000000000000000000000000000000000000000000100000000000000010000000000].map (expand 9),
    [⟨2,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨2,[128,256,384]⟩, ⟨2,[176,320,496]⟩]⟩ 7 (by decide +kernel)

def grid_18_260_578 : Grid := ⟨⟨1,2,4⟩,⟨2,16,34⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_578 : Reject fun x => rho (chart9 grid_18_260_578 x) :=
  direct grid_18_260_578
  ⟨[0x7cf42f3e57fe5e9ef67effee5ff60ccc7f9eeffe323ef8f49f7effeefaf6c0cc76feeffef75e9e5efc743f2eff56cc0c13f2e3f2f4f8f4f8f312f3e23c30ccc0,
    0x6ce42f2e57de5c9ce46cefee5fd60ccc5f9eefee202cd8d49f5eefeee8e4c0cc64ecefeed75e9c5cec642f2edf56cc0c13d2e3e2e4e8d4d8d312e3e22c20ccc0,
    0x10100000000000000000000001000000101000000100000000000000000000001010000000000000000000000100000010100000010000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[133,264,397]⟩, ⟨1,[176,320,496]⟩]⟩ 48 (by decide +kernel)

def grid_18_260_584 : Grid := ⟨⟨1,2,4⟩,⟨2,16,40⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_584 : Reject fun x => rho (chart9 grid_18_260_584 x) :=
  direct grid_18_260_584
  ⟨[0x5f3c0cf677be7eded77edeee5ff60ccc7edeeebe30f6fa3cbe7edeeefaf6c0cc777eee7ed7debedeff3c3c66ff96cccc30fac0faf6f0f6f0f05af0aa3cf0cc00,
    0x93c0072219672d88178d26609d200cc4e4e84be00e49014241e1eee60b40044216c483681c6189c032830220382c088005a00fac6f03650c00a30aa0ca00c00,
    0x1000020018000000100002001800000000800020000000000080002000000000100002001800000010000200180000000080002000000000008000200000000].map (expand 9),
    [⟨2,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨2,[128,256,384]⟩, ⟨2,[176,320,496]⟩]⟩ 35 (by decide +kernel)

def grid_18_260_608 : Grid := ⟨⟨1,2,4⟩,⟨2,16,48⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_608 : Reject fun x => rho (chart9 grid_18_260_608 x) :=
  direct grid_18_260_608
  ⟨[0x5ff66ff677dededed77e77ee5ff6cccc7ebeebbe303c3c3cbe7ebbeefaf6cccc77dee77ed77ededeff56ff66ff56cccc30f0affaf6faf0f0f030ffaa3c300000,
    0x5ed66de456dededed65e65ec5ed6cccc7cbccb8e303c3c3cbc7c8bcef8f4cccc56dee56cd65ededede56ed64de56cccc30f08fcaf4f8f0f0f030cf8a3c300000,
    0x100000000000000010000000000000001000000101000000100000000000000010000000000000001000000000000000100000010100000010000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,320,336]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[133,264,397]⟩]⟩ 48 (by decide +kernel)

def grids2 : List Grid := [
  grid_1_576_1138,
  grid_1_576_1140,
  grid_1_576_1144,
  grid_1_576_1152,
  grid_1_576_1154,
  grid_1_576_1156,
  grid_1_576_1160,
  grid_1_576_1164,
  grid_1_576_1166,
  grid_1_576_1408,
  grid_1_576_1410,
  grid_1_576_1412,
  grid_1_576_1416,
  grid_1_576_1420,
  grid_1_576_1422,
  grid_1_584_1158,
  grid_1_584_1414,
  grid_18_35_72,
  grid_18_35_260,
  grid_18_35_264,
  grid_18_35_328,
  grid_18_35_1025,
  grid_18_35_1032,
  grid_18_35_2049,
  grid_18_35_2052,
  grid_18_36_67,
  grid_18_36_72,
  grid_18_36_260,
  grid_18_36_264,
  grid_18_36_320,
  grid_18_36_328,
  grid_18_36_384,
  grid_18_36_513,
  grid_18_36_520,
  grid_18_36_577,
  grid_18_36_584,
  grid_18_36_648,
  grid_18_36_1793,
  grid_18_36_1794,
  grid_18_36_1800,
  grid_18_36_2049,
  grid_18_36_2050,
  grid_18_36_2054,
  grid_18_36_2055,
  grid_18_36_2115,
  grid_18_72_260,
  grid_18_72_264,
  grid_18_72_288,
  grid_18_72_292,
  grid_18_72_296,
  grid_18_72_384,
  grid_18_72_392,
  grid_18_72_396,
  grid_18_72_1537,
  grid_18_72_1538,
  grid_18_72_1546,
  grid_18_72_1547,
  grid_18_72_1667,
  grid_18_260_576,
  grid_18_260_577,
  grid_18_260_578,
  grid_18_260_584,
  grid_18_260_608]

theorem checked2 : ∀ g ∈ grids2, Reject fun x => rho (chart9 g x) := by
  unfold grids2
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1138,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1140,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1144,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1154,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1156,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1160,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1164,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1166,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1408,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1410,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1412,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1416,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1420,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_576_1422,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_584_1158,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_1_584_1414,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_72,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_260,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_264,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_328,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_1025,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_2049,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_35_2052,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_67,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_72,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_260,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_264,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_320,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_328,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_384,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_513,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_520,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_577,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_648,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_1793,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_1794,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_1800,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_2049,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_2050,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_2054,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_2055,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_36_2115,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_260,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_264,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_288,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_292,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_296,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_384,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_392,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_396,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_1537,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_1538,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_1546,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_1547,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_72_1667,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_576,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_577,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_578,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_608,?_⟩
  simp
end

-- NinePriceData3
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def grid_18_260_610 : Grid := ⟨⟨1,2,4⟩,⟨2,16,50⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_610 : Reject fun x => rho (chart9 grid_18_260_610 x) :=
  direct grid_18_260_610
  ⟨[0x1f3e2f3ef79e5e9e5f7effee9ff60ccc7afeeffef4f4f8f4fa7effeef6f6c0cc7f5eeffe97fe9e5e3f1e3f2eff96cc0c7cf8e3f2f2f2f4f8fc78f3e2f0f0ccc0,
    0x11302030f19852925170f0e099f000c00a8e0f0e040428248a0e0f0e0606000c7150e0f091f8925231103020f990c0000c880302020224288c08030200000c00].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,320,336]⟩, ⟨1,[19,72,91]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[133,264,397]⟩, ⟨1,[183,328,511]⟩]⟩ 30 (by decide +kernel)

def grid_18_260_611 : Grid := ⟨⟨1,2,4⟩,⟨2,16,51⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_611 : Reject fun x => rho (chart9 grid_18_260_611 x) :=
  direct grid_18_260_611
  ⟨[0x3db40db457befebef77e57ee1ff68ccc7adeefde767e7a7eda7edfeefef6c8cc77fee75eb75ebefebd34bd04ff16cc8c56f2c9f8f0f8f6f2f652f9c878704440,
    0x100000000000000010000000000000000000000000000000000000000000000010000000000000001000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,320,336]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 25 (by decide +kernel)

def grid_18_260_612 : Grid := ⟨⟨1,2,4⟩,⟨2,16,52⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_612 : Reject fun x => rho (chart9 grid_18_260_612 x) :=
  direct grid_18_260_612
  ⟨[0x3f360f36d7be7ebe777ed7ee9ff60ccc7edeebdef0fcfcfcde7edbeefaf6cccc777ee7deb7debe7e3f363f06ff96cc0c50f0cffaf6faf0f0f050ffcafcf0c0c0,
    0x3f360f36d7be7ebe777ed7ee9ff60ccc7edeebdeb0bcfcfcde7edbeebab6cccc777ee7deb7debe7e3f363f06ff96cc0c50f0cffab6baf0f0f050ffcabcb0c0c0,
    0x3030012090902020707041609090000048480b0a0008000048480b0a080000007070614090902020303021009090000040400b0a0008000040400b0a08000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,320,336]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 56 (by decide +kernel)

def grid_18_260_616 : Grid := ⟨⟨1,2,4⟩,⟨2,16,56⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_616 : Reject fun x => rho (chart9 grid_18_260_616 x) :=
  direct grid_18_260_616
  ⟨[0x3cf60cf6d7ce3edc7e7edeee97f60ccc7bbaeabef638fa1c5b3adeeef6b2c0cc7eceae7eb77ebedc3c563c66f756cccc5fb0c0faf0baf2d07f30f0aaf030cc00,
    0x81000f2810014504e0812aa8780048829104022820010084b1812aac69040880a00043ea11010142c003466e500004409000022801050806d107022e0100000,
    0x30810000100000000081000000010000020000000009000000000000000000003001000010000000208100000009000002000000000900000200000000].map (expand 9),
    [⟨2,[16,320,336]⟩, ⟨2,[48,64,112]⟩, ⟨2,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 34 (by decide +kernel)

def grid_18_260_640 : Grid := ⟨⟨1,2,4⟩,⟨2,16,64⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_640 : Reject fun x => rho (chart9 grid_18_260_640 x) :=
  direct grid_18_260_640
  ⟨[0x3c3c6ff677de7ebed77edeee9ff6cccc7bdeebbe303cfaf6be7edeeef6f6cccc7e7ee77ed77ebe7eff563c0cff96cccc5ffaaffaf6faf6faf030f0c0f0f00000,
    0x3c38276037dc6eb49576dae683820cc03b4eebae303c6af48e565eaeb0b64004783a6566557a8a72ff503c00f782cccc0b0a0b8246da06baf03030c0b0f00000,
    0x200800000008000000000002818200000908010000080000000000028000000000080000000000008000300081800000090a01000000000080003000a0000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,256,264]⟩, ⟨1,[16,32,48]⟩, ⟨1,[32,128,160]⟩, ⟨1,[128,256,384]⟩, ⟨1,[133,264,397]⟩, ⟨1,[160,336,496]⟩]⟩ 47 (by decide +kernel)

def grid_18_260_641 : Grid := ⟨⟨1,2,4⟩,⟨2,16,65⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_641 : Reject fun x => rho (chart9 grid_18_260_641 x) :=
  direct grid_18_260_641
  ⟨[0x16b64d7cd7feda9e6f7e66ee1f764ccc73feeb9eb2b6783c8e7eeeeeee76c4cc66deefdee7de9ede7d7cba26ff16cc4c75f085f0e4f0f4f0fa1afaaa78708880,
    0x1294411c9294da9a2c7e64621f5444cc71bca91ab0a230340e48aeceec74844844dea5dae6d29eda58382022d916800855d0855084e034703a0aaa8a58108800,
    0x10008000100000000000400000000000000000001008000000040000000040001000000010080000000000000004000000008000100000000000000000].map (expand 9),
    [⟨3,[8,256,264]⟩, ⟨3,[16,32,48]⟩, ⟨1,[32,128,160]⟩, ⟨2,[128,256,384]⟩, ⟨3,[160,336,496]⟩]⟩ 40 (by decide +kernel)

def grid_18_260_644 : Grid := ⟨⟨1,2,4⟩,⟨2,16,68⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_260_644 : Reject fun x => rho (chart9 grid_18_260_644 x) :=
  direct grid_18_260_644
  ⟨[0x5cfc0f36d7bedede777e7eee5ff60ccc7bbeebdef0fc3a36de7ebeeef6f6cccc7edee7deb7dedede3f36fc6cff56cc0c3ffacffaf6faf6faf050f0a03030c0c0,
    0x1020010080808810040420204042000009088b02202000100404202840400000000802820080000228243820f100080002080302008002000000a02000008000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,256,264]⟩, ⟨1,[16,32,48]⟩, ⟨1,[32,128,160]⟩, ⟨1,[128,256,384]⟩, ⟨1,[160,336,496]⟩]⟩ 30 (by decide +kernel)

def grid_18_260_1120 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,48⟩,⟨8,64,256⟩⟩

theorem ok_18_260_1120 : Reject fun x => rho (chart9 grid_18_260_1120 x) :=
  direct grid_18_260_1120
  ⟨[0x7bde6ff677defaf6db7e77ee5ff6c0cc7ebe0c3cd7be3c3cbe7edeee9ff6cccc5ffae77ed77ef6faff5aff66ff56ccc030f0eedeb7def0f0f0303c0cff960000,
    0x5b5e67765756f8f05b5e77665756c0c83cbc0c2cd7963c3cbc3cccec97d6cccc5f5a67765756f0f85f5a77665756c8c030b0eccc97d6f0f0b0302c0cd7960000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 47 (by decide +kernel)

def grid_18_260_1121 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,49⟩,⟨8,64,256⟩⟩

theorem ok_18_260_1121 : Reject fun x => rho (chart9 grid_18_260_1121 x) :=
  direct grid_18_260_1121
  ⟨[0x797ceffe757c7afe7b7effeefff648cc5eb6ae9ef7b69e9e967edeeeb7f6cccc7f7aeffef7fefe7a7d78ffee7d74cc4832dac4f4b5f4dadafa12b484f5b48888].map (expand 9),
    [⟨1,[5,264,269]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[19,72,91]⟩, ⟨1,[32,320,352]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 25 (by decide +kernel)

def grid_18_260_1128 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,56⟩,⟨8,64,256⟩⟩

theorem ok_18_260_1128 : Reject fun x => rho (chart9 grid_18_260_1128 x) :=
  direct grid_18_260_1128
  ⟨[0x3cdeebf630de7ef67e7ebbeefaf60ccc5fbeee3cf6bede3cd77edeeef6f6cccc7efaaf7ef67ebefa3c5aff663c56ccc077f0c0def0dedef0ff30f00cf096cc00,
    0x80320200e08200008030022c20808050082200000000041088000008000000000032020320a00000801202056080011808080008000005500800000800000].map (expand 9),
    [⟨1,[32,320,352]⟩, ⟨1,[48,64,112]⟩, ⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 28 (by decide +kernel)

def grid_18_260_1152 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,64⟩,⟨8,64,256⟩⟩

theorem ok_18_260_1152 : Reject fun x => rho (chart9 grid_18_260_1152 x) :=
  direct grid_18_260_1152
  ⟨[0x3c3c6ff677de7ebedb7ebbeefaf6c0cc5ff60c3cd7bededebe6edeeef6f6cccc7e7ee77ed77ebe7eff5affaa3c30ccc077deeedeb7dededef030f0c0f0f00000,
    0x2c342130010020328b0e8b02c04000c401300c3051821090800c820820e0884408042166004812023f08eba2342048802414604003c0120af000b00060f00000,
    0x80001000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,256,264]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩, ⟨1,[144,352,496]⟩]⟩ 35 (by decide +kernel)

def grid_18_260_1156 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,68⟩,⟨8,64,256⟩⟩

theorem ok_18_260_1156 : Reject fun x => rho (chart9 grid_18_260_1156 x) :=
  direct grid_18_260_1156
  ⟨[0x7cdcefb6373efefe7b7e7bee5af600cc7fb6ecdcf7fe3e3ede7edeee96f6cccc5efea7fef7fefefe3f3aff6afc50cc0037fecefef7fefefef0503000f090c0c0,
    0x285421b2050820265b2a7b6652f200c461b22814a5442c181c48c84c92908c440e0087a2410c82223908bf6ab450c80007b602008322020850400000f090c0c0,
    0x800010000000000000000000000000000000000800000000000000000000000080001000000000000000000000000000000000080100000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[5,264,269]⟩, ⟨1,[8,256,264]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩, ⟨1,[144,352,496]⟩]⟩ 40 (by decide +kernel)

def grid_18_260_1157 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,69⟩,⟨8,64,256⟩⟩

theorem ok_18_260_1157 : Reject fun x => rho (chart9 grid_18_260_1157 x) :=
  direct grid_18_260_1157
  ⟨[0x7e7e6fbe359c7ef6db7ef3eefaf688cc5fbe4e7ed7f69c9cf67edeeebef6cccc7e7eaf7ed77ef67ebd18ffe27e72cc8835d4e4d4f5d4d4d4fa72b888fab24848,
    0xa182f2a01103232c36e83628a4000400f220a2203801090d040d26282c40840201c232e8576b2362908a1006810480021542014a18494949800300068a20800].map (expand 9),
    [⟨2,[8,256,264]⟩, ⟨2,[16,32,48]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩, ⟨2,[144,352,496]⟩]⟩ 35 (by decide +kernel)

def grid_18_288_515 : Grid := ⟨⟨1,2,16⟩,⟨2,16,3⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_288_515 : Reject fun x => rho (chart9 grid_18_288_515 x) :=
  direct grid_18_288_515
  ⟨[0x3bb8aeeef7deaeeefd7eaeeedff68ccc7fdeeaeeb3b8eaeedf7eeaeefdf6c8cc7dfeeeaed7feeeaebb38eeaeffd6cc8c5ffe6662f5fe6662ff5e6662bbb04440].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,128,132]⟩, ⟨1,[4,160,164]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[12,96,108]⟩, ⟨1,[12,384,396]⟩, ⟨1,[12,480,492]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[32,132,164]⟩, ⟨1,[36,72,108]⟩, ⟨1,[36,128,164]⟩, ⟨1,[36,132,160]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[96,396,492]⟩, ⟨1,[108,384,492]⟩, ⟨1,[108,396,480]⟩, ⟨1,[128,256,384]⟩, ⟨1,[132,264,396]⟩, ⟨1,[160,320,480]⟩, ⟨1,[164,328,492]⟩]⟩ 12 (by decide +kernel)

def grid_18_288_516 : Grid := ⟨⟨1,2,16⟩,⟨2,16,4⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_288_516 : Reject fun x => rho (chart9 grid_18_288_516 x) :=
  direct grid_18_288_516
  ⟨[0x3f3aacfc77debe7e7b7ebeee5ff60ccc7ddeee7e353afcfcdd7e7eeef9f6cccc7b7eeebed77e7ebe3f3afcacff56cc0c5ffc60f0f3fcf0f0ff5cf0603f30c0c0].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,128,160]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[96,384,480]⟩, ⟨1,[128,256,384]⟩, ⟨1,[160,320,480]⟩, ⟨1,[183,328,511]⟩]⟩ 25 (by decide +kernel)

def grid_18_288_577 : Grid := ⟨⟨1,2,16⟩,⟨2,16,33⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_288_577 : Reject fun x => rho (chart9 grid_18_288_577 x) :=
  direct grid_18_288_577
  ⟨[0x1bba8ddc779eee6edf7ebfee1ff64ccc7dfeebfe7770eee6fd7efbeef1f6c4cc7fdeefbe977e6eeebb1add8cff16cc4c7ffc4550f1f6a2aaff7c554077708880].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨1,[4,128,132]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,320,328]⟩, ⟨1,[12,384,396]⟩, ⟨1,[19,328,347]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[132,264,396]⟩]⟩ 24 (by decide +kernel)

def grid_18_288_584 : Grid := ⟨⟨1,2,16⟩,⟨2,16,40⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_288_584 : Reject fun x => rho (chart9 grid_18_288_584 x) :=
  direct grid_18_288_584
  ⟨[0x5f30ccf677bebeeedb7eeeee5ff60ccc7ddeee7e33fafaccbd7eeeeef5f6c0cc7b7eeebed7de7eeeff30cca6ff96cccc3ff600faf5fcf600ff56006a33f0cc00,
    0xb00c0f67798b66a9b7ea66e5f92000c39dca67803b8f20ca94ce6eee590004c234cee3ec7887eeebb10c422ed80c44c3bf6005af588f200ab4400223300cc00,
    0x12238010000800222a47800000084c0018008010000800222a8000000001088030008010080b000022c400800021440010218090000900002223008000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[4,128,132]⟩, ⟨2,[64,256,320]⟩, ⟨2,[108,384,492]⟩, ⟨2,[128,256,384]⟩, ⟨2,[183,347,492]⟩]⟩ 48 (by decide +kernel)

def grid_18_288_1032 : Grid := ⟨⟨1,2,16⟩,⟨2,16,128⟩,⟨4,32,8⟩,⟨8,64,256⟩⟩

theorem ok_18_288_1032 : Reject fun x => rho (chart9 grid_18_288_1032 x) :=
  direct grid_18_288_1032
  ⟨[0x33deaf7e7730bef67d7eb7ee5ff60ccc5fbecceed7faeeccdb7eeeee9ff6cccc7df6e7fad7f67efa3356ff6aff30ccc07bfcee00b7fcee00ff3ccc00fff0cc00,
    0x33ceaf7e7720bef67d7eb3ee5ff608cc19bac46e93baeacc9b3aea6e9ba2cc8c69f6a5fad4f672fa3156f76afd30c4c033bcee0083bcee00a93cc4009ab0c800,
    0xcc0102000022004044330000800000008000008080200008080002080000000084002240442012000420024000000000882000008820000008000000000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,32,36]⟩, ⟨1,[32,64,96]⟩, ⟨1,[64,256,320]⟩, ⟨1,[96,268,364]⟩, ⟨1,[128,256,384]⟩, ⟨1,[147,364,511]⟩]⟩ 48 (by decide +kernel)

def grid_18_288_1093 : Grid := ⟨⟨1,2,16⟩,⟨2,16,128⟩,⟨4,32,37⟩,⟨8,64,256⟩⟩

theorem ok_18_288_1093 : Reject fun x => rho (chart9 grid_18_288_1093 x) :=
  direct grid_18_288_1093
  ⟨[0x737aeffe737abafe777effeefff688cc5dbacecef7bacece997eeeeebbf6cccc7f76effef7fefeba7b72ffee7b72cc883bdca4a4b3fe4a4aff188484ffb24848,
    0x515827264040020651582726444400044d280606d69a8c8c096c06069ad68c8c59502726444406025950272640400400294c040492de08086d080404de920808].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[4,264,268]⟩, ⟨1,[5,8,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[36,72,108]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[108,268,352]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 31 (by decide +kernel)

def grid_18_288_1094 : Grid := ⟨⟨1,2,16⟩,⟨2,16,128⟩,⟨4,32,38⟩,⟨8,64,256⟩⟩

theorem ok_18_288_1094 : Reject fun x => rho (chart9 grid_18_288_1094 x) :=
  direct grid_18_288_1094
  ⟨[0x371cabfe371cfefe557ebbeeddf6cccc7ffeececd5feececff7eeeeeddf6cccc5d76efbad5fefefe3f14ffaa3f14cccc7ffec2c2f7dc2c2cff7ec0c0ffd40c0c].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[4,32,36]⟩, ⟨1,[4,264,268]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[36,72,108]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[108,268,352]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 22 (by decide +kernel)

def grid_18_288_1096 : Grid := ⟨⟨1,2,16⟩,⟨2,16,128⟩,⟨4,32,40⟩,⟨8,64,256⟩⟩

theorem ok_18_288_1096 : Reject fun x => rho (chart9 grid_18_288_1096 x) :=
  direct grid_18_288_1096
  ⟨[0x7730ebf67730bef6d77e7bee5ff60ccc7dfaeeccd7faeeccbd7eeeee9ff6cccc5f7e6fbed7f67efaff30ffa6ff30ccc03fde00eeb7fcee00ff5a00ccfff0cc00,
    0x773021f67730baf6d77e73ee5ff60c8c29fa62cc81fa22ccb13aea2e9b92c8cc5d6e69bed7e47af2ed30bba6cf30c8c03bce00eeb3ecee00911a00cc99b08000,
    0x40000026400020000004230000000000080820048080200080000000080000000000012200002200c0002206c000000008080000808000008008000400000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,32,36]⟩, ⟨1,[32,320,352]⟩, ⟨1,[36,147,183]⟩, ⟨1,[64,256,320]⟩, ⟨1,[108,268,352]⟩, ⟨1,[128,256,384]⟩]⟩ 50 (by decide +kernel)

def grid_18_292_520 : Grid := ⟨⟨1,2,20⟩,⟨2,16,8⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_292_520 : Reject fun x => rho (chart9 grid_18_292_520 x) :=
  direct grid_18_292_520
  ⟨[0x3fa6f3cb77e7edebd7e77eeaff60ccc777eebdec3fafa3ce77ebbeef5f6c0cc7deee7dee7eebedec36aff0cff66cccc6f0caff0f50cf6f0ff0cffc0c300cc00,
    0x37a6f30b7763e94bd7e36aaaff60cc0577eea96c1fafa10e57ebae2d5f6c0885dee269ee5ee1ade416afa0cd766088c6d0c2af0d50c34f0df0c3ac0c100c800,
    0x200810000018100402300004040880000008100020101040001280c042000040620010006210800022100000220800040c0090000410900000088000000000].map (expand 9),
    [⟨2,[32,64,96]⟩, ⟨2,[32,128,160]⟩, ⟨1,[64,256,320]⟩, ⟨2,[96,384,480]⟩, ⟨2,[128,256,384]⟩, ⟨2,[160,320,480]⟩]⟩ 46 (by decide +kernel)

def grid_18_292_579 : Grid := ⟨⟨1,2,20⟩,⟨2,16,35⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_292_579 : Reject fun x => rho (chart9 grid_18_292_579 x) :=
  direct grid_18_292_579
  ⟨[0x67e20db4a77efebefb7e57ee2ff68ccc75eeefded3d87a7ee57edfeefdf6c8cc7bfee75e77aebefee762bd04ff26cc8c0f94c9f8656ef6f29f04f9c84b404440,
    0x62620100262688886262010026268888040488984040101004049888404000006262010026268888626201002626888804048898404010100404988840400000].map (expand 9),
    [⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨2,[128,256,384]⟩]⟩ 33 (by decide +kernel)

def grid_18_292_580 : Grid := ⟨⟨1,2,20⟩,⟨2,16,36⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_292_580 : Reject fun x => rho (chart9 grid_18_292_580 x) :=
  direct grid_18_292_580
  ⟨[0x63f00f36b7ee7ebeed7ed7eeaff60ccc777eebdec5cafcfc777edbeef9f6cccc7deee7dee7bebe7ef3603f06ffa6cc0c0f06cffaf3fcf0f00f06ffcacfc0c0c0,
    0x6360001026263030616210002626000070708a9a8080080870709a8a808008086162001026263030636010002626000000008a9a8080000000009a8a80800000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[55,72,127]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 34 (by decide +kernel)

def grid_18_292_584 : Grid := ⟨⟨1,2,20⟩,⟨2,16,40⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_292_584 : Reject fun x => rho (chart9 grid_18_292_584 x) :=
  direct grid_18_292_584
  ⟨[0x6fc00cf6b77e7edc6b7edeeea7f60ccc7deeeebec3fafa1c7d7edeeef5f6c0cc7bbeee7ee7eebedc7f003c66f766cccc0ff6c0faf50cf6d00f66f0aac300cc00,
    0x6bc008f6a73e1cdc6b7e1aeea7f608cc2d04c0bac372b2186d7e92aae5f680886b360c7ea7403adc6f003866e76608cc0ff280bae10cd0900f66b0aac3008000,
    0x4b000032241010906a0010a8a60000880c00002ac11010100d00108ac100008860100032870010186b001066a70000cc0d1000a2c00010100c0010aac0000000].map (expand 9),
    [⟨3,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 51 (by decide +kernel)

def grid_18_292_641 : Grid := ⟨⟨1,2,20⟩,⟨2,16,65⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_292_641 : Reject fun x => rho (chart9 grid_18_292_641 x) :=
  direct grid_18_292_641
  ⟨[0x2b6a4d7c376ede9ee97676eee7f64ccc7d6eeb9e61ea787cf776feeef1f6c4cc7f3eefde67be9eded740be26f7e6cc4c4f5c85f0575cf4f0af26faea87808880,
    0x2b6a493c372e981ce96636aee7e64ccc3d6aab9261ea5818f726f2eaf1e680807f2e2fda67ae9498d340ba22b7e208084f4c81b0534c90d0af26ba2a87808880,
    0x232a091827261814606234a4e22604c80908881061625810262652c2c0848080422c05d8062c1490c340282083200808480c8090424810d087240a0281808800].map (expand 9),
    [⟨3,[8,256,264]⟩, ⟨3,[32,128,160]⟩, ⟨1,[128,256,384]⟩]⟩ 55 (by decide +kernel)

def grid_18_292_644 : Grid := ⟨⟨1,2,20⟩,⟨2,16,68⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_292_644 : Reject fun x => rho (chart9 grid_18_292_644 x) :=
  direct grid_18_292_644
  ⟨[0x63700e16677ededebb7e7cecaff60ccc777ecbde73f01a16ad7ebcecf9f6cccc75eec7de77e6cedecf0afc6cffa2cc0c0706cfda0506d6daff6cf0a0cfc0c0c0,
    0x43600212434202920b0a38eca1020c0c03000292414012120d0c30a881c208880404068a0406c2da0a003028838000080506c28a000082920c083020c0c00000].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨2,[8,256,264]⟩, ⟨3,[32,128,160]⟩, ⟨1,[128,256,384]⟩]⟩ 33 (by decide +kernel)

def grid_18_292_1025 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,1⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1025 : Reject fun x => rho (chart9 grid_18_292_1025 x) :=
  direct grid_18_292_1025
  ⟨[0x57c46bb6e3ea7afeed7e33eefff648cc7ffe4c7cf77a9e9eff7edeee7bf6cccc6dfea77af7fefe7ad744ff22ebe2cc482faeeada23aedadaaf2e7848af228888,
    0x110021a4c1c01818011021a4c1c008083d3c0808000090903d3c0808000080800110a520c1c018181100a520c1c008082d2c0808000090902d2c080800008080].map (expand 9),
    [⟨1,[5,264,269]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,64,96]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 34 (by decide +kernel)

def grid_18_292_1026 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,2⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1026 : Reject fun x => rho (chart9 grid_18_292_1026 x) :=
  direct grid_18_292_1026
  ⟨[0x33e26ff687cc7ebeaf7e77eebdf60ccc7dfa2e1ef57efcfcf97edeee7df6cccc6fbee77ef5bebe7ef322ff66cf84cc0c4bccccfc47ccfcfccf483c0ccf44cccc,
    0x23a267f685843e3eab2a77e6b5b40c0c797a0e1e3132b8b8797a1e0e313288882baae776b5b43e3ea322f76685840c0c4b480c1c0300b8b84b481c0c03008888,
    0x202000000000000020200000000000000001110101000000000111000000000020200000000000002020000000000000000010010100000000001000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,64,96]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_292_1027 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,3⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1027 : Reject fun x => rho (chart9 grid_18_292_1027 x) :=
  direct grid_18_292_1027
  ⟨[0x13c8effea7e6feb6a57effeeb7f684cc7f7a8cbcf7fe5e5e7b7edeeefff6cccc6db6effef7b6b6fedb00ffeee7a6cc846b6ee6d6676ed6d66f6ab4846f664444,
    0x11400202808010100150020280800000080800100000181808081000000008084110020280801010510002028080000008080010000010100808100000000000].map (expand 9),
    [⟨1,[5,264,269]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,64,96]⟩, ⟨1,[55,72,127]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[147,328,475]⟩]⟩ 28 (by decide +kernel)

def grid_18_292_1032 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,8⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1032 : Reject fun x => rho (chart9 grid_18_292_1032 x) :=
  direct grid_18_292_1032
  ⟨[0x36e6fbeb7c03ef6b97676aaa7f60ccc6f7e0cd8e3fadc1c6b7edeee6bf6cccc79f6e7bae7f69efac366feaaf7c08cc07b0ceef0770cdcd07f0c3cc0ff00cc00,
    0x12e66baa7c01ab0b12636aaa7f60c886b3c0c18e1321c186b3e1ca26b36c0081146a2ba85d49eb08166b6aaa7c080c07b0c88b0330490907b0c1cc0b9008c00,
    0x1042022a540100000041022a4400000610c000080020018400c0000610040000004002a80400000014610a281c00080400c00b001040010410c00c000000000].map (expand 9),
    [⟨2,[32,64,96]⟩, ⟨3,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_292_1089 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,33⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1089 : Reject fun x => rho (chart9 grid_18_292_1089 x) :=
  direct grid_18_292_1089
  ⟨[0x23eaeffee3ea7afeb77effeefff648cc6d7aae9ef77a9e9e697edeee7bf6cccc7fb6effef7fefe7aeb22ffeeebe2cc485b4cc4f423aedada5f48b484af228888,
    0x10022328080101005043222808000000d18001014101010091c10001014000005042232808010100100322280800000190c0010000410101d08100004000000].map (expand 9),
    [⟨1,[5,264,269]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[55,72,127]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 31 (by decide +kernel)

def grid_18_292_1090 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,34⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1090 : Reject fun x => rho (chart9 grid_18_292_1090 x) :=
  direct grid_18_292_1090
  ⟨[0x47ccebbe87cc7ebef57ebbeebdf60ccc6f7eccfcf57efcfc6f7edeee7df6cccc7df6affaf5bebe7ecf44ffaacf84cc0c3f2ee2d247ccfcfc3f2ef0c0cf44cccc,
    0x43c0abba87841a1ac142bbaab5b608086e6e8090f07054546e6e928270f0444441c2abbab5b61a1ac340bbaa878408082e2e829240c054542e2e9080c0404444,
    0x3000212030010100102120231320000000000103030101000001000303000000102021231321010030012020300000000000010000010100000100000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[55,72,127]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 39 (by decide +kernel)

def grid_18_292_1093 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,37⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1093 : Reject fun x => rho (chart9 grid_18_292_1093 x) :=
  direct grid_18_292_1093
  ⟨[0x53ca6fbe93cafabee77e3feeaff688cc7df84676e7fa7e7ef97cd6e6ebf6cccc6ff6af7ee7bebefadb42ff2edb82cc8829ace4d4534efafaad2874445f424848,
    0x10026368382989805043626878688882d28445401005050292c54440100404005042636878698980100362683828888292c4454010050502d28544401004040].map (expand 9),
    [⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 33 (by decide +kernel)

def grid_18_292_1094 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,38⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1094 : Reject fun x => rho (chart9 grid_18_292_1094 x) :=
  direct grid_18_292_1094
  ⟨[0x37ec6bfef7ecfefea57e7beeedf6cccc7ffe2c1ce5fe1c1cff7edeeeedf6cccc6db6ef7ae5fefefeff24ff6affe4cccc4fcec2f2372cdcdccf4e30003f240c0c,
    0x130062e2f3e01010011262e2e1f200004b4a0818010214144b4ad8c8010284840112e262e1f210101300e262f3e000004b4ac0d0030094944b4a100003000404].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[5,264,269]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[32,320,352]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 35 (by decide +kernel)

def grid_18_292_1096 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,40⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1096 : Reject fun x => rho (chart9 grid_18_292_1096 x) :=
  direct grid_18_292_1096
  ⟨[0x77c0ebf6b7c07ef6e77ebbeeaff60ccc7dfaee3ce7fade3c7d7edeee6ff6cccc6fbeaf7ee7f6befaff00ff66ffc0ccc00feec0de770cdef00f6af00cff00cc00,
    0x11800234b3c018b2211c3226279408801172803c419a10185d28d0064100000041180236e79018105100306633c008c00d0a801e1104d010096a900c11000000].map (expand 9),
    [⟨1,[32,320,352]⟩, ⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 38 (by decide +kernel)

def grid_18_292_1152 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,64⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1152 : Reject fun x => rho (chart9 grid_18_292_1152 x) :=
  direct grid_18_292_1152
  ⟨[0x3c06ff6b7ee7ebee77ebbeef1f2c0cc6ffa0c3ce77edede7d7edeeaf9f2cccc7dbee67ee7bebe7eff66ffaac3c0ccc07beeeede77eedede0f0cf0c00f000000,
    0x3c06e36a7a63e3e273ebaeaf1f0c0c06b7a0c3c2312dc1c1c2cd8c8f1f0c8c870b0a63ea7a63e3e3766faaac3c0ccc07b6a2c5c3322dcdc0d0cf0c007000000,
    0x603684043a3201009202d0d0c0c0694a0c1c000010100c0c9080404080800000203084043830002612aac1c0c0c04840081c000018140c0c90c003000000].map (expand 9),
    [⟨3,[1,8,9]⟩, ⟨3,[8,256,264]⟩, ⟨3,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_292_1156 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,68⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1156 : Reject fun x => rho (chart9 grid_18_292_1156 x) :=
  direct grid_18_292_1156
  ⟨[0x73e0efb6c7cefefeb77e7beea5f600cc7f7aecdcf7fe3e3eed7edeee69f6cccc6dfea7fef7fefefecf06ff6af3a0cc000b0ecefe070efefeff6c3000ff60c0c0,
    0x53e02230c7c6101031107beaa1a00080185a0094101210106d34180069b4c8802d58231217822e1803023a6af1a000000b0a801003021010186c1000d060c0c0,
    0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[5,264,269]⟩, ⟨1,[8,256,264]⟩, ⟨2,[128,256,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_292_1157 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,69⟩,⟨8,64,256⟩⟩

theorem ok_18_292_1157 : Reject fun x => rho (chart9 grid_18_292_1157 x) :=
  direct grid_18_292_1157
  ⟨[0x53ca6ebee5e47ef63d7ef3ea87f688c87dfa4e7ef5769c9c6f7edaeaebf6c8c86ff6ae7ef5f6f67e6724fbe2db82c8882b2ce4d427a4d4d45f4eb8885f424848,
    0x41482e3ee5e414120172b3e283d288086938023e713094106f5e9088c2d248886bf2223ee5f4b6742300baa2838288082b286414202094944f4e90885b420808,
    0x80010240410000000100002800000080000100000000004001000800000000000001000441000000000000080000008000010000000004404100000000000].map (expand 9),
    [⟨3,[8,256,264]⟩, ⟨2,[128,256,384]⟩]⟩ 41 (by decide +kernel)

def grid_18_292_2049 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,1⟩⟩

theorem ok_18_292_2049 : Reject fun x => rho (chart9 grid_18_292_2049 x) :=
  direct grid_18_292_2049
  ⟨[0x57946ff6e7be3efee92a77eeffa64c8c7bee4c7cf76ededeff6a9eae7fe6cccc67feaffad7d4fef2f76effaae1e2c4c82d2eeadaa1ae78782d2edaeaada28888,
    0x57942ef6a79e3ef6e90236e6b7a60c8c736e0c58f7661ed8fb6a9e8c7f668ccc67d6aef2d3d4bed2f5669eaae1c284c00d2eaad8a12e18782d2e92caada28888,
    0x41102230021434104100142080000000414800100104001048481000014200004014223041101010414000a0c1400000010c0010000010100908900008000000].map (expand 9),
    [⟨1,[8,64,72]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,256,288]⟩, ⟨1,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_292_2050 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,2⟩⟩

theorem ok_18_292_2050 : Reject fun x => rho (chart9 grid_18_292_2050 x) :=
  direct grid_18_292_2050
  ⟨[0x31f26ff6a7fe7ebe8f4c77eebfe60c8c7fea0e1ef76edede7b6efc8c7f66cccc67feebbef1f2faf6f766bbeec7c4c0c84f4cccfcc7483c3c4f4cfccccb44cccc,
    0x20306ab6a4f41a1e850432a2a426088c6468081e256018107b6210083322880820706ab2e0f0d092b02212aac0c0c0c04d4808100140181c0f0cb80843400008].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨2,[8,64,72]⟩, ⟨2,[32,64,96]⟩, ⟨2,[32,256,288]⟩, ⟨2,[128,256,384]⟩]⟩ 38 (by decide +kernel)

def grid_18_292_2052 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,4⟩⟩

theorem ok_18_292_2052 : Reject fun x => rho (chart9 grid_18_292_2052 x) :=
  direct grid_18_292_2052
  ⟨[0x5ce67feb7ee7ebeb3707fe6aff60ccc6b7e0c3ce77ededcef7adcec6ff6cccc7fe6efbac5c6f6faef76bfaaf3f0ccc07f7ce0d0f3fc30107f7cd0e0fff0c0c0,
    0x18666baa5861c1eb16018a2a7640c08626e0c1c0326dc9c4a7258886a70c8880386ae3ac5c6f69a83401a02c3c008807d4cc010302410100c6cd0c0a6608080].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨2,[8,64,72]⟩, ⟨2,[32,64,96]⟩, ⟨2,[32,256,288]⟩, ⟨2,[128,256,384]⟩]⟩ 40 (by decide +kernel)

def grid_18_292_2054 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,6⟩⟩

theorem ok_18_292_2054 : Reject fun x => rho (chart9 grid_18_292_2054 x) :=
  direct grid_18_292_2054
  ⟨[0x4182ef76f7aebe7eff3cf76eefb6cc0c6ffacefe67fededeeb7e1c2cef76cccc77aeabfec1c2faf6e77efbaef7f4c0cc3f3cecdc3738fcfc3f3cdcec3b340c0c,
    0x1822372678610120100b166c7a6880c6fca001262c810d24a4818204c40084034822a32c0c0b0f22138ba2ad4f080480f1c80d0231010900d0c90c001000800,
    0x100000000000004000000000000000000000000000000000000000400000000000000000000000000000000010000000000000000000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[8,64,72]⟩, ⟨1,[32,64,96]⟩, ⟨1,[32,256,288]⟩, ⟨1,[55,72,127]⟩, ⟨1,[128,256,384]⟩]⟩ 39 (by decide +kernel)

def grid_18_292_2055 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,7⟩⟩

theorem ok_18_292_2055 : Reject fun x => rho (chart9 grid_18_292_2055 x) :=
  direct grid_18_292_2055
  ⟨[0x63a822fef7a43a7ed5067ae6e7a6488c6f7a2c5ce73adc5c6b7e9e8c6f76cccc77e0aafee3e0f2feef26baaad5c6c8c01d1cc676959a54541d1e96c499168484,
    0x6120227ea7a43a3cc1023aa0a52608084f48041481000444495216040d1204846520222ae1c03250c1222a8ac58088801d0c0252118810101d1c908099120080,
    0x2000080000000000000000004800000000044008000400000000000000202200800040000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨2,[8,64,72]⟩, ⟨2,[32,64,96]⟩, ⟨2,[32,256,288]⟩, ⟨2,[128,256,384]⟩]⟩ 34 (by decide +kernel)

def grid_18_292_2112 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,32⟩⟩

theorem ok_18_292_2112 : Reject fun x => rho (chart9 grid_18_292_2112 x) :=
  direct grid_18_292_2112
  ⟨[0x3c06ef6e7b6bc3c357e76eeffa68c0c6f7a0c3c77e6dcdc6b7edeeef366cccc77eeaabef1f2f2f2a57ebaeec3c0ccc07d7cce9e030cf0f03d7cdece0f000000,
    0x3406ab6a7a61838217476aa87860c0c6b4a0c1c2522dcdc484a182cb322ccc865222a3ac0d0f0f0a130baaac3c0c0c07c3c0810030cd0d03c3c9a8207000000,
    0x6836800410102000362284840800684a0818000010000048000001008c0000002212404050900000122240c0c00004080010030490d00808100001000000].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨3,[8,64,72]⟩, ⟨3,[128,256,384]⟩]⟩ 44 (by decide +kernel)

def grid_18_292_2113 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,33⟩⟩

theorem ok_18_292_2113 : Reject fun x => rho (chart9 grid_18_292_2113 x) :=
  direct grid_18_292_2113
  ⟨[0x29eae77ee7b63efe9754fe66ffa64c8c6ffaae9ef76ededeeb7e7c4c7fe6cccc7fe6ebbed7d4fef2ef76bbeee1e2c4c85f5cc4f4a1ae58785f5cf4c4ada28888,
    0x2120667ee6b61c9c11147a66f6a60c886b7a0e1e762a9c9c6b7a1c4c6f228c8877662ab6c0c0d8d22756b226e1e280885d1c84d420aa18181f5cb0c4a9220888,
    0x1002232068610100000326284a604004968041020021008014010000000088001000212c0c0801004103222c0c000800c0c0090000010181c0c100000200000].map (expand 9),
    [⟨3,[8,64,72]⟩, ⟨2,[55,72,127]⟩, ⟨3,[128,256,384]⟩]⟩ 50 (by decide +kernel)

def grid_18_292_2114 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,34⟩⟩

theorem ok_18_292_2114 : Reject fun x => rho (chart9 grid_18_292_2114 x) :=
  direct grid_18_292_2114
  ⟨[0x478ce77ea7f67c3ef132ff66b7e6088c6b7e8cbcf36edcdc6f7a1e0e77e6cccc7fe6affaf1f2faf2ef76ffaac7c4c0c03d3ee2d2c6c81c1c3d3e92e2cbc4cccc,
    0x100e67ea7f6181ef030ff6637e608886b7e8c3c7320dcdc6e7a1c0e3362cccc66c4aabaf1f0f092cc70beaac7c000803d3e2210c4c818183d3e1022c8c4c8c8,
    0x203c2434181800007e2437a60000696a081000001c1c686810080300008c00800232c0e01012c020ba0ac0c00000090c001000081010080c100000000080].map (expand 9),
    [⟨3,[1,8,9]⟩, ⟨3,[8,64,72]⟩, ⟨2,[55,72,127]⟩, ⟨3,[128,256,384]⟩]⟩ 50 (by decide +kernel)

def grid_18_292_2115 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,35⟩⟩

theorem ok_18_292_2115 : Reject fun x => rho (chart9 grid_18_292_2115 x) :=
  direct grid_18_292_2115
  ⟨[0x25a66af2a7f69e1cdb1876eab7e68c0c6b7e2e1a77e2dc9c6f7a3c88a7668ccc77aeaabad3d0f2d6673ebaaae5e6c8c41f1cc8f8656294941f1cf88821660004,
    0x1002a72a6a6101000103222a4a60c004a6a0818420090904a5a1c002020880010002a3ac0c010100010baa2c0c0c0001c0c0090400010101c1c508001200000].map (expand 9),
    [⟨3,[8,64,72]⟩, ⟨2,[128,256,384]⟩]⟩ 29 (by decide +kernel)

def grid_18_320_520 : Grid := ⟨⟨1,2,32⟩,⟨2,16,8⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_320_520 : Reject fun x => rho (chart9 grid_18_320_520 x) :=
  direct grid_18_320_520
  ⟨[0x33fa6f30b77ebeee7d7e7beeaff60ccc77bee7dec0f6faccd77eb7eefaf6c0cc7ddeebdee7ee7eee335aff00ff66cccc5ffcaffcf600f600ff3cffcccc00cc00,
    0x21ba0930b7663ec44d7e3beaaf2208c011b8a610c0b2fac4553c3784fa76c08451de2bdea6e6326a115a6f0088220c4c01dc0bfcd400f200551c3f88cc00c800,
    0x1000000002200000800210000220000000000008002108004000000800000800088001000440000000008000020000000080000000000000000000080000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,128,132]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 43 (by decide +kernel)

def grid_18_320_581 : Grid := ⟨⟨1,2,32⟩,⟨2,16,37⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_320_581 : Reject fun x => rho (chart9 grid_18_320_581 x) :=
  direct grid_18_320_581
  ⟨[0x7b7a27b0b76ebefe7f7e79ee2ff68ccc7d9eedfee4ecded69d7efdeefef6c4cc7f7ee97e67befebe7b7ab720ff26cc8c1ffceffc525a525aff1cffec48404840,
    0x7b7a2130266e9ede7b7a79682e668ccc1d1eedfec4ccd6d61d1efdeeded6c4c47b7a6978662ede9e7b7a31206e26cc8c1f1ceffc525a52521f1cffec48404040].map (expand 9),
    [⟨1,[5,8,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 47 (by decide +kernel)

def grid_18_320_583 : Grid := ⟨⟨1,2,32⟩,⟨2,16,39⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_320_583 : Reject fun x => rho (chart9 grid_18_320_583 x) :=
  direct grid_18_320_583
  ⟨[0x37b26b78f7eefe7efb7efdeeeff64ccc75dee5bee0e4daded57eb5eef2f6c8cc7bfeedfee7fe7efeb7327b68ffe6cc4c5ff4aff496929692ff54ffa484808480,
    0x15900a1862620a0a9114180a62620808058c212880805252850c2128929240401194081a62620a0a95101a08626208080d842920929212128d04292080800000].map (expand 9),
    [⟨1,[5,8,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,64,80]⟩, ⟨1,[19,72,91]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 35 (by decide +kernel)

def grid_18_320_584 : Grid := ⟨⟨1,2,32⟩,⟨2,16,40⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_320_584 : Reject fun x => rho (chart9 grid_18_320_584 x) :=
  direct grid_18_320_584
  ⟨[0x5f3001fab77ebeccdb32ddeeaff604cc7ddccdbec0f6faccbd5eddeefaf6c0cc7b7e4d7ee7ee3eccff30336aef66cccc3fd6ccf6f600f600ff12bfa6cc00c400,
    0x5d10016a336636ccdb329deea73600cc7d5c48bac0b6f28c9d10cdeefa26c0cc7b7c087ea6ee32ccff10332aee00044c3f544cf6e600b600fd102122cc000000,
    0x100012822200200c110092aa20000c008000022c080328004100000600080800010002020c4200840002020a0000008001004b2000012004800000244000000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[4,128,132]⟩, ⟨2,[16,64,80]⟩, ⟨2,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_320_644 : Grid := ⟨⟨1,2,32⟩,⟨2,16,68⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_320_644 : Reject fun x => rho (chart9 grid_18_320_644 x) :=
  direct grid_18_320_644
  ⟨[0x51f00f1ae77eeeee3b3e7deca7f60c0c76bcc7def0fccac25c7cbdecf0f2c4c47ddccbde77eeeeee3f3a7160f7a68c0c3cf6cfd6060a06027c5cfdacc0c0c0c0,
    0x10d00b1a633eca86383e6d6ca1f208041438c206b0b0c2821c1c3924f0f0c0c058d80b1e33ae8e463c382120f3a00c001c308a42040806021c1c3920c0c0c0c0,
    0x20000200000181c2120001000000000020210008000100420004080800010d00802000000001808010000800000100002020408000000082000c0000080].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨3,[8,256,264]⟩, ⟨2,[128,256,384]⟩]⟩ 40 (by decide +kernel)

def grid_18_320_648 : Grid := ⟨⟨1,2,32⟩,⟨2,16,72⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_320_648 : Reject fun x => rho (chart9 grid_18_320_648 x) :=
  direct grid_18_320_648
  ⟨[0x5f3003fa67eeee76755e7beeae7604cc7dd4c9be76ccccf6d77eb7eefa76c0cc7b76ed7e77baeebe335aff00bf66cccc3ff6cfb600ba00f2f71cfecccc00c400,
    0x5c3003ba668ec666714c7ba6ae6604cc5dd481ba70c8c4f2d75cb2c8ba72c0c47b34ed6e76aa24b63358fa00ba6684cc1fd489a600a800f2171cbe8c8800c000,
    0x5410008042880402204c33002a0000005c800080108880200000000000220080690089003280000201088000800000000000818000a000301008048088000000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[4,128,132]⟩, ⟨2,[19,72,91]⟩, ⟨2,[72,256,328]⟩, ⟨1,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_320_1032 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,8⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1032 : Reject fun x => rho (chart9 grid_18_320_1032 x) :=
  direct grid_18_320_1032
  ⟨[0x33de6fbeb7ccbef67d7e7beeaff60ccc5fbe03dee7f6eeccdb7eddee6ff6cccc7df6ebf6e7fa7efa3356ffa6ffc0ccc07bfcedfc7700ee00ff3c33ccff00cc00,
    0x104013ea7c4b632510c332a86b204c0190c011aa472ccc0d93e5d04043204c41136493684fa26f210167b26ee00800010fc49fc260080004d0c100827008000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[64,256,320]⟩, ⟨1,[80,384,464]⟩, ⟨1,[128,256,384]⟩, ⟨1,[144,320,464]⟩]⟩ 41 (by decide +kernel)

def grid_18_320_1060 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,20⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1060 : Reject fun x => rho (chart9 grid_18_320_1060 x) :=
  direct grid_18_320_1060
  ⟨[0x73d067fec7ceba76dd7e77eefff600cc7fba0d3ef7feececbb7eddeefff6cccc5dfeef76f7fe76baf350ff66cfc6cc003bfeefdc070ee0e0ff3a3f0c0f06c0c0,
    0x10106464c2c2282010106464d2d200081818001000008080181810000000808010106464d2d2202810106464c2c2080018180010000080801818100000008080].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[4,264,268]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 30 (by decide +kernel)

def grid_18_320_1064 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,24⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1064 : Reject fun x => rho (chart9 grid_18_320_1064 x) :=
  direct grid_18_320_1064
  ⟨[0x77306fbec0eebef6d77e7beefaf60ccc7dfa03def67eeeccbd7eddeef6f6cccc5f7eebf6f6be7efaff30ffa6cca6ccc03fdeedfc00eeee00ff5a33cc0066cc00,
    0x15006b80800a3af201302384fa9600400dda01c832300000045881081236800804102380f0363a32d6006300cc220c0030cc0100006ec8009108338000240800].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_320_1096 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,40⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1096 : Reject fun x => rho (chart9 grid_18_320_1096 x) :=
  direct grid_18_320_1096
  ⟨[0x7730e7fab7ccbef6d77eb7eeaff60ccc7dfaed30e7f6eeccbd7eddee6ff6cccc5f7eaf7ee7fa7efaff30ff6affc0ccc03fdecfde7700ee00ff5aff00ff00cc00,
    0x1010002a22c422b2100832080a80008008480030409600849008100c20800084400c002a80f022b20020112a00c00080105c001e22000000004a100000000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[64,256,320]⟩, ⟨1,[80,384,464]⟩, ⟨1,[128,256,384]⟩, ⟨1,[144,320,464]⟩]⟩ 32 (by decide +kernel)

def grid_18_320_1124 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,52⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1124 : Reject fun x => rho (chart9 grid_18_320_1124 x) :=
  direct grid_18_320_1124
  ⟨[0x373eefbac7ceba76777ebbeefff600cc5dfee3d0f7feececdd7eddeefff6cccc7f76abfef7fe76ba3f36ffaacfc6cc007fdccdfe070ee0e0ff5cf3c00f06c0c0,
    0x4042938828aa86404043928bab200cc5878011030304040587819083030404004042938b2ba64a8040439288a82cc0078580918000040407858110000004040].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[4,264,268]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 35 (by decide +kernel)

def grid_18_320_1128 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,56⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1128 : Reject fun x => rho (chart9 grid_18_320_1128 x) :=
  direct grid_18_320_1128
  ⟨[0x33dee7fac0eebef67d7eb7eefaf60ccc5fbeed30f67eeeccdb7eddeef6f6cccc7df6af7ef6be7efa3356ff6acca6ccc07bfccfde00eeee00ff3cff000066cc00,
    0x31dce7fac0ee3ef67d5cb7eefaf60ccc5f9ced30f67e2accdb5ccdeef6f6cccc7dd4a77ef6be7efa3356b76acca60cc05bdc83de00eeee00ff3cf70000664c00,
    0x1184012a000e22b201002208f29200804b10c5109232008049088008323008802910012af03222b23100a62ac4a20c8011840118002c4c005f08810000220800].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_320_1156 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,68⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1156 : Reject fun x => rho (chart9 grid_18_320_1156 x) :=
  direct grid_18_320_1156
  ⟨[0x73d0efbac7cefefe777e77eeaaf600cc7fbae3d0f7fececedd7eddee66f6cccc5dfeabfef7fefefe3f36ff66fca0cc003bfecdfe070e0e0eff5c3f0cf060c0c0,
    0x41902bbac6ceb2fe7530766aaaf400840d98039092d28282dc74d5686674ccc40ddcabbab712be3a31341f06fca088003b3e899a070202025c4c3d04f060c040,
    0x108000103210006020a0200000001000000010000004000000202004000800090000003210100000002020800009080800000000000004000020208000].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨1,[4,264,268]⟩, ⟨1,[8,256,264]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_320_1160 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,72⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1160 : Reject fun x => rho (chart9 grid_18_320_1160 x) :=
  direct grid_18_320_1160
  ⟨[0x7730e7fac0eefa7e7d7e7beeaff60ccc7dfaed30f67ecceedb7eddee6ff6cccc5f7eaf7ef6bef6be3356ffa6ffc0ccc03fdecfde00ee00eeff3c33ccff00cc00,
    0x7010a03a80eef22a59503be40cd400c46498c0103232c468d95819c0201208c45618a71af622b22213541ba0a3c080803dccc918002e0080891413cc6f008000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[16,128,144]⟩, ⟨1,[19,72,91]⟩, ⟨1,[72,256,328]⟩, ⟨1,[128,256,384]⟩]⟩ 40 (by decide +kernel)

def grid_18_320_1164 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,76⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1164 : Reject fun x => rho (chart9 grid_18_320_1164 x) :=
  direct grid_18_320_1164
  ⟨[0x37d067bab0cebafedd7ebbeefff6cccc5dba0dd0e6feeccebb7eddeefff6cccc7ffeeffee6fe76fef336ff66cfa0cc007ffeeffe700ee00eff5cf30c0f600cc0,
    0x359067bab0cebaf6cd7c3beeffb6c48c5d9a0dd0e6feacce9b7c9dec7ff6c08c7dd6ef3ee6fe32fe5334bb66cfa0cc007d9eeb3e7006e00ecf5cd30c0f200cc0,
    0x1000233230c2a2f2003418688000c0005c880100223484c00b700d68000000041000400882f2223203301200ce80000010080104300200000a58030000200000].map (expand 9),
    [⟨1,[1,12,13]⟩, ⟨1,[16,128,144]⟩, ⟨1,[19,72,91]⟩, ⟨1,[72,256,328]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 58 (by decide +kernel)

def grids3 : List Grid := [
  grid_18_260_610,
  grid_18_260_611,
  grid_18_260_612,
  grid_18_260_616,
  grid_18_260_640,
  grid_18_260_641,
  grid_18_260_644,
  grid_18_260_1120,
  grid_18_260_1121,
  grid_18_260_1128,
  grid_18_260_1152,
  grid_18_260_1156,
  grid_18_260_1157,
  grid_18_288_515,
  grid_18_288_516,
  grid_18_288_577,
  grid_18_288_584,
  grid_18_288_1032,
  grid_18_288_1093,
  grid_18_288_1094,
  grid_18_288_1096,
  grid_18_292_520,
  grid_18_292_579,
  grid_18_292_580,
  grid_18_292_584,
  grid_18_292_641,
  grid_18_292_644,
  grid_18_292_1025,
  grid_18_292_1026,
  grid_18_292_1027,
  grid_18_292_1032,
  grid_18_292_1089,
  grid_18_292_1090,
  grid_18_292_1093,
  grid_18_292_1094,
  grid_18_292_1096,
  grid_18_292_1152,
  grid_18_292_1156,
  grid_18_292_1157,
  grid_18_292_2049,
  grid_18_292_2050,
  grid_18_292_2052,
  grid_18_292_2054,
  grid_18_292_2055,
  grid_18_292_2112,
  grid_18_292_2113,
  grid_18_292_2114,
  grid_18_292_2115,
  grid_18_320_520,
  grid_18_320_581,
  grid_18_320_583,
  grid_18_320_584,
  grid_18_320_644,
  grid_18_320_648,
  grid_18_320_1032,
  grid_18_320_1060,
  grid_18_320_1064,
  grid_18_320_1096,
  grid_18_320_1124,
  grid_18_320_1128,
  grid_18_320_1156,
  grid_18_320_1160,
  grid_18_320_1164]

theorem checked3 : ∀ g ∈ grids3, Reject fun x => rho (chart9 g x) := by
  unfold grids3
  refine List.forall_mem_cons.mpr ⟨ok_18_260_610,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_611,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_612,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_616,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_640,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_641,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_644,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_1120,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_1121,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_1128,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_1156,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_260_1157,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_515,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_516,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_577,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_1093,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_1094,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_288_1096,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_520,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_579,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_580,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_641,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_644,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1025,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1026,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1027,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1089,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1090,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1093,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1094,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1096,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1152,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1156,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_1157,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2049,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2050,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2052,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2054,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2055,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2112,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2113,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2114,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_292_2115,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_520,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_581,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_583,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_584,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_644,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_648,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1032,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1060,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1064,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1096,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1124,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1128,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1156,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1160,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1164,?_⟩
  simp
end

-- NinePriceData4
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def grid_18_320_1165 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,77⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1165 : Reject fun x => rho (chart9 grid_18_320_1165 x) :=
  direct grid_18_320_1165
  ⟨[0x377aefba92ecba76777e33eefff644cc7fbaa77ae676ceec997eddee77f6cccc5d76ef76e6fefefe7b14ffeeed82cc887fdccddc52a44aa4ff7e7b84a5428448,
    0x377aefba92ecba76755e33eefff644cc7fbaa77ae676ceec995eddee77f6cccc5d76ef76e6fefefe7914ffeeed82cc887fdcccdc52a44aa4fd5e7b84a5428448,
    0x10302a328268a232115a310afd8640805a980010a2728044814a114c7182848048106812a2fea2b62100390ec88000804c9c0c0802200000b95c110000000000].map (expand 9),
    [⟨2,[5,9,12]⟩, ⟨2,[16,128,144]⟩, ⟨2,[72,256,328]⟩, ⟨2,[128,256,384]⟩]⟩ 62 (by decide +kernel)

def grid_18_320_1537 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,129⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1537 : Reject fun x => rho (chart9 grid_18_320_1537 x) :=
  direct grid_18_320_1537
  ⟨[0x339ae7fa95ccbef6d77ef3eeaff684cc5fbe4774f67eeeee9f7eddee7ef6cccc5ff6ebf6e7bef6bebb12ffe2dd84cc843fdeedde22aaaaaaff1e7744aa228888,
    0x1118637294cca6a651587362acf484841f9e416066666e6e9f1e496866664c4c59506372e4bca6a619107362dc8484841f9e694822222a2a9f1e614022220808].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_320_1544 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,136⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1544 : Reject fun x => rho (chart9 grid_18_320_1544 x) :=
  direct grid_18_320_1544
  ⟨[0x7730e7fac0eefa7ed77eb7eefaf6c0cc5fbe03dee7f6eeccdb7eddee6ff6cccc5f7eaf7ef6bef6beff30ff6acca6cc0c7bfcedfc7700ee00ff3c33ccff00cc00,
    0x1730a7fac0e6fa32137a37eefaf6c0cc5f9e03dee7f66ec4db1c1dca2df64cc4157e237af6b6b2be9d303f6acca6c8041bdc09f83700a800dd1833cc7f008800,
    0x4ac0c2b20000103248380280000800000024002080000009000082088000200072a096a2320000000000020000084c0050200000000000014820000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_320_1601 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,161⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1601 : Reject fun x => rho (chart9 grid_18_320_1601 x) :=
  direct grid_18_320_1601
  ⟨[0x77746fbe95ccbef67d7e3feeaff684cc7dfaa99af67eeeeef97eddee7ef6cccc7d7eaf7ee7bef6be7774ff2edd84cc847bfccffc22aaaaaaff78bb88aa228888,
    0x75742f3e84cca6e675743f2eaee684c4797a899a666eeeee797addce6e66cccc75742f3ee6aee6a675743f2ecc84c4847b78cfdc222aaaaa7b789b882a228888].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,320,328]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[64,264,328]⟩, ⟨1,[72,256,328]⟩, ⟨1,[72,264,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 47 (by decide +kernel)

def grid_18_320_1608 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,168⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1608 : Reject fun x => rho (chart9 grid_18_320_1608 x) :=
  direct grid_18_320_1608
  ⟨[0x33de6fbec0eefa7e7d7e7beefaf6c0cc7dfaed30e7f6eeccbd7eddee6ff6cccc7df6ebf6f6bef6be3356ffa6cca6cc0c3fdecfde7700ee00ff5aff00ff00cc00,
    0x33ce6fbec0eef27e3d7e7b8cfaf6c00c7dd8cd30e7f6e6ccbd7e9dea6ff6cccc35d68bf6f6bef2be3354efa6cca6880c3fdecfde3700e600be5a7f00f7008800,
    0x1400920c0e4b220000033005220800810c00100043202001848000800b0008010100130c0b63238104009020422800000c80018020000000c48000002000000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[16,64,80]⟩, ⟨2,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 54 (by decide +kernel)

def grid_18_320_1665 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,193⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1665 : Reject fun x => rho (chart9 grid_18_320_1665 x) :=
  direct grid_18_320_1665
  ⟨[0x77746fbee2eefa7ed77ef3eeaff684cc7dfaa99ae7f6cccc9f7eddee7ef6cccc7d7eaf7ef6fa7efabb12ffe2dd84cc847bfccffc55444444ff1e7744aa228888,
    0x75742fbee2e6f27ed75c73eeafb6848c7d58299ae7f6c8c49f1edd6a7ef6848c7d7caf3e76f276fa99127fe29c848c84517c0fbc544444409f1e7344aa228088,
    0x2202323200000000a0a00000011000180202000088080000202000800000080842023232011001008880808000400118000000000808000020220080].map (expand 9),
    [⟨2,[4,8,12]⟩, ⟨1,[8,256,264]⟩, ⟨2,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_320_1668 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,196⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1668 : Reject fun x => rho (chart9 grid_18_320_1668 x) :=
  direct grid_18_320_1668
  ⟨[0x373e67feb0ecba76dd7ebbeefff6cccc7fbae3d0f7fececedd7eddee66f6cccc7f76ef76e6ba76baf350ffaacfc6cccc3bfecdfe070e0e0eff5c3f0cf060c0c0,
    0x42c42f6b0a0b2321518bbaef3f688c87ca8a3d076bececedd7c1da8227280807c34e772a6ba363a9110bb2ac7c2c4c02a9ccdde070e0e0e79543908f0200080,
    0x400020080303010100808f0f000000c00014030b88a005010000000200000000062200008223210001800c2c00080080c0000000408060800100020000000].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨2,[4,264,268]⟩, ⟨2,[8,256,264]⟩, ⟨2,[128,256,384]⟩]⟩ 50 (by decide +kernel)

def grid_18_320_1672 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,200⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1672 : Reject fun x => rho (chart9 grid_18_320_1672 x) :=
  direct grid_18_320_1672
  ⟨[0x33de6fbeb7ccbef6d77eb7eefaf6c0cc7dfaed30f67ecceedb7eddee6ff6cccc7df6ebf6e7fa7efaff30ff6acca6cc0c3fdecfde00ee00eeff3c33ccff00cc00,
    0x10000022c010321000002ac22080001048001020020004010811040270040041002b00a01222b21000002a00a480001c000410000200004810010822008000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[19,72,91]⟩, ⟨1,[72,256,328]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,328,511]⟩]⟩ 32 (by decide +kernel)

def grid_18_320_1673 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,201⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1673 : Reject fun x => rho (chart9 grid_18_320_1673 x) :=
  direct grid_18_320_1673
  ⟨[0x3374e7be95eebe7e7d7e3feefaf648cc5ffa479af6f6eeccf97eddeee7f6cccc5f7eeb7ee7faf6fa7712ffe2ee84cc843ffcedfc2244aa44ff1ebb4455224488,
    0x102063ba94eeaa72081c1962eaa640800cd84098a6a2a200d90e1922a7b600801d2c013aa7fab23240101962ee8440800cdc00182240aa40dc0e984410224488,
    0x1189000a2000000182000000000000000100000000000020000021000000020013220102210001010024080008008500010000000000008080010000080].map (expand 9),
    [⟨2,[4,9,13]⟩, ⟨2,[72,256,328]⟩, ⟨2,[128,256,384]⟩]⟩ 41 (by decide +kernel)

def grid_18_320_1676 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,204⟩,⟨8,64,256⟩⟩

theorem ok_18_320_1676 : Reject fun x => rho (chart9 grid_18_320_1676 x) :=
  direct grid_18_320_1676
  ⟨[0x733eeffec7ecfe72777e77aeaaf600cc5dba0dd0e2fee4cebb7eddecbff2ccc45d76ab76f7bafeb23f50ffaafcc6cccc7ffeeffe700ee00edf5cf30c0f600cc0,
    0x5134ab7ec6ecfe3217507328aaf6008c581a0cc0e2bcc4889b78d9ec3e7280045934ab76f2b8f6921d507baabcc280c458bea1de200a60088f58d30006200cc0,
    0x1400000280702204100200a0c0000040100480020404800970880016220004103000224230340201002a0080020080401c0000200040080408020004000000].map (expand 9),
    [⟨3,[1,12,13]⟩, ⟨2,[19,72,91]⟩, ⟨3,[72,256,328]⟩, ⟨2,[128,256,384]⟩]⟩ 47 (by decide +kernel)

def grid_18_320_2049 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,1⟩⟩

theorem ok_18_320_2049 : Reject fun x => rho (chart9 grid_18_320_2049 x) :=
  direct grid_18_320_2049
  ⟨[0x77746bfee7befe3e393a7feaffa64c8c5bfe4774f76eeeeedf7a99aa7fe6cccc77dea7fed4d8fef2d77ef7aeeee2c4c83dfeeddea2a28888fd3eddeea2a28888,
    0x11542b766714362611103b2a7e26040413dc035476666e20597a192a66644804015422fed4c0e6f2951432aaeec0c0c0015c00dca2a288809c0c9988a2828880,
    0x8080800000000000000000000000000000000000000000000000000000000000800000000000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_320_2051 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,3⟩⟩

theorem ok_18_320_2051 : Reject fun x => rho (chart9 grid_18_320_2051 x) :=
  direct grid_18_320_2051
  ⟨[0x3b38ef7aa7fe3efe7576fb6ebfe68c4c5ffa8bb877eeeeeedb7e5566ff66cccc7fd6efb6d0dcf2fedf76bfe6eae6c8c47dbeedde66664444bd7eddee66664444,
    0x11182b2a838a32aa51106328a28288004d180b3832288888d04455222600888811908812d0ccb2f21410bb02e2c080805c888918224200040410450862000000].map (expand 9),
    [⟨1,[4,8,12]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[19,72,91]⟩, ⟨1,[128,256,384]⟩]⟩ 38 (by decide +kernel)

def grid_18_320_2053 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,5⟩⟩

theorem ok_18_320_2053 : Reject fun x => rho (chart9 grid_18_320_2053 x) :=
  direct grid_18_320_2053
  ⟨[0x3734eb7eb7ee3efe797aff6aaff68c4c7bdea79467feeeeeff5a794aef76cccc57fee7bee4e8fef2f75eb7eeded2c4c87dbecdfe52524848bd7efdce52524848,
    0x2534a330b7a63ab23928796a8eb688043b9ca59467fc2aeaf95839088e668cc0549c87b6e4e0f6f2d01cb5a6d6d2c0c85c9c49ac525248001d0cd48c52524840,
    0x10021200222123201002920008008000104250422200220010821000000000040100004c0a012a010001000809080800c040000020000000008000002100000].map (expand 9),
    [⟨2,[5,8,13]⟩, ⟨2,[8,64,72]⟩, ⟨2,[16,64,80]⟩, ⟨2,[16,128,144]⟩, ⟨2,[128,256,384]⟩]⟩ 48 (by decide +kernel)

def grid_18_320_2055 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,7⟩⟩

theorem ok_18_320_2055 : Reject fun x => rho (chart9 grid_18_320_2055 x) :=
  direct grid_18_320_2055
  ⟨[0x7b786ffaf7aefe3e35367beeefb64c8c7fda6b58e77eeeeefb5eb5866ff6cccc5ff6aff6e0ecf2feff56ffa6dad6c8c43dfecdfe96968484fd3efdce96968484,
    0x1250025aa72a223a1112130261a048085a582318262806681a4c15024222440410002120c0e8b2f04d403c20c2d2c00018080990821080809d0c1d8802128000].map (expand 9),
    [⟨1,[5,8,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[19,72,91]⟩, ⟨1,[128,256,384]⟩]⟩ 36 (by decide +kernel)

def grid_18_320_2057 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,9⟩⟩

theorem ok_18_320_2057 : Reject fun x => rho (chart9 grid_18_320_2057 x) :=
  direct grid_18_320_2057
  ⟨[0x3974effeb7be3e3e773afbeaafa68c8c7ffea974676eeeeefb7a77aaefe6cccc5fdeeffee2d8f2f2ff7ebfaed8e2c8c87ffecfde54a24488bf3effee54a24488,
    0x1542b74a6a6223e11082b0880a68084195c21146422e44c0b4811286c6680400050221462d872b298449000d0e280c811540010540044809804900000224480].map (expand 9),
    [⟨1,[4,9,13]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,260,268]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩]⟩ 38 (by decide +kernel)

def grid_18_320_2058 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,10⟩⟩

theorem ok_18_320_2058 : Reject fun x => rho (chart9 grid_18_320_2058 x) :=
  direct grid_18_320_2058
  ⟨[0x7f32ebfaf7fe7e7e317cffeeefe6cccc5bdacf12676eeeeedf5e11ccefe6cccc7ffeafbec4fef6f6df5effeefec4cccc3dbcedfc32c400ccfd7cddcc32c400cc,
    0x7f32ebfaf7fe7e7e317cffeeefe6cccc5bdacf12676eeeeedf5e11ccefe6cccc7ffeafbec4fef6f6df5effeefec4cccc3dbcedfc32c400ccfd7cddcc32c400cc,
    0x69326a3222ee223a11303322a28080005b5acf122222c42adf5a11006f22880804000c2200d4b2b204003322f68080800c38cc38100000c4dd3c110032800080].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[4,256,260]⟩, ⟨2,[8,64,72]⟩, ⟨2,[8,260,268]⟩, ⟨2,[16,64,80]⟩, ⟨2,[16,128,144]⟩, ⟨2,[128,256,384]⟩]⟩ 66 (by decide +kernel)

def grid_18_320_2059 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,11⟩⟩

theorem ok_18_320_2059 : Reject fun x => rho (chart9 grid_18_320_2059 x) :=
  direct grid_18_320_2059
  ⟨[0x75386b7af7fefefe3b767f6eefe64c4c7bfa65b8e7eeeeeeff7ebb666f66cccc57d6a7b6e6dcfefef776f7e6dce6c4c43fbecfde90668844ff7effee90668844,
    0x55182b18b2a2b23230104d0a0202040059984518262e8a025c4c3a0022224c80559027b680d0b2b24110f680dc66808019880988902280000808400810628000].map (expand 9),
    [⟨1,[4,9,13]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,260,268]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[72,439,511]⟩, ⟨1,[128,256,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_320_2060 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,12⟩⟩

theorem ok_18_320_2060 : Reject fun x => rho (chart9 grid_18_320_2060 x) :=
  direct grid_18_320_2060
  ⟨[0x733eeffee7ee7e7e3d70fbeafff6cccc7ffee33e777eeeeefb7a3de0fff6cccc57d6a7b6f0cafafaf776f7e6caf0c0c03dbccddc06f00cc0fd7cfdec06f00cc0,
    0x311ceb1ec62e32021900392806b04804591e233c72362a0a593839000630c80404140316f0c2f2f2d514b5268af000c00d0c890c020004c0dd0c9d8c029004c0].map (expand 9),
    [⟨1,[1,12,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩]⟩ 40 (by decide +kernel)

def grid_18_320_2061 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,13⟩⟩

theorem ok_18_320_2061 : Reject fun x => rho (chart9 grid_18_320_2061 x) :=
  direct grid_18_320_2061
  ⟨[0x79346f7ee7eefefe377a7b6afff64c4c5fde4994f7feeeeedb5a974a7f76cccc7ffeafbed2e8f2f2df5effeee8d2c8c83fbeeffea4528448ff7edfcea4528448,
    0x79346f7ee7a676be317a7b6afef6040c5fdc4994f7f666aedb5a174a3e768c4c5cbc2fbcd2e8b2f2dd5cfbaee8d2c8c818bcafbca4128400fd1ed986a4528448,
    0x10202120200220242130432000020000481c491420120084594811080000000810040020808032b20000100080d0808010000080000280000000000080008400].map (expand 9),
    [⟨1,[5,9,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[72,439,511]⟩, ⟨1,[128,256,384]⟩]⟩ 55 (by decide +kernel)

def grid_18_320_2062 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,14⟩⟩

theorem ok_18_320_2062 : Reject fun x => rho (chart9 grid_18_320_2062 x) :=
  direct grid_18_320_2062
  ⟨[0x3f726b7aa7aebebe713c7f6ebfb60c0c7bfa2ff2f7feeeeeff7ef12c7f76cccc5fdeeffef4cef6f6ff7ebfaecef4cccc7dfccddcc234c00cbd3cfdecc234c00c,
    0x39524b6aa2a236ba01102f6aaeb600084a5a2f5266f0a6ea5d4c110c4870c84814c2039af0c232b217141702c6f4c0c01cd8c1d84230c0001d189dc0c230c004].map (expand 9),
    [⟨1,[1,12,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[72,439,511]⟩, ⟨1,[128,256,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_320_2063 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,15⟩⟩

theorem ok_18_320_2063 : Reject fun x => rho (chart9 grid_18_320_2063 x) :=
  direct grid_18_320_2063
  ⟨[0x3578ebfaa7ae3e3e7b36ffeebfb68c8c5bda8558777eeeeedf5e5b86fff6cccc77f6e7f6d6ecfefed756b7a6ecd6c4c47ffeeffe60964884bf3edfce60964884,
    0x1178a378a62e3e3a1930db6ab2b68c0c5bd88158363a2e28df5a1b0078b68cc85772a772d6e4f6fe96469322e8d440840d58855a609040849d088e0860924084,
    0x480140262a322010000900201208000848010820200020894819002010000000402000c4c03020000002004080000000000100000040000000000000000080].map (expand 9),
    [⟨1,[5,9,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩]⟩ 49 (by decide +kernel)

def grid_18_320_2081 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,17⟩⟩

theorem ok_18_320_2081 : Reject fun x => rho (chart9 grid_18_320_2081 x) :=
  direct grid_18_320_2081
  ⟨[0x393a6bfeb7eefe3e77747feaaff64c8c7fda477467feeeeefb5e99aaef76cccc5ff6a7fee2eefef2ff56f7aed8d4c4c87fbcedde54548888bf7cddee54548888,
    0x382863feb6e6be3a36207feaa7b600085ed8051022f6eca2db5c992ae6368c481a822776e2eefeb27e463720d8d480c83898659804548888951c998854108888,
    0x800414a2200022200000000802200005808010022220000080819002232800008000014a2843232000010008080000008080000000080001000800010108000].map (expand 9),
    [⟨2,[4,8,12]⟩, ⟨2,[4,256,260]⟩, ⟨2,[8,64,72]⟩, ⟨2,[19,72,91]⟩, ⟨2,[128,256,384]⟩]⟩ 48 (by decide +kernel)

def grid_18_320_2083 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,19⟩⟩

theorem ok_18_320_2083 : Reject fun x => rho (chart9 grid_18_320_2083 x) :=
  direct grid_18_320_2083
  ⟨[0x7576ef3ae7ae3efe3338fb6eefb68c4c7bde8bb8e63e6eeeff5a55666ff6cccc57f6abb2e6eaf2fe775ebfe6dcd0c8c43ffce99a90904444ff3c5dee90904444,
    0x5576eb2aa6aa2eae3310bb6eaab2000c5b5e8b18662266eeff5a114424b64c4c5576aaa2e6aae2aa57543aa6dcc088c43d7c898890904444ff1c5d4c90904444,
    0x1060a02aa2aa22a21010080aa0a20008424c080804206620dc581000003244041004a2a2e68822aa545008a28080808010088808108004049c08110490904400].map (expand 9),
    [⟨2,[4,8,12]⟩, ⟨3,[4,256,260]⟩, ⟨3,[8,64,72]⟩, ⟨2,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_320_2084 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,20⟩⟩

theorem ok_18_320_2084 : Reject fun x => rho (chart9 grid_18_320_2084 x) :=
  direct grid_18_320_2084
  ⟨[0x33706bfee7bebc3e3c3e7feaffa60cc87fda0d3e77eeeeeafb5e93e0ff66ccc857feefb6f0fcf2f2f51ebfe6cac6c0c03d7cefdc0606c0c03c3edfec0606c0c0,
    0x10106b3e862eb0381c185ae0baa608005dd809007226a008181e0220b7268cc054500914f0f0f0f2101c93a0c2c0c0c03c1c81080606c0c03c1c80400606c0c0].map (expand 9),
    [⟨1,[1,8,9]⟩, ⟨3,[8,64,72]⟩, ⟨2,[128,256,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_320_2085 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,21⟩⟩

theorem ok_18_320_2085 : Reject fun x => rho (chart9 grid_18_320_2085 x) :=
  direct grid_18_320_2085
  ⟨[0x797aeb7ee7be3efe3734ff6affa68c4c5ffaa794f76eeeeedb7e794a7fe6cccc7fd6e6bed2defef2df76b7eee8e4c4c83ffccdfea4a44848ff3cfdcea4a44848,
    0x5958696a8292363612106b68d2a604004dc882103722cea0d91c180a332608c84494a692d2dab2b28614320ae8a480c00018c8d8848048489c148108a0a40048,
    0x100800001200201000080002820400010002103000000088041002302000000014001210903022040002000080000000100000000000000400000020200000].map (expand 9),
    [⟨2,[5,8,13]⟩, ⟨2,[8,64,72]⟩, ⟨2,[19,72,91]⟩, ⟨2,[128,256,384]⟩]⟩ 43 (by decide +kernel)

def grid_18_320_2086 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,22⟩⟩

theorem ok_18_320_2086 : Reject fun x => rho (chart9 grid_18_320_2086 x) :=
  direct grid_18_320_2086
  ⟨[0x3f3cef7aa6fe7ebe7172fb6ebfe6cc0c7bdec1f2f76eeeceff5a1f2c7fe2cccc5ff6a7fef4f8f2f2fe56b7aecec2c0c07dbeefdcc2c20c0cbd7edfacc2c20c0c,
    0x3b30eb7886bc3ab271526a2c3fe2c00c19dc81727226accecf5a1b2c3762cc8c5554a3b6f0f0f2f25454b22ec0c0c0803d980c1cc2c20c00bd52dc2cc2c2000c,
    0x10104860040400100110280c36a200000008000022060000881011081102000800502020f0f0b0b200000220c0c040802010080480c000000810080800820000].map (expand 9),
    [⟨2,[1,8,9]⟩, ⟨3,[8,64,72]⟩, ⟨2,[19,72,91]⟩, ⟨3,[128,256,384]⟩]⟩ 49 (by decide +kernel)

def grid_18_320_2087 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,23⟩⟩

theorem ok_18_320_2087 : Reject fun x => rho (chart9 grid_18_320_2087 x) :=
  direct grid_18_320_2087
  ⟨[0x35366ffaa7fefe3e7b787beebfe64c8c5bfe6b5877eeeeeedf7ab586ff66cccc77deaff6d6daf2fed77effa6ece0c8c47fbccdfe60608484bf7cfdce60608484,
    0x21004b7aa5b4b23649787b8ab6a200045a5e0918372a8a005a5a3102bf22888854542b30d6dab2ba1018b7868ce0c8801c1c8518604084840078098660608484].map (expand 9),
    [⟨1,[5,8,13]⟩, ⟨1,[8,64,72]⟩, ⟨1,[128,256,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_320_2088 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,24⟩⟩

theorem ok_18_320_2088 : Reject fun x => rho (chart9 grid_18_320_2088 x) :=
  direct grid_18_320_2088
  ⟨[0x7d306f7ee7eebebe337e7b6afff60c0c7bfa03de777eeeeeff7edd00fff6cccc5fdee7f6f6ccfafaff7eb7a6ccf6c0c03fbeedfc00f6cc00ff7eddcc00f6cc00,
    0x39106b6e23ceaeaa33107b6aa7a60c0c7ada031e3336aaa2fe4cdd005476c4885c98a6a6f6ccfab21210b7a6c4f480c03c88011c00f688008c0cdd8800b2c400,
    0x4800002a2200007b000202000008080010000000000808110000008000100000002044a222000000008000000000080000000000000000110000108000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,260,268]⟩, ⟨1,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_320_2089 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,25⟩⟩

theorem ok_18_320_2089 : Reject fun x => rho (chart9 grid_18_320_2089 x) :=
  direct grid_18_320_2089
  ⟨[0x773aeffee7ee3e3e3974fbeafff68c8c5bdaa974f7feeeeedf5e77aa7f76cccc77f6effed4eef2f2d756bfaeeed4c8c83dbccfdea2544488fd7cffeea2544488,
    0x40082b2aa2a214221120092a2a26888c5aca0150226644a0595e5108122200005494033280e2b2f214041a02cac4c8c008880410a200448099201cc420100000].map (expand 9),
    [⟨1,[4,9,13]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,260,268]⟩, ⟨1,[72,439,511]⟩, ⟨1,[128,256,384]⟩]⟩ 36 (by decide +kernel)

def grid_18_320_2090 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,26⟩⟩

theorem ok_18_320_2090 : Reject fun x => rho (chart9 grid_18_320_2090 x) :=
  direct grid_18_320_2090
  ⟨[0x317cebfaa7ae7e7e7f32ffeebfb6cccc7ffecf12f7feeeeefb7a11cc7f76cccc57d6afbef2c8f6f6f776ffeec8f2cccc7ffeedfcc43200ccbf3eddccc43200cc,
    0x10108908848032227c006b20afa600005c4c0b10662022c4484811083030000800002210f2c83232d4003a22c8d0800010548188802200c41c0c198000120000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,260,268]⟩, ⟨1,[72,439,511]⟩, ⟨1,[128,256,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_320_2091 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,27⟩⟩

theorem ok_18_320_2091 : Reject fun x => rho (chart9 grid_18_320_2091 x) :=
  direct grid_18_320_2091
  ⟨[0x3b766b7aa7aefefe75387f6ebfb64c4c5fde65b8777eeeeedb5abb66fff6cccc7ffea7b6d0eafefedf5ef7e6ead0c4c47dfccfde66908844bd3cffee66908844,
    0x31726b3a06aaba365138096eaaa204045dcc24b837228800d95819667674804c15062232d0eaf2f29d1c1026a8c04080100ccc8866908000191881a622908004].map (expand 9),
    [⟨1,[4,9,13]⟩, ⟨1,[4,256,260]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,260,268]⟩, ⟨1,[128,256,384]⟩]⟩ 42 (by decide +kernel)

def grid_18_320_2092 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,28⟩⟩

theorem ok_18_320_2092 : Reject fun x => rho (chart9 grid_18_320_2092 x) :=
  direct grid_18_320_2092
  ⟨[0x3d70effeb7be7e7e733efbeaafa6cccc5bdae33ee7eeeeeedf5e3de06f66cccc7ffea7b6c6fcfafadf5ef7e6fcc6c0c07ffecddcf0060cc0bf3efdecf0060cc0,
    0xd70ebfab6be3a3e711cfbeaafa60cc05bd8633e67eeeeecdf5e3de06f668cc85ffca7b2c6fcf2fa951cf3e6fcc6c0c05dfccd58f00600809e1e71e8f0060cc0,
    0x100b2a921232300000630a8206008009080018220288280b1e1820232204c0011002108090f2b2000400a0d48680000c18001010020000000c500050020480].map (expand 9),
    [⟨2,[1,12,13]⟩, ⟨2,[8,64,72]⟩, ⟨2,[72,439,511]⟩, ⟨2,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_320_2093 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,29⟩⟩

theorem ok_18_320_2093 : Reject fun x => rho (chart9 grid_18_320_2093 x) :=
  direct grid_18_320_2093
  ⟨[0x377a6f7eb7befefe79347b6aafa64c4c7bfa4994676eeeeeff7e974aefe6cccc57d6afbee4def2f2f776ffeedee4c8c87dfceffe52a48448bd3cdfce52a48448,
    0x35786b3eb7b6fefa79147b6aa3a60c4879da09946766aeeeff7c974aefa6ccc854d62db6e4def2f2d554bfaadee4c8c87cdccb9e12a08440ac1cdbca12a08048,
    0x10102912a6b210120010030222a200005818000024028000581c000062a6000800002810c4d432b200100808d0a4800008000912000080000000000012200000].map (expand 9),
    [⟨2,[5,9,12]⟩, ⟨2,[8,64,72]⟩, ⟨2,[128,256,384]⟩]⟩ 54 (by decide +kernel)

def grid_18_320_2094 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,30⟩⟩

theorem ok_18_320_2094 : Reject fun x => rho (chart9 grid_18_320_2094 x) :=
  direct grid_18_320_2094
  ⟨[0x713c6b7af7febebe3f727f6eefe60c0c5fde2ff2676eeeeedb5af12cefe6cccc77f6effec2f8f6f6d756bfaef8c2cccc3fbecddc34c2c00cff7efdec34c2c00c,
    0x513c2b7af7febabe3f727f2eefe600085fdc2fb2676eeeeedb5ab12cafe2cc8c55d4afbac2f8f6f6c454bfaef0c2cccc1fbccdd834c2c00cdf5edd8c34c28008,
    0x140b10c6f2123209101b2822c200004c5c0930022080044858312022a2000800100a30c0c030b20010202020c2808418100800100080000818000430828000].map (expand 9),
    [⟨2,[1,12,13]⟩, ⟨2,[8,64,72]⟩, ⟨2,[128,256,384]⟩]⟩ 57 (by decide +kernel)

def grid_18_320_2095 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,31⟩⟩

theorem ok_18_320_2095 : Reject fun x => rho (chart9 grid_18_320_2095 x) :=
  direct grid_18_320_2095
  ⟨[0x7b36ebfaf7fe3e3e3578ffeeefe68c8c7ffe8558e7eeeeeefb7a5b866f66cccc5fdee7f6e0dafefeff7eb7a6dae0c4c43dbceffe96604884fd7cdfce96604884,
    0x111021000000221210100008a0400084490804182420000a0058190624204080000020308090b2120040300298e0000000100010100000000008000012000084].map (expand 9),
    [⟨1,[5,9,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[72,439,511]⟩, ⟨1,[128,256,384]⟩]⟩ 32 (by decide +kernel)

def grid_18_328_652 : Grid := ⟨⟨1,2,40⟩,⟨2,16,76⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_328_652 : Reject fun x => rho (chart9 grid_18_328_652 x) :=
  direct grid_18_328_652
  ⟨[0xff0ac3a777e7eeeee7ee7ee9ff6cccc7ebeeede35fcf0c67b7eebeef5f6c0cc77deeeded7eebeeefc3acf60ffa6cc0c60f660f6f30afc0a0f5c0facf3c00cc0,
    0x10100830020810032000000000009000101000300000100120900000000090001000081002080003009000000000f000105000b0000a000b0000000000].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 29 (by decide +kernel)

def grid_18_328_708 : Grid := ⟨⟨1,2,40⟩,⟨2,16,100⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_328_708 : Reject fun x => rho (chart9 grid_18_328_708 x) :=
  direct grid_18_328_708
  ⟨[0xf3aacf0d77edeeeee7ee7ee5ff60ccc7edeeebef3fc36c67b7eebeef9f6cccc777eee7eb7eedeeefc50cf0affa6cc0c60fc60fcf50afa0a0f360fc63fc0c0c0,
    0x10001081081202003403020980008004000010000010802000010000000000200c203011081202080001001900800000382030900090000c10030210800000].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 29 (by decide +kernel)

def grid_18_328_709 : Grid := ⟨⟨1,2,40⟩,⟨2,16,101⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_328_709 : Reject fun x => rho (chart9 grid_18_328_709 x) :=
  direct grid_18_328_709
  ⟨[0x2db08e7a77fe7e6ee67eefeedff68ccc7efeee9e71d6b4ecfb7e6beef1f6c4cc7fdee6de97eefeeede7aed20ff26cc8c4af64af6f7a0f8a0a51ca5ecb7404840,
    0x2db08e7a77fe7e6ee67eefeedff68ccc7efeee9e71d6b4ecfb7e6beef1f6c4cc7fdee6de97eefeeede7aed20ff26cc8c4af64af6f7a0f8a0a51ca5ecb7404840,
    0x9100a121188322280182128980000000890021a11843000031a2920910400000b92021210881222801821209900000008900212158030208118212095000000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_328_710 : Grid := ⟨⟨1,2,40⟩,⟨2,16,102⟩,⟨4,32,128⟩,⟨8,64,256⟩⟩

theorem ok_18_328_710 : Reject fun x => rho (chart9 grid_18_328_710 x) :=
  direct grid_18_328_710
  ⟨[0x4ff2ec3857fe5e6ea67eafee9ff6cccc7a9eeafe37f4f2ceff7e6feef5f6c0cc7ffee6fef7ae9eaefc18cf42ff66cccc2cf42cf4f1c2fec2c37ec38ef3000c00,
    0xd102c3015ec1e200038030a9c248c800814603c1180320021180b42904000002b9220701088102e84184702d900404c08b020307080f0c2831e0306b1000000].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 37 (by decide +kernel)

def grid_18_328_1058 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,18⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1058 : Reject fun x => rho (chart9 grid_18_328_1058 x) :=
  direct grid_18_328_1058
  ⟨[0x48fcaffa33ee7e7efa7eb7eed7f60ccc6fbeee12d7f6fccc6f7eeeeedbf6cccc7ef6e77ed7fabebecc74ff6a33e2cc0c33deccfcf322fccc331ecc00ff22cccc,
    0xfcad3211e432586a52b72891a000c841902c10d1c0b880491e222ad8c480802236e43ad4aa32920874ff2213a2000023de043891009000211c0000dd000000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[19,108,127]⟩, ⟨2,[64,256,320]⟩, ⟨2,[128,256,384]⟩]⟩ 39 (by decide +kernel)

def grid_18_328_1059 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,19⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1059 : Reject fun x => rho (chart9 grid_18_328_1059 x) :=
  direct grid_18_328_1059
  ⟨[0x6a56affa33ccf6f6fa7e3fee7df684cc6fbeccb8f57e56eee77eeeeef9f6cccc7e7e6ff6f5fabebeee56ffe2bbc0cc8411fc66def388de66993c4488ff004444,
    0x6a56afba338c96b6aa763fea75e684cc6f3e4cb8f55e14eee17666aaf9d6888c6a7e6fb0f5ca9abeea563fa2b3c08c84117c2698f3889c66993c4488ff004444,
    0x850022011880600081003221100000000080000d1000002001006009000000008100220000000020a102b221100000000180000910800000810040099000400].map (expand 9),
    [⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 51 (by decide +kernel)

def grid_18_328_1153 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,65⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1153 : Reject fun x => rho (chart9 grid_18_328_1153 x) :=
  direct grid_18_328_1153
  ⟨[0x2e9a8f1a37ccf6f6e37ef36e5be648c82fbaae9ab5e634cce27ee26edbc6c8c86ef64ff6b5b6b6368d54ff2e9982cc0845fc44fcb744f444aa1e8844ff228888,
    0x2a1a001a15c030d2630a536a49824080021a2a1a11c030c04270626ac9c0408804a041b09524b63489108f009100c00801b8047c1504b4048a10880099000008,
    0x20000000000000000000000000000000000000000000000000000000000000000000000000].map (expand 9),
    [⟨3,[16,128,144]⟩, ⟨2,[128,256,384]⟩, ⟨2,[183,364,475]⟩]⟩ 34 (by decide +kernel)

def grid_18_328_1155 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,67⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1155 : Reject fun x => rho (chart9 grid_18_328_1155 x) :=
  direct grid_18_328_1155
  ⟨[0x6a56ebbe33cc7e7eaf7e3feed5f684cc6fbe6e56f17eb8cc7e7eeeee9de6cccc7e7ee37ef5bafabadd30ffa277a6cc8411fc88fcf388fc88661a4488ff664444,
    0x6a566a9e31c8323a2f7a3fea95a684c46ab66a56b14ab0c82e7a2eea998684844a7c427cf198fa9add107fa21506c40401f808fcf188f8886610448095060404,
    0x421402141008300a024a032a810080404a166a16100830400e2022228180808002380250d188f080440011000506040000f00070f188f0080400440080040400].map (expand 9),
    [⟨3,[16,128,144]⟩, ⟨2,[128,256,384]⟩]⟩ 51 (by decide +kernel)

def grid_18_328_1538 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,130⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1538 : Reject fun x => rho (chart9 grid_18_328_1538 x) :=
  direct grid_18_328_1538
  ⟨[0x48fcebbe33eef2f6fa7e7beed7f6c0cc7efaee12f56efcccf67aeeeebde6cccc7ef66ff6d7fafafacc74ffa633e2cc8044fcccfcb7ccfccccc78cc00ff44cccc,
    0x40fc6b9e11cab2b23a7e3bae91c200c8363aea12b542fcc8323a6e06bdc684007e766b9695e2d2b24c747fa611e2c40000784c3c37ccf48ccc304800ff448484,
    0x2c4904118802820206230c01400080021a080005008000021a2200854080000a060b140100820208003b041100840000380030000090000030000095008000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[16,64,80]⟩, ⟨3,[64,256,320]⟩, ⟨3,[128,256,384]⟩]⟩ 49 (by decide +kernel)

def grid_18_328_1544 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,136⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1544 : Reject fun x => rho (chart9 grid_18_328_1544 x) :=
  direct grid_18_328_1544
  ⟨[0x7b30ebfa33eef67eeb7e7beef5f6c0cc6fbeccded7f6decce77eeeee9ff6cccc6f7e6f7ef5befabeff30ff6a33a6cc0c77fceefcb700de00ff3cccccff00cc00,
    0x6b102bfa31ccf678cb5e3beef5e6c0cc6f1e0c9ad5e29ec4e7162e229df68cc0687e027ef5aefabece30376a31a6cc0c67fca6fc9700d200ff3c00c4dd004800,
    0x800001011c41000001021229400000004100012018010000000220200c00000004c003240841002080003021180000004980010100010000010000081000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,364,475]⟩]⟩ 49 (by decide +kernel)

def grid_18_328_1545 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,137⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1545 : Reject fun x => rho (chart9 grid_18_328_1545 x) :=
  direct grid_18_328_1545
  ⟨[0x599aebfa33cc7ef6eb7ef3ee5ff648cc6fbeee74f57e74ee6f7eeeeebdf6cccc6ff6e7f6d7befabedd12ffe2bb84cc8455de44deb7aafcaa551e4444ff224488,
    0x118225232cc38a0095823621a84088806182254942010a0061c2244986080800332a252908cb8000912ab6299848800041a0050b4201428041e0040b1200408].map (expand 9),
    [⟨1,[16,64,80]⟩, ⟨1,[64,256,320]⟩, ⟨1,[128,256,384]⟩]⟩ 38 (by decide +kernel)

def grid_18_328_1664 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,192⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1664 : Reject fun x => rho (chart9 grid_18_328_1664 x) :=
  direct grid_18_328_1664
  ⟨[0x7bdeebbe33ccf6f6be7eb7ee5ff60ccc6ffacc30d77edeee7e7eeeeef9f6cccc6ff66ff6f5fafafacc30ff6affa6cc0c77deeedeb7eedeee003c00ccff000000,
    0x6bdaeb3e31c43212ba5e972e59200cc4016a4c30d55ed2e63e7eea6e11c4c8c86ff02356c19a30f0cc307f22fb84cc0c479aae5cb5cad2a6003c00ccff000000,
    0x10000000000010010200000400000000100100108020000000000000000000000000003000880021001100840000000000000000000030000090000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[128,256,384]⟩, ⟨1,[183,364,475]⟩]⟩ 47 (by decide +kernel)

def grid_18_328_1665 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,193⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1665 : Reject fun x => rho (chart9 grid_18_328_1665 x) :=
  direct grid_18_328_1665
  ⟨[0x5974ebbe33ee7e7ebe7e3feef5f684cc6ffaee9af5f674ccf67eeeeedbf6cccc6f7ee77ed7fafafaee12ffe27784cc8455fc44fcb744fc44aa1e8844ff228888,
    0x9300a3811ec36662a7c33ee958680806bfa6a9a11867400a2122a66dbc4048c417a603ad7eadaface122f225584888045f844b891447c40aa1a0844dd228880,
    0x100001011883200000811208100000000a02210008010000000222211000000010800108180103288120b220000000000180010010030008800000009000080].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 48 (by decide +kernel)

def grid_18_328_1666 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,194⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1666 : Reject fun x => rho (chart9 grid_18_328_1666 x) :=
  direct grid_18_328_1666
  ⟨[0x3f12affa77cc7e7efa7e7beed7f6c0cc6fbeccfcd7f612eef67eeeeebdf6cccc6f7ee77ef5bebebecc74ffa633e2ccc033de22def322de22cc78cc00ff44cccc,
    0x2f1023fa77cc5e7eea7a7bee93f400cc6f9e0cfcd7f210eee67aeeeebdf6c4c06f7ea77ef5aebebecc74ffa233e2cc0023dc22de3300de22cc304c00ff40c8c0,
    0x2300205855885c0000083322938000800c9c005c9180000080000800314000800c1c80329184108680303b0011000000218c00183300100088000000d9000000].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[128,256,384]⟩]⟩ 57 (by decide +kernel)

def grid_18_328_1672 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,200⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1672 : Reject fun x => rho (chart9 grid_18_328_1672 x) :=
  direct grid_18_328_1672
  ⟨[0xcdeafbe77cc7ef6eb7e7beef5f6c0cc7efaee30f57e30eee77eeeee9ff6cccc7ef6e7f6d7fabefaff30ff6a33a6cc0c00de00def3eefceeff3cccccff00cc00,
    0x8deaf1e11cc12b2e95033aaf1f400c87a7aee30514a30a6e55e2aae9ff48cc07ab2e7d2d7009e100930132a13a64c00001a001033c8fcaeef180048f9000000,
    0x100d10118000000000210081840080023008101100100000000220880004002212251010009600080003200004000000100000100010000800000801000000].map (expand 9),
    [⟨2,[1,4,5]⟩, ⟨2,[19,108,127]⟩, ⟨2,[128,256,384]⟩]⟩ 47 (by decide +kernel)

def grid_18_328_1673 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,201⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1673 : Reject fun x => rho (chart9 grid_18_328_1673 x) :=
  direct grid_18_328_1673
  ⟨[0x2e74afbe77eef67eeb7ef3ee5ff648cc7efacc9ad7f69acc6f7eeeeebdf6cccc7e7e6f7ef5fabefadd12ffe2bb84cc8422fcaafcf344de44551e4444ff224488,
    0x2e74afba75eab67ee97ef36e19f640887efa8c9ad1f292cc6f3eeeea9df6c4887e7e2f3ed5bab6fa9d12f762b984c48022fcaa3cf1409644551e4444dd224488,
    0x20100010010010100008310008000080280000121080120008002222118000800008001081801010011011229900000020082230010012000010000081000080].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_328_1674 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,202⟩,⟨8,64,256⟩⟩

theorem ok_18_328_1674 : Reject fun x => rho (chart9 grid_18_328_1674 x) :=
  direct grid_18_328_1674
  ⟨[0x4812ebfa33ccf67eaf7eb7ee7df60ccc7ebeeefcf5f6fcee6f7eeeeedbf6cccc7e7e6f7ed7befabeff74ffa6ffe2ccc044deccdeb722fc2233780000ff4400cc,
    0x48126b7a33ccf23e8f7cb7ee3de204cc4ebe6af8f5f6d4ea6f7ceeccdbe08c84067a2b3ad7bed0bafb50ff20ff00848044decc5ab702fc2233580000ff4000cc,
    0x10023033c87004881c33ce192000cc08100010118010000800000011800080001a0030018010000900b3009900000000de48122300dc0001400000b30000cc].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[128,256,384]⟩]⟩ 55 (by decide +kernel)

def grid_18_328_2054 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,6⟩⟩

theorem ok_18_328_2054 : Reject fun x => rho (chart9 grid_18_328_2054 x) :=
  direct grid_18_328_2054
  ⟨[0x4e72ef7af7aebebefc3cf76edfb6cc0c6ffacef297fedeeee77eec2cdf76cccc7bde6bfef1cef6f6eb7efbae37f4c0cc3cfc2cdcf734f00c3c3c2cecfb340c0c,
    0x2124312138812aae4103722c184c0000652025203e012a003382420d9400044381a089211c030500a163b021104c0080cd80cd0d100d0000c3028e0d1000000].map (expand 9),
    [⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩, ⟨1,[219,364,439]⟩]⟩ 38 (by decide +kernel)

def grid_18_328_2055 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,7⟩⟩

theorem ok_18_328_2055 : Reject fun x => rho (chart9 grid_18_328_2055 x) :=
  direct grid_18_328_2055
  ⟨[0x6c78e75a57ae3e3ece36ffee7d964c846758ec58b76edeeeef5ece06fdb6cc8c6bf6ebf671a4f8b6eb567ba6b196c88406fe86fef1947884163e86ceb1968084,
    0x6458645817ac1e24ce126f6a1d840c8466586458976c5e2cce5a4e02f984cc844bf22372718478b40a523b2291840884027a027af1847084023a020a90840084,
    0x205840581428102006004a0a1800000000480048102810208a0802025880088002e002705080300002000322800000000258025a108010000228020a00800000].map (expand 9),
    [⟨2,[16,64,80]⟩, ⟨3,[16,128,144]⟩, ⟨2,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_328_2059 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,11⟩⟩

theorem ok_18_328_2059 : Reject fun x => rho (chart9 grid_18_328_2059 x) :=
  direct grid_18_328_2059
  ⟨[0x6e38ef7a57fe3efedc76f76e7fe64c4c6ffaeeb8b7eedeeee77ecc66ff66cccc7fd6efb675dcf2feef767fe6b3e6c4c418be88def3667444187e88eeff668844,
    0x2a180110158010a2c050232a4500440823982a181128102220100000ce0080002b9009905180b00001143382b000c40008888818104010440018088880008000].map (expand 9),
    [⟨1,[4,256,260]⟩, ⟨1,[16,64,80]⟩, ⟨1,[16,128,144]⟩, ⟨1,[128,256,384]⟩, ⟨1,[219,364,439]⟩]⟩ 35 (by decide +kernel)

def grid_18_328_2061 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,13⟩⟩

theorem ok_18_328_2061 : Reject fun x => rho (chart9 grid_18_328_2061 x) :=
  direct grid_18_328_2061
  ⟨[0x5e34e77e77ee3efeec7aff6a5ff64c4c77dece9497fedeeeff5aec4adf76cccc6bfeebbe71e8fef2fb5e7beeb7d2c8c824bea4fef7527848247ea4cefb528448,
    0x5e34877477ec36e0cc7aff6a1bc64c44579ec69497ee1ee0dd1aec4ade4448842bde29b611e0beb2fb4a2b2eb1c088c024bea4b6b1407848242aa4ceb9408440,
    0x6100010118012a0401a0122190000000484001417a01620880060025c0048002194211401a010a028002b028180008020948014010010002002200211400040].map (expand 9),
    [⟨2,[16,64,80]⟩, ⟨2,[16,128,144]⟩, ⟨2,[128,256,384]⟩]⟩ 52 (by decide +kernel)

def grid_18_328_2062 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,14⟩⟩

theorem ok_18_328_2062 : Reject fun x => rho (chart9 grid_18_328_2062 x) :=
  direct grid_18_328_2062
  ⟨[0x2472a77255ae7ebe8e3cbf6e5da40c0c277aac72f7fedeeeaf3ece2cbf640ccc4fdeefda31c4fa946f3e7f2ef0f4c8c442dcc2dcf1243c0c423cc2ecfd14c004,
    0x2072a67255aa72be8e383f2a1da40c04267aa07275ae14aa8f3a0e2894440cc44bda4bd2318470800b3a4f2ad080c88442d8c2d070043c04421cc268f814c004,
    0x20520050548252b20e28222019000c0400500052108810a08b2002201000000443d8435010803000080a0a2a9080008042d042d0700030044208022810008000].map (expand 9),
    [⟨2,[16,64,80]⟩, ⟨3,[16,128,144]⟩, ⟨2,[128,256,384]⟩]⟩ 45 (by decide +kernel)

def grid_18_328_2082 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,18⟩⟩

theorem ok_18_328_2082 : Reject fun x => rho (chart9 grid_18_328_2082 x) :=
  direct grid_18_328_2082
  ⟨[0x4c7caffaf7ae7e7efe32b7eedf360ccc67feee1297fedeeeef7accccdd76ccc47fd6ebbef7c8f6f6ef767bee3172c0cc32feccfcf13230cc223eccccfd32cccc,
    0x4018afbaf7aa325cee1237e6df2200cc45fc6a12978c16e6ef7808c0dd4688806156ebbaf7887294ef6433ee310200cc22feccb0c10230cc221e4c88dd02c840,
    0x1800000100024462003222d10000c000682a12010012e6090000008900000001000800f50032002c40332a11000000003a0830010030c40000000099000000].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[4,256,260]⟩, ⟨2,[19,108,127]⟩, ⟨2,[128,256,384]⟩]⟩ 49 (by decide +kernel)

def grid_18_328_2083 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,19⟩⟩

theorem ok_18_328_2083 : Reject fun x => rho (chart9 grid_18_328_2083 x) :=
  direct grid_18_328_2083
  ⟨[0x6e76a77a57aefefedc38bf6e7fb68c4c6fdeccb8b77edeeee75aee66fff6cccc7ffe6bb675eafefeef5efbe6b3d0c8c418fc66def390b844183c66eeff904444,
    0x6276233a578ebafecc309b6637b488442b4ec498b75c96e6e31aa660ffd6084c33a621b275e8fef2ef1eb966a2d0c84400fc6698719098441838620eff900444,
    0x2000012a158a9222c830092201008844010844180508100001120000cb800000002001025188b0120b02012200008040004c44881180100010380000a1800000].map (expand 9),
    [⟨2,[4,256,260]⟩, ⟨2,[9,260,269]⟩, ⟨2,[128,256,384]⟩]⟩ 52 (by decide +kernel)

def grid_18_328_2084 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,20⟩⟩

theorem ok_18_328_2084 : Reject fun x => rho (chart9 grid_18_328_2084 x) :=
  direct grid_18_328_2084
  ⟨[0x7c70a7fed7be7e7ece3ebfeaffa60ccc7fdace3eb7eedeeef75eece0ff66cccc6bfeefb6f3fcfafafb5e7fe635c6ccc00efee0dcf5063cc00e3ee0ecf906c0c0,
    0x6c3027fad73e7e7a8e1ebfe2df060cc07dda8e3e934e56eef71aa060ff660cc84bfc4f92f1f83af8e31e3be611068cc00efee0dcf1063c80063ee068f90640c0,
    0x20100010110810300214ab20520400804110022a1100122e00122060d1020080403002105100320882102362110000c0023ce010110030000018602091040080].map (expand 9),
    [⟨3,[128,256,384]⟩, ⟨3,[219,364,439]⟩]⟩ 55 (by decide +kernel)

def grid_18_328_2085 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,21⟩⟩

theorem ok_18_328_2085 : Reject fun x => rho (chart9 grid_18_328_2085 x) :=
  direct grid_18_328_2085
  ⟨[0x5e7aaf7e77befefeec34b76a5fa68c4c77faec94976edeeeff7ece4adfe6cccc6bd66fbe71def2f2fb76ffeeb7e4c4c824fc4afef7a4b448243c4acefba44848,
    0x4e7aad5e77befefaec34336a5ba48c4873faec94954edee6ff7e864adba4cc486bd66dbe71dcb2b2eb76ffeab3a4c44824fc4abed7a4b440243c4aca7ba40048,
    0x8182112158090500810330219a080400012201091089222a91002021180800048902110018010102910232291808000001802329180b0402010020211a00000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 58 (by decide +kernel)

def grid_18_328_2086 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,22⟩⟩

theorem ok_18_328_2086 : Reject fun x => rho (chart9 grid_18_328_2086 x) :=
  direct grid_18_328_2086
  ⟨[0x3c3cef7a57febebe8e72f76e7fe6cc0c77decef2f76edeeeff5aec2cbfe6cccc6ff66bfe37f8f6f6ff56fbaef1c2c0cc42be2cdcf1c2f00c427e2cecfdc20c0c,
    0x3c3ccf7a57f0beb68e72732e3fc2cc0c37dc4e72972cd6a6df5ae82cbde2cc0c4fb40bfa15e8d2b2cf54fbaeb1c2c08c42be2cd8d1c2f004427a2cacfdc2000c,
    0x8180110018010100010212019820000001802121108122288002020308000000890033011809010081021228180000000182010918020000218202010800000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 54 (by decide +kernel)

def grid_18_328_2087 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,23⟩⟩

theorem ok_18_328_2087 : Reject fun x => rho (chart9 grid_18_328_2087 x) :=
  direct grid_18_328_2087
  ⟨[0x1e36e7faf7fe3e3eac78ffeedfe64c8c7ffeec58d7eedeeef77ace869f66cccc6fdeebf6b5dafefeff7e7ba673e0c8c468bc86fef3607884687c86ceff608484,
    0xe36e5baf5fe3e3eac78ffaedde64c8c6ffee858d7aed66a977ace869f66c8cc2fdeebf495dafefef77a7ba633e0488468bc86feb1607884687c860eff608084,
    0xe1201101188321ea07837269540408425dea0509320122a00388e029f644080211a6b341508301a81103b26314000004090823a110070806078020215608080].map (expand 9),
    [⟨3,[128,256,384]⟩, ⟨3,[219,364,439]⟩]⟩ 63 (by decide +kernel)

def grids4 : List Grid := [
  grid_18_320_1165,
  grid_18_320_1537,
  grid_18_320_1544,
  grid_18_320_1601,
  grid_18_320_1608,
  grid_18_320_1665,
  grid_18_320_1668,
  grid_18_320_1672,
  grid_18_320_1673,
  grid_18_320_1676,
  grid_18_320_2049,
  grid_18_320_2051,
  grid_18_320_2053,
  grid_18_320_2055,
  grid_18_320_2057,
  grid_18_320_2058,
  grid_18_320_2059,
  grid_18_320_2060,
  grid_18_320_2061,
  grid_18_320_2062,
  grid_18_320_2063,
  grid_18_320_2081,
  grid_18_320_2083,
  grid_18_320_2084,
  grid_18_320_2085,
  grid_18_320_2086,
  grid_18_320_2087,
  grid_18_320_2088,
  grid_18_320_2089,
  grid_18_320_2090,
  grid_18_320_2091,
  grid_18_320_2092,
  grid_18_320_2093,
  grid_18_320_2094,
  grid_18_320_2095,
  grid_18_328_652,
  grid_18_328_708,
  grid_18_328_709,
  grid_18_328_710,
  grid_18_328_1058,
  grid_18_328_1059,
  grid_18_328_1153,
  grid_18_328_1155,
  grid_18_328_1538,
  grid_18_328_1544,
  grid_18_328_1545,
  grid_18_328_1664,
  grid_18_328_1665,
  grid_18_328_1666,
  grid_18_328_1672,
  grid_18_328_1673,
  grid_18_328_1674,
  grid_18_328_2054,
  grid_18_328_2055,
  grid_18_328_2059,
  grid_18_328_2061,
  grid_18_328_2062,
  grid_18_328_2082,
  grid_18_328_2083,
  grid_18_328_2084,
  grid_18_328_2085,
  grid_18_328_2086,
  grid_18_328_2087]

theorem checked4 : ∀ g ∈ grids4, Reject fun x => rho (chart9 g x) := by
  unfold grids4
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1165,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1537,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1544,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1601,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1608,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1665,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1668,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1672,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1673,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_1676,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2049,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2051,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2053,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2055,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2057,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2058,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2059,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2060,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2061,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2062,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2063,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2081,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2083,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2084,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2085,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2086,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2087,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2088,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2089,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2090,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2091,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2092,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2093,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2094,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_320_2095,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_652,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_708,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_709,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_710,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1058,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1059,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1153,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1155,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1538,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1544,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1545,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1664,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1665,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1666,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1672,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1673,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_1674,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2054,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2055,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2059,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2061,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2062,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2082,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2083,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2084,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2085,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2086,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2087,?_⟩
  simp
end

-- NinePriceData5
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

def grid_18_328_2090 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,26⟩⟩

theorem ok_18_328_2090 : Reject fun x => rho (chart9 grid_18_328_2090 x) :=
  direct grid_18_328_2090
  ⟨[0x3e7ce7fa57aebe7e8c32ffee7fb6cccc7ffecc12f7fedeeef77aeeccbf76cccc6bd66fbe31c8faf6fb76ffeef7f2cccc4cfe22fcf732fccc4c3e22ccfb3200cc,
    0x2030e718458c32028c0203025f84000000200410d5a892c481720200810000004912231c00801020d930212291c00000005800b85100b044080c220090000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[4,256,260]⟩, ⟨1,[9,260,269]⟩, ⟨1,[128,256,384]⟩, ⟨1,[219,364,439]⟩]⟩ 35 (by decide +kernel)

def grid_18_328_2091 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,27⟩⟩

theorem ok_18_328_2091 : Reject fun x => rho (chart9 grid_18_328_2091 x) :=
  direct grid_18_328_2091
  ⟨[0x1c76ef7af7ae3efeae38f76edfb64c4c77deeeb8d77edeeeff5acc669ff6cccc6bfeefb6b3eaf2fefb5e7fe675d0c4c466fc88def5907444663c88eef9908844,
    0x1c76ef3af7ae3efeae38f76edfa64c4c77deeeb8d77edeeeff5acc669f76cccc6bfeefb2b3eaf2fefb5e7fe675c0c4c466fc889af5907444663c88eef9108844,
    0x32aa3295881064ae182322dd8000002318883851001280671808229d108800006e2a22118832822a182326158000802298889ad580304066180826d9100040].map (expand 9),
    [⟨2,[4,256,260]⟩, ⟨2,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_328_2092 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,28⟩⟩

theorem ok_18_328_2092 : Reject fun x => rho (chart9 grid_18_328_2092 x) :=
  direct grid_18_328_2092
  ⟨[0xe70effe77bebe7ebc3ef7ea5fa6cccc67daec3ed7eedeeeef5ecee09f66cccc7ffe6bb635fcf6faef5efbe6f3c6c0c070fe0edcf306f0c0703e0eecff060cc0,
    0xc306f3e75a89e7a2c1ef7e25b868cc067d82c3ed5ecd6eaad1eca609f06c0c86dfa2b3635f4f0d02d1efbe2d382c0c070fa0e1cf304f0c0303e0aa0df0600c0,
    0x100110118010200818232219000000011000328188102288180200110000000098011000003000091801208000000000100a10010030002010022091000000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 52 (by decide +kernel)

def grid_18_328_2093 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,29⟩⟩

theorem ok_18_328_2093 : Reject fun x => rho (chart9 grid_18_328_2093 x) :=
  direct grid_18_328_2093
  ⟨[0x2c7ae77ed7be3efe9e34ff6affa64c4c6fface94f76edeeee77eec4abfe6cccc7fd6eb9eb7defeb2ef767bee71e4c8c85afca4fef1a478485a3ca4cefda48448,
    0x287a4776d79e36fe8e347f6affa24c406fbace94d74ede6ee736e44abba4ccc84b962b9e17defeb2ed767bea71a4c8c84afca4fef18078485a3c208adda48448,
    0x20304112158a10f48e347b4a91000c40413a0e10510496622734204a398404c00394219e11ccb8308d36336a51a0004042d824b2b10030400214200a99200040].map (expand 9),
    [⟨3,[19,108,127]⟩, ⟨3,[128,256,384]⟩]⟩ 62 (by decide +kernel)

def grid_18_328_2094 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,30⟩⟩

theorem ok_18_328_2094 : Reject fun x => rho (chart9 grid_18_328_2094 x) :=
  direct grid_18_328_2094
  ⟨[0x4e3ca77af7fe7ebefc72bf6edfe60c0c6fdeecf2976edeeee75ace2cdfe6cccc7bf6effef1f8faf6eb567fae37c2cccc3cbec2dcf7c23c0c3c7ec2ecfbc2c00c,
    0x4e38277af5fc7ebeec72bf2edfc0040c2fdee8f2956edee6e75a4e2cdfe2cccc2bf64ffcf1f8f8d2eb563f2e37c2cc8c3cbec25cd3c0340c2c7ec2ecbbc2c008,
    0x4a10013835ec5292c852372e1d800000271c60b2112092262552062895420884291041b05180b0508914372e11024804009a021491803000285202283180c000].map (expand 9),
    [⟨3,[19,108,127]⟩, ⟨3,[128,256,384]⟩]⟩ 62 (by decide +kernel)

def grid_18_328_2095 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,31⟩⟩

theorem ok_18_328_2095 : Reject fun x => rho (chart9 grid_18_328_2095 x) :=
  direct grid_18_328_2095
  ⟨[0x6c36affa57fefe3ede78b7ee7fe68c8c67fece58b7eedeeeef7aec86ff66cccc7bde6ff673daf2feeb7effa6b5e0c4c416bc68fef560b484167c68cef9604884,
    0x6c36affa57fefe3ede78b7ee7fe68c8c67fece58b7eedeaeef7aec86ff64c4cc7bde6f7673daf2fe6b7effa6b5e0c48416bc68fef540b484167c68cef9604884,
    0x810011015c892100a7823a219a00004011e0a10958892228b782802b92000000b98091011801012091833a6b1800004061c2832d14030000218200291600080].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 62 (by decide +kernel)

def grid_18_1026_2186 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,2⟩,⟨8,64,74⟩⟩

theorem ok_18_1026_2186 : Reject fun x => rho (chart9 grid_18_1026_2186 x) :=
  direct grid_18_1026_2186
  ⟨[0x135e6f7e757c7e7e135effeefdf4cccc2faeafbeb68cbebeef6effeefec4cccc7ffe03def7fefcfcfd7c11ccfdf4cccc4cfecceec4feccccfe4ceeccfec4cccc,
    0x131a637a3074303813527be0f420080022222ea2a6883e30ae2c73c0f8c000003bba015a77b84c90796801483880008000224c8244224c006240008032000000].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[1,128,129]⟩, ⟨1,[4,32,36]⟩, ⟨1,[8,64,72]⟩, ⟨1,[8,129,137]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,256,272]⟩, ⟨1,[36,72,108]⟩, ⟨1,[64,272,336]⟩, ⟨1,[128,256,384]⟩]⟩ 40 (by decide +kernel)

def grid_18_1026_2191 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,2⟩,⟨8,64,79⟩⟩

theorem ok_18_1026_2191 : Reject fun x => rho (chart9 grid_18_1026_2191 x) :=
  direct grid_18_1026_2191
  ⟨[0x5b166f7e777e3e3e5b16ffeefff68c8c7ffee7f6e4defefebf3eb7a6ac968c8c7dfc4994b5bcfcfcff7e5b86bfb6cccc56e4ceecd6eccccce456ecceecd6cccc,
    0x5b106b7e727a3a3a5b025f6efcd68c087afe67f2a4d832faae1ab7a2a0828000597c491435b830f87f7e5b06bfb28888526042e8126800c8e452a0c2a09280c8,
    0x40004100001012200800084800000008000022b2004800200002200280000000400041003030102009481b002092000012200220002000000040000000008000].map (expand 9),
    [⟨1,[5,9,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[16,32,48]⟩, ⟨1,[16,256,272]⟩, ⟨1,[64,272,336]⟩, ⟨1,[128,256,384]⟩]⟩ 48 (by decide +kernel)

def grid_18_1026_2221 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,2⟩,⟨8,64,93⟩⟩

theorem ok_18_1026_2221 : Reject fun x => rho (chart9 grid_18_1026_2221 x) :=
  direct grid_18_1026_2221
  ⟨[0x7b36ebfa757cfefe7b367b6afdf44c4c6feeafbed6ec3e3eaf2effee9ea44c4c7ffe8558b7befcfcfd7c974abdb4cccc64d6ceece4deccccd664eccedee4cccc,
    0x6002a95a60000a1a78304202d8b448004b86a332148812320f2403ea12a000006192811037129010ac58110a91b00048400282a000520000000020c212a00000].map (expand 9),
    [⟨1,[5,9,12]⟩, ⟨1,[8,64,72]⟩, ⟨1,[32,80,112]⟩, ⟨1,[128,256,384]⟩]⟩ 36 (by decide +kernel)

def grid_18_1032_2083 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,19⟩⟩

theorem ok_18_1032_2083 : Reject fun x => rho (chart9 grid_18_1032_2083 x) :=
  direct grid_18_1032_2083
  ⟨[0x75feefb65776fef23b5efbe67fb08cc46eeaa7fef7ea3efedc7abf6eefd08cc47bfc8bdeb7fcdeb8ff3c55eefff0cc446f18cc66e790ee44e718ee666f90cc44,
    0x516eabb65566bab2135e39e613b088c46eaaa3bed7aa32badc6a3b6eedc088c433ec099e93ec1898fb3c11eefff000446318cc66c790ee40e3186c626f90cc44,
    0x11008222114612021116002610108000402a021a800a229a880020044800000031480000108c0008191c100c3990000020088002000042000018400228108004].map (expand 9),
    [⟨1,[4,32,36]⟩, ⟨1,[32,64,96]⟩, ⟨1,[128,256,384]⟩]⟩ 54 (by decide +kernel)

def grid_18_1032_2091 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,27⟩⟩

theorem ok_18_1032_2091 : Reject fun x => rho (chart9 grid_18_1032_2091 x) :=
  direct grid_18_1032_2091
  ⟨[0x3bfe6bb6f7763ef2755e7fe6dfb04cc41ceaeffea7eafefeae7af76ebfd04cc45ffc65ded7fcdeb8db3cbbee9ff0cc447718ee667790ee44ff18cc66ff90cc44,
    0x33fe29b677763ab2755e19e6d7b0488414eaed9ea66afabaa67af56ebed048c457fc619e57fc98b8d33c99ae9ff088447718ec467710a840f7188c66f790c844,
    0x132a0012214412324118102211100004004868960068b212a20a100e8800400411c8001a410c1090011898021990000411080006410000004118004611100044].map (expand 9),
    [⟨2,[4,32,36]⟩, ⟨2,[12,96,108]⟩, ⟨2,[32,64,96]⟩, ⟨2,[128,256,384]⟩]⟩ 56 (by decide +kernel)

def grid_18_1032_2095 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,31⟩⟩

theorem ok_18_1032_2095 : Reject fun x => rho (chart9 grid_18_1032_2095 x) :=
  direct grid_18_1032_2095
  ⟨[0x7bdeebf657b6fef2357effa67f708cc46cfaaf7ef7da3efede6ab7eeefe08cc47fbc85feb7fcde78fb7c5bcefff0cc846768ce86e760ee84ef68ec866f60cc84,
    0x519eab761496daf2117e7ba65f7088846c1aa37ad59a3a5edc4a336eefc080447bbc017e979c5a783b7c518efef000846768c8068740ea84a76868826f60c884,
    0x110a003410161a32011a308610108004401a017a949a325a900231084c0000043190001e808c10181118100e1a30000401088002050048000168400227400084].map (expand 9),
    [⟨1,[32,64,96]⟩, ⟨1,[128,256,384]⟩]⟩ 54 (by decide +kernel)

def grid_18_1032_2147 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,51⟩⟩

theorem ok_18_1032_2147 : Reject fun x => rho (chart9 grid_18_1032_2147 x) :=
  direct grid_18_1032_2147
  ⟨[0x3bd66bfe5776fef275767fae7fb08cc41cfeef7af7ea3efeae6ef7eaefd08cc45fbe65fcb7fcdeb8db7ebbccfff0cc447766ee88e790ee44ff66cc886f90cc44,
    0x3ad66bfe5776fef275767fae7fb084c41cfeeb7af7ea3afeac6ef7eaefd08cc45ebe25fcb5fcdeb8db7eb3ccfff0cc047766ea88e590ee44ff66cc886f90c044,
    0x1086013a112610120004112a18b00004000aa022814a001a000ab12ae140000410182118808c1018003a33888190000050022008008022004842000000908004].map (expand 9),
    [⟨2,[48,64,112]⟩, ⟨2,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_1032_2153 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,57⟩⟩

theorem ok_18_1032_2153 : Reject fun x => rho (chart9 grid_18_1032_2153 x) :=
  direct grid_18_1032_2153
  ⟨[0x39de6bb677b2fefe777e7fe65f748cc82efaeffee7ee3ef29c6af76effd48cc87ffe47fc97f8de74fb3e99ccdff4cc88672acc44f754ee88ef2aee447f54cc88,
    0x39de6b3673b2fcfe777e7f265f148c882eeaebfee7ea3cf2886ab36edbd484887dfe07fc81e8de74d93e99cc9fd48488610a4804f550ee88ed2a6a445a548c88,
    0x8202221001010000e2222101000080042a2a680a810100000a02201040000101603b0808810301012918010100000000a000000002000400a220410140008].map (expand 9),
    [⟨2,[19,384,403]⟩, ⟨2,[48,64,112]⟩, ⟨2,[128,256,384]⟩]⟩ 53 (by decide +kernel)

def grid_18_1032_2155 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,59⟩⟩

theorem ok_18_1032_2155 : Reject fun x => rho (chart9 grid_18_1032_2155 x) :=
  direct grid_18_1032_2155
  ⟨[0x75d6effef7763ef23b76fbaedfb04cc46efea77aa7eafefedc6ebfeabfd04cc47bbe8bfcd7fcdeb8ff7e55cc9ff0cc446f66cc887790ee44e766ee88ff90cc44,
    0x10d6e33ef77610921076f3aadbb00044688ea772a66a5c9a884e33aaa7c04844599e837855fc9a38d93e11c492f04804600680886480a64080466688fe904044,
    0x20000000000000000000000000000020000000000000000000].map (expand 9),
    [⟨3,[48,64,112]⟩, ⟨2,[128,256,384]⟩]⟩ 43 (by decide +kernel)

def grid_18_1032_2211 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,83⟩⟩

theorem ok_18_1032_2211 : Reject fun x => rho (chart9 grid_18_1032_2211 x) :=
  direct grid_18_1032_2211
  ⟨[0x3bd66bfef7b03efe3b5efbe67fb08cc41cfeef7aa7dcfef2dc7abf6eefd08cc45fbe65fcd7fade74ff3c55eefff0cc447766ee887766ee88e718ee666f90cc44,
    0x33962bfa33903afe3b5ea3a23bb0808414deab32a4ccba32d87a916eef50804457be615c57ba5254f93c51eeddf084444646ea087626aa88e118e22267108044,
    0x1080212a00801022190a0002219000000048282200888832881200028c108000108a0000508a0000101801084110000004022008400000000000000020000000].map (expand 9),
    [⟨2,[4,32,36]⟩, ⟨2,[32,80,112]⟩, ⟨2,[128,256,384]⟩]⟩ 50 (by decide +kernel)

def grid_18_1032_2213 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,85⟩⟩

theorem ok_18_1032_2213 : Reject fun x => rho (chart9 grid_18_1032_2213 x) :=
  direct grid_18_1032_2213
  ⟨[0x27de6fb6d7b43eb23736ffce1fb48cc828eae77eb7e8fe7aec6eb36adfa48cc87bbe495cf7fede78d93c79cadfb488486b5a4ea46752ee84ff24ce4a7fa4cc48,
    0x22ce27b6578026123736d6ca13b4844008eaa176b5e89e7ae44cb00ad524804878ae0154f3e49a78c13c798a51348848485a4ea445102e00a7044a021b848840].map (expand 9),
    [⟨3,[19,384,403]⟩, ⟨2,[32,80,112]⟩, ⟨1,[128,256,384]⟩]⟩ 41 (by decide +kernel)

def grid_18_1032_2215 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,87⟩⟩

theorem ok_18_1032_2215 : Reject fun x => rho (chart9 grid_18_1032_2215 x) :=
  direct grid_18_1032_2215
  ⟨[0x7bf6ebbe5370fefe7b7e7ba6df7048c46ceeaffaf7ec3ef2ac6affeebfe04cc47ffe85dcb7fadeb4df7cb5ce9ff0cc846716ce68e796ee48f768c686ff60cc84,
    0x7af66bbe13705abe7b7a53a6db7048c464ceabbaf7ec3ab22c6a75cebfe044c435de859cb7dadab49d7cb5ce9ff004846016ca28c592ee08f348c686ff404484,
    0x40222b22106058122038100218204000400c0330048820122022000ca820008400068000144818200110110a8110000000108208840022008000000009000404].map (expand 9),
    [⟨3,[32,80,112]⟩, ⟨3,[128,256,384]⟩]⟩ 54 (by decide +kernel)

def grid_18_1032_2400 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,176⟩⟩

theorem ok_18_1032_2400 : Reject fun x => rho (chart9 grid_18_1032_2400 x) :=
  direct grid_18_1032_2400
  ⟨[0x33deebf6d7f67efa7d7effa6ff300ccc7efaaf7eb7cc7efacc6ab7eeaff6ccc05fbeedfcb7fcde30db7e33ccfff0cccc7700cceee7f6ee00ff00eeee6ff6cc00,
    0x33de0376c0f67efa793c5ba69b300c0c7efaab32974c7edac86ab56eab56c4c059ae697c97bcda30137e33ccfef0c8cc5500c06ec3d6ae00fb00eeea6fd6cc00,
    0x10080032000618103100030203000000400a011080007ec80808210600000400008c0054019450000124110c0810000400000044000004000100400202408400].map (expand 9),
    [⟨1,[1,4,5]⟩, ⟨1,[48,64,112]⟩, ⟨1,[108,403,511]⟩, ⟨1,[128,256,384]⟩]⟩ 52 (by decide +kernel)

def grid_18_1032_2401 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,177⟩⟩

theorem ok_18_1032_2401 : Reject fun x => rho (chart9 grid_18_1032_2401 x) :=
  direct grid_18_1032_2401
  ⟨[0x39f66bfe7774fef277567fae5fb28cc45cfaa7feb7eefef2ee6abf6eafd44cc87fbc47de97fedeb8fb7c99eedff2cc447f2aee446754ee88f72acc44ef54cc88,
    0x18a603be2354b0b25516332e1b10008048a803aea1ece830e868312ea30008001c8801d681d4d890d11891e69312c000302a024420442a00600a0004c0500008].map (expand 9),
    [⟨1,[48,64,112]⟩, ⟨1,[128,256,384]⟩]⟩ 40 (by decide +kernel)

def grid_18_1032_2402 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,178⟩⟩

theorem ok_18_1032_2402 : Reject fun x => rho (chart9 grid_18_1032_2402 x) :=
  direct grid_18_1032_2402
  ⟨[0x7fd66fbe5732bef631767bee7ff4ccc03afee7faf7c8bef68c6eff6aeff20ccc5bfe21fcf7f8defcdf3effccbff4cc007f4ccc226732eeccf74cee22ef32cccc,
    0x7bd66bbe5512b2b6317673ee7ff04cc032dee7faf7c8b6b6886e7f4aeff200cc13de20fcf7f89adc9b3effccbdf4cc007e48c82267224eccf74c4a02ac32cccc,
    0x388441b8451032b2007633aa09b00c00104c85aac7c8123208626308a6000080108c20f4c5f8125c193ea980803040001c08c02226000004a70c0002ac00cc08].map (expand 9),
    [⟨3,[1,4,5]⟩, ⟨3,[48,64,112]⟩, ⟨3,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_1032_2468 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,212⟩⟩

theorem ok_18_1032_2468 : Reject fun x => rho (chart9 grid_18_1032_2468 x) :=
  direct grid_18_1032_2468
  ⟨[0x73fe6bb6d7f07ef67336fbae5ff0cccc0eeaeffeb7ca7ef6ce6ebfeaffc60cc07ffe0d5cb7fade3cdf7c3dce9ff0cc0c6770ec0ee7f0ee0cf70eece0ff06ccc0,
    0x53ee6bb6d7f07a367336bbaa5bf0ccc80eea6ff6b6ca7e76ce6ebfcaffc20cc03ffe0d1cb7f8de3cdf3c3dca9f508c086570ec0ee5e0ee04f30eece0ff02ccc0,
    0x42ec633602e05234521610aa511000c000ca2b36a0c21a100066308a1cc0008001fc011c05f8523cd01c31ca9c1000086000200680c02204c00ca0208500c000].map (expand 9),
    [⟨3,[32,80,112]⟩, ⟨3,[128,256,384]⟩]⟩ 59 (by decide +kernel)

def grid_18_1032_2469 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,213⟩⟩

theorem ok_18_1032_2469 : Reject fun x => rho (chart9 grid_18_1032_2469 x) :=
  direct grid_18_1032_2469
  ⟨[0x79d6ebbe7772fefe795e7ba6ff724cc42ceae77eb7e8fefeec6eb76affe48cc85ffca7be97f8deb4ff7e97ecbff2cc846f5acea46752ee84ff24ce4a7fa4cc48,
    0x79d2e1be7772fabe785e7b86bc724cc028eae33eb7e8fe36e86e336afde08cc85ffca7be97f8dab4713e97ecbff04c844f5ac6244750ae04ff24ce4a1b84cc08,
    0x11d201b6555212be4816518688300040004ae13e9788a816a04e122a796008881110801090d81210213695cc99e000840a5a4204455000000804424218800408].map (expand 9),
    [⟨3,[12,129,141]⟩, ⟨3,[32,80,112]⟩, ⟨3,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_1032_2470 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,214⟩⟩

theorem ok_18_1032_2470 : Reject fun x => rho (chart9 grid_18_1032_2470 x) :=
  direct grid_18_1032_2470
  ⟨[0x3ff6effe5734befa3f7e7fe6df340cc04eeea77af7cebefa8e6af76ebfc2cccc7bbec1dcf7fedef0db3cf1cedff4ccc06f3cecc26734eec0ff42ec2c7fc2cc0c,
    0x3fb6affa57343ef21f7a31269f300c804e8ea37ad7ccbe728e6a714ebfc2cccc73bec1d8f3fc9af0da3cf18edff0c080293ce8c26514aec0ff02602c7f824c0c,
    0x342372002408520a7200241a100000000ca312400c8002802a004e900200c8003c8190400c12f09010710ed0c00000000ca002400422008800202009000000].map (expand 9),
    [⟨3,[32,80,112]⟩, ⟨3,[128,256,384]⟩]⟩ 56 (by decide +kernel)

def grid_18_1032_2471 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,215⟩⟩

theorem ok_18_1032_2471 : Reject fun x => rho (chart9 grid_18_1032_2471 x) :=
  direct grid_18_1032_2471
  ⟨[0x35de6ff6f7b63ef23556ffee7fb68cc86ceeaffaf7ec3ef2ac6affeebfe04cc45bbc6bfed7fcde78fb3e5becfff6cc486716ce68e796ee48f768c686ff60cc84,
    0x35de6f36e1963e723556f3ae3fb684886c2ea9fa97ec3ef2ac6affeebfe044c45bbc6bfcd2fc9a78fb3e13acfe7648482512ce68c396ee48f7680286ff40c484,
    0x219e0b14219616523116628608a08080400ca9b897281a72a00ad36ca1a04040519c081050101a58512e10841c1008482112424081166c40a0480082e4400480].map (expand 9),
    [⟨3,[12,129,141]⟩, ⟨3,[32,80,112]⟩, ⟨3,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_1032_2727 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,343⟩⟩

theorem ok_18_1032_2727 : Reject fun x => rho (chart9 grid_18_1032_2727 x) :=
  direct grid_18_1032_2727
  ⟨[0x35de6ff6f7b63ef23556ffee7fb68cc81efae77ea7dafefede7eb76aefd68cc87ffe85dcb7fadeb4df7cb5ce9ff0cc846716ce68e796ee48f768ce86ff60cc84,
    0x31ce2f3665961ab0311439ee7bb60880085ae37aa19afa7ad67a332a4c1488887dee0154b0b85ab4597c31ce1bb008846006c268c496e800d36880066b00c884,
    0x40120008012201000200808100080000a0268800000008048000a48000000104c011400801830112010040810008000000000800040000220000240000000].map (expand 9),
    [⟨2,[32,80,112]⟩, ⟨2,[64,272,336]⟩, ⟨1,[80,256,336]⟩, ⟨2,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_1059_2123 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,19⟩,⟨8,64,43⟩⟩

theorem ok_18_1059_2123 : Reject fun x => rho (chart9 grid_18_1059_2123 x) :=
  direct grid_18_1059_2123
  ⟨[0x7f76effe7538b6b6575efbea3b76c4c47aea2f3ef7dcfefeea7abfaecde6c4c47dfc8bdef3fa56debd3cdd88fff6cc44779044ee81eeee66ff1866cc0966cc44,
    0x7f76effe7538b6b6575efbaa3b76c4c47aea2b3ef7ccfefeea7abbaacde6c4c47dfc8b9ef3fa56debd3c9988fff6cc44769044ee81eeee66ff1866cc0966cc44,
    0x56502aaa1110a2321210bbaa0132040468480a2a81c8a292aa082baa88e6c0003c880888b1f80014b818190889f2440010000006018842229818228009204040].map (expand 9),
    [⟨2,[8,64,72]⟩, ⟨2,[128,256,384]⟩]⟩ 62 (by decide +kernel)

def grid_18_1064_2115 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,35⟩⟩

theorem ok_18_1064_2115 : Reject fun x => rho (chart9 grid_18_1064_2115 x) :=
  direct grid_18_1064_2115
  ⟨[0x57766bfeb35efef2f7387fae75768cc41faeef78d0be3efeef1cf7eaeae68cc41fde65fcf5bedeb8ff5abbccf9f68c4418f6ee8866aeee44187ecc886666cc44,
    0x55766bf8b35ebef2d7387fae65748c441fae6f78d09e3ef2ef1cf7aaeae68c441fde25f8f5bedeb0ff5ab3cce9f68c4418f66a8866aeee00187ec88866668c44,
    0x150661b8910e1e12c71833aa617488401b0c6370d09a1230cf1033a2c86608001908217801869e309b103388812288001896228000aa26001858808062628800].map (expand 9),
    [⟨3,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_1064_2117 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,37⟩⟩

theorem ok_18_1064_2117 : Reject fun x => rho (chart9 grid_18_1064_2117 x) :=
  direct grid_18_1064_2117
  ⟨[0x7f7a6ff6b77efefedf347ba671568cc86b9ee77ee4ee3ef2fb2cffeedef68cc83ffa49dcf19edeb4ff7e97ecfdd6cc4824eecea452feee482466eca45276cc48,
    0xf5a6bb6b11abe3adf3473a0715684486b9aa336a08e3e32fb08f3acd4d684482fda4990b19e9a30ff7c93a4f1d60c0804ca4aa4109eae082462e0a452568848].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 46 (by decide +kernel)

def grid_18_1064_2121 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,41⟩⟩

theorem ok_18_1064_2121 : Reject fun x => rho (chart9 grid_18_1064_2121 x) :=
  direct grid_18_1064_2121
  ⟨[0x773a6bb6b1defefed7747fe677f68cc86feeeffee2be3ef2ff5cf76ed8a68cc83dda47fcf7fede74fd5e99ccfbb6cc882afecc44546eee882a76ee4454e6cc88,
    0x673a6bb6b1defefad75477e677f68c886feaeffee0be3eb2ff5cf76ed0a68c882dda47fcf5fede70fd5e91c8fbb68c882afacc44546eee882a52e64454e68c88,
    0x5082332910a8c00d110332651a608882908233640161a1091103364508008000d080330d12e92300150910041a6880028da0000102eaa002010a20450a68808].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_1064_2123 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,43⟩⟩

theorem ok_18_1064_2123 : Reject fun x => rho (chart9 grid_18_1064_2123 x) :=
  direct grid_18_1064_2123
  ⟨[0x7f76effe755e3ef2df38fbaeb3764cc46baea77ae6fefefefb1cbfeadce64cc47dde8bfcf3bedeb8bd5a55ccfff6cc4466f6cc8890eeee44667eee889066cc44,
    0x7f76effe715e3e90dd38fbaab1764cc06b8ea33ae0fefef6fb1cb3aadce64cc47dde8bf833aedeb0bd5a55ccf7f64c4466f6888890eeee40667ee68890664c44,
    0x104a33201040400090833aa8102040021000132009812105118332a908040000180033831aa12300908110091e4000000108088100a26000010220890000000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 58 (by decide +kernel)

def grid_18_1064_2213 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,85⟩⟩

theorem ok_18_1064_2213 : Reject fun x => rho (chart9 grid_18_1064_2213 x) :=
  direct grid_18_1064_2213
  ⟨[0x57346ff6b77e3ef2df34ffeeb7f68cc87fece77ee4eefefefb2cb76ae8a68cc87dde49dcf19ede78ff7e79cefbb6cc485af6cea452feee842466ce4aa4e6cc48,
    0x53346ff6b57e3ef2df34ffcab7f68c485bece77ee4eebefafb2cb74ae8a6844859d649dcf19ede78ff7e79cafbb688485af6cea450feee802466ce4aa4e68c48,
    0x11142332211a0210cf34a108a0b2840051842332000c1690d120330aa084844841940190211a12304d14390a21960008509442a0109a2a000000820aa0828408].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_1064_2215 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,87⟩⟩

theorem ok_18_1064_2215 : Reject fun x => rho (chart9 grid_18_1064_2215 x) :=
  direct grid_18_1064_2215
  ⟨[0x5f78ebbe73fefefed7787ba673764cc47bacaffae0ae3ef2ff6cffeeece64cc43dda85dcf5dedeb4bf7ab5cefff6cc8416fece68967eee48686ece866066cc84,
    0x5f78ebbe73fefeb6d7687ba673764cc45bacaffae08e3ef2f76cffa6ece64c843dda85dcf5dedeb0bf78b5cefd76cc8416fcce68967eee40286cce8660644c84,
    0xa4821320090da101328318441300880118c233a00021610b1083b826004080001180110801e1e10b1083102e112008012d88020101a82000820028000240800].map (expand 9),
    [⟨3,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_1064_2221 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,93⟩⟩

theorem ok_18_1064_2221 : Reject fun x => rho (chart9 grid_18_1064_2221 x) :=
  direct grid_18_1064_2221
  ⟨[0x7f34ebf6717efef2f7347bee71f64cc86becaf7ed2ee3efeef2cff6adea64cc83fdea7dcf79ede78bd7e97cefdb6cc4824f6eca4a4feee845a66ec4a52e6cc48,
    0x7f34abf6713efef2f7347bea71f64c486becaf7cd0ae3efaef2cff6ad6a64c483fdea7dcf59e9e78bd5e97caf5b64c4824f6aca4a4beee805a66ec0a52e64c48,
    0x2914a190011a9a10e304334a51b6480821cc8130108e1210e900134ad0840008231ca310019286108910034ac192004800f4a020809e02005a00200210820800].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_1064_2222 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,94⟩⟩

theorem ok_18_1064_2222 : Reject fun x => rho (chart9 grid_18_1064_2222 x) :=
  direct grid_18_1064_2222
  ⟨[0x5f72cfb2335e3ef0d7723f2e33d60ccc6f8ecf72708e3ef0eb4e3f2cf0c60c4c41fac1f081fede38ff1ac12cf3d6cc0c42f6c2c2c2feee003c26c22c30e68c0c,
    0x4f50c3b0300c3cf0c412372830c0080c4588873030063cf0e90e3f2cf0c6000801fac13000f40810fd00c12cb0d00c0802f0c28080f884001c00820c30c40c00].map (expand 9),
    [⟨3,[1,128,129]⟩, ⟨1,[128,256,384]⟩]⟩ 35 (by decide +kernel)

def grid_18_1064_2625 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,289⟩⟩

theorem ok_18_1064_2625 : Reject fun x => rho (chart9 grid_18_1064_2625 x) :=
  direct grid_18_1064_2625
  ⟨[0x77746bfeb17efef2d73a7fae77568cc46f9ceb7ae2ee3efedf2ef7ead8f68cc47fdaa97ce1fe5e749f5e77ccfdb6cc8854feee44a26e6e885476cc44a2e6cc88,
    0x57742bfca17cfef2d53a7fae73568c846f98eb38a2ee3efedf2ef7ead8f68c847fdaa97ca1fe5e709f1e77ccf9968c8854feea44a26e2e885436cc00a2e68c88,
    0x47102978a17c1e12950a73aa114688804798231000e612505d087322901680003f98a97881a21a709908330891160880149a2a00a02a2a081416400080e60080].map (expand 9),
    [⟨3,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_1064_2633 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,297⟩⟩

theorem ok_18_1064_2633 : Reject fun x => rho (chart9 grid_18_1064_2633 x) :=
  direct grid_18_1064_2633
  ⟨[0x5f54e77e557e2e90ef3afbae91464c803998277a546e7efee90eb3eae6f64c803dd80778f57ede70ed4e91c8f3b6cc882afcc4445466ae882a76ea441046cc88,
    0x1254873c01322e80c30ab3a41106048039980178546016f0a108b18ae0f640801998077841221630e10a9188f18648002ad4c40410262a882012a2041046c880].map (expand 9),
    [⟨3,[91,384,475]⟩, ⟨1,[128,256,384]⟩]⟩ 35 (by decide +kernel)

def grid_18_1064_2635 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,299⟩⟩

theorem ok_18_1064_2635 : Reject fun x => rho (chart9 grid_18_1064_2635 x) :=
  direct grid_18_1064_2635
  ⟨[0x57386bb6b3fefefef7767fe675d68cc87fdceffed0ae3ef2ef6ef76eeab68cc87dde8bfcf3bedeb8bd5a55ccfff6cc4466f6cc8890eeee44667eee889066cc44,
    0x57386bb691fcfefef7767fe675d68cc87fdccbbe90ae3e72e74ef76ee8b68cc87d5c8bfc93bedeb8bd5a55ccfbf68c4466f68c8890aeee44667eee889066cc44,
    0x5318033211a83810a5023302110008085410013a80a8301005407102e88208000410033801aa1a30014851007186000026d00000900c6a00204a220010008040].map (expand 9),
    [⟨3,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_18_1064_2693 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,325⟩⟩

theorem ok_18_1064_2693 : Reject fun x => rho (chart9 grid_18_1064_2693 x) :=
  direct grid_18_1064_2693
  ⟨[0x1734ebb6b57afe96df346b8697f64cc037ecabfaa46e1e72f90cfbcee8864c4037fa0998a57e9e78bd5879cee5d6cc48046ccaa4a46aee84527cca0a1036cc48,
    0x32463b625224e90d2042b809016480037ec29ba20481612d10873c8e086004035e80198246a96309158710ac5964040044c42a4202aaa805234020210164440].map (expand 9),
    [⟨3,[91,384,475]⟩, ⟨1,[128,256,384]⟩]⟩ 35 (by decide +kernel)

def grid_18_1064_2695 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,327⟩⟩

theorem ok_18_1064_2695 : Reject fun x => rho (chart9 grid_18_1064_2695 x) :=
  direct grid_18_1064_2695
  ⟨[0x5f786ff673fe3ef2d778ffee73768cc87bace77ee0aefefeff6cb76aece68cc87ffe85dcf3bedeb4fd5eb5cef996cc8468e6ce6860eeee481676ce8696f6cc84,
    0x5b782f7673be1ef2d778bfee73768c887b2ca77ae0aebefad76cb76aecc68cc87bfe855ce3bedeb4fd5ab5cee9968c8468e6ce6860aeee081470ce0696f6c880,
    0x9002372611800101108210a0110000059202332008c1010110815008884000069100110619c123001103102699280800800066000862a001010020210100800].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 58 (by decide +kernel)

def grid_18_1064_2883 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,419⟩⟩

theorem ok_18_1064_2883 : Reject fun x => rho (chart9 grid_18_1064_2883 x) :=
  direct grid_18_1064_2883
  ⟨[0x57766bfeb35efef0f7387fae75768cc46bdca7fee2aefef2fb6cbf6edcb64cc87dfa8bdef3dede74bd7c55eefd96cc8818f6ee8862eeee40187ecc886666cc44,
    0x57766bfeb35efe70f7383fae75768cc06bdca3fee2aefe70fb6c3f2ed4b64cc07dfa8bdab3dede70bd3c55aaf1968c8018f2e68862eeee40187e4c886666c840,
    0x1144039a810cfa308128372a45548c0003580338208a9230990c3322d412044011ea831a338e9a30391c1522c196800018f22288628aaa00183c048864020840].map (expand 9),
    [⟨3,[128,256,384]⟩]⟩ 63 (by decide +kernel)

def grid_18_1064_2948 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,452⟩⟩

theorem ok_18_1064_2948 : Reject fun x => rho (chart9 grid_18_1064_2948 x) :=
  direct grid_18_1064_2948
  ⟨[0x5770effef37ebefadf707fe6f3f60cc07fcea77ac6eebefafb0ef76ecaa6cccc7ffe0ddcf3bede3cfd5e3dcef996cc0c0ee6ec0e06eeee0c7076ece0f0f6ccc0,
    0x770affae37ebefadf703fc2f3b60cc03fcea77ac2eebebad90e776acaa6ccc87ff60d9c73be9a3cfd5e3dcef9964c0c0ee4ec0e02eeee0870566ce0f0b6ccc0,
    0x33023320138023001100100c130040011002332020c1010910c1140c084008001900118013c1238d8183542c0900000008020020008aa001010202010960000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 58 (by decide +kernel)

def grid_18_1064_2950 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,454⟩⟩

theorem ok_18_1064_2950 : Reject fun x => rho (chart9 grid_18_1064_2950 x) :=
  direct grid_18_1064_2950
  ⟨[0x5f3c6bb637fe7ef6d73cfbae3776cccc7b8eeffec2ae7ef6ff4ebfeacee60cc03ffac1dcf7fedef0bd5af1cefdd6ccc042eeecc2c26eeec03c7eec2c3476cc0c,
    0x5f3c6bb617be7ef2d73cfbae3576ccc07b8eeff2c0ae7ef6fd4ebfeac4e60cc03ffac1d4f77e5ef0bd5af1cefcd6ccc042ece8c2c26eeec03c5eec2c3476cc0c,
    0xb0c433203b010b001183108143008801308a3f2800a3ab0b508310080420c000d088110811a12b02000b10034520800028c4082002828001810200010700000].map (expand 9),
    [⟨3,[128,256,384]⟩]⟩ 60 (by decide +kernel)

def grid_292_568_1158 : Grid := ⟨⟨1,16,36⟩,⟨2,32,56⟩,⟨4,64,134⟩,⟨8,128,256⟩⟩

theorem ok_292_568_1158 : Reject fun x => rho (chart9 grid_292_568_1158 x) :=
  direct grid_292_568_1158
  ⟨[0x30febf2c1ffe49dc333afbcecdb67af2f77ea5bedede7bccdef6edfaccfc00005ece8fb6c17aeff2f74e83b6f17a7af2b3203f8ecc96ffc0fc203f283cfc0000].map (expand 9),
    []⟩ 24 (by decide +kernel)

def grid_292_568_1173 : Grid := ⟨⟨1,16,36⟩,⟨2,32,56⟩,⟨4,64,149⟩,⟨8,128,256⟩⟩

theorem ok_292_568_1173 : Reject fun x => rho (chart9 grid_292_568_1173 x) :=
  direct grid_292_568_1173
  ⟨[0x357ebd0e8ef66ffab2faf9ac5cbe7ed0f67ea7becfde7aeed7f6affaddfc00005f4eaff6d8faead4f64ea3f6e8fa7ad4fa285fac551effc0f5245f0aa5740000].map (expand 9),
    []⟩ 26 (by decide +kernel)

def grid_292_568_1186 : Grid := ⟨⟨1,16,36⟩,⟨2,32,56⟩,⟨4,64,162⟩,⟨8,128,256⟩⟩

theorem ok_292_568_1186 : Reject fun x => rho (chart9 grid_292_568_1186 x) :=
  direct grid_292_568_1186
  ⟨[0x33fabd2ecfbeebfcb47ef9cc1df6fad2f67eafbeeede7beed7f6e7fafcfc00005fcc87bed1fa6fd2f6cc8bbee1fafad2fc2e3f843c56ffc0f3223f22cc3c0000,
    0x33fabd2ecdba6bd4b47ef9cc1df6fad2f43e2fbeec5e7bced676e7fafcfc00005fcc87bed1fa6fd2f64c8b9ee1fafad2f42e3f843c567fc0f3223f22cc3c0000,
    0x11403820081042c0102a918c0cb4c84050040d3c6c5c0300c66004281438000017c8053c40300b00d64c031e40784a42400039000c1442c073021f008c3c0000].map (expand 9),
    []⟩ 62 (by decide +kernel)

def grid_292_568_1218 : Grid := ⟨⟨1,16,36⟩,⟨2,32,56⟩,⟨4,64,194⟩,⟨8,128,256⟩⟩

theorem ok_292_568_1218 : Reject fun x => rho (chart9 grid_292_568_1218 x) :=
  direct grid_292_568_1218
  ⟨[0x33fabd2e1ef66fd2f3faeb2e1df6fad2f67eafbeddde7beebef6bdfafcfc00005fcc87becc7eebf4d72e33f6e1fafad2fc2e3f84c39affc0fc44cf88cc3c0000,
    0x33fabd2e1cf60fd0f26aeb2e1df66ad2f03e2f3eddde33c4b676bdfafcfc0000574c87becc7e6bf4d30e33f6c1fafad0f42e3f84c39a7fc0fc04cf88cc3c0000].map (expand 9),
    []⟩ 49 (by decide +kernel)

def grid_292_568_1221 : Grid := ⟨⟨1,16,36⟩,⟨2,32,56⟩,⟨4,64,197⟩,⟨8,128,256⟩⟩

theorem ok_292_568_1221 : Reject fun x => rho (chart9 grid_292_568_1221 x) :=
  direct grid_292_568_1221
  ⟨[0x357eafac8ef6ebd4f57ef9ac8df67ed4f67ebdbecfde7beebef6affaeefc00005f4e17bed8fa6ffad7aca3f6f57e7ed4fa28af06551effc0fa425f0a5ab80000,
    0x357eafa88ef6ebd4f57ef9ac85f47ed4f47eadaacfde7beebaf6affaeafc00005f4e07aed0fa6ffa55a4a3f6f55e7ed4fa28af06551effc0fa425e0a5ab80000,
    0x105ea9a8087240003448a0a4048060d4904aa1a00856000010628d2aca580000530c0524403a21800000a1a4401270c0d2088706511e21c0fa42060a40b80000].map (expand 9),
    []⟩ 62 (by decide +kernel)

def grid_292_579_1078 : Grid := ⟨⟨1,16,36⟩,⟨2,32,67⟩,⟨4,64,54⟩,⟨8,128,256⟩⟩

theorem ok_292_579_1078 : Reject fun x => rho (chart9 grid_292_579_1078 x) :=
  direct grid_292_579_1078
  ⟨[0x75f2376e1fbccb7ae5dc9bd6e9aefefef97ee7be7dde5feecff6b7fabbfc00003bbc8fd6d97a6ddc576ee3aeb5f2fefeb7305f06bb18f9487d44cf82e7a00000,
    0x303006061818484844448282a0a00000303006061818484844448282a0a00000303006061818484844448282a0a00000303006061818484844448282a0a00000].map (expand 9),
    [⟨1,[8,128,136]⟩, ⟨1,[8,256,264]⟩, ⟨1,[8,384,392]⟩, ⟨1,[128,256,384]⟩, ⟨1,[128,264,392]⟩, ⟨1,[136,256,392]⟩, ⟨1,[136,264,384]⟩]⟩ 31 (by decide +kernel)

def grid_292_579_1080 : Grid := ⟨⟨1,16,36⟩,⟨2,32,67⟩,⟨4,64,56⟩,⟨8,128,256⟩⟩

theorem ok_292_579_1080 : Reject fun x => rho (chart9 grid_292_579_1080 x) :=
  direct grid_292_579_1080
  ⟨[0x76feb56edf94495ea7f89bfe68aefef2fa7ea5beffde5fee0ff6f5fafafc00007a948ffed95eeff8576e61aef4fefef2f6149f2ef914f948ff600faa66ac0000,
    0x72de850edf10095ea7f01bfe60aefad0fa5e85aeff125fee07f695faf2fc00007a940fbed916aff0146601aef0fefad0f2148f0ef900f940b7600faa60ac0000,
    0x20000000180008000440008020000000200000020000084004400000208000002000000008000840044000020000000030000400000008000440000000000000].map (expand 9),
    [⟨1,[128,256,384]⟩]⟩ 48 (by decide +kernel)

def grid_292_579_1112 : Grid := ⟨⟨1,16,36⟩,⟨2,32,67⟩,⟨4,64,88⟩,⟨8,128,256⟩⟩

theorem ok_292_579_1112 : Reject fun x => rho (chart9 grid_292_579_1112 x) :=
  direct grid_292_579_1112
  ⟨[0x76feb56e1ffeeff8f15eab9468aefef2fa7ea5be55de5feefff6affafafc00007a948ffed5f8495e67aefb6ef4fefef2f6149f2e9fd8f9486906ff0066ac0000,
    0x76fe956e1ffeeff8f156ab9468aefef2fa7e85be15de5feefff6affafafc00007a948ffe95f8495e67a6fb6ef4fefef2f6149f2e9fd8f9486906ff0066ac0000,
    0x12b6802205d00dd0f106ab0040ae0250f21485ae15da0f4afff48f50f0a800007210052e10d0094a6506ab0250be90a0f2148f2e1fd0d9482106bf0040ac0000].map (expand 9),
    [⟨2,[128,256,384]⟩]⟩ 68 (by decide +kernel)

def grid_292_584_1174 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,150⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1174 : Reject fun x => rho (chart9 grid_292_584_1174 x) :=
  direct grid_292_584_1174
  ⟨[0x6df2bf2cceb6ecfef4fe83b6fd2c7af2ff7ea1beeddedeeeb7f6edfa33fc00003bfe8fb6dcfec27ad62cfbcefddc7af2cf143f8e335af06af3423f28ffc00000,
    0x65f23f0cceb6ecfed47e02b67d243af2ef6ea1be6d5eccee97b6edf233dc00003bfa8f36dcfe407ad628f2cecd9c3af2cf00378e335ae06ad3423f20bbc00000,
    0x10190400000444c4280294080010100c00209440088c0c11004c50308000000000051040000008460042c4080418000c003180004880001202100030800000].map (expand 9),
    []⟩ 53 (by decide +kernel)

def grid_292_584_1187 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,163⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1187 : Reject fun x => rho (chart9 grid_292_584_1187 x) :=
  direct grid_292_584_1187
  ⟨[0x7ff8bf8c4fb6e6feb6fe23b6798c7af8ed7ea5beccdedeeefff6edfab7fc00006bb62fb6d97ac87ad66efb6efdf87af89f569f2e96def06af9009f88ff440000,
    0x7fb8bf8c4fb6c6fea6fe23b6798c6af8ed3ea5beccdedeeeff76edfab7fc00006bb62fb6d97a887ad66efb6ef9f87af89f569f2e96def068f9009f88ff440000,
    0x680037804396061e02060036298060e0053a841484c6d66cf94048d005040000609021940852086a8242524269a860b0050296041602d060f000960007000000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_1197 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,173⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1197 : Reject fun x => rho (chart9 grid_292_584_1197 x) :=
  direct grid_292_584_1197
  ⟨[0x7dd4bdac8ebee4faf5faa3bef9acfad46f7ee7becfdedeeebef6affa77fc00002bbeafbed87eca7ed74ef94ebdd4fad45f725f0655d2f06afa245fa0ff480000,
    0x7dd4bdac8ebee4faf5faa3bef9a4bad4677ec7bacfdede6ebef6affa77fc00002bbca7bed87eca7ed74ef94ebdd4fad45f725f0655d2f06afa245fa0df480000,
    0x29802580022aa42a2082200ab9a428d40630c628074ad20aaa200ad02078000029942180581e40424102d00ea194285444405700515070421a2019a096000000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_1199 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,175⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1199 : Reject fun x => rho (chart9 grid_292_584_1199 x) :=
  direct grid_292_584_1199
  ⟨[0x7dd8bd6c4ef6e87eb17e2bf67d6c7ed8eb7eafbecfdedeeef6f6e7fabbfc00006ff627f6d4fac6fad78ef98ef5d87ed89f369f8e991ef06af6609f28ff840000,
    0x7dd8bd644ef6e87eb17e2bf67d6c7cd86b7eafbecf9edeeef6f6e7fabbfc00006df627f6d4fac6fad78ef98ef5d07ed89f269b8e991ef06af6609f28ef840000,
    0x681039004272603e013e29b26d406c1008260a040f1692c2d200862210f40000601023641092022a900e5082719060900a0283001908f0205620970802840000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_1219 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,195⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1219 : Reject fun x => rho (chart9 grid_292_584_1219 x) :=
  direct grid_292_584_1219
  ⟨[0x7ff8bf8c9efec87af17a9bfe798c7af8ed7ea5beffdedeee96f6b7fab7fc00006bb62fb6c4fee6fef78ce98cfdf87af89f569f2e6912f06af6666f22ff440000,
    0x7ff8bb8c9efec07af17a9bfe798c7af8ed7e859eff5edeee96f6b7fab7fc00006bb62fb6c4fee6fef78c688cf9f87af89f569f2e6912f06af6626f22ff440000,
    0xe00398480d4007a905a10d669804828042401964b12964e96221670112400002890239400c6446ec604408469804aa80c00960469004040962263000d040000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_1225 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,201⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1225 : Reject fun x => rho (chart9 grid_292_584_1225 x) :=
  direct grid_292_584_1225
  ⟨[0x6df4ad4c8fb6eafef2feabb6794c7af4ff7eb7beccdedeeeb7f6a5fab7f400005bfe1ffed57ac47ad64cfb4cfdf47af4af12afa65adef06af5225faaff880000,
    0x4ca4ad4c8fb6cafef2feabb6694c58f4ef76b798ccdedeeeb7b2a5fab7e0000059fc03fed55ac47ad608db0cf1f478f4af10a7265acef02ab5225eaabf080000,
    0x80024000200001a001aa200290040000610220000ca500a3402049a208000004804015c0410000802001200414418b420002000100810000500180030000000].map (expand 9),
    []⟩ 53 (by decide +kernel)

def grid_292_584_1257 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,233⟩,⟨8,128,256⟩⟩

theorem ok_292_584_1257 : Reject fun x => rho (chart9 grid_292_584_1257 x) :=
  direct grid_292_584_1257
  ⟨[0x7fdabfae8fb6eafeb57a13fe794c7af4697eedbeccdedeeedef6fffab7fc00002fb6a7b6d57ac47af7aee9aefdf47af45f745f0c5adef06afa44af00ff880000,
    0x77dabfae8fb6eafeb57a13fe794c7af4697eedbeccdedeeedef6fffab7fc00002fb6a7b0d57ac47af78ea9aefdf47af45f745f0c1adef04afa04af00f7880000,
    0x65002780858288e2210210da084812646170458c804ad428dac09252248000000a922100047a007aa500a18a71e450b45a405c00105a104aaa00a10016000000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_2067 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,256⟩,⟨8,128,19⟩⟩

theorem ok_292_584_2067 : Reject fun x => rho (chart9 grid_292_584_2067 x) :=
  direct grid_292_584_2067
  ⟨[0x6bb6b79c49f6c87ad77eabae3dce7edeef38ff2e9fded66efff6bfea7fdc00001ffe2df6d8fae6fef69c9b6efd68faf01f5e2da6e89ad66ef0906d62f7980000,
    0x69b4b79c49f6c870d74ea9ae3dce32d6ef38f72a8d9ed66afef4bbea3fd800001bbe25f6d8fae6f672149b66fc68faf01f562da4e89ad66cf0900d62e6980000,
    0x100070800128020564001083804028042108400090602009004086801000000020400940040c02440008120700000100c122100008892044010006020100000].map (expand 9),
    []⟩ 53 (by decide +kernel)

def grid_292_584_2079 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,256⟩,⟨8,128,31⟩⟩

theorem ok_292_584_2079 : Reject fun x => rho (chart9 grid_292_584_2079 x) :=
  direct grid_292_584_2079
  ⟨[0x6ff6bf2c4f76c6fad7eeabfe3dfe7edeeb78f79e9d5ed8eeff66bfba7fec00001dde2fe6d6bae87ef06c919ef198faf01d7e2fb6e6dad8eef6606792fb680000,
    0x6fb6bf2c4f76c6fad7eeabfe3dfe7e5aeb78b79e9d5ed8eeff66bfba7fec00001dde2fe6d69ae87ef06c919ef190faf01d6c2fb6e6dad8eef6606792fb480000,
    0x49009308061240f0126c22962d8c1a006b602008800840849e20a7922840000008902e24d49ac02650088096f10052000d4c0484a498d8c4f620019239000000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_2163 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,256⟩,⟨8,128,115⟩⟩

theorem ok_292_584_2163 : Reject fun x => rho (chart9 grid_292_584_2163 x) :=
  direct grid_292_584_2163
  ⟨[0x6bb6b79c9f7ee6feb7eefbfe3dce7edeef38ff2e4d56f8ea9f66efba7fdc00001ffe2df6c6bec87af06a6194fd68faf01f5e2da6f6def8eaf6669798f7980000,
    0x10000004020102060800904020002000904001480609040429001000000020009840010806090404090110000000e080806409090408060001000000000].map (expand 9),
    []⟩ 31 (by decide +kernel)

def grid_292_584_2165 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,256⟩,⟨8,128,117⟩⟩

theorem ok_292_584_2165 : Reject fun x => rho (chart9 grid_292_584_2165 x) :=
  direct grid_292_584_2165
  ⟨[0x7fbaafac8f76cafa97feebee3dfe7edefb34e71e5d5ed4eebf76ffaa7fec00002fd61deedabae47ef45e59acf154faf02f761dbeeadad4eef252afa0fba40000,
    0x7f3aafac8f76c8fa977eeaee3dfe7edefb34e71e5d5e94eebf76ffaa3fec00002fd61da6dabae47ef45e59acf154faf02f761dbe6adad4eef252afa0fba40000,
    0x33023240e00807a044a6aac058c02107a00a5084858804c8650fb8019800000071415a2d08a80568048588c710032102e00159248ca84ccf050030031000000].map (expand 9),
    []⟩ 64 (by decide +kernel)

def grid_292_584_2211 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,256⟩,⟨8,128,163⟩⟩

theorem ok_292_584_2211 : Reject fun x => rho (chart9 grid_292_584_2211 x) :=
  direct grid_292_584_2211
  ⟨[0x7ff8b79c4df6e6feb7eeabae3dce7edeef38e79c4d56d66efff6efbabfec00006dd62df6d8fac87af06a9b6efd68faf01f5e9fbef6ded66ef0909798fb640000,
    0x200027800812403022220322390400804318021000060664b1a203901000000008100196007000221000912a386050000f0200045010920a5010020001200000].map (expand 9),
    []⟩ 34 (by decide +kernel)

def grids5 : List Grid := [
  grid_18_328_2090,
  grid_18_328_2091,
  grid_18_328_2092,
  grid_18_328_2093,
  grid_18_328_2094,
  grid_18_328_2095,
  grid_18_1026_2186,
  grid_18_1026_2191,
  grid_18_1026_2221,
  grid_18_1032_2083,
  grid_18_1032_2091,
  grid_18_1032_2095,
  grid_18_1032_2147,
  grid_18_1032_2153,
  grid_18_1032_2155,
  grid_18_1032_2211,
  grid_18_1032_2213,
  grid_18_1032_2215,
  grid_18_1032_2400,
  grid_18_1032_2401,
  grid_18_1032_2402,
  grid_18_1032_2468,
  grid_18_1032_2469,
  grid_18_1032_2470,
  grid_18_1032_2471,
  grid_18_1032_2727,
  grid_18_1059_2123,
  grid_18_1064_2115,
  grid_18_1064_2117,
  grid_18_1064_2121,
  grid_18_1064_2123,
  grid_18_1064_2213,
  grid_18_1064_2215,
  grid_18_1064_2221,
  grid_18_1064_2222,
  grid_18_1064_2625,
  grid_18_1064_2633,
  grid_18_1064_2635,
  grid_18_1064_2693,
  grid_18_1064_2695,
  grid_18_1064_2883,
  grid_18_1064_2948,
  grid_18_1064_2950,
  grid_292_568_1158,
  grid_292_568_1173,
  grid_292_568_1186,
  grid_292_568_1218,
  grid_292_568_1221,
  grid_292_579_1078,
  grid_292_579_1080,
  grid_292_579_1112,
  grid_292_584_1174,
  grid_292_584_1187,
  grid_292_584_1197,
  grid_292_584_1199,
  grid_292_584_1219,
  grid_292_584_1225,
  grid_292_584_1257,
  grid_292_584_2067,
  grid_292_584_2079,
  grid_292_584_2163,
  grid_292_584_2165,
  grid_292_584_2211]

theorem checked5 : ∀ g ∈ grids5, Reject fun x => rho (chart9 g x) := by
  unfold grids5
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2090,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2091,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2092,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2093,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2094,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_328_2095,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1026_2186,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1026_2191,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1026_2221,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2083,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2091,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2095,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2147,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2153,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2155,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2211,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2213,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2215,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2400,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2401,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2402,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2468,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2469,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2470,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2471,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1032_2727,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1059_2123,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2115,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2117,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2121,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2123,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2213,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2215,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2221,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2222,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2625,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2633,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2635,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2693,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2695,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2883,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2948,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_18_1064_2950,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_568_1158,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_568_1173,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_568_1186,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_568_1218,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_568_1221,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_579_1078,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_579_1080,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_579_1112,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1174,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1187,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1197,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1199,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1219,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1225,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_1257,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_2067,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_2079,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_2163,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_2165,?_⟩
  refine List.forall_mem_cons.mpr ⟨ok_292_584_2211,?_⟩
  simp
end

-- NinePriceReady
section
/-! The distinct priced grids occur in the same order as the rows of pn9.txt. -/
def grids : List Grid := grids0 ++ grids1 ++ grids2 ++ grids3 ++ grids4 ++ grids5

theorem checked : ∀ g ∈ grids, Reject fun x => rho (chart9 g x) := by
  simp only [grids,List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨checked0,checked1⟩,checked2⟩,checked3⟩,checked4⟩,checked5⟩
end

end Audit43.Binary.Eight.NinePrice
end

-- NinePriceBridge
/-! Covering the nine-dimensional case and transporting its price inequalities. -/
noncomputable section
namespace Audit43.Binary.Eight.NinePrice
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset Coverage Geo RowEnd

def NineCover : Prop :=
  ∀ H : Space, finrank F H = 9 → height H ≤ 3 →
  (∃ L : Space, L ≤ H ∧ finrank F L = 8 ∧ height L ≤ 2) ∨
  (∃ j : Nine →ₗ[F] M, Function.Injective j ∧ (∀ x, j x ∈ H) ∧
    ∃ g ∈ grids, ∀ x, rk (j x) = rho (chart9 g x))

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module F X] [Module F Y]
  [Fintype X] [Fintype Y] {I : Type} [Fintype I] {r : Y → ℕ} {g : Y →ₗ[F] (I → F)}
  {N k : ℕ} {base : ℕ → ℤ} {scale : ℤ}

omit [Fintype X] [Fintype Y] [Fintype I] in
theorem move_planes (e : X ≃ₗ[F] Y) {w : Y → ℤ} (p : PlaneBounds r w) :
    PlaneBounds (r ∘ e) (w ∘ e) := by
  intro x y ne a b d
  simpa only [Function.comp_apply,← map_add] using p (e x) (e y)
    (e.injective.ne ne) a b (by rw [← map_add]; exact d)

theorem move_prices (e : X ≃ₗ[F] Y) (p : PlaneBounds r (Fixed.half g))
    (pay : Prices r base k scale (Fixed.half g)) :
    Prices (r ∘ e) base k scale (Fixed.half (g.comp e.toLinearMap)) := by
  intro B D cap
  have ep : PlaneBounds (r ∘ e) (Fixed.half (g.comp e.toLinearMap)) := move_planes e p
  apply B.weighted (g.comp e.toLinearMap) ep
  let W : Bid r := {
    p := fun y => B.p (e.symm y)
    nonneg := fun y => B.nonneg _
    A := ∅
    z := 0
    subspaces := by simp
    good := by simp }
  have bound : Cap W.p (fun x => r x = 3) k D := by
    intro A sub small
    have u (x) (m : x ∈ A.map e.symm.toEquiv.toEmbedding) : (r ∘ e) x = 3 := by
      obtain ⟨y,t,rfl⟩ := mem_map.mp m
      change r (e (e.symm y)) = 3
      rw [e.apply_symm_apply]
      exact sub y t
    have z := cap _ u (by rwa [card_map])
    rw [sum_map] at z
    exact z
  have z := pay W D bound
  unfold Bid.demand at z
  simp only [W,Bid.total,FourSpace.load,sum_empty,add_zero] at z
  rw [← Equiv.sum_comp e.toEquiv (fun y => B.p (e.symm y)*base (r y)),
      ← Equiv.sum_comp e.toEquiv (fun y => B.p (e.symm y)*Fixed.half g y)] at z
  simp only [LinearEquiv.coe_toEquiv,e.symm_apply_apply] at z
  exact z

end Audit43.Binary.Eight.NinePrice
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

-- FlagCount
/-! Count subspaces between two fixed spaces by marking a vector outside the smaller one. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

abbrev Flats := Submodule F V

def entries (L : Flats) : Finset V := univ.filter fun v => v ∈ L

theorem entry {v : V} {L : Flats} : v ∈ entries L ↔ v ∈ L := by simp [entries]

theorem entry_count (L : Flats) : (entries L).card = 2^finrank F L := by
  obtain ⟨inst,d⟩ := binary_size L
  have e : (entries L) = univ.image (fun x : L => x.val) := by
    ext x
    rw [entry,mem_image]
    exact ⟨fun h => ⟨⟨x,h⟩,mem_univ _,rfl⟩,fun ⟨y,_,eq⟩ => eq ▸ y.property⟩
  rw [e,card_image_of_injective _ Subtype.val_injective,card_univ,d]

abbrev flats : Fintype Flats := Fintype.ofInjective entries (by
  intro L K eq
  ext x
  rw [← entry,eq,entry])

def spanRange (L C : Flats) (k : ℕ) :=
  letI := flats
  univ.filter fun U : Flats => L ≤ U ∧ U ≤ C ∧ finrank F U = k

theorem in_range {L C U : Flats} {k : ℕ} :
    U ∈ spanRange L C k ↔ L ≤ U ∧ U ≤ C ∧ finrank F U = k := by
  simp [spanRange]

theorem entry_diff {L C : Flats} (h : L ≤ C) :
    (entries C \ entries L).card = 2^finrank F C - 2^finrank F L := by
  have inc : entries L ⊆ entries C := fun _ m => entry.mpr (h (entry.mp m))
  rw [card_sdiff_of_subset inc,entry_count,entry_count]

theorem flag_count (L C : Flats) (k : ℕ) :
    (spanRange L C k).card * (2^k - 2^finrank F L) =
      ∑ v ∈ entries C \ entries L, (spanRange (L ⊔ Submodule.span F {v}) C k).card := by
  let A := spanRange L C k
  let B := entries C \ entries L
  let p := fun (U : Flats) (v : V) => v ∈ U
  have row (U) (m : U ∈ A) : (B.filter (p U)).card = 2^k - 2^finrank F L := by
    obtain ⟨a,b,d⟩ := in_range.mp m
    have eq : B.filter (p U) = entries U \ entries L := by
      ext v
      simp only [B,mem_filter,mem_sdiff,entry,p]
      exact ⟨fun t => ⟨t.2,t.1.2⟩,fun t => ⟨⟨b t.1,t.2⟩,t.1⟩⟩
    rw [eq,entry_diff a,d]
  have col (v : V) :
      spanRange (L ⊔ Submodule.span F {v}) C k = A.filter (fun U => p U v) := by
    ext U
    rw [in_range,mem_filter,in_range,sup_le_iff,Submodule.span_singleton_le_iff_mem]
    exact ⟨fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩,fun t => ⟨⟨t.1.1,t.2⟩,t.1.2⟩⟩
  calc
    _ = ∑ U ∈ A, (B.filter (p U)).card := by
      rw [sum_congr rfl row,sum_const,smul_eq_mul]
    _ = _ := by
      simp_rw [col,card_filter]
      exact sum_comm
end

-- FlagSize
/-! The binary Gaussian coefficients in dimensions at most four. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

def gauss (a c k : ℕ) : ℕ :=
  if k < a ∨ c < k then 0 else if k = a ∨ k = c then 1 else
  if k = a+1 ∨ k+1 = c then 2^(c-a)-1 else 35

theorem flag_step (a c k : ℕ) (h : a < k) (j : k ≤ c) (d : c ≤ 4) :
    gauss a c k * (2^k-2^a) = (2^c-2^a)*gauss (a+1) c k := by
  have fixed : ∀ a c k : Fin 5, a.val < k.val → k.val ≤ c.val →
      gauss a.val c.val k.val * (2^k.val-2^a.val) =
        (2^c.val-2^a.val)*gauss (a.val+1) c.val k.val := by decide +kernel
  exact fixed ⟨a,by omega⟩ ⟨c,by omega⟩ ⟨k,by omega⟩ h j

theorem flag_size (L C : Flats) (h : L ≤ C) (k : ℕ) :
    (spanRange L C k).card = gauss (finrank F L) (finrank F C) k := by
  suffices aux : ∀ d : ℕ, ∀ U : Flats, U ≤ C → k - finrank F U ≤ d →
      (spanRange U C k).card = gauss (finrank F U) (finrank F C) k from aux k L h (by omega)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro U sub lim
    have top := (Submodule.finrank_le C).trans vdim.le
    have uc := Submodule.finrank_mono sub
    by_cases out : k < finrank F U ∨ finrank F C < k
    · have e : spanRange U C k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro P m
        obtain ⟨a,b,c⟩ := in_range.mp m
        have := Submodule.finrank_mono a
        have := Submodule.finrank_mono b
        omega
      rw [e,card_empty,gauss,ite_eq_left out]
    by_cases eq : finrank F U = k
    · have same : spanRange U C k = {U} := by
        ext P
        rw [in_range,mem_singleton]
        exact ⟨fun ⟨a,_,b⟩ => (Submodule.eq_of_le_of_finrank_eq a (eq.trans b.symm)).symm,
          by rintro rfl; exact ⟨le_rfl,sub,eq⟩⟩
      rw [same,card_singleton,gauss,ite_eq_right out,ite_eq_left (Or.inl eq.symm)]
    have nextStep (v) (m : v ∈ entries C \ entries U) :
        (spanRange (U ⊔ Submodule.span F {v}) C k).card =
          gauss (finrank F U + 1) (finrank F C) k := by
      have zv := (mem_sdiff.mp m)
      have ds := Submodule.finrank_sup_span_singleton (show v ∉ U from fun t => zv.2 (entry.mpr t))
      have le : U ⊔ Submodule.span F {v} ≤ C :=
        sup_le sub ((Submodule.span_singleton_le_iff_mem _ _).mpr (entry.mp zv.1))
      rw [ih (d-1) (by omega) _ le (by omega),ds]
    have sum := flag_count U C k
    rw [sum_congr rfl nextStep,sum_const,smul_eq_mul,entry_diff sub,
      ← flag_step _ _ _ (by omega) (by omega) top] at sum
    exact Nat.eq_of_mul_eq_mul_right
      (Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))) sum
end

-- ImageLayer
/-! Matrix rank and the column restrictions detected by a dual form. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

def colSpan (x : M) := ((evaluate (lineOf x)).flip ⟨x,mem_line x⟩).range

theorem span_rank (x : M) : finrank F (colSpan x) = rk x := by
  apply le_antisymm
  · have incl : colSpan x ≤ Out (lineOf x) := by
      rintro _ ⟨y,rfl⟩
      exact values _ _ y
    exact (Submodule.finrank_mono incl).trans_eq ((out_dim _).trans (height_line _))
  rw [← height_line]
  apply height_le
  intro z m v
  rcases on_line m with rfl | rfl
  · rw [show mv 0 v = 0 from by ext; simp [mv]]
    exact Submodule.zero_mem _
  exact ⟨v,rfl⟩

def byColumn (U : Flats) : (Fin 4 → U) →ₗ[F] M where
  toFun t := fun i j => (t j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem byColumn_inj (U : Flats) : Function.Injective (byColumn U) := by
  intro x y e
  funext j
  apply Subtype.ext
  funext i
  exact congrFun (congrFun e i) j

theorem in_block (x : M) (U : Flats) : colSpan x ≤ U ↔ x ∈ (byColumn U).range := by
  constructor
  · intro le
    have hit (j) : (fun i => x i j) ∈ U := by
      rw [← Costing.entry]
      exact le (show mv x (unit j) ∈ colSpan x from ⟨_,rfl⟩)
    exact ⟨fun j => ⟨_,hit j⟩,rfl⟩
  rintro ⟨t,rfl⟩ _ ⟨v,rfl⟩
  change (fun i => ∑ j, (t j).val i * v j) ∈ U
  have eq : (fun i => ∑ j, (t j).val i * v j) = ∑ j, v j • (t j).val := by
    funext i
    rw [Finset.sum_apply]
    exact sum_congr rfl fun j _ => mul_comm _ _
  rw [eq]
  exact Submodule.sum_mem _ fun j _ => U.smul_mem _ (t j).property

def silent (l : M →ₗ[F] F) : Flats := ⨅ j, (l.comp (ruling (unit j))).ker

theorem silent_iff (l : M →ₗ[F] F) (U : Flats) :
    U ≤ silent l ↔ ∀ t, l (byColumn U t) = 0 := by
  constructor
  · intro h t
    have calcSum : byColumn U t = ∑ j, ruling (unit j) (t j).val := by
      ext i k
      simp only [byColumn,LinearMap.coe_mk,AddHom.coe_mk]
      change (t k).val i = ∑ j, (t j).val i * unit j k
      simp [unit]
    rw [calcSum,map_sum]
    apply sum_eq_zero
    intro j _
    exact LinearMap.mem_ker.mp ((le_iInf_iff.mp h j) (t j).property)
  intro h
  apply le_iInf
  intro j v m
  have small : colSpan (ruling (unit j) v) ≤ U := by
    rintro _ ⟨y,rfl⟩
    change mv (ruling _ _) _ ∈ U
    rw [mv_simple]
    exact U.smul_mem _ m
  obtain ⟨t,e⟩ := (in_block _ _).mp small
  apply LinearMap.mem_ker.mpr
  rw [LinearMap.comp_apply,← e]
  exact h t
end

-- FlagTransform
/-! The Fourier transform of a column-space incidence count. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

def layer (k : ℕ) (i : ℕ) : ℤ := gauss i 4 k

def layerValue (k d : ℕ) : ℤ := 2^(4*k) * (gauss 0 d k : ℤ)

theorem column_transform (l : M →ₗ[F] F) (U : Flats) :
    ∑ x : M, (if colSpan x ≤ U then sign (l x) else 0) =
      if U ≤ silent l then 2^(4*finrank F U) else 0 := by
  obtain ⟨inst,sz⟩ := binary_size U
  have eq : (univ.filter (fun x : M => colSpan x ≤ U)) = univ.image (byColumn U) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_image,in_block,LinearMap.mem_range]
  rw [← sum_filter,eq,sum_image (byColumn_inj _).injOn]
  by_cases h : U ≤ silent l
  · rw [ite_eq_left h]
    simp_rw [(silent_iff _ _).mp h,show sign 0 = 1 from by decide]
    rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,sz,nsmul_eq_mul,mul_one,
        ← pow_mul,mul_comm (finrank F U),Nat.cast_pow,Nat.cast_ofNat]
  rw [ite_eq_right h]
  rw [silent_iff] at h
  push Not at h
  obtain ⟨t,nt⟩ := h
  have shift := Equiv.sum_comp (Equiv.addLeft t) (fun y => sign (l (byColumn U y)))
  have nz := (binary_scalar _).resolve_left nt
  have neg (y : Fin 4 → U) :
      sign (l (byColumn U (Equiv.addLeft t y))) = -sign (l (byColumn U y)) := by
    change sign (l (byColumn U (t+y))) = _
    rw [map_add,map_add,nz,sign_add,show sign 1 = -1 from by decide,neg_one_mul]
  simp_rw [neg] at shift
  rw [sum_neg_distrib] at shift
  omega

theorem layer_transform (l : M →ₗ[F] F) (k : ℕ) :
    (∑ x : M, layer k (rk x) * sign (l x)) = layerValue k (finrank F (silent l)) := by
  let D := spanRange ⊥ ⊤ k
  have one (x : M) : layer k (rk x) * sign (l x) =
      ∑ U ∈ D, if colSpan x ≤ U then sign (l x) else 0 := by
    have inside : D.filter (fun U => colSpan x ≤ U) = spanRange (colSpan x) ⊤ k := by
      ext
      simp only [D,mem_filter,in_range,bot_le,le_top,true_and,and_comm]
    rw [← sum_filter,inside,sum_const,nsmul_eq_mul,flag_size _ _ le_top,span_rank,finrank_top,vdim]
    rfl
  simp_rw [one]
  rw [sum_comm]
  simp_rw [column_transform]
  have sub : D.filter (fun U => U ≤ silent l) = spanRange ⊥ (silent l) k := by
    ext
    simp only [D,mem_filter,in_range,bot_le,le_top,true_and,and_comm]
  rw [← sum_filter,sub]
  have term (U : Flats) (m : U ∈ spanRange ⊥ (silent l) k) :
      (2 : ℤ)^(4 * finrank F U) = 2^(4*k) := by rw [(in_range.mp m).2.2]
  rw [sum_congr rfl term,sum_const,nsmul_eq_mul,flag_size _ _ bot_le,finrank_bot,mul_comm]
  rfl
end

end Audit43.Binary.Eight.Global
end

-- GlobalKrawtchouk
/-! Krawtchouk inequalities in length 42, using ordered choices of distinct coordinates. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty TwentyThree Square Finset
open scoped Classical

def Pos (g : M → ℤ) : Prop :=
  ∀ l : M →ₗ[F] F, 0 ≤ ∑ x : M, g x * sign (l x)

def z (w : ℕ) : ℤ := 42 - 2 * (w : ℤ)
def B1 (w : ℕ) : ℤ := z w
def B2 (w : ℕ) : ℤ := (z w * z w - 42) / 2
def B3 (w : ℕ) : ℤ := (z w * z w * z w - 124 * z w) / 6
def B40 (w : ℕ) : ℤ := (-1 : ℤ)^w * B2 w
def B41 (w : ℕ) : ℤ := (-1 : ℤ)^w * B1 w
def B42 (w : ℕ) : ℤ := (-1 : ℤ)^w

private theorem twiceB2 (w : ℕ) : 2 * B2 w = z w * z w - 42 := by
  have h : z w * z w - 42 = 2 * (2 * (21 - (w : ℤ))^2 - 21) := by unfold z; ring
  unfold B2
  rw [h,Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

private theorem sixB3 (w : ℕ) : 6 * B3 w = z w * z w * z w - 124 * z w := by
  suffices h : ∃ m : ℤ, z w * z w * z w - 124 * z w = 6 * m by
    obtain ⟨m,h⟩ := h
    unfold B3
    rw [h,Int.mul_ediv_cancel_left _ (by decide : (6 : ℤ) ≠ 0)]
  induction w with
  | zero => exact ⟨11480,by decide⟩
  | succ w ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m - (z w * z w - 2 * z w - 40),?_⟩
    rw [show z (w+1) = z w - 2 by unfold z; push_cast; ring]
    rw [mul_sub (6 : ℤ),← h]
    ring

variable {I : Type} [Fintype I] {g : M → ℤ}

private theorem twist (a : Pos g) (l : M →ₗ[F] F) : Pos (fun x => g x * sign (l x)) := by
  intro m
  simpa only [LinearMap.add_apply, sign_add, mul_assoc] using a (l + m)

private theorem basic (a : Pos g) : 0 ≤ ∑ x, g x := by
  simpa [sign] using a 0

private def padded (c : M →ₗ[F] (I → F)) :
    I ⊕ Fin (42 - Fintype.card I) → (M →ₗ[F] F)
  | .inl i => (LinearMap.proj i).comp c
  | .inr _ => 0

private theorem first (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) (x : M) :
    ∑ i, sign (padded c i x) = z (weight c x) := by
  have h (y : F) : sign y = 1 - 2 * (one y : ℤ) := by revert y; decide
  rw [Fintype.sum_sum_type,Block.wmass]
  simp only [padded,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.zero_apply,h,
    sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  simp [mass,z,one,Nat.cast_sub n]

private theorem parity_sign (c : M →ₗ[F] (I → F)) (x : M) :
    sign (parity c x) = (-1 : ℤ) ^ weight c x := by
  rw [Block.wmass,← parity_cast]
  generalize mass (c x) = w
  induction w with
  | zero => simp [sign]
  | succ w ih => rw [Nat.cast_succ,sign_add,ih,pow_succ,show sign 1 = -1 by decide]

private def ordered {J : Type} [DecidableEq J] (f : J → ℤ) (s : Finset J) : ℕ → ℤ
  | 0 => 1
  | d + 1 => ∑ i ∈ s, f i * ordered f (s.erase i) d

private theorem ordered_pos {J : Type} [DecidableEq J] (l : J → M →ₗ[F] F)
    (d : ℕ) (s : Finset J) (a : Pos g) :
    0 ≤ ∑ x : M, g x * ordered (fun i => sign (l i x)) s d := by
  induction d generalizing s g with
  | zero => simpa only [ordered,mul_one] using basic a
  | succ d ih =>
    simp only [ordered,mul_sum,← mul_assoc]
    rw [sum_comm]
    exact sum_nonneg fun i _ => ih _ (twist a (l i))

private theorem ordered_two {J : Type} [DecidableEq J] (f : J → ℤ)
    (h : ∀ i, f i * f i = 1) (s : Finset J) :
    ordered f s 2 = (∑ i ∈ s, f i) * (∑ i ∈ s, f i) - (s.card : ℤ) := by
  simp only [ordered,mul_one]
  rw [sum_mul]
  have q : (s.card : ℤ) = ∑ _ ∈ s, (1 : ℤ) := by simp
  rw [q,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by rw [← sum_erase_add _ _ hi,mul_add,h]; ring

private theorem ordered_three {J : Type} [DecidableEq J] (f : J → ℤ)
    (h : ∀ i, f i * f i = 1) (s : Finset J) (n : s.card = 42) :
    ordered f s 3 = (∑ i ∈ s, f i) * (∑ i ∈ s, f i) * (∑ i ∈ s, f i) -
      124 * (∑ i ∈ s, f i) := by
  let v := ∑ i ∈ s, f i
  have step (i : J) (hi : i ∈ s) :
      f i * ordered f (s.erase i) 2 = f i * (v * v - 40) - 2 * v := by
    have q : ∑ j ∈ s.erase i, f j = v - f i := eq_sub_of_add_eq (sum_erase_add _ _ hi)
    rw [ordered_two f h,q,card_erase_of_mem hi,n]
    norm_num
    calc
      _ = f i * (v * v - 40) - 2 * v + (f i - 2 * v) * (f i * f i - 1) := by ring
      _ = _ := by rw [h]; ring
  rw [ordered,sum_congr rfl step,sum_sub_distrib,← sum_mul,sum_const,n,nsmul_eq_mul]
  unfold v
  ring

private theorem size (n : Fintype.card I ≤ 42) :
    (univ : Finset (I ⊕ Fin (42 - Fintype.card I))).card = 42 := by
  rw [card_univ,Fintype.card_sum,Fintype.card_fin]
  omega

theorem pos1 (a : Pos g) (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, g x * B1 (weight c x) := by
  simpa only [ordered,mul_one,first c n,B1] using ordered_pos (padded c) 1 univ a

theorem pos2 (a : Pos g) (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, g x * B2 (weight c x) := by
  have e (x : M) :
      g x * ordered (fun i => sign (padded c i x)) univ 2 = 2 * (g x * B2 (weight c x)) := by
    rw [ordered_two _ (fun i => sign_sq _),first c n,size n,Nat.cast_ofNat,mul_left_comm,twiceB2]
  have h := ordered_pos (padded c) 2 univ a
  simp_rw [e,← mul_sum] at h
  omega

theorem pos3 (a : Pos g) (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, g x * B3 (weight c x) := by
  have e (x : M) :
      g x * ordered (fun i => sign (padded c i x)) univ 3 = 6 * (g x * B3 (weight c x)) := by
    rw [ordered_three _ (fun i => sign_sq _) _ (size n),first c n,mul_left_comm,sixB3]
  have h := ordered_pos (padded c) 3 univ a
  simp_rw [e,← mul_sum] at h
  omega

theorem pos40 (a : Pos g) (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, g x * B40 (weight c x) := by
  simpa only [mul_assoc,parity_sign,B40] using pos2 (twist a (parity c)) c n

theorem pos41 (a : Pos g) (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, g x * B41 (weight c x) := by
  simpa only [mul_assoc,parity_sign,B41] using pos1 (twist a (parity c)) c n

theorem pos42 (a : Pos g) (c : M →ₗ[F] (I → F)) (_n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, g x * B42 (weight c x) := by
  simpa only [parity_sign,B42] using a (parity c)

end Audit43.Binary.Eight.Global
end

-- GlobalIncidence
/-! Integral weights for counting rank-three tests and their disjoint neighbours. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty TwentyThree Square
open scoped Classical

def G (w : ℕ) : ℤ :=
  match w with
  | 12 => 30
  | 13 => 16
  | 14 => 2
  | 15 => 1
  | _ => 0

def P4 (w : ℕ) : ℤ :=
  match w with
  | 14 => 14
  | 15 => 7
  | 16 => 4
  | 17 => 2
  | _ => 0

def D2 (w : ℕ) : ℤ :=
  match w with
  | 12 => 30
  | 13 => 22
  | 14 => 14
  | 15 => 10
  | 16 => 6
  | 17 => 4
  | 18 => 2
  | 19 => 1
  | _ => 0

def massAt {I : Type} [Fintype I] (c : M →ₗ[F] (I → F)) (i : ℕ) (p : ℕ → ℤ) : ℤ :=
  ∑ x : M, if rk x = i then p (weight c x) else 0

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

-- GlobalPrice
/-! Use the five incidence counts as an integral basis of functions of rank. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

structure Row where
  v0 : ℤ
  v1 : ℤ
  v2 : ℤ
  v3 : ℤ
  v4 : ℤ

def Row.atRank (r : Row) (i : ℕ) :=
  r.v0 * layer 0 i + r.v1 * layer 1 i + r.v2 * layer 2 i + r.v3 * layer 3 i + r.v4 * layer 4 i

def Row.spectrum (r : Row) (d : ℕ) :=
  r.v0 * layerValue 0 d + r.v1 * layerValue 1 d + r.v2 * layerValue 2 d +
    r.v3 * layerValue 3 d + r.v4 * layerValue 4 d

def Row.eval (r : Row) (x : M) := r.atRank (rk x)

theorem Row.fourier (r : Row) (l : M →ₗ[F] F) :
    (∑ x : M, r.eval x * sign (l x)) = r.spectrum (finrank F (silent l)) := by
  simp only [eval,atRank,add_mul,mul_assoc,sum_add_distrib,← Finset.mul_sum,
    layer_transform,spectrum]

theorem Row.pos (r : Row) (check : ∀ d : Fin 5, 0 ≤ r.spectrum d.val) :
    Pos r.eval := by
  intro l
  rw [r.fourier]
  have := (Submodule.finrank_le (silent l)).trans vdim.le
  exact check ⟨finrank F (silent l),Nat.lt_succ_of_le this⟩

theorem Row.sum (r : Row) : (∑ x, r.eval x) = r.spectrum 4 := by
  have top : silent 0 = ⊤ := top_le_iff.mp ((silent_iff _ _).mpr (fun _ => rfl))
  have d : finrank F (silent 0) = 4 := by rw [top,finrank_top,vdim]
  have t := r.fourier 0
  rw [d] at t
  simp only [LinearMap.zero_apply,show sign 0 = 1 from by decide,mul_one] at t
  exact t
end

-- GlobalRows
/-! Six rows of the final inequality, using only the low three degrees and their parity twists. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {c : M →ₗ[F] (I → F)}

def ceiling : Row := ⟨4418330448, 7655141, 613885, -207623, 12037⟩

theorem ceiling_total :
    (∑ x, ceiling.eval x) + 106722*450 + 75000*2100 = -6001500 := by
  rw [Row.sum]
  decide +kernel

def row1 : Row := ⟨11423728, 642907, -165169, 53470, 4759⟩

theorem good1 : Pos row1.eval := row1.pos (by decide +kernel)

def row2 : Row := ⟨0, 176445, -33083, 10973, 165⟩

theorem good2 : Pos row2.eval := row2.pos (by decide +kernel)

def row3 : Row := ⟨0, 20992, -3936, 1148, 493⟩

theorem good3 : Pos row3.eval := row3.pos (by decide +kernel)

def row40 : Row := ⟨0, 19490, -3654, 1382, -491⟩

theorem good40 : Pos row40.eval := row40.pos (by decide +kernel)

def row41 : Row := ⟨0, 15047, -2821, 995, -163⟩

theorem good41 : Pos row41.eval := row41.pos (by decide +kernel)

def row42 : Row := ⟨0, 3252102, 49146, -14796, -4757⟩

theorem good42 : Pos row42.eval := row42.pos (by decide +kernel)

def bonus (i w : ℕ) :=
  row1.atRank i * B1 w +
  row2.atRank i * B2 w +
  row3.atRank i * B3 w +
  row40.atRank i * B40 w +
  row41.atRank i * B41 w +
  row42.atRank i * B42 w

theorem bonus_nonneg (c : M →ₗ[F] (I → F)) (n : Fintype.card I ≤ 42) :
    0 ≤ ∑ x : M, bonus (rk x) (weight c x) := by
  simp only [bonus,sum_add_distrib]
  exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (pos1 good1 c n)
    (pos2 good2 c n))
    (pos3 good3 c n))
    (pos40 good40 c n))
    (pos41 good41 c n))
    (pos42 good42 c n))
end

-- GlobalCeiling
/-! The finite comparison for a single matrix test. The excess at each rank is absorbed by the ceiling. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

def q (w : ℕ) : ℤ :=
  (if w ≤ 30 then 26 + 32 * max 0 (20-(w:ℤ)) else 0) + 106*((w%2 : ℕ) : ℤ)

def charge3 (w : ℕ) : ℤ := ((w:ℤ)-11)*D2 w

def counted (i j : ℕ) (p : ℕ → ℤ) (w : ℕ) : ℤ := if i = j then p w else 0

def score (i w : ℕ) :=
  25000*(2*counted i 1 q w - counted i 3 charge3 w) -
    106722 * counted i 3 G w - 75000 * counted i 3 P4 w + bonus i w

def allowed (i w : ℕ) : Prop := (i = 0 → w = 0) ∧ (i = 1 → 15 ≤ w) ∧ 4*i ≤ w

instance (i w : ℕ) : Decidable (allowed i w) := by unfold allowed; infer_instance

set_option maxHeartbeats 2000000 in
theorem point : ∀ i : Fin 5, ∀ w : Fin 43, allowed i.val w.val →
    score i.val w.val ≤ ceiling.atRank i.val := by decide +kernel

def RankOneFifteen (c : M →ₗ[F] (I → F)) : Prop :=
  ∀ u v : V, u ≠ 0 → v ≠ 0 → 15 ≤ weight c (ruling u v)

variable {a b c : M →ₗ[F] (I → F)}

theorem point_bound (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (one : RankOneFifteen c) (x : M) :
    score (rk x) (weight c x) ≤ ceiling.eval x := by
  have cap : weight c x ≤ 42 := (card_le_univ (supp c x)).trans n
  apply point ⟨rk x,Nat.lt_succ_of_le (area (lineOf x)).1⟩
    ⟨weight c x,Nat.lt_succ_of_le cap⟩
  change allowed (rk x) (weight c x)
  refine ⟨?_,?_,(test_budget e x).1⟩
  · intro h
    by_cases z : x = 0
    · simp [weight,supp,ones,z]
    have := InvPair.nz_rank z
    omega
  · intro h
    obtain ⟨u,v,nu,nv,rfl⟩ := factor_one h
    exact one u v nu nv
end

-- GlobalRate
/-! The two local allowances are 15 and 25. Odd rank-one words will make up the difference. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

def rate (t : ℤ) (w : ℕ) : ℤ :=
  if w ≤ 30 then 11+t+32*max 0 (20-(w:ℤ)) else 0
end

-- GlobalParity
/-! A nonzero parity functional hits at least 64 of the 225 rank-one matrices. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

def singles : Row := ⟨-15,1,0,0,0⟩

theorem single_eval (x : M) : singles.eval x = if rk x = 1 then 1 else 0 := by
  have small : ∀ i : Fin 5, singles.atRank i.val = if i.val = 1 then 1 else 0 := by decide +kernel
  exact small ⟨rk x,Nat.lt_succ_of_le (area (lineOf x)).1⟩

theorem num_one : (∑ x, singles.eval x) = 225 := by rw [Row.sum]; decide +kernel

theorem one_upper (l : M →ₗ[F] F) (nz : l ≠ 0) :
    (∑ x, singles.eval x * sign (l x)) ≤ 97 := by
  have sub : finrank F (silent l) < 4 := by
    by_contra! bad
    have hi := (Submodule.finrank_le (silent l)).trans vdim.le
    have top : (⊤ : Flats) ≤ silent l := by
      refine (Submodule.eq_of_le_of_finrank_eq (show silent l ≤ ⊤ from le_top) ?_).symm.le
      rw [finrank_top,vdim]; omega
    apply nz
    apply LinearMap.ext
    intro x
    obtain ⟨t,rfl⟩ := (in_block x ⊤).mp le_top
    exact (silent_iff _ _).mp top t
  rw [Row.fourier]
  have d : ∀ i : Fin 4, singles.spectrum i.val ≤ 97 := by decide +kernel
  exact d ⟨finrank F (silent l),sub⟩

def oddPart (w : ℕ) : ℤ := ↑(w%2)

theorem parity_read (c : M →ₗ[F] (I → F)) (x : M) :
    sign (parity c x) = 1 - 2*oddPart (weight c x) := by
  have e : one (parity c x) = weight c x % 2 := by
    rw [Block.wmass,← parity_cast]
    have val : ∀ x : F, one x = x.val := by decide
    rw [val,ZMod.val_natCast]
  unfold oddPart
  rw [← e]
  exact (show ∀ a : F, sign a = 1 - 2*(one a : ℤ) by decide) _

theorem odd_count (c : M →ₗ[F] (I → F)) (nz : parity c ≠ 0) :
    64 ≤ massAt c 1 oddPart := by
  have item (x : M) : singles.eval x * sign (parity c x) =
      singles.eval x - 2 * counted (rk x) 1 oddPart (weight c x) := by
    rw [parity_read,single_eval]
    unfold counted
    split <;> simp
  have h := one_upper _ nz
  simp_rw [item] at h
  rw [sum_sub_distrib,num_one,← Finset.mul_sum] at h
  change 225 - 2 * massAt c 1 oddPart ≤ 97 at h
  omega
end

-- GlobalContradiction
/-! The final numerical contradiction for the three averaged incidence counts, with no divisions. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)}

def supply (c : M →ₗ[F] (I → F)) := 2 * massAt c 1 q - massAt c 3 charge3

theorem slot_ceiling (e : Exact a b c) (n : Fintype.card I ≤ 42) (one : RankOneFifteen c) :
    25000 * supply c - 106722 * massAt c 3 G - 75000 * massAt c 3 P4 ≤ ∑ x, ceiling.eval x := by
  have each := sum_le_sum (s := univ) (fun x _ => point_bound e n one x)
  have good := bonus_nonneg c n
  simp only [score,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum] at each
  exact le_trans (le_add_of_nonneg_right good) each

theorem contradiction (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ma : RankOneFifteen a) (mb : RankOneFifteen b) (mc : RankOneFifteen c)
    (triples : massAt a 3 G + massAt b 3 G + massAt c 3 G ≤ 3*450)
    (planes : massAt a 3 P4 + massAt b 3 P4 + massAt c 3 P4 ≤ 3*2100)
    (partners : 0 ≤ supply a + supply b + supply c) : False := by
  have a1 := slot_ceiling e.cycle n ma
  have a2 := slot_ceiling e.cycle.cycle n mb
  have a3 := slot_ceiling e n mc
  have := ceiling_total
  omega
end

-- GlobalAllowance
/-! A single integral comparison works with either local allowance. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)}

def allEven (a b c : M →ₗ[F] (I → F)) : Prop := parity a = 0 ∧ parity b = 0 ∧ parity c = 0

def allowance (a b c : M →ₗ[F] (I → F)) : ℤ :=
  if allEven a b c then 15 else 25

theorem rate_shift (c : M →ₗ[F] (I → F)) (t : ℤ) (lo : 15 ≤ t) :
    massAt c 1 (rate t) + 106 * massAt c 1 oddPart ≤ massAt c 1 q + (t-15)*225 := by
  have step (x : M) (_ : x ∈ univ) :
      counted (rk x) 1 (rate t) (weight c x) + 106*counted (rk x) 1 oddPart (weight c x)
      ≤ counted (rk x) 1 q (weight c x) + (t-15)*singles.eval x := by
    rw [single_eval]
    unfold counted q rate oddPart
    split_ifs <;> simp only [mul_zero,mul_one] <;> omega
  have h := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,num_one] at h
  exact h

theorem global_rate (a b c : M →ₗ[F] (I → F)) (t : ℤ) (h : t = allowance a b c) :
    massAt a 1 (rate t) + massAt b 1 (rate t) + massAt c 1 (rate t) ≤
      massAt a 1 q + massAt b 1 q + massAt c 1 q := by
  have pos (g : M →ₗ[F] (I → F)) : 0 ≤ massAt g 1 oddPart := by
    apply sum_nonneg
    intro x _
    split
    · exact Int.natCast_nonneg _
    · exact le_rfl
  have x := pos a
  have y := pos b
  have z := pos c
  have lo : 15 ≤ t := by rw [h,allowance]; split <;> decide
  have A := rate_shift a t lo
  have B := rate_shift b t lo
  have C := rate_shift c t lo
  unfold allowance at h
  split at h
  · omega
  next odd =>
    unfold allEven at odd
    by_cases aa : parity a = 0
    · by_cases bb : parity b = 0
      · have := odd_count c (fun cc => odd ⟨aa,bb,cc⟩)
        omega
      have := odd_count b bb
      omega
    have := odd_count a aa
    omega

theorem finish (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ma : RankOneFifteen a) (mb : RankOneFifteen b) (mc : RankOneFifteen c)
    (triples : massAt a 3 G + massAt b 3 G + massAt c 3 G ≤ 3*450)
    (planes : massAt a 3 P4 + massAt b 3 P4 + massAt c 3 P4 ≤ 3*2100)
    (t : ℤ) (h : t = allowance a b c)
    (ha : massAt a 3 charge3 ≤ massAt b 1 (rate t) + massAt c 1 (rate t))
    (hb : massAt b 3 charge3 ≤ massAt c 1 (rate t) + massAt a 1 (rate t))
    (hc : massAt c 3 charge3 ≤ massAt a 1 (rate t) + massAt b 1 (rate t)) : False := by
  apply contradiction e n ma mb mc triples planes
  have := global_rate a b c t h
  unfold supply
  omega
end

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset

-- GlobalDisjoint
/-! Disjoint neighbours of a rank-three word lie in one ruling. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v : V} {P : Flats}

abbrev depth (b c : M →ₗ[F] (I → F)) (x : M) := finrank F (away b (supp c x))

theorem width_one (e : Exact a b c) (r : rk x = 3) :
    width (away b (supp c x)) ≤ 1 := by
  have h := behind e.cycle.cycle (fits c x) (off_fit b (supp c x))
    (fun i hi => notMem_compl.mpr hi)
  rw [height_line,r] at h
  omega

theorem inj_rule (nu : u ≠ 0) : Function.Injective (ruling u) := by
  obtain ⟨j,nj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! none
    exact nu (funext none)
  intro r s eq
  funext i
  have q : r i * u j = s i * u j := congrFun (congrFun eq i) j
  exact mul_right_cancel₀ nj q

theorem hidden_le (b c : M →ₗ[F] (I → F)) (x : M) (nu : u ≠ 0) :
    finrank F (hidden b c u x) ≤ depth b c x := by
  let L := (ruling u).domRestrict (hidden b c u x)
  have inj : Function.Injective L :=
    fun _ _ h => Subtype.ext (inj_rule nu h)
  have incl : L.range ≤ away b (supp c x) := by
    rintro _ ⟨y,rfl⟩
    exact y.property
  exact (LinearMap.finrank_range_of_inj inj).symm.le.trans (Submodule.finrank_mono incl)

theorem realize (e : Exact a b c) (r : rk x = 3) (pos : 0 < depth b c x) :
    ∃ u : V, u ≠ 0 ∧ finrank F (hidden b c u x) = depth b c x := by
  obtain ⟨u,nu,P,d,sub⟩ := row_rep _ (width_one e r) pos
  have le : P ≤ hidden b c u x := fun y m => sub ⟨y,m⟩
  exact ⟨u,nu,le_antisymm (hidden_le b c x nu) (d.symm.le.trans (Submodule.finrank_mono le))⟩

theorem range_length (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (r : rk x = 3) :
    depth b c x ≤ 4 ∧ (depth b c x = 3 → weight c x ≤ 15) ∧
      (depth b c x = 4 → weight c x ≤ 13) := by
  by_cases pos : 0 < depth b c x
  · obtain ⟨u,nu,d⟩ := realize e r pos
    rw [← d]
    refine ⟨(Submodule.finrank_le _).trans vdim.le,?_,?_⟩
    · intro t
      have h := (pb u nu).1.2.1 _ t _ (out_of _ _ _)
      rw [card_compl] at h
      unfold weight; omega
    · intro t
      have h := (pb u nu).1.2.2 _ t _ (out_of _ _ _)
      rw [card_compl] at h
      unfold weight; omega
  omega

theorem hidden_iff : v ∈ hidden b c u x ↔ x ∈ neighbour b c u v := by
  refine ⟨fun m => away_iff.mpr fun i hit => ?_, Setup.contains⟩
  apply miss
  intro k
  exact one_ne_zero ((mem_filter.mp hit).2.symm.trans
    (congrFun (LinearMap.mem_ker.mp m) ⟨i,k⟩))

theorem covered (pb : Profile23 b) (n : Fintype.card I ≤ 42)
    (nu : u ≠ 0) (P : Flats) :
    ∃ s : Finset I, (finrank F P = 2 → s.card ≤ 19) ∧
      (finrank F P = 3 → s.card ≤ 15) ∧
      ∀ x : M, P ≤ hidden b c u x → onSet s (c x) := by
  let T := univ.filter fun i => ∃ y : P, b (ruling u y.val) i ≠ 0
  have fits (y : P) : onSet T ((b.comp (ruling u)) y.val) := by
    intro i m
    by_contra p
    exact m (mem_filter.mpr ⟨mem_univ i,y,p⟩)
  refine ⟨Tᶜ,?_,?_,?_⟩
  · intro dp
    have h := (pb u nu).1.1 P dp _ fits
    rw [card_compl]; omega
  · intro dp
    have h := (pb u nu).1.2.1 P dp _ fits
    rw [card_compl]; omega
  intro x sub i m
  have mi : i ∈ T := by simpa using m
  obtain ⟨y,h⟩ := (mem_filter.mp mi).2
  exact away_iff.mp (hidden_iff.mp (sub y.property)) i
    (mem_filter.mpr ⟨mem_univ i,(binary_scalar _).resolve_left h⟩)
end

-- GlobalFibres
/-! A ruling triple has at most one rank-three neighbour. An occupied ruling
plane has either one neighbour of weight sixteen or seventeen, or at most
two of the charged neighbours of weight fourteen or fifteen. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v : V} {P : Flats}

theorem unique_three (pb : Profile23 b) (n : Fintype.card I ≤ 42)
    (low : MinimumEight c) (nu : u ≠ 0) (d : finrank F P = 3)
    (hx : P ≤ hidden b c u x) (hy : P ≤ hidden b c u y)
    (wx : 12 ≤ weight c x) (wy : 12 ≤ weight c y) : x = y := by
  obtain ⟨s,_,size,fit⟩ := covered (c:=c) pb n nu P
  have k := size d
  have t := pair_hits (fit x hx) (fit y hy)
  by_contra ne
  have := weight_low low ((add_zero_iff x y).not.mpr ne)
  omega

theorem hidden_sub (eq : hidden b c u (x+y) = ⊤) : hidden b c u x ≤ hidden b c u y := by
  intro v h
  have m := hidden_iff.mp (show v ∈ hidden b c u (x+y) by rw [eq]; trivial)
  have sub := (neighbour b c u v).add_mem (hidden_iff.mp h) m
  rw [← add_assoc,twice,zero_add] at sub
  exact hidden_iff.mpr sub

theorem far (e : Exact a b c) (n : Fintype.card I ≤ 42) (pb : Profile23 b)
    (low : MinimumEight c) (long : RankOneFourteen c) (nu : u ≠ 0) (nv : v ≠ 0)
    (mx : v ∈ hidden b c u x) (my : v ∈ hidden b c u y)
    (rx : rk x = 3) (d : depth b c x = 3)
    (wx : 12 ≤ weight c x) (wy : 12 ≤ weight c y) (ne : x ≠ y) :
    9 ≤ weight c (x+y) := by
  have nz := (add_zero_iff x y).not.mpr ne
  by_contra! bad
  have wt : weight c (x+y) = 8 := by have := weight_low low nz; omega
  have r2 : rk (x+y) = 2 := by
    have lim := (test_budget e (x+y)).1
    have pos := InvPair.nz_rank nz
    by_contra neq
    have r := show rk (x+y) = 1 by omega
    obtain ⟨j,k,hj,hk,q⟩ := factor_one r
    rw [q] at wt
    have := long j k hj hk
    omega
  have ax := hidden_iff.mp mx
  have ay := hidden_iff.mp my
  have z := eight_full e nv ((neighbour b c u v).add_mem ax ay) r2 wt
  have dim : finrank F (hidden b c u x) = 3 := by
    have t := exact_charge_right e.cycle.cycle (fits c x)
    rw [height_line,rx] at t
    have m := neighbour_mask e nv ax
    have l := hidden_le b c x nu
    unfold depth at d l
    omega
  exact ne (unique_three pb n low nu dim le_rfl (hidden_sub z) wx wy)

def planeFee (w d : ℕ) : ℤ :=
  if (w = 14 ∨ w = 15) ∧ d = 3 then 1 else
  if (w = 16 ∨ w = 17) ∧ d = 2 then 2 else 0

theorem fee_nonneg (w d : ℕ) : 0 ≤ planeFee w d := by
  unfold planeFee; split_ifs <;> decide

theorem fee_pos {w d : ℕ} (h : planeFee w d ≠ 0) :
    14 ≤ w ∧ planeFee w d ≤ 2 ∧ (w < 16 → d = 3 ∧ planeFee w d = 1) := by
  unfold planeFee at *; split_ifs at * <;> omega

theorem plane_sum (e : Exact a b c) (n : Fintype.card I ≤ 42) (pb : Profile23 b)
    (low : MinimumEight c) (long : RankOneFourteen c) (nu : u ≠ 0)
    (d : finrank F P = 2) (T : Finset M) (r : ∀ x ∈ T, rk x = 3)
    (fit : ∀ x ∈ T, P ≤ hidden b c u x) :
    ∑ x ∈ T, planeFee (weight c x) (depth b c x) ≤ 2 := by
  let h (x : M) := planeFee (weight c x) (depth b c x)
  let A := T.filter fun x => h x ≠ 0
  have m (x) (i : x ∈ A) := (mem_filter.mp i).1
  have g (x) (i : x ∈ A) := fee_pos (w:=weight c x) (d:=depth b c x) (mem_filter.mp i).2
  change ∑ x ∈ T, h x ≤ 2
  rw [← sum_subset (filter_subset _ T : A ⊆ T) (fun x i j => not_not.mp fun a =>
    j (mem_filter.mpr ⟨i,a⟩))]
  by_cases small : A.card ≤ 1
  · apply le_trans (sum_le_sum (s:=A) (fun x i => (g x i).2.1))
    rw [sum_const,nsmul_eq_mul]
    omega
  obtain ⟨s,size,_,win⟩ := covered (c:=c) pb n nu P
  have n19 := size d
  have fs (x) (i : x ∈ A) := win x (fit x (m x i))
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p:=P) (by
    intro q; rw [q,finrank_bot] at d; omega)
  have dist (x) (i : x ∈ A) (y) (j : y ∈ A) (ne : x ≠ y) (sm : weight c x < 16) :
      9 ≤ weight c (x+y) :=
    far e n pb low long nu nv (fit _ (m x i) hv) (fit _ (m y j) hv)
      (r _ (m x i)) ((g x i).2.2 sm).1
      (by have := (g x i).1; omega) (by have := (g y j).1; omega) ne
  have sm (x) (i : x ∈ A) : weight c x < 16 := by
    obtain ⟨y,j,ne⟩ : ∃ y ∈ A, y ≠ x := by
      by_contra! none
      exact small (card_le_one.mpr fun u hu v hv => (none u hu).trans (none v hv).symm)
    have p := pair_hits (fs y j) (fs x i)
    have l := (g y j).1
    have := weight_low low ((add_zero_iff y x).not.mpr ne)
    by_contra! big
    have := dist y j x i ne (by omega)
    omega
  have cnt : A.card ≤ 2 := by
    by_contra! big
    obtain ⟨D,sub,k⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp k
    have a : x ∈ A := sub (by simp)
    have b : y ∈ A := sub (by simp)
    have c' : z ∈ A := sub (by simp)
    have wx := (g x a).1
    have wy := (g y b).1
    have wz := (g z c').1
    have last : x+y+z ≠ 0 := by
      intro q
      have t := pair_hits (fs x a) (fs y b)
      rw [(add_zero_iff _ _).mp q] at t
      omega
    have t := triple_hits (fs x a) (fs y b) (fs z c')
    have p := dist x a y b xy (sm x a)
    have q := dist x a z c' xz (sm x a)
    have r' := dist y b z c' yz (sm y b)
    have := weight_low low last
    omega
  rw [sum_congr rfl (fun x i => show h x = 1 from ((g x i).2.2 (sm x i)).2),
    sum_const,nsmul_eq_mul]
  omega
end

end Audit43.Binary.Eight.Global
end

-- GlobalCounts
/-! Sum the weights for one neighbour by reversing the count over the ruling flats. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset Block

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v : V} {P : Flats}

def rankSet (i : ℕ) := univ.filter fun x : M => rk x = i

theorem rankSet_mem {i : ℕ} : x ∈ rankSet i ↔ rk x = i := by simp [rankSet]

theorem at_rankSet (c : M →ₗ[F] (I → F)) (i : ℕ) (f : ℕ → ℤ) :
    massAt c i f = ∑ x ∈ rankSet i, f (weight c x) := by rw [massAt,rankSet,sum_filter]

def bill (b c : M →ₗ[F] (I → F)) (fee : ℕ → ℕ → ℤ) : ℤ :=
  ∑ x ∈ rankSet 3, fee (weight c x) (depth b c x)

def flatsFee (k : ℕ) (f : ℕ → ℕ → ℤ) (w d : ℕ) : ℤ := gauss 0 d k * f w d

theorem all_flats (e : Exact a b c) (k : ℕ) (pos : 0 < k)
    (f : ℕ → ℕ → ℤ) (nn : ∀ w d, 0 ≤ f w d)
    (cap : ℤ) (bound : ∀ u : V, u ≠ 0 → ∀ P : Flats, finrank F P = k →
       ∀ T : Finset M, (∀ x ∈ T, rk x = 3) → (∀ x ∈ T, P ≤ hidden b c u x) →
          ∑ x ∈ T, f (weight c x) (depth b c x) ≤ cap) :
    bill b c (flatsFee k f) ≤ 15 * (gauss 0 4 k : ℤ) * cap := by
  let price (x : M) := f (weight c x) (depth b c x)
  let tag (x : M) (u : V) (P : Flats) := if P ≤ hidden b c u x then price x else 0
  have nonneg (x u P) : 0 ≤ tag x u P := by
    unfold tag price; split; apply nn; exact le_rfl
  have one (x : M) (mx : x ∈ rankSet 3) :
      flatsFee k f (weight c x) (depth b c x) ≤
      ∑ u ∈ dirs V, ∑ P ∈ spanRange ⊥ ⊤ k, tag x u P := by
    have all (u : V) (_ : u ∈ dirs V) : 0 ≤ ∑ P ∈ spanRange ⊥ ⊤ k, tag x u P :=
      sum_nonneg fun _ _ => nonneg _ _ _
    by_cases d : 0 < depth b c x
    · obtain ⟨u,nu,eq⟩ := realize e (rankSet_mem.mp mx) d
      apply le_trans _ (single_le_sum all (mem_dirs.mpr nu))
      have sub : (spanRange ⊥ ⊤ k).filter (fun P => P ≤ hidden b c u x) =
          spanRange ⊥ (hidden b c u x) k := by
        ext P; simp [in_range,and_comm]
      unfold tag
      rw [← sum_filter,sub,sum_const,nsmul_eq_mul,flag_size _ _ bot_le,finrank_bot,eq]
      exact le_rfl
    have z : gauss 0 (depth b c x) k = 0 := by rw [gauss,ite_eq_left (by omega)]
    rw [flatsFee,z,Nat.cast_zero,zero_mul]
    exact sum_nonneg all
  apply le_trans (sum_le_sum one)
  rw [sum_comm]
  have per (u : V) (nu : u ∈ dirs V) :
      ∑ x ∈ rankSet 3, ∑ P ∈ spanRange ⊥ ⊤ k, tag x u P ≤ (gauss 0 4 k : ℤ) * cap := by
    rw [sum_comm]
    have hp (P : Flats) (m : P ∈ spanRange ⊥ ⊤ k) :
        ∑ x ∈ rankSet 3, tag x u P ≤ cap := by
      unfold tag
      rw [← sum_filter]
      exact bound u (mem_dirs.mp nu) P (in_range.mp m).2.2 _
        (fun _ i => rankSet_mem.mp (mem_filter.mp i).1) (fun _ i => (mem_filter.mp i).2)
    apply le_trans (sum_le_sum hp)
    rw [sum_const,nsmul_eq_mul,flag_size _ _ bot_le,finrank_bot,finrank_top,vdim]
  apply le_trans (sum_le_sum per)
  have c15 : (dirs V).card = 15 := by
    have h (X : Type) [AddCommGroup X] [Fintype X] :
        (dirs X).card = Fintype.card X - 1 := by
      rw [dirs,card_erase_of_mem (mem_univ _),card_univ]
    rw [h,cardF,vdim]; decide
  rw [sum_const,nsmul_eq_mul,c15,Nat.cast_ofNat,mul_assoc]

def flagG := flatsFee 3 (fun _ _ => 1)
def flagP := flatsFee 2 planeFee

theorem directed_gp (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (long : RankOneFourteen c) :
    bill b c flagG ≤ 225 ∧ bill b c flagP ≤ 1050 := by
  constructor
  · refine all_flats e 3 (by decide) (fun _ _ => 1) (by intros; decide) 1 ?_
    intro u nu P d T rank fit
    have cnt : T.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have wx := (test_budget e x).1
      have wy := (test_budget e y).1
      rw [rank _ hx] at wx
      rw [rank _ hy] at wy
      exact unique_three pb n low nu d (fit _ hx) (fit _ hy) wx wy
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast cnt
  exact all_flats e 2 (by decide) planeFee fee_nonneg 2
    (fun _ nu _ d T r fit => plane_sum e n pb low long nu d T r fit)

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed Light
open scoped Classical
open Finset

-- GlobalNeighbours
/-! Add the two directional counts at each rank-three matrix. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v : V} {P : Flats}

def incident (w d : ℕ) : ℤ := ((w : ℤ) - 11) * (2^d-1)

def admissible (w d : ℕ) : Prop :=
  (d = 3 → w ≤ 15) ∧ (d = 4 → w ≤ 13)

instance (w d : ℕ) : Decidable (admissible w d) := by unfold admissible; infer_instance

set_option maxHeartbeats 3000000 in
theorem comparison : ∀ w : Fin 43, ∀ d h : Fin 5,
    12 ≤ w.val → 20 ≤ d.val + h.val + w.val →
    admissible w.val d.val → admissible w.val h.val →
    G w.val ≤ flagG w.val d.val + flagG w.val h.val ∧
    P4 w.val ≤ flagP w.val d.val + flagP w.val h.val ∧
    charge3 w.val ≤ incident w.val d.val + incident w.val h.val := by decide +kernel

theorem local_compare (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (r : rk x = 3) :
    let w := weight c x
    let l := depth a c x
    let j := depth b c x
    G w ≤ flagG w l + flagG w j ∧ P4 w ≤ flagP w l + flagP w j ∧
    charge3 w ≤ incident w l + incident w j := by
  have right := range_length e n pb r
  have left : depth a c x ≤ 4 ∧ admissible (weight c x) (depth a c x) := by
    have m := behind e (off_fit a (supp c x)) (fits c x) (fun _ z => mem_compl.mp z)
    change height (away a (supp c x)) + rk x ≤ 4 at m
    have q := line_bounds pa (off_fit a (supp c x)) (by omega)
    rw [card_compl] at q
    have t := test_budget e x
    dsimp only at t
    unfold admissible depth weight
    omega
  have top := (card_le_univ (supp c x)).trans n
  have t := test_budget e x
  dsimp only at t
  rw [r] at t
  exact comparison ⟨_,Nat.lt_succ_of_le top⟩ ⟨_,Nat.lt_succ_of_le left.1⟩
    ⟨_,Nat.lt_succ_of_le right.1⟩ t.1 (by dsimp; unfold depth; unfold weight at t; omega)
    left.2 right.2

theorem add_bill (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) :
    massAt c 3 G ≤ bill a c flagG + bill b c flagG ∧
    massAt c 3 P4 ≤ bill a c flagP + bill b c flagP ∧
    massAt c 3 charge3 ≤ bill a c incident + bill b c incident := by
  simp only [at_rankSet,bill,← sum_add_distrib]
  exact ⟨sum_le_sum fun x m => (local_compare e n pa pb (rankSet_mem.mp m)).1,
    sum_le_sum fun x m => (local_compare e n pa pb (rankSet_mem.mp m)).2.1,
    sum_le_sum fun x m => (local_compare e n pa pb (rankSet_mem.mp m)).2.2⟩

theorem bill_flip (b c : M →ₗ[F] (I → F)) (h : ℕ → ℕ → ℤ) :
    bill (b.comp transpose4) (c.comp transpose4) h = bill b c h := by
  let eq : M ≃ M := ⟨transpose4,transpose4,fun _ => rfl,fun _ => rfl⟩
  have r (x : M) : rk (eq x) = rk x := by
    rw [← height_line x]
    unfold rk height
    rw [rev_line]
    rfl
  simp only [bill,rankSet,sum_filter]
  rw [← Equiv.sum_comp eq]
  apply sum_congr rfl
  intro x _
  have support : supp (c.comp transpose4) (eq x) = supp c x := rfl
  simp only [r,weight,depth,support,flip_dim]
  rfl

theorem local_gp (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (low : MinimumEight c)
    (long : RankOneFourteen c) :
    massAt c 3 G ≤ 450 ∧ massAt c 3 P4 ≤ 2100 := by
  have opp : RankOneFourteen (c.comp transpose4) := by
    intro u v nu nv
    have eq : transpose4 (ruling u v) = ruling v u := by ext; exact mul_comm _ _
    unfold weight supp ones
    simp only [LinearMap.comp_apply,eq]
    exact long v u nv nu
  have l := directed_gp e.reverse.cycle n (flip_profile pa) low.flip opp
  rw [bill_flip,bill_flip] at l
  have r := directed_gp e n pb low long
  have t := add_bill e n pa pb
  omega
end

-- GlobalCharge
/-! Exchange the rank-three count for a sum of local charges at rank-one words. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y : M} {u v : V} {P : Flats}

def CostAt (b c : M →ₗ[F] (I → F)) (f : ℕ → ℤ) : Prop :=
  ∀ y : M, rk y = 1 →
    (∑ x : M, if rk x = 3 ∧ x ∈ away c (supp b y) then (weight c x : ℤ) - 11 else 0) ≤
      f (weight b y)

theorem apart (b c : M →ₗ[F] (I → F)) (x y : M) :
    x ∈ away c (supp b y) ↔ y ∈ away b (supp c x) := by
  suffices h : ∀ (b c : M →ₗ[F] (I → F)) (x y : M),
      x ∈ away c (supp b y) → y ∈ away b (supp c x) from ⟨h _ _ _ _,h _ _ _ _⟩
  intro b c x y m
  refine away_iff.mpr fun i n => miss fun hi => ?_
  exact one_ne_zero ((mem_filter.mp n).2.symm.trans (away_iff.mp m i hi))

theorem incident_sum (b c : M →ₗ[F] (I → F)) (x : M)
    (only : ∀ y ∈ away b (supp c x), rk y ≤ 1) :
    incident (weight c x) (depth b c x) =
      ∑ y ∈ rankSet 1, if x ∈ away c (supp b y) then (weight c x : ℤ) - 11 else 0 := by
  let H := away b (supp c x)
  let S := univ.filter fun y : M => y ∈ H
  have eq : (rankSet 1).filter (fun y => x ∈ away c (supp b y)) = S.erase 0 := by
    ext y
    rw [mem_filter,rankSet_mem,apart,mem_erase]
    simp only [S,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨r,m⟩ => ⟨nz_of_one r,m⟩,
      fun ⟨n,m⟩ => ⟨le_antisymm (only y m) (InvPair.nz_rank n),m⟩⟩
  have mem : (0 : M) ∈ S := mem_filter.mpr ⟨mem_univ _,H.zero_mem⟩
  obtain ⟨t,h⟩ := binary_size H
  have cnt : S.card = 2 ^ depth b c x := by
    rw [Fintype.card_subtype] at h
    exact h
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_erase_of_mem mem,cnt,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),Nat.cast_pow,Nat.cast_ofNat,
    Nat.cast_one,mul_comm]
  rfl

theorem cost_bound (b c : M →ₗ[F] (I → F))
    (only : ∀ x, rk x = 3 → ∀ y ∈ away b (supp c x), rk y ≤ 1)
    (f : ℕ → ℤ) (bound : CostAt b c f) : bill b c incident ≤ massAt b 1 f := by
  rw [bill,sum_congr rfl (fun x m => incident_sum b c x (only x (rankSet_mem.mp m))),
    sum_comm,at_rankSet]
  apply sum_le_sum
  intro y hy
  have k := bound y (rankSet_mem.mp hy)
  simp only [rankSet,sum_filter]
  simpa only [ite_and] using k

theorem local_s (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (f : ℕ → ℤ)
    (ha : CostAt a c f) (hb : CostAt b c f) :
    massAt c 3 charge3 ≤ massAt a 1 f + massAt b 1 f := by
  apply le_trans (add_bill e n pa pb).2.2
  refine add_le_add (cost_bound a c ?_ f ha) (cost_bound b c ?_ f hb)
  · intro x rx y my
    have m := behind e (off_fit a (supp c x)) (fits c x) (fun _ z => mem_compl.mp z)
    change height (away a (supp c x)) + rk x ≤ 4 at m
    rw [← height_line]
    exact (height_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr my)).trans (by omega)
  intro x rx y my
  exact (width_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr my)).trans (width_one e rx)
end

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

-- GlobalLocal
/-! A local charge on rank-three partners from the rank-two savings. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {y : M}

/-- Each possible coordinate is nonzero on at most half the space. -/
theorem space_weight (c : M →ₗ[F] (I → F)) (H : Space) [Fintype H]
    (s : Finset I) (off : ∀ x ∈ H, ∀ i ∉ s, c x i = 0) :
    2 * (∑ x : H, (weight c x.val : ℤ)) ≤ (s.card : ℤ) * Fintype.card H := by
  let l (i : I) : H →ₗ[F] F := (LinearMap.proj i).comp (c.domRestrict H)
  have row (x : H) : (weight c x.val : ℤ) = ∑ i ∈ s, if l i x = 1 then 1 else 0 := by
    rw [sum_boole]
    rw [Nat.cast_inj,weight]
    apply congrArg Finset.card
    ext i
    simp only [supp,ones,mem_filter,mem_univ,true_and]
    change c x.val i = 1 ↔ i ∈ s ∧ c x.val i = 1
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    by_contra j
    exact zero_ne_one ((off x x.property i j).symm.trans h)
  simp_rw [row]
  rw [sum_comm,mul_sum]
  have col (i : I) :
      2 * (∑ x : H, (if l i x = 1 then 1 else 0 : ℤ)) ≤ Fintype.card H := by
    rw [sum_boole]
    have h := RowEnd.card_active univ (l i)
    rw [lin_sum,card_univ] at h
    unfold RowEnd.active at h
    split at h <;> omega
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s:=s) (fun i _ => col i)

/-- The charge at a single point is bounded by its weight less eleven,
with the given correction on rank-two tests and one exception at zero. -/
private theorem local_point (e : Exact a b c) (low : RankOneFifteen c) (x : M) :
    (if rk x = 3 then (weight c x : ℤ) - 11 else 0) ≤
    (weight c x : ℤ) - 11 + (if rk x = 2 then max (0:ℤ) (11 - (weight c x : ℤ)) else 0)
      + (if x = 0 then 11 else 0) := by
  have base := (test_budget e x).1
  have one : rk x = 1 → 15 ≤ weight c x := by
    intro h
    obtain ⟨u,v,nu,nv,rfl⟩ := factor_one h
    exact low u v nu nv
  by_cases z : x = 0
  · split_ifs <;> omega
  have nz := InvPair.nz_rank z
  by_cases r : rk x = 1
  · have := one r
    split_ifs <;> omega
  split_ifs <;> omega

private theorem local_space (e : Exact a b c) (low : RankOneFifteen c)
    (H : Space) [Fintype H] (s : Finset I) (off : ∀ x ∈ H, ∀ i ∉ s, c x i = 0)
    (w : ℕ) (size : s.card + w ≤ 42) (d : finrank F H ≤ 6)
    (t : ℤ) (save : (∑ x : H, if rk x.val = 2 then max (0:ℤ)
      (11 - (weight c x.val : ℤ)) else 0) ≤ t) :
    (∑ x : H, if rk x.val = 3 then (weight c x.val : ℤ) - 11 else 0) ≤
      11 + t + 32 * max 0 (20 - (w:ℤ)) := by
  have wt := space_weight c H s off
  have sm := sum_le_sum (s := univ) (fun (x : H) _ => local_point e low x.val)
  have zero (x : H) : x.val = 0 ↔ x = 0 := Submodule.coe_eq_zero
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    zero,sum_ite_eq',mem_univ,ite_true] at sm
  have bound : (Fintype.card H : ℤ) ≤ 64 := by
    have b := Nat.pow_le_pow_right (show 0 < 2 by decide) d
    rw [cardF]
    exact_mod_cast b
  have q : ((s.card : ℤ)-22)*Fintype.card H ≤ max 0 (20-(w:ℤ))*64 := by
    apply mul_le_mul _ bound (by positivity) (le_max_left _ _)
    omega
  rw [sub_mul] at q
  omega

/-- Use the dimension and savings hypotheses only when a rank-three partner exists. -/
theorem local_bound {r : M →ₗ[F] (I → F)} (e : Exact a r c) (n : Fintype.card I ≤ 42)
    (low : RankOneFifteen c) (t : ℤ) (ht : 0 ≤ t) (y : M)
    (h : (∃ x ∈ away c (supp b y), rk x = 3) →
      finrank F (away c (supp b y)) ≤ 6 ∧
      (∑ x : away c (supp b y), if rk x.val = 2 then
        max (0:ℤ) (11 - (weight c x.val : ℤ)) else 0) ≤ t) :
    (∑ x : M, if rk x = 3 ∧ x ∈ away c (supp b y) then
      (weight c x : ℤ) - 11 else 0) ≤ rate t (weight b y) := by
  let H := away c (supp b y)
  let s := (supp b y)ᶜ
  by_cases partner : ∃ x ∈ H, rk x = 3
  · obtain ⟨d,save⟩ := h partner
    have off : ∀ x ∈ H, ∀ i ∉ s, c x i = 0 := by
      intro x hx i hi
      exact away_iff.mp hx i (by simpa [s] using hi)
    have size : s.card + weight b y ≤ 42 := (card_compl_add_card (supp b y)).trans_le n
    obtain ⟨x,hx,r⟩ := partner
    have inc : supp c x ⊆ s := by
      intro i hi
      by_contra j
      exact zero_ne_one ((off x hx i j).symm.trans (mem_filter.mp hi).2)
    have cp := card_le_card inc
    have w := (test_budget e x).1
    change weight c x ≤ s.card at cp
    have short : weight b y ≤ 30 := by omega
    rw [rate,ite_eq_left short]
    refine le_trans (le_of_eq ?_) (local_space e low H s off _ size d t save)
    rw [← sum_subtype (p:=fun z : M => z ∈ H) (univ.filter fun z => z ∈ H)
      (by simp) (fun z => if rk z = 3 then (weight c z : ℤ) - 11 else 0),sum_filter]
    refine sum_congr rfl fun z _ => ?_
    change (if rk z = 3 ∧ z ∈ H then _ else _) = _
    split_ifs <;> tauto
  · rw [sum_eq_zero]
    · unfold rate
      split <;> omega
    intro x _
    split
    · next h => exact (partner ⟨x,h.2,h.1⟩).elim
    rfl
end

-- LocalEnd
/-! The two local conclusions at fourteen and above, sufficient for the global contradiction. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {t : ℤ}

/-- A bound on one neighbour of each rank-one word of weight fourteen. -/
def FourteenCut (b c : M →ₗ[F] (I → F)) : Prop :=
  ∀ y : M, rk y = 1 → weight b y = 14 → finrank F (away c (supp b y)) ≤ 6

/-- With the higher minimum we need only the neighbours with rank-three partners. -/
def SixSmall (b c : M →ₗ[F] (I → F)) (t : ℤ) : Prop :=
  ∀ y : M, rk y = 1 → (∃ x ∈ away c (supp b y), rk x = 3) →
    finrank F (away c (supp b y)) ≤ 6 ∧
    (∑ x : away c (supp b y), if rk x.val = 2 then
        max (0:ℤ) (11 - (weight c x.val : ℤ)) else 0) ≤ t

def EndPair (b c : M →ₗ[F] (I → F)) (t : ℤ) : Prop :=
  FourteenCut b c ∧ (RankOneFifteen b → RankOneFifteen c → SixSmall b c t)

theorem next_slot (e : Exact a b c) (mc : RankOneFourteen c)
    (la : FourteenCut c a) (lb : FourteenCut c b) : RankOneFifteen c := by
  intro u v nu nv
  have low := mc u v nu nv
  by_contra! bad
  have at14 : weight c (ruling u v) = 14 := by omega
  have nz : ruling u v ≠ 0 := by
    intro h
    simp [weight,supp,ones,h] at at14
  have r := (InvPair.nz_rank nz).antisymm (simple_bound (u:=u) nv)
  have ha := la _ r.symm at14
  have hb := lb _ r.symm at14
  have k := test_budget e (ruling u v)
  dsimp only at k
  omega

theorem combine_s (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b)
    (mc : RankOneFifteen c) (ht : 0 ≤ t)
    (ca : SixSmall a c t) (cb : SixSmall b c t) :
    massAt c 3 charge3 ≤ massAt a 1 (rate t) + massAt b 1 (rate t) :=
  local_s e n pa pb (rate t) (fun y r => local_bound e n mc t ht y (ca y r))
    (fun y r => local_bound e n mc t ht y (cb y r))

theorem no_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (pc : Profile23 c)
    (la : MinimumEight a) (lb : MinimumEight b) (lc : MinimumEight c)
    (ma : RankOneFourteen a) (mb : RankOneFourteen b) (mc : RankOneFourteen c)
    (ht : t = allowance a b c)
    (ab : EndPair a b t) (ac : EndPair a c t) (ba : EndPair b a t)
    (bc : EndPair b c t) (ca : EndPair c a t) (cb : EndPair c b t) : False := by
  have x := next_slot e.cycle ma ab.1 ac.1
  have y := next_slot e.cycle.cycle mb bc.1 ba.1
  have z := next_slot e mc ca.1 cb.1
  have pos : 0 ≤ t := by rw [ht,allowance]; split <;> decide
  have h := local_gp e n pa pb lc mc
  have i := local_gp e.cycle n pb pc la ma
  have j := local_gp e.cycle.cycle n pc pa lb mb
  exact finish e n x y z (by omega) (by omega) t ht
    (combine_s e.cycle n pb pc x pos (ba.2 y x) (ca.2 z x))
    (combine_s e.cycle.cycle n pc pa y pos (cb.2 z y) (ab.2 x y))
    (combine_s e n pa pb z pos (ac.2 x z) (bc.2 y z))
end

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.ShortPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light

-- ShortPair
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y z : M} {u v : V}

theorem columns (e : Exact a b c) (rx : rk x = 2)
    (fx : finrank F (away a (supp c x)) = 8) :
    away a (supp c x) = (pack (lineOf x)).range := by
  have sm := packed_off e.cycle.cycle (fits c x)
  apply Submodule.eq_of_le_of_finrank_eq sm
  apply le_antisymm (Submodule.finrank_mono sm)
  apply le_trans (LinearMap.finrank_range_le _)
  rw [fx]
  simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  have h := dims (lineOf x)
  change rk x + _ = _ at h
  omega

theorem separate (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (rx : rk x = 2) (rz : rk z = 2)
    (fx : finrank F (away a (supp c x)) = 8)
    (fz : finrank F (away a (supp c z)) = 8)
    (far : 27 ≤ weight c x + weight c z + weight c (x+z)) :
    Disjoint (nullPlane x) (nullPlane z) := by
  let s := supp c x ∪ supp c z
  have pair := pair_hits (c:=c) (x:=x) (y:=z) (s:=s)
    (fun _ t => miss fun m => t (Finset.mem_union_left _ m))
    (fun _ t => miss fun m => t (Finset.mem_union_right _ m))
  apply Submodule.disjoint_def.mpr
  intro p hx hz
  by_contra np
  have col {t : M} (r : rk t = 2) (f : finrank F (away a (supp c t)) = 8)
      (k : p ∈ nullPlane t) (w : V) : imageRuling p w ∈ away a (supp c t) := by
    rw [columns e r f,pack_columns]
    intro j
    rw [show (fun i => imageRuling p w i j) = w j • p from by ext; exact mul_comm _ _]
    exact Submodule.smul_mem _ (w j) k
  have fit (w : (⊤ : Submodule F V)) : onSet sᶜ ((a.comp (imageRuling p)) w.val) := by
    intro i l
    have hi : i ∈ s := by simpa using l
    rcases Finset.mem_union.mp hi with h|h
    · exact away_iff.mp (col rx fx hx w.val) i h
    exact away_iff.mp (col rz fz hz w.val) i h
  have t := (pa p np).2.2.2 ⊤ (by rw [finrank_top,vdim]) sᶜ fit
  rw [Finset.card_compl] at t
  omega

theorem disjoint (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (ind : IndependentPairs a b)
    (rx : rk x = 2) (rz : rk z = 2)
    (fx : finrank F (away a (supp c x)) = 8)
    (fz : finrank F (away a (supp c z)) = 8)
    (far : 27 ≤ weight c x + weight c z + weight c (x+z)) :
    Disjoint (supp c x) (supp c z) := by
  have d := separate e n pa rx rz fx fz far
  let G := away a (supp c x)
  let H := away a (supp c z)
  have g : Disjoint G H := by
    apply Submodule.disjoint_def.mpr
    intro y mx mz
    unfold G at mx
    unfold H at mz
    rw [columns e rx fx,pack_columns] at mx
    rw [columns e rz fz,pack_columns] at mz
    ext i j
    exact congrFun (Submodule.disjoint_def.mp d _ (mx j) (mz j)) i
  have both : G ⊔ H = ⊤ := by
    have t := Submodule.finrank_sup_add_finrank_inf_eq G H
    rw [g.eq_bot,finrank_bot,show finrank F G = 8 from fx,
      show finrank F H = 8 from fz] at t
    apply Submodule.eq_top_of_finrank_eq
    rw [show finrank F M = 16 by simp [M,Mat,finrank_pi_fintype]]
    omega
  apply Finset.disjoint_left.mpr
  intro i h k
  obtain ⟨y,ny⟩ := (ind.live i).1
  obtain ⟨r,mr,t,mt,rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ G ⊔ H by rw [both]; exact Submodule.mem_top)
  exact ny (by rw [map_add,Pi.add_apply,away_iff.mp mr i h,away_iff.mp mt i k,add_zero])

theorem far_of_visible (e : Exact a b c)
    (low : MinimumEight c) (one : RankOneFourteen c) (nv : v ≠ 0)
    (mx : x ∈ neighbour b c u v) (mz : z ∈ neighbour b c u v)
    (wx : 9 ≤ weight c x) (wz : 9 ≤ weight c z)
    (h : hidden b c u (x+z) ≠ ⊤) :
    27 ≤ weight c x + weight c z + weight c (x+z) := by
  have nz : x+z ≠ 0 := by
    intro l
    rw [l] at h
    apply h
    apply top_unique
    intro w _
    apply LinearMap.mem_ker.mpr
    ext i
    have a := (Finset.mem_filter.mp i.property).2
    rw [map_zero] at a
    exact (zero_ne_one a).elim
  have d := weight_low low nz
  by_contra! bad
  have r := InvPair.nz_rank nz
  have t := test_budget e (x+z)
  dsimp only at t
  have r2 : rk (x+z) = 2 := by
    by_contra ne
    obtain ⟨p,q,np,nq,eq⟩ := factor_one (x:=x+z) (by omega)
    have hi := one p q np nq
    rw [← eq] at hi
    omega
  exact h (eight_full e nv (Submodule.add_mem _ mx mz) r2 (by omega))

theorem visible_of_hidden (h : hidden b c u x ≠ hidden b c u z) :
    hidden b c u (x+z) ≠ ⊤ := by
  intro top
  apply h
  have le {p q : M} (t : hidden b c u (p+q) = ⊤) :
      hidden b c u p ≤ hidden b c u q := by
    intro y m
    apply LinearMap.mem_ker.mpr
    ext i
    have a := (Finset.mem_filter.mp i.property).2
    by_cases l : c p i.val = 1
    · exact congrFun (LinearMap.mem_ker.mp m)
        ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩⟩
    have sy : y ∈ hidden b c u (p+q) := by rw [t]; trivial
    have qy : i.val ∈ supp c (p+q) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [map_add,Pi.add_apply,(binary_scalar _).resolve_right l,zero_add,a]⟩
    exact congrFun (LinearMap.mem_ker.mp sy) ⟨i.val,qy⟩
  exact le_antisymm (le top) (le (by rwa [add_comm]))

theorem disjoint_short (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (ind : IndependentPairs a b)
    (low : MinimumEight c) (one : RankOneFourteen c) (nv : v ≠ 0)
    (mx : x ∈ neighbour b c u v) (mz : z ∈ neighbour b c u v)
    (rx : rk x = 2) (rz : rk z = 2)
    (fx : finrank F (away a (supp c x)) = 8)
    (fz : finrank F (away a (supp c z)) = 8)
    (wx : 9 ≤ weight c x) (wz : 9 ≤ weight c z)
    (ne : x ≠ z)
    (diff : hidden b c u x ≠ hidden b c u z ∨ 10 ≤ weight c x ∨ 10 ≤ weight c z) :
    Disjoint (supp c x) (supp c z) := by
  apply disjoint e n pa ind rx rz fx fz
  rcases diff with h|h
  · exact far_of_visible e low one nv mx mz wx wz (visible_of_hidden h)
  have t := weight_low low ((Square.add_zero_iff x z).not.mpr ne)
  omega

theorem two_tens (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (ind : IndependentPairs a b) (low : MinimumEight c)
    (hy : 14 ≤ weight b y) (A : Finset M)
    (t : ∀ x ∈ A, rk x = 2 ∧ weight c x = 10 ∧
      finrank F (away a (supp c x)) = 8 ∧ x ∈ away c (supp b y)) :
    A.card ≤ 2 := by
  have dis (x) (mx : x ∈ A) (z) (mz : z ∈ A) (ne : x ≠ z) :
      Disjoint (supp c x) (supp c z) := by
    obtain ⟨rx,wx,fx,_⟩ := t x mx
    obtain ⟨rz,wz,fz,_⟩ := t z mz
    have w := weight_low low ((Square.add_zero_iff x z).not.mpr ne)
    exact disjoint e n pa ind rx rz fx fz (by omega)
  have diff : (A.biUnion (supp c)).card = ∑ x ∈ A, (supp c x).card :=
    Finset.card_biUnion (fun x mx z mz ne => dis x mx z mz ne)
  have sub : A.biUnion (supp c) ⊆ (supp b y)ᶜ := by
    intro i h
    obtain ⟨x,m,k⟩ := Finset.mem_biUnion.mp h
    apply Finset.mem_compl.mpr
    intro yes
    exact one_ne_zero ((Finset.mem_filter.mp k).2.symm.trans
      (away_iff.mp (t x m).2.2.2 i yes))
  have lim := Finset.card_le_card sub
  have row (x) (m : x ∈ A) : (supp c x).card = 10 := (t x m).2.1
  rw [diff,Finset.sum_eq_card_nsmul row,smul_eq_mul,Finset.card_compl] at lim
  unfold weight at hy
  omega
end

-- ShortExceptions
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {x y z : M} {u v : V}

/-- Away from any rank-one input, at most two rank-two words through ten
can miss only a plane in the ruling. -/
theorem tight_of_short (e : Exact a b c) (nv : v ≠ 0) (sx : Short b c u v x)
    (d : finrank F (hidden b c u x) ≤ 2) :
    weight c x = 10 ∧ finrank F (away a (supp c x)) = 8 ∧
      finrank F (hidden b c u x) = 2 := by
  have eq := exact_charge_right e.cycle.cycle (fits c x)
  rw [height_line,sx.rank] at eq
  have m := neighbour_mask e nv sx.mem
  have t := test_budget e x
  dsimp only at t
  rw [sx.rank] at t
  have sz := sx.size
  omega

theorem two_exceptions (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Profile23 a) (ind : IndependentPairs a b) (low : MinimumEight c)
    (nv : v ≠ 0) (hy : 14 ≤ weight b (ruling u v)) (A : Finset M)
    (t : ∀ x ∈ A, Short b c u v x ∧ finrank F (hidden b c u x) ≤ 2) :
    A.card ≤ 2 := by
  apply two_tens e n pa ind low hy
  intro x m
  obtain ⟨sx,d⟩ := t x m
  obtain ⟨w,r,_⟩ := tight_of_short e nv sx d
  exact ⟨sx.rank,w,r,sx.mem⟩
end

end Audit43.Binary.Eight.ShortPair
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Coverage Light
open Finset

-- RankFortyThree
/-! The starting inequalities and cyclic invariance of the allowance. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

/-- The starting hypotheses in a single slot. Cycling supplies the other two. -/
def Beginning : Prop :=
  ∀ (I : Type) [Fintype I] (a b c : M →ₗ[F] (I → F)), Exact a b c →
    Fintype.card I ≤ 42 → Shortest (Fintype.card I) → Start18 a ∧ RankOneEight a

theorem turn (a b c : M →ₗ[F] (I → F)) : allowance b c a = allowance a b c := by
  have h : allEven b c a ↔ allEven a b c :=
    ⟨fun ⟨x,y,z⟩ => ⟨z,x,y⟩,fun ⟨x,y,z⟩ => ⟨y,z,x⟩⟩
  unfold allowance
  simp only [h]
end

-- RulingSilent
/-! Subspaces missing the positions of a ruling subspace. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

def unseen (b c : M →ₗ[F] (I → F)) (u : V) (H : Flats) : Space :=
  ⨅ v : H, neighbour b c u v.val

theorem unseen_iff : x ∈ unseen b c u H ↔ H ≤ hidden b c u x := by
  rw [unseen,Submodule.mem_iInf]
  exact ⟨fun h v m => hidden_iff.mpr (h ⟨v,m⟩),fun h v => hidden_iff.mp (h v.property)⟩

theorem unseen_top : x ∈ unseen b c u ⊤ ↔ hidden b c u x = ⊤ := by
  rw [unseen_iff,top_le_iff]

theorem unseen_mono (p : P ≤ Q) : unseen b c u Q ≤ unseen b c u P :=
  fun _ m => unseen_iff.mpr (p.trans (unseen_iff.mp m))

theorem unseen_common : E ⊓ unseen b c u ⊤ ≤ E ⊓ unseen b c u P :=
  inf_le_inf_left _ (unseen_mono le_top)

theorem unseen_unique (m : x ∈ unseen b c u P) (d : finrank F P = 3)
    (z : x ∉ unseen b c u ⊤) : hidden b c u x = P := by
  have le := unseen_iff.mp m
  have lt := Submodule.finrank_lt_finrank_of_lt
    (lt_top_iff_ne_top.mpr (mt unseen_top.mpr z))
  rw [finrank_top,vdim] at lt
  exact (Submodule.eq_of_le_of_finrank_eq le (le_antisymm (Submodule.finrank_mono le)
    ((Nat.le_of_lt_succ lt).trans d.ge))).symm
end

-- RulingPool
/-! A word grouped by a triple meets just one nonzero label of the ruling. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]

variable {a b c : M →ₗ[F] (I → F)} {x y : M} {u v : V} {H P Q : Flats} {E : Space}

def labelKer (b : M →ₗ[F] (I → F)) (u : V) (i : I) : Flats :=
  ((LinearMap.proj i).comp (b.comp (ruling u))).ker

omit [Fintype I] in
theorem label_hit {i : I} : v ∈ labelKer b u i ↔ b (ruling u v) i = 0 :=
  LinearMap.mem_ker

theorem unseen_labels : x ∈ unseen b c u H ↔
    ∀ i, c x i ≠ 0 → H ≤ labelKer b u i := by
  rw [unseen_iff]
  constructor
  · intro t i h v hv
    apply label_hit.mpr
    by_contra nz
    exact h (away_iff.mp (hidden_iff.mp (t hv)) i
      (mem_filter.mpr ⟨mem_univ _,(binary_scalar _).resolve_left nz⟩))
  intro t v hv
  apply hidden_iff.mpr
  apply away_iff.mpr
  intro i hi
  by_contra nz
  exact one_ne_zero ((mem_filter.mp hi).2.symm.trans (label_hit.mp (t i nz hv)))

def pooled (b c : M →ₗ[F] (I → F)) (u : V) (L : Finset Flats) : Space where
  carrier := {x | ∀ i, c x i ≠ 0 → labelKer b u i = ⊤ ∨ labelKer b u i ∈ L}
  zero_mem' := by simp
  add_mem' := by
    intro x y mx my i h
    by_cases a : c x i = 0
    · exact my i (by simpa [map_add,a] using h)
    exact mx i a
  smul_mem' := by
    intro r x mx i h
    exact mx i (by intro q; simp [q] at h)

omit [Fintype I] in
theorem pooled_mono {L T : Finset Flats} (st : L ⊆ T) :
    pooled b c u L ≤ pooled b c u T :=
  fun _ m i h => (m i h).imp_right (@st _)

theorem pool_top {L : Finset Flats} : unseen b c u ⊤ ≤ pooled b c u L :=
  fun _ m i h => Or.inl (top_le_iff.mp (unseen_labels.mp m i h))

theorem pool_single (d : finrank F P = 3) {L : Finset Flats} (m : P ∈ L) :
    unseen b c u P ≤ pooled b c u L := by
  intro x hx i hi
  have le := unseen_labels.mp hx i hi
  by_cases q : labelKer b u i = ⊤
  · exact Or.inl q
  right
  have lt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr q)
  rw [finrank_top,vdim] at lt
  rwa [← Submodule.eq_of_le_of_finrank_eq le
    (le_antisymm (Submodule.finrank_mono le) ((Nat.le_of_lt_succ lt).trans d.ge))]

theorem pool_sep (d : finrank F P = 3) {L : Finset Flats} (m : P ∉ L) :
    pooled b c u L ⊓ unseen b c u P ≤ unseen b c u ⊤ := by
  intro x hx
  apply unseen_labels.mpr
  intro i h
  have a := hx.1 i h
  have t := pool_single (b:=b) (c:=c) (u:=u) d (mem_singleton_self P) hx.2 i h
  rw [mem_singleton] at t
  apply top_le_iff.mpr
  by_contra nz
  exact m ((t.resolve_left nz) ▸ a.resolve_left nz)

abbrev room (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (P : Flats) :=
  finrank F (E ⊓ unseen b c u P : Space)

theorem pooled_dim (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (L : Finset Flats)
    (good : ∀ P ∈ L, finrank F P = 3) :
    room b c u E ⊤ + (∑ P ∈ L, (room b c u E P - room b c u E ⊤)) ≤
      finrank F (E ⊓ pooled b c u L : Space) := by
  induction L using Finset.induction_on with
  | empty =>
    rw [sum_empty,add_zero]
    exact Submodule.finrank_mono (inf_le_inf_left _ pool_top)
  | @insert P L m ih =>
    have d := good P (mem_insert_self _ _)
    have a := ih (fun Q r => good Q (mem_insert_of_mem r))
    have lt : (E ⊓ pooled b c u L) ⊓ (E ⊓ unseen b c u P) ≤ E ⊓ unseen b c u ⊤ :=
      fun _ h => ⟨h.1.1, pool_sep d m ⟨h.1.2,h.2.2⟩⟩
    have gt : (E ⊓ pooled b c u L) ⊔ (E ⊓ unseen b c u P) ≤
        E ⊓ pooled b c u (insert P L) :=
      sup_le (inf_le_inf_left _ (pooled_mono (subset_insert P L)))
        (inf_le_inf_left _ (pool_single d (mem_insert_self _ _)))
    have j := Submodule.finrank_sup_add_finrank_inf_eq
      (E ⊓ pooled b c u L) (E ⊓ unseen b c u P)
    have k := Submodule.finrank_mono lt
    have h := Submodule.finrank_mono gt
    have g : room b c u E ⊤ ≤ room b c u E P := Submodule.finrank_mono unseen_common
    rw [sum_insert m]
    unfold room at *
    omega

/-- The triple groups are independent modulo the common kernel, (151). -/
theorem room_sum (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (L : Finset Flats)
    (good : ∀ P ∈ L, finrank F P = 3) :
    room b c u E ⊤ + (∑ P ∈ L, (room b c u E P - room b c u E ⊤)) ≤ finrank F E :=
  (pooled_dim b c u E L good).trans (Submodule.finrank_mono (show (E ⊓ pooled b c u L : Space) ≤ E from inf_le_left))
end

end Audit43.Binary.Eight.Global
end

-- GlobalDeficit
/-! The rank-two and rank-three losses against rounded weights. -/
noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Finset Light

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {x : M} {E H : Space}

def deficit (c : M →ₗ[F] (I → F)) (x : M) : ℕ :=
  (if rk x = 3 then 9 else if rk x = 2 then 6 else 0) - (weight c x + 1) / 2

def testSet (E : Space) : Finset M := univ.filter fun x => x ∈ E

@[simp] theorem mem_testSet : x ∈ testSet E ↔ x ∈ E := by simp [testSet]

theorem testSet_mono (sub : H ≤ E) : testSet H ⊆ testSet E :=
  fun _ hx => mem_testSet.mpr (sub (mem_testSet.mp hx))

theorem testSet_card (E : Space) : (testSet E).card = 2 ^ finrank F E := by
  rw [← cardF E,Fintype.card_subtype]
  rfl

theorem deficit_charge (lo : RankOneFourteen c) (nx : x ≠ 0) (r : rk x ≤ 3) :
    6 + (if rk x = 3 then 3 else 0) ≤ (weight c x + 1) / 2 + deficit c x := by
  have nz := InvPair.nz_rank nx
  have one : rk x = 1 → 14 ≤ weight c x := by
    intro h
    obtain ⟨u,v,nu,nv,rfl⟩ := factor_one h
    exact lo u v nu nv
  unfold deficit
  by_cases h : rk x = 1
  · have := one h
    split_ifs <;> omega
  split_ifs <;> omega

theorem deficit_eight (lo : RankOneFourteen c) (r : rk x ≤ 2) (w : weight c x = 8) :
    deficit c x = 2 := by
  have nx : x ≠ 0 := by intro z; simp [weight,supp,ones,z] at w
  have d := deficit_charge lo nx (by omega)
  unfold deficit at *
  split_ifs at * <;> omega

end Audit43.Binary.Eight.Global
end

noncomputable section
namespace Audit43.Binary.Eight.Global
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Light

-- RigidFifteen
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {Q R : Submodule F V} {x y z : M} {S : Finset I}

/-- Count the hits over an entire space, including zero. -/
theorem twice_total (fit : Fits c H S) [Fintype H] :
    2 * ∑ x : H, weight c x.val ≤ S.card * Fintype.card H := by
  have bit (i : I) (_ : i ∈ S) :
      2 * ∑ x : H, one (c x.val i) ≤ Fintype.card H := by
    let l : H →ₗ[F] F := (LinearMap.proj i).comp (c.domRestrict H)
    have t := weighted_bit (fun _ => 1) l
    simp only [walsh,one_mul,lin_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at t
    change 2 * ∑ x : H, one (l x) ≤ Fintype.card H
    rw [← Nat.cast_le (α:=ℤ), Nat.cast_mul, Nat.cast_sum]
    split at t <;> omega
  have row (x : H) : weight c x.val = ∑ i ∈ S, one (c x.val i) :=
    support_sum (fit _ x.property)
  simp_rw [row]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact (Finset.sum_le_sum bit).trans_eq (by rw [Finset.sum_const,smul_eq_mul])

/-- If the eights lie in a space of dimension at most two, then a
three-dimensional shortening on at most fifteen positions is forced to
have the weight distribution 1 + 3 z^8 + 4 z^9. -/
theorem rigid_fifteen (low : MinimumEight c)
    (sub : Z ≤ H) (small : finrank F Z ≤ 2)
    (fit : Fits c H S) (size : S.card ≤ 15)
    (tight : ∀ x ∈ H, weight c x = 8 → x ∈ Z)
    (big : 3 ≤ finrank F H) :
    finrank F H = 3 ∧ finrank F Z = 2 ∧ S.card = 15 ∧
    ∀ x ∈ H, x ∉ Z → weight c x = 9 := by
  obtain ⟨instH,ch⟩ := binary_size H
  obtain ⟨instZ,cz⟩ := binary_size Z
  let cost (x : H) := weight c x.val + (if x.val ∈ Z then 1 else 0) +
      (if x = 0 then 8 else 0)
  have lo (x : H) (_ : x ∈ Finset.univ) : 9 ≤ cost x := by
    by_cases n : x = 0
    · simp [cost,n]
    have nx : x.val ≠ 0 := fun h => n (Subtype.ext h)
    have t := weight_low low nx
    by_cases m : x.val ∈ Z
    · simp only [cost,ite_eq_left m,ite_eq_right n]
      omega
    have k := mt (tight x.val x.property) m
    simp only [cost,ite_eq_right m,ite_eq_right n]
    omega
  have card : (Finset.univ.filter (fun x : H => x.val ∈ Z)).card = Fintype.card Z := by
    rw [← Finset.card_univ]
    symm
    exact Finset.card_bij (fun x _ => (⟨x.val,sub x.property⟩ : H))
      (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩)
      (fun _ _ _ _ eq => Subtype.ext (congrArg (fun x : H => x.val) eq))
      (fun x m => ⟨⟨x.val,(Finset.mem_filter.mp m).2⟩,Finset.mem_univ _,rfl⟩)
  have total : ∑ x : H, cost x = (∑ x : H, weight c x.val) + Fintype.card Z + 8 := by
    simp only [cost,Finset.sum_add_distrib,Finset.sum_boole,card,Nat.cast_id]
    simp
  have a := Finset.sum_le_sum lo
  rw [total,Finset.sum_const,Finset.card_univ,smul_eq_mul] at a
  have b := twice_total fit
  have bound := b.trans (Nat.mul_le_mul_right _ size)
  have hh : 8 ≤ Fintype.card H := by rw [ch]; exact Nat.pow_le_pow_right (show 2 > 0 by decide) big
  have hz : Fintype.card Z ≤ 4 := by rw [cz]; exact Nat.pow_le_pow_right (show 2 > 0 by decide) small
  have eh : Fintype.card H = 8 := by omega
  have ez : Fintype.card Z = 4 := by omega
  have dh : finrank F H = 3 := le_antisymm
    ((Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (by rw [← ch,eh])) big
  have dz : finrank F Z = 2 := le_antisymm small
    ((Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp (by rw [← cz,ez]))
  rw [eh] at b
  refine ⟨dh,dz,by omega,?_⟩
  have each := (Finset.sum_eq_sum_iff_of_le lo).mp (by
    rw [total,Finset.sum_const,Finset.card_univ,smul_eq_mul]; omega)
  intro x hx nx
  have nz : (⟨x,hx⟩ : H) ≠ 0 := fun eq => nx (by
    rw [show x = 0 from congrArg (fun t : H => t.val) eq]
    exact Submodule.zero_mem _)
  have l := each ⟨x,hx⟩ (Finset.mem_univ _)
  simpa [cost,nx,nz] using l.symm
end

-- UnseenThree
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H Z E : Space} {u v : V} {Q R : Submodule F V} {x y z : M} {S : Finset I}

/-- Count the ordinary positions available to a group of words. -/
theorem unseen_positions (b c : M →ₗ[F] (I → F)) (u : V) (E : Space) (Q : Flats) :
    ∃ S : Finset I, Fits c (E ⊓ unseen b c u Q : Space) S ∧
      ∀ p : Q, onSet Sᶜ ((b.comp (ruling u)) p.val) := by
  let S := Finset.univ.filter (fun i => ∀ p : Q, b (ruling u p.val) i = 0)
  refine ⟨S,?_,?_⟩
  · intro x hx i hi
    apply miss
    intro m
    apply hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun p => ?_⟩
    have lp := unseen_iff.mp hx.2 p.property
    exact congrFun (LinearMap.mem_ker.mp lp) ⟨i,m⟩
  intro p i l
  exact (Finset.mem_filter.mp (show i ∈ S by simpa using l)).2 p

theorem immediate_size (low : MinimumEight c) (fit : Fits c H S) [Fintype H] :
    16 * (Fintype.card H - 1) ≤ S.card * Fintype.card H := by
  have lo (x : H) (_ : x ∈ Finset.univ) :
      8 ≤ weight c x.val + (if x = 0 then 8 else 0) := by
    by_cases h : x = 0
    · simp [h]
    have k := weight_low low (x:=x.val) (fun p => h (Subtype.ext p))
    simpa [h] using k
  have t := Finset.sum_le_sum lo
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Finset.sum_add_distrib] at t
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at t
  have h := twice_total fit
  omega

theorem unseen_two (n : Fintype.card I ≤ 42) (pb : Profile23 b)
    (low : MinimumEight c) (nu : u ≠ 0) (E : Space) :
    finrank F (E ⊓ unseen b c u ⊤ : Space) ≤ 2 := by
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E ⊤
  have cover := (pb u nu).1.2.2 ⊤ (by rw [finrank_top,vdim]) Sᶜ f
  rw [Finset.card_compl] at cover
  obtain ⟨inst,sz⟩ := binary_size (E ⊓ unseen b c u ⊤ : Space)
  have count := (immediate_size low fit).trans
    (Nat.mul_le_mul_right _ (show S.card ≤ 13 by omega))
  by_contra! bad
  have large := Nat.pow_le_pow_right (show 2 > 0 by decide)
    (show 3 ≤ finrank F (E ⊓ unseen b c u ⊤ : Space) by omega)
  omega

theorem unseen_line (n : Fintype.card I ≤ 42) (pb : Profile23 b)
    (low : MinimumEight c) (nu : u ≠ 0) (nv : v ≠ 0)
    (w : weight b (ruling u v) = 14) (E : Space) :
    finrank F (E ⊓ unseen b c u ⊤ : Space) ≤ 1 := by
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E ⊤
  have cover := (residual_bound (pb u nu).1.1 nv (Submodule.mem_top) f).2
    (by rw [finrank_top,vdim])
  have wt : (ones (b.comp (ruling u)) Finset.univ v).card = 14 := w
  rw [wt,Finset.card_compl] at cover
  obtain ⟨inst,sz⟩ := binary_size (E ⊓ unseen b c u ⊤ : Space)
  have count := (immediate_size low fit).trans
    (Nat.mul_le_mul_right _ (show S.card ≤ 11 by omega))
  by_contra! bad
  have large := Nat.pow_le_pow_right (show 2 > 0 by decide)
    (show 2 ≤ finrank F (E ⊓ unseen b c u ⊤ : Space) by omega)
  omega

theorem rank_short (e : Exact a b c) (one : RankOneFourteen c)
    (nx : x ≠ 0) (wx : weight c x ≤ 9) : rk x = 2 := by
  have d := InvPair.nz_rank nx
  have r := test_budget e x
  dsimp only at r
  by_contra ne
  obtain ⟨u,v,nu,nv,h⟩ := factor_one (x:=x) (by omega)
  have hi := one u v nu nv
  rw [← h] at hi
  omega

theorem unseen_eight (e : Exact a b c) (one : RankOneFourteen c) (nv : v ≠ 0)
    (mx : x ∈ neighbour b c u v) (w : weight c x = 8) : x ∈ unseen b c u ⊤ := by
  have nx : x ≠ 0 := by
    intro z
    have zero : supp c x = ∅ := by ext; simp [supp,ones,z]
    unfold weight at w
    rw [zero,Finset.card_empty] at w
    contradiction
  exact unseen_top.mpr (eight_full e nv mx (rank_short e one nx (by omega)) w)

theorem unseen_rigid (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (d : finrank F Q = 3) (big : 3 ≤ finrank F (E ⊓ unseen b c u Q : Space)) :
    finrank F (E ⊓ unseen b c u Q : Space) = 3 ∧ finrank F (E ⊓ unseen b c u ⊤ : Space) = 2 ∧
    ∀ x ∈ E ⊓ unseen b c u Q, x ∉ E ⊓ unseen b c u ⊤ → weight c x = 9 := by
  obtain ⟨S,fit,f⟩ := unseen_positions b c u E Q
  have cover := (pb u nu).1.2.1 Q d Sᶜ f
  rw [Finset.card_compl] at cover
  have cap := unseen_two n pb low nu E
  have tight (x) (m : x ∈ E ⊓ unseen b c u Q) (w : weight c x = 8) :
      x ∈ E ⊓ unseen b c u ⊤ := by
    exact ⟨m.1,unseen_eight e one nv (inc m.1) w⟩
  obtain ⟨a,b,_,out⟩ := rigid_fifteen low unseen_common cap fit (by omega) tight big
  exact ⟨a,b,out⟩

theorem unseen_fourteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pb : Profile23 b) (low : MinimumEight c) (one : RankOneFourteen c)
    (nu : u ≠ 0) (nv : v ≠ 0) (inc : E ≤ neighbour b c u v)
    (w : weight b (ruling u v) = 14) (_mv : v ∈ Q) (d : finrank F Q = 3) :
    finrank F (E ⊓ unseen b c u Q : Space) ≤ 2 := by
  by_contra! big
  have h := (unseen_rigid e n pb low one nu nv inc d big).2.1
  have l := unseen_line n pb low nu nv w E
  omega
end

end Audit43.Binary.Eight.Global
end
