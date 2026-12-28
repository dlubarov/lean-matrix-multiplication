import BinaryMM.C13Ten

/-!
# 14. Character sums and chart bounds
-/

set_option autoImplicit false

-- LocalCorrData
/-! A local table of verified rows implies the strict bias bound. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.LocalCorr
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open SixCosets

theorem data_bias (h b : ℕ) {q : Ten → F} (a : Quadratic q) (G : ℤ)
    (forced : G ≤ -2*corr (values h) q) (pos : 0 < G - 256*(b : ℤ))
    (T : List (ℕ × ℕ)) (rowCheck : ℕ → ℕ → Bool)
    (works : ∀ i U, i < 1024 → rowCheck i U = true →
      ∀ l, |row (fun x => values h x - (b : ℤ)) (unpack i) l| ≤ (U : ℤ))
    (valid : subsetOK T rowCheck = true)
    (gap : 4096 * ((T.map Prod.snd).sum : ℕ) < (T.length : ℤ) * (G-256*(b : ℤ))^2) :
    walsh (sign ∘ q) 0 < -128 := by
  simp only [subsetOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at valid
  have nd : (T.map Prod.fst).Nodup := by
    have e := valid.1
    rw [closedKeys,Bool.and_eq_true,decide_eq_true_eq] at e
    exact e.1
  obtain ⟨d,U,u⟩ := table_bounds T nd (fun t m => (valid.2 t m).1)
  apply bias_closed (values h) a G forced b (Int.natCast_nonneg _) pos _ d
    (table_closed _ valid.1) U
  · intro x m
    obtain ⟨i,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp n
    rw [u t p]
    exact works _ _ (valid.2 t p).1 (valid.2 t p).2
  have sz : Fintype.card Ten = 1024 := by rw [cardF,finrank_pi]; simp
  rw [sz,List.length_map,List.length_map,List.map_map,List.map_map]
  have e : T.map ((U ∘ unpack) ∘ Prod.fst) = (T.map Prod.snd).map Nat.cast := by
    rw [List.map_map]
    exact List.map_congr_left u
  rw [e,← Nat.cast_list_sum]
  simpa using gap

end Audit43.Binary.Eight.Coverage.LocalCorr
end

-- LocalCheck
/-! The local second moment tested on an explicit family of shifts. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd
open LocalCorr

def shiftCheck (h b : ℕ) (G : ℤ) (T : List (ℕ × ℕ)) : Bool :=
  decide (b < 2^20) && decide (0 < G - 256*(b : ℤ)) &&
  decide (4096 * ((T.map Prod.snd).sum : ℕ) < (T.length : ℤ) * (G-256*(b : ℤ))^2) &&
  subsetOK T (testRow h b)

def BiasBound (h : Ten → ℤ) (G : ℤ) : Prop :=
  ∀ {q : Ten → F}, Quadratic q → G ≤ -2*corr h q → walsh (sign ∘ q) 0 < -128

theorem shift_check {h b : ℕ} {G : ℤ} {T : List (ℕ × ℕ)}
    (p : shiftCheck h b G T = true) : BiasBound (values h) G := by
  simp only [shiftCheck,Bool.and_eq_true,decide_eq_true_eq] at p
  obtain ⟨⟨⟨cap,pos⟩,gap⟩,ok⟩ := p
  intro q a f
  exact data_bias h b a G f pos T (testRow h b) (test_row h b cap) ok gap

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd PriceList SixCosets

-- QuoteProof
/-! An actual price system and its base threshold from closed numerical tests. -/
section
variable {s : Quote} {r : ℕ → ℕ}

def Good.prices (e : Good s r) : Prices (fun x => r (key x)) where
  h := values s.h
  B := tripleSet s.B
  z := triplePay s.B
  budget := 11*(s.C : ℤ)
  J := s.J
  K := s.K
  high := by
    intro x n
    have q := ((e.check (key x) (key_lt x)).1.1.resolve_right n)
    simp [values,q]
  points := fun x => Int.natCast_nonneg _
  cap := by
    intro A _ le
    calc
      _ ≤ ∑ _x ∈ A, (s.C : ℤ) := Finset.sum_le_sum fun x _ =>
        Int.ofNat_le.mpr (e.check (key x) (key_lt x)).1.2
      _ = (A.card : ℤ) * (s.C : ℤ) := by rw [Finset.sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)
  planes := triple_valid s.B r e.planes
  coefficients := fun P _ => triple_nonneg _ _
  combined := fun l => (e.limits l).2
  bare := fun l => (e.limits l).1

theorem Good.threshold (e : Good s r) : e.prices.G₀ = s.D := by
  unfold Prices.G₀ Prices.T Prices.Z Good.prices
  dsimp
  rw [triple_total]
  exact e.gap

theorem Good.total (e : Good s r) : coefficient (rawWalsh s.h) 0 = e.prices.T :=
  raw_total s.h

theorem Good.bias (e : Good s r) (b : BiasBound (values s.h) s.D) :
    BiasBound e.prices.h e.prices.G₀ := by
  rw [Good.threshold]
  exact b
end

-- PlaneSavingsMask
/-! Project a vector by selecting the bits indexed by a frequency support. -/
section
def flags (S : List ℕ) : ℕ := S.foldr (fun j z => (1 <<< j) ||| z) 0

theorem flags_bit (S : List ℕ) (m : ℕ) : (flags S).testBit m = true ↔ m ∈ S := by
  induction S with
  | nil => simp [flags]
  | cons a S ih =>
    change ((1 <<< a) ||| flags S).testBit m = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,ih]
    simp [eq_comm]

theorem mask_eq_at (S : List ℕ) (u v : ℕ) :
    flags S &&& u = flags S &&& v ↔ ∀ m ∈ S, digit m u = digit m v := by
  constructor
  · intro e m hm
    have p := congrArg (fun t : ℕ => t.testBit m) e
    rw [Nat.testBit_and,Nat.testBit_and,(flags_bit _ _).mpr hm,Bool.true_and,Bool.true_and] at p
    rw [digit,digit,p]
  intro h
  apply Nat.eq_of_testBit_eq
  intro m
  rw [Nat.testBit_and,Nat.testBit_and]
  by_cases hm : m ∈ S
  · have p := h m hm
    rw [(flags_bit _ _).mpr hm,Bool.true_and,Bool.true_and]
    unfold digit at p
    cases a : u.testBit m <;> cases b : v.testBit m <;> simp_all only
      [Bool.false_eq_true,ite_true,ite_false,zero_ne_one,one_ne_zero]
  rw [Bool.eq_false_iff.mpr ((flags_bit _ _).not.mpr hm)]
  rfl

theorem mask_projection (K : Plane Ten) (S : List ℕ)
    (hs : ∀ m, m ∈ S ↔ m < 1024 ∧ frequency (unpack m) ∈ K) (x y : ℕ) :
    flags S &&& tenMask 1 x = flags S &&& tenMask 1 y ↔
      SixCosets.project K (unpack x) = SixCosets.project K (unpack y) := by
  have dig (m z : ℕ) (hm : m < 1024) :
      digit m (tenMask 1 z) = frequency (unpack m) (unpack z) := by
    simpa only [one_mul] using
      (ten_mask (by decide : 0 < 1) hm z).trans (frequency_symm _ _)
  rw [mask_eq_at]
  constructor
  · intro h
    apply LinearMap.ext
    rintro ⟨l,m⟩
    obtain ⟨t,rfl⟩ := frequency_all l
    have ht := h (key t) ((hs _).mpr ⟨key_lt t,by rwa [unpack_key]⟩)
    rw [dig _ _ (key_lt _),dig _ _ (key_lt _),unpack_key] at ht
    exact ht
  intro h m hm
  obtain ⟨b,p⟩ := (hs m).mp hm
  rw [dig _ _ b,dig _ _ b]
  exact DFunLike.congr_fun h ⟨_,p⟩

theorem mask_projection_zero (K : Plane Ten) (S : List ℕ)
    (hs : ∀ m, m ∈ S ↔ m < 1024 ∧ frequency (unpack m) ∈ K) (x : ℕ) :
    flags S &&& tenMask 1 x = 0 ↔ SixCosets.project K (unpack x) = 0 := by
  have e := mask_projection K S hs x 0
  rwa [show tenMask 1 0 = 0 by decide +kernel,Nat.and_zero,unpack_zero,map_zero] at e
end

-- PlaneSavings
/-! Detect collapse by two masks. Equality of the masks means the third point projects to zero. -/
section
def saved (f : ℕ) (p : PlaneRow) : Bool :=
  let a := f &&& tenMask 1 p.x
  let b := f &&& tenMask 1 p.y
  (a == 0) || (b == 0) || (a == b)

def savings (B : List PlaneRow) (S : List ℕ) : ℕ :=
  let f := flags S
  (B.map fun p => if saved f p then p.w else 0).sum

theorem saved_iff (K : Plane Ten) (S : List ℕ)
    (hs : ∀ m, m ∈ S ↔ m < 1024 ∧ frequency (unpack m) ∈ K) (p : PlaneRow) :
    saved (flags S) p = true ↔ collapses K p.small.key := by
  simp only [saved,Bool.or_eq_true,beq_iff_eq,mask_projection_zero K S hs,
    mask_projection K S hs,collapses,Small.key,PlaneRow.small,Finset.exists_mem_insert,
    Finset.mem_singleton,exists_eq_left,map_add,Square.add_zero_iff,or_assoc]

theorem savings_eq {r : Ten → ℕ} (w : Prices r) (B : List PlaneRow)
    (hb : w.B = tripleSet B) (hz : w.z = triplePay B) (K : Plane Ten) (S : List ℕ)
    (hs : ∀ m, m ∈ S ↔ m < 1024 ∧ frequency (unpack m) ∈ K) :
    (savings B S : ℤ) = extra w K := by
  let f := fun P => if collapses K P then (1 : ℤ) else 0
  let g := fun p : Small => if collapses K p.key then p.w else 0
  have agg := aggregate (B.map PlaneRow.small) Small.key Small.w f g 1
    (by intro p _; by_cases c : collapses K p.key <;> simp [f,g,c])
  have eq : savings B S = ((B.map PlaneRow.small).map g).sum := by
    rw [savings,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply,g,← saved_iff K S hs]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [eq,extra,hb,hz,tripleSet,triplePay]
  simpa only [f,mul_ite,mul_one,mul_zero,one_mul] using agg.symm
end

end Audit43.Binary.Eight.Coverage.Search
end

-- SupportKeys
/-! Encode a dual ten-space by the values of a functional on the ten unit vectors. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open SixCosets

def dualBits (l : Geo.D Ten) : Ten := fun i => l (Pi.single i 1)

def encode (l : Geo.D Ten) : ℕ := key (dualBits l)

def decode (m : ℕ) : Geo.D Ten := frequency (unpack m)

theorem bits_frequency (t : Ten) : dualBits (frequency t) = t := by
  funext i
  simp [dualBits,frequency_eval,Pi.single_apply]

theorem decode_encode (l : Geo.D Ten) : decode (encode l) = l := by
  obtain ⟨t,rfl⟩ := frequency_all l
  rw [decode,encode,bits_frequency,unpack_key]

theorem encode_decode {m : ℕ} (hm : m < 1024) : encode (decode m) = m := by
  rw [encode,decode,bits_frequency,key_unpack hm]

theorem encode_injective : Function.Injective encode :=
  Function.LeftInverse.injective decode_encode

theorem encode_lt (l : Geo.D Ten) : encode l < 1024 := key_lt _

theorem encode_add (l r : Geo.D Ten) : encode (l+r) = encode l ^^^ encode r :=
  key_add (dualBits l) (dualBits r)

theorem encode_zero : encode 0 = 0 := key_zero

def supportKeys (B : Plane Ten) [Fintype B] : List ℕ :=
  (Finset.univ : Finset B).toList.map fun l => encode l.val

theorem support_sum (B : Plane Ten) [Fintype B] (f : ℕ → ℤ) :
    ((supportKeys B).map f).sum = ∑ l : B, f (encode l.val) := by
  rw [supportKeys,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  rfl

theorem support_eq (B : Plane Ten) [Fintype B] (m : ℕ) :
    m ∈ supportKeys B ↔ m < 1024 ∧ decode m ∈ B := by
  rw [supportKeys,List.mem_map]
  constructor
  · rintro ⟨l,_,rfl⟩
    rw [decode_encode]
    exact ⟨encode_lt _,l.property⟩
  rintro ⟨p,q⟩
  exact ⟨⟨_,q⟩,by simp,encode_decode p⟩

end Audit43.Binary.Eight.Coverage.Search
end

-- TreeDefs
/-! A descending search for a four-dimensional binary support with a prescribed total score. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search

structure Space16 (B : List ℕ) : Prop where
  nd : B.Nodup
  size : B.length = 16
  bound : ∀ u ∈ B, u < 1024
  origin : 0 ∈ B
  add : ∀ x ∈ B, ∀ y ∈ B, (x ^^^ y) ∈ B

def score (F : ℕ → ℕ) (u : ℕ) := F u * 1024 + (1023-u)

def grow (S : List ℕ) (u : ℕ) := S ++ S.map (fun x => x ^^^ u)

def admissible (F : ℕ → ℕ) (S : List ℕ) (u : ℕ) : Bool :=
  !(S.contains u) && S.all (fun a => decide (score F (a ^^^ u) ≤ score F u))

/-- Stop at the first weight too small. A branch can only use later entries. -/
def sweep (test : ℕ → Bool) (branch : ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => true
  | u :: T => if test u then branch u T && sweep test branch T else true

def worth (F : ℕ → ℕ) (cut : ℕ) (S : List ℕ) : ℕ → Bool :=
  let e := (S.map F).sum
  let n := 16-S.length
  fun u => decide (cut ≤ e + n * F u)

def searchNode (F : ℕ → ℕ) (cut : ℕ) (leaf : List ℕ → Bool) :
    ℕ → List ℕ → List ℕ → Bool
  | 0, S, _ => decide ((S.map F).sum < cut) || leaf S
  | d+1, S, L =>
    sweep (worth F cut S) (fun u T =>
      if admissible F S u then searchNode F cut leaf d (grow S u) T else true) L

def search (F : ℕ → ℕ) (cut : ℕ) (L : List ℕ) (leaf : List ℕ → Bool) : Bool :=
  searchNode F cut leaf 4 [0] L

end Audit43.Binary.Eight.Coverage.Search
end

-- SupportKeysSize
/-! Every four-dimensional support yields a list of sixteen distinct keys, closed under XOR. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open SixCosets

theorem support_size (B : Plane Ten) [Fintype B] (hd : finrank F B = 4) :
    Space16 (supportKeys B) := by
  constructor
  · exact (Finset.nodup_toList _).map (fun _ _ e => Subtype.ext (encode_injective e))
  · rw [supportKeys,List.length_map,Finset.length_toList,Finset.card_univ,cardF,hd]
    decide
  · exact fun m p => ((support_eq B m).mp p).1
  · rw [← encode_zero,support_eq,decode_encode]
    exact ⟨encode_lt _,B.zero_mem⟩
  intro x p y q
  obtain ⟨bx,mx⟩ := (support_eq _ _).mp p
  obtain ⟨by',my⟩ := (support_eq _ _).mp q
  have eq : x ^^^ y = encode (decode x + decode y) := by
    rw [encode_add,encode_decode bx,encode_decode by']
  rw [eq,support_eq,decode_encode]
  exact ⟨encode_lt _,B.add_mem mx my⟩

theorem at_key (h : ℕ) (l : Geo.D Ten) :
    coefficient (rawWalsh h) (encode l) = walsh (values h) l := by
  rw [raw_walsh h _ (encode_lt _)]
  exact congrArg (walsh (values h)) (decode_encode l)

theorem energy_list (B : Plane Ten) [Fintype B] (h : ℕ) :
    (((supportKeys B).map (fun m => (coefficient (rawWalsh h) m).natAbs)).sum : ℤ) =
      energy B (values h) := by
  rw [Nat.cast_list_sum,List.map_map,support_sum,energy]
  exact Finset.sum_congr rfl fun l _ => by simp [at_key]

theorem shifted_list (B : Plane Ten) [Fintype B] (h : ℕ) (x : Ten) (d c : ℤ) :
    ((supportKeys B).map (fun m =>
      |d * coefficient (rawWalsh h) m + c * sign (decode m x)|)).sum =
        shifted B (values h) x d c := by
  rw [support_sum,shifted]
  exact Finset.sum_congr rfl fun l _ => by rw [at_key,decode_encode]

end Audit43.Binary.Eight.Coverage.Search
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd PriceList SixCosets

-- LeafData
/-! One absolute sum per possible support. A short list of shifts suffices at the boundary. -/
section
def magnitude (v m : ℕ) := (coefficient v m).natAbs

def flipSign (x m : ℕ) : ℤ := if (tenMask 1 x).testBit m then -1 else 1

def leafSum (v : ℕ) (S : List ℕ) (d c : ℤ) (x : ℕ) :=
  (S.map (fun m => (d * coefficient v m + c * flipSign x m).natAbs)).sum

def finalTest (s : Quote) (v : ℕ) (S : List ℕ) : Bool :=
  let Z := savings s.B S
  let b := 2*(s.D + 4*(Z : ℤ))
  let t := coefficient v 0
  decide (((S.map (magnitude v)).sum : ℤ) < b) ||
    decide ((leafSum v S 10 t 0 : ℤ) + 4*t < 10*b) ||
    (List.range 10).any fun j => decide ((leafSum v S 22 t (2^j) : ℤ) + 4*t < 22*b)

theorem flip_sign {m : ℕ} (hm : m < 1024) (x : ℕ) :
    flipSign x m = sign (decode m (unpack x)) := by
  have h := ten_mask (w:=1) (by decide) hm x
  rw [one_mul,frequency_symm] at h
  rw [flipSign,decode,← h,sign,digit]
  cases (tenMask 1 x).testBit m <;> decide
end

-- LeafSum
/-! Translation of the last sum to a shifted four-space bound. -/
section
theorem eval_leaf (v : ℕ) (d c : ℤ) (x : ℕ) (S : List ℕ) (le : ∀ i ∈ S, i < 1024) :
    (leafSum v S d c x : ℤ) =
    (S.map fun m => |d * coefficient v m + c * sign (decode m (unpack x))|).sum := by
  rw [leafSum,Nat.cast_list_sum,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro m a
  simp only [Function.comp_apply,flip_sign (le m a),Int.natCast_natAbs]

theorem leaf_sum (h : ℕ) (d c : ℤ) (x : ℕ) (K : Plane Ten) [Fintype K] (S : List ℕ)
    (eq : S.Perm (supportKeys K)) :
    (leafSum (rawWalsh h) S d c x : ℤ) = shifted K (values h) (unpack x) d c :=
  (eval_leaf _ _ _ _ _ (fun m a => ((support_eq K m).mp (eq.mem_iff.mp a)).1)).trans
    ((eq.map _).sum_eq.trans (shifted_list K h (unpack x) d c))
end

end Audit43.Binary.Eight.Coverage.Search
end

-- SupportOrder
/-! Coverage of the index set needs one bit per index. Only adjacent scores are compared. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open SixCosets

def successive (f : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | u, v::L => decide (score f v ≤ score f u) && successive f v L

def ordered (f : ℕ → ℕ) : List ℕ → Bool
  | [] => true
  | u::L => successive f u L

def orderOK (f : ℕ → ℕ) (L : List ℕ) : Bool :=
  L.all (fun u => decide (u < 1024)) && (flags L == 2^1024-1) && ordered f L

theorem successive_valid (f : ℕ → ℕ) (u : ℕ) (L : List ℕ)
    (h : successive f u L = true) :
    (u::L).Pairwise (fun x y => score f y ≤ score f x) := by
  induction L generalizing u with
  | nil => simp
  | cons v L ih =>
    rw [successive,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := ih v h.2
    apply List.pairwise_cons.mpr
    refine ⟨?_,tail⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|p
    · exact h.1
    exact le_trans ((List.pairwise_cons.mp tail).1 x p) h.1

theorem order_valid (f : ℕ → ℕ) (L : List ℕ) (h : orderOK f L = true) :
    (∀ u < 1024, u ∈ L) ∧ L.Pairwise (fun x y => score f y ≤ score f x) ∧
      (∀ x ∈ L, x < 1024) := by
  simp only [orderOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨?_,?_,h.1.1⟩
  · intro u hu
    rw [← flags_bit,h.1.2,Nat.testBit_two_pow_sub_one,decide_eq_true hu]
  cases L with
  | nil => exact List.Pairwise.nil
  | cons u L => exact successive_valid f u L h.2

end Audit43.Binary.Eight.Coverage.Search
end

-- TreeSpan
/-! Adjoining a new point doubles the size and preserves closure under XOR. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search

structure Part (B S : List ℕ) : Prop where
  nd : S.Nodup
  sub : S ⊆ B
  origin : 0 ∈ S
  add : ∀ x ∈ S, ∀ y ∈ S, (x ^^^ y) ∈ S

variable {B S : List ℕ} {u : ℕ}

theorem Part.outside (hs : Part B S) (n : u ∉ S) (x : ℕ) (p : x ∈ S) :
    (x ^^^ u) ∉ S := by
  intro q
  have e := hs.add _ p _ q
  rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at e
  exact n e

theorem grow_closed (hs : Part B S) (u : ℕ) :
    ∀ x ∈ grow S u, ∀ y ∈ grow S u, (x ^^^ y) ∈ grow S u := by
  intro x p y q
  rcases List.mem_append.mp p with a|a <;> rcases List.mem_append.mp q with b|b
  · exact List.mem_append_left _ (hs.add _ a _ b)
  · obtain ⟨z,m,rfl⟩ := List.mem_map.mp b
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x ^^^ z,hs.add _ a _ m,Nat.xor_assoc _ _ _⟩)
  · obtain ⟨z,m,rfl⟩ := List.mem_map.mp a
    rw [Nat.xor_comm _ y]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨y ^^^ z,hs.add _ b _ m,Nat.xor_assoc _ _ _⟩)
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp a
  obtain ⟨t,n,rfl⟩ := List.mem_map.mp b
  rw [Nat.xor_assoc s u, Nat.xor_comm t u,← Nat.xor_assoc u u,Nat.xor_self,Nat.zero_xor]
  exact List.mem_append_left _ (hs.add _ m _ n)

theorem extend_part (hb : Space16 B) (hs : Part B S) (m : u ∈ B) (n : u ∉ S) :
    Part B (grow S u) := by
  refine ⟨?_,?_,List.mem_append_left _ hs.origin,grow_closed hs u⟩
  · have inj : Function.Injective (fun x => x ^^^ u) := by
      intro x y e
      have f := congrArg (fun t => t ^^^ u) e
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] using f
    refine List.nodup_append.mpr ⟨hs.nd,hs.nd.map inj,?_⟩
    intro x p y q
    obtain ⟨z,v,rfl⟩ := List.mem_map.mp q
    exact fun e => hs.outside n z v (e ▸ p)
  intro x p
  rcases List.mem_append.mp p with a|a
  · exact hs.sub a
  obtain ⟨z,v,rfl⟩ := List.mem_map.mp a
  exact hb.add _ (hs.sub v) _ m

theorem grow_move (hs : Part B S) (u : ℕ) : u ∈ grow S u :=
  List.mem_append_right _ (List.mem_map.mpr ⟨0,hs.origin,Nat.zero_xor _⟩)

theorem grow_size (S : List ℕ) (u : ℕ) : (grow S u).length = S.length * 2 := by
  simp [grow,Nat.mul_two]

end Audit43.Binary.Eight.Coverage.Search
end

-- TreeBound
/-! The next eligible score controls all unchosen magnitudes. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search

variable {B S : List ℕ} {F : ℕ → ℕ}

def Best (F : ℕ → ℕ) (B S : List ℕ) (u : ℕ) : Prop :=
  ∀ x ∈ B, x ∉ S → score F x ≤ score F u

def Remaining (B S L : List ℕ) : Prop :=
  ∀ x ∈ B, x ∉ S → x ∈ L

theorem score_weight {x u : ℕ} (hx : x < 1024) (hu : u < 1024)
    (h : score F x ≤ score F u) : F x ≤ F u := by
  unfold score at h
  omega

theorem worth_best {u cut : ℕ} (hb : Space16 B) (hs : Part B S)
    (live : cut ≤ (B.map F).sum) (hu : u < 1024) (big : Best F B S u) :
    worth F cut S u = true := by
  have sub : S.toFinset ⊆ B.toFinset := fun x p =>
    List.mem_toFinset.mpr (hs.sub (List.mem_toFinset.mp p))
  have total := Finset.sum_sdiff (f:=F) sub
  rw [List.sum_toFinset _ hs.nd,List.sum_toFinset _ hb.nd] at total
  have upper := Finset.sum_le_card_nsmul (B.toFinset \ S.toFinset) F (F u) (by
    intro x m
    obtain ⟨b,n⟩ := Finset.mem_sdiff.mp m
    have p := List.mem_toFinset.mp b
    exact score_weight (hb.bound x p) hu (big x p fun t => n (List.mem_toFinset.mpr t)))
  rw [Finset.card_sdiff_of_subset sub,List.toFinset_card_of_nodup hs.nd,
    List.toFinset_card_of_nodup hb.nd,hb.size,smul_eq_mul] at upper
  simp only [worth,decide_eq_true_eq]
  exact live.trans ((le_of_eq total.symm).trans ((Nat.add_le_add_right upper _).trans_eq (Nat.add_comm _ _)))

theorem admissible_best {u : ℕ} (hb : Space16 B) (hs : Part B S)
    (m : u ∈ B) (n : u ∉ S) (big : Best F B S u) : admissible F S u = true := by
  simp [admissible,n]
  intro x p
  exact big _ (hb.add x (hs.sub p) _ m) (hs.outside n _ p)

theorem proper_part (hb : Space16 B) (d : ℕ)
    (size : S.length * 2^(d+1) = 16) : ∃ x ∈ B, x ∉ S := by
  by_contra! h
  have le := hb.nd.length_le_of_subset (show B ⊆ S from fun x m => h x m)
  have low : 2 ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 1 ≤ d+1 by omega)
  have u := Nat.mul_le_mul_left S.length low
  rw [hb.size] at le
  omega

end Audit43.Binary.Eight.Coverage.Search
end

-- TreeSweep
/-! Choose the first remaining member of the candidate support. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search

variable {B S : List ℕ} {F : ℕ → ℕ} {cut : ℕ}

/-- As long as a target remains possible, the scan cannot stop before the
first unchosen element of the target. Its successors all occur in the tail. -/
theorem sweep_live (hb : Space16 B) (hs : Part B S) (live : cut ≤ (B.map F).sum)
    (proper : ∃ x ∈ B, x ∉ S) (branch : ℕ → List ℕ → Bool) (L : List ℕ)
    (rest : Remaining B S L)
    (desc : L.Pairwise (fun x y => score F y ≤ score F x))
    (bl : ∀ x ∈ L, x < 1024)
    (pass : sweep (worth F cut S) branch L = true) :
    ∃ u T, u ∈ B ∧ u ∉ S ∧ admissible F S u = true ∧ branch u T = true ∧
      Remaining B (grow S u) T ∧ T.Pairwise (fun x y => score F y ≤ score F x) ∧
      ∀ x ∈ T, x < 1024 := by
  induction L with
  | nil =>
    obtain ⟨x,m,n⟩ := proper
    exact False.elim (List.not_mem_nil (rest _ m n))
  | cons u T ih =>
    obtain ⟨hd,tail⟩ := List.pairwise_cons.mp desc
    have best : Best F B S u := by
      intro x m n
      rcases List.mem_cons.mp (rest x m n) with rfl|p
      · exact le_rfl
      exact hd x p
    have b : ∀ x ∈ T, x < 1024 := fun x p => bl x (List.mem_cons_of_mem _ p)
    rw [sweep,ite_eq_left (worth_best hb hs live (bl u List.mem_cons_self) best),
      Bool.and_eq_true] at pass
    by_cases sel : u ∈ B ∧ u ∉ S
    · refine ⟨u,T,sel.1,sel.2,admissible_best hb hs sel.1 sel.2 best,pass.1,?_,tail,b⟩
      intro x m n
      have p := rest x m fun a => n (List.mem_append_left _ a)
      exact (List.mem_cons.mp p).resolve_left fun e => n (e.symm ▸ grow_move hs u)
    apply ih _ tail b pass.2
    intro x m n
    exact (List.mem_cons.mp (rest x m n)).resolve_left (fun e => sel (e ▸ And.intro m n))

end Audit43.Binary.Eight.Coverage.Search
end

-- Tree
/-! Every four-space above threshold reaches a checked leaf. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search

theorem node_live (F : ℕ → ℕ) (cut : ℕ) (leaf : List ℕ → Bool) (B : List ℕ)
    (hb : Space16 B) (live : cut ≤ (B.map F).sum) (d : ℕ) (S L : List ℕ)
    (hs : Part B S) (size : S.length * 2^d = 16)
    (rest : Remaining B S L) (desc : L.Pairwise (fun x y => score F y ≤ score F x))
    (bl : ∀ x ∈ L, x < 1024) (pass : searchNode F cut leaf d S L = true) :
    ∃ T : List ℕ, T.Perm B ∧ leaf T = true := by
  induction d generalizing S L with
  | zero =>
    have p : S.Perm B := (hs.nd.subperm hs.sub).perm_of_length_le (by
      rw [hb.size]
      simpa using size.symm.le)
    have hi : cut ≤ (S.map F).sum := live.trans_eq (p.map F).sum_eq.symm
    refine ⟨S,p,?_⟩
    simpa [searchNode,Nat.not_lt.mpr hi] using pass
  | succ d ih =>
    rw [searchNode] at pass
    obtain ⟨u,T,m,n,a,q,r,s,b⟩ :=
      sweep_live hb hs live (proper_part hb d size) _ L rest desc bl pass
    have len : (grow S u).length * 2^d = 16 := by
      rw [grow_size,Nat.mul_assoc,← pow_succ']
      exact size
    exact ih _ _ (extend_part hb hs m n) len r s b (by simpa only [a,ite_true] using q)

theorem search_ok (F : ℕ → ℕ) (cut : ℕ) (L : List ℕ) (leaf : List ℕ → Bool)
    (allL : ∀ u < 1024, u ∈ L) (desc : L.Pairwise (fun x y => score F y ≤ score F x))
    (bl : ∀ x ∈ L, x < 1024) (pass : search F cut L leaf = true) (B : List ℕ)
    (hb : Space16 B) (live : cut ≤ (B.map F).sum) :
    ∃ S : List ℕ, S.Perm B ∧ leaf S = true := by
  have z : Part B [0] :=
    ⟨by simp,by simpa using hb.origin,by simp,by simp⟩
  exact node_live F cut leaf B hb live 4 [0] L z rfl
    (fun x m _ => allL x (hb.bound x m)) desc bl pass

end Audit43.Binary.Eight.Coverage.Search
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

-- PanelEnumeration
/-! The one-column recursion tests every possible linear functional. -/
section
theorem all_row_bits (l : Geo.D Block.Trip) : ∃ m : Fin 8, l = rowBit m.val := by
  have read : ∀ a b c : F, ∃ m : Fin 8, digit 0 m.val = a ∧ digit 1 m.val = b ∧
      digit 2 m.val = c := by decide +kernel
  obtain ⟨m,r,s,t⟩ := read (l Block.e0) (l Block.e1) (l Block.e2)
  refine ⟨m,LinearMap.ext fun x => ?_⟩
  have eq : x 0 • Block.e0 + x 1 • Block.e1 + x 2 • Block.e2 = x := by
    ext i
    fin_cases i <;> simp [Block.e0,Block.e1,Block.e2]
  have h := congrArg l eq
  rw [map_add,map_add,map_smul,map_smul,map_smul] at h
  rw [rowBit_apply,r,s,t]
  simpa only [smul_eq_mul,mul_comm] using h.symm

theorem all_six_bits (l : Geo.D (Block.Trip × Block.Trip)) :
    ∃ m ∈ List.range 64, l = sixBit m := by
  obtain ⟨i,hi⟩ := all_row_bits (l.comp (LinearMap.inl F Block.Trip Block.Trip))
  obtain ⟨j,hj⟩ := all_row_bits (l.comp (LinearMap.inr F Block.Trip Block.Trip))
  refine ⟨i.val + 8*j.val,List.mem_range.mpr (by omega),?_⟩
  have lo : ∀ x y : Fin 8, ∀ k : Fin 3, digit k.val (x.val + 8*y.val) = digit k.val x.val :=
    by decide +kernel
  have a : rowBit (i.val + 8*j.val) = rowBit i.val := by
    unfold rowBit
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (fun a : F => a • (LinearMap.proj 0 : Geo.D Block.Trip)) (lo i j 0)) (congrArg (fun a : F => a • (LinearMap.proj 1 : Geo.D Block.Trip)) (lo i j 1))) (congrArg (fun a : F => a • (LinearMap.proj 2 : Geo.D Block.Trip)) (lo i j 2))
  rw [sixBit,a,show (i.val + 8*j.val)/8 = j.val by omega,← hi,← hj]
  apply LinearMap.ext
  rintro ⟨x,y⟩
  change l (x,y) = l (x,0) + l (0,y)
  rw [← map_add]
  simp
end

-- PanelChange
/-! Checking a simultaneous row change by its zero set. -/
section
def Panel.linear (r : Panel) : MatL Block.Trip Block.Trip :=
  LinearMap.pi ![rowBit r.u, rowBit r.v, rowBit r.w]

def Panel.act (r p : Panel) : Panel := ⟨p.line r.u, p.line r.v, p.line r.w⟩

def Panel.union (p : Panel) := p.u ||| p.v ||| p.w

theorem panel_act (k : ℕ) (r p : Panel) : (r.act p).read k = r.linear (p.read k) := by
  funext i
  fin_cases i
  · exact panel_line k r.u p
  · exact panel_line k r.v p
  · exact panel_line k r.w p

theorem panel_union (k : ℕ) (p : Panel) : digit k p.union = 0 ↔ p.read k = 0 := by
  rw [Panel.union,digit_or,digit_or]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    funext i
    fin_cases i
    · exact a
    · exact b
    · exact c
  intro e
  exact ⟨⟨congrFun e 0,congrFun e 1⟩,congrFun e 2⟩

theorem panel_change {r : Panel} (h : (r.act baseX).union = baseX.union) :
    ∃ e : Block.Trip ≃ₗ[F] Block.Trip, ∀ x, r.linear x = e x := by
  have inj : Function.Injective r.linear := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x eq
    let k := slot x 0
    have a : baseX.read k = x := (panel_base x 0).1
    have b := (panel_union k (r.act baseX)).mpr (by rw [panel_act,a,eq])
    rw [h,panel_union,a] at b
    exact b
  exact ⟨LinearEquiv.ofBijective r.linear (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

def panelPick (i : Pick) : Panel :=
  match i with
  | .x => baseX
  | .y => baseY
  | .xy => ⟨baseX.u ^^^ baseY.u,baseX.v ^^^ baseY.v,baseX.w ^^^ baseY.w⟩

theorem panel_pick (i : Pick) (x y : Block.Trip) :
    (panelPick i).read (slot x y) = i.use x y := by
  obtain ⟨a,b⟩ := panel_base x y
  cases i
  · exact a
  · exact b
  change _ = x + y
  refine Eq.trans ?_ (congrArg₂ (· + ·) a b)
  funext j
  fin_cases j
  · exact digit_xor _ _ _
  · exact digit_xor _ _ _
  · exact digit_xor _ _ _
end

-- PencilGood
/-! The finite cover reduces to representative pencils up to both changes of basis. -/
section
/-- A ten-space is covered either by the rank-one alternative or by a numerical certificate. -/
def Supplied (E : Submodule F Box) : Prop :=
  Atoms E ∨ ∃ k : MatL Ten Box, Function.Injective k ∧ k.range ≤ E ∧
    Checked (fun x => rho (k x))

theorem cover_of_pencils (h : ∀ a b : Geo.D Box,
    a ≠ 0 → b ≠ 0 → a ≠ b → Supplied (a.ker ⊓ b.ker)) : FiniteCover := by
  intro E d n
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
  have good : Supplied E := eq ▸ h a b na nb ne
  exact good.resolve_left n

/-- The inverse change acts on the chart points and by precomposition on equations. -/
theorem supplied_transport (a b : Geo.D Box) (f i : MatL Box Box)
    (fi : ∀ x, f (i x) = x) (iv : ∀ x, i (f x) = x)
    (primal : ∀ x, rho (i x) = rho x)
    (dual : ∀ l : Geo.D Box, rho (pull (l.comp i)) = rho (pull l))
    (h : Supplied (a.ker ⊓ b.ker)) :
    Supplied ((a.comp f).ker ⊓ (b.comp f).ker) := by
  have back (x : Box) (m : x ∈ a.ker ⊓ b.ker) :
      i x ∈ (a.comp f).ker ⊓ (b.comp f).ker := by
    exact ⟨LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,fi]; exact LinearMap.mem_ker.mp m.1),
      LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply,fi]; exact LinearMap.mem_ker.mp m.2)⟩
  rcases h with atom | ⟨k,hk,sub,ck⟩
  · left
    intro l m n
    rw [← dual]
    apply atom
    · exact (Submodule.mem_dualAnnihilator _).mpr fun x mx =>
        (Submodule.mem_dualAnnihilator _).mp m _ (back x mx)
    intro e
    apply n
    apply LinearMap.ext
    intro x
    have z := DFunLike.congr_fun e (f x)
    rw [LinearMap.comp_apply,iv] at z
    exact z
  right
  have inj : Function.Injective i := Function.LeftInverse.injective fi
  refine ⟨i.comp k,inj.comp hk,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact back (k x) (sub ⟨x,rfl⟩)
  simpa only [LinearMap.comp_apply,primal] using ck

theorem supplied_output (a b : Geo.D Box) (e : Block.Trip ≃ₗ[F] Block.Trip)
    (h : Supplied (a.ker ⊓ b.ker)) :
    Supplied ((a.comp (changeOut e)).ker ⊓ (b.comp (changeOut e)).ker) := by
  refine supplied_transport a b _ (changeOut e.symm) (undo e.symm) (undo e)
    (change_rank e.symm) ?_ h
  intro l
  rw [change_dual]
  exact pre_rho e.symm.surjective (pull l)

theorem supplied_input (a b : Geo.D Box) (e : V ≃ₗ[F] V)
    (h : Supplied (a.ker ⊓ b.ker)) :
    Supplied ((a.comp (pre e.toLinearMap)).ker ⊓ (b.comp (pre e.toLinearMap)).ker) := by
  refine supplied_transport a b _ (pre e.symm.toLinearMap) ?_ ?_
    (pre_rho e.symm.surjective) ?_ h
  · exact fun x => LinearMap.ext fun v => congrArg x (e.symm_apply_apply v)
  · exact fun x => LinearMap.ext fun v => congrArg x (e.apply_symm_apply v)
  intro l
  rw [pull_pre,rho,LinearMap.range_comp,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj
      (show Function.Injective (e.symm.toLinearMap.domRestrict (pull l).range)
        from fun _ _ d => Subtype.ext (e.symm.injective d))]
end

-- PencilGoodAtoms
/-! The two rank-one representatives need no numerical certificates. -/
section
theorem pencil_atoms (a b : Geo.D Box)
    (ha : rho (pull a) = 1) (hb : rho (pull b) = 1)
    (hab : rho (pull a + pull b) = 1) : Atoms (a.ker ⊓ b.ker) := by
  have nonzero {l : Geo.D Box} (r : rho (pull l) = 1) : l ≠ 0 :=
    fun eq => one_ne_zero (r.symm.trans ((rho_zero _).mpr ((pull_zero _).mpr eq)))
  have ne : a ≠ b := by
    intro e
    rw [e,twice] at hab
    exact one_ne_zero (hab.symm.trans ((rho_zero _).mpr rfl))
  obtain ⟨u,au,bu⟩ := separate_dual (nonzero ha) ne
  obtain ⟨v,bv,av⟩ := separate_dual (nonzero hb) (Ne.symm ne)
  intro l m n
  have rep : l = l u • a + l v • b := by
    apply LinearMap.ext
    intro x
    have ker : x + (a x • u + b x • v) ∈ a.ker ⊓ b.ker :=
      ⟨LinearMap.mem_ker.mpr (by simp [au,av,twice]),LinearMap.mem_ker.mpr (by simp [bu,bv,twice])⟩
    have z := (Submodule.mem_dualAnnihilator _).mp m _ ker
    rw [map_add,map_add,map_smul,map_smul,add_zero_iff] at z
    simpa [smul_eq_mul,mul_comm] using z
  rcases binary_scalar (l u) with i|i <;> rcases binary_scalar (l v) with j|j <;>
    simp only [i,j,zero_smul,one_smul,zero_add,add_zero] at rep
  · exact False.elim (n rep)
  · rw [rep,hb]
  · rw [rep,ha]
  rw [rep,pull_add,hab]

/-- Intermediate images may have dependent rows. Only independent pencils need certificates. -/
def Suitable (a b : Geo.D Box) : Prop :=
  a ≠ 0 → b ≠ 0 → a ≠ b → Supplied (a.ker ⊓ b.ker)

theorem suitable_atoms (a b : Geo.D Box) (r : rho (pull a) ≤ 1)
    (s : rho (pull b) ≤ 1) (t : rho (pull (a+b)) ≤ 1) : Suitable a b := by
  intro na nb ne
  have rank {l : Geo.D Box} (n : l ≠ 0) (bound : rho (pull l) ≤ 1) : rho (pull l) = 1 := by
    have nz := (rho_zero _).not.mpr ((pull_zero _).not.mpr n)
    omega
  left
  apply pencil_atoms a b (rank na r) (rank nb s)
  rw [← pull_add]
  exact rank ((add_zero_iff _ _).not.mpr ne) t
end

-- StackAction
/-! Equation changes act contragrediently on their space of relations. -/
section
theorem twist_bijective (e : Block.Trip ≃ₗ[F] Block.Trip) (i j : Pick) (h : i ≠ j) :
    Function.Bijective (twist e i j) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  rintro ⟨x,y⟩ ⟨z,t⟩ eq
  obtain ⟨p,q⟩ := Prod.mk.inj eq
  have a := e.injective p
  have b := e.injective q
  clear p q eq
  cases i <;> cases j <;> first | contradiction | simp_all [Pick.use]

theorem ker_sum_right (a b : Geo.D Box) :
    a.ker ⊓ (a + b).ker = a.ker ⊓ b.ker := by
  apply Submodule.ext
  intro x
  simp only [Submodule.mem_inf,LinearMap.mem_ker,LinearMap.add_apply]
  exact and_congr_right fun h => by rw [h,zero_add]

theorem twist_equations (a b : Geo.D Box) (e : Block.Trip ≃ₗ[F] Block.Trip)
    (i j : Pick) (h : i ≠ j) :
    ∃ c d : Geo.D Box,
      c.ker ⊓ d.ker = (a.comp (changeOut e)).ker ⊓ (b.comp (changeOut e)).ker ∧
      ∀ x, x ∈ relation c d ↔ twist e i j x ∈ relation a b := by
  let p := a.comp (changeOut e)
  let q := b.comp (changeOut e)
  have s : q.ker ⊓ (p + q).ker = p.ker ⊓ q.ker := by
    rw [add_comm,ker_sum_right,inf_comm]
  cases i <;> cases j
  · contradiction
  case' x.y => refine ⟨p,q,rfl,?_⟩
  case' x.xy => refine ⟨p+q,q,(inf_comm _ _).trans s,?_⟩
  case' y.x => refine ⟨q,p,inf_comm _ _,?_⟩
  case' y.y => contradiction
  case' y.xy => refine ⟨q,p+q,s,?_⟩
  case' xy.x => refine ⟨p+q,p,(inf_comm _ _).trans (ker_sum_right p q),?_⟩
  case' xy.y => refine ⟨p,p+q,ker_sum_right p q,?_⟩
  case' xy.xy => contradiction
  all_goals
    intro x
    simp only [p,q,relation,twist,Pick.use,LinearMap.mem_ker,LinearMap.coprod_apply,
      pull_add,LinearMap.add_apply,change_dual,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,
      map_add]
  all_goals solve | rw [add_assoc] | rw [add_comm] | rw [add_left_comm] | rw [add_right_comm]
end

-- PencilGoodPair
/-! A single representative covers every pair in its orbit of relation spaces. -/
section
/-- No single equation implies two independent equations. -/
theorem pencil_ne_single {c d : Geo.D Box} (nc : c ≠ 0) (nd : d ≠ 0)
    (ne : c ≠ d) (l : Geo.D Box) (h : ∀ x, l x = 0 → x ∈ c.ker ⊓ d.ker) : False := by
  obtain ⟨u,cu,du⟩ := separate_dual nc ne
  obtain ⟨v,dv,cv⟩ := separate_dual nd (Ne.symm ne)
  have lu := (binary_scalar (l u)).resolve_left fun z =>
    one_ne_zero (cu.symm.trans (LinearMap.mem_ker.mp (h u z).1))
  have lv := (binary_scalar (l v)).resolve_left fun z =>
    one_ne_zero (dv.symm.trans (LinearMap.mem_ker.mp (h v z).2))
  have sum := LinearMap.mem_ker.mp (h (u+v) (by rw [map_add,lu,lv,twice])).1
  rw [map_add,cu,cv,add_zero] at sum
  exact one_ne_zero sum

/-- Transport the certificate, including the condition of independence. -/
theorem suitable_twist (a b c d : Geo.D Box) (e : Block.Trip ≃ₗ[F] Block.Trip)
    (i j : Pick) (ij : i ≠ j) (hs : Suitable a b)
    (ht : ∀ x, x ∈ relation c d ↔ twist e i j x ∈ relation a b) : Suitable c d := by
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
  apply supplied_input
  rw [ker]
  exact supplied_output a b e (hs na nb ab)
end

-- PencilComplete
/-! Four one-column extensions suffice. Relations allow a change of basis at every step. -/
section
abbrev Six := Block.Trip × Block.Trip

/-- One column adds one equation on the relations. Every extension to four columns
must end at a relation space supplied by the representative table. -/
def Complete : ℕ → (Six → Prop) → Prop
  | 0, R => ∃ a b : Geo.D Box, Suitable a b ∧ ∀ x, x ∈ relation a b ↔ R x
  | n+1, R => ∀ l : Geo.D Six, Complete n (fun x => R x ∧ l x = 0)

def pickL (i : Pick) : MatL Six Block.Trip where
  toFun x := i.use x.1 x.2
  map_add' x y := by
    cases i <;> simp only [Pick.use,Prod.fst_add,Prod.snd_add]
    abel
  map_smul' r x := by
    cases i <;> simp [Pick.use,smul_add]

def twistL (e : Block.Trip ≃ₗ[F] Block.Trip) (i j : Pick) : MatL Six Six :=
  (e.toLinearMap.comp (pickL i)).prod (e.toLinearMap.comp (pickL j))

theorem complete_twist {n : ℕ} {R : Six → Prop} (e : Block.Trip ≃ₗ[F] Block.Trip)
    (i j : Pick) (h : i ≠ j) (p : Complete n R) :
    Complete n (fun x => R (twist e i j x)) := by
  induction n generalizing R with
  | zero =>
    rw [Complete] at p ⊢
    obtain ⟨a,b,s,m⟩ := p
    obtain ⟨c,d,_,t⟩ := twist_equations a b e i j h
    exact ⟨c,d,suitable_twist a b c d e i j h s t,fun x => (t x).trans (m _)⟩
  | succ n ih =>
    rw [Complete] at p ⊢
    intro l
    let u := LinearEquiv.ofBijective (twistL e i j) (twist_bijective e i j h)
    have q := ih (p (l.comp u.symm.toLinearMap))
    have undoL (x : Six) : (l.comp u.symm.toLinearMap) (twist e i j x) = l x :=
      congrArg l (u.symm_apply_apply x)
    simpa only [undoL] using q

theorem complete_cover (h : Complete 4 (fun _ => True)) : FiniteCover := by
  apply cover_of_pencils
  intro a b na nb ne
  let f := (pull a).coprod (pull b)
  let l : Fin 4 → Geo.D Six := fun j => (LinearMap.proj j).comp f
  simp only [Complete] at h
  obtain ⟨c,d,s,t⟩ := h (l 0) (l 1) (l 2) (l 3)
  have same : relation c d = relation a b := by
    apply Submodule.ext
    intro x
    rw [t]
    change ((((True ∧ f x 0 = 0) ∧ f x 1 = 0) ∧ f x 2 = 0) ∧ f x 3 = 0) ↔ x ∈ f.ker
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨⟨⟨_,z⟩,o⟩,w⟩,r⟩
      funext j
      fin_cases j
      · exact z
      · exact o
      · exact w
      · exact r
    intro k
    simp [k]
  exact suitable_twist c d a b (LinearEquiv.refl F Block.Trip) .x .y
    (by decide) s (fun x => by rw [same]; rfl) na nb ne
end

-- PencilActual
/-! Realize the packed columns as a pair of equations in the three-by-four rectangle. -/
section
def bitEquation (f : Fin 4 → ℕ) : Geo.D Box :=
  ∑ i, probeL (rowBit (f i)) (Pi.single i 1)

def Pencil.left (s : Pencil) : Geo.D Box := bitEquation s.col

def Pencil.right (s : Pencil) : Geo.D Box := bitEquation (fun i => s.col i / 8)

theorem pull_bitEquation (f : Fin 4 → ℕ) (x : Block.Trip) (i : Fin 4) :
    pull (bitEquation f) x i = rowBit (f i) x := by
  change (LinearMap.proj i : Geo.D V) (pull (bitEquation f) x) = _
  rw [pull_apply]
  simp [bitEquation,probeL,LinearMap.sum_apply,Pi.single_apply,ite_smul,apply_ite]

theorem Pencil.pull_left (s : Pencil) (x : Block.Trip) (i : Fin 4) :
    pull s.left x i = rowBit (s.col i) x :=
  pull_bitEquation _ x i

theorem Pencil.pull_right (s : Pencil) (x : Block.Trip) (i : Fin 4) :
    pull s.right x i = rowBit (s.col i / 8) x :=
  pull_bitEquation (fun j => s.col j / 8) x i

theorem pencil_relation (s : Pencil) (x : Block.Trip × Block.Trip) :
    x ∈ relation s.left s.right ↔ ∀ i, sixBit (s.col i) x = 0 := by
  rw [relation,LinearMap.mem_ker,funext_iff]
  simp only [LinearMap.coprod_apply,Pi.add_apply,Pencil.pull_left,Pencil.pull_right,
    Pi.zero_apply,sixBit]
end

-- PanelRelation
/-! A single equality of masks certifies a one-column extension. -/
section
def Pencil.rel (s : Pencil) (x : Six) : Prop := x ∈ relation s.left s.right

theorem panel_relation (s : Pencil) (p q : Panel) (k : ℕ) :
    digit k (s.out p q) = 0 ↔ s.rel (p.read k,q.read k) := by
  rw [Pencil.out,digit_or,digit_or,digit_or]
  simp only [bit_line,Pencil.rel,pencil_relation]
  constructor
  · rintro ⟨⟨⟨z,w⟩,u⟩,t⟩ i
    fin_cases i
    · exact z
    · exact w
    · exact u
    · exact t
  intro e
  exact ⟨⟨⟨e 0,e 1⟩,e 2⟩,e 3⟩

structure Motion where
  row : Panel
  i : Pick
  j : Pick

def Motion.out (g : Motion) (s : Pencil) : ℕ :=
  s.out (g.row.act (panelPick g.i)) (g.row.act (panelPick g.j))

def Motion.ok (g : Motion) : Bool :=
  decide (g.i ≠ g.j) && ((g.row.act baseX).union == baseX.union)

def cut (s : Pencil) (m : ℕ) := s.out baseX baseY ||| bitLine baseX baseY m

theorem panel_cut (s : Pencil) (m : ℕ) (x : Six) :
    digit (slot x.1 x.2) (cut s m) = 0 ↔ s.rel x ∧ sixBit m x = 0 := by
  obtain ⟨a,b⟩ := panel_base x.1 x.2
  rw [cut,digit_or,panel_relation,bit_line,a,b]

theorem panel_motion {s t : Pencil} {m n : ℕ} {g : Motion}
    (ok : g.ok = true) (w : cut s m = g.out t) (h : Complete n t.rel) :
    Complete n (fun x => s.rel x ∧ sixBit m x = 0) := by
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨e,b⟩ := panel_change (eq_of_beq j)
  have eq : (fun x => s.rel x ∧ sixBit m x = 0) = fun x => t.rel (twist e g.i g.j x) := by
    funext x
    apply propext
    rw [← panel_cut,w,Motion.out,panel_relation,panel_act,panel_act,panel_pick,panel_pick,b,b]
    rfl
  rw [eq]
  exact complete_twist e g.i g.j (of_decide_eq_true i) h
end

-- PencilStep
/-! The checker accepts one witness for each functional on the six-dimensional space. -/
section
def emptyPencil : Pencil := ⟨0,0,0,0⟩

def target (ts : List Pencil) (i : ℕ) := ts[i]?.getD emptyPencil

def witnesses (s : Pencil) (ts : List Pencil) : List ℕ → List (ℕ × Motion) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | m :: ms, (i,g) :: es =>
      g.ok && (cut s m == g.out (target ts i)) && witnesses s ts ms es

def Reached (n : ℕ) (ts : List Pencil) := ∀ t ∈ ts, Complete n t.rel

theorem target_reached {ts : List Pencil} {n : ℕ}
    (hn : Complete n emptyPencil.rel) (h : Reached n ts) (i : ℕ) :
    Complete n (target ts i).rel := by
  unfold target
  cases eq : ts[i]? with
  | none => exact hn
  | some t =>
    obtain ⟨k,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    exact h _ (List.getElem_mem k)

theorem witnesses_ok {s : Pencil} {ts : List Pencil} {n : ℕ}
    (hn : Complete n emptyPencil.rel) (h : Reached n ts)
    {ms : List ℕ} {es : List (ℕ × Motion)} (check : witnesses s ts ms es = true) :
    ∀ m ∈ ms, Complete n (fun x => s.rel x ∧ sixBit m x = 0) := by
  induction ms generalizing es with
  | nil => simp
  | cons a ms ih =>
    cases es with
    | nil => simp [witnesses] at check
    | cons e es =>
      obtain ⟨i,g⟩ := e
      simp only [witnesses,Bool.and_eq_true,beq_iff_eq] at check
      intro m hm
      rcases List.mem_cons.mp hm with rfl|u
      · exact panel_motion check.1.1 check.1.2 (target_reached hn h i)
      exact ih check.2 _ u

theorem pencil_step {s : Pencil} {ts : List Pencil} {n : ℕ}
    (hn : Complete n emptyPencil.rel) (h : Reached n ts)
    (es : List (ℕ × Motion)) (check : witnesses s ts (List.range 64) es = true) :
    Complete (n+1) s.rel := by
  rw [Complete]
  intro l
  obtain ⟨m,u,rfl⟩ := all_six_bits l
  exact witnesses_ok hn h check m u

theorem pencil_cons {n : ℕ} {t : Pencil} {ts : List Pencil}
    (p : Complete n t.rel) (r : Reached n ts) : Reached n (t :: ts) := by
  intro s m
  rcases List.mem_cons.mp m with rfl|a
  · exact p
  exact r s a

theorem pencil_nil (n : ℕ) : Reached n [] := by intro s h; contradiction

theorem pencil_end {s : Pencil} (a : Suitable s.left s.right) : Complete 0 s.rel :=
  ⟨s.left,s.right,a,fun _ => Iff.rfl⟩
end

-- PencilActualSmall
/-! Trivial pencils and the two representatives with three rank-one equations. -/
section
theorem low_bit_rank (a : Geo.D Box) (m : ℕ) (v : V)
    (h : ∀ (x : Block.Trip) (i : Fin 4), pull a x i = rowBit m x * v i) :
    rho (pull a) ≤ 1 := by
  have eq : pull a = (rowBit m).smulRight v := LinearMap.ext fun x => funext (h x)
  rw [eq]
  by_cases z : (rowBit m).smulRight v = 0
  · rw [(rho_zero _).mpr z]
    decide
  have n := (atom_zero _ _).not.mp z
  exact (atom_rho (fun e => n (Or.inl e)) (fun e => n (Or.inr e))).le

theorem pencil_right_zero (s : Pencil)
    (h : ∀ i, s.col i / 8 = 0) : Suitable s.left s.right := by
  intro _ n
  apply False.elim
  apply n
  apply (pull_zero _).mp
  apply LinearMap.ext
  intro x
  funext i
  simp [Pencil.pull_right,h,rowBit_apply,digit_zero]

theorem pencil_trivial : ∀ s ∈ ([⟨0,0,0,0⟩, ⟨1,0,0,0⟩, ⟨2,1,0,0⟩, ⟨4,2,1,0⟩,
    ⟨1,8,0,0⟩, ⟨17,0,0,0⟩] : List Pencil), Suitable s.left s.right := by
  intro s h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact pencil_right_zero _ (by decide)
  · exact pencil_right_zero _ (by decide)
  · exact pencil_right_zero _ (by decide)
  · exact pencil_right_zero _ (by decide)
  · apply suitable_atoms
    · apply low_bit_rank _ 1 ![1,0,0,0]
      simp only [Pencil.pull_left]
      decide +kernel
    · apply low_bit_rank _ 1 ![0,1,0,0]
      simp only [Pencil.pull_right]
      decide +kernel
    · apply low_bit_rank _ 1 ![1,1,0,0]
      simp only [pull_add,LinearMap.add_apply,Pi.add_apply,Pencil.pull_left,Pencil.pull_right]
      decide +kernel
  · apply suitable_atoms
    · apply low_bit_rank _ 1 ![1,0,0,0]
      simp only [Pencil.pull_left]
      decide +kernel
    · apply low_bit_rank _ 2 ![1,0,0,0]
      simp only [Pencil.pull_right]
      decide +kernel
    · apply low_bit_rank _ 3 ![1,0,0,0]
      simp only [pull_add,LinearMap.add_apply,Pi.add_apply,Pencil.pull_left,Pencil.pull_right]
      decide +kernel
end

-- PencilData
/-! Columns in little-endian order. A motion lists the three rows of its linear map and two projections. -/
section
def pencil0 : Pencil := ⟨0,0,0,0⟩
def pencil1 : Pencil := ⟨1,8,0,0⟩
def pencil2 : Pencil := ⟨17,0,0,0⟩
def pencil3 : Pencil := ⟨17,8,0,0⟩
def pencil4 : Pencil := ⟨1,16,0,0⟩
def pencil5 : Pencil := ⟨1,16,8,0⟩
def pencil6 : Pencil := ⟨33,16,0,0⟩
def pencil7 : Pencil := ⟨33,16,8,0⟩
def pencil8 : Pencil := ⟨1,32,16,0⟩
def pencil9 : Pencil := ⟨1,32,16,8⟩
def pencil10 : Pencil := ⟨10,25,0,0⟩
def pencil11 : Pencil := ⟨2,17,8,0⟩
def pencil12 : Pencil := ⟨2,1,16,8⟩
def pencil13 : Pencil := ⟨34,1,8,0⟩
def pencil14 : Pencil := ⟨34,17,0,0⟩
def pencil15 : Pencil := ⟨34,17,8,0⟩
def pencil16 : Pencil := ⟨34,1,16,0⟩
def pencil17 : Pencil := ⟨34,1,16,8⟩
def pencil18 : Pencil := ⟨2,9,32,0⟩
def pencil19 : Pencil := ⟨2,1,32,8⟩
def pencil20 : Pencil := ⟨10,25,32,0⟩
def pencil21 : Pencil := ⟨2,17,32,8⟩
def pencil22 : Pencil := ⟨20,50,1,8⟩
def pencil23 : Pencil := ⟨12,42,17,0⟩
def pencil24 : Pencil := ⟨4,34,17,8⟩
def pencil25 : Pencil := ⟨1,0,0,0⟩
def pencil26 : Pencil := ⟨2,1,0,0⟩
def pencil27 : Pencil := ⟨4,2,1,0⟩

def move0 : Motion := ⟨⟨1,2,4⟩,.x,.y⟩
def move1 : Motion := ⟨⟨4,1,2⟩,.x,.y⟩
def move2 : Motion := ⟨⟨4,2,1⟩,.y,.x⟩
def move3 : Motion := ⟨⟨6,1,2⟩,.x,.y⟩
def move4 : Motion := ⟨⟨2,4,1⟩,.y,.x⟩
def move5 : Motion := ⟨⟨2,6,1⟩,.y,.x⟩
def move6 : Motion := ⟨⟨3,2,4⟩,.x,.y⟩
def move7 : Motion := ⟨⟨5,1,2⟩,.x,.y⟩
def move8 : Motion := ⟨⟨7,1,2⟩,.x,.y⟩
def move9 : Motion := ⟨⟨4,1,3⟩,.xy,.y⟩
def move10 : Motion := ⟨⟨5,3,1⟩,.y,.xy⟩
def move11 : Motion := ⟨⟨5,6,4⟩,.x,.xy⟩
def move12 : Motion := ⟨⟨2,5,1⟩,.y,.xy⟩
def move13 : Motion := ⟨⟨6,1,3⟩,.xy,.y⟩
def move14 : Motion := ⟨⟨3,2,7⟩,.xy,.y⟩
def move15 : Motion := ⟨⟨5,1,3⟩,.xy,.y⟩
def move16 : Motion := ⟨⟨7,1,3⟩,.xy,.y⟩
def move17 : Motion := ⟨⟨2,7,6⟩,.y,.xy⟩
def move18 : Motion := ⟨⟨6,4,1⟩,.y,.xy⟩
def move19 : Motion := ⟨⟨4,6,5⟩,.xy,.x⟩
def move20 : Motion := ⟨⟨1,7,2⟩,.x,.y⟩
def move21 : Motion := ⟨⟨1,5,2⟩,.x,.y⟩
def move22 : Motion := ⟨⟨5,1,2⟩,.xy,.x⟩
def move23 : Motion := ⟨⟨5,1,2⟩,.y,.x⟩
def move24 : Motion := ⟨⟨2,1,4⟩,.y,.x⟩
def move25 : Motion := ⟨⟨3,1,6⟩,.y,.x⟩
def move26 : Motion := ⟨⟨2,1,6⟩,.xy,.y⟩
def move27 : Motion := ⟨⟨2,1,4⟩,.x,.y⟩
def move28 : Motion := ⟨⟨2,1,7⟩,.x,.y⟩
def move29 : Motion := ⟨⟨5,2,4⟩,.y,.xy⟩
def move30 : Motion := ⟨⟨1,3,6⟩,.xy,.y⟩
def move31 : Motion := ⟨⟨1,6,2⟩,.y,.x⟩
def move32 : Motion := ⟨⟨1,2,5⟩,.x,.y⟩
def move33 : Motion := ⟨⟨1,4,6⟩,.x,.xy⟩
def move34 : Motion := ⟨⟨1,4,2⟩,.x,.y⟩
def move35 : Motion := ⟨⟨4,1,2⟩,.xy,.x⟩
def move36 : Motion := ⟨⟨4,1,2⟩,.y,.x⟩
def move37 : Motion := ⟨⟨1,6,2⟩,.x,.y⟩
def move38 : Motion := ⟨⟨6,1,2⟩,.xy,.x⟩
def move39 : Motion := ⟨⟨6,1,2⟩,.y,.x⟩
def move40 : Motion := ⟨⟨1,7,2⟩,.x,.xy⟩
def move41 : Motion := ⟨⟨7,1,2⟩,.y,.x⟩
def move42 : Motion := ⟨⟨7,1,2⟩,.xy,.x⟩
def move43 : Motion := ⟨⟨6,4,7⟩,.xy,.x⟩
def move44 : Motion := ⟨⟨3,2,6⟩,.x,.xy⟩
def move45 : Motion := ⟨⟨1,2,5⟩,.y,.xy⟩
def move46 : Motion := ⟨⟨2,1,7⟩,.y,.x⟩
def move47 : Motion := ⟨⟨3,1,6⟩,.xy,.x⟩
def move48 : Motion := ⟨⟨1,3,5⟩,.y,.x⟩
def move49 : Motion := ⟨⟨1,2,4⟩,.x,.xy⟩
def move50 : Motion := ⟨⟨3,2,4⟩,.x,.xy⟩
def move51 : Motion := ⟨⟨1,2,7⟩,.y,.xy⟩
def move52 : Motion := ⟨⟨1,2,7⟩,.xy,.y⟩
def move53 : Motion := ⟨⟨1,5,6⟩,.xy,.x⟩
def move54 : Motion := ⟨⟨6,5,7⟩,.x,.xy⟩
def move55 : Motion := ⟨⟨4,7,6⟩,.xy,.y⟩
def move56 : Motion := ⟨⟨7,4,1⟩,.x,.xy⟩
def move57 : Motion := ⟨⟨3,7,5⟩,.x,.y⟩
def move58 : Motion := ⟨⟨4,3,6⟩,.x,.xy⟩
def move59 : Motion := ⟨⟨5,3,2⟩,.x,.y⟩
def move60 : Motion := ⟨⟨6,2,3⟩,.xy,.x⟩
def move61 : Motion := ⟨⟨5,6,4⟩,.y,.xy⟩
def move62 : Motion := ⟨⟨7,6,2⟩,.xy,.y⟩
def move63 : Motion := ⟨⟨7,5,6⟩,.x,.xy⟩
def move64 : Motion := ⟨⟨6,4,7⟩,.x,.y⟩
def move65 : Motion := ⟨⟨2,7,4⟩,.xy,.x⟩
def move66 : Motion := ⟨⟨2,5,6⟩,.xy,.x⟩
def move67 : Motion := ⟨⟨3,7,6⟩,.y,.xy⟩
def move68 : Motion := ⟨⟨3,4,1⟩,.y,.xy⟩
def move69 : Motion := ⟨⟨3,6,1⟩,.y,.xy⟩
def move70 : Motion := ⟨⟨3,5,4⟩,.y,.xy⟩

def branch0 : List (ℕ × Motion) :=
  [(0,move0),(1,move0),(1,move27),(1,move6),(1,move1),
    (1,move7),(1,move3),(1,move8),(1,move31),(1,move30),
    (2,move27),(2,move14),(2,move1),(2,move7),(2,move3),
    (2,move8),(1,move4),(2,move0),(1,move26),(2,move6),
    (2,move4),(2,move65),(2,move5),(2,move66),(1,move25),
    (2,move25),(2,move26),(1,move14),(2,move55),(2,move59),
    (2,move61),(2,move58),(1,move2),(2,move34),(2,move2),
    (2,move56),(1,move9),(2,move15),(2,move64),(2,move67),
    (1,move10),(2,move21),(2,move63),(2,move54),(2,move9),
    (1,move15),(2,move69),(2,move17),(1,move18),(2,move37),
    (2,move43),(2,move10),(2,move60),(2,move70),(1,move13),
    (2,move16),(1,move41),(2,move20),(2,move29),(2,move57),
    (2,move68),(2,move12),(2,move13),(1,move16)]

def branch1 : List (ℕ × Motion) :=
  [(4,move0),(4,move0),(11,move48),(11,move48),(11,move53),
    (11,move53),(11,move31),(11,move31),(4,move0),(4,move0),
    (11,move48),(11,move48),(11,move53),(11,move53),(11,move31),
    (11,move31),(11,move0),(11,move0),(11,move45),(11,move45),
    (15,move21),(15,move21),(15,move20),(15,move20),(11,move0),
    (11,move0),(11,move45),(11,move45),(15,move21),(15,move21),
    (15,move20),(15,move20),(11,move21),(11,move21),(15,move0),
    (15,move0),(11,move33),(11,move33),(15,move49),(15,move49),
    (11,move21),(11,move21),(15,move0),(15,move0),(11,move33),
    (11,move33),(15,move49),(15,move49),(11,move20),(11,move20),
    (15,move31),(15,move31),(15,move45),(15,move45),(11,move40),
    (11,move40),(11,move20),(11,move20),(15,move31),(15,move31),
    (15,move45),(15,move45),(11,move40),(11,move40)]

def branch2 : List (ℕ × Motion) :=
  [(2,move0),(6,move0),(5,move24),(6,move44),(7,move4),
    (7,move66),(7,move5),(7,move65),(5,move0),(6,move30),
    (5,move44),(8,move6),(9,move1),(9,move7),(9,move3),
    (9,move8),(6,move0),(2,move0),(6,move44),(5,move24),
    (7,move66),(7,move4),(7,move65),(7,move5),(6,move30),
    (5,move0),(8,move6),(5,move44),(9,move7),(9,move1),
    (9,move8),(9,move3),(7,move34),(7,move37),(9,move0),
    (9,move43),(7,move68),(9,move15),(9,move16),(7,move69),
    (7,move21),(7,move20),(9,move32),(9,move30),(9,move9),
    (7,move70),(7,move67),(9,move13),(7,move37),(7,move34),
    (9,move43),(9,move0),(9,move15),(7,move68),(7,move69),
    (9,move16),(7,move20),(7,move21),(9,move30),(9,move32),
    (7,move70),(9,move9),(9,move13),(7,move67)]

def branch3 : List (ℕ × Motion) :=
  [(5,move0),(11,move0),(14,move0),(14,move25),(17,move1),
    (17,move7),(17,move3),(17,move8),(5,move0),(11,move0),
    (14,move0),(14,move25),(17,move1),(17,move7),(17,move3),
    (17,move8),(11,move0),(5,move0),(14,move25),(14,move0),
    (17,move7),(17,move1),(17,move8),(17,move3),(11,move0),
    (5,move0),(14,move25),(14,move0),(17,move7),(17,move1),
    (17,move8),(17,move3),(12,move21),(12,move20),(16,move0),
    (16,move30),(17,move9),(17,move15),(17,move16),(17,move13),
    (12,move21),(12,move20),(16,move0),(16,move30),(17,move9),
    (17,move15),(17,move16),(17,move13),(12,move20),(12,move21),
    (16,move30),(16,move0),(17,move15),(17,move9),(17,move13),
    (17,move16),(12,move20),(12,move21),(16,move30),(16,move0),
    (17,move15),(17,move9),(17,move13),(17,move16)]

def branch4 : List (ℕ × Motion) :=
  [(6,move0),(6,move0),(11,move24),(11,move24),(13,move4),
    (13,move4),(13,move5),(13,move5),(11,move0),(11,move0),
    (14,move27),(14,move27),(17,move24),(17,move24),(17,move46),
    (17,move46),(6,move0),(6,move0),(11,move24),(11,move24),
    (13,move4),(13,move4),(13,move5),(13,move5),(11,move0),
    (11,move0),(14,move27),(14,move27),(17,move24),(17,move24),
    (17,move46),(17,move46),(13,move0),(13,move0),(17,move0),
    (17,move0),(18,move1),(18,move1),(18,move3),(18,move3),
    (13,move20),(13,move20),(17,move32),(17,move32),(18,move7),
    (18,move7),(18,move8),(18,move8),(13,move0),(13,move0),
    (17,move0),(17,move0),(18,move1),(18,move1),(18,move3),
    (18,move3),(13,move20),(13,move20),(17,move32),(17,move32),
    (18,move7),(18,move7),(18,move8),(18,move8)]

def branch5 : List (ℕ × Motion) :=
  [(11,move0),(11,move0),(22,move0),(22,move0),(24,move21),
    (24,move21),(24,move20),(24,move20),(11,move0),(11,move0),
    (22,move0),(22,move0),(24,move21),(24,move21),(24,move20),
    (24,move20),(11,move0),(11,move0),(22,move0),(22,move0),
    (24,move21),(24,move21),(24,move20),(24,move20),(11,move0),
    (11,move0),(22,move0),(22,move0),(24,move21),(24,move21),
    (24,move20),(24,move20),(21,move0),(21,move0),(23,move0),
    (23,move0),(24,move45),(24,move45),(24,move51),(24,move51),
    (21,move0),(21,move0),(23,move0),(23,move0),(24,move45),
    (24,move45),(24,move51),(24,move51),(21,move0),(21,move0),
    (23,move0),(23,move0),(24,move45),(24,move45),(24,move51),
    (24,move51),(21,move0),(21,move0),(23,move0),(23,move0),
    (24,move45),(24,move45),(24,move51),(24,move51)]

def branch6 : List (ℕ × Motion) :=
  [(7,move0),(13,move0),(15,move4),(17,move6),(17,move4),
    (18,move29),(17,move5),(18,move62),(12,move0),(13,move52),
    (16,move27),(17,move14),(17,move12),(19,move1),(17,move17),
    (19,move3),(7,move0),(13,move0),(15,move4),(17,move6),
    (17,move4),(18,move29),(17,move5),(18,move62),(12,move0),
    (13,move52),(16,move27),(17,move14),(17,move12),(19,move1),
    (17,move17),(19,move3),(13,move0),(7,move0),(17,move6),
    (15,move4),(18,move29),(17,move4),(18,move62),(17,move5),
    (13,move52),(12,move0),(17,move14),(16,move27),(19,move1),
    (17,move12),(19,move3),(17,move17),(13,move0),(7,move0),
    (17,move6),(15,move4),(18,move29),(17,move4),(18,move62),
    (17,move5),(13,move52),(12,move0),(17,move14),(16,move27),
    (19,move1),(17,move12),(19,move3),(17,move17)]

def branch7 : List (ℕ × Motion) :=
  [(12,move0),(21,move0),(23,move26),(23,move6),(25,move34),
    (25,move21),(25,move37),(25,move20),(12,move0),(21,move0),
    (23,move26),(23,move6),(25,move34),(25,move21),(25,move37),
    (25,move20),(12,move0),(21,move0),(23,move26),(23,move6),
    (25,move34),(25,move21),(25,move37),(25,move20),(12,move0),
    (21,move0),(23,move26),(23,move6),(25,move34),(25,move21),
    (25,move37),(25,move20),(21,move0),(12,move0),(23,move6),
    (23,move26),(25,move21),(25,move34),(25,move20),(25,move37),
    (21,move0),(12,move0),(23,move6),(23,move26),(25,move21),
    (25,move34),(25,move20),(25,move37),(21,move0),(12,move0),
    (23,move6),(23,move26),(25,move21),(25,move34),(25,move20),
    (25,move37),(21,move0),(12,move0),(23,move6),(23,move26),
    (25,move21),(25,move34),(25,move20),(25,move37)]

def branch8 : List (ℕ × Motion) :=
  [(13,move0),(13,move0),(24,move4),(24,move4),(24,move1),
    (24,move1),(24,move3),(24,move3),(21,move0),(21,move0),
    (25,move27),(25,move27),(25,move1),(25,move1),(25,move3),
    (25,move3),(13,move0),(13,move0),(24,move4),(24,move4),
    (24,move1),(24,move1),(24,move3),(24,move3),(21,move0),
    (21,move0),(25,move27),(25,move27),(25,move1),(25,move1),
    (25,move3),(25,move3),(13,move0),(13,move0),(24,move4),
    (24,move4),(24,move1),(24,move1),(24,move3),(24,move3),
    (21,move0),(21,move0),(25,move27),(25,move27),(25,move1),
    (25,move1),(25,move3),(25,move3),(13,move0),(13,move0),
    (24,move4),(24,move4),(24,move1),(24,move1),(24,move3),
    (24,move3),(21,move0),(21,move0),(25,move27),(25,move27),
    (25,move1),(25,move1),(25,move3),(25,move3)]

def branch10 : List (ℕ × Motion) :=
  [(8,move0),(14,move14),(14,move0),(14,move26),(19,move24),
    (19,move48),(19,move47),(19,move46),(14,move0),(14,move26),
    (8,move0),(14,move14),(19,move47),(19,move46),(19,move24),
    (19,move48),(14,move26),(14,move0),(14,move14),(8,move0),
    (19,move46),(19,move47),(19,move48),(19,move24),(14,move14),
    (8,move0),(14,move26),(14,move0),(19,move48),(19,move24),
    (19,move46),(19,move47),(19,move0),(19,move14),(19,move32),
    (19,move26),(19,move50),(19,move44),(19,move51),(19,move45),
    (19,move32),(19,move26),(19,move0),(19,move14),(19,move51),
    (19,move45),(19,move50),(19,move44),(19,move26),(19,move32),
    (19,move14),(19,move0),(19,move45),(19,move51),(19,move44),
    (19,move50),(19,move14),(19,move0),(19,move26),(19,move32),
    (19,move44),(19,move50),(19,move45),(19,move51)]

def branch11 : List (ℕ × Motion) :=
  [(14,move0),(22,move0),(14,move0),(22,move0),(25,move24),
    (25,move46),(25,move24),(25,move46),(14,move0),(22,move0),
    (14,move0),(22,move0),(25,move24),(25,move46),(25,move24),
    (25,move46),(22,move0),(14,move0),(22,move0),(14,move0),
    (25,move46),(25,move24),(25,move46),(25,move24),(22,move0),
    (14,move0),(22,move0),(14,move0),(25,move46),(25,move24),
    (25,move46),(25,move24),(25,move0),(25,move30),(25,move0),
    (25,move30),(25,move50),(25,move44),(25,move50),(25,move44),
    (25,move0),(25,move30),(25,move0),(25,move30),(25,move50),
    (25,move44),(25,move50),(25,move44),(25,move30),(25,move0),
    (25,move30),(25,move0),(25,move44),(25,move50),(25,move44),
    (25,move50),(25,move30),(25,move0),(25,move30),(25,move0),
    (25,move44),(25,move50),(25,move44),(25,move50)]

def branch13 : List (ℕ × Motion) :=
  [(15,move0),(15,move0),(24,move0),(24,move0),(23,move53),
    (23,move53),(24,move53),(24,move53),(15,move0),(15,move0),
    (24,move0),(24,move0),(23,move53),(23,move53),(24,move53),
    (24,move53),(23,move0),(23,move0),(24,move30),(24,move30),
    (23,move40),(23,move40),(26,move21),(26,move21),(23,move0),
    (23,move0),(24,move30),(24,move30),(23,move40),(23,move40),
    (26,move21),(26,move21),(24,move0),(24,move0),(15,move0),
    (15,move0),(24,move53),(24,move53),(23,move53),(23,move53),
    (24,move0),(24,move0),(15,move0),(15,move0),(24,move53),
    (24,move53),(23,move53),(23,move53),(24,move30),(24,move30),
    (23,move0),(23,move0),(26,move21),(26,move21),(23,move40),
    (23,move40),(24,move30),(24,move30),(23,move0),(23,move0),
    (26,move21),(26,move21),(23,move40),(23,move40)]

def branch14 : List (ℕ × Motion) :=
  [(9,move0),(17,move0),(17,move2),(18,move60),(16,move2),
    (17,move11),(17,move19),(19,move43),(16,move0),(17,move30),
    (17,move10),(19,move28),(19,move54),(20,move17),(20,move24),
    (16,move10),(17,move0),(9,move0),(18,move60),(17,move2),
    (17,move11),(16,move2),(19,move43),(17,move19),(17,move30),
    (16,move0),(19,move28),(17,move10),(20,move17),(19,move54),
    (16,move10),(20,move24),(17,move2),(18,move60),(9,move0),
    (17,move0),(17,move19),(19,move43),(16,move2),(17,move11),
    (17,move10),(19,move28),(16,move0),(17,move30),(20,move24),
    (16,move10),(19,move54),(20,move17),(18,move60),(17,move2),
    (17,move0),(9,move0),(19,move43),(17,move19),(17,move11),
    (16,move2),(19,move28),(17,move10),(17,move30),(16,move0),
    (16,move10),(20,move24),(20,move17),(19,move54)]

def branch15 : List (ℕ × Motion) :=
  [(16,move0),(23,move0),(25,move0),(25,move52),(27,move0),
    (27,move32),(27,move58),(27,move10),(16,move0),(23,move0),
    (25,move0),(25,move52),(27,move0),(27,move32),(27,move58),
    (27,move10),(23,move0),(16,move0),(25,move52),(25,move0),
    (27,move32),(27,move0),(27,move10),(27,move58),(23,move0),
    (16,move0),(25,move52),(25,move0),(27,move32),(27,move0),
    (27,move10),(27,move58),(25,move0),(25,move52),(16,move0),
    (23,move0),(27,move58),(27,move10),(27,move0),(27,move32),
    (25,move0),(25,move52),(16,move0),(23,move0),(27,move58),
    (27,move10),(27,move0),(27,move32),(25,move52),(25,move0),
    (23,move0),(16,move0),(27,move10),(27,move58),(27,move32),
    (27,move0),(25,move52),(25,move0),(23,move0),(16,move0),
    (27,move10),(27,move58),(27,move32),(27,move0)]

def branch16 : List (ℕ × Motion) :=
  [(17,move0),(17,move0),(24,move4),(24,move4),(25,move2),
    (25,move2),(25,move43),(25,move43),(23,move0),(23,move0),
    (25,move28),(25,move28),(27,move56),(27,move56),(27,move31),
    (27,move31),(17,move0),(17,move0),(24,move4),(24,move4),
    (25,move2),(25,move2),(25,move43),(25,move43),(23,move0),
    (23,move0),(25,move28),(25,move28),(27,move56),(27,move56),
    (27,move31),(27,move31),(24,move4),(24,move4),(17,move0),
    (17,move0),(25,move43),(25,move43),(25,move2),(25,move2),
    (25,move28),(25,move28),(23,move0),(23,move0),(27,move31),
    (27,move31),(27,move56),(27,move56),(24,move4),(24,move4),
    (17,move0),(17,move0),(25,move43),(25,move43),(25,move2),
    (25,move2),(25,move28),(25,move28),(23,move0),(23,move0),
    (27,move31),(27,move31),(27,move56),(27,move56)]

def branch18 : List (ℕ × Motion) :=
  [(18,move0),(24,move0),(18,move0),(24,move0),(24,move35),
    (25,move22),(24,move35),(25,move22),(24,move0),(18,move0),
    (24,move0),(18,move0),(25,move22),(24,move35),(25,move22),
    (24,move35),(24,move26),(25,move6),(24,move26),(25,move6),
    (25,move18),(27,move40),(25,move18),(27,move40),(25,move6),
    (24,move26),(25,move6),(24,move26),(27,move40),(25,move18),
    (27,move40),(25,move18),(18,move0),(24,move0),(18,move0),
    (24,move0),(24,move35),(25,move22),(24,move35),(25,move22),
    (24,move0),(18,move0),(24,move0),(18,move0),(25,move22),
    (24,move35),(25,move22),(24,move35),(24,move26),(25,move6),
    (24,move26),(25,move6),(25,move18),(27,move40),(25,move18),
    (27,move40),(25,move6),(24,move26),(25,move6),(24,move26),
    (27,move40),(25,move18),(27,move40),(25,move18)]

def branch20 : List (ℕ × Motion) :=
  [(19,move0),(25,move14),(25,move0),(25,move26),(26,move1),
    (27,move55),(27,move63),(27,move61),(25,move0),(25,move26),
    (19,move0),(25,move14),(27,move63),(27,move61),(26,move1),
    (27,move55),(25,move26),(25,move0),(25,move14),(19,move0),
    (27,move61),(27,move63),(27,move55),(26,move1),(25,move14),
    (19,move0),(25,move26),(25,move0),(27,move55),(26,move1),
    (27,move61),(27,move63),(19,move0),(25,move14),(25,move0),
    (25,move26),(26,move1),(27,move55),(27,move63),(27,move61),
    (25,move0),(25,move26),(19,move0),(25,move14),(27,move63),
    (27,move61),(26,move1),(27,move55),(25,move26),(25,move0),
    (25,move14),(19,move0),(27,move61),(27,move63),(27,move55),
    (26,move1),(25,move14),(19,move0),(25,move26),(25,move0),
    (27,move55),(26,move1),(27,move61),(27,move63)]

def branch23 : List (ℕ × Motion) :=
  [(20,move0),(27,move53),(27,move59),(27,move62),(27,move0),
    (27,move57),(27,move9),(27,move64),(27,move0),(27,move57),
    (27,move9),(27,move64),(20,move0),(27,move53),(27,move59),
    (27,move62),(27,move53),(20,move0),(27,move62),(27,move59),
    (27,move57),(27,move0),(27,move64),(27,move9),(27,move57),
    (27,move0),(27,move64),(27,move9),(27,move53),(20,move0),
    (27,move62),(27,move59),(27,move9),(27,move64),(27,move0),
    (27,move57),(27,move59),(27,move62),(20,move0),(27,move53),
    (27,move59),(27,move62),(20,move0),(27,move53),(27,move9),
    (27,move64),(27,move0),(27,move57),(27,move64),(27,move9),
    (27,move57),(27,move0),(27,move62),(27,move59),(27,move53),
    (20,move0),(27,move62),(27,move59),(27,move53),(20,move0),
    (27,move64),(27,move9),(27,move57),(27,move0)]

def branch25 : List (ℕ × Motion) :=
  [(1,move0),(1,move0),(3,move0),(3,move0),(3,move1),
    (3,move1),(3,move3),(3,move3),(4,move0),(4,move0),
    (5,move48),(5,move48),(5,move53),(5,move53),(5,move31),
    (5,move31),(6,move0),(6,move0),(6,move49),(6,move49),
    (7,move24),(7,move24),(7,move46),(7,move46),(6,move25),
    (6,move25),(6,move47),(6,move47),(7,move47),(7,move47),
    (7,move25),(7,move25),(6,move34),(6,move34),(7,move36),
    (7,move36),(6,move33),(6,move33),(7,move35),(7,move35),
    (6,move21),(6,move21),(7,move23),(7,move23),(6,move22),
    (6,move22),(7,move22),(7,move22),(6,move37),(6,move37),
    (7,move39),(7,move39),(7,move38),(7,move38),(6,move38),
    (6,move38),(6,move20),(6,move20),(7,move41),(7,move41),
    (7,move42),(7,move42),(6,move40),(6,move40)]

def branch26 : List (ℕ × Motion) :=
  [(3,move0),(3,move0),(3,move0),(3,move0),(10,move0),
    (10,move0),(10,move0),(10,move0),(11,move48),(11,move48),
    (11,move48),(11,move48),(12,move48),(12,move48),(12,move48),
    (12,move48),(11,move24),(11,move24),(11,move24),(11,move24),
    (12,move24),(12,move24),(12,move24),(12,move24),(11,move25),
    (11,move25),(11,move25),(11,move25),(12,move25),(12,move25),
    (12,move25),(12,move25),(13,move2),(13,move2),(13,move2),
    (13,move2),(13,move35),(13,move35),(13,move35),(13,move35),
    (13,move23),(13,move23),(13,move23),(13,move23),(13,move22),
    (13,move22),(13,move22),(13,move22),(13,move39),(13,move39),
    (13,move39),(13,move39),(13,move38),(13,move38),(13,move38),
    (13,move38),(13,move41),(13,move41),(13,move41),(13,move41),
    (13,move42),(13,move42),(13,move42),(13,move42)]

def branch27 : List (ℕ × Motion) :=
  [(10,move0),(10,move0),(10,move0),(10,move0),(10,move0),
    (10,move0),(10,move0),(10,move0),(21,move31),(21,move31),
    (21,move31),(21,move31),(21,move31),(21,move31),(21,move31),
    (21,move31),(21,move4),(21,move4),(21,move4),(21,move4),
    (21,move4),(21,move4),(21,move4),(21,move4),(21,move25),
    (21,move25),(21,move25),(21,move25),(21,move25),(21,move25),
    (21,move25),(21,move25),(21,move2),(21,move2),(21,move2),
    (21,move2),(21,move2),(21,move2),(21,move2),(21,move2),
    (21,move22),(21,move22),(21,move22),(21,move22),(21,move22),
    (21,move22),(21,move22),(21,move22),(21,move38),(21,move38),
    (21,move38),(21,move38),(21,move38),(21,move38),(21,move38),
    (21,move38),(21,move41),(21,move41),(21,move41),(21,move41),
    (21,move41),(21,move41),(21,move41),(21,move41)]
end

-- PencilWitnesses
/-! All 1,344 local extension tests are kernel reductions. -/
section
theorem checkBranch0 :
    witnesses pencil0 [pencil0,pencil25,pencil2] (List.range 64) branch0 = true := by
  decide +kernel

theorem checkBranch1 :
    witnesses pencil1 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch1 = true := by
  decide +kernel

theorem checkBranch2 :
    witnesses pencil2 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14] (List.range 64) branch2 = true := by
  decide +kernel

theorem checkBranch3 :
    witnesses pencil3 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch3 = true := by
  decide +kernel

theorem checkBranch4 :
    witnesses pencil4 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch4 = true := by
  decide +kernel

theorem checkBranch5 :
    witnesses pencil5 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch5 = true := by
  decide +kernel

theorem checkBranch6 :
    witnesses pencil6 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch6 = true := by
  decide +kernel

theorem checkBranch7 :
    witnesses pencil7 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch7 = true := by
  decide +kernel

theorem checkBranch8 :
    witnesses pencil8 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch8 = true := by
  decide +kernel

theorem checkBranch10 :
    witnesses pencil10 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch10 = true := by
  decide +kernel

theorem checkBranch11 :
    witnesses pencil11 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch11 = true := by
  decide +kernel

theorem checkBranch13 :
    witnesses pencil13 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch13 = true := by
  decide +kernel

theorem checkBranch14 :
    witnesses pencil14 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch14 = true := by
  decide +kernel

theorem checkBranch15 :
    witnesses pencil15 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch15 = true := by
  decide +kernel

theorem checkBranch16 :
    witnesses pencil16 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch16 = true := by
  decide +kernel

theorem checkBranch18 :
    witnesses pencil18 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch18 = true := by
  decide +kernel

theorem checkBranch20 :
    witnesses pencil20 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch20 = true := by
  decide +kernel

theorem checkBranch23 :
    witnesses pencil23 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch23 = true := by
  decide +kernel

theorem checkBranch25 :
    witnesses pencil25 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14] (List.range 64) branch25 = true := by
  decide +kernel

theorem checkBranch26 :
    witnesses pencil26 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] (List.range 64) branch26 = true := by
  decide +kernel

theorem checkBranch27 :
    witnesses pencil27 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] (List.range 64) branch27 = true := by
  decide +kernel
end

-- PencilGrowth
/-! Advance the certificate by one column, with no restriction on the later columns. -/
section
theorem reached_take {n : ℕ} {ts : List Pencil} (k : ℕ) (h : Reached n ts) :
    Reached n (ts.take k) :=
  fun t m => h t (List.mem_of_mem_take m)

theorem advance0 {n : ℕ} (h : Reached n [pencil0,pencil25,pencil2]) :
    Reached (n+1) [pencil0] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine pencil_cons (pencil_step z h branch0 checkBranch0) ?_
  exact pencil_nil _

theorem advance1 {n : ℕ} (h : Reached n [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14]) :
    Reached (n+1) [pencil0,pencil25,pencil2] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine pencil_cons (pencil_step z (reached_take 3 h) branch0 checkBranch0) ?_
  refine pencil_cons (pencil_step z h branch25 checkBranch25) ?_
  refine pencil_cons (pencil_step z h branch2 checkBranch2) ?_
  exact pencil_nil _

theorem advance2 {n : ℕ} (h : Reached n [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23]) :
    Reached (n+1) [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine pencil_cons (pencil_step z (reached_take 3 h) branch0 checkBranch0) ?_
  refine pencil_cons (pencil_step z (reached_take 10 h) branch25 checkBranch25) ?_
  refine pencil_cons (pencil_step z (reached_take 10 h) branch2 checkBranch2) ?_
  refine pencil_cons (pencil_step z h branch26 checkBranch26) ?_
  refine pencil_cons (pencil_step z h branch1 checkBranch1) ?_
  refine pencil_cons (pencil_step z h branch3 checkBranch3) ?_
  refine pencil_cons (pencil_step z h branch4 checkBranch4) ?_
  refine pencil_cons (pencil_step z h branch6 checkBranch6) ?_
  refine pencil_cons (pencil_step z h branch10 checkBranch10) ?_
  refine pencil_cons (pencil_step z h branch14 checkBranch14) ?_
  exact pencil_nil _

theorem advance3 {n : ℕ} (h : Reached n [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24]) :
    Reached (n+1) [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23] := by
  have z := h pencil0 (List.mem_cons_self ..)
  refine pencil_cons (pencil_step z (reached_take 3 h) branch0 checkBranch0) ?_
  refine pencil_cons (pencil_step z (reached_take 10 h) branch25 checkBranch25) ?_
  refine pencil_cons (pencil_step z (reached_take 10 h) branch2 checkBranch2) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch26 checkBranch26) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch1 checkBranch1) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch3 checkBranch3) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch4 checkBranch4) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch6 checkBranch6) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch10 checkBranch10) ?_
  refine pencil_cons (pencil_step z (reached_take 21 h) branch14 checkBranch14) ?_
  refine pencil_cons (pencil_step z h branch27 checkBranch27) ?_
  refine pencil_cons (pencil_step z h branch5 checkBranch5) ?_
  refine pencil_cons (pencil_step z h branch7 checkBranch7) ?_
  refine pencil_cons (pencil_step z h branch8 checkBranch8) ?_
  refine pencil_cons (pencil_step z h branch11 checkBranch11) ?_
  refine pencil_cons (pencil_step z h branch13 checkBranch13) ?_
  refine pencil_cons (pencil_step z h branch15 checkBranch15) ?_
  refine pencil_cons (pencil_step z h branch16 checkBranch16) ?_
  refine pencil_cons (pencil_step z h branch18 checkBranch18) ?_
  refine pencil_cons (pencil_step z h branch20 checkBranch20) ?_
  refine pencil_cons (pencil_step z h branch23 checkBranch23) ?_
  exact pencil_nil _
end

-- PencilClassification
/-! Only the 22 nontrivial representatives remain, with no geometric classification assumed. -/
section
def Listed (s : Pencil) := Suitable s.left s.right

def TwentyTwoPencils : Prop :=
  ∀ s ∈ [pencil3,pencil4,pencil5,pencil6,pencil7,pencil8,pencil9,pencil10,pencil11,pencil12,pencil13,pencil14,
    pencil15,pencil16,pencil17,pencil18,pencil19,pencil20,pencil21,pencil22,pencil23,pencil24], Listed s

theorem start_table (known : TwentyTwoPencils) : Reached 0 [pencil0,pencil25,pencil2,pencil26,pencil1,pencil3,pencil4,pencil6,pencil10,pencil14,pencil27,pencil5,
    pencil7,pencil8,pencil11,pencil13,pencil15,pencil16,pencil18,pencil20,pencil23,pencil9,pencil12,pencil17,
    pencil19,pencil21,pencil22,pencil24] := by
  refine pencil_cons (pencil_end (s := pencil0) (pencil_trivial pencil0 (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil25) (pencil_trivial pencil25 (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil2) (pencil_trivial pencil2 (List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil26) (pencil_trivial pencil26 (List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil1) (pencil_trivial pencil1 (List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil3) (known pencil3 (List.mem_iff_getElem.mpr ⟨0,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil4) (known pencil4 (List.mem_iff_getElem.mpr ⟨1,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil6) (known pencil6 (List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil10) (known pencil10 (List.mem_iff_getElem.mpr ⟨7,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil14) (known pencil14 (List.mem_iff_getElem.mpr ⟨11,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil27) (pencil_trivial pencil27 (List.mem_iff_getElem.mpr ⟨3,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil5) (known pencil5 (List.mem_iff_getElem.mpr ⟨2,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil7) (known pencil7 (List.mem_iff_getElem.mpr ⟨4,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil8) (known pencil8 (List.mem_iff_getElem.mpr ⟨5,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil11) (known pencil11 (List.mem_iff_getElem.mpr ⟨8,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil13) (known pencil13 (List.mem_iff_getElem.mpr ⟨10,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil15) (known pencil15 (List.mem_iff_getElem.mpr ⟨12,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil16) (known pencil16 (List.mem_iff_getElem.mpr ⟨13,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil18) (known pencil18 (List.mem_iff_getElem.mpr ⟨15,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil20) (known pencil20 (List.mem_iff_getElem.mpr ⟨17,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil23) (known pencil23 (List.mem_iff_getElem.mpr ⟨20,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil9) (known pencil9 (List.mem_iff_getElem.mpr ⟨6,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil12) (known pencil12 (List.mem_iff_getElem.mpr ⟨9,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil17) (known pencil17 (List.mem_iff_getElem.mpr ⟨14,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil19) (known pencil19 (List.mem_iff_getElem.mpr ⟨16,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil21) (known pencil21 (List.mem_iff_getElem.mpr ⟨18,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil22) (known pencil22 (List.mem_iff_getElem.mpr ⟨19,by decide,rfl⟩))) ?_
  refine pencil_cons (pencil_end (s := pencil24) (known pencil24 (List.mem_iff_getElem.mpr ⟨21,by decide,rfl⟩))) ?_
  exact pencil_nil _

theorem finite_of_list (known : TwentyTwoPencils) : FiniteCover := by
  have h := advance0 (advance1 (advance2 (advance3 (start_table known))))
  have p := h pencil0 (List.mem_cons_self ..)
  have a : pencil0.rel = fun _ => True := by
    funext x
    apply propext
    rw [Pencil.rel,pencil_relation,iff_true]
    intro i
    have z : pencil0.col i = 0 := by fin_cases i <;> rfl
    rw [z]
    have b : rowBit 0 = 0 := by
      apply LinearMap.ext
      intro v
      rw [rowBit_apply,digit_zero,digit_zero,digit_zero]
      simp
    simp [sixBit,b]
  rw [a] at p
  exact complete_cover p
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd FourSpace

-- PackedHitIndex
/-! A set of distinct ten-bit points gives one bit at the base of each occupied lane. -/
section
def indicators (xs : List ℕ) : ℕ := (xs.map (fun x => 1 <<< (40*x))).sum

theorem indicators_lane (xs : List ℕ) (nd : (xs.map unpack).Nodup)
    (b : ∀ x ∈ xs, x < 1024) :
    ∀ k < 1024, lane 40 k (indicators xs) =
      if unpack k ∈ (xs.map unpack).toFinset then 1 else 0 := by
  induction xs with
  | nil => simp [indicators,lane_eq]
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have bx := b x List.mem_cons_self
    have tail := ih nd.2 (fun y m => b _ (List.mem_cons_of_mem _ m))
    have bound (k : ℕ) (hk : k < 1024) :
        lane 40 k (1 <<< (40*x)) + lane 40 k (indicators xs) < 2^40 := by
      rw [lane_bit (by decide),tail k hk]
      split_ifs <;> decide
    intro k hk
    change lane 40 k ((1 <<< (40*x)) + indicators xs) = _
    rw [lane_add bound k hk,lane_bit (by decide),tail k hk]
    by_cases e : k = x
    · subst k
      simp [nd.1]
    have ne : unpack k ≠ unpack x := fun eq => e (unpack_inj hk bx eq)
    simp [e,ne]
end

-- PackedHitRow
/-! One packed row charges exactly its own weight to the points of its four-space. -/
section
def BlockRow.hits (t : BlockRow) : ℕ := t.w * indicators t.points

theorem hits_unfold (t : BlockRow)
    (pts : (t.points.map unpack).toFinset = t.big.q.points)
    (nd : (t.points.map unpack).Nodup) (sm : ∀ x ∈ t.points, x < 1024)
    (b : t.w < 2^40) (k : ℕ) (hk : k < 1024) :
    lane 40 k t.hits = Big.hit (unpack k) t.big := by
  have mul (j : ℕ) (hj : j < 1024) :
      t.w * lane 40 j (indicators t.points) < 2^40 := by
    rw [indicators_lane _ nd sm j hj]
    split
    · simpa
    · simp
  rw [BlockRow.hits,lane_mul mul k hk,indicators_lane _ nd sm k hk,pts,Big.hit]
  split <;> simp [BlockRow.big]
end

end Audit43.Binary.Eight.Coverage.PriceList
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

-- MatrixPanel
/-! Packed three-by-four matrices with one bit for each evaluation point. -/
section
structure Grid where
  a : Panel
  b : Panel
  c : Panel
  d : Panel

def Grid.col (g : Grid) : Fin 4 → Panel := ![g.a,g.b,g.c,g.d]

def Grid.read (g : Grid) (k : ℕ) : Box :=
  ∑ i, (LinearMap.proj i : Geo.D V).smulRight ((g.col i).read k)

def Grid.row (g : Grid) (m : ℕ) : ℕ :=
  g.a.line m ||| g.b.line m ||| g.c.line m ||| g.d.line m

def Grid.eqn (g : Grid) (s : Pencil) : ℕ :=
  g.a.line s.a ^^^ g.b.line s.b ^^^ g.c.line s.c ^^^ g.d.line s.d

def Grid.eqn' (g : Grid) (s : Pencil) : ℕ :=
  g.a.line (s.a / 8) ^^^ g.b.line (s.b / 8) ^^^ g.c.line (s.c / 8) ^^^ g.d.line (s.d / 8)

theorem grid_column (g : Grid) (k : ℕ) (i : Fin 4) :
    g.read k (Pi.single i 1) = (g.col i).read k := by
  simp [Grid.read,LinearMap.sum_apply,Pi.single_apply,ite_smul]

theorem grid_ext {Y : Type} [AddCommGroup Y] [Module F Y] {f g : MatL V Y}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  apply LinearMap.ext
  intro x
  have e : ∑ i, x i • (Pi.single i 1 : V) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,map_smul,h]

theorem grid_row (g : Grid) (k m : ℕ) :
    digit k (g.row m) = 0 ↔ (rowBit m).comp (g.read k) = 0 := by
  simp only [Grid.row,digit_or,panel_line]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    apply grid_ext
    intro i
    rw [LinearMap.comp_apply,grid_column]
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  intro e
  have each (i : Fin 4) : rowBit m ((g.col i).read k) = 0 := by
    rw [← grid_column,← LinearMap.comp_apply,e]
    rfl
  exact ⟨⟨⟨each 0,each 1⟩,each 2⟩,each 3⟩

theorem grid_equation (g : Grid) (f : Fin 4 → ℕ) (k : ℕ) :
    bitEquation f (g.read k) =
      digit k (g.a.line (f 0) ^^^ g.b.line (f 1) ^^^ g.c.line (f 2) ^^^ g.d.line (f 3)) := by
  have e (i : Fin 4) : probeL (rowBit (f i)) (Pi.single i 1) (g.read k) =
      rowBit (f i) ((g.col i).read k) := by rw [← grid_column]; rfl
  rw [bitEquation,LinearMap.sum_apply]
  simp only [Fin.sum_univ_four,e,digit_xor,panel_line,add_assoc]
  rfl

theorem grid_mem (g : Grid) (s : Pencil) (k : ℕ) (a : g.eqn s = 0) (b : g.eqn' s = 0) :
    g.read k ∈ s.left.ker ⊓ s.right.ker := by
  constructor
  · apply LinearMap.mem_ker.mpr
    rw [Pencil.left,grid_equation]
    change digit k (g.eqn s) = 0
    rw [a,digit_zero]
  · apply LinearMap.mem_ker.mpr
    rw [Pencil.right,grid_equation]
    change digit k (g.eqn' s) = 0
    rw [b,digit_zero]
end

-- ChartColumnsRank
/-! The rank of a three-row matrix follows from its eight binary combinations. -/
section
theorem row_bits_bijective : Function.Bijective (fun m : Fin 8 => rowBit m.val) := by
  let : Fintype (Geo.D Block.Trip) := Fintype.ofEquiv _
    (finBasis F (Geo.D Block.Trip)).equivFun.toEquiv.symm
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨fun l => ?_,?_⟩
  · obtain ⟨m,h⟩ := all_row_bits l
    exact ⟨m,h.symm⟩
  rw [Fintype.card_fin,cardF,finrank_linearMap_self]
  simp [Block.Trip]

def zeroRows (y : Box) : ℕ :=
  (Finset.univ.filter fun m : Fin 8 => (rowBit m.val).comp y = 0).card

theorem dual_zero_iff (y : Box) (l : Geo.D Block.Trip) :
    l.comp y = 0 ↔ l ∈ y.range.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · rintro e _ ⟨x,rfl⟩
    exact DFunLike.congr_fun e x
  exact fun h => LinearMap.ext fun x => h _ ⟨x,rfl⟩

theorem rank_times_rows (y : Box) : 2 ^ rho y * zeroRows y = 8 := by
  let : Fintype (Geo.D Block.Trip) := Fintype.ofEquiv _
    (finBasis F (Geo.D Block.Trip)).equivFun.toEquiv.symm
  let e : Fin 8 ≃ Geo.D Block.Trip := Equiv.ofBijective _ row_bits_bijective
  let f : {m : Fin 8 // (rowBit m.val).comp y = 0} ≃ y.range.dualAnnihilator :=
    Equiv.subtypeEquiv e (fun m => dual_zero_iff y (rowBit m.val))
  unfold zeroRows rho
  rw [← Fintype.card_subtype,Fintype.card_congr f,cardF,← pow_add,
    Subspace.finrank_add_finrank_dualAnnihilator_eq]
  simp [Block.Trip]

theorem rank_of_zeroRows (y : Box) {r : ℕ} (h : 2 ^ r * zeroRows y = 8) :
    r = rho y := by
  have nz : 0 < zeroRows y := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at h; contradiction)
  exact Nat.pow_right_injective (by decide : 2 ≤ 2)
    (Nat.eq_of_mul_eq_mul_right nz (h.trans (rank_times_rows y).symm))
end

-- RankMasks
/-! Masks for seven nonzero row combinations compute both bits of every rank. -/
section
def byMasks (h l k : ℕ) : ℕ := (digit k h).val * 2 + (digit k l).val

/-- The mask of points detected by at least six of the seven nontrivial rows. -/
def high (v : ℕ → ℕ) : ℕ :=
  let a := v 1 &&& v 2
  let b := v 3 &&& v 4
  let c := v 5 &&& v 6
  let full := a &&& b
  let three := ((v 1 ||| v 2) &&& b) ||| (a &&& (v 3 ||| v 4))
  let two := c ||| ((v 5 ||| v 6) &&& v 7)
  (full &&& two) ||| (three &&& c &&& v 7)

/-- The parity of the three nested masks for at least one, six or seven hits. -/
def low (v : ℕ → ℕ) : ℕ :=
  let anyHit := v 1 ||| v 2 ||| v 3 ||| v 4 ||| v 5 ||| v 6 ||| v 7
  let allHit := v 1 &&& v 2 &&& v 3 &&& v 4 &&& v 5 &&& v 6 &&& v 7
  anyHit ^^^ high v ^^^ allHit

def countRank (v : ℕ → ℕ) (k : ℕ) : ℕ := byMasks (high v) (low v) k

theorem count_rank_masks (v : ℕ → ℕ) : countRank v = byMasks (high v) (low v) := rfl

theorem count_rank_zero (v : ℕ → ℕ) (k : ℕ) :
    countRank v k = 0 ↔ digit k (high v ||| low v) = 0 := by
  rw [count_rank_masks,byMasks,digit_or]
  have e : ∀ a b : F, a.val * 2 + b.val = 0 ↔ a = 0 ∧ b = 0 := by decide
  exact e _ _

theorem digit_nul (k n : ℕ) : n.testBit k = false ↔ digit k n = 0 := by
  unfold digit
  cases n.testBit k <;> decide

theorem row_hit_zero (v : ℕ → ℕ) (k : ℕ) (y : Box)
    (s : ∀ m : Fin 8, digit k (v m.val) = 0 ↔ (rowBit m.val).comp y = 0) :
    (v 0).testBit k = false := by
  apply (digit_nul k _).mpr
  apply (s 0).mpr
  exact LinearMap.ext fun z => by
    change rowBit 0 (y z) = 0
    simp [rowBit_apply,digit_zero]
end

-- RankMasksCount
/-! The eight row combinations have one, two, four or eight zeros. -/
section
def miss (b : Bool) : ℕ := if b = false then 1 else 0

def misses (a b c d e f g : Bool) : ℕ :=
  1 + (miss a + (miss b + (miss c + (miss d + (miss e + (miss f + miss g))))))

theorem miss_count (v : ℕ → ℕ) (k : ℕ) (y : Box)
    (s : ∀ m : Fin 8, digit k (v m.val) = 0 ↔ (rowBit m.val).comp y = 0) :
    zeroRows y = misses ((v 1).testBit k) ((v 2).testBit k) ((v 3).testBit k)
      ((v 4).testBit k) ((v 5).testBit k) ((v 6).testBit k) ((v 7).testBit k) := by
  have aux (m : Fin 8) := (digit_nul k _).trans (s m)
  have h : zeroRows y =
      (Finset.univ.filter fun m : Fin 8 => (v m.val).testBit k = false).card := by
    apply congrArg Finset.card
    exact Finset.filter_congr (fun m _ => (aux m).symm)
  rw [h]
  simp only [Fin.card_filter_univ_succ',Fin.val_zero,Fin.val_succ,
    row_hit_zero v k y s,ite_true,Finset.univ_eq_empty,Finset.filter_empty,
    Finset.card_empty,add_zero]
  rfl

theorem zeroRows_cases (y : Box) :
    zeroRows y = 1 ∨ zeroRows y = 2 ∨ zeroRows y = 4 ∨ zeroRows y = 8 := by
  have h := rank_times_rows y
  have b : rho y ≤ 3 := (Submodule.finrank_le y.range).trans (by simp [Block.Trip])
  interval_cases rho y <;> norm_num at h <;> omega
end

-- RankMasksProof
/-! Kernel check of the seven-input bit calculation, followed by the rank theorem. -/
section
def maskHi (a b c d e f g : Bool) : Bool :=
  let j := a && b
  let k := c && d
  let t := e && f
  let full := j && k
  let three := ((a || b) && k) || (j && (c || d))
  let two := t || ((e || f) && g)
  (full && two) || (three && t && g)

def maskLo (a b c d e f g : Bool) : Bool :=
  (a || b || c || d || e || f || g) ^^ maskHi a b c d e f g ^^ (a && b && c && d && e && f && g)

def maskValue (a b c d e f g : Bool) : ℕ :=
  (if maskHi a b c d e f g then (1 : F) else 0).val * 2 +
  (if maskLo a b c d e f g then (1 : F) else 0).val

theorem mask_value (v : ℕ → ℕ) (k : ℕ) :
    countRank v k = maskValue ((v 1).testBit k) ((v 2).testBit k) ((v 3).testBit k)
      ((v 4).testBit k) ((v 5).testBit k) ((v 6).testBit k) ((v 7).testBit k) := by
  simp only [countRank,byMasks,digit,low,high,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_and]
  rfl

theorem mask_misses : ∀ a b c d e f g : Bool,
    let z := misses a b c d e f g
    z = 1 ∨ z = 2 ∨ z = 4 ∨ z = 8 → 2 ^ maskValue a b c d e f g * z = 8 := by
  decide +kernel

theorem count_rank (v : ℕ → ℕ) (k : ℕ) (y : Box)
    (s : ∀ m : Fin 8, digit k (v m.val) = 0 ↔ (rowBit m.val).comp y = 0) :
    countRank v k = rho y := by
  have z := zeroRows_cases y
  apply rank_of_zeroRows
  rw [miss_count v k y s] at z ⊢
  rw [mask_value]
  exact mask_misses _ _ _ _ _ _ _ z
end

-- TenGrid
/-! A grid of twelve linear forms supplies a linear chart and its two rank masks. -/
section
def Panel.expand (p : Panel) (w : ℕ) : Panel :=
  ⟨tenMask w p.u,tenMask w p.v,tenMask w p.w⟩

def Grid.expand (g : Grid) (w : ℕ) : Grid :=
  ⟨g.a.expand w,g.b.expand w,g.c.expand w,g.d.expand w⟩

def Panel.form (p : Panel) : MatL Ten Block.Trip :=
  LinearMap.pi ![frequency (unpack p.u),frequency (unpack p.v),frequency (unpack p.w)]

theorem expand_read (p : Panel) {w : ℕ} (h : 0 < w) (x : Ten) :
    (p.expand w).read (w * key x) = p.form x := by
  funext i
  fin_cases i
  · exact ten_value h x p.u
  · exact ten_value h x p.v
  · exact ten_value h x p.w

def Grid.chart (g : Grid) : MatL Ten Box where
  toFun x := ∑ i, (LinearMap.proj i : Geo.D V).smulRight ((g.col i).form x)
  map_add' x y := by
    simp only [map_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => LinearMap.ext fun v => ?_)
    exact smul_add _ _ _
  map_smul' r x := by
    simp only [map_smul,RingHom.id_apply,Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => LinearMap.ext fun v => ?_)
    exact smul_comm (v i) r _

theorem grid_value (g : Grid) {w : ℕ} (h : 0 < w) (x : Ten) :
    (g.expand w).read (w * key x) = g.chart x := by
  unfold Grid.read
  change _ = ∑ i, (LinearMap.proj i : Geo.D V).smulRight ((g.col i).form x)
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (g.expand w).col i = (g.col i).expand w := by fin_cases i <;> rfl
  rw [e,expand_read _ h]

theorem grid_rank (g : Grid) {w : ℕ} (h : 0 < w) (x : Ten) :
    countRank (g.expand w).row (w * key x) = rho (g.chart x) := by
  rw [← grid_value g h x]
  apply count_rank
  exact fun m => grid_row _ _ _
end

-- GridProfile
/-! A pair of rank masks and the three constraints checked on a full grid. -/
section
def Grid.ranks (g : Grid) := countRank (g.expand 1).row

def Grid.topMask (g : Grid) := high (g.expand 40).row &&& low (g.expand 40).row

def Grid.ok (g : Grid) (s : Pencil) : Bool :=
  let q := g.expand 1
  (q.eqn s == 0) && (q.eqn' s == 0) && ((high q.row ||| low q.row) == 2^1024-2)

theorem chart_profile (g : Grid) (x : Ten) : g.ranks (key x) = rho (g.chart x) := by
  simpa only [Grid.ranks,one_mul] using grid_rank g (w:=1) (by decide) x

theorem rank3_bit (g : Grid) (x : Ten) (h : g.ranks (key x) = 3) :
    g.topMask.testBit (40*key x) = true := by
  rw [chart_profile,← grid_rank g (w:=40) (by decide)] at h
  unfold countRank byMasks digit at h
  rw [Grid.topMask,Nat.testBit_and]
  generalize (high (g.expand 40).row).testBit (40*key x) = a at *
  generalize (low (g.expand 40).row).testBit (40*key x) = b at *
  cases a <;> cases b <;> revert h <;> decide

theorem nonzero_grid {g : Grid} {s : Pencil} (ok : g.ok s = true) :
    Function.Injective g.chart := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x e
  have r := (chart_profile g x).trans ((rho_zero _).mpr e)
  rw [Grid.ranks,count_rank_zero,(Bool.and_eq_true_iff.mp ok).2 |> eq_of_beq] at r
  by_contra n
  have pos : 1 ≤ key x := Nat.pos_of_ne_zero fun z =>
    n ((unpack_key x).symm.trans ((congrArg unpack z).trans unpack_zero))
  have b := key_lt x
  have bits : 2^1024-2 = (2^1024-1) ^^^ (1:ℕ) := by decide +kernel
  rw [bits,digit,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true b,
    Nat.testBit_lt_two_pow (show 1 < 2^(key x) from Nat.one_lt_pow (by omega) (by decide))] at r
  contradiction

theorem grid_supplied {g : Grid} {s : Pencil} (ok : g.ok s = true)
    (h : Checked (fun x => g.ranks (key x))) : Suitable s.left s.right := by
  intro _ _ _
  right
  refine ⟨g.chart,nonzero_grid ok,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨a,b,_⟩ := (show (g.expand 1).eqn s = 0 ∧ (g.expand 1).eqn' s = 0 ∧
        (high (g.expand 1).row ||| low (g.expand 1).row) = 2^1024-2 from
        by simpa only [Grid.ok,Bool.and_eq_true,beq_iff_eq,and_assoc] using ok)
    rw [← grid_value g (w:=1) (by decide)]
    exact grid_mem _ s _ a b
  simpa only [chart_profile] using h
end

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd FourSpace

-- PackedCheck
/-! One Boolean test for each four-space certificate. The rank masks are supplied as hints and checked. -/
section
structure Weights where
  blocks : List BlockRow
  planes : List PlaneRow
  cap : ℕ
  floor : ℕ

def Weights.verify (z : Weights) (r : ℕ → ℕ) (mask : ℕ) : Bool :=
  let A := z.blocks
  let B := z.planes
  let Z := (B.map PlaneRow.w).sum
  decide ((A.map BlockRow.w).sum + Z < 2^39) &&
  decide (z.cap < 2^39) && decide (z.floor ≤ 2^39) &&
  A.all (fun t => t.ok r) && B.all (fun p => p.ok r) &&
  decide (11*z.cap + (A.map (fun t => t.cost r)).sum + 11*Z < 34*z.floor) &&
  capTest (A.map BlockRow.hits).sum z.cap mask &&
  floorTest ((A.map BlockRow.misses).sum + (B.map PlaneRow.misses).sum) z.floor

def tableCheck (s : Pencil) (g : Grid) (h l : ℕ) (z : Weights) : Bool :=
  g.ok s && (high (g.expand 1).row == h) && (low (g.expand 1).row == l) &&
  z.verify (byMasks h l) g.topMask
end

-- GridData
/-! Twelve linear forms per grid and the two bits of each asserted rank. -/
section
def grid3 : Grid := ⟨⟨0,1,64⟩,⟨1,8,128⟩,⟨2,16,256⟩,⟨4,32,512⟩⟩
def hi3 : ℕ := 0xfffffffffffffffefefffffffffffffefffffffffffffffeffbeffffffffffbefffffffffffffffefffffefffffffffefffffffffffffffeffffffeeffffffeefffffffffffffffefffffffffefffffefffffffffffffffefffffffffffafffafffffffffffffffefffffffffffffefefffffffffffffffefebefeeefefafeaa
def lo3 : ℕ := 0x54bcfee6fedafe2b2b3e7a6e6e7a3e2bfc14f6eedefa7eabbeebbeaabeaabeebfeb654ecfe7afe8bda9e8bce9edace8bf6befc447efadeabeeaaeebbeeaaeebbfe9efe6e54f8fea3e6b6b6e6a3f2f2a3debe7eeefc50f6abfaaafaaafaaffaaffe3efecefef254a9bcbcececf8f8a9a97ebedeeef6fafc010141011101050154

def grid4 : Grid := ⟨⟨0,8,64⟩,⟨1,0,128⟩,⟨2,16,256⟩,⟨4,32,512⟩⟩
def hi4 : ℕ := 0xfffffffffffffffeffffffffffffff7efefffffffffffffeffbeffffffffffbefffffffffffffffeffffffffffffffdefffffefffffffffeffffffeeffffffeefffffffffffffffefffffffffffffff6fffffffffefffffefffffffffffafffafffffffffffffffefffffffffffffffcfffffffffffffefefebefeeefefafe00
def lo4 : ℕ := 0xfcbef6eedefa7e017e3c7e667e5a7e8101befaeeeefabe01be41beaabeaabe41f6befcee7efade01de96deccde5ade21fabe01eebefaee01eeaaee11eeaaee11debe7eeefcfaf601f696f666f6f0f609eebebeee01fafa01faaafaaafa05fa057ebedeeef6fafc01fc3cfcccfcf0fc03bebeeeeefafa010101410111010501fe

def grid5 : Grid := ⟨⟨0,8,64⟩,⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,512⟩⟩
def hi5 : ℕ := 0xfffffffffffffffeff7ffffffffffffefefffffffffffffefffefffffffffffefffffffffffffffeffffffffffffffdefffffefffffffffeffffffeeffffffeefffffffffffffffefffffffffff7fffefffffffffefffffefffffffffffefffefffffffffffffffefffffffffffffffcfffffffffffffefefe7efeeefef6fecc
def lo5 : ℕ := 0x307efaeedef6becd7eb07e6a7e567e0dcd7ef6eeeef67ecdbe0dbea6bea6be0dfa7e30eebef6decdde5ade00de96deedf67ecdee7ef6eecdee66eeddee66eeddde7ebeee30f6facdf656f6a6f638f6c1ee7e7eeecdf6f6cdfa6afa6afac1fac1be7edeeefaf630cdfc3cfcccfcf0fc037e7eeeeef6f6cdcd0181011101090132

def grid6 : Grid := ⟨⟨0,8,16⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,512⟩⟩
def hi6 : ℕ := 0xfeffffffffffffffffffffffffffff7effffffbeffffffffffffffffffffffbefffffffffeffffffffffffffffffffdeffffffffffffffeeffffffffffffffeefffffffffffffffffefffffffffffff6fffffffffffffffffffffffafffffffafffffffffffffffffffffffffefffffcfffffebefffffeeefffffefafffffe00
def lo6 : ℕ := 0x17e7e3cfade7e66eef67e5abefc7e81fc7ebe41f6debeaadef6beaa7efcbe41fa7ede9601dedeccbef6de5aeefcde21f67eeeaafcdeee117ef6eeaadefcee11ee7ef696bedef66601f6f6f0fafcf609de7efaaa7edefaaafcf6fa05f6fcfa05be7efc3ceedefcccfaf6fcf001fcfc037e7e0141dede0111f6f60105fcfc01fe

def grid7 : Grid := ⟨⟨0,8,18⟩,⟨1,16,128⟩,⟨2,32,256⟩,⟨4,64,512⟩⟩
def hi7 : ℕ := 0xfe7ffffffffffffffffffffffffffffefffffffefffffffffffffffffffffffefffffffffeffffffffffffffffffffdeffffffffffffffeeffffffffffffffeefffffffffffffffffef7fffffffffffefffffffffffffffffffffffefffffffefffffffffffffffffffffffffefffffcff7ffefefffffeeefff7fefefffffecc
def lo7 : ℕ := 0x4db2febc7e5af6ee6e76feda7e3c7e01bc3e328dbe96faee9eb6feeabe3cbe01fe7ad69ecd12deccfeb65edaeefcde21fe76eaaefcde22ddfe76aeeadefcee11e676fe9ef6967eeec53afef8f6f0f601da7afeaefa5abeeef8f232c9faf0fa01fe3e7cbceedefcccfef2f4f8cd30fc0332b28d8d1212cddd323ac9c930300132

def grid8 : Grid := ⟨⟨0,8,128⟩,⟨1,16,32⟩,⟨2,32,256⟩,⟨4,64,512⟩⟩
def hi8 : ℕ := 0xfefffffffffffffffffffffffffffffeff7effffffffffffffffffffffffffbefffffffffffffefffffffffffffffffeffffffffffffffeeffffffffffffffeefffffffffffffffffefffffffffffffefffffffffffffffffff6fffffffffffafffffffffffffffffffffffffffffefefffffffffedefeeefffffffffefcfe00
def lo8 : ℕ := 0x17efcbef6defaeeeef6defa7efcbe017e817e3cbe96beaa7e667e5abe3cbe41fa7ef6befcde01eebef67efadefcee01de5ade96eeccee11de96de5aeeccee11ee7edebe7edebeee01f6fcfaf6fcfa01f666f696fa5afaaaf609f6f0faf0fa05be7e7ebededeeeeefaf6f6fafcfc0101fc3cfc3c01210111fcf0fcf0010301fe

def grid9 : Grid := ⟨⟨0,8,128⟩,⟨1,16,36⟩,⟨2,32,256⟩,⟨4,64,512⟩⟩
def hi9 : ℕ := 0xfefffffffffffffffffffffffffffffefffeffbfffffffffffffffffffffff7efffffffffffffefffffffffffffffffeffffffffffdffffeffffffffffffffdefffffffffffffffffefffffffffffffefffffffffffffffffff6fffffffffffafffffffffffffffffffffffffffffefeff7fffbffefefefefffffffffefcfef0
def lo9 : ℕ := 0xf17e0cbef6defaeedef6eefabefc7e01be31be4c7e567e6abe96beaa7e3c7e81fa7ef6be0cdef1ee7ef6befaeefcde01ee6aeea6de2cdec1ee66eeaadeccde21de7eeebebede7eeef1f60cfaf6fcfa01f656f6a6fa9afa6af6f9f600faf0fa057e7ebebeeededeeefaf6f6fa0cfcf1010c8c0c4cf1c1f1c10c000c00f103f10e

def grid10 : Grid := ⟨⟨1,2,64⟩,⟨2,3,128⟩,⟨4,16,256⟩,⟨8,32,512⟩⟩
def hi10 : ℕ := 0xfffffffffffffffefffffffffffffffefffffffffffffffeeffeffffffffeffefffffffffffffffefffffffffffffffefffffffffffffffefffffefefffffefefffffffffffffffefffffffffffffffefffffffffffffffeffffffffffeeffeefffffffffffffffefffffffffffffffefffffffffffffffeeffefefeffeeeeee
def lo10 : ℕ := 0x2bb87ede7dee4eef8dd4be7eb7ee2eef4772debedbee8eeffeefeeeeeeeefeefe7deb2b8d7eee4efeb7ed8d47beee2efedbe7472bdeee8efeeeeefefeeeeefefed7ede7ebb28ee4fe7be7ebedd84ee2febdebede7742ee8feeeeeeeeeeffeeffcff6fcf6ffc6aaa16ffaf6faff6accc1affcfafcffac66611001010100111110

def grid11 : Grid := ⟨⟨1,2,64⟩,⟨2,4,128⟩,⟨4,16,256⟩,⟨8,32,512⟩⟩
def hi11 : ℕ := 0x7ffffffffffffffefffffffffffffffefffffffffffffffefffefffffffffffefffffffffffffffefffffffffffffffefffffffffffffdfefffffefefffffefeffffffffff7ffffefffffffffffffffefffffffffffffffefffffffffffefffefffffffffffffffefffffffffffffffefffffffffffffffc7ffefefeff7efcfc
def lo11 : ℕ := 0xbf3a7ede7b7e5cfd0fc6beeeb77eacfd53f0debedd7e9cfd6cfdee7eee7e6cfd77de363ad77ef0fd7beecac6eb7ef0fd7dbef0f0bd7efefd7e7efdfd7e7efdfd7b7ede7e3fbafc5d77beeebecf06fcad7ddebedef350fc9d7eee7eeefc6dfc6d5ff6faf6ff563c316ffaf6faff6accc13ffcfcfcff3cf0f38001010100810302

def grid12 : Grid := ⟨⟨1,2,64⟩,⟨2,16,128⟩,⟨4,8,256⟩,⟨8,32,512⟩⟩
def hi12 : ℕ := 0x7ffffffffffffffefffffffffffffffefffffffffffffffeffffeffffffffffefffffffffffffffefffefffffffffffefffffffffffffffefffffffefffffffefffffffffffffffefffffffffffffffeffffffffffffffdeffffffffffffffeefffffffffff7fffefffffffffffefffefffffffffffffffc7ffeeffefff6ffcc
def lo12 : ℕ := 0xb3de6fbe7df67bcd0ceeaf7ebef6b7cd5fbe03dedbf6ddcd6f7edceee7f6eecd7730e7fad7f6b7cd7bcdebf6ebf67bcd7dfaed30bdf6ddcd7ef6eecd7ef6eecd7d7eeb7e3356ff0d7ebee7becca6ff0d7bdeeddeff9633ed77eeeeeeff66ccdd5ff6aff6ff38ffc16ffa6ffaffc1ffc13ffccffcfff0ff038001100100090032

def grid13 : Grid := ⟨⟨1,2,4⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,512⟩⟩
def hi13 : ℕ := 0x7ffefffffffffffffffffffffffffffefffffffeffffffffffffffffffffdffefffffffffffefffffffffffffffffffefffffffffffffefefffffffffffffefeffffffffffffffffff7efffffffffffefffffffffffffffffffffffeffffffdefffffffffffffffffffffffffffefffefffefffef7fefefefffefffefff6fcfc
def lo13 : ℕ := 0xbc3d6ff677de7ebe7e7e77ee5ff60ccd5ff60c3dd7bededed77edeee9ff6eccd7bdeebbe303dfaf6db7ebbeefaf6c0cd7ebeeedef6f63d3dbe7edeeef6f6cdcd7e7ee77ed77ebe7e3cbdff66ff56cc0d77deeedeb7dededeff563c0dff96cced5ffaaffaf6faf6faff5affaa3c31ccc130f1c0f1f8f1f1f1f031f0c1f0f90302

def grid14 : Grid := ⟨⟨1,2,16⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,512⟩⟩
def hi14 : ℕ := 0x7ffffffffffffffffffffffffffffffeffffeffeffffffffffffffffffffeffefffffffff7fffffffffffffffffffffefffffffffffffefefffffffffffffefeffffffffffffffffff7ffffffffffffeffffffffffffffffffffffeeffffffeefffffffffffffffffffffffffff7fffeffffeffefffffefeffffffeeffffcccc
def lo14 : ℕ := 0xb330aff677debe7e7d7eb7ee5ff60ccd5ffadccdd7beeeeedb7eeeee9ff6dccd77deeb7e3b30faf6d77e7beef5f6c0cd7dbeeeeef5facdcdbd7eeeeef9f6cdcd7d7ee7bed77e7ebe33b0ffa6ff56cc0d7bdeeeeeb7deeeeeff5accddff96ccdd5ff66ffaf5f6f6faff56ff6a3338ccc13ffc1001f3fc0101ff3c0011fff03332

def grid15 : Grid := ⟨⟨1,2,20⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,512⟩⟩
def hi15 : ℕ := 0xfffffffffffffffffffffffffffffffefffffffeffffffffffffffffffffdffefffffffff7fffffffffffffffffffffefffffffffffffefefffffffffffffefefffffffffffffffffffffffffffffffefffffffffffffffffffffffeffffffdefffffffffffffffffffffffffff7fffe7ffffffefffffefeff7ffffefffffcfc
def lo15 : ℕ := 0x3c06ff6b7ee7ebebd7e77eeaff60ccd6ffa0c3de77ededeeb7edeee6ff6eccd77eeebbecbc0faf6e77ebbeef5f6c0cd7d7eeedef5fa3d3d7d7edeeef9f6cdcd7dbee77ee7bebe7ec300ff66ffa6cc0d7beeeede77eededeff6a3c0dff66cced6ff6affaf5f6f6faff66ffaac3c8ccc18f0cc0f1030cf1f10f8cf0c10f000302

def grid16 : Grid := ⟨⟨1,2,32⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,512⟩⟩
def hi16 : ℕ := 0x7ffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffeffefffffffffffefffffffffffffffffffefffffffffffffefefffffffffffffefeffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffefffefffffffff7fefefefffffffffff6cccc
def lo16 : ℕ := 0xb3306ffab7eebe7e7d7e7beeaff60ccd5ffa0330e77eeeeedb7eddee6ff6dccd77dee7bec0cdfaf6d77eb7eefaf6c0cd7dbeeddef6f6cdcdbd7eddeef6f6cdcd7d7eeb7ee7be7ebe33b0ff6affa6cc0d7bdeedde77eeeeeeff5a3300ff66ccdd5ff6aff6f6faf6faff56ffa6ccc1ccc13ffccffc08010101ff3cffcc00093332

def grid17 : Grid := ⟨⟨1,2,40⟩,⟨2,16,128⟩,⟨4,32,256⟩,⟨8,64,512⟩⟩
def hi17 : ℕ := 0xfffffffffffffffffffffffffffffffeffffefffffffffffffffffffffffdffefffffffff7fefffffffffffffffffffefffffffffffffffefffffffffffffdfeffffffffffffffffff7ffffffffffffeffffffffffffffffffffffffffffffeefffffffffffffffffffffffffffefffe7fffeffffffefffefffffffffff6ffcc
def lo17 : ℕ := 0xc30affa77ee7e7ebe7eb7ee5ff60ccd6ffadc30d77edeeee77eeeee9ff6eccd7bdeebbe3bcdf6f6eb7e7beef5f6c0cd7ebeeedef5f630cd7e7eeeeef9f6cecd7e7ee77ed7bebebeccb0ff6affa6cc0d77deeedeb7eedeeeff5acc00ff66ccdd6ff66ff6f5fafafaff56ffa633c1ccc180fc10fcf301fc01003c00ccff090032

def grid18 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,2⟩,⟨8,64,512⟩⟩
def hi18 : ℕ := 0x7ffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffefffffffffffffffffffffffffffffdfefffffffffffffefefffffffffffffefeffffffffffffffffff7ffffffffffffefffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffcfffeeffefffefefefffeffeefffecccc
def lo18 : ℕ := 0xb3126ffa77fc7ebe5f7e7bee7df60ccd3feeaff684cdbe7eaf7eb7eebef60ccd7dfa2112f5befcfcf97eddeebdf6cecd7ef6eeeef67ecdcdf67eeeee7ef6cdcd5f7eeb7ef57ebe7e3392ff6aff74cc0d6fbee7bef6be7ebeff2effa6cc85cc0d7bfccffcb7fcfcfcff783300ffb4cccf44cddccd44cdcdcdcc45ccddcc45fffe

def grid19 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,8⟩,⟨8,64,512⟩⟩
def hi19 : ℕ := 0x7ffffffffffffffffffffffffffffffefffffffffffefffffffffffffffffffeffffffffffffffffffffffffffffdffeffffeffffffffffeffffffffffffeffefffffffffffffffffffffffffff7fffefffffffffffffffffffffffffffefffefffffffffffffffffffffffffffffffcfffefffefffefffeff7effeefff6ffcc
def lo19 : ℕ := 0xb3de6fbe77307efa7d7e7bee5ff60ccd0ceeaf7eb7cdbef6be7eb7eeaff60ccd5fbe03ded7fade30db7eddee9ff6eccd6f7edceee7f6eecde77eeeee6ff6dccd7df6ebf6d7f6bef63356ffa6ff38ccc17efae7fae7fa7efacc6aff6affc1ccc17bfcedfcb7fcdefcff3c33ccfff0cc037701ee017701ee01ff81cc11ff09cc32

def grid20 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,19⟩,⟨8,64,512⟩⟩
def hi20 : ℕ := 0x7ffffffffffffffffffffffffffffffefffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffdffefffffffffffffefefffffffffffffefeffffffffffffffffff7ffffffffffffefffffffffffffffffffefffffffffffeffffffffffffffffffffffffffffffdeffffeffefffffefeffffffeeffffeeee
def lo20 : ℕ := 0xf756e7fa33b8f6be5f7ef3ee7df684cd6aefaf7ed1ccbef6fa7e3feeebf684cd7dbe8bb8f5fa5656bd7eddeef9f6eccd6ff6cccce77eefefe77eeeee6ff6cdcd5f7eebf6f57ebef677d6ffe2bb30cc857efa6fbee7faf6beee6bff2eddc0cc853ffceddef3fcdedeff3cbb88fff0446511887667118867679900445599005554

def grid21 : Grid := ⟨⟨1,2,128⟩,⟨2,16,256⟩,⟨4,32,24⟩,⟨8,64,512⟩⟩
def hi21 : ℕ := 0xfffffffff7fffffffffffffffffffffefffefffffffffffffffffffffffffffeffffffffffffffffffffffffffffdffeffffeffffffffffeffffffffffffeffeffffffffffffffffff7ffffffffffffefffffffffffffffffffefffffffffffefffffffffffffffffffffffffffffffc7ffffffef7fffffeffffffeeffffffcc
def lo21 : ℕ := 0x77306fbe3bde7efad77e7beef5f60ccd7bcdaf7ec0eebef6eb7eb7eefaf60ccd7dfa03def5bede30bd7eddeef9f6eccd7ef6dceef67eeecd7e7eeeeef6f6dccd5f7eebf6f57ebef6ffb0ffa63356ccc16fbee7faf6be7efaff0dff6acca6ccc13fdeedfcf3dedefcff5a33ccff96cc0380eeee0108eeee010066cc110066cc32

def grid22 : Grid := ⟨⟨1,16,36⟩,⟨2,32,56⟩,⟨4,64,256⟩,⟨8,128,512⟩⟩
def hi22 : ℕ := 0xffffffffdffffffeffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffbfeffffffffffffffffffffffffffffffffffffffbffffffffeffffffffffffffdeffffbffffffffffefffffffffdfffffeff7ffffffffffffefffffffffffffff0
def lo22 : ℕ := 0x30faaf0c2ff66ff1b77eebeeddbe7edebe7ee7beddde7bee9ff6affacffc8001777ebdeedebeebdef8faf90c0cf6faf1d77ebdbeeede7beef6f6f5fafcfc04017eeeb7bedd7eebded7eebbbeed7e7edef06aff4c0f56ffc1ff66ffaaff3c00215f0c4ff6c0fa6ff1f60c03f6f2fafaf1ff8c0fa6f09affc1f0000f0000f0000e

def grid23 : Grid := ⟨⟨1,16,36⟩,⟨2,32,67⟩,⟨4,64,256⟩,⟨8,128,512⟩⟩
def hi23 : ℕ := 0xfffeffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffefefffffffffffffffffffffffffffffafefffffffffffffffffffffffffffffffffffeffffffdffffffffffffffffffffeffffbffffffffffffffffffffffefefeffffffbffffffffffffffffffffef6f2
def lo23 : ℕ := 0x76f32f6e3f9449f8a75eabfefdaefefefa7effbe55de5fee0ff6affaaffc000175feb5aedffeef5ef1f89b94686ef3f3f57ea5beffde5feefff6f5fafafc05017afebffed55eef5e57aefbaeadfefefef6736f2e9f34f948ff06ffaaffac00011f94cf94d9f849f8676e616ef4f3f3f39f149fc4f9d8f94869600f006661090c

def grid24 : Grid := ⟨⟨1,16,36⟩,⟨2,32,72⟩,⟨4,64,256⟩,⟨8,128,512⟩⟩
def hi24 : ℕ := 0xfffeffffdfffffffffffffffffffffffffffffffffffffffffffffffffff7ffefffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffbfefffffffffffffffffffffffffffffffffffeffbfffffffffffffffffffffffde7fffbffffffffffffffffffffffefffefffffffffffffffffffffffffffcfff0
def lo24 : ℕ := 0x6ff1af0c2ff6c0fab77ebbbe7dee7edeeb7ee7bedddedeee9ff6affa3ffc80017ddebdeedebeee7ef8fa03f6f90cfaf17d7ebdbeeededeeef6f6f5faf3fc04017bbeb7bedd7eee7ed7eeebeebdde7edeff31ff4c0f56f06aff66ffaaffcc00218ff64ff6c0fac0faf60cf90cf5f1faf10f560fa6f09af06af0000f00ff03000e
end

end Audit43.Binary.Eight.Coverage.PriceList
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open FourSpace
open scoped Classical

-- PackedBigPoints
/-! Doubling an ordered list by XOR realizes the four-space in a row. -/
section
theorem grow_unpack (l : List ℕ) (v : ℕ) :
    ((grow l v).map unpack).toFinset = enlarge (l.map unpack).toFinset (unpack v) := by
  simp only [grow,List.map_append,List.toFinset_append,List.toFinset_map,
    Finset.image_image,enlarge,Function.comp_def,unpack_xor]
  ext x
  simp only [Finset.mem_union,Finset.mem_image]

theorem points_unpack (t : BlockRow) :
    (t.points.map unpack).toFinset = t.big.q.points := by
  simp [BlockRow.points,grow_unpack,BlockRow.big,Row.points,unpack_zero]

theorem grow_lt {l : List ℕ} {v : ℕ} (h : ∀ x ∈ l, x < 1024) (hv : v < 1024) :
    ∀ x ∈ grow l v, x < 1024 := by
  intro x m
  rcases List.mem_append.mp m with m|m
  · exact h _ m
  obtain ⟨y,p,rfl⟩ := List.mem_map.mp m
  exact Nat.xor_lt_two_pow (n:=10) (h y p) hv

theorem block_checks (t : BlockRow) (r : ℕ → ℕ) (h : t.ok r = true) :
    (∀ x ∈ t.points, x < 1024) ∧
    ∀ x ∈ t.points.tail, x ≠ 0 ∧ (r x = 2 ∨ r x = 3) := by
  simp only [BlockRow.ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,bne_iff_ne,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,u⟩ := h
  refine ⟨grow_lt (grow_lt (grow_lt (grow_lt ?_ a) b) c) d,?_⟩
  · simp
  intro x mx
  obtain ⟨n,v⟩ := u x mx
  exact ⟨n,by omega⟩

theorem grow_fresh {l : List ℕ} {v : ℕ} (ne : l ≠ [])
    (small : ∀ x ∈ grow l v, x < 1024) (nz : 0 ∉ (grow l v).tail) :
    unpack v ∉ (l.map unpack).toFinset ∧ 0 ∉ l.tail ∧ ∀ x ∈ l, x < 1024 := by
  rw [grow,List.tail_append_of_ne_nil ne,List.mem_append,not_or] at nz
  have sl (x) (m : x ∈ l) := small x (List.mem_append_left _ m)
  refine ⟨?_,nz.1,sl⟩
  intro e
  obtain ⟨x,m,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
  have b := small (x ^^^ v) (List.mem_append_right _ (List.mem_map.mpr ⟨x,m,rfl⟩))
  have z : x ^^^ v = 0 := unpack_inj b (by decide)
    (by rw [unpack_xor,eq,← unpack_xor,Nat.xor_self])
  exact nz.2 (List.mem_map.mpr ⟨x,m,z⟩)
end

-- PackedBig
/-! Certifying independence and the price of one four-space. -/
section
theorem block_valid (t : BlockRow) (r : ℕ → ℕ) (h : t.ok r = true) :
    t.big.valid (fun x => r (key x)) := by
  obtain ⟨bd,g⟩ := block_checks t r h
  constructor
  · have nz : 0 ∉ t.points.tail := fun m => (g 0 m).1 rfl
    unfold BlockRow.points at bd nz
    obtain ⟨d,nd,pd⟩ := grow_fresh (by simp [grow]) bd nz
    obtain ⟨c,nc,pc⟩ := grow_fresh (by simp [grow]) pd nd
    obtain ⟨b,nb,pb⟩ := grow_fresh (by simp [grow]) pc nc
    obtain ⟨a,_⟩ := grow_fresh (by simp) pb nb
    simp only [grow_unpack] at b c d
    simp [unpack_zero] at a b c d
    exact ⟨a,b,c,d⟩
  intro x m ne
  rw [← points_unpack] at m
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  have k := key_unpack (bd u p)
  have e : t.points = 0 :: t.points.tail := rfl
  rw [e,List.mem_cons] at p
  rcases p with rfl|p
  · exact False.elim (ne unpack_zero)
  simp only [k]
  exact (g u p).2

theorem block_list (t : BlockRow) (r : ℕ → ℕ) (h : t.ok r = true) :
    (t.points.map unpack).toFinset = t.big.q.points ∧
      (t.points.map unpack).Nodup ∧ ∀ x ∈ t.points, x < 1024 := by
  refine ⟨points_unpack t,?_,(block_checks t r h).1⟩
  rw [← Multiset.coe_nodup,← Multiset.toFinset_card_eq_card_iff_nodup]
  change (t.points.map unpack).toFinset.card = (t.points.map unpack).length
  rw [points_unpack,t.big.q.size (block_valid t r h).1,List.length_map]
  rfl

theorem block_cost (t : BlockRow) (r : ℕ → ℕ) (h : t.ok r = true) :
    t.cost r = Big.loss (fun x => r (key x)) t.big := by
  obtain ⟨eq,nd,bd⟩ := block_list t r h
  unfold BlockRow.cost Big.loss
  rw [← eq,nd.card_eq_countP,List.countP_eq_length_filter,List.filter_map,List.length_map]
  have e : t.points.filter (fun x => r x == 2) =
      t.points.filter ((fun y => decide (r (key y) = 2)) ∘ unpack) := by
    apply List.filter_congr
    intro u m
    apply Bool.eq_iff_iff.mpr
    simp [key_unpack (bd u m)]
  rw [e]
  rfl
end

end Audit43.Binary.Eight.Coverage.PriceList
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd FourSpace

-- PackedHit
/-! Packed hit contributions for a verified four-space. -/
section
theorem hits_lane (t : BlockRow) (r : ℕ → ℕ) (h : t.ok r = true) (b : t.w < 2^40)
    (k : ℕ) (hk : k < 1024) : lane 40 k t.hits = Big.hit (unpack k) t.big := by
  obtain ⟨pts,nd,sm⟩ := block_list t r h
  exact hits_unfold t pts nd sm b k hk
end

-- PackedHitSum
/-! A packed comparison at every selected point bounds the load after aggregating rows. -/
section
theorem hits_at (A : List BlockRow) (r : ℕ → ℕ)
    (ok : ∀ t ∈ A, t.ok r = true) (w : (A.map BlockRow.w).sum < 2^39) :
    ∀ k < 1024, lane 40 k (A.map BlockRow.hits).sum =
    ((A.map BlockRow.big).map (Big.hit (unpack k))).sum ∧
    lane 40 k (A.map BlockRow.hits).sum < 2^39 := by
  have wt : (A.map BlockRow.w).sum < 2^40 := by omega
  have each (t : BlockRow) (h : t ∈ A) (k : ℕ) (hk : k < 1024) :=
    hits_lane t r (ok t h) (lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.mpr ⟨t,h,rfl⟩)) wt) k hk
  have bound (t : BlockRow) (h : t ∈ A) (k : ℕ) (hk : k < 1024) :
      lane 40 k t.hits ≤ t.w := by
    rw [each _ h _ hk,Big.hit]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  intro k hk
  refine ⟨?_,lt_of_le_of_lt (lane_sum_le A _ _ bound wt k hk) w⟩
  rw [lane_sum A _ _ bound wt k hk,List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun t h => each _ h k hk))

theorem all_hits (A : List BlockRow) (r : ℕ → ℕ) (C mask : ℕ)
    (ha : ∀ t ∈ A, t.ok r = true) (ht : (A.map BlockRow.w).sum < 2^39)
    (hc : C < 2^39) (hb : capTest (A.map BlockRow.hits).sum C mask = true)
    (x : Ten) (m : mask.testBit (40 * key x) = true) :
    ((A.map BlockRow.big).map (Big.hit x)).sum ≤ C := by
  have lanes := hits_at A r ha ht
  have e := cap_ok hb (fun k hk => (lanes k hk).2) hc (key x) (key_lt x) m
  rwa [(lanes _ (key_lt x)).1,unpack_key] at e
end

-- VerifiedPrice
/-! The two packed comparisons and the local row tests imply the exact certificate. -/
section
theorem weights_valid (z : Weights) (g : Grid)
    (h : z.verify g.ranks g.topMask = true) :
    Nonempty (FourSpace.Certificate (fun x => g.ranks (key x))) := by
  simp only [Weights.verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨sm,hc⟩,hl⟩,a⟩,b⟩,gap⟩,cap⟩,floor⟩ := h
  apply price_list (z.blocks.map BlockRow.big) (z.planes.map PlaneRow.small) z.cap z.floor
  · intro t m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    exact block_valid x _ (a x p)
  · intro t m
    obtain ⟨x,p,rfl⟩ := List.mem_map.mp m
    exact plane_valid x _ (b x p)
  · intro x r
    exact all_hits z.blocks g.ranks z.cap g.topMask a (by omega) hc cap x (rank3_bit g x r)
  · exact all_misses z.blocks z.planes z.floor sm hl floor
  have loss : (z.blocks.map (fun t => t.cost g.ranks)).sum =
      ((z.blocks.map BlockRow.big).map (Big.loss (fun x => g.ranks (key x)))).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t m => block_cost t _ (a t m))
  rw [loss] at gap
  simp only [List.map_map] at gap ⊢
  exact gap

theorem table_valid (s : Pencil) (g : Grid) (h l : ℕ) (z : Weights)
    (t : tableCheck s g h l z = true) : Suitable s.left s.right := by
  simp only [tableCheck,Bool.and_eq_true,beq_iff_eq] at t
  obtain ⟨⟨⟨p,rfl⟩,rfl⟩,u⟩ := t
  exact grid_supplied p (.inl (weights_valid z g u))
end

-- SevenRanks
/-! The seven rank arrays for the spectral argument, each checked on all ten-bit inputs. -/
section
def readRanks (h l : ℕ) (x : Ten) := byMasks h l (key x)

def Seven : Prop :=
  Checked (readRanks hi3 lo3) ∧
  Checked (readRanks hi4 lo4) ∧
  Checked (readRanks hi5 lo5) ∧
  Checked (readRanks hi6 lo6) ∧
  Checked (readRanks hi7 lo7) ∧
  Checked (readRanks hi8 lo8) ∧
  Checked (readRanks hi9 lo9)

def rankTable (s : Pencil) (g : Grid) (h l : ℕ) : Bool :=
  g.ok s && (high (g.expand 1).row == h) && (low (g.expand 1).row == l)

theorem read_valid (s : Pencil) (g : Grid) (h l : ℕ)
    (t : rankTable s g h l = true) (c : Checked (readRanks h l)) : Listed s := by
  simp only [rankTable,Bool.and_eq_true,beq_iff_eq] at t
  obtain ⟨⟨p,rfl⟩,rfl⟩ := t
  exact grid_supplied p c

theorem validRanks3 : rankTable pencil3 grid3 hi3 lo3 = true := by decide +kernel

theorem validRanks4 : rankTable pencil4 grid4 hi4 lo4 = true := by decide +kernel

theorem validRanks5 : rankTable pencil5 grid5 hi5 lo5 = true := by decide +kernel

theorem validRanks6 : rankTable pencil6 grid6 hi6 lo6 = true := by decide +kernel

theorem validRanks7 : rankTable pencil7 grid7 hi7 lo7 = true := by decide +kernel

theorem validRanks8 : rankTable pencil8 grid8 hi8 lo8 = true := by decide +kernel

theorem validRanks9 : rankTable pencil9 grid9 hi9 lo9 = true := by decide +kernel
end

end Audit43.Binary.Eight.Coverage.PriceList
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd PriceList SixCosets

-- SpectralTable
/-! Only four-dimensional supports above the necessary energy require the final test. -/
section
def fourTest (s : Quote) (L : List ℕ) :=
  let v := rawWalsh s.h
  let F := magnitude v
  orderOK F L && search F (2*s.D).toNat L (finalTest s v)
end

-- SpectralProof
/-! The checked search excludes all four-dimensional spectra. -/
section
variable {s : Quote} {r : ℕ → ℕ}
    {K : Plane Ten} [Fintype K] {S : List ℕ}

theorem Good.leaf (e : Good s r)
    (perm : S.Perm (supportKeys K)) (p : finalTest s (rawWalsh s.h) S = true) :
    ShiftReject e.prices K := by
  have m := savings_eq e.prices s.B rfl rfl K S (fun i =>
    perm.mem_iff.trans (support_eq K i))
  have a : (((S.map (magnitude (rawWalsh s.h))).sum : ℕ) : ℤ) = energy K e.prices.h :=
    (congrArg Nat.cast (perm.map _).sum_eq).trans (energy_list K s.h)
  have b (x : ℕ) (d : ℤ) (hd : 0 ≤ d)
      (q : (leafSum (rawWalsh s.h) S d (coefficient (rawWalsh s.h) 0) x : ℤ) +
          4 * coefficient (rawWalsh s.h) 0 < d * (2*(s.D + 4*(savings s.B S : ℤ)))) :
      ShiftReject e.prices K := by
    apply shift_at (unpack x) d hd
    rw [leaf_sum _ _ _ _ K S perm,e.total,m,← e.threshold,← mul_assoc d 2,mul_comm d 2] at q
    exact q
  simp only [finalTest,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at p
  rcases p with (p|p)|⟨j,-,p⟩
  · rw [a,m,← e.threshold] at p
    exact shift_base p
  · exact b 0 10 (by decide) p
  exact b (2^j) 22 (by decide) p

theorem Good.four (e : Good s r) {L : List ℕ} (ok : fourTest s L = true)
    (hd : finrank F K = 4) : ShiftReject e.prices K := by
  intro live
  have t : (2*s.D).toNat ≤ ((supportKeys K).map (magnitude (rawWalsh s.h))).sum := by
    rw [Int.toNat_le]
    exact (show 2*s.D ≤ energy K (values s.h) from by rw [← e.threshold]; exact live).trans
      (energy_list K s.h).ge
  obtain ⟨o,q⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨u,v,z⟩ := order_valid _ _ o
  obtain ⟨S,p,h⟩ := search_ok _ _ _ _ u v z q _ (support_size K hd) t
  exact e.leaf p h live
end

-- LaneSwap
/-! A change in the argument of the Walsh coefficients permutes packed fields. -/
section
def swapOne (i : Fin 10) (p : ℕ) :=
  merge64 i (p >>> (64*2^i.val)) (p <<< (64*2^i.val))

theorem swap_one (i : Fin 10) (p : ℕ) (x : Ten) :
    lane 64 (key x) (swapOne i p) = lane 64 (key (x + Pi.single i 1)) p := by
  rw [swapOne,merge_lane]
  split
  next h => rw [key_flip_low i x h,lane_right]
  next h => rw [key_flip_high i x h,lane_left]

def pivot10 (j : ℕ) (i : Fin 10) : Ten :=
  if j.testBit i.val then Pi.single i 1 else 0

def flow10 (j : ℕ) : List (Fin 10) → ℕ → ℕ
  | [], p => p
  | i::is, p => if j.testBit i.val then swapOne i (flow10 j is p) else flow10 j is p

theorem flow_lane (j : ℕ) (L : List (Fin 10)) (p : ℕ) (x : Ten) :
    lane 64 (key x) (flow10 j L p) = lane 64 (key (x + (L.map (pivot10 j)).sum)) p := by
  induction L generalizing x with
  | nil => simp [flow10]
  | cons i is ih =>
    rw [flow10,List.map_cons,List.sum_cons,pivot10]
    cases j.testBit i.val <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_add,
      swap_one,ih,add_assoc]

def swapAll (j p : ℕ) := flow10 j (List.finRange 10) p

theorem swap_all (j p k : ℕ) (hk : k < 1024) (hj : j < 1024) :
    lane 64 k (swapAll j p) = lane 64 (k ^^^ j) p := by
  have eq : ((List.finRange 10).map (pivot10 j)).sum = unpack j := by
    change ((List.ofFn (id : Fin 10 → Fin 10)).map (pivot10 j)).sum = _
    rw [List.map_ofFn,List.sum_ofFn]
    simp only [Function.comp_id]
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp only [pivot10,unpack,digit]
      split <;> simp
    · intro m _ h
      rw [pivot10]
      split <;> simp [Ne.symm h]
    simp
  have t := flow_lane j (List.finRange 10) p (unpack k)
  rw [eq,key_add,key_unpack hk,key_unpack hj] at t
  exact t
end

-- PairBonusBits
/-! The same two masks compute the polar bit of the OR of two functionals. -/
section
theorem pair_mask_eq (u v : ℕ) (hu : u < 1024) (hv : v < 1024) (x y : ℕ) :
    flags [u,v] &&& tenMask 1 x = flags [u,v] &&& tenMask 1 y ↔
      frequency (unpack u) (unpack x) = frequency (unpack u) (unpack y) ∧
      frequency (unpack v) (unpack x) = frequency (unpack v) (unpack y) := by
  have dig (m z : ℕ) (hm : m < 1024) :
      digit m (tenMask 1 z) = frequency (unpack m) (unpack z) := by
    simpa only [one_mul] using
      (ten_mask (by decide : 0 < 1) hm z).trans (frequency_symm _ _)
  rw [mask_eq_at]
  simp [dig _ _ hu,dig _ _ hv]

theorem pair_mask_zero (u v : ℕ) (hu : u < 1024) (hv : v < 1024) (x : ℕ) :
    flags [u,v] &&& tenMask 1 x = 0 ↔
      frequency (unpack u) (unpack x) = 0 ∧ frequency (unpack v) (unpack x) = 0 := by
  have e := pair_mask_eq u v hu hv x 0
  rwa [show tenMask 1 0 = 0 by decide +kernel,Nat.and_zero,unpack_zero,map_zero,map_zero] at e

theorem pair_bits : ∀ a b c d : F,
    24 - (one ((if a = 0 ∧ b = 0 then 0 else 1 : F) +
      ((if c = 0 ∧ d = 0 then 0 else 1 : F) +
       (if a + c = 0 ∧ b + d = 0 then 0 else 1 : F))) : ℤ) - 23 =
    (if ((a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0)) ∨ (a = c ∧ b = d) then 1 else 0) := by
  decide +kernel

theorem pair_pay_bit (p : PlaneRow) (s : ℕ → ℕ) (ok : p.ok s = true)
    (u v : ℕ) (hu : u < 1024) (hv : v < 1024) :
    planePay (eitherBit (frequency (unpack u)) (frequency (unpack v))) p.small.key - 23 =
      if saved (flags [u,v]) p then 1 else 0 := by
  obtain ⟨nx,ny,ne,_⟩ := plane_valid _ _ ok
  unfold planePay Small.key
  rw [Finset.sum_insert (by simp [ne,ny]),Finset.sum_insert (by simp [nx]),
    Finset.sum_singleton]
  simp only [PlaneRow.small,eitherBit,map_add,saved,Bool.or_eq_true,beq_iff_eq,
    pair_mask_zero u v hu hv,pair_mask_eq u v hu hv]
  exact pair_bits _ _ _ _
end

-- PartnerPlaneMask
/-! Fix one functional and compute the determinant simultaneously against all 1,024 partners. -/
section
def determinantMask (i : ℕ) (p : PlaneRow) : ℕ :=
  (if (tenMask 1 p.x).testBit i then tenMask 64 p.y else 0) ^^^
    (if (tenMask 1 p.y).testBit i then tenMask 64 p.x else 0)

def bonusPlane (i : ℕ) (p : PlaneRow) : ℕ :=
  p.w * (stripe 64 10 ^^^ determinantMask i p)

def bonusRows (B : List PlaneRow) (i : ℕ) : ℕ := (B.map (bonusPlane i)).sum

theorem determinant_off (i : ℕ) (p : PlaneRow) (k j : ℕ) (hj : 0 < j) (ht : j < 64) :
    (determinantMask i p).testBit (64*k+j) = false := by
  rw [determinantMask,Nat.testBit_xor]
  split_ifs <;> simp [tenMask,mask_off hj ht]

theorem determinant_zero (i k : ℕ) (hi : i < 1024) (hk : k < 1024) (p : PlaneRow) :
    digit (64*k) (determinantMask i p) = 0 ↔ saved (flags [i,k]) p = true := by
  have a (x : ℕ) : digit i (tenMask 1 x) = frequency (unpack i) (unpack x) := by
    simpa only [one_mul] using
      (ten_mask (by decide : 0 < 1) hi x).trans (frequency_symm _ _)
  have b (x : ℕ) : digit (64*k) (tenMask 64 x) = frequency (unpack k) (unpack x) :=
    (ten_mask (by decide) hk x).trans (frequency_symm _ _)
  simp only [determinantMask,digit_xor,select_digit,a,b,saved,Bool.or_eq_true,
    beq_iff_eq,pair_mask_zero i k hi hk,pair_mask_eq i k hi hk]
  exact (show ∀ x y z t : F, x*t + z*y = 0 ↔
    ((x = 0 ∧ y = 0) ∨ (z = 0 ∧ t = 0)) ∨ (x = z ∧ y = t) by decide) _ _ _ _

theorem determinant_lane (i k : ℕ) (hi : i < 1024) (hk : k < 1024) (p : PlaneRow) :
    lane 64 k (stripe 64 10 ^^^ determinantMask i p) =
      if saved (flags [i,k]) p then 1 else 0 := by
  have z (j : ℕ) (hj : 0 < j) (ht : j < 64) :
      (stripe 64 10 ^^^ determinantMask i p).testBit (64*k+j) = false := by
    rw [Nat.testBit_xor,stripe_other 64 10 k j hj ht hk,determinant_off i p k j hj ht]
    rfl
  rw [lane_bits _ _ _ z (by decide),Nat.testBit_xor,stripe_at 64 10 k (by decide) hk]
  simp only [← determinant_zero i k hi hk p]
  unfold digit
  cases (determinantMask i p).testBit (64*k) <;> decide
end

-- PartnerPlane
/-! The packed plane weights give all the first-test bonuses for a fixed initial frequency. -/
section
theorem bonus_plane (p : PlaneRow) (b : p.w < 2^40) (i : ℕ) (hi : i < 1024)
    (k : ℕ) (hk : k < 1024) :
    lane 64 k (bonusPlane i p) = if saved (flags [i,k]) p then p.w else 0 := by
  have small (j : ℕ) (hj : j < 1024) :
      p.w * lane 64 j (stripe 64 10 ^^^ determinantMask i p) < 2^64 := by
    rw [determinant_lane i j hi hj p]
    split <;> simp
    omega
  rw [bonusPlane,lane_mul small k hk,determinant_lane i k hi hk p]
  split <;> simp

theorem bonus_bound (B : List PlaneRow) (i : ℕ) (hi : i < 1024)
    (hz : (B.map PlaneRow.w).sum < 2^40) :
    ∀ p ∈ B, ∀ k < 1024, lane 64 k (bonusPlane i p) ≤ p.w := by
  intro p hp k hk
  have b : p.w < 2^40 :=
    lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.mpr ⟨p,hp,rfl⟩)) hz
  rw [bonus_plane p b i hi k hk]
  split
  · exact le_rfl
  exact Nat.zero_le _

theorem bonus_rows (B : List PlaneRow) (i : ℕ) (hi : i < 1024)
    (hz : (B.map PlaneRow.w).sum < 2^40) (k : ℕ) (hk : k < 1024) :
    lane 64 k (bonusRows B i) = savings B [i,k] := by
  have sum : (B.map PlaneRow.w).sum < 2^64 := by omega
  rw [bonusRows,lane_sum B _ _ (bonus_bound B i hi hz) sum k hk,savings]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  exact bonus_plane p (lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.mpr ⟨p,hp,rfl⟩))
    hz) i hi k hk

theorem bonus_small (B : List PlaneRow) (i : ℕ) (hi : i < 1024)
    (hz : (B.map PlaneRow.w).sum < 2^40) (k : ℕ) (hk : k < 1024) :
    lane 64 k (bonusRows B i) < 2^40 := by
  have sum : (B.map PlaneRow.w).sum < 2^64 := by omega
  exact lt_of_le_of_lt (lane_sum_le B _ _ (bonus_bound B i hi hz) sum k hk) hz
end

-- PartnerVolume
/-! Packed sums over the second generator of an OR. The bias is six times the price limit. -/
section
def reversed (v : ℕ) := reflect64 v (2^62+2^40)

def partnerSum (v : ℕ) (B : List PlaneRow) (i : ℕ) :=
  reversed v + swapAll i (reversed v) + 4 * reflect64 (bonusRows B i) (2^40)

theorem reverse_at {h : ℕ} (p : absGuard (rawWalsh h) (2^40) = true)
    (k : ℕ) (hk : k < 1024) :
    lane 64 k (reversed (rawWalsh h)) ≤ 2*2^40 ∧
    (lane 64 k (reversed (rawWalsh h)) : ℤ) =
      2^40 - coefficient (rawWalsh h) k := by
  have a := abs_guard p (by decide) (walsh_stores (price_stores h)).1
  have e (j : ℕ) (hj : j < 1024) : lane 64 j (rawWalsh h) ≤ 2^62+2^40 := by
    have := (abs_le.mp (a j hj)).2
    omega
  rw [reversed,reflect_lane (by decide) e k hk,coefficient]
  have := abs_le.mp (a k hk)
  omega

theorem partner_sum {h : ℕ} {B : List PlaneRow} {i : ℕ}
    (p : absGuard (rawWalsh h) (2^40) = true)
    (b : (B.map PlaneRow.w).sum < 2^40) (hi : i < 1024)
    (k : ℕ) (hk : k < 1024) :
    lane 64 k (partnerSum (rawWalsh h) B i) < 2^63 ∧
    (lane 64 k (partnerSum (rawWalsh h) B i) : ℤ) =
      6*2^40 - coefficient (rawWalsh h) k - coefficient (rawWalsh h) (k ^^^ i)
        - 4 * (savings B [i,k] : ℤ) := by
  let u := reversed (rawWalsh h)
  let w := reflect64 (bonusRows B i) (2^40)
  have a (j : ℕ) (hj : j < 1024) : lane 64 j u ≤ 2*2^40 := (reverse_at p j hj).1
  have c (j : ℕ) (hj : j < 1024) : lane 64 j (swapAll i u) ≤ 2*2^40 := by
    rw [swap_all i u j hj hi]
    exact a _ (Nat.xor_lt_two_pow (n:=10) hj hi)
  have wv (j : ℕ) (hj : j < 1024) :
      lane 64 j w = 2^40 - lane 64 j (bonusRows B i) :=
    reflect_lane (by decide) (fun m z => (bonus_small B i hi b m z).le) j hj
  have ab (j : ℕ) (hj : j < 1024) : lane 64 j u + lane 64 j (swapAll i u) < 2^64 :=
    by have := a j hj; have := c j hj; omega
  have wc (j : ℕ) (hj : j < 1024) : 4 * lane 64 j w < 2^64 := by rw [wv j hj]; omega
  have eq (j : ℕ) (hj : j < 1024) :
      lane 64 j (u+swapAll i u) + lane 64 j (4*w) < 2^63 := by
    rw [lane_add ab j hj,lane_mul wc j hj,wv j hj]
    have := a j hj
    have := c j hj
    omega
  have m := lane_add (fun j hj => lt_trans (eq j hj) (by decide : 2^63 < (2:ℕ)^64)) k hk
  rw [partnerSum,m]
  refine ⟨eq k hk,?_⟩
  rw [lane_add ab k hk,lane_mul wc k hk,wv k hk,swap_all i _ k hk hi]
  have y := (reverse_at p k hk).2
  have z := (reverse_at p (k ^^^ i) (Nat.xor_lt_two_pow (n:=10) hk hi)).2
  have t := bonus_small B i hi b k hk
  rw [← bonus_rows B i hi b k hk]
  unfold u
  omega
end

-- PartnerGuard
/-! A single high-bit comparison returns a mask of all potential partners. -/
section
def filtered64 (p : ℕ) (limit : ℤ) (mask : ℕ) : Bool :=
  decide (0 ≤ limit) && decide (limit ≤ 2^63) &&
  ((((p + (2^63 - limit.toNat) * stripe 64 10) &&& (stripe 64 10 <<< 63))
    ||| (mask <<< 63)) == (mask <<< 63))

theorem flagged {p : ℕ} {limit : ℤ} {mask : ℕ} (a : filtered64 p limit mask = true)
    (b : ∀ k < 1024, lane 64 k p < 2^63) (k : ℕ) (hk : k < 1024)
    (ge : limit ≤ (lane 64 k p : ℤ)) : mask.testBit (64*k) = true := by
  simp only [filtered64,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨⟨n,m⟩,e⟩ := a
  have hit : (p + (2^63 - limit.toNat) * stripe 64 10).testBit (64*k+63) = true := by
    rw [high_bit64,high_add64 b (by omega) k hk]
    omega
  have f := congrArg (fun z : ℕ => z.testBit (64*k+63)) e
  rw [Nat.testBit_or,Nat.testBit_and,hit,high_stripe64 k hk,Bool.true_and,Bool.true_or,
    Nat.testBit_shiftLeft,decide_eq_true (by omega),Bool.true_and,Nat.add_sub_cancel] at f
  exact f.symm

def permitDeg (i m : ℕ) := (1 <<< (64*i)) ||| 1 ||| m

theorem clean_pair {i k m : ℕ} (nk : k ≠ 0) (ne : i ≠ k)
    (hit : (permitDeg i m).testBit (64*k) = true) : m.testBit (64*k) = true := by
  simp only [permitDeg,Nat.testBit_or,Bool.or_eq_true,
    Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero] at hit
  exact hit.resolve_left (by omega)

def lineCheck (s : Quote) (v : ℕ) (allowed : ℕ → ℕ) (i : ℕ) :=
  let T := coefficient v 0
  let y := coefficient v i
  i == 0 || decide (T - s.D < 3*y) ||
    filtered64 (partnerSum v s.B i) (6*2^40 + s.D - T + y) (permitDeg i (allowed i))

def screen (s : Quote) (allowed : ℕ → ℕ) :=
  let v := rawWalsh s.h
  absGuard v (2^40) && (List.range 1024).all (lineCheck s v allowed)
end

-- PairBonus
/-! Sum the plane improvements on an OR pair, retaining repeated rows. -/
section
theorem pair_triples (B : List PlaneRow) (s : ℕ → ℕ) (ok : ∀ p ∈ B, p.ok s = true)
    (u v : ℕ) (hu : u < 1024) (hv : v < 1024) :
    (∑ P ∈ tripleSet B, triplePay B P *
      (planePay (eitherBit (frequency (unpack u)) (frequency (unpack v))) P - 23)) =
      (savings B [u,v] : ℤ) := by
  let f := fun P => planePay (eitherBit (frequency (unpack u)) (frequency (unpack v))) P - 23
  let g := fun p : Small => if f p.key = 1 then p.w else 0
  have bit (p : PlaneRow) (m : p ∈ B) :
      f p.small.key = if saved (flags [u,v]) p then 1 else 0 :=
    pair_pay_bit p s (ok p m) u v hu hv
  have agg := aggregate (B.map PlaneRow.small) Small.key Small.w f g 1 (by
    intro p m
    obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
    unfold g
    rw [bit t k]
    split <;> simp)
  have e : ((B.map PlaneRow.small).map g).sum = savings B [u,v] := by
    rw [savings,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p m
    rw [Function.comp_apply]
    unfold g
    rw [bit p m]
    split <;> simp [PlaneRow.small]
  rw [one_mul,e] at agg
  exact agg

theorem pair_bonus {r : Ten → ℕ} (w : Prices r) (B : List PlaneRow)
    (hb : w.B = tripleSet B) (hz : w.z = triplePay B) (s : ℕ → ℕ)
    (ok : ∀ p ∈ B, p.ok s = true) (u v : ℕ) (hu : u < 1024) (hv : v < 1024) :
    planeBonus w (eitherBit (frequency (unpack u)) (frequency (unpack v))) =
      (savings B [u,v] : ℤ) := by
  rw [planeBonus,hb,hz]
  exact pair_triples B s ok u v hu hv

theorem pair_pay (B : List PlaneRow) (s : ℕ → ℕ) (ok : ∀ p ∈ B, p.ok s = true)
    (u v : ℕ) (hu : u < 1024) (hv : v < 1024) :
    (∑ P ∈ tripleSet B, triplePay B P *
      planePay (eitherBit (frequency (unpack u)) (frequency (unpack v))) P) =
      23 * ((B.map PlaneRow.w).sum : ℤ) + savings B [u,v] := by
  rw [← pair_triples B s ok u v hu hv,← triple_total,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun P _ => by ring
end

-- PartnerOrder
/-! Choose the initial functional by its Walsh coefficient and keep the other two interchangeable. -/
section
theorem or_iff (l m l' m' : Geo.D Ten)
    (e : ({l,m,l+m} : Finset _) = {l',m',l'+m'}) : eitherBit l m = eitherBit l' m' := by
  funext x
  have vanishes (a b : Geo.D Ten) :
      (∀ u ∈ ({a,b,a+b} : Finset _), u x = 0) ↔ a x = 0 ∧ b x = 0 := by
    simp only [Finset.forall_mem_insert,Finset.mem_singleton,forall_eq,LinearMap.add_apply]
    exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,by rw [h.1,h.2,add_zero]⟩⟩
  have both : (l x = 0 ∧ m x = 0) ↔ (l' x = 0 ∧ m' x = 0) := by
    rw [← vanishes,← vanishes,e]
  exact ite_congr (propext both) (fun _ => rfl) (fun _ => rfl)

theorem plane_bonus_nonneg {r : Ten → ℕ} (w : Prices r) (q : Ten → F) :
    0 ≤ planeBonus w q := by
  apply Finset.sum_nonneg
  intro P m
  refine mul_nonneg (w.coefficients _ m) ?_
  rw [planePay]
  exact (show ∀ a : F, (0:ℤ) ≤ 24 - (one a : ℤ) - 23 by decide) _

theorem table_order {r : Ten → ℕ} (w : Prices r)
    (h : ∀ l m : Geo.D Ten, l ≠ 0 → m ≠ 0 → l ≠ m →
      3 * walsh w.h l ≤ walsh w.h 0 - w.G₀ →
      w.G₀ + 4*planeBonus w (eitherBit l m) ≤ pairGain w l m → Solved r (eitherBit l m)) :
    PairTable w := by
  intro l m nl nm ne e
  have via (a b : Geo.D Ten) (na : a ≠ 0) (nb : b ≠ 0) (ab : a ≠ b)
      (eq : ({l,m,l+m} : Finset _) = {a,b,a+b})
      (first : 3 * walsh w.h a ≤ walsh w.h 0 - w.G₀) : Solved r (eitherBit l m) := by
    rw [or_iff _ _ _ _ eq] at e ⊢
    rw [← pair_gain _ nl nm ne,eq,pair_gain _ na nb ab] at e
    exact h _ _ na nb ab first e
  by_cases pl : 3 * walsh w.h l ≤ walsh w.h 0 - w.G₀
  · exact h _ _ nl nm ne pl e
  by_cases pm : 3 * walsh w.h m ≤ walsh w.h 0 - w.G₀
  · apply via m l nm nl ne.symm _ pm
    rw [add_comm m l,Finset.insert_comm]
  have ns : l + m ≠ 0 := (Square.add_zero_iff _ _).not.mpr ne
  have sl : l + m ≠ l := by simp [nm]
  apply via (l+m) l ns nl sl
  · rw [add_right_comm l m l,Square.twice,zero_add]
    ext
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  have p := plane_bonus_nonneg w (eitherBit l m)
  unfold pairGain at e
  omega
end

-- MarkedPairsMask
/-! Mark every member of the same three-element set at the starts of 64-bit lanes. -/
section
def markTriple (i x y : ℕ) : ℕ :=
  let z := x ^^^ y
  if (i == x) || (i == y) || (i == z) then
    (1 <<< (64*x)) ||| (1 <<< (64*y)) ||| (1 <<< (64*z))
  else 0

def permit (L : List (ℕ × ℕ)) (i : ℕ) : ℕ :=
  L.foldr (fun t w => markTriple i t.1 t.2 ||| w) 0

theorem marked_bit (i v x y : ℕ) (h : (markTriple i x y).testBit (64*v) = true) :
    (i = x ∨ i = y ∨ i = x ^^^ y) ∧ (v = x ∨ v = y ∨ v = x ^^^ y) := by
  simp only [markTriple] at h
  split at h
  next m =>
    simp only [Bool.or_eq_true,beq_iff_eq,or_assoc] at m
    refine ⟨m,?_⟩
    simp only [Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,
      Bool.or_eq_true,decide_eq_true_eq] at h
    omega
  simp at h

theorem permitted_triple (L : List (ℕ × ℕ)) (i v : ℕ)
    (m : (permit L i).testBit (64*v) = true) :
    ∃ t ∈ L, (i = t.1 ∨ i = t.2 ∨ i = t.1 ^^^ t.2) ∧
      (v = t.1 ∨ v = t.2 ∨ v = t.1 ^^^ t.2) := by
  induction L with
  | nil => simp [permit] at m
  | cons t L ih =>
    change (markTriple i t.1 t.2 ||| permit L i).testBit (64*v) = true at m
    rw [Nat.testBit_or,Bool.or_eq_true] at m
    rcases m with h|h
    · exact ⟨t,List.mem_cons_self,marked_bit i v _ _ h⟩
    obtain ⟨a,ha,k⟩ := ih h
    exact ⟨a,List.mem_cons_of_mem _ ha,k⟩

theorem marked_keys (i v x y : ℕ) (ne : i ≠ v)
    (a : i = x ∨ i = y ∨ i = x ^^^ y) (b : v = x ∨ v = y ∨ v = x ^^^ y) :
    ({i,v,i ^^^ v} : Finset ℕ) = {x,y,x ^^^ y} := by
  have drop (p q : ℕ) : p ^^^ (p ^^^ q) = q := by
    rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> try contradiction
  all_goals
    ext t
    simp only [Finset.mem_insert,Finset.mem_singleton,drop,Nat.xor_comm]
  all_goals tauto
end

end Audit43.Binary.Eight.Coverage.Search
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Geo RowEnd
open scoped Classical

-- OrbitMotionDefs
/-! The rows of a binary linear map are the images of the coordinate frequencies under pullback. -/
section
abbrev Motion10 := Fin 10 → ℕ

def motion (R : Motion10) : Ten →ₗ[F] Ten :=
  LinearMap.pi fun i => decode (R i)

def rowsOK (R : Motion10) : Bool :=
  (List.finRange 10).all fun i => decide (R i < 1024)

def xorPack (R : Motion10) := ((List.finRange 10).map R).foldr (· ^^^ ·) 0

def pullback (R : Motion10) (u : ℕ) :=
  xorPack fun i => if u.testBit i.val then R i else 0

theorem xorPack_unpack (R : Motion10) : unpack (xorPack R) = ∑ i, unpack (R i) := by
  have h : ∀ l : List (Fin 10),
      unpack ((l.map R).foldr (· ^^^ ·) 0) = (l.map fun i => unpack (R i)).sum := by
    intro l
    induction l with
    | nil => exact unpack_zero
    | cons i l ih =>
      rw [List.map_cons,List.foldr_cons,unpack_xor,ih,List.map_cons,List.sum_cons]
  rw [xorPack,h,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]

theorem motion_pullback (R : Motion10) (u : ℕ) :
    (decode u).comp (motion R) = decode (pullback R u) := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.comp_apply,decode,frequency_eval,decode,pullback,xorPack_unpack,
    frequency_symm,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change digit i.val u * frequency (unpack (R i)) x = _
  rw [frequency_symm (unpack (R i))]
  unfold digit
  split <;> simp [unpack_zero]
end

-- OrbitMotion
/-! Check an arbitrary rank function and exclude a nontrivial kernel. -/
section
theorem motion_preserves (r : ℕ → ℕ) (R : Motion10)
    (nozero : ∀ x : Ten, motion R x = 0 → x = 0)
    (preserves : ∀ x, r (key (motion R x)) = r (key x)) :
    ∃ e : Ten ≃ₗ[F] Ten, (∀ x, r (key (e x)) = r (key x)) ∧
      ∀ u, (decode u).comp e.toLinearMap = decode (pullback R u) := by
  have inj := (injective_iff_map_eq_zero _).mpr nozero
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩
  exact ⟨LinearEquiv.ofBijective (motion R) bij,preserves,motion_pullback R⟩
end

-- OrbitMotionGrid
/-! Pull back the twelve grid entries once and compare both complete rank masks. -/
section
def movePanel (R : Motion10) (p : Panel) : Panel :=
  ⟨pullback R p.u,pullback R p.v,pullback R p.w⟩

def moveGrid (R : Motion10) (g : Grid) : Grid :=
  ⟨movePanel R g.a,movePanel R g.b,movePanel R g.c,movePanel R g.d⟩

def matchesRanks (g : Grid) (h l : ℕ) : Bool :=
  let v := (g.expand 1).row
  (high v == h) && (low v == l)

def maskMotionOK (g : Grid) (h l : ℕ) (R : Motion10) : Bool :=
  rowsOK R && ((h ||| l) == 2^1024-2) &&
    matchesRanks g h l && matchesRanks (moveGrid R g) h l

theorem moved_panel (R : Motion10) (p : Panel) (x : Ten) :
    (movePanel R p).form x = p.form (motion R x) := by
  have e (u : ℕ) : decode (pullback R u) x = decode u (motion R x) :=
    DFunLike.congr_fun (motion_pullback R u).symm x
  funext i
  fin_cases i
  · exact e p.u
  · exact e p.v
  · exact e p.w

theorem moved_grid (R : Motion10) (g : Grid) (x : Ten) :
    (moveGrid R g).chart x = g.chart (motion R x) := by
  let col (i : Fin 4) : Geo.D Costing.V := LinearMap.proj i
  change (∑ i, (col i).smulRight (((moveGrid R g).col i).form x)) =
    ∑ i, (col i).smulRight ((g.col i).form (motion R x))
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : (moveGrid R g).col i = movePanel R (g.col i) := by fin_cases i <;> rfl
  rw [eq,moved_panel]

theorem rank_match {g : Grid} {h l : ℕ} (p : matchesRanks g h l = true) (x : Ten) :
    byMasks h l (key x) = rho (g.chart x) := by
  simp only [matchesRanks,Bool.and_eq_true,beq_iff_eq] at p
  rw [← p.1,← p.2]
  exact chart_profile g x

theorem mask_motion_ok (g : Grid) (h l : ℕ) (R : Motion10) (ok : maskMotionOK g h l R = true) :
    ∃ e : Ten ≃ₗ[F] Ten, (∀ x, byMasks h l (key (e x)) = byMasks h l (key x)) ∧
      ∀ u, (decode u).comp e.toLinearMap = decode (pullback R u) := by
  simp only [maskMotionOK,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨_,nz⟩,a⟩,b⟩ := ok
  have pres (x : Ten) : byMasks h l (key (motion R x)) = byMasks h l (key x) := by
    rw [rank_match a,rank_match b x,moved_grid]
  apply motion_preserves (byMasks h l) R _ pres
  intro x eq
  have z := (rank_match b x).trans ((rho_zero _).mpr
    (by rw [moved_grid,eq,map_zero]))
  simp only [matchesRanks,Bool.and_eq_true,beq_iff_eq] at a
  have u : countRank (g.expand 1).row (key x) = 0 := by
    rw [countRank,a.1,a.2]
    exact z
  rw [count_rank_zero,a.1,a.2,nz] at u
  by_contra n
  have pos : 1 ≤ key x := Nat.pos_of_ne_zero fun p =>
    n ((unpack_key x).symm.trans ((congrArg unpack p).trans unpack_zero))
  have bits : 2^1024-2 = (2^1024-1) ^^^ (1:ℕ) := by decide +kernel
  rw [bits,digit,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (key_lt x),
    Nat.testBit_lt_two_pow (show 1 < 2^(key x) from Nat.one_lt_pow (by omega) (by decide))] at u
  contradiction
end

-- MoveOrbit
/-! Change the ordered generators of an OR pair and transport exclusions by a verified motion. -/
section
def IsMotion (r : ℕ → ℕ) (R : Motion10) : Prop :=
  ∃ e : Ten ≃ₗ[F] Ten, (∀ x, r (key (e x)) = r (key x)) ∧
    ∀ u, (decode u).comp e.toLinearMap = decode (pullback R u)

def OR10 (i j : ℕ) := eitherBit (decode i) (decode j)

def inThree (i j k : ℕ) : Bool :=
  (k == i) || (k == j) || (k == (i ^^^ j))

def sameOR (i j k l : ℕ) : Bool :=
  inThree i j k && inThree i j l && inThree k l i && inThree k l j

theorem decode_xor (i j : ℕ) : decode (i ^^^ j) = decode i + decode j := by
  apply LinearMap.ext
  intro x
  simp only [decode,unpack_xor,LinearMap.add_apply]
  rw [frequency_symm, map_add,frequency_symm _ (unpack i),frequency_symm _ (unpack j)]

theorem third_zero {i j k : ℕ} (p : inThree i j k = true) {x : Ten}
    (a : decode i x = 0) (b : decode j x = 0) : decode k x = 0 := by
  simp only [inThree,Bool.or_eq_true,beq_iff_eq] at p
  rcases p with (rfl|rfl)|rfl
  · exact a
  · exact b
  rw [decode_xor,LinearMap.add_apply,a,b,zero_add]

theorem same_or (i j k l : ℕ) (s : sameOR i j k l = true) : OR10 i j = OR10 k l := by
  simp only [sameOR,Bool.and_eq_true] at s
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := s
  funext x
  apply ite_congr _ (fun _ => rfl) (fun _ => rfl)
  exact propext ⟨fun z => ⟨third_zero a z.1 z.2,third_zero b z.1 z.2⟩,
    fun z => ⟨third_zero c z.1 z.2,third_zero d z.1 z.2⟩⟩

theorem move_or (e : Ten ≃ₗ[F] Ten) (R : Motion10)
    (p : ∀ u, (decode u).comp e.toLinearMap = decode (pullback R u))
    (i j k l : ℕ) (same : sameOR (pullback R i) (pullback R j) k l = true) :
    OR10 i j ∘ e = OR10 k l := by
  rw [← same_or _ _ _ _ same,OR10,OR10,← p,← p]
  rfl

theorem solve_move (r : ℕ → ℕ) (R : Motion10) (m : IsMotion r R) (i j k l : ℕ)
    (same : sameOR (pullback R i) (pullback R j) k l = true)
    (h : Solved (fun x => r (key x)) (OR10 i j)) :
    Solved (fun x => r (key x)) (OR10 k l) := by
  obtain ⟨e,rank,p⟩ := m
  obtain ⟨a,q,out⟩ := h
  refine ⟨a.trans e.symm,?_,?_⟩
  · intro x
    change r (key (e.symm (a x))) = r (key x)
    rw [← rank (e.symm (a x)),e.apply_symm_apply]
    exact q x
  have comp : OR10 k l ∘ (a.trans e.symm) = OR10 i j ∘ a := by
    rw [← move_or e R p i j k l same]
    funext x
    exact congrArg (OR10 i j) (e.apply_symm_apply (a x))
  rw [comp]
  exact out

theorem forbid_move (r : ℕ → ℕ) (R : Motion10) (m : IsMotion r R) (i j : ℕ)
    (same : sameOR (pullback R i) (pullback R j) i j = true) (u : ℕ)
    (h : Forbidden (fun x => r (key x)) (OR10 i j) (decode u)) :
    Forbidden (fun x => r (key x)) (OR10 i j) (decode (pullback R u)) := by
  obtain ⟨e,rank,p⟩ := m
  rw [← p]
  exact Forbidden.moved e rank (fun x => congrFun (move_or e R p i j i j same) x) _ h
end

end Audit43.Binary.Eight.Coverage.Search
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.Search
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd PriceList SixCosets

-- MarkedPairs
/-! A marked nontrivial pair has the same OR as one of the supplied pairs. -/
section
theorem permit_cases (L : List (ℕ × ℕ)) (i v : ℕ) (_ni : i ≠ 0) (_nv : v ≠ 0)
    (ne : i ≠ v) (m : (permit L i).testBit (64*v) = true) :
    ∃ t ∈ L, OR10 i v = OR10 t.1 t.2 := by
  obtain ⟨t,mt,a,b⟩ := permitted_triple L i v m
  refine ⟨t,mt,or_iff _ _ _ _ ?_⟩
  have e := congrArg (Finset.image decode) (marked_keys i v t.1 t.2 ne a b)
  simpa only [Finset.image_insert,Finset.image_singleton,decode_xor] using e
end

-- PartnerResult
/-! Every pair meeting the first inequality has a solved representative. -/
section
variable {s : Quote} {r : ℕ → ℕ}

theorem Good.survives (e : Good s r) (L : List (ℕ × ℕ))
    (pass : screen s (permit L) = true) (l m : Geo.D Ten)
    (nl : l ≠ 0) (nm : m ≠ 0) (ne : l ≠ m)
    (small : 3 * walsh e.prices.h l ≤ walsh e.prices.h 0 - e.prices.G₀)
    (big : e.prices.G₀ + 4*planeBonus e.prices (eitherBit l m) ≤ pairGain e.prices l m) :
    ∃ t ∈ L, eitherBit l m = OR10 t.1 t.2 := by
  have ni : encode l ≠ 0 := fun t => nl (encode_injective (t.trans encode_zero.symm))
  have nk : encode m ≠ 0 := fun t => nm (encode_injective (t.trans encode_zero.symm))
  have nd : encode l ≠ encode m := fun t => ne (encode_injective t)
  have z : coefficient (rawWalsh s.h) 0 = walsh e.prices.h 0 :=
    (congrArg (coefficient (rawWalsh s.h)) encode_zero.symm).trans (at_key s.h 0)
  have f (x : Geo.D Ten) : coefficient (rawWalsh s.h) (encode x) = walsh e.prices.h x :=
    at_key s.h x
  have a := Bool.and_eq_true_iff.mp pass
  have q := List.all_eq_true.mp a.2 (encode l) (List.mem_range.mpr (encode_lt l))
  have s₀ : ¬ (coefficient (rawWalsh s.h) 0 - s.D <
      3 * coefficient (rawWalsh s.h) (encode l)) := by
    rw [z,f,← e.threshold]
    exact not_lt.mpr small
  simp only [lineCheck,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,ni,s₀,false_or] at q
  have p := partner_sum a.1 e.small (encode_lt l)
  have b := pair_bonus e.prices s.B rfl rfl r e.planes _ _ (encode_lt l) (encode_lt m)
  change planeBonus e.prices (eitherBit (decode (encode l)) (decode (encode m))) = _ at b
  rw [decode_encode,decode_encode] at b
  have t := (p _ (encode_lt m)).2
  rw [Nat.xor_comm,← encode_add,f,f,← b] at t
  have bit := flagged q (fun k hk => (p k hk).1) _ (encode_lt m) (by
    rw [t,z,f,← e.threshold]
    unfold pairGain at big
    omega)
  obtain ⟨u,mem,h⟩ := permit_cases L _ _ ni nk nd (clean_pair nk nd bit)
  exact ⟨u,mem,by simpa only [OR10,decode_encode] using h⟩

theorem Good.pairs (e : Good s r) (L : List (ℕ × ℕ))
    (pass : screen s (permit L) = true)
    (ok : ∀ t ∈ L, Solved (fun x => r (key x)) (OR10 t.1 t.2)) : PairTable e.prices := by
  apply table_order
  intro l m a b c d f
  obtain ⟨t,u,p⟩ := e.survives L pass l m a b c d f
  rw [p]
  exact ok t u
end

end Audit43.Binary.Eight.Coverage.Search
end

-- Nine
/-! The chart obstruction and the rank-one weight-nine threshold. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}

theorem checked_out (f : Setup a b c u v) (ind : IndependentPairs a b)
    (j : MatL Ten M) (inj : Function.Injective j) (sub : ∀ x, j x ∈ neighbour b c u v)
    (p : Checked (ranks j)) : False := by
  rcases p with a₀|a₁
  · obtain ⟨w⟩ := a₀
    exact FourSpace.reject w f j inj sub (fun _ => rfl)
  obtain ⟨w,t,table⟩ := a₁
  obtain ⟨P,N,a₁,a₂,z,d,s,i,g⟩ :=
    SixCosets.local_two f ind inj sub (by simp [Ten]) w t
  exact pair_table_out f ind inj sub table a₁ a₂ z d s i g

theorem force_atoms (cover : FiniteCover) (f : Setup a b c u v) (low : MinimumEight a)
    (ind : IndependentPairs a b) : Atoms (compress (neighbour b c u v)).range := by
  by_contra non
  obtain ⟨j,inj,h,w⟩ := chart_of_cover cover (f.ten low).2 (neighbour_dims f low).1 non
  exact checked_out f ind j inj h w

def RankOneNine (g : M →ₗ[F] (I → F)) : Prop :=
  ∀ u v : V, u ≠ 0 → v ≠ 0 → 9 ≤ weight g (ruling u v)

end Audit43.Binary.Eight.Coverage
end

noncomputable section
namespace Audit43.Binary.Eight.Coverage.PriceList
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd FourSpace

-- PriceType10
/-! Type 10. The kernel checks 448 four-spaces and 21 planes. -/
section
def weights10 : Weights where
  blocks := [⟨412668,69,142,307,530⟩,⟨804756,69,152,297,538⟩,⟨566700,69,153,298,523⟩,⟨566700,69,156,317,526⟩,
    ⟨267694,69,157,305,575⟩,⟨42129,69,159,315,573⟩,⟨317199,69,161,283,573⟩,⟨317199,69,169,307,541⟩,
    ⟨985969,69,174,281,534⟩,⟨15450,69,177,297,526⟩,⟨15450,69,186,290,523⟩,⟨1116146,70,153,295,517⟩,
    ⟨483850,70,156,305,574⟩,⟨985969,70,157,293,538⟩,⟨50719,70,161,267,533⟩,⟨946456,70,161,319,562⟩,
    ⟨1116146,70,179,287,513⟩,⟨584865,70,180,319,554⟩,⟨50719,70,183,318,555⟩,⟨356577,70,184,282,519⟩,
    ⟨554912,73,149,311,561⟩,⟨838702,73,158,317,562⟩,⟨1116146,73,172,273,567⟩,⟨603327,73,177,270,533⟩,
    ⟨603327,73,182,263,530⟩,⟨554912,73,184,277,574⟩,⟨189158,74,135,307,533⟩,⟨985969,74,135,318,543⟩,
    ⟨946456,74,150,309,558⟩,⟨554912,74,152,297,535⟩,⟨351794,74,152,317,550⟩,⟨189158,74,164,289,562⟩,
    ⟨351794,74,165,279,534⟩,⟨483850,74,166,279,530⟩,⟨42129,74,166,293,539⟩,⟨838702,74,173,257,574⟩,
    ⟨838702,74,177,265,551⟩,⟨189158,77,138,289,574⟩,⟨985969,77,138,299,569⟩,⟨985969,77,145,307,518⟩,
    ⟨483850,77,155,297,522⟩,⟨50719,77,156,309,547⟩,⟨838702,77,161,266,543⟩,⟨483850,77,172,295,542⟩,
    ⟨97289,77,182,279,514⟩,⟨554912,77,184,263,534⟩,⟨697136,77,185,289,514⟩,⟨697136,77,186,271,542⟩,
    ⟨412668,78,139,298,573⟩,⟨317199,78,153,309,527⟩,⟨267694,78,156,291,533⟩,⟨251629,78,161,310,563⟩,
    ⟨948414,78,164,310,537⟩,⟨340764,78,164,319,566⟩,⟨412668,78,172,278,543⟩,⟨267694,78,180,278,523⟩,
    ⟨317199,78,184,309,543⟩,⟨948414,82,142,317,554⟩,⟨804756,82,170,270,567⟩,⟨15450,82,170,283,526⟩,
    ⟨998724,82,172,291,553⟩,⟨97289,82,173,305,554⟩,⟨584865,82,180,285,547⟩,⟨340764,82,182,301,547⟩,
    ⟨948414,82,184,267,517⟩,⟨97289,82,184,310,519⟩,⟨351794,82,189,293,574⟩,⟨584865,82,190,285,550⟩,
    ⟨697136,83,164,314,565⟩,⟨998724,83,167,267,569⟩,⟨267694,83,169,286,565⟩,⟨340764,83,177,319,517⟩,
    ⟨946456,83,180,298,545⟩,⟨97289,83,181,314,567⟩,⟨317199,83,183,299,513⟩,⟨998724,83,190,290,533⟩,
    ⟨340764,85,142,301,554⟩,⟨697136,85,152,310,527⟩,⟨584865,85,154,318,531⟩,⟨267694,85,172,289,538⟩,
    ⟨584865,85,177,271,521⟩,⟨225270,85,180,269,539⟩,⟨946456,85,183,318,527⟩,⟨50719,85,184,305,555⟩,
    ⟨584865,85,185,289,554⟩,⟨340764,85,187,271,569⟩,⟨351794,87,138,302,549⟩,⟨483850,87,138,318,561⟩,
    ⟨356577,87,143,315,573⟩,⟨97289,87,154,302,527⟩,⟨1116146,87,156,293,563⟩,⟨804756,87,163,270,571⟩,
    ⟨483850,87,166,266,553⟩,⟨351794,87,175,266,513⟩,⟨225270,87,186,309,547⟩,⟨412668,88,142,293,546⟩,
    ⟨267694,88,142,297,531⟩,⟨946456,88,143,294,541⟩,⟨50719,88,143,315,553⟩,⟨1116146,88,145,303,573⟩,
    ⟨97289,88,147,295,526⟩,⟨317199,88,161,283,533⟩,⟨998724,88,170,275,533⟩,⟨412668,88,172,283,557⟩,
    ⟨1116146,88,172,311,522⟩,⟨838702,88,180,262,559⟩,⟨1151044,88,180,282,557⟩,⟨225270,88,183,314,569⟩,
    ⟨483850,88,185,306,525⟩,⟨566700,88,186,270,573⟩,⟨998724,88,190,274,527⟩,⟨251629,89,142,298,545⟩,
    ⟨1116146,89,173,263,518⟩,⟨800661,89,174,310,539⟩,⟨800661,89,182,274,545⟩,⟨1151044,89,182,282,557⟩,
    ⟨251629,89,183,303,514⟩,⟨251629,89,183,309,515⟩,⟨838702,90,139,307,574⟩,⟨189158,90,157,313,546⟩,
    ⟨317199,90,159,299,553⟩,⟨838702,90,165,313,539⟩,⟨317199,90,172,293,523⟩,⟨1116146,90,187,318,551⟩,
    ⟨267694,91,135,319,561⟩,⟨317199,91,158,291,545⟩,⟨804756,91,163,258,519⟩,⟨15450,91,164,310,561⟩,
    ⟨985969,91,170,306,559⟩,⟨412668,91,173,259,513⟩,⟨15450,91,177,274,533⟩,⟨566700,91,181,258,513⟩,
    ⟨566700,91,181,310,537⟩,⟨317199,91,183,259,545⟩,⟨42129,91,190,266,573⟩,⟨356577,92,134,293,539⟩,
    ⟨603327,92,147,311,542⟩,⟨15450,92,147,314,525⟩,⟨554912,92,149,311,538⟩,⟨985969,92,153,289,562⟩,
    ⟨584865,92,155,302,547⟩,⟨697136,92,155,310,521⟩,⟨697136,92,155,319,530⟩,⟨351794,92,164,262,573⟩,
    ⟨603327,92,169,311,570⟩,⟨804756,92,182,274,525⟩,⟨189158,92,184,266,521⟩,⟨340764,92,184,273,531⟩,
    ⟨42129,92,184,278,523⟩,⟨251629,92,184,303,545⟩,⟨800661,92,184,303,566⟩,⟨804756,92,185,299,566⟩,
    ⟨15450,92,186,286,553⟩,⟨948414,92,186,315,569⟩,⟨351794,92,189,290,537⟩,⟨15450,93,152,305,534⟩,
    ⟨15450,93,152,314,523⟩,⟨42129,93,164,278,549⟩,⟨1151044,93,166,313,542⟩,⟨1151044,93,166,314,543⟩,
    ⟨340764,93,167,275,546⟩,⟨412668,93,167,313,571⟩,⟨998724,93,169,315,517⟩,⟨948414,93,184,257,550⟩,
    ⟨948414,93,187,314,549⟩,⟨946456,94,134,298,545⟩,⟨946456,94,161,275,518⟩,⟨603327,94,166,258,553⟩,
    ⟨697136,94,166,275,514⟩,⟨412668,94,166,293,543⟩,⟨566700,94,167,293,570⟩,⟨566700,94,167,294,571⟩,
    ⟨189158,94,169,285,562⟩,⟨340764,94,181,273,550⟩,⟨251629,94,185,294,541⟩,⟨251629,94,186,287,541⟩,
    ⟨1116146,95,134,301,519⟩,⟨251629,95,179,265,546⟩,⟨1151044,95,179,278,529⟩,⟨800661,95,184,285,515⟩,
    ⟨251629,95,184,294,515⟩,⟨800661,95,186,270,563⟩,⟨251629,95,189,265,563⟩,⟨483850,98,134,282,567⟩,
    ⟨603327,98,150,270,551⟩,⟨697136,98,150,285,526⟩,⟨412668,98,150,299,529⟩,⟨42129,98,167,282,537⟩,
    ⟨267694,98,167,285,534⟩,⟨1151044,98,180,287,570⟩,⟨483850,98,184,277,518⟩,⟨42129,98,184,281,574⟩,
    ⟨1151044,98,189,278,529⟩,⟨356577,98,190,307,538⟩,⟨584865,99,135,319,565⟩,⟨340764,99,143,302,569⟩,
    ⟨267694,99,149,282,571⟩,⟨946456,99,156,309,558⟩,⟨584865,99,157,271,550⟩,⟨584865,99,164,302,565⟩,
    ⟨50719,99,174,306,539⟩,⟨340764,99,184,298,575⟩,⟨697136,99,185,289,558⟩,⟨225270,99,187,279,526⟩,
    ⟨946456,100,138,306,575⟩,⟨1151044,100,139,270,563⟩,⟨1116146,100,139,279,569⟩,⟨267694,100,147,299,542⟩,
    ⟨483850,100,149,282,567⟩,⟨998724,100,154,301,555⟩,⟨412668,100,156,281,559⟩,⟨1116146,100,156,313,522⟩,
    ⟨317199,100,158,265,559⟩,⟨412668,100,159,259,542⟩,⟨838702,100,175,309,535⟩,⟨225270,100,179,267,533⟩,
    ⟨998724,100,181,302,553⟩,⟨97289,100,184,275,550⟩,⟨566700,100,184,294,571⟩,⟨50719,100,184,309,522⟩,
    ⟨189158,101,135,285,574⟩,⟨317199,101,156,275,541⟩,⟨412668,101,156,294,513⟩,⟨412668,101,159,307,573⟩,
    ⟨356577,101,170,279,542⟩,⟨838702,101,172,315,529⟩,⟨1151044,101,186,258,515⟩,⟨985969,101,187,262,521⟩,
    ⟨50719,102,169,318,541⟩,⟨50719,102,177,271,541⟩,⟨985969,102,180,266,565⟩,⟨800661,102,185,286,541⟩,
    ⟨225270,102,186,301,514⟩,⟨1116146,102,189,318,529⟩,⟨225270,102,189,319,545⟩,⟨838702,103,138,259,562⟩,
    ⟨554912,103,149,286,525⟩,⟨603327,103,152,305,570⟩,⟨1116146,103,159,261,518⟩,⟨603327,103,177,297,546⟩,
    ⟨554912,103,185,262,525⟩,⟨317199,105,142,269,571⟩,⟨97289,105,143,258,529⟩,⟨998724,105,145,269,575⟩,
    ⟨340764,105,150,270,531⟩,⟨697136,105,164,294,565⟩,⟨946456,105,177,294,541⟩,⟨267694,105,181,271,525⟩,
    ⟨998724,105,187,305,550⟩,⟨50719,107,134,265,531⟩,⟨800661,107,135,265,534⟩,⟨838702,107,143,266,537⟩,
    ⟨948414,107,145,290,549⟩,⟨998724,107,147,305,527⟩,⟨42129,107,153,257,542⟩,⟨356577,107,153,278,567⟩,
    ⟨225270,107,180,310,517⟩,⟨50719,107,183,265,518⟩,⟨584865,108,134,289,531⟩,⟨351794,108,138,274,567⟩,
    ⟨356577,108,147,295,530⟩,⟨804756,108,149,290,525⟩,⟨15450,108,149,310,571⟩,⟨251629,108,150,287,546⟩,
    ⟨351794,108,152,266,567⟩,⟨340764,108,154,291,558⟩,⟨948414,108,154,302,537⟩,⟨189158,108,157,259,553⟩,
    ⟨697136,108,157,314,575⟩,⟨603327,108,163,269,566⟩,⟨15450,108,163,302,571⟩,⟨985969,108,180,286,573⟩,
    ⟨42129,108,181,262,513⟩,⟨804756,108,181,279,570⟩,⟨603327,108,182,277,558⟩,⟨697136,108,186,285,546⟩,
    ⟨800661,108,189,287,521⟩,⟨554912,108,190,266,561⟩,⟨946456,109,143,262,531⟩,⟨189158,109,150,305,543⟩,
    ⟨351794,109,153,262,519⟩,⟨584865,109,154,290,531⟩,⟨251629,109,155,303,558⟩,⟨603327,109,164,263,566⟩,
    ⟨554912,109,164,277,538⟩,⟨603327,109,164,298,561⟩,⟨267694,109,170,283,530⟩,⟨946456,109,177,265,546⟩,
    ⟨97289,109,177,291,554⟩,⟨351794,109,179,257,554⟩,⟨356577,109,181,267,513⟩,⟨804756,110,154,258,523⟩,
    ⟨15450,110,154,277,514⟩,⟨554912,110,155,297,534⟩,⟨998724,110,156,273,539⟩,⟨985969,110,159,301,571⟩,
    ⟨554912,110,163,297,562⟩,⟨351794,110,179,279,562⟩,⟨267694,110,180,277,547⟩,⟨800661,110,183,258,515⟩,
    ⟨356577,110,184,281,555⟩,⟨1151044,111,139,261,530⟩,⟨189158,111,139,262,565⟩,⟨985969,111,152,283,517⟩,
    ⟨412668,111,153,261,523⟩,⟨838702,111,158,311,541⟩,⟨356577,111,177,306,553⟩,⟨412668,111,181,281,558⟩,
    ⟨317199,111,184,305,523⟩,⟨584865,114,152,319,518⟩,⟨42129,114,159,299,542⟩,⟨356577,114,159,305,522⟩,
    ⟨998724,114,169,291,534⟩,⟨554912,114,170,286,551⟩,⟨998724,114,172,269,554⟩,⟨804756,115,149,286,561⟩,
    ⟨566700,115,150,299,546⟩,⟨948414,115,152,290,549⟩,⟨800661,115,161,267,526⟩,⟨42129,115,165,267,513⟩,
    ⟨225270,115,174,305,555⟩,⟨1116146,115,174,306,535⟩,⟨566700,115,182,298,523⟩,⟨804756,115,182,302,561⟩,
    ⟨189158,115,184,269,559⟩,⟨554912,116,138,274,561⟩,⟨42129,116,138,317,530⟩,⟨317199,116,142,281,571⟩,
    ⟨317199,116,147,265,575⟩,⟨50719,116,147,319,545⟩,⟨251629,116,150,287,526⟩,⟨566700,116,150,314,549⟩,
    ⟨42129,116,152,281,555⟩,⟨340764,116,152,290,517⟩,⟨189158,116,152,298,529⟩,⟨800661,116,152,309,538⟩,
    ⟨251629,116,152,309,558⟩,⟨948414,116,165,317,526⟩,⟨356577,116,166,318,533⟩,⟨97289,116,169,261,570⟩,
    ⟨483850,116,169,279,530⟩,⟨356577,116,169,286,559⟩,⟨554912,116,170,277,551⟩,⟨566700,116,172,283,558⟩,
    ⟨97289,116,172,302,533⟩,⟨50719,116,172,315,522⟩,⟨189158,116,173,266,565⟩,⟨948414,116,175,302,537⟩,
    ⟨800661,116,179,314,555⟩,⟨483850,116,185,262,533⟩,⟨340764,116,187,258,547⟩,⟨1116146,117,158,306,557⟩,
    ⟨351794,117,159,286,519⟩,⟨483850,117,163,269,562⟩,⟨356577,117,164,269,518⟩,⟨804756,117,167,297,554⟩,
    ⟨225270,117,169,273,526⟩,⟨351794,117,170,281,562⟩,⟨483850,117,184,278,519⟩,⟨97289,117,186,269,550⟩,
    ⟨697136,118,135,298,521⟩,⟨15450,118,143,269,538⟩,⟨225270,118,145,315,553⟩,⟨697136,118,152,282,547⟩,
    ⟨800661,118,155,303,565⟩,⟨97289,118,156,270,557⟩,⟨251629,118,161,298,563⟩,⟨15450,118,164,283,554⟩,
    ⟨225270,118,174,295,514⟩,⟨566700,118,175,283,558⟩,⟨948414,118,175,317,554⟩,⟨1151044,118,189,261,530⟩,
    ⟨15450,119,143,299,514⟩,⟨340764,119,145,271,570⟩,⟨412668,119,153,282,559⟩,⟨948414,119,154,257,514⟩,
    ⟨998724,119,156,275,538⟩,⟨42129,119,166,283,530⟩,⟨15450,119,169,299,550⟩,⟨1151044,119,173,259,514⟩,
    ⟨1151044,119,173,303,566⟩,⟨948414,119,175,301,539⟩,⟨584865,120,135,306,547⟩,⟨267694,120,142,274,521⟩,
    ⟨584865,120,143,290,521⟩,⟨225270,120,147,271,541⟩,⟨946456,120,150,266,547⟩,⟨838702,120,156,262,549⟩,
    ⟨1151044,120,156,313,542⟩,⟨225270,120,161,314,519⟩,⟨985969,120,164,259,522⟩,⟨267694,120,166,275,553⟩,
    ⟨1151044,120,179,310,559⟩,⟨985969,120,181,273,523⟩,⟨838702,120,183,261,555⟩,⟨946456,120,183,265,546⟩,
    ⟨50719,121,134,306,545⟩,⟨998724,121,147,286,575⟩,⟨356577,121,152,274,543⟩,⟨225270,121,156,310,567⟩,
    ⟨800661,121,157,287,570⟩,⟨50719,121,161,267,518⟩,⟨948414,121,165,257,550⟩,⟨42129,121,175,293,562⟩,
    ⟨838702,121,180,263,545⟩,⟨97289,122,139,290,575⟩,⟨603327,122,143,294,525⟩,⟨340764,122,145,294,527⟩,
    ⟨603327,122,152,278,551⟩,⟨804756,122,155,277,534⟩,⟨566700,122,159,257,514⟩,⟨804756,122,164,277,550⟩,
    ⟨800661,122,164,315,514⟩,⟨1151044,122,172,307,526⟩,⟨603327,123,143,258,535⟩,⟨603327,123,149,282,535⟩,
    ⟨351794,123,154,295,574⟩,⟨97289,123,154,313,566⟩,⟨584865,123,157,271,522⟩,⟨189158,123,158,262,521⟩,
    ⟨267694,123,163,269,527⟩,⟨554912,123,163,274,535⟩,⟨351794,123,164,295,538⟩,⟨251629,123,164,314,515⟩,
    ⟨356577,123,167,259,534⟩,⟨946456,123,172,271,574⟩,⟨946456,123,180,291,522⟩,⟨1116146,125,134,281,515⟩,
    ⟨189158,125,138,261,558⟩,⟨804756,125,152,295,566⟩,⟨42129,125,153,282,571⟩,⟨804756,125,164,283,570⟩,
    ⟨948414,125,165,273,555⟩,⟨566700,125,165,299,546⟩,⟨800661,125,170,289,563⟩,⟨225270,125,172,265,531⟩,
    ⟨566700,125,184,281,566⟩,⟨985969,127,134,285,574⟩,⟨697136,127,135,291,526⟩,⟨838702,127,138,267,557⟩,
    ⟨189158,127,147,294,557⟩,⟨483850,127,147,295,542⟩,⟨483850,127,155,278,519⟩,⟨697136,127,157,278,531⟩,
    ⟨554912,127,163,263,525⟩,⟨985969,127,167,274,513⟩,⟨97289,127,167,290,553⟩,⟨50719,127,174,269,539⟩]
  planes := [⟨1666667,4,16⟩,⟨4166667,4,256⟩,⟨1666667,4,272⟩,⟨1666667,8,32⟩,⟨4166667,8,512⟩,
    ⟨1666667,8,544⟩,⟨1666667,12,48⟩,⟨4166667,12,768⟩,⟨1666667,12,816⟩,⟨4166667,16,256⟩,
    ⟨1666667,16,260⟩,⟨4166667,20,256⟩,⟨1666667,20,260⟩,⟨4166667,32,512⟩,⟨1666667,32,520⟩,
    ⟨4166667,40,512⟩,⟨1666667,40,520⟩,⟨4166667,48,768⟩,⟨1666667,48,780⟩,⟨4166667,60,768⟩,
    ⟨1666667,60,780⟩]
  cap := 10000004
  floor := 22500000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tested10 : tableCheck pencil10 grid10 hi10 lo10 weights10 = true := by
  decide +kernel
end

-- PriceType11
/-! Type 11. The kernel checks 400 four-spaces and 16 planes. -/
section
def weights11 : Weights where
  blocks := [⟨847060,84,189,268,558⟩,⟨847060,596,181,268,526⟩,⟨847060,914,315,525,334⟩,⟨847060,402,819,525,358⟩,
    ⟨847060,946,275,517,878⟩,⟨847060,1020,277,900,230⟩,⟨847060,434,795,517,838⟩,⟨847060,508,285,900,710⟩,
    ⟨847060,980,821,396,718⟩,⟨847060,754,603,645,902⟩,⟨847060,468,829,396,238⟩,⟨847060,242,83,645,430⟩,
    ⟨847060,210,115,653,934⟩,⟨847060,722,635,653,398⟩,⟨847060,636,157,772,518⟩,⟨847060,124,149,772,550⟩,
    ⟨336269,70,161,315,537⟩,⟨336269,614,169,275,529⟩,⟨336269,814,737,277,598⟩,⟨336269,262,233,821,94⟩,
    ⟨336269,782,233,285,118⟩,⟨336269,142,673,603,313⟩,⟨336269,294,737,829,638⟩,⟨336269,174,681,115,305⟩,
    ⟨336269,166,681,83,785⟩,⟨336269,998,225,189,446⟩,⟨336269,134,673,635,793⟩,⟨336269,974,745,157,950⟩,
    ⟨336269,454,745,181,414⟩,⟨336269,494,225,149,918⟩,⟨336269,622,169,819,561⟩,⟨336269,78,161,795,569⟩,
    ⟨1372627,120,150,282,567⟩,⟨1372627,632,182,314,543⟩,⟨1372627,119,505,884,280⟩,⟨1372627,631,465,860,824⟩,
    ⟨1372627,607,1009,372,280⟩,⟨1372627,344,894,122,991⟩,⟨1372627,95,985,348,824⟩,⟨1372627,856,350,602,503⟩,
    ⟨1372627,376,886,634,991⟩,⟨1372627,415,729,220,56⟩,⟨1372627,888,342,90,503⟩,⟨1372627,927,241,756,24⟩,
    ⟨1372627,439,209,732,56⟩,⟨1372627,951,761,244,24⟩,⟨1372627,600,158,794,567⟩,⟨1372627,88,190,826,543⟩,
    ⟨1297653,102,185,267,565⟩,⟨1297653,582,177,291,573⟩,⟨1297653,774,254,298,435⟩,⟨1297653,302,758,778,955⟩,
    ⟨1297653,806,734,266,411⟩,⟨1297653,686,409,843,925⟩,⟨1297653,270,214,810,915⟩,⟨1297653,654,401,355,917⟩,
    ⟨1297653,646,945,867,445⟩,⟨1297653,462,278,362,723⟩,⟨1297653,678,953,331,437⟩,⟨1297653,486,798,330,219⟩,
    ⟨1297653,1006,310,842,251⟩,⟨1297653,966,830,874,755⟩,⟨1297653,590,145,803,533⟩,⟨1297653,110,153,779,541⟩,
    ⟨289211,116,154,277,712⟩,⟨289211,628,186,285,200⟩,⟨289211,954,564,603,712⟩,⟨289211,442,540,83,200⟩,
    ⟨289211,922,564,115,200⟩,⟨289211,476,1018,189,712⟩,⟨289211,410,540,635,712⟩,⟨289211,988,474,181,200⟩,
    ⟨289211,500,1018,157,200⟩,⟨289211,218,924,315,712⟩,⟨289211,1012,474,149,712⟩,⟨289211,730,436,819,200⟩,
    ⟨289211,762,924,275,200⟩,⟨289211,250,436,795,712⟩,⟨289211,604,154,821,200⟩,⟨289211,92,186,829,712⟩,
    ⟨1551,120,181,267,532⟩,⟨1551,632,189,291,532⟩,⟨1551,119,819,298,978⟩,⟨1551,631,315,778,978⟩,
    ⟨1551,607,795,266,498⟩,⟨1551,344,285,843,444⟩,⟨1551,95,275,810,498⟩,⟨1551,856,277,355,444⟩,
    ⟨1551,376,829,867,916⟩,⟨1551,415,83,362,690⟩,⟨1551,888,821,331,916⟩,⟨1551,927,603,330,690⟩,
    ⟨1551,439,635,842,658⟩,⟨1551,951,115,874,658⟩,⟨1551,600,149,803,572⟩,⟨1551,88,157,779,572⟩,
    ⟨1007791,85,179,318,522⟩,⟨1007791,605,155,286,554⟩,⟨1007791,475,605,665,163⟩,⟨1007791,467,125,689,139⟩,
    ⟨1007791,1011,85,657,139⟩,⟨1007791,1021,467,726,586⟩,⟨1007791,1019,629,697,163⟩,⟨1007791,501,1019,246,106⟩,
    ⟨1007791,989,475,222,106⟩,⟨1007791,187,501,441,739⟩,⟨1007791,469,1011,766,586⟩,⟨1007791,179,469,913,203⟩,
    ⟨1007791,147,1021,433,203⟩,⟨1007791,155,989,921,739⟩,⟨1007791,629,187,822,554⟩,⟨1007791,125,147,790,522⟩,
    ⟨1595613,101,157,297,555⟩,⟨1595613,621,149,289,515⟩,⟨1595613,484,275,425,706⟩,⟨1595613,492,795,929,226⟩,
    ⟨1595613,996,315,417,226⟩,⟨1595613,749,821,297,107⟩,⟨1595613,1004,819,937,706⟩,⟨1595613,229,829,289,579⟩,
    ⟨1595613,237,277,801,579⟩,⟨1595613,364,115,425,642⟩,⟨1595613,741,285,809,107⟩,⟨1595613,356,635,929,674⟩,
    ⟨1595613,876,603,417,674⟩,⟨1595613,868,83,937,642⟩,⟨1595613,613,189,801,515⟩,⟨1595613,109,181,809,555⟩,
    ⟨1303258,91,189,314,549⟩,⟨1303258,627,181,282,557⟩,⟨1303258,701,315,860,420⟩,⟨1303258,669,819,884,940⟩,
    ⟨1303258,693,275,348,420⟩,⟨1303258,827,277,602,173⟩,⟨1303258,661,795,372,940⟩,⟨1303258,787,285,122,165⟩,
    ⟨1303258,307,821,90,173⟩,⟨1303258,789,603,756,300⟩,⟨1303258,283,829,634,165⟩,⟨1303258,309,83,220,804⟩,
    ⟨1303258,797,115,244,300⟩,⟨1303258,317,635,732,804⟩,⟨1303258,595,157,826,549⟩,⟨1303258,123,149,794,557⟩,
    ⟨1514030,122,157,300,584⟩,⟨1514030,602,149,300,72⟩,⟨1514030,220,275,549,584⟩,⟨1514030,756,795,549,72⟩,
    ⟨1514030,732,315,557,72⟩,⟨1514030,282,821,420,584⟩,⟨1514030,244,819,557,584⟩,⟨1514030,314,829,420,72⟩,
    ⟨1514030,794,277,940,72⟩,⟨1514030,884,115,173,584⟩,⟨1514030,826,285,940,584⟩,⟨1514030,860,635,173,72⟩,
    ⟨1514030,372,603,165,72⟩,⟨1514030,348,83,165,584⟩,⟨1514030,634,189,804,72⟩,⟨1514030,90,181,804,584⟩,
    ⟨289211,107,297,525,200⟩,⟨289211,579,289,517,712⟩,⟨289211,642,425,900,200⟩,⟨289211,674,929,396,712⟩,
    ⟨289211,674,417,900,712⟩,⟨289211,555,297,645,200⟩,⟨289211,642,937,396,200⟩,⟨289211,515,289,653,712⟩,
    ⟨289211,515,801,645,712⟩,⟨289211,706,425,268,200⟩,⟨289211,555,809,653,200⟩,⟨289211,226,929,772,712⟩,
    ⟨289211,226,417,268,712⟩,⟨289211,706,937,772,200⟩,⟨289211,579,801,525,712⟩,⟨289211,107,809,517,200⟩,
    ⟨277722,100,147,565,424⟩,⟨277722,612,187,573,424⟩,⟨277722,941,629,435,864⟩,⟨277722,429,85,955,864⟩,
    ⟨277722,933,125,411,352⟩,⟨277722,748,1011,925,424⟩,⟨277722,421,605,915,352⟩,⟨277722,236,475,917,424⟩,
    ⟨277722,228,1019,445,936⟩,⟨277722,805,989,723,864⟩,⟨277722,740,467,437,936⟩,⟨277722,293,1021,219,864⟩,
    ⟨277722,813,469,251,352⟩,⟨277722,301,501,755,352⟩,⟨277722,620,155,533,936⟩,⟨277722,108,179,541,936⟩,
    ⟨812877,108,139,262,532⟩,⟨812877,620,163,294,532⟩,⟨812877,421,106,174,978⟩,⟨812877,933,586,134,978⟩,
    ⟨812877,429,586,142,498⟩,⟨812877,740,203,974,444⟩,⟨812877,941,106,166,498⟩,⟨812877,228,739,494,444⟩,
    ⟨812877,236,739,998,916⟩,⟨812877,301,554,614,690⟩,⟨812877,748,203,454,916⟩,⟨812877,813,522,78,690⟩,
    ⟨812877,293,522,70,658⟩,⟨812877,805,554,622,658⟩,⟨812877,612,163,814,572⟩,⟨812877,100,139,782,572⟩,
    ⟨1503490,82,167,287,537⟩,⟨1503490,626,143,311,529⟩,⟨1503490,764,911,248,598⟩,⟨1503490,212,431,728,94⟩,
    ⟨1503490,252,935,760,118⟩,⟨1503490,818,623,247,313⟩,⟨1503490,724,391,216,638⟩,⟨1503490,786,71,735,305⟩,
    ⟨1503490,306,79,759,785⟩,⟨1503490,852,327,472,446⟩,⟨1503490,274,615,223,793⟩,⟨1503490,892,359,504,950⟩,
    ⟨1503490,340,879,984,414⟩,⟨1503490,380,847,1016,918⟩,⟨1503490,594,135,799,561⟩,⟨1503490,114,175,823,569⟩,
    ⟨161838,95,189,563,360⟩,⟨161838,631,181,539,872⟩,⟨161838,888,315,221,416⟩,⟨161838,856,819,765,928⟩,
    ⟨161838,376,275,725,416⟩,⟨161838,951,277,851,360⟩,⟨161838,344,795,245,928⟩,⟨161838,927,285,379,872⟩,
    ⟨161838,439,821,859,360⟩,⟨161838,88,603,885,416⟩,⟨161838,415,829,371,872⟩,⟨161838,632,83,853,928⟩,
    ⟨161838,600,115,381,416⟩,⟨161838,120,635,349,928⟩,⟨161838,607,157,571,360⟩,⟨161838,119,149,531,872⟩,
    ⟨408591,197,330,540,33⟩,⟨408591,717,874,540,41⟩,⟨408591,332,291,474,609⟩,⟨408591,324,779,474,105⟩,
    ⟨408591,844,267,1018,105⟩,⟨408591,77,778,436,545⟩,⟨408591,836,803,1018,609⟩,⟨408591,581,810,436,553⟩,
    ⟨408591,589,298,924,553⟩,⟨408591,964,355,186,97⟩,⟨408591,69,266,924,545⟩,⟨408591,972,331,186,617⟩,
    ⟨408591,452,843,154,617⟩,⟨408591,460,867,154,97⟩,⟨408591,709,362,564,41⟩,⟨408591,205,842,564,33⟩,
    ⟨548991,82,187,284,566⟩,⟨548991,626,147,284,534⟩,⟨548991,764,85,538,849⟩,⟨548991,212,629,538,889⟩,
    ⟨548991,252,605,570,345⟩,⟨548991,818,475,180,990⟩,⟨548991,724,125,570,369⟩,⟨548991,786,1011,180,510⟩,
    ⟨548991,306,467,156,982⟩,⟨548991,852,1021,378,625⟩,⟨548991,274,1019,156,502⟩,⟨548991,892,989,378,89⟩,
    ⟨548991,340,501,858,121⟩,⟨548991,380,469,858,593⟩,⟨548991,594,179,820,574⟩,⟨548991,114,155,820,542⟩,
    ⟨717283,124,152,262,800⟩,⟨717283,636,152,294,800⟩,⟨717283,434,671,174,1000⟩,⟨717283,946,671,134,1000⟩,
    ⟨717283,402,695,142,488⟩,⟨717283,468,952,974,800⟩,⟨717283,914,695,166,488⟩,⟨717283,980,952,494,800⟩,
    ⟨717283,508,408,998,288⟩,⟨717283,722,375,614,1000⟩,⟨717283,1020,408,454,288⟩,⟨717283,210,375,78,1000⟩,
    ⟨717283,242,863,70,488⟩,⟨717283,754,863,622,488⟩,⟨717283,596,184,814,288⟩,⟨717283,84,184,782,288⟩,
    ⟨446474,69,177,283,562⟩,⟨446474,589,185,307,530⟩,⟨446474,460,758,317,660⟩,⟨446474,452,254,797,700⟩,
    ⟨446474,972,214,309,660⟩,⟨446474,205,401,123,850⟩,⟨446474,964,734,789,700⟩,⟨446474,709,409,595,370⟩,
    ⟨446474,717,953,627,850⟩,⟨446474,836,798,661,316⟩,⟨446474,197,945,91,370⟩,⟨446474,844,278,693,788⟩,
    ⟨446474,324,830,669,316⟩,⟨446474,332,310,701,788⟩,⟨446474,581,153,787,562⟩,⟨446474,77,145,827,530⟩,
    ⟨1893502,116,184,314,549⟩,⟨1893502,628,184,282,557⟩,⟨1893502,954,695,860,420⟩,⟨1893502,442,695,884,940⟩,
    ⟨1893502,922,671,348,420⟩,⟨1893502,476,408,602,173⟩,⟨1893502,410,671,372,940⟩,⟨1893502,988,408,122,165⟩,
    ⟨1893502,500,952,90,173⟩,⟨1893502,218,863,756,300⟩,⟨1893502,1012,952,634,165⟩,⟨1893502,730,863,220,804⟩,
    ⟨1893502,762,375,244,300⟩,⟨1893502,250,375,732,804⟩,⟨1893502,604,152,826,549⟩,⟨1893502,92,152,794,557⟩,
    ⟨446474,85,190,295,518⟩,⟨446474,605,158,271,550⟩,⟨446474,475,985,719,878⟩,⟨446474,467,1009,239,838⟩,
    ⟨446474,1011,465,231,334⟩,⟨446474,1021,342,495,718⟩,⟨446474,1019,505,711,358⟩,⟨446474,501,886,967,238⟩,
    ⟨446474,989,350,463,230⟩,⟨446474,187,761,519,934⟩,⟨446474,469,894,999,710⟩,⟨446474,179,209,551,398⟩,
    ⟨446474,147,241,559,902⟩,⟨446474,155,729,527,430⟩,⟨446474,629,182,775,558⟩,⟨446474,125,150,815,526⟩,
    ⟨429528,101,145,271,550⟩,⟨429528,621,153,295,518⟩,⟨429528,484,734,239,838⟩,⟨429528,492,214,719,878⟩,
    ⟨429528,996,254,711,358⟩,⟨429528,749,945,967,238⟩,⟨429528,1004,758,231,334⟩,⟨429528,229,953,495,718⟩,
    ⟨429528,237,409,999,710⟩,⟨429528,364,310,551,398⟩,⟨429528,741,401,463,230⟩,⟨429528,356,830,519,934⟩,
    ⟨429528,876,278,527,430⟩,⟨429528,868,798,559,902⟩,⟨429528,613,185,815,526⟩,⟨429528,109,177,775,558⟩,
    ⟨295932,114,185,286,1000⟩,⟨295932,594,177,318,488⟩,⟨295932,724,254,689,800⟩,⟨295932,252,758,665,288⟩,
    ⟨295932,212,734,697,800⟩,⟨295932,274,409,246,1000⟩,⟨295932,764,214,657,288⟩,⟨295932,306,401,726,488⟩,
    ⟨295932,786,945,766,1000⟩,⟨295932,380,278,913,800⟩,⟨295932,818,953,222,488⟩,⟨295932,340,798,441,288⟩,
    ⟨295932,892,310,921,800⟩,⟨295932,852,830,433,288⟩,⟨295932,626,145,790,1000⟩,⟨295932,82,153,822,488⟩,
    ⟨295932,114,139,277,800⟩,⟨295932,594,163,285,800⟩,⟨295932,724,106,603,1000⟩,⟨295932,252,586,83,1000⟩,
    ⟨295932,212,586,115,488⟩,⟨295932,274,203,189,800⟩,⟨295932,764,106,635,488⟩,⟨295932,306,739,181,800⟩,
    ⟨295932,786,739,157,288⟩,⟨295932,380,554,315,1000⟩,⟨295932,818,203,149,288⟩,⟨295932,340,522,819,1000⟩,
    ⟨295932,892,522,275,488⟩,⟨295932,852,554,795,488⟩,⟨295932,626,163,821,288⟩,⟨295932,82,139,829,288⟩,
    ⟨277722,94,277,563,224⟩,⟨277722,638,285,539,736⟩,⟨277722,305,603,221,744⟩,⟨277722,793,83,765,232⟩,
    ⟨277722,313,115,725,232⟩,⟨277722,950,189,851,736⟩,⟨277722,785,635,245,744⟩,⟨277722,918,181,379,224⟩,
    ⟨277722,446,157,859,224⟩,⟨277722,529,315,885,232⟩,⟨277722,414,149,371,736⟩,⟨277722,569,819,853,744⟩,
    ⟨277722,537,275,381,744⟩,⟨277722,561,795,349,232⟩,⟨277722,598,821,571,736⟩,⟨277722,118,829,531,224⟩]
  planes := [⟨3313599,1,8⟩,⟨2796291,1,64⟩,⟨2796291,9,576⟩,⟨3204339,16,32⟩,⟨2350106,16,256⟩,
    ⟨3204339,23,40⟩,⟨2350106,23,448⟩,⟨2350106,48,768⟩,⟨2350106,63,960⟩,⟨3313599,65,520⟩,
    ⟨123876,192,320⟩,⟨123876,192,832⟩,⟨3204339,272,544⟩,⟨123876,320,704⟩,⟨123876,384,704⟩,
    ⟨3204339,471,552⟩]
  cap := 10000002
  floor := 17342650

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tested11 : tableCheck pencil11 grid11 hi11 lo11 weights11 = true := by
  decide +kernel
end

-- PriceType12
/-! Type 12. The kernel checks 138 four-spaces and 8 planes. -/
section
def weights12 : Weights where
  blocks := [⟨6383820,72,163,266,572⟩,⟨917188,72,190,266,535⟩,⟨4683698,73,179,270,540⟩,⟨43883,73,189,270,539⟩,
    ⟨2433090,74,165,258,561⟩,⟨2624261,74,182,258,541⟩,⟨3418057,74,190,258,535⟩,⟨2817171,75,163,262,572⟩,
    ⟨1550660,75,169,262,574⟩,⟨5316302,76,161,271,564⟩,⟨1162669,76,168,271,570⟩,⟨1550660,76,174,271,567⟩,
    ⟨1413799,76,181,271,529⟩,⟨556569,76,184,271,538⟩,⟨1086635,77,184,267,538⟩,⟨4761905,77,186,267,530⟩,
    ⟨1664060,78,150,298,529⟩,⟨756430,78,168,263,570⟩,⟨2656847,78,181,263,529⟩,⟨1759211,78,187,278,569⟩,
    ⟨1759211,79,169,277,555⟩,⟨2067692,79,170,259,562⟩,⟨4910063,79,180,259,533⟩,⟨1086635,79,184,259,538⟩,
    ⟨176399,79,186,259,530⟩,⟨725582,84,153,293,558⟩,⟨1664060,84,155,298,535⟩,⟨2624261,84,158,293,551⟩,
    ⟨2744612,84,187,293,534⟩,⟨2241484,84,190,293,535⟩,⟨2433090,85,159,289,547⟩,⟨2744612,85,169,289,574⟩,
    ⟨3063087,85,186,289,530⟩,⟨1759211,85,190,307,514⟩,⟨2067692,86,152,301,554⟩,⟨1548488,86,153,301,558⟩,
    ⟨6383820,86,167,301,569⟩,⟨1664060,87,143,293,550⟩,⟨556569,87,154,297,546⟩,⟨1664060,87,155,305,527⟩,
    ⟨799009,87,166,297,573⟩,⟨5316302,87,179,297,540⟩,⟨1664060,88,159,309,526⟩,⟨1664060,88,181,273,526⟩,
    ⟨1664060,88,190,297,515⟩,⟨5035627,89,141,302,523⟩,⟨4910063,90,151,290,553⟩,⟨4920490,91,142,294,519⟩,
    ⟨1512426,91,169,294,574⟩,⟨799009,91,177,294,532⟩,⟨43883,92,135,303,521⟩,⟨3418057,92,150,303,557⟩,
    ⟨1086635,92,154,303,546⟩,⟨211157,92,167,303,569⟩,⟨556569,92,184,303,538⟩,⟨4683698,92,189,303,539⟩,
    ⟨3240789,93,136,299,522⟩,⟨917188,93,180,299,533⟩,⟨3240789,94,138,295,514⟩,⟨917188,94,150,295,557⟩,
    ⟨1759211,95,138,312,561⟩,⟨2067692,95,170,291,562⟩,⟨2221933,95,173,291,571⟩,⟨2817171,95,174,291,567⟩,
    ⟨1550660,98,134,312,525⟩,⟨1759211,98,136,259,574⟩,⟨1759211,98,165,286,557⟩,⟨1550660,98,187,312,534⟩,
    ⟨2817171,99,134,316,525⟩,⟨799009,99,142,316,519⟩,⟨6383820,99,157,316,555⟩,⟨1664060,100,137,278,565⟩,
    ⟨1548488,100,156,309,559⟩,⟨1664060,101,140,283,561⟩,⟨2241484,101,140,305,527⟩,⟨2624261,101,156,305,559⟩,
    ⟨725582,101,159,305,547⟩,⟨2744612,101,185,305,542⟩,⟨2067692,102,152,317,554⟩,⟨79510,102,168,317,570⟩,
    ⟨1162669,103,186,313,530⟩,⟨2433090,103,187,313,534⟩,⟨2817171,104,177,314,532⟩,⟨1413799,104,182,314,541⟩,
    ⟨2656847,105,143,318,515⟩,⟨2221933,105,155,318,550⟩,⟨4910063,105,156,318,559⟩,⟨211157,105,157,318,555⟩,
    ⟨1759211,106,136,263,534⟩,⟨2241484,106,150,306,557⟩,⟨799009,106,163,306,572⟩,⟨2656847,106,173,306,571⟩,
    ⟨1413799,107,143,310,515⟩,⟨2624261,107,180,310,533⟩,⟨1086635,110,154,311,546⟩,⟨4761905,110,168,311,570⟩,
    ⟨3240789,111,136,307,522⟩,⟨1759211,111,138,283,547⟩,⟨4920490,111,166,307,573⟩,⟨79510,111,186,307,530⟩,
    ⟨2221933,114,137,280,526⟩,⟨2221933,114,151,280,553⟩,⟨1512426,114,166,280,573⟩,⟨1512426,114,187,280,534⟩,
    ⟨4683698,115,135,284,521⟩,⟨5316302,115,139,284,518⟩,⟨1759211,116,157,312,522⟩,⟨3063087,116,168,277,570⟩,
    ⟨2433090,116,169,277,574⟩,⟨2744612,116,171,277,566⟩,⟨1664060,117,137,263,557⟩,⟨1548488,117,139,273,518⟩,
    ⟨1413799,118,158,285,551⟩,⟨3418057,118,159,285,547⟩,⟨176399,118,168,285,570⟩,⟨725582,119,139,281,518⟩,
    ⟨556569,119,154,281,546⟩,⟨4910063,119,173,281,571⟩,⟨5316302,120,153,282,558⟩,⟨1548488,120,180,282,533⟩,
    ⟨1759211,121,150,291,514⟩,⟨211157,121,173,286,571⟩,⟨6383820,121,177,286,532⟩,⟨4683698,122,161,274,564⟩,
    ⟨725582,122,165,274,561⟩,⟨917188,123,156,278,559⟩,⟨2241484,123,164,278,565⟩,⟨1664060,123,164,298,547⟩,
    ⟨3418057,123,165,278,561⟩,⟨1759211,123,167,306,522⟩,⟨3240789,124,138,287,514⟩,⟨1512426,124,142,287,519⟩,
    ⟨211157,124,151,287,553⟩,⟨5035627,124,183,287,537⟩,⟨2656847,125,151,283,553⟩,⟨1759211,125,159,289,535⟩,
    ⟨1664060,125,165,297,550⟩,⟨756430,125,186,283,530⟩]
  planes := [⟨4166667,1,4⟩,⟨4166667,16,32⟩,⟨4166667,19,44⟩,⟨4166667,65,260⟩,⟨4166667,144,544⟩,
    ⟨4166667,211,812⟩,⟨4166667,384,704⟩,⟨4166667,448,576⟩]
  cap := 10000000
  floor := 16666665

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tested12 : tableCheck pencil12 grid12 hi12 lo12 weights12 = true := by
  decide +kernel
end

-- PriceType13
/-! Type 13. The kernel checks 492 four-spaces and 21 planes. -/
section
def weights13 : Weights where
  blocks := [⟨183831,20,170,322,589⟩,⟨620407,20,170,327,523⟩,⟨298616,20,172,358,515⟩,⟨1436830,20,197,270,546⟩,
    ⟨1250000,20,206,300,551⟩,⟨183831,21,169,321,587⟩,⟨1436830,21,169,365,554⟩,⟨57164,21,172,353,522⟩,
    ⟨57164,21,172,365,578⟩,⟨620407,21,173,329,579⟩,⟨183831,21,174,326,527⟩,⟨645939,21,195,271,612⟩,
    ⟨260114,21,196,267,551⟩,⟨736212,21,196,301,554⟩,⟨173720,21,201,353,554⟩,⟨173720,21,202,354,609⟩,
    ⟨260114,21,207,267,556⟩,⟨106527,21,228,266,547⟩,⟨1806620,21,237,299,623⟩,⟨151210,22,139,366,546⟩,
    ⟨183831,22,169,321,578⟩,⟨620407,22,174,321,523⟩,⟨245902,22,193,331,553⟩,⟨625000,22,193,363,553⟩,
    ⟨315369,22,199,270,618⟩,⟨625000,22,199,301,559⟩,⟨151210,22,199,329,618⟩,⟨620407,22,225,270,578⟩,
    ⟨245902,22,231,301,527⟩,⟨1165431,23,138,335,612⟩,⟨536503,23,195,298,556⟩,⟨1436830,23,196,331,621⟩,
    ⟨1436830,23,235,326,617⟩,⟨536503,23,237,300,611⟩,⟨1165431,23,239,356,586⟩,⟨736212,28,135,358,549⟩,
    ⟨1806620,28,173,324,610⟩,⟨625000,28,205,334,549⟩,⟨379098,28,207,366,551⟩,⟨183831,28,230,270,581⟩,
    ⟨379098,28,232,263,545⟩,⟨625000,28,232,301,619⟩,⟨334640,29,135,361,555⟩,⟨298616,29,161,355,580⟩,
    ⟨1806620,29,165,324,618⟩,⟨257055,29,165,331,612⟩,⟨72621,29,174,359,514⟩,⟨260114,29,195,263,556⟩,
    ⟨334640,29,195,266,623⟩,⟨260114,29,196,263,555⟩,⟨1436830,29,199,258,556⟩,⟨645939,29,199,367,612⟩,
    ⟨257055,29,204,259,617⟩,⟨854795,29,228,322,615⟩,⟨72621,29,230,361,586⟩,⟨245902,29,232,362,579⟩,
    ⟨315369,30,138,326,617⟩,⟨151210,30,138,332,611⟩,⟨183831,30,161,329,515⟩,⟨620407,30,161,332,519⟩,
    ⟨620407,30,165,326,519⟩,⟨151210,30,173,358,559⟩,⟨625000,30,232,266,549⟩,⟨245902,30,232,298,523⟩,
    ⟨625000,30,232,330,619⟩,⟨245902,30,232,362,549⟩,⟨151210,31,138,332,619⟩,⟨257055,31,139,353,550⟩,
    ⟨315369,31,167,353,619⟩,⟨72621,31,172,353,522⟩,⟨57164,31,174,359,514⟩,⟨334640,31,193,299,621⟩,
    ⟨1806620,31,193,365,554⟩,⟨854795,31,228,359,553⟩,⟨1165431,31,229,363,578⟩,⟨257055,31,231,290,612⟩,
    ⟨379098,31,232,358,579⟩,⟨620407,31,233,322,526⟩,⟨1250000,38,201,266,596⟩,⟨245902,38,206,267,593⟩,
    ⟨245902,38,206,285,519⟩,⟨298616,38,211,284,580⟩,⟨536503,38,215,280,530⟩,⟨43449,38,220,343,581⟩,
    ⟨334640,39,139,330,533⟩,⟨736212,39,196,345,518⟩,⟨298616,39,202,280,580⟩,⟨1806620,39,202,324,604⟩,
    ⟨1806620,39,223,324,541⟩,⟨536503,44,139,326,607⟩,⟨260114,44,139,337,542⟩,⟨260114,44,139,346,533⟩,
    ⟨1436830,44,154,322,533⟩,⟨260114,44,154,323,541⟩,⟨260114,44,157,323,538⟩,⟨536503,44,193,323,597⟩,
    ⟨736212,44,197,346,526⟩,⟨260114,44,199,342,597⟩,⟨736212,44,202,276,535⟩,⟨1250000,44,207,262,593⟩,
    ⟨260114,44,214,327,597⟩,⟨260114,44,221,271,534⟩,⟨260114,44,221,331,594⟩,⟨1250000,44,223,285,538⟩,
    ⟨1436830,44,223,327,542⟩,⟨245902,45,197,263,606⟩,⟨625000,45,197,330,606⟩,⟨379098,45,197,340,519⟩,
    ⟨245902,45,198,274,515⟩,⟨1165431,45,199,281,530⟩,⟨736212,45,211,279,540⟩,⟨854795,45,214,270,543⟩,
    ⟨625000,45,217,274,540⟩,⟨220584,45,218,287,526⟩,⟨536503,45,220,322,602⟩,⟨220584,45,222,283,514⟩,
    ⟨106527,45,222,337,535⟩,⟨173720,46,148,327,597⟩,⟨257055,46,197,330,594⟩,⟨430341,46,212,279,581⟩,
    ⟨625000,47,155,338,604⟩,⟨260114,47,196,342,597⟩,⟨1436830,47,202,343,596⟩,⟨645939,47,204,281,594⟩,
    ⟨1165431,47,204,342,526⟩,⟨260114,47,214,259,530⟩,⟨151210,47,220,338,581⟩,⟨315369,47,220,338,587⟩,
    ⟨854795,47,222,258,533⟩,⟨456442,52,156,339,597⟩,⟨151210,52,195,332,598⟩,⟨43449,52,195,346,581⟩,
    ⟨220584,52,197,281,514⟩,⟨173720,52,197,345,534⟩,⟨430341,52,202,342,589⟩,⟨315369,52,204,323,601⟩,
    ⟨536503,52,205,280,594⟩,⟨257055,52,211,334,543⟩,⟨220584,52,215,267,586⟩,⟨456442,52,217,267,581⟩,
    ⟨43449,53,138,329,542⟩,⟨1250000,53,143,348,587⟩,⟨43449,53,156,339,530⟩,⟨260114,53,196,271,534⟩,
    ⟨260114,53,196,331,594⟩,⟨649503,53,204,323,593⟩,⟨1165431,53,211,280,543⟩,⟨430341,53,220,321,542⟩,
    ⟨379098,53,221,267,543⟩,⟨379098,53,221,339,540⟩,⟨257055,60,134,344,543⟩,⟨151210,60,143,343,589⟩,
    ⟨456442,60,148,321,515⟩,⟨220584,60,155,335,518⟩,⟨173720,60,155,346,597⟩,⟨536503,60,196,270,535⟩,
    ⟨220584,60,197,273,526⟩,⟨456442,60,197,330,593⟩,⟨315369,60,205,343,527⟩,⟨43449,60,207,342,589⟩,
    ⟨430341,60,221,339,538⟩,⟨298616,61,197,331,596⟩,⟨1806620,61,201,271,599⟩,⟨334640,61,214,330,580⟩,
    ⟨736212,61,215,273,542⟩,⟨1806620,61,218,340,543⟩,⟨1806620,62,135,344,540⟩,⟨220584,62,149,323,522⟩,
    ⟨645939,62,157,337,602⟩,⟨1436830,62,157,345,607⟩,⟨260114,62,196,327,597⟩,⟨1250000,62,196,351,515⟩,
    ⟨260114,62,199,259,530⟩,⟨220584,62,209,263,589⟩,⟨106527,62,211,263,588⟩,⟨334640,62,213,262,580⟩,
    ⟨854795,62,217,326,588⟩,⟨106527,62,218,262,535⟩,⟨854795,62,218,322,597⟩,⟨334640,62,223,259,580⟩,
    ⟨173720,63,134,323,594⟩,⟨1806620,63,135,337,533⟩,⟨1250000,63,196,334,594⟩,⟨536503,63,198,258,538⟩,
    ⟨315369,63,202,344,606⟩,⟨334640,63,214,259,580⟩,⟨625000,63,215,262,540⟩,⟨245902,63,215,323,601⟩,
    ⟨72621,63,217,259,580⟩,⟨57164,63,217,327,580⟩,⟨298616,68,135,298,575⟩,⟨298616,68,138,280,555⟩,
    ⟨72621,68,149,271,563⟩,⟨57164,68,149,316,563⟩,⟨298616,68,155,318,546⟩,⟨334640,68,163,266,565⟩,
    ⟨72621,68,163,312,526⟩,⟨334640,68,163,312,570⟩,⟨72621,68,163,313,518⟩,⟨334640,68,165,271,563⟩,
    ⟨57164,68,165,313,518⟩,⟨298616,68,169,299,533⟩,⟨334640,68,173,271,570⟩,⟨57164,68,173,310,526⟩,
    ⟨72621,68,174,271,569⟩,⟨57164,68,174,310,569⟩,⟨122646,68,186,263,529⟩,⟨122646,68,189,263,534⟩,
    ⟨430341,69,138,290,564⟩,⟨379098,69,138,310,551⟩,⟨220584,69,148,313,575⟩,⟨220584,69,156,305,571⟩,
    ⟨430341,69,156,308,559⟩,⟨456442,69,168,263,569⟩,⟨183831,69,175,258,532⟩,⟨43449,69,182,316,551⟩,
    ⟨183831,69,185,276,527⟩,⟨43449,69,187,298,572⟩,⟨620407,69,189,284,518⟩,⟨151210,69,190,291,572⟩,
    ⟨220584,70,149,315,572⟩,⟨1165431,70,165,314,546⟩,⟨220584,70,169,263,571⟩,⟨736212,70,171,279,553⟩,
    ⟨57164,70,172,279,559⟩,⟨72621,70,172,312,559⟩,⟨72621,70,173,305,514⟩,⟨57164,70,175,305,514⟩,
    ⟨183831,70,177,287,515⟩,⟨620407,70,190,279,523⟩,⟨649503,71,139,310,547⟩,⟨456442,71,155,317,563⟩,
    ⟨576218,71,168,285,534⟩,⟨298616,71,172,287,554⟩,⟨183831,71,177,286,522⟩,⟨183831,71,180,283,541⟩,
    ⟨649503,71,182,317,542⟩,⟨1250000,71,188,273,558⟩,⟨315369,71,190,291,572⟩,⟨245902,71,190,308,529⟩,
    ⟨106527,76,149,312,566⟩,⟨854795,76,154,263,575⟩,⟨106527,76,154,319,561⟩,⟨854795,76,155,271,566⟩,
    ⟨106527,76,155,305,562⟩,⟨854795,76,157,308,562⟩,⟨106527,76,161,267,575⟩,⟨854795,76,167,319,569⟩,
    ⟨43449,77,139,282,564⟩,⟨430341,77,142,279,561⟩,⟨220584,77,155,318,569⟩,⟨456442,77,156,270,564⟩,
    ⟨220584,77,174,267,561⟩,⟨620407,77,177,287,519⟩,⟨379098,77,180,319,529⟩,⟨183831,77,185,284,518⟩,
    ⟨183831,77,186,287,540⟩,⟨430341,77,186,305,547⟩,⟨43449,77,186,308,555⟩,⟨151210,77,187,274,554⟩,
    ⟨57164,78,143,279,547⟩,⟨72621,78,143,308,547⟩,⟨220584,78,154,316,549⟩,⟨72621,78,165,312,522⟩,
    ⟨1165431,78,171,319,553⟩,⟨620407,78,175,258,537⟩,⟨736212,78,175,282,556⟩,⟨57164,78,175,306,522⟩,
    ⟨183831,78,187,285,530⟩,⟨220584,78,191,281,572⟩,⟨245902,79,167,316,553⟩,⟨379098,79,167,318,549⟩,
    ⟨620407,79,169,274,529⟩,⟨122646,79,182,267,538⟩,⟨620407,79,185,274,522⟩,⟨620407,79,188,279,529⟩,
    ⟨1436830,84,138,300,563⟩,⟨1250000,84,149,286,562⟩,⟨183831,84,161,285,514⟩,⟨298616,84,172,259,565⟩,
    ⟨620407,84,189,280,514⟩,⟨220584,85,143,306,553⟩,⟨1250000,85,169,312,559⟩,⟨1165431,85,173,315,522⟩,
    ⟨645939,85,175,305,566⟩,⟨736212,85,180,315,535⟩,⟨576218,85,182,281,542⟩,⟨645939,85,182,286,559⟩,
    ⟨1165431,85,186,291,514⟩,⟨220584,85,191,258,545⟩,⟨43449,86,139,287,554⟩,⟨645939,86,149,317,562⟩,
    ⟨122646,86,167,267,530⟩,⟨576218,86,168,282,527⟩,⟨649503,86,168,305,515⟩,⟨649503,86,168,306,555⟩,
    ⟨173720,86,175,263,564⟩,⟨260114,86,175,300,573⟩,⟨260114,86,175,317,556⟩,⟨1436830,86,177,319,547⟩,
    ⟨736212,86,185,299,522⟩,⟨430341,86,191,279,546⟩,⟨1806620,87,154,310,565⟩,⟨334640,87,154,312,566⟩,
    ⟨1165431,87,155,280,573⟩,⟨257055,87,155,314,564⟩,⟨151210,87,161,313,546⟩,⟨315369,87,161,314,546⟩,
    ⟨72621,87,172,314,533⟩,⟨257055,87,173,271,572⟩,⟨57164,87,177,318,541⟩,⟨854795,87,179,316,549⟩,
    ⟨620407,87,189,283,532⟩,⟨379098,87,191,276,573⟩,⟨1806620,92,138,299,563⟩,⟨625000,92,143,274,571⟩,
    ⟨379098,92,173,306,537⟩,⟨183831,92,175,283,526⟩,⟨736212,92,177,319,534⟩,⟨379098,92,180,301,523⟩,
    ⟨625000,92,180,315,545⟩,⟨379098,93,138,276,575⟩,⟨173720,93,142,282,572⟩,⟨536503,93,148,267,556⟩,
    ⟨854795,93,154,258,547⟩,⟨245902,93,155,271,558⟩,⟨315369,93,156,287,569⟩,⟨260114,93,163,300,570⟩,
    ⟨260114,93,163,314,556⟩,⟨122646,93,167,267,537⟩,⟨173720,93,167,316,563⟩,⟨649503,93,168,263,569⟩,
    ⟨456442,93,168,283,564⟩,⟨649503,93,168,313,534⟩,⟨220584,93,170,287,566⟩,⟨122646,93,172,263,542⟩,
    ⟨122646,93,172,286,519⟩,⟨536503,93,184,286,545⟩,⟨106527,93,185,266,559⟩,⟨260114,93,186,291,556⟩,
    ⟨260114,93,186,300,547⟩,⟨220584,93,187,270,559⟩,⟨649503,94,143,285,551⟩,⟨43449,94,148,287,573⟩,
    ⟨260114,94,154,263,555⟩,⟨260114,94,157,263,556⟩,⟨122646,94,167,282,523⟩,⟨649503,94,167,314,527⟩,
    ⟨736212,94,170,281,565⟩,⟨576218,94,171,273,515⟩,⟨173720,94,175,263,563⟩,⟨645939,94,185,273,555⟩,
    ⟨1436830,94,187,291,556⟩,⟨430341,94,191,279,573⟩,⟨1806620,95,138,276,562⟩,⟨736212,95,138,312,556⟩,
    ⟨456442,95,139,310,547⟩,⟨106527,95,154,312,545⟩,⟨536503,95,156,263,558⟩,⟨536503,95,167,301,572⟩,
    ⟨456442,95,168,306,555⟩,⟨298616,95,172,310,558⟩,⟨1806620,95,180,280,566⟩,⟨736212,95,182,300,514⟩,
    ⟨298616,95,184,306,532⟩,⟨106527,95,187,262,549⟩,⟨645939,100,139,291,534⟩,⟨645939,100,139,318,541⟩,
    ⟨645939,100,143,317,538⟩,⟨649503,100,149,267,573⟩,⟨645939,100,154,306,533⟩,⟨257055,100,156,262,563⟩,
    ⟨649503,100,167,285,527⟩,⟨649503,100,168,282,561⟩,⟨649503,100,168,318,559⟩,⟨1165431,100,171,286,518⟩,
    ⟨315369,100,173,258,561⟩,⟨1165431,100,174,316,571⟩,⟨257055,100,184,259,533⟩,⟨315369,100,187,274,515⟩,
    ⟨257055,101,142,280,575⟩,⟨456442,101,148,266,572⟩,⟨1436830,101,155,259,570⟩,⟨173720,101,156,308,542⟩,
    ⟨315369,101,157,267,564⟩,⟨298616,101,163,317,527⟩,⟨334640,101,172,262,562⟩,⟨57164,101,172,308,526⟩,
    ⟨72621,101,172,314,526⟩,⟨1806620,101,175,259,535⟩,⟨173720,101,177,267,530⟩,⟨1250000,101,179,284,530⟩,
    ⟨430341,102,143,283,572⟩,⟨257055,102,165,271,561⟩,⟨173720,102,185,267,538⟩,⟨220584,103,148,283,562⟩,
    ⟨151210,103,156,287,569⟩,⟨1250000,103,161,312,570⟩,⟨649503,103,168,282,515⟩,⟨72621,103,170,312,518⟩,
    ⟨57164,103,170,318,518⟩,⟨645939,103,171,259,570⟩,⟨106527,103,177,301,562⟩,⟨430341,103,182,286,554⟩,
    ⟨220584,103,187,308,549⟩,⟨625000,103,190,276,561⟩,⟨536503,110,139,310,535⟩,⟨43449,110,161,317,538⟩,
    ⟨245902,110,163,316,549⟩,⟨1250000,110,179,281,527⟩,⟨298616,110,187,271,535⟩,⟨245902,110,189,274,571⟩,
    ⟨430341,111,134,316,530⟩,⟨1250000,111,154,312,532⟩,⟨379098,111,155,306,540⟩,⟨43449,111,161,283,573⟩,
    ⟨379098,111,165,315,546⟩,⟨260114,111,177,300,538⟩,⟨649503,111,182,267,542⟩,⟨260114,111,182,300,541⟩,
    ⟨1165431,111,184,273,538⟩,⟨43449,111,187,286,546⟩,⟨173720,116,138,290,541⟩,⟨430341,116,149,317,534⟩,
    ⟨456442,116,167,314,527⟩,⟨220584,116,167,315,561⟩,⟨456442,116,168,262,535⟩,⟨43449,116,169,283,558⟩,
    ⟨220584,116,170,310,553⟩,⟨257055,116,173,319,533⟩,⟨315369,116,184,285,547⟩,⟨536503,116,186,263,555⟩,
    ⟨151210,116,190,283,547⟩,⟨430341,117,148,283,551⟩,⟨625000,117,157,262,553⟩,⟨220584,117,161,316,518⟩,
    ⟨649503,117,168,263,534⟩,⟨220584,117,169,308,575⟩,⟨72621,117,170,259,561⟩,⟨57164,117,170,306,561⟩,
    ⟨645939,117,171,273,530⟩,⟨1250000,117,171,287,556⟩,⟨106527,117,175,315,569⟩,⟨151210,117,191,274,555⟩,
    ⟨220584,118,143,273,564⟩,⟨106527,118,143,316,541⟩,⟨220584,118,156,258,547⟩,⟨1806620,118,163,280,535⟩,
    ⟨854795,118,165,267,570⟩,⟨260114,118,167,300,533⟩,⟨106527,118,167,312,570⟩,⟨334640,118,172,279,533⟩,
    ⟨334640,118,172,312,543⟩,⟨1436830,118,175,300,532⟩,⟨854795,118,179,270,545⟩,⟨260114,118,185,267,556⟩,
    ⟨645939,118,186,313,555⟩,⟨1250000,118,187,313,556⟩,⟨298616,119,139,285,563⟩,⟨1436830,119,161,271,541⟩,
    ⟨220584,119,161,318,522⟩,⟨257055,119,163,280,538⟩,⟨456442,119,168,318,572⟩,⟨106527,119,169,308,571⟩,
    ⟨1165431,119,170,273,549⟩,⟨854795,119,173,259,571⟩,⟨220584,119,174,305,570⟩,⟨736212,119,174,312,541⟩,
    ⟨173720,119,182,286,541⟩,⟨379098,119,189,310,546⟩,⟨245902,119,190,259,545⟩,⟨625000,119,190,291,545⟩,
    ⟨430341,124,139,282,569⟩,⟨220584,124,154,270,545⟩,⟨257055,124,163,266,530⟩,⟨315369,124,165,280,554⟩,
    ⟨151210,124,165,317,554⟩,⟨456442,124,168,258,561⟩,⟨220584,124,171,319,569⟩,⟨173720,124,177,319,550⟩,
    ⟨536503,124,184,267,553⟩,⟨456442,124,191,285,535⟩,⟨43449,124,191,317,534⟩,⟨625000,125,149,266,547⟩,
    ⟨854795,125,163,315,561⟩,⟨260114,125,167,300,542⟩,⟨315369,125,169,263,543⟩,⟨151210,125,169,305,543⟩,
    ⟨645939,125,177,281,542⟩,⟨1165431,125,184,281,551⟩,⟨260114,125,185,267,551⟩,⟨1436830,125,185,284,534⟩]
  planes := [⟨1657514,16,32⟩,⟨3003668,16,64⟩,⟨1657514,16,96⟩,⟨3058585,32,64⟩,⟨1657514,32,80⟩,
    ⟨3003668,48,64⟩,⟨1657514,48,80⟩,⟨1684973,128,256⟩,⟨2976209,128,512⟩,⟨1684973,128,768⟩,
    ⟨1657514,144,288⟩,⟨3003668,144,576⟩,⟨1657514,144,864⟩,⟨3031126,256,512⟩,⟨1684973,256,640⟩,
    ⟨3058585,288,576⟩,⟨1657514,288,720⟩,⟨2976209,384,512⟩,⟨1684973,384,640⟩,⟨3003668,432,576⟩,
    ⟨1657514,432,720⟩]
  cap := 10000002
  floor := 19038454

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tested13 : tableCheck pencil13 grid13 hi13 lo13 weights13 = true := by
  decide +kernel
end

-- PriceType14
/-! Type 14. The kernel checks 258 four-spaces and 13 planes. -/
section
def weights14 : Weights where
  blocks := [⟨636289,20,195,367,558⟩,⟨2238801,20,204,327,553⟩,⟨636289,20,229,329,614⟩,⟨272473,20,232,271,549⟩,
    ⟨800788,21,202,302,615⟩,⟨1434646,21,205,266,609⟩,⟨677688,21,237,321,623⟩,⟨918255,21,238,271,578⟩,
    ⟨1423785,22,169,321,619⟩,⟨1289,22,170,327,553⟩,⟨472450,22,172,357,523⟩,⟨918255,22,175,325,583⟩,
    ⟨1811200,22,202,270,555⟩,⟨817383,22,228,298,611⟩,⟨153734,23,169,333,610⟩,⟨1177262,23,171,358,591⟩,
    ⟨850212,23,172,357,611⟩,⟨2113874,23,193,363,617⟩,⟨407948,23,227,298,613⟩,⟨1811200,24,165,361,519⟩,
    ⟨800788,24,199,329,546⟩,⟨800788,24,207,299,610⟩,⟨1811200,24,237,294,527⟩,⟨315760,25,166,365,611⟩,
    ⟨1434646,25,168,330,527⟩,⟨1010793,25,175,334,611⟩,⟨2238801,25,197,290,557⟩,⟨2238801,25,205,263,613⟩,
    ⟨1010793,25,231,357,547⟩,⟨1434646,25,232,333,519⟩,⟨315760,25,238,262,547⟩,⟨293554,26,134,323,621⟩,
    ⟨1044584,26,135,366,555⟩,⟨293554,26,142,358,549⟩,⟨1044584,26,143,333,619⟩,⟨1044584,26,172,325,590⟩,
    ⟨1044584,26,172,333,546⟩,⟨1572693,26,198,259,621⟩,⟨1572693,26,206,294,549⟩,⟨1044584,26,228,267,582⟩,
    ⟨1044584,26,228,295,610⟩,⟨1659921,27,198,361,622⟩,⟨1659921,27,206,271,550⟩,⟨272473,28,168,362,621⟩,
    ⟨636289,28,173,359,558⟩,⟨636289,28,195,321,614⟩,⟨2238801,28,196,294,617⟩,⟨677688,29,165,358,551⟩,
    ⟨918255,29,166,325,578⟩,⟨1434646,29,197,299,545⟩,⟨800788,29,202,329,559⟩,⟨817383,30,172,329,547⟩,
    ⟨1811200,30,202,365,619⟩,⟨472450,30,228,294,523⟩,⟨918255,30,231,258,591⟩,⟨1423785,30,233,362,555⟩,
    ⟨1289,30,234,294,617⟩,⟨407948,31,163,327,557⟩,⟨2113874,31,193,258,553⟩,⟨850212,31,228,270,547⟩,
    ⟨153734,31,233,359,546⟩,⟨1177262,31,235,361,583⟩,⟨636289,50,139,349,540⟩,⟨677688,50,143,321,536⟩,
    ⟨1246396,50,143,331,595⟩,⟨1155794,50,152,337,543⟩,⟨2222438,50,209,267,590⟩,⟨800788,50,215,330,515⟩,
    ⟨315760,50,216,284,535⟩,⟨1010793,50,216,343,532⟩,⟨627609,50,218,321,605⟩,⟨407948,50,223,325,590⟩,
    ⟨1120277,51,153,338,605⟩,⟨1423785,51,205,337,587⟩,⟨153734,51,215,333,540⟩,⟨472450,51,222,281,604⟩,
    ⟨2113874,52,143,323,541⟩,⟨115106,52,210,270,533⟩,⟨1896491,52,220,271,542⟩,⟨2222438,53,153,321,527⟩,
    ⟨272473,53,153,326,596⟩,⟨1246396,53,193,283,519⟩,⟨29520,53,204,343,536⟩,⟨1423785,53,207,267,600⟩,
    ⟨1010793,56,142,351,586⟩,⟨103775,56,149,342,593⟩,⟨1461079,56,149,345,539⟩,⟨850212,56,157,342,593⟩,
    ⟨718384,56,193,279,597⟩,⟨1289,56,195,262,543⟩,⟨817383,56,198,282,599⟩,⟨315760,56,204,337,586⟩,
    ⟨1120277,56,209,267,542⟩,⟨1461079,56,210,267,541⟩,⟨1155794,56,214,331,522⟩,⟨677688,57,156,330,523⟩,
    ⟨1896491,57,204,287,600⟩,⟨584042,57,212,325,539⟩,⟨455462,57,220,271,535⟩,⟨632367,57,221,259,578⟩,
    ⟨1324009,58,204,322,605⟩,⟨967572,58,205,351,523⟩,⟨967572,58,220,339,536⟩,⟨967572,58,221,281,607⟩,
    ⟨1375764,58,223,267,578⟩,⟨1375764,58,223,280,593⟩,⟨1375764,58,223,334,519⟩,⟨32266,59,138,345,540⟩,
    ⟨29520,59,197,337,583⟩,⟨1811200,59,204,281,515⟩,⟨103775,60,135,334,607⟩,⟨1896491,60,196,338,587⟩,
    ⟨455462,60,196,349,527⟩,⟨1659921,60,199,259,605⟩,⟨918255,60,205,351,533⟩,⟨272473,60,209,283,606⟩,
    ⟨103775,60,214,271,578⟩,⟨850212,60,214,333,578⟩,⟨455462,60,221,271,534⟩,⟨2113874,61,134,335,595⟩,
    ⟨472450,61,212,282,536⟩,⟨115106,61,213,286,540⟩,⟨407948,61,214,329,583⟩,⟨817383,61,215,259,582⟩,
    ⟨1461079,62,148,351,605⟩,⟨2238801,62,197,339,586⟩,⟨632367,62,198,333,593⟩,⟨285088,62,199,266,607⟩,
    ⟨718384,62,207,325,605⟩,⟨29520,62,207,339,523⟩,⟨1169903,62,214,329,579⟩,⟨115106,62,214,335,539⟩,
    ⟨1398103,62,221,343,529⟩,⟨1177262,63,156,344,606⟩,⟨1100012,63,198,259,530⟩,⟨1100012,63,206,259,602⟩,
    ⟨285088,63,215,340,529⟩,⟨1100012,82,148,316,575⟩,⟨1100012,82,156,259,549⟩,⟨627609,83,165,312,562⟩,
    ⟨627609,83,190,266,545⟩,⟨584042,84,134,281,554⟩,⟨584042,84,172,294,561⟩,⟨718384,84,190,273,519⟩,
    ⟨1398103,84,191,305,551⟩,⟨1169903,85,138,290,564⟩,⟨627609,85,156,279,570⟩,⟨1434646,85,172,263,543⟩,
    ⟨32266,85,172,312,534⟩,⟨285088,85,177,286,514⟩,⟨153734,86,172,302,561⟩,⟨1289,87,139,302,564⟩,
    ⟨632367,87,165,316,554⟩,⟨2222438,87,171,317,549⟩,⟨1120277,87,173,310,547⟩,⟨1398103,87,182,303,514⟩,
    ⟨1246396,87,191,262,557⟩,⟨1177262,87,191,274,540⟩,⟨1659921,87,191,316,553⟩,⟨1169903,88,134,314,557⟩,
    ⟨1169903,88,142,287,573⟩,⟨32266,88,148,319,565⟩,⟨32266,88,156,266,549⟩,⟨1155794,89,165,302,570⟩,
    ⟨1155794,89,180,284,547⟩,⟨584042,92,142,303,566⟩,⟨718384,92,170,286,527⟩,⟨1398103,92,171,286,563⟩,
    ⟨584042,92,184,287,557⟩,⟨1169903,93,138,286,545⟩,⟨627609,93,148,312,551⟩,⟨285088,93,172,276,514⟩,
    ⟨1434646,93,185,280,535⟩,⟨32266,93,185,315,542⟩,⟨153734,94,186,279,559⟩,⟨1289,95,139,282,547⟩,
    ⟨1398103,95,161,314,514⟩,⟨1177262,95,168,262,532⟩,⟨1659921,95,168,285,566⟩,⟨1246396,95,168,308,570⟩,
    ⟨632367,95,178,286,565⟩,⟨2222438,95,180,280,562⟩,⟨1120277,95,186,285,572⟩,⟨1246396,114,135,280,545⟩,
    ⟨677688,114,135,299,536⟩,⟨636289,114,139,307,532⟩,⟨1155794,114,152,308,535⟩,⟨2222438,114,163,319,564⟩,
    ⟨407948,114,165,267,564⟩,⟨627609,114,168,276,551⟩,⟨315760,114,170,267,543⟩,⟨1010793,114,170,305,540⟩,
    ⟨800788,114,173,315,515⟩,⟨1120277,115,153,263,550⟩,⟨472450,115,165,318,551⟩,⟨153734,115,172,290,532⟩,
    ⟨1423785,115,182,282,568⟩,⟨103775,116,143,273,547⟩,⟨455462,116,161,281,542⟩,⟨272473,116,165,313,546⟩,
    ⟨850212,116,170,263,566⟩,⟨103775,116,170,305,566⟩,⟨918255,116,177,318,541⟩,⟨1896491,116,184,281,575⟩,
    ⟨455462,116,184,294,519⟩,⟨1659921,116,187,290,545⟩,⟨2113874,117,142,276,550⟩,⟨115106,117,168,258,532⟩,
    ⟨472450,117,169,258,536⟩,⟨817383,117,170,312,571⟩,⟨407948,117,171,262,570⟩,⟨1461079,118,156,258,547⟩,
    ⟨1398103,118,163,312,529⟩,⟨1169903,118,168,266,565⟩,⟨115106,118,168,298,539⟩,⟨718384,118,177,280,547⟩,
    ⟨29520,118,177,302,523⟩,⟨632367,118,184,276,551⟩,⟨285088,118,185,299,545⟩,⟨2238801,118,187,281,572⟩,
    ⟨1177262,119,148,270,545⟩,⟨285088,119,168,314,529⟩,⟨1100012,119,177,302,557⟩,⟨1100012,119,185,273,530⟩,
    ⟨1010793,120,134,285,562⟩,⟨850212,120,149,271,553⟩,⟨103775,120,157,271,553⟩,⟨1461079,120,157,314,539⟩,
    ⟨1155794,120,166,313,522⟩,⟨1120277,120,169,285,534⟩,⟨1461079,120,170,286,533⟩,⟨817383,120,182,317,551⟩,
    ⟨718384,120,185,314,549⟩,⟨1289,120,187,281,535⟩,⟨315760,120,188,283,562⟩,⟨677688,121,148,312,523⟩,
    ⟨584042,121,165,303,539⟩,⟨632367,121,172,312,571⟩,⟨455462,121,173,280,543⟩,⟨1896491,121,189,310,545⟩,
    ⟨1375764,122,173,307,527⟩,⟨1375764,122,173,307,555⟩,⟨1375764,122,173,307,568⟩,⟨967572,122,174,305,536⟩,
    ⟨967572,122,175,308,557⟩,⟨1324009,122,190,279,559⟩,⟨967572,122,191,294,523⟩,⟨32266,123,138,310,532⟩,
    ⟨29520,123,182,286,564⟩,⟨1811200,123,191,282,515⟩,⟨2113874,124,135,298,533⟩,⟨1896491,124,168,273,534⟩,
    ⟨115106,124,174,283,541⟩,⟨272473,125,153,274,545⟩,⟨2222438,125,153,315,519⟩,⟨29520,125,185,314,536⟩,
    ⟨1423785,125,186,302,549⟩,⟨1246396,125,188,276,527⟩]
  planes := [⟨2500000,4,256⟩,⟨2500000,4,288⟩,⟨2500000,8,512⟩,⟨2500000,8,576⟩,⟨2500000,12,768⟩,
    ⟨2500000,12,864⟩,⟨5000000,32,64⟩,⟨2500000,36,72⟩,⟨2500000,36,256⟩,⟨2500000,72,512⟩,
    ⟨2500000,108,768⟩,⟨2500000,260,520⟩,⟨2500000,288,576⟩]
  cap := 10000004
  floor := 14999997

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem tested14 : tableCheck pencil14 grid14 hi14 lo14 weights14 = true := by
  decide +kernel
end

end Audit43.Binary.Eight.Coverage.PriceList
end
