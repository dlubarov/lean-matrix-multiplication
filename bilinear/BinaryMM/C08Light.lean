import BinaryMM.C07TwentyTwo

/-!
# 8. Light tests and parity
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

-- EightSetting
/-! A single rank-one eight and the directions disjoint from a neighbouring test. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

structure Setup (a b c : M →ₗ[F] (I → F)) (u v : V) : Prop where
  exact : Exact a b c
  card : Fintype.card I ≤ 42
  pa : Profile23 a
  pb : Profile23 b
  pc : Profile23 c
  low : MinimumEight c
  row : u ≠ 0
  col : v ≠ 0
  eight : weight b (ruling u v) = 8

abbrev neighbour (b c : M →ₗ[F] (I → F)) (u v : V) := away c (supp b (ruling u v))
abbrev hidden (b c : M →ₗ[F] (I → F)) (u : V) (x : M) :=
  (ruled b u (supp c x)).ker

theorem out_of (b : M →ₗ[F] (I → F)) (u : V) (s : Finset I) :
    ∀ y : (ruled b u s).ker, onSet sᶜ ((b.comp (ruling u)) y.val) := by
  intro y i m
  exact congrFun (LinearMap.mem_ker.mp y.property) ⟨i,by simpa using m⟩

omit [Fintype I] in
theorem flip_profile (p : Profile23 a) : Profile23 (a.comp transpose4) := by
  intro v nv
  rw [flip_row,flip_col]
  exact (p v nv).symm

omit [Fintype I] in
theorem line_bounds (p : Profile23 a) (fit : Fits a H s) (ht : height H ≤ 1) :
    (finrank F H = 3 → 27 ≤ s.card) ∧ (finrank F H = 4 → 29 ≤ s.card) := by
  by_cases pos : 0 < finrank F (rev H)
  · obtain ⟨v,nv,P,d,inc⟩ := row_rep (rev H) ht pos
    have lo := (flip_profile p v nv).1
    have l (x : P) : onSet s (((a.comp transpose4).comp (ruling v)) x.val) :=
      fits_flip fit _ (inc x)
    rw [dim_rev] at d
    exact ⟨fun e => lo.2.1 P (d.trans e) s l,fun e => lo.2.2 P (d.trans e) s l⟩
  rw [dim_rev] at pos
  omega

namespace Setup

variable (f : Setup a b c u v) (m : x ∈ neighbour b c u v)
include f m

theorem kills : rowAction u x = 0 := by
  apply miss_row f.exact f.col
  intro i n
  exact away_iff.mp m i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(binary_scalar _).resolve_left n⟩)

omit f in
theorem contains : v ∈ hidden b c u x := by
  apply LinearMap.mem_ker.mpr
  ext i
  by_contra n
  have z : b (ruling u v) i.val ≠ 0 := n
  have e := away_iff.mp m i.val (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(binary_scalar _).resolve_left z⟩)
  exact one_ne_zero ((Finset.mem_filter.mp i.property).2.symm.trans e)

theorem room :
    let d := finrank F (hidden b c u x)
    1 ≤ d ∧ d ≤ 4 ∧
    (d = 3 → weight c x ≤ 11) ∧ (d = 4 → weight c x ≤ 7) := by
  intro d
  have z := residual_bound (f.pb u f.row).1.1 f.col (contains m) (out_of _ _ _)
  have eq : (ones (b.comp (ruling u)) Finset.univ v).card = 8 := f.eight
  rw [eq,Finset.card_compl] at z
  have card := f.card
  have pos : 0 < finrank F (hidden b c u x) := by
    by_contra! bad
    have n := contains m
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero bad)] at n
    exact f.col n
  refine ⟨pos,(Submodule.finrank_le _).trans vdim.le,?_,?_⟩
  · intro k
    have high : 31 ≤ Fintype.card I - (supp c x).card := z.1 k
    unfold weight
    omega
  intro k
  have high : 35 ≤ Fintype.card I - (supp c x).card := z.2 k
  unfold weight
  omega

end Setup
end

-- HighWord
/-! A rank-three test costs at least fifteen. Tests up to sixteen must miss a second ruling direction. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

namespace Setup
variable (f : Setup a b c u v) (m : x ∈ neighbour b c u v)
include f m

theorem mask_bound :
    4 ≤ charge (b.comp transpose4) (rev (lineOf x)) (supp c x) + finrank F (hidden b c u x) := by
  let K := rev (lineOf x)
  have mu : u ∈ orth K := by
    apply mem_orth.mpr
    rintro _ ⟨y,h,rfl⟩
    rw [see_row]
    rcases on_line h with rfl|rfl
    · exact map_zero _
    · exact f.kills m
  let L := ruled b u (supp c x)
  let g := (readAt (supp c x)).comp ((b.comp transpose4).comp (pack K))
  have sub : L.range ≤ g.range := by
    rintro _ ⟨y,rfl⟩
    let t := fun i => y i • (⟨u,mu⟩ : orth K)
    have eq : transpose4 (pack K t) = ruling u y := by ext; rfl
    refine ⟨t,?_⟩
    change readAt _ (b (transpose4 (pack K t))) = _
    rw [eq]
    rfl
  have d := L.finrank_range_add_finrank_ker
  rw [vdim] at d
  exact d.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono sub) le_rfl)

theorem high (r : rk x = 3) :
    15 ≤ weight c x ∧ (weight c x ≤ 16 → finrank F (hidden b c u x) = 2) := by
  have z := f.room m
  have k := f.mask_bound m
  have g := exact_charge_right f.exact.cycle.cycle (fits c x)
  rw [height_line,r] at g
  have t := test_budget f.exact x
  have wide := behind f.exact (off_fit a (supp c x)) (fits c x)
    (fun _ n y => Finset.mem_compl.mp n y)
  change height (away a (supp c x)) + rk x ≤ 4 at wide
  have lim := line_bounds f.pa (off_fit a (supp c x)) (by omega)
  rw [Finset.card_compl] at lim
  have cap := f.card
  unfold weight at *
  dsimp only at z t
  omega

theorem middle (r : rk x = 2) :
    9 ≤ weight c x ∧ (weight c x ≤ 10 → 2 ≤ finrank F (hidden b c u x)) := by
  have z := f.room m
  have k := f.mask_bound m
  have t := pay_pair f.exact (support c x) (flat (lineOf x))
  change 4 * rk x + _ + _ ≤ (supp c x).card at t
  unfold weight at *
  dsimp only at z
  omega

end Setup
end

-- TwoLong
/-! Two very long words exhaust a set of nineteen coordinates. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

theorem support_sum (m : onSet s (c x)) : weight c x = ∑ i ∈ s, one (c x i) := by
  have e : weight c x = ∑ i, one (c x i) := by
    simp only [one,Finset.sum_boole,Nat.cast_id]; rfl
  rw [e]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ ni
  simp [m i ni,one]

omit [Fintype I] in
theorem on_add (mx : onSet s (c x)) (my : onSet s (c y)) : onSet s (c (x+y)) := by
  intro i m
  rw [map_add,Pi.add_apply,mx i m,my i m,add_zero]

theorem weight_low (low : MinimumEight c) (n : x ≠ 0) : 8 ≤ weight c x :=
  low _ n _ (fun _ no => miss no)

theorem pair_hits (mx : onSet s (c x)) (my : onSet s (c y)) :
    weight c x + weight c y + weight c (x+y) ≤ 2*s.card := by
  have point (a b : F) : one a + one b + one (a+b) ≤ 2 := by
    rcases binary_scalar a with rfl|rfl <;> rcases binary_scalar b with rfl|rfl <;>
      simp [one,show (1:F)+1=0 by decide]
  have b := Finset.sum_le_sum (s:=s) (fun i _ => point (c x i) (c y i))
  rw [support_sum mx,support_sum my,support_sum (on_add mx my)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at b
  simp only [map_add,Pi.add_apply]
  exact b.trans_eq (mul_comm _ _)

theorem triple_hits (mx : onSet s (c x)) (my : onSet s (c y)) (mz : onSet s (c z)) :
    weight c x + weight c y + weight c z +
    weight c (x+y) + weight c (x+z) + weight c (y+z) + weight c (x+y+z) ≤ 4*s.card := by
  have point (a b c : F) : one a + one b + one c +
      one (a+b) + one (a+c) + one (b+c) + one (a+b+c) ≤ 4 := by
    rcases binary_scalar a with rfl|rfl <;> rcases binary_scalar b with rfl|rfl <;>
      rcases binary_scalar c with rfl|rfl <;> simp [one,show (1:F)+1=0 by decide]
  have b := Finset.sum_le_sum (s:=s) (fun i _ => point (c x i) (c y i) (c z i))
  rw [support_sum mx,support_sum my,support_sum mz,support_sum (on_add mx my),
    support_sum (on_add mx mz),support_sum (on_add my mz),support_sum (on_add (on_add mx my) mz)]
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at b
  simp only [map_add,Pi.add_apply]
  exact b.trans_eq (mul_comm _ _)

theorem two_long (low : MinimumEight c) (B : Finset M)
    (fit : ∀ x ∈ B, onSet s (c x)) (cap : s.card ≤ 19)
    (long : ∀ x ∈ B, 15 ≤ weight c x) :
    B.card ≤ 2 ∧ (2 ≤ B.card → s.card = 19 ∧ ∀ x ∈ B, weight c x = 15) := by
  constructor
  · by_contra! big
    obtain ⟨t,le,k⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := Finset.card_eq_three.mp k
    have a : x ∈ B := le (by simp)
    have b : y ∈ B := le (by simp)
    have d : z ∈ B := le (by simp)
    have x1 := long _ a
    have y1 := long _ b
    have z1 := long _ d
    have last : x+y+z ≠ 0 := by
      intro e
      have bound := pair_hits (fit _ a) (fit _ b)
      rw [(Square.add_zero_iff _ _).mp e] at bound
      omega
    have p := weight_low low ((Square.add_zero_iff _ _).not.mpr xy)
    have q := weight_low low ((Square.add_zero_iff _ _).not.mpr xz)
    have r := weight_low low ((Square.add_zero_iff _ _).not.mpr yz)
    have t := weight_low low last
    have all := triple_hits (fit _ a) (fit _ b) (fit _ d)
    omega
  intro big
  have each (x) (a : x ∈ B) : s.card = 19 ∧ weight c x = 15 := by
    obtain ⟨y,b,n⟩ := Finset.exists_mem_ne (show 1 < B.card by omega) x
    have lo := weight_low low ((Square.add_zero_iff _ _).not.mpr n)
    have bound := pair_hits (fit _ b) (fit _ a)
    have hx := long _ a
    have hy := long _ b
    omega
  obtain ⟨x,m⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  exact ⟨(each x m).1,fun y n => (each y n).2⟩
end

-- RestParity
/-! Counting the twenty-three position planes through a fixed eight by parity. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

abbrev rest (b : M →ₗ[F] (I → F)) (u v w : V) :=
  ones (b.comp (ruling u)) (supp b (ruling u v))ᶜ w

abbrev directions (v : V) := (Finset.univ.erase (0 : V)).erase v

theorem direction_count (nv : v ≠ 0) : (directions v).card = 14 := by
  rw [directions,Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨nv,Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  simp [V,Vec,ZMod.card]

omit [Fintype I] in
theorem rest_parity (R : V →ₗ[F] (I → F)) (p : Finset I) (v : V) :
    ((directions v).filter fun w => (ones R p w).card = 15).card ≤ 8 := by
  let T := (directions v).filter fun w => (ones R p w).card = 15
  let L := fun w => ∑ i ∈ p, R w i
  have hit (w) (m : w ∈ T) : L w = 1 := by
    have eq : L w = ((ones R p w).card : F) := by
      calc
        _ = ∑ i ∈ p, if R w i = 1 then (1:F) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rcases binary_scalar (R w i) with a|a <;> simp [a]
        _ = _ := by rw [Finset.sum_boole]; rfl
    rw [eq,(Finset.mem_filter.mp m).2]
    decide
  rcases T.eq_empty_or_nonempty with e|⟨w,m⟩
  · change T.card ≤ 8
    simp [e]
  have sub : T.image (fun y => y+w) ⊆ Tᶜ := by
    intro y k
    obtain ⟨z,h,rfl⟩ := Finset.mem_image.mp k
    apply Finset.mem_compl.mpr
    intro n
    have eq : L (z+w) = L z + L w := by simp [L,Finset.sum_add_distrib]
    rw [hit _ h,hit _ m,hit _ n] at eq
    exact (by decide : (1:F) ≠ 1+1) eq
  have hi := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (add_left_injective w),Finset.card_compl,cardF V,vdim] at hi
  change T.card ≤ 8
  omega

theorem hidden_count (x : M) (c : M →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F)) (u v : V)
    (two : 2 ≤ finrank F (hidden b c u x)) :
    2 ≤ ((directions v).filter fun w => w ∈ hidden b c u x).card := by
  let K := hidden b c u x
  let T := Finset.univ.filter fun w => w ∈ K
  have d : T.card = 2 ^ finrank F K := by
    rw [← cardF K,Fintype.card_subtype]
  have m : 2^2 ≤ 2 ^ finrank F K := Nat.pow_le_pow_right (by decide) two
  have sub : (T.erase 0).erase v ⊆ ((directions v).filter fun w => w ∈ K) := by
    intro w
    simp only [T,directions,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ]
    tauto
  have r := Finset.card_le_card sub
  have t1 := Finset.pred_card_le_card_erase (s:=T) (a:=(0 : V))
  have t2 := Finset.pred_card_le_card_erase (s:=T.erase 0) (a:=v)
  change 2 ≤ ((directions v).filter fun w => w ∈ K).card
  omega
end

-- ElevenLong
/-! At most eleven rank-three tests of weight at most sixteen in the disjoint neighbour of an eight. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

abbrev available (b : M →ₗ[F] (I → F)) (u v w : V) := (supp b (ruling u v) ∪ rest b u v w)ᶜ

theorem available_fit (m : x ∈ neighbour b c u v) (h : w ∈ hidden b c u x) :
    onSet (available b u v w) (c x) := by
  intro i n
  have k : i ∈ supp b (ruling u v) ∪ rest b u v w := by simpa only [available,Finset.mem_compl,not_not] using n
  rcases Finset.mem_union.mp k with a|a
  · exact away_iff.mp m i a
  by_contra nz
  have mi : i ∈ supp c x := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(binary_scalar _).resolve_left nz⟩
  exact one_ne_zero ((Finset.mem_filter.mp a).2.symm.trans
    (congrFun (LinearMap.mem_ker.mp h) ⟨i,mi⟩))

namespace Setup
variable (f : Setup a b c u v)
include f

theorem room_plane (m : w ∈ directions v) :
    (available b u v w).card ≤ 19 ∧
      ((available b u v w).card = 19 → (rest b u v w).card = 15) := by
  have mem := Finset.mem_erase.mp m
  have n := (Finset.mem_erase.mp mem.2).1
  let s := supp b (ruling u v)
  let t := rest b u v w
  have z : onSet (s ∪ t) (b (ruling u v)) := fun i no =>
    miss fun mi => no (Finset.mem_union_left _ mi)
  have y : onSet (s ∪ t) (b (ruling u w)) := by
    intro i no
    apply (binary_scalar _).resolve_right
    intro yes
    exact no (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_compl.mpr fun mi => no (Finset.mem_union_left _ mi),yes⟩))
  have lower := pair_plane (f.pb u f.row).1.1 f.col n mem.1.symm z y
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun _ a q =>
    Finset.mem_compl.mp (Finset.mem_filter.mp q).1 a
  have eq := Finset.card_union_of_disjoint dis
  have card : s.card = 8 := f.eight
  have cap := f.card
  change (s ∪ t)ᶜ.card ≤ 19 ∧ ((s ∪ t)ᶜ.card = 19 → t.card = 15)
  rw [Finset.card_compl]
  omega

theorem long_count (B : Finset M) (mem : ∀ x ∈ B, x ∈ neighbour b c u v)
    (rank : ∀ x ∈ B, rk x = 3) (upper : ∀ x ∈ B, weight c x ≤ 16) :
    B.card ≤ 11 ∧ ((B.filter fun x => weight c x = 16).card ≤ 7) := by
  have bound (A : Finset M) (sub : A ⊆ B) (k : ℕ)
      (strict : ∀ x ∈ A, weight c x = 15 → 1 ≤ k) :
      2 * A.card ≤ 14 + 8*k := by
    let z := fun x w => if w ∈ hidden b c u x then (1:ℕ) else 0
    let gain := fun w => 1 + if (rest b u v w).card = 15 then k else 0
    have low (x) (m : x ∈ A) : 2 ≤ ∑ w ∈ directions v, z x w := by
      have n := sub m
      have d := (f.high (mem x n) (rank x n)).2 (upper x n)
      simp only [z,Finset.sum_boole,Nat.cast_id]
      exact hidden_count x c b u v d.ge
    have high (w) (m : w ∈ directions v) :
        (∑ x ∈ A, z x w) ≤ gain w := by
      let T := A.filter fun x => w ∈ hidden b c u x
      have fit (x) (n : x ∈ T) := available_fit (mem x (sub (Finset.mem_filter.mp n).1))
        (Finset.mem_filter.mp n).2
      have long (x) (n : x ∈ T) : 15 ≤ weight c x := by
        have q := sub (Finset.mem_filter.mp n).1
        exact (f.high (mem _ q) (rank _ q)).1
      obtain ⟨lim,eq⟩ := f.room_plane m
      obtain ⟨le,h⟩ := two_long f.low T fit lim long
      simp only [z,Finset.sum_boole,Nat.cast_id]
      change T.card ≤ gain w
      unfold gain
      by_cases big : 2 ≤ T.card
      · obtain ⟨sz,same⟩ := h big
        obtain ⟨x,nx⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
        rw [ite_eq_left (eq sz)]
        have := strict x (Finset.mem_filter.mp nx).1 (same x nx)
        omega
      omega
    have left := Finset.sum_le_sum low
    have right := Finset.sum_le_sum high
    rw [Finset.sum_comm] at left
    have e := left.trans right
    simp only [gain,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,
      direction_count f.col,mul_one,← Finset.sum_filter] at e
    have lim := rest_parity (b.comp (ruling u)) (supp b (ruling u v))ᶜ v
    rw [mul_comm 2]
    exact e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k lim) 14)
  have all := bound B (Finset.Subset.refl _) 1 (fun _ _ _ => le_rfl)
  have narrow := bound _ (Finset.filter_subset (fun x => weight c x = 16) B) 0
    (fun x n t => by have := (Finset.mem_filter.mp n).2; omega)
  constructor <;> omega

end Setup
end

end Audit43.Binary.Eight
end

noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty TwentyThree Square
open scoped Classical

-- Walsh
/-! Fourier inversion and the bilinear identity on a binary eleven-space. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

abbrev Frequencies (X : Type) [AddCommGroup X] [Module F X] := X →ₗ[F] F

theorem sign_add (a b : F) : sign (a+b) = sign a * sign b := by
  exact (show ∀ x y : F, sign (x+y) = sign x * sign y by decide) _ _

theorem sign_sq (a : F) : sign a * sign a = 1 :=
  (show ∀ x : F, sign x * sign x = 1 by decide) a

variable [FiniteDimensional F X] [Fintype (X →ₗ[F] F)]

theorem dual_count (d : finrank F X = 11) : Fintype.card (X →ₗ[F] F) = 2048 := by
  rw [cardF,finrank_linearMap_self,d]; decide

theorem orthogonal (d : finrank F X = 11) (x : X) :
    (∑ l : X →ₗ[F] F, sign (l x)) = if x = 0 then 2048 else 0 := by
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

omit [FiniteDimensional F X] [Fintype (X →ₗ[F] F)] in
theorem lin_sum (l : X →ₗ[F] F) :
    ∑ x, sign (l x) = if l = 0 then (Fintype.card X : ℤ) else 0 := by
  by_cases z : l = 0
  · simp [z,sign]
  obtain ⟨x,h⟩ : ∃ x, l x = 1 := by
    by_contra! bad
    exact z (LinearMap.ext fun x => (binary_scalar _).resolve_right (bad x))
  have t := Equiv.sum_comp (Equiv.addLeft x) fun y => sign (l y)
  have f : sign 1 = -1 := by decide
  change ∑ y, sign (l (x+y)) = ∑ y, sign (l y) at t
  simp only [map_add,h,sign_add,f,neg_one_mul,Finset.sum_neg_distrib] at t
  rw [ite_eq_right z]
  omega

def walsh (h : X → ℤ) (l : X →ₗ[F] F) : ℤ := ∑ x, h x * sign (l x)

omit [FiniteDimensional F X] [Fintype (X →ₗ[F] F)] in
theorem walsh_zero (h : X → ℤ) : walsh h 0 = ∑ x, h x := by simp [walsh,sign]

theorem invert (d : finrank F X = 11) (h : X → ℤ) (y : X) :
    ∑ l : X →ₗ[F] F, walsh h l * sign (l y) = 2048 * h y := by
  have iden (l : X →ₗ[F] F) x :
      h x * sign (l x) * sign (l y) = h x * sign (l (x+y)) := by
    rw [map_add,sign_add,mul_assoc]
  simp only [walsh,Finset.sum_mul,iden]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,orthogonal d,add_zero_iff]
  simp [mul_ite,mul_comm]

theorem duality (d : finrank F X = 11) (h g : X → ℤ) :
    ∑ l : X →ₗ[F] F, walsh h l * walsh g l = 2048 * ∑ x, h x * g x := by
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

-- Quadratic
/-! The square of a nonzero quadratic Walsh coefficient counts radical directions. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

structure Quadratic (q : X → F) where
  diff : X → (X →ₗ[F] F)
  zero : q 0 = 0
  shift : ∀ x i, q (x+i) = q x + (q i + diff i x)

def phase (q : X → F) (l : X →ₗ[F] F) (x : X) : ℤ := sign (q x) * sign (l x)

namespace Quadratic
variable {q : X → F} (a : Quadratic q)

include a in
theorem translate (l : X →ₗ[F] F) (x i : X) :
    phase q l (x+i) = phase q l x * (phase q l i * sign (a.diff i x)) := by
  simp only [phase,a.shift,map_add,sign_add]
  ac_rfl

variable [Fintype X]

theorem shift_sum (l : X →ₗ[F] F) (i : X)
    (nz : walsh (sign ∘ q) l ≠ 0) :
    (∑ x, phase q l x * phase q l (x+i)) =
      if a.diff i = 0 then (Fintype.card X : ℤ) else 0 := by
  have iden (x) : phase q l x * phase q l (x+i) = phase q l i * sign (a.diff i x) := by
    have sq : phase q l x * phase q l x = 1 := by
      unfold phase
      rw [mul_mul_mul_comm,sign_sq,sign_sq,mul_one]
    rw [a.translate,← mul_assoc,sq,one_mul]
  simp_rw [iden,← Finset.mul_sum,lin_sum]
  split
  next e =>
    have t := Equiv.sum_comp (Equiv.addRight i) (phase q l)
    change (∑ x, phase q l (x+i)) = ∑ x, phase q l x at t
    have u : sign 0 = 1 := by decide
    simp only [a.translate,e,LinearMap.zero_apply,u,mul_one,← Finset.sum_mul] at t
    have s := mul_left_cancel₀ (show (∑ x, phase q l x) ≠ 0 from nz)
      (t.trans (mul_one _).symm)
    rw [s,one_mul]
  next => rw [mul_zero]

def scale : ℤ := ∑ i, if a.diff i = 0 then (Fintype.card X : ℤ) else 0

theorem nonzero_square (l : X →ₗ[F] F) (nz : walsh (sign ∘ q) l ≠ 0) :
    walsh (sign ∘ q) l * walsh (sign ∘ q) l = a.scale := by
  change (∑ x, phase q l x) * (∑ x, phase q l x) = _
  have row (x) : (∑ y, phase q l x * phase q l y) =
      ∑ i, phase q l x * phase q l (x+i) :=
    (Equiv.sum_comp (Equiv.addLeft x) (fun y => phase q l x * phase q l y)).symm
  simp_rw [Finset.sum_mul_sum,row]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => a.shift_sum l i nz

theorem large_square : (Fintype.card X : ℤ) ≤ a.scale := by
  have z : a.diff 0 = 0 := by
    apply LinearMap.ext
    intro x
    have t := a.shift x 0
    rw [add_zero,a.zero,zero_add] at t
    exact add_left_cancel (t.symm.trans (add_zero _).symm)
  unfold scale
  have o := Finset.single_le_sum (f := fun i =>
    if a.diff i = 0 then (Fintype.card X : ℤ) else 0)
    (fun i _ => by split <;> omega) (Finset.mem_univ (0:X))
  simpa only [z,ite_true] using o

end Quadratic
end

-- Spectrum
/-! Exactly six possible pairs of sign counts, with an integral pairing formula. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

def allowed (d : ℤ) : Prop := d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32

theorem denominator {c d : ℤ} (pos : 0 < c) (sq : 2048 ≤ c*c) (prod : c*d = 2048) :
    allowed d := by
  have big : 45 < c := by
    by_contra! no
    have := Int.mul_self_le_mul_self pos.le no
    omega
  have dp : 0 < d := pos_of_mul_pos_right (prod.symm ▸ (by decide : (0:ℤ) < 2048)) pos.le
  have small : d < 64 := by
    by_contra! no
    have := mul_le_mul big.le no (by decide : (0:ℤ) ≤ 64) pos.le
    omega
  have div : d.natAbs ∣ (2:ℕ)^11 :=
    Int.natAbs_dvd_natAbs.mpr (show d ∣ (2048:ℤ) from ⟨c,by rw [mul_comm,prod]⟩)
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp div
  have lim : k < 6 := by
    by_contra! no
    have : (2:ℕ)^6 ≤ 2^k := pow_le_pow_right₀ (by decide) no
    omega
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  unfold allowed
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

variable [FiniteDimensional F X] [Fintype X] [Fintype (X →ₗ[F] F)]
  {q : X → F}

theorem Quadratic.spectrum (a : Quadratic q) (dim : finrank F X = 11) :
    ∃ (d : ℤ) (P N : Finset (X →ₗ[F] F)), allowed d ∧
      (P.card : ℤ) - N.card = d ∧ (P.card : ℤ) + N.card = d*d ∧
      ∀ h : X → ℤ, d * (∑ x, h x * sign (q x)) =
        (∑ l ∈ P, walsh h l) - ∑ l ∈ N, walsh h l := by
  let w := walsh (sign ∘ q)
  have first : ∑ l, w l = 2048 := by
    simpa [a.zero,sign] using invert dim (sign ∘ q) 0
  have sz : Fintype.card X = 2048 := by rw [cardF,dim]; decide
  obtain ⟨k,nz⟩ : ∃ k, w k ≠ 0 := by
    by_contra! no
    simp [no] at first
  let c : ℤ := (w k).natAbs
  have pos : 0 < c := by unfold c; omega
  have sq : c*c = a.scale := by
    unfold c
    rw [← Nat.cast_mul,Int.natAbs_mul_self]
    exact a.nonzero_square _ nz
  have large : 2048 ≤ c*c := by
    rw [sq]
    simpa [sz] using a.large_square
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
  have prod : c*d = 2048 := by
    simpa [first,d] using (split fun _ => 1).symm
  refine ⟨d,P,N,denominator pos large prod,rfl,?_,?_⟩
  · have second : (∑ l, w l * w l) = 2048 * 2048 := by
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
    rw [pp,nn,mul_neg,sub_neg_eq_add,← add_mul,← prod,mul_mul_mul_comm c d c d,
      mul_assoc c c] at eq
    exact mul_left_cancel₀ pos.ne' (mul_left_cancel₀ pos.ne' (by
      rw [mul_comm _ c] at eq
      exact eq))
  · intro h
    have t := (duality dim h (sign ∘ q)).symm.trans (split (walsh h))
    rw [← prod,mul_assoc] at t
    exact mul_left_cancel₀ pos.ne' t
end

-- Padded
/-! The sign from padding each binary word by its parity bit is quadratic. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

variable {I : Type} [Fintype I] (h : X →ₗ[F] (I → F))

def parity : X →ₗ[F] F where
  toFun x := ∑ i, h x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum]

def overlap (y : X) : X →ₗ[F] F where
  toFun x := (∑ i, h x i * h y i) + parity h x * parity h y
  map_add' x z := by
    simp only [map_add,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    ac_rfl
  map_smul' r x := by simp [mul_add,Finset.mul_sum,mul_assoc]

theorem bit_cast (x : F) : (one x : F) = x :=
  (show ∀ t : F, (one t : F) = t by decide) x

theorem parity_cast (x : X) : (mass (h x) : F) = parity h x := by
  simp [mass,parity,bit_cast]

theorem padded (x : X) : mass (h x) + one (parity h x) = 2*((mass (h x)+1)/2) := by
  have e : one (parity h x) = mass (h x) % 2 := by
    rw [← parity_cast]
    have val : ∀ x : F, one x = x.val := by decide
    rw [val,ZMod.val_natCast]
  omega

theorem bit_add (x y : F) : one (x+y) + 2*one (x*y) = one x + one y :=
  (show ∀ x y : F, one (x+y) + 2*one (x*y) = one x + one y by decide) x y

def quadBit (x : X) : F := ↑((mass (h x)+1)/2)

def paddedQuadratic : Quadratic (quadBit h) where
  diff := overlap h
  zero := by simp [quadBit,mass,one]
  shift x y := by
    have sum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => bit_add (h x i) (h y i))
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_add_distrib] at sum
    change mass (h x + h y) + 2 * (∑ i, one (h x i * h y i)) = mass (h x) + mass (h y) at sum
    rw [← map_add] at sum
    have t := bit_add (parity h x) (parity h y)
    rw [← map_add] at t
    have u := padded h x
    have v := padded h y
    have w := padded h (x+y)
    have iden : (mass (h (x+y))+1)/2 + ((∑ i, one (h x i * h y i)) +
        one (parity h x * parity h y)) = (mass (h x)+1)/2 + (mass (h y)+1)/2 := by omega
    have cast := congrArg (fun n : ℕ => (n : F)) iden
    simp only [Nat.cast_add,Nat.cast_sum,bit_cast] at cast
    have eq : quadBit h (x+y) + overlap h y x = quadBit h x + quadBit h y := cast
    rw [← add_assoc,← eq,add_assoc,twice,add_zero]
end

-- Separation
/-! Small integral inequalities separate all six quadratic spectra. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

theorem gap (d p n e A C D T b M : ℤ)
    (ad : allowed d) (first : p-n = d) (second : p+n = d*d)
    (types : (T ≤ 2520 ∧ b = 168 ∧ M = 56 ∧ 3992 ≤ D) ∨
      (T ≤ 3816 ∧ b = 240 ∧ M = 72 ∧ 5704 ≤ D))
    (pair : e ≤ 2*p) (collide : e ≤ p+21) (all : e ≤ 105)
    (cost : -24*p-b*e ≤ A) (gain : C ≤ M*n+T) (nil : n = 0 → C = 0) :
    2*(C-A) < d*D := by
  rcases types with ⟨_,rfl,rfl,_⟩|⟨_,rfl,rfl,_⟩ <;>
    rcases ad with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

variable [Fintype X]

structure Separation (h : X → ℤ) (D : ℤ) where
  B : (X →ₗ[F] F) → ℤ
  b : ℤ
  M : ℤ
  types : ((∑ x, h x) ≤ 2520 ∧ b = 168 ∧ M = 56 ∧ 3992 ≤ D) ∨
          ((∑ x, h x) ≤ 3816 ∧ b = 240 ∧ M = 72 ∧ 5704 ≤ D)
  nonneg : 0 ≤ ∑ x, h x
  upper : ∀ l, l ≠ 0 → walsh h l ≤ M
  lower : ∀ l, -24 - b * B l ≤ walsh h l
  pair : ∀ l, B l ≤ 2
  collide : ∀ P : Finset (X →ₗ[F] F), (∑ l ∈ P, B l) ≤ (P.card : ℤ) + 21
  total : ∀ P : Finset (X →ₗ[F] F), (∑ l ∈ P, B l) ≤ 105

namespace Separation
variable {h : X → ℤ} {D : ℤ} (s : Separation h D)

theorem gain (N : Finset (X →ₗ[F] F)) :
    (∑ l ∈ N, walsh h l) ≤ s.M*N.card + ∑ x, h x := by
  have mp : 0 ≤ s.M := by rcases s.types with t|t <;> omega
  have t (l) (_ : l ∈ N) : walsh h l ≤ s.M + if l = 0 then ∑ x, h x else 0 := by
    split
    next z => rw [z,walsh_zero]; omega
    next z => simpa using s.upper l z
  have u := Finset.sum_le_sum t
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm,
    Finset.sum_ite_eq' _ 0 (fun _ => ∑ x, h x)] at u
  have := s.nonneg
  split at u <;> omega

variable [FiniteDimensional F X] [Fintype (X →ₗ[F] F)]
include s in
theorem separates {q : X → F} (a : Quadratic q) (dim : finrank F X = 11) :
    -2 * (∑ x, h x * sign (q x)) < D := by
  obtain ⟨d,P,N,ad,e1,e2,eq⟩ := a.spectrum dim
  have pp : (∑ l ∈ P, s.B l) ≤ 2*P.card := by
    have u := Finset.sum_le_sum (s:=P) (fun l _ => s.pair l)
    rwa [Finset.sum_const,nsmul_eq_mul,mul_comm] at u
  have lo := Finset.sum_le_sum (s:=P) (fun l _ => s.lower l)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_comm,
    ← Finset.mul_sum] at lo
  have nil : (N.card : ℤ) = 0 → (∑ l ∈ N, walsh h l) = 0 := by
    intro zero
    rw [Finset.card_eq_zero.mp (show N.card = 0 by omega),Finset.sum_empty]
  have gt := gap _ _ _ _ _ _ _ _ _ _ ad e1 e2 s.types pp (s.collide P) (s.total P)
    lo (s.gain N) nil
  specialize eq h
  rcases ad with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

end Separation
end

-- Weighted
/-! Walsh bounds on weighted code lengths, including the extra parity coordinate. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

theorem half_sign (n : ℕ) (lo : 15 ≤ n) :
    19 + sign (↑((n+1)/2)) ≤ (2:ℤ)*((n+1)/2 : ℕ) +
      (if n ≤ 16 then 4 else 0) := by
  by_cases h : 19 ≤ n
  · unfold sign
    split <;> split <;> omega
  have : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> decide

variable [Fintype X] {I : Type} [Fintype I] (g : X →ₗ[F] (I → F))

theorem weighted_bit (h : X → ℤ) (l : X →ₗ[F] F) :
    2 * (∑ x, h x * (one (l x) : ℤ)) = (∑ x, h x) - walsh h l := by
  rw [Finset.mul_sum,walsh,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  unfold sign one
  split <;> simp
  omega

theorem weighted_length (h : X → ℤ) (s : Finset I) (fit : ∀ x, onSet s (g x))
    (cap : s.card ≤ 34) (J : ℤ) (bound : ∀ l, J ≤ walsh h l) :
    2 * (∑ x, h x * (mass (g x) : ℤ)) ≤ 34 * ((∑ x, h x) - J) := by
  have row (x : X) : mass (g x) = ∑ i ∈ s, one (g x i) := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ n => by simp [fit x i n,one])
  have r (x : X) : h x * (mass (g x) : ℤ) = ∑ i ∈ s, h x * (one (g x i) : ℤ) := by
    rw [row,Nat.cast_sum,Finset.mul_sum]
  simp_rw [r]
  conv => lhs; rhs; rw [Finset.sum_comm]
  have high (i : I) (_ : i ∈ s) :
      2 * (∑ x, h x * (one (g x i) : ℤ)) ≤ (∑ x, h x) - J := by
    let l := (LinearMap.proj i).comp g
    change 2 * (∑ x, h x * (one (l x) : ℤ)) ≤ _
    rw [weighted_bit]
    exact sub_le_sub_left (bound l) _
  have u := Finset.sum_le_sum high
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at u
  have lo := bound 0
  rw [walsh_zero] at lo
  exact u.trans (mul_le_mul_of_nonneg_right (by omega) (by omega))

theorem weighted_sign (h : X → ℤ) (range : ∀ x, 0 ≤ h x ∧ h x ≤ 3)
    (low : ∀ x, h x ≠ 0 → 15 ≤ mass (g x))
    (few : (Finset.univ.filter fun x => h x ≠ 0 ∧ mass (g x) ≤ 16).card ≤ 11) :
    19 * (∑ x, h x) + (∑ x, h x * sign (quadBit g x)) ≤
      (∑ x, h x * (mass (g x) : ℤ)) + (∑ x, h x * (one (parity g x) : ℤ)) + 132 := by
  have line (x : X) (_ : x ∈ Finset.univ) :
      19*h x + h x * sign (quadBit g x) ≤
        h x * (mass (g x) : ℤ) + h x * (one (parity g x) : ℤ) +
        (if h x ≠ 0 ∧ mass (g x) ≤ 16 then (12:ℤ) else 0) := by
    by_cases z : h x = 0
    · simp [z]
    have t := half_sign _ (low x z)
    have p := padded g x
    have s := range x
    have u : h x = 1 ∨ h x = 2 ∨ h x = 3 := by omega
    unfold quadBit
    simp only [and_iff_right z]
    rcases u with e|e|e <;> rw [e] <;> split at * <;> omega
  have u := Finset.sum_le_sum line
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] at u
  omega
end

end Audit43.Binary.Eight
end

-- Obstruction
/-! The weighted obstruction on an eleven-dimensional code and its application at an eight. -/
noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module F X]

variable [Fintype X] {I : Type} [Fintype I]

structure Obstruction (g : X →ₗ[F] (I → F)) (rank : X → ℕ) where
  h : X → ℤ
  H : X → ℤ
  L : ℤ
  J : ℤ
  A : ℤ
  small : ∀ x, 0 ≤ h x ∧ h x ≤ 3
  full : ∀ x, h x ≠ 0 → rank x = 3
  lines : L ≤ ∑ x, (H x - h x) * (mass (g x) : ℤ)
  columns : ∀ l, J ≤ walsh H l
  parity : ∀ l, A ≤ walsh h l
  spectrum : Separation h (37 * (∑ x, h x) - 34 * (∑ x, H x) + 34*J + A + 2*L - 264)

theorem obstruct [FiniteDimensional F X] [Fintype (X →ₗ[F] F)]
    {g : X →ₗ[F] (I → F)} {rank : X → ℕ} (o : Obstruction g rank)
    (dim : finrank F X = 11) {s : Finset I} (fit : ∀ x, onSet s (g x))
    (cap : s.card ≤ 34) (low : ∀ x, rank x = 3 → 15 ≤ mass (g x))
    (few : (Finset.univ.filter fun x => rank x = 3 ∧ mass (g x) ≤ 16).card ≤ 11) :
    False := by
  have first := o.spectrum.separates (paddedQuadratic g) dim
  have line := o.lines
  simp only [sub_mul,Finset.sum_sub_distrib] at line
  have cols := weighted_length g o.H s fit cap o.J o.columns
  have par := o.parity (parity g)
  have bit := weighted_bit o.h (parity g)
  have number : (Finset.univ.filter fun x => o.h x ≠ 0 ∧ mass (g x) ≤ 16).card ≤ 11 := by
    apply le_trans _ few
    apply Finset.card_le_card
    intro x m
    obtain ⟨z,h,e⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨z,o.full x h,e⟩
  have bottom := weighted_sign g o.h o.small (fun x n => low x (o.full x n)) number
  omega

variable {a b c : M →ₗ[F] (I → F)} {u v : V}

theorem Setup.no_eleven (f : Setup a b c u v) (U : Space) [Fintype U]
    (sub : U ≤ neighbour b c u v) (dim : finrank F U = 11)
    (o : Obstruction (c.domRestrict U) (fun x => rk x.val)) : False := by
  let g := c.domRestrict U
  let s := (supp b (ruling u v))ᶜ
  have cap : s.card ≤ 34 := by
    have lim := f.card
    have sz : (supp b (ruling u v)).card = 8 := f.eight
    rw [Finset.card_compl]; omega
  have fit (x : U) : onSet s (g x) := by
    intro i n
    exact away_iff.mp (sub x.property) i (by simpa [s] using n)
  have eq (x : U) : mass (g x) = weight c x.val := (mass_wt g x).symm
  let B := Finset.univ.filter fun x : U => rk x.val = 3 ∧ mass (g x) ≤ 16
  have mem (x) (n : x ∈ B.image Subtype.val) :
      x ∈ neighbour b c u v ∧ rk x = 3 ∧ weight c x ≤ 16 := by
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp n
    obtain ⟨_,r,t⟩ := Finset.mem_filter.mp p
    exact ⟨sub y.property,r,by rwa [eq] at t⟩
  have count := (f.long_count (B.image Subtype.val) (fun x m => (mem x m).1)
    (fun x m => (mem x m).2.1) (fun x m => (mem x m).2.2)).1
  rw [Finset.card_image_of_injective _ Subtype.val_injective] at count
  obtain ⟨inst,_⟩ := binary_size (U →ₗ[F] F)
  apply obstruct o dim fit cap _ count
  intro x r
  rw [eq]
  exact (f.high (sub x.property) r).1

end Audit43.Binary.Eight
end

noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty TwentyThree Square
open scoped Classical

-- RankTable
/-! Walsh arithmetic on the full rectangular matrix spaces and their hyperplanes. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

namespace Rect

def full (r : Fin 4) : ℤ :=
  if r = 0 then 2520 else if r = 1 then -168 else if r = 2 then 24 else -8

def square (r : Fin 4) : ℤ :=
  if r = 0 then 168 else if r = 1 then -24 else if r = 2 then 8 else -8

def singles (r : Fin 4) : ℤ :=
  if r = 0 then 105 else if r = 1 then 41 else if r = 2 then 9 else -7

def narrow (r : Fin 4) : ℤ :=
  if r = 0 then 45 else if r = 1 then 13 else -3

def copies (r s : Fin 4) : ℤ := (if r = 1 then 1 else 0) + (if s = 1 then 1 else 0)

def dualH (a r s j : Fin 4) : ℤ :=
  if a = 1 then 2 * (full r + full s + square j) else 3 * (full r + full s)

def dualTotal (a r s j k : Fin 4) : ℤ :=
  dualH a r s j + if a = 1 then 2 * (singles r + singles s + 5 * narrow k)
    else 10 * (singles r + singles s)

def legal (a r s j k : Fin 4) : Prop :=
  1 ≤ r ∧ r ≤ s ∧ (a = 1 → j ≤ r ∧ k ≤ r ∧ k ≤ 2 ∧ s.val ≤ j.val + 1 ∧
    (r = 1 → s = 1 → j = 1 → k = 0))

instance (a r s j k : Fin 4) : Decidable (legal a r s j k) := by
  unfold legal
  infer_instance

def cost (a : Fin 4) : ℤ := if a = 1 then 168 else 240
def ceiling (a : Fin 4) : ℤ := if a = 1 then 56 else 72
def floorJ (a : Fin 4) : ℤ := if a = 1 then -53 else -94
def floorF (a : Fin 4) : ℤ := if a = 1 then -360 else -504
def credit (a : Fin 4) : ℤ := if a = 1 then 5736 else if a = 2 then 8800 else 7560

set_option maxHeartbeats 1600000 in
theorem small : ∀ r s j k : Fin 4, legal 1 r s j k →
    -48 - 336 * copies r s ≤ dualH 1 r s j ∧ dualH 1 r s j ≤ 112 ∧
    -720 ≤ dualH 1 r s j ∧ -106 ≤ dualTotal 1 r s j k := by decide

theorem large : ∀ r s : Fin 4, 1 ≤ r → r ≤ s →
    -48 - 480 * copies r s ≤ 3 * (full r + full s) ∧ 3 * (full r + full s) ≤ 144 ∧
    -1008 ≤ 3 * (full r + full s) ∧
    -188 ≤ 3 * (full r + full s) + 10 * (singles r + singles s) := by decide

theorem entry {a r s j k : Fin 4} {v w : ℤ} (m : legal a r s j k)
    (e : 2*v = dualH a r s j) (f : 2*w = dualTotal a r s j k) :
    -24 - cost a * copies r s ≤ v ∧ v ≤ ceiling a ∧ floorF a ≤ v ∧ floorJ a ≤ w := by
  by_cases z : a = 1
  · subst a
    have lo := small _ _ _ _ m
    change -24 - 168 * copies r s ≤ v ∧ v ≤ 56 ∧ -360 ≤ v ∧ -53 ≤ w
    omega
  have lo := large _ _ m.1 m.2.1
  simp only [dualTotal,dualH,cost,ceiling,floorF,floorJ,ite_eq_right z] at e f ⊢
  omega

theorem origin {a : Fin 4} {T H : ℤ} (nz : a ≠ 0)
    (e : 2*T = dualH a 0 a 0) (f : 2*H = dualTotal a 0 a 0 0) :
    0 ≤ T ∧ floorF a ≤ T ∧ floorJ a ≤ H ∧
    ((T ≤ 2520 ∧ cost a = 168 ∧ ceiling a = 56 ∧
      3992 ≤ 37*T - 34*H + 34*floorJ a + floorF a + 2*credit a - 264) ∨
     (T ≤ 3816 ∧ cost a = 240 ∧ ceiling a = 72 ∧
      5704 ≤ 37*T - 34*H + 34*floorJ a + floorF a + 2*credit a - 264)) := by
  have hh := (show ∀ a : Fin 4, a ≠ 0 → a = 1 ∨ a = 2 ∨ a = 3 by decide) a nz
  rcases hh with rfl|rfl|rfl
  · change 2*T = 5040 at e
    change 2*H = 5782 at f
    obtain ⟨rfl,rfl⟩ : T = 2520 ∧ H = 2891 := by omega
    decide
  · change 2*T = 7632 at e
    change 2*H = 8772 at f
    obtain ⟨rfl,rfl⟩ : T = 3816 ∧ H = 4386 := by omega
    decide
  · change 2*T = 7536 at e
    change 2*H = 8516 at f
    obtain ⟨rfl,rfl⟩ : T = 3768 ∧ H = 4258 := by omega
    decide

end Rect
end

-- RectWitness
/-! Reduction to rank incidence and two Fourier identities, free of code-dependent weights. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

open Rect
variable [Fintype X]

structure Rectangle (rank : X → ℕ) where
  a : Fin 4
  nz : a ≠ 0
  h : X → ℤ
  H : X → ℤ
  small : ∀ x, 0 ≤ h x ∧ h x ≤ 3
  full : ∀ x, h x ≠ 0 → rank x = 3
  r : (X →ₗ[F] F) → Fin 4
  s : (X →ₗ[F] F) → Fin 4
  j : (X →ₗ[F] F) → Fin 4
  k : (X →ₗ[F] F) → Fin 4
  origin : r 0 = 0 ∧ s 0 = a ∧ j 0 = 0 ∧ k 0 = 0
  ranks : ∀ l, l ≠ 0 → legal a (r l) (s l) (j l) (k l)
  first : ∀ l, 2 * walsh h l = dualH a (r l) (s l) (j l)
  both : ∀ l, 2 * walsh H l = dualTotal a (r l) (s l) (j l) (k l)
  count : ∀ P : Finset (X →ₗ[F] F), (∑ l ∈ P, copies (r l) (s l)) ≤ 105
  double : ∀ P : Finset (X →ₗ[F] F),
    (P.filter fun l => r l = 1 ∧ s l = 1).card ≤ 21

def Rectangle.obstruction {I : Type} [Fintype I] {g : X →ₗ[F] (I → F)} {rank : X → ℕ}
    (t : Rectangle rank) (lines : credit t.a ≤ ∑ x, (t.H x - t.h x) * (mass (g x) : ℤ)) :
    Obstruction g rank := by
  obtain ⟨z,w,e,f⟩ := t.origin
  have u := t.first 0
  have v := t.both 0
  rw [walsh_zero,z,w,e] at u
  rw [walsh_zero,z,w,e,f] at v
  obtain ⟨pos,minF,minJ,types⟩ := Rect.origin t.nz u v
  have nz (l) (n : l ≠ 0) := entry (t.ranks l n) (t.first l) (t.both l)
  refine ⟨t.h,t.H,credit t.a,floorJ t.a,floorF t.a,t.small,t.full,lines,?_,?_,
    ⟨fun l => copies (t.r l) (t.s l),cost t.a,ceiling t.a,types,pos,
      fun l n => (nz l n).2.1,?_,?_,?_,t.count⟩⟩
  · intro l
    by_cases n : l = 0
    · rwa [n,walsh_zero]
    exact (nz l n).2.2.2
  · intro l
    by_cases n : l = 0
    · rwa [n,walsh_zero]
    exact (nz l n).2.2.1
  · intro l
    by_cases n : l = 0
    · rw [n,walsh_zero,z,w]
      have low : -24 - cost t.a * copies 0 t.a ≤ 0 :=
        (show ∀ a : Fin 4, -24 - cost a * copies 0 a ≤ 0 by decide) t.a
      exact low.trans pos
    exact (nz l n).1
  · exact fun l => (show ∀ r s : Fin 4, copies r s ≤ 2 by decide) _ _
  · intro P
    have q := Finset.sum_le_sum (s:=P) (fun l _ =>
      (show ∀ r s : Fin 4, copies r s ≤ 1 + if r = 1 ∧ s = 1 then 1 else 0
        by decide) (t.r l) (t.s l))
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_boole] at q
    have := t.double P
    omega
end

end Audit43.Binary.Eight
end

noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

-- LineAverage
/-! Each active coordinate hits half the words of a ruling space. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

def allowance (P : Space) : ℤ := if finrank F P = 4 then 232 else 108

theorem line_average (P : Space) [Fintype P] (p : Profile23 c)
    (thin : height P ≤ 1) (dim : finrank F P = 3 ∨ finrank F P = 4) :
    allowance P ≤ ∑ x : P, (mass (c x.val) : ℤ) := by
  let L : I → (P →ₗ[F] F) := fun i => (LinearMap.proj i).comp (c.domRestrict P)
  let S := Finset.univ.filter fun i => L i ≠ 0
  have fit : Fits c P S := by
    intro x m i n
    have z : L i = 0 := by
      by_contra ne
      exact n (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩)
    exact DFunLike.congr_fun z ⟨x,m⟩
  have col (i) : 2 * (∑ x : P, (one (c x.val i) : ℤ)) =
      if L i ≠ 0 then (Fintype.card P : ℤ) else 0 := by
    have w := weighted_bit (fun _ => 1) (L i)
    simp only [walsh,one_mul,lin_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one] at w
    change 2 * (∑ x : P, (one (L i x) : ℤ)) = _
    by_cases n : L i = 0
    · simpa only [n,ite_true,ne_eq,not_true_eq_false,ite_false,sub_self] using w
    simpa only [ite_eq_left n,ite_eq_right n,sub_zero] using w
  have account : 2 * (∑ x : P, (mass (c x.val) : ℤ)) =
      (S.card : ℤ) * Fintype.card P := by
    simp only [mass,Nat.cast_sum]
    conv => lhs; rhs; rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    simp_rw [col]
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have lo := line_bounds p fit thin
  rw [cardF P] at account
  unfold allowance
  rcases dim with e|e
  · have := lo.1 e
    rw [e] at account ⊢
    simp only [show (3:ℕ) ≠ 4 by decide,ite_false]
    omega
  have := lo.2 e
  rw [e] at account ⊢
  simp only [ite_true]
  omega

theorem included_average (U P : Space) [Fintype U] (p : Profile23 c)
    (sub : P ≤ U) (thin : height P ≤ 1) (d : finrank F P = 3 ∨ finrank F P = 4) :
    allowance P ≤ ∑ x : U, if x.val ∈ P then (mass (c x.val) : ℤ) else 0 := by
  obtain ⟨inst,_⟩ := binary_size P
  apply (line_average P p thin d).trans_eq
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun x _ => (⟨x.val,sub x.property⟩ : U))
    (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩)
    (fun _ _ _ _ eq => Subtype.ext (congrArg (fun x : U => x.val) eq))
    (fun x m => ⟨⟨x.val,(Finset.mem_filter.mp m).2⟩,Finset.mem_univ _,rfl⟩)
    (fun _ _ => rfl)
end

-- Shape
/-! A code-independent rectangular incidence condition sufficient for the dimension bound. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

/-- Decompose the extra weight into seven contributions from fixed image lines. -/
structure Shape (U : Space) [Fintype U] where
  t : Rectangle (fun x : U => rk x.val)
  group : Fin 7 → Space
  coeff : Fin 7 → ℤ
  sub : ∀ i, group i ≤ U
  thin : ∀ i, height (group i) ≤ 1
  dim : ∀ i, finrank F (group i) = 3 ∨ finrank F (group i) = 4
  pos : ∀ i, 0 ≤ coeff i
  total : Rect.credit t.a ≤ ∑ i, coeff i * allowance (group i)
  terms : ∀ x : U, x.val ≠ 0 →
    t.H x - t.h x = ∑ i, if x.val ∈ group i then coeff i else 0

/-- Geometric statement for all eleven-spaces in a three by four rectangle. -/
def Shapes : Prop :=
  ∀ (U : Space) [Fintype U], finrank F U = 11 → height U ≤ 3 → Nonempty (Shape U)

theorem Shape.lines {U : Space} [Fintype U] (a : Shape U) (p : Profile23 c) :
    Rect.credit a.t.a ≤ ∑ x : U, (a.t.H x - a.t.h x) * (mass (c x.val) : ℤ) := by
  have oneGroup (i) (_ : i ∈ Finset.univ) :
      a.coeff i * allowance (a.group i) ≤ ∑ x : U,
      (if x.val ∈ a.group i then a.coeff i else 0) * (mass (c x.val) : ℤ) := by
    apply (mul_le_mul_of_nonneg_left
      (included_average U _ p (a.sub i) (a.thin i) (a.dim i)) (a.pos i)).trans_eq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split <;> simp
  apply (a.total.trans (Finset.sum_le_sum oneGroup)).trans_eq
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_mul]
  by_cases z : x.val = 0
  · simp [z,mass,one]
  rw [a.terms x z]
end

-- TenEach
/-! Both neighbours have dimension ten, conditional on the rectangular identities. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {H G Z : Space} {s p q t r : Finset I}
    {x y z : M} {u v w : V}

theorem Setup.ten_le (f : Setup a b c u v) (law : Shapes) :
    finrank F (neighbour b c u v) ≤ 10 := by
  by_contra! big
  obtain ⟨U,sub,d⟩ := take_dim (neighbour b c u v) (show 11 ≤ _ from big)
  have mu : u ∈ orth (rev U) := by
    apply mem_orth.mpr
    rintro _ ⟨y,h,rfl⟩
    rw [see_row]
    exact f.kills (sub h)
  have pos : 0 < finrank F (orth (rev U)) := by
    by_contra! no
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)] at mu
    exact f.row mu
  have ht : height U ≤ 3 := by
    have := dims (rev U)
    unfold height
    omega
  obtain ⟨inst,_⟩ := binary_size U
  obtain ⟨t⟩ := law U d ht
  exact f.no_eleven U sub d (t.t.obstruction (g:=c.domRestrict U) (t.lines f.pc))

theorem simple_bound (nv : v ≠ 0) : rk (ruling u v) ≤ 1 := by
  rw [← height_line]
  apply (height_le (P:=Submodule.span F {v}) _).trans_eq (finrank_span_singleton nv)
  intro x m y
  rcases on_line m with rfl|rfl
  · have z : mv 0 y = 0 := by ext; simp [mv]
    rw [z]; exact Submodule.zero_mem _
  rw [mv_simple]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem Setup.ten_each (f : Setup a b c u v) (low : MinimumEight a)
    (law : Shapes) :
    finrank F (away a (supp b (ruling u v))) = 10 ∧
    finrank F (away c (supp b (ruling u v))) = 10 := by
  have eq : transpose4 (ruling v u) = ruling u v := by ext; exact mul_comm _ _
  have same : supp (b.comp transpose4) (ruling v u) = supp b (ruling u v) := by
    unfold supp ones
    simp only [LinearMap.comp_apply,eq]
  have lo : MinimumEight (a.comp transpose4) := by
    intro x nx
    apply low (transpose4 x)
    intro z
    apply nx
    rw [← show transpose4 (transpose4 x) = x by ext; rfl,z,map_zero]
  have eight : weight (b.comp transpose4) (ruling v u) = 8 := by
    unfold weight
    rw [same]
    exact f.eight
  have g : Setup (c.comp transpose4) (b.comp transpose4) (a.comp transpose4) v u :=
    ⟨f.exact.reverse,f.card,flip_profile f.pc,flip_profile f.pb,flip_profile f.pa,lo,
      f.col,f.row,eight⟩
  have r := f.ten_le law
  have l := g.ten_le law
  unfold neighbour at l r
  rw [same,flip_dim] at l
  have t := test_budget f.exact.cycle.cycle (ruling u v)
  dsimp only at t
  have k := simple_bound (u:=u) f.col
  have w := f.eight
  constructor <;> omega
end

end Audit43.Binary.Eight
end

noncomputable section
namespace Audit43.Binary.Eight.Geo
open Module Costing Twenty TwentyThree Square Expansion
open scoped Classical

-- BinaryAtoms
/-! The dual of a rectangular matrix space, and uniqueness of binary rank-one factors. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

abbrev D (X : Type) [AddCommGroup X] [Module F X] := X →ₗ[F] F
abbrev MatL (X Y : Type) [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] :=
  X →ₗ[F] Y
abbrev rho (x : MatL X Y) := finrank F x.range

theorem hits {b : D X} (n : b ≠ 0) : ∃ x, b x = 1 := by
  by_contra! no
  exact n (LinearMap.ext fun x => (binary_scalar _).resolve_right (no x))

theorem smul_unique {b c : D X} {y z : Y} (b0 : b ≠ 0) (y0 : y ≠ 0)
    (e : b.smulRight y = c.smulRight z) : b = c ∧ y = z := by
  obtain ⟨v,h⟩ := hits b0
  have t : b v • y = c v • z := DFunLike.congr_fun e v
  rw [h,one_smul] at t
  rcases binary_scalar (c v) with a|a
  · rw [a,zero_smul] at t; exact (y0 t).elim
  rw [a,one_smul] at t
  subst z
  exact ⟨LinearMap.ext fun x => smul_left_injective F y0 (DFunLike.congr_fun e x),rfl⟩

theorem atom_zero (b : D X) (y : Y) : b.smulRight y = 0 ↔ b = 0 ∨ y = 0 := by
  constructor
  · intro e
    by_cases h : b = 0
    · exact Or.inl h
    obtain ⟨x,n⟩ := hits h
    have eq : b x • y = 0 := DFunLike.congr_fun e x
    rw [n,one_smul] at eq
    exact Or.inr eq
  rintro (rfl|rfl) <;> ext <;> simp

theorem atom_rho {b : D X} {y : Y} (b0 : b ≠ 0) (y0 : y ≠ 0) :
    rho (b.smulRight y) = 1 := by
  rw [rho,LinearMap.range_smulRight_apply b0,finrank_span_singleton y0]

theorem atom_of_rank [FiniteDimensional F Y] {x : MatL X Y} (r : rho x = 1) :
    ∃ (b : D X) (y : Y), b ≠ 0 ∧ y ≠ 0 ∧ b.smulRight y = x := by
  obtain ⟨y,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=x.range) (by intro h; rw [rho,h,finrank_bot] at r; contradiction)
  have same : Submodule.span F {y} = x.range :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr m)
      ((finrank_span_singleton n).trans r.symm)
  obtain ⟨f,one⟩ := Projective.exists_dual_eq_one F n
  have nz : f.comp x ≠ 0 := by
    obtain ⟨v,rfl⟩ := m
    intro z
    exact one_ne_zero (one.symm.trans (DFunLike.congr_fun z v))
  refine ⟨f.comp x,y,nz,n,LinearMap.ext fun v => ?_⟩
  obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp
    (show x v ∈ Submodule.span F {y} by rw [same]; exact ⟨v,rfl⟩)
  change f (x v) • y = x v
  rw [← h,map_smul,one,smul_eq_mul,mul_one]

variable [FiniteDimensional F X]

def pull (l : D (MatL X Y)) : MatL Y X :=
  (Module.evalEquiv F X).symm.toLinearMap.comp
    ({toFun := fun y => l.comp (LinearMap.smulRightₗ.flip y)
      map_add' := by intros; simp [LinearMap.comp_add]
      map_smul' := by intros; simp [LinearMap.comp_smul] } : Y →ₗ[F] D (D X))

theorem pull_apply (l : D (MatL X Y)) (y : Y) (b : D X) :
    b (pull l y) = l (b.smulRight y) := by
  change Module.evalEquiv F X ((Module.evalEquiv F X).symm (l.comp (LinearMap.smulRightₗ.flip y))) b = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem pull_ext {l k : D (MatL X Y)} (e : pull l = pull k) : l = k := by
  let B := finBasis F X
  apply LinearMap.ext
  intro x
  have decomp : ∑ i, (B.coord i).smulRight (x (B i)) = x := by
    apply LinearMap.ext
    intro v
    simpa only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smulRight_apply,
      Module.Basis.coord_apply] using congrArg x (B.sum_repr v)
  rw [← decomp,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← pull_apply,← pull_apply,e]
end

-- AtomCount
/-! Rank-one indicators and binary character sums. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

def layer (i : ℕ) (x : MatL X Y) : ℤ := if rho x = i then 1 else 0
def spike {A : Type} [Zero A] (x : A) : ℤ := if x = 0 then 1 else 0

theorem rho_zero [FiniteDimensional F X] (x : MatL X Y) :
    rho x = 0 ↔ x = 0 := by rw [rho,Submodule.finrank_eq_zero,LinearMap.range_eq_bot]

theorem atom_count [FiniteDimensional F Y] [Fintype (D X)] [Fintype Y] (x : MatL X Y) :
    (∑ y : Y, ∑ b : D X, if b.smulRight y = x then (1:ℤ) else 0) =
    layer 1 x + ((Fintype.card (D X) : ℤ) + Fintype.card Y - 1) * spike x := by
  by_cases h : x = 0
  · subst x
    have row (y : Y) : (∑ b : D X, if b.smulRight y = 0 then (1:ℤ) else 0) =
        (if y = 0 then ((Fintype.card (D X) : ℤ)-1) else 0) + 1 := by
      by_cases t : y = 0
      · simp [t]
      simp only [atom_zero,t,or_false]; simp
    simp_rw [row]
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq' _ 0 (fun _ => (Fintype.card (D X) : ℤ)-1)]
    have zz : rho (0 : MatL X Y) = 0 := by rw [rho, LinearMap.range_eq_bot.mpr (rfl : (0 : MatL X Y) = 0), finrank_bot]
    simp [spike,layer,zz]
    omega
  rw [spike,ite_eq_right h,mul_zero,add_zero,layer]
  by_cases r : rho x = 1
  · rw [ite_eq_left r]
    obtain ⟨c,z,n,m,rfl⟩ := atom_of_rank r
    have eq (y : Y) (b : D X) : b.smulRight y = c.smulRight z ↔ b = c ∧ y = z := by
      constructor
      · intro u
        obtain ⟨p,q⟩ := smul_unique n m u.symm
        exact ⟨p.symm,q.symm⟩
      · rintro ⟨rfl,rfl⟩; rfl
    have f (y : Y) : (∑ b : D X, if b.smulRight y = c.smulRight z then (1:ℤ) else 0) =
        if y = z then 1 else 0 := by
      by_cases t : y = z <;> simp [eq,t]
    simp_rw [f]
    simp
  rw [ite_eq_right r]
  refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun b _ => ite_eq_right ?_
  rintro e
  have ne := (atom_zero b y).not.mp (show b.smulRight y ≠ 0 from e.symm ▸ h)
  exact r (e ▸ atom_rho (fun hb => ne (.inl hb)) (fun hy => ne (.inr hy)))

variable [FiniteDimensional F X]

theorem pull_zero (l : D (MatL X Y)) : pull l = 0 ↔ l = 0 := by
  have t : pull (0 : D (MatL X Y)) = 0 := by
    apply LinearMap.ext
    intro y
    apply (Module.evalEquiv F X).injective
    apply LinearMap.ext
    intro b
    exact (pull_apply _ _ _).trans (by simp)
  exact ⟨fun h => pull_ext (h.trans t.symm),fun e => e.symm ▸ t⟩

def probeL (b : D Y) (t : X) : D (MatL X Y) :=
  b.comp (LinearMap.applyₗ t)

theorem pull_probe (b : D Y) (t : X) : pull (probeL b t) = b.smulRight t := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F X).injective
  apply LinearMap.ext
  intro c
  change c (pull _ y) = c (b y • t)
  rw [pull_apply]
  change b (c t • y) = _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
end

-- LineTransform
/-! A uniform character formula for the rank-one layer. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable [FiniteDimensional F X] [FiniteDimensional F Y]

theorem character_all [Fintype (D X)] (x : X) :
    ∑ b : D X, sign (b x) = if x = 0 then (2:ℤ)^finrank F X else 0 := by
  have t := lin_sum (Module.evalEquiv F X x)
  rw [map_eq_zero_iff _ (Module.evalEquiv F X).injective,cardF,finrank_linearMap_self,
    Nat.cast_pow,Nat.cast_ofNat] at t
  exact t

theorem kernel_sum [Fintype X] [Fintype (D Y)] (x : MatL X Y) :
    (∑ t : X, ∑ b : D Y, sign (b (x t))) =
      (2:ℤ) ^ (finrank F X - rho x) * 2 ^ finrank F Y := by
  have d := x.finrank_range_add_finrank_ker
  rw [show finrank F X - rho x = finrank F x.ker from by unfold rho; omega]
  obtain ⟨inst,_⟩ := binary_size x.ker
  simp_rw [character_all,← LinearMap.mem_ker]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← Fintype.card_subtype,cardF,
    Nat.cast_pow,Nat.cast_ofNat]

omit [Module F X] [FiniteDimensional F X] in
theorem sum_spike [Fintype X] (g : X → ℤ) :
    ∑ x, spike x * g x = g 0 := by simp [spike,ite_mul]

theorem single_formula [Fintype (MatL X Y)] (l : D (MatL X Y)) :
    walsh (layer 1) l + ((2:ℤ)^finrank F X + 2^finrank F Y - 1) =
      2 ^ (finrank F Y - rho (pull l)) * 2^finrank F X := by
  obtain ⟨ix,_⟩ := binary_size (D X)
  obtain ⟨iy,_⟩ := binary_size Y
  let c : ℤ := 2^finrank F X + 2^finrank F Y - 1
  have line (x : MatL X Y) :
      layer 1 x + c * spike x =
        ∑ y : Y, ∑ b : D X, if b.smulRight y = x then (1:ℤ) else 0 := by
    rw [atom_count,cardF,cardF,finrank_linearMap_self,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have u : (∑ x, (layer 1 x + c * spike x) * sign (l x)) = walsh (layer 1) l + c := by
    simp_rw [add_mul,mul_assoc c]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_spike (fun x => sign (l x)),map_zero]
    have z : sign 0 = 1 := by decide
    rw [z,mul_one]
    rfl
  change walsh (layer 1) l + c = _
  rw [← u,← kernel_sum (pull l)]
  simp_rw [line,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp [ite_mul,pull_apply]

def dr (l : D (MatL X Y)) (d : finrank F Y ≤ 3) : Fin 4 :=
  ⟨rho (pull l), Nat.lt_succ_of_le ((LinearMap.finrank_range_le _).trans d)⟩

theorem dr_zero (l : D (MatL X Y)) (d : finrank F Y ≤ 3) :
    dr l d = 0 ↔ l = 0 := by
  rw [← pull_zero,← rho_zero]
  exact Fin.ext_iff
end

-- FullTransform
/-! Transforming a second time gives the rank-three layer without tabulating matrices. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable [FiniteDimensional F X] [FiniteDimensional F Y]

theorem line_mix (x : MatL X Y) (m : finrank F Y = 3)
    (n : finrank F X = 3 ∨ finrank F X = 4) :
    (2:ℤ)^(finrank F X-rho x) * 2^finrank F Y =
    2^finrank F X * (2 + 2 * layer 1 x + 6 * spike x - layer 3 x) := by
  have e := Submodule.finrank_le x.range
  change rho x ≤ _ at e
  have h : rho x = 0 ∨ rho x = 1 ∨ rho x = 2 ∨ rho x = 3 := by omega
  simp only [layer,spike,← rho_zero]
  rcases n with n|n <;> rcases h with h|h|h|h <;> rw [n,m,h] <;> decide

variable [Fintype (MatL X Y)]

theorem dual_sum [Fintype X] [Fintype (D Y)] (l : D (MatL X Y)) :
    (∑ x, (∑ t : X, ∑ b : D Y, sign (b (x t))) * sign (l x)) =
    (2:ℤ)^(finrank F X * finrank F Y) *
      (layer 1 (pull l) + (2^finrank F Y + 2^finrank F X - 1) * spike l) := by
  have line (t : X) (b : D Y) :
      (∑ x, sign (b (x t)) * sign (l x)) =
      (2:ℤ)^(finrank F X * finrank F Y) *
      (if b.smulRight t = pull l then 1 else 0) := by
    have pair (x : MatL X Y) :
        sign (b (x t)) * sign (l x) = sign ((probeL b t + l) x) :=
      (sign_add _ _).symm
    have eq : probeL b t = l ↔ b.smulRight t = pull l := by
      rw [← pull_probe]
      exact ⟨fun h => congrArg _ h, pull_ext⟩
    simp_rw [pair,lin_sum,add_zero_iff,eq,cardF,finrank_linearMap,Nat.cast_pow,
      Nat.cast_ofNat,mul_ite,mul_one,mul_zero]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have swap (t : X) :
      (∑ x, ∑ b : D Y, sign (b (x t)) * sign (l x)) =
      ∑ b : D Y, (2:ℤ)^(finrank F X * finrank F Y) *
      (if b.smulRight t = pull l then 1 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => line t b
  simp_rw [swap,← Finset.mul_sum]
  rw [atom_count,cardF,cardF,finrank_linearMap_self,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  simp only [spike,pull_zero]

theorem full_formula (l : D (MatL X Y)) (m : finrank F Y = 3)
    (n : finrank F X = 3 ∨ finrank F X = 4) :
    (2:ℤ)^finrank F X * (2 * (if l = 0 then 2^(finrank F X * finrank F Y) else 0)
        + 2 * walsh (layer 1) l + 6 - walsh (layer 3) l) =
    2^(finrank F X * finrank F Y) *
      (layer 1 (pull l) + (2^finrank F Y + 2^finrank F X - 1) * spike l) := by
  obtain ⟨i,_⟩ := binary_size X
  obtain ⟨j,_⟩ := binary_size (D Y)
  rw [← dual_sum]
  have p (x : MatL X Y) := line_mix x m n
  have row (x : MatL X Y) : (∑ t, ∑ b : D Y, sign (b (x t))) =
      (2:ℤ)^finrank F X * (2 + 2 * layer 1 x + 6 * spike x - layer 3 x) :=
    (kernel_sum x).trans (p x)
  have zz : ∑ x, spike x * sign (l x) = 1 :=
    (sum_spike (fun x => sign (l x))).trans (by rw [map_zero]; decide)
  simp_rw [row,mul_assoc,sub_mul,add_mul,mul_assoc,← Finset.mul_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [zz,lin_sum,cardF,finrank_linearMap,Nat.cast_pow,Nat.cast_ofNat,mul_one]
  rfl
end

-- TransformTable
/-! The four rows in (84), obtained from the same two identities. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable [FiniteDimensional F X] [FiniteDimensional F Y]
variable [Fintype (MatL X Y)]

theorem four_ranks (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 :=
  (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i

theorem three_rows (l : D (MatL X Y)) (n : finrank F X = 3 ∨ finrank F X = 4)
    (m : finrank F Y = 3) :
    walsh (layer 1) l = (if finrank F X = 3 then 8 else 16) *
        (2:ℤ)^(3-(dr l m.le).val) - (if finrank F X = 3 then 15 else 23) ∧
    walsh (layer 3) l = if finrank F X = 3 then Rect.square (dr l m.le)
      else Rect.full (dr l m.le) := by
  have a := single_formula l
  have b := full_formula l m n
  have u : rho (pull l) = (dr l m.le).val := rfl
  conv at b => rhs; rhs; lhs; unfold layer
  simp only [spike,← dr_zero l m.le,u] at b
  rw [u] at a
  simp only [m] at a b
  rcases n with n|n <;> rcases four_ranks (dr l m.le) with z|z|z|z <;>
    rw [z,n] at a b ⊢ <;>
    simp [Rect.square,Rect.full] at a b ⊢ <;> omega

theorem three_four (l : D (MatL X Y)) (n : finrank F X = 4)
    (m : finrank F Y = 3) :
    walsh (layer 1) l = Rect.singles (dr l m.le) ∧
    walsh (layer 3) l = Rect.full (dr l m.le) := by
  obtain ⟨a,b⟩ := three_rows l (Or.inr n) m
  rw [n] at a b
  refine ⟨a.trans ?_,b⟩
  rcases four_ranks (dr l m.le) with z|z|z|z <;> rw [z] <;> decide

theorem three_three (l : D (MatL X Y)) (n : finrank F X = 3)
    (m : finrank F Y = 3) :
    walsh (layer 3) l = Rect.square (dr l m.le) := by
  have b := (three_rows l (Or.inl n) m).2
  rw [n,ite_eq_left (rfl : (3:ℕ)=3)] at b
  exact b

theorem two_four (l : D (MatL X Y)) (n : finrank F X = 4)
    (m : finrank F Y = 2) :
    walsh (layer 1) l = Rect.narrow (dr l (by omega)) := by
  have a := single_formula l
  have u : rho (pull l) = (dr l (by omega)).val := rfl
  rw [n,m,u] at a
  rcases four_ranks (dr l (by omega)) with z|z|z|z <;>
    rw [z] at a ⊢ <;> simp [Rect.narrow] at a ⊢ <;> omega
end

-- HyperChart
/-! Embedding an eleven-space as a hyperplane and ordering the two extensions of a frequency. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

structure Chart (E X Y : Type) [AddCommGroup E] [Module F E]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y] where
  i : MatL E (MatL X Y)
  back : MatL (MatL X Y) E
  left : ∀ x, back (i x) = x
  W : D (MatL X Y)
  nz : W ≠ 0
  equation : i.range = W.ker
  de : finrank F E = 11
  dx : finrank F X = 4
  dy : finrank F Y = 3

namespace Chart
variable (c : Chart E X Y)

theorem inj : Function.Injective c.i := Function.LeftInverse.injective c.left

theorem on_image (x : E) : c.W (c.i x) = 0 :=
  LinearMap.mem_ker.mp (c.equation ▸ (show c.i x ∈ c.i.range from ⟨x,rfl⟩))

theorem right {x : MatL X Y} (e : c.W x = 0) : c.i (c.back x) = x := by
  have m : x ∈ c.i.range := by rw [c.equation]; exact LinearMap.mem_ker.mpr e
  obtain ⟨v,rfl⟩ := m
  rw [c.left]

variable [FiniteDimensional F X] [FiniteDimensional F Y]

theorem exists_chart [FiniteDimensional F E] (i : MatL E (MatL X Y))
    (h : Function.Injective i) (de : finrank F E = 11)
    (dx : finrank F X = 4) (dy : finrank F Y = 3) : ∃ c : Chart E X Y, c.i = i := by
  have d := Subspace.finrank_add_finrank_dualAnnihilator_eq i.range
  rw [LinearMap.finrank_range_of_inj h,de,finrank_linearMap,dx,dy] at d
  obtain ⟨W,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p:=i.range.dualAnnihilator) (by intro e; rw [e,finrank_bot] at d; omega)
  have eq : i.range = W.ker := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact fun x mx => LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp m x mx)
    have t := Dual.finrank_ker_add_one_of_ne_zero n
    rw [finrank_linearMap,dx,dy] at t
    rw [LinearMap.finrank_range_of_inj h,de]
    omega
  obtain ⟨b,r⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr h)
  exact ⟨⟨i,b,fun x => DFunLike.congr_fun r x,W,n,eq,de,dx,dy⟩,rfl⟩

theorem lifts (l : D E) :
    ∃ p q : D (MatL X Y), p.comp c.i = l ∧ q.comp c.i = l ∧ p + q = c.W ∧
      rho (pull p) ≤ rho (pull q) ∧ (l = 0 → p = 0 ∧ q = c.W) := by
  by_cases zl : l = 0
  · subst l
    refine ⟨0,c.W,by simp,LinearMap.ext c.on_image,zero_add _,?_,fun _ => ⟨rfl,rfl⟩⟩
    rw [(pull_zero _).mpr rfl,(rho_zero _).mpr rfl]
    exact Nat.zero_le _
  let p := l.comp c.back
  let q := p + c.W
  have e : p.comp c.i = l := LinearMap.ext fun x => by simp [p,c.left]
  have f : q.comp c.i = l := LinearMap.ext fun x => by simp [q,p,c.left,c.on_image]
  have z : p + q = c.W := by unfold q; rw [← add_assoc,twice,zero_add]
  rcases le_total (rho (pull p)) (rho (pull q)) with t|t
  · exact ⟨p,q,e,f,z,t,fun a => (zl a).elim⟩
  exact ⟨q,p,f,e,(add_comm q p).trans z,t,fun a => (zl a).elim⟩

end Chart
end

-- TwoLifts
/-! Averaging the two full transforms over a frequency on a hyperplane. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

def p (l : D E) := (c.lifts l).choose
def q (l : D E) := (c.lifts l).choose_spec.choose

theorem pair (l : D E) :
    (c.p l).comp c.i = l ∧ (c.q l).comp c.i = l ∧ c.p l + c.q l = c.W ∧
    rho (pull (c.p l)) ≤ rho (pull (c.q l)) ∧ (l = 0 → c.p l = 0 ∧ c.q l = c.W) :=
  (c.lifts l).choose_spec.choose_spec

def a := dr c.W c.dy.le
def r (l : D E) := dr (c.p l) c.dy.le
def s (l : D E) := dr (c.q l) c.dy.le

theorem a_ne : c.a ≠ 0 := fun e => c.nz ((dr_zero _ _).mp e)

theorem origin : c.r 0 = 0 ∧ c.s 0 = c.a := by
  obtain ⟨h,f⟩ := (c.pair 0).2.2.2.2 rfl
  exact ⟨(dr_zero _ _).mpr h,by rw [s,f,a]⟩

theorem order {l : D E} (n : l ≠ 0) : 1 ≤ c.r l ∧ c.r l ≤ c.s l := by
  have nz : c.r l ≠ 0 := by
    intro z
    have e := (c.pair l).1
    rw [(dr_zero _ _).mp z,LinearMap.zero_comp] at e
    exact n e.symm
  exact ⟨by omega,(c.pair l).2.2.2.1⟩

def baseLayer (j : ℕ) (x : E) := layer j (c.i x)

variable [Fintype E]

theorem average [Fintype (MatL X Y)] (g : MatL X Y → ℤ) (l : D E) :
    2 * walsh (g ∘ c.i) l = walsh g (c.p l) + walsh g (c.q l) := by
  simp only [walsh,Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Fintype.sum_of_injective c.i c.inj _ _ ?_ ?_
  · intro x n
    have e : c.W x ≠ 0 := by
      intro z
      exact n ⟨c.back x,c.right z⟩
    have k : c.p l x + c.q l x = 1 :=
      (DFunLike.congr_fun (c.pair l).2.2.1 x).trans ((binary_scalar _).resolve_left e)
    have flip : sign (c.p l x) + sign (c.q l x) = 0 :=
      (show ∀ u v : F, u+v = 1 → sign u + sign v = 0 by decide) _ _ k
    rw [← mul_add,flip,mul_zero]
  intro x
  rw [show c.p l (c.i x) = l x from DFunLike.congr_fun (c.pair l).1 x,
      show c.q l (c.i x) = l x from DFunLike.congr_fun (c.pair l).2.1 x,two_mul]

theorem tables (l : D E) :
    2 * walsh (c.baseLayer 1) l = Rect.singles (c.r l) + Rect.singles (c.s l) ∧
    2 * walsh (c.baseLayer 3) l = Rect.full (c.r l) + Rect.full (c.s l) := by
  obtain ⟨i,_⟩ := binary_size (MatL X Y)
  obtain ⟨a,b⟩ := three_four (c.p l) c.dx c.dy
  obtain ⟨u,v⟩ := three_four (c.q l) c.dx c.dy
  exact ⟨(c.average (layer 1) l).trans (congrArg₂ (· + ·) a u),
    (c.average (layer 3) l).trans (congrArg₂ (· + ·) b v)⟩

end Chart
end

-- LiftSignal
/-! The multiplicities of rank-one lifts are themselves Fourier coefficients. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

def mult (l : D E) := Rect.copies (c.r l) (c.s l)
def signal (x : E) := 6 * spike x + 2 * c.baseLayer 1 x - c.baseLayer 3 x

theorem mult_range (l : D E) : 0 ≤ c.mult l ∧ c.mult l ≤ 2 :=
  (show ∀ r s : Fin 4, 0 ≤ Rect.copies r s ∧ Rect.copies r s ≤ 2 by decide) _ _

omit [FiniteDimensional F Y] in
theorem zlayer (j : ℕ) (n : j ≠ 0) : c.baseLayer j 0 = 0 := by
  have z : rho (c.i 0) = 0 := (rho_zero _).mpr (map_zero _)
  rw [baseLayer,layer,z,ite_eq_right n.symm]

omit [FiniteDimensional F Y] in
theorem signal_zero : c.signal 0 = 6 := by
  rw [signal,c.zlayer 1 (by decide),c.zlayer 3 (by decide)]
  simp [spike]

omit [FiniteDimensional F Y] in
theorem signal_square (x : E) :
    c.signal x * c.signal x = 36 * spike x + 4 * c.baseLayer 1 x + c.baseLayer 3 x := by
  by_cases z : x = 0
  · rw [z,signal_zero,c.zlayer 1 (by decide),c.zlayer 3 (by decide)]
    simp [spike]
  simp only [signal,spike,ite_eq_right z,baseLayer,layer]
  split <;> split <;> first | decide | omega

variable [Fintype E]

theorem transform_signal (l : D E) :
    walsh c.signal l = 128*c.mult l - 1152*spike l := by
  have a : walsh c.signal l = 6 + 2 * walsh (c.baseLayer 1) l - walsh (c.baseLayer 3) l := by
    have z : ∑ x, spike x * sign (l x) = 1 :=
      (sum_spike fun x => sign (l x)).trans (by rw [map_zero]; decide)
    simp only [signal,walsh,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,← Finset.mul_sum,z,mul_one]
  have k : (2:ℤ) * (Rect.singles (c.r l) + Rect.singles (c.s l)) -
      (Rect.full (c.r l) + Rect.full (c.s l)) + 12 =
      256 * c.mult l - 2304 * spike l := by
    unfold mult spike
    by_cases z : l = 0
    · rw [z,c.origin.1,c.origin.2,ite_eq_left (rfl : (0:D E)=0)]
      exact (show ∀ j : Fin 4, j ≠ 0 → (2:ℤ)*(Rect.singles 0 + Rect.singles j) -
        (Rect.full 0 + Rect.full j) + 12 = 256 * Rect.copies 0 j - 2304 * 1 by decide) _ c.a_ne
    rw [ite_eq_right z]
    exact (show ∀ i j : Fin 4, 1 ≤ i → i ≤ j → (2:ℤ)*(Rect.singles i + Rect.singles j) -
        (Rect.full i + Rect.full j) + 12 = 256 * Rect.copies i j - 2304 * 0 by decide)
      _ _ (c.order z).1 (c.order z).2
  obtain ⟨b,d⟩ := c.tables l
  omega

theorem walsh_square (l : D E) :
    walsh c.signal l * walsh c.signal l =
    16384 * (c.mult l * c.mult l) + spike l * (1327104 - 294912 * c.mult l) := by
  rw [transform_signal,spike]
  have h := c.mult_range l
  have t : c.mult l = 0 ∨ c.mult l = 1 ∨ c.mult l = 2 := by omega
  rcases t with t|t|t <;> rw [t] <;> split <;> decide

end Chart
end

-- LiftMoments
/-! Multiplicity moments and collision bounds from Fourier inversion and Parseval. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

omit [Module F E] in
theorem spike_sum [Fintype E] : (∑ x : E, spike x) = 1 := by simp [spike]

variable [FiniteDimensional F E] [Fintype E] [Fintype (D E)]

theorem moments :
    (∑ l : E →ₗ[F] F, c.mult l) = 105 ∧
    (∑ l : E →ₗ[F] F, c.mult l * c.mult l) =
      (if c.a = 1 then 125 else if c.a = 2 then 111 else 105) := by
  have first := invert c.de c.signal 0
  have zz : sign 0 = 1 := by decide
  simp only [map_zero,zz,mul_one,transform_signal,Finset.sum_sub_distrib,← Finset.mul_sum,
    spike_sum,signal_zero] at first
  refine ⟨by omega,?_⟩
  have second := duality c.de c.signal c.signal
  simp only [walsh_square,signal_square,Finset.sum_add_distrib,← Finset.mul_sum,
    spike_sum,mul_one] at second
  rw [sum_spike (fun l => 1327104 - 294912 * c.mult l)] at second
  obtain ⟨u,v⟩ := c.tables 0
  rw [walsh_zero,c.origin.1,c.origin.2] at u v
  have z : c.mult 0 = Rect.copies 0 c.a := by rw [mult,c.origin.1,c.origin.2]
  rw [z] at second
  have nz := c.a_ne
  rcases four_ranks c.a with a|a|a|a
  · exact (nz a).elim
  all_goals
    rw [a] at u v second ⊢
    simp [Rect.singles,Rect.full,Rect.copies] at u v second ⊢
    omega

theorem count_le (P : Finset (D E)) :
    (∑ l ∈ P, Rect.copies (c.r l) (c.s l)) ≤ 105 := by
  apply le_trans _ c.moments.1.le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P)
    (fun l _ _ => (c.mult_range l).1)

theorem double_le (P : Finset (D E)) :
    (P.filter fun l => c.r l = 1 ∧ c.s l = 1).card ≤ 10 := by
  have eq (l : D E) : c.mult l * c.mult l - c.mult l =
      2 * (if c.r l = 1 ∧ c.s l = 1 then (1:ℤ) else 0) :=
    (show ∀ x y : Fin 4, Rect.copies x y * Rect.copies x y - Rect.copies x y =
      2 * (if x = 1 ∧ y = 1 then (1:ℤ) else 0) by decide) _ _
  have a := Finset.sum_congr (s₁:=Finset.univ) rfl fun l _ => eq l
  rw [Finset.sum_sub_distrib,c.moments.1,c.moments.2,← Finset.mul_sum,Finset.sum_boole] at a
  apply (Finset.card_le_card
    (Finset.filter_subset_filter (fun l => c.r l = 1 ∧ c.s l = 1) (Finset.subset_univ P))).trans
  split at a
  · omega
  split at a <;> omega

end Chart
end

-- RankProjection
/-! Rank bounds for a projection by a line, including the equality case for the two lifts. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable [FiniteDimensional F X] [FiniteDimensional F Y]

theorem drop_rank (g : MatL X Y) (p : MatL Y Z) (d : finrank F p.ker = 1) :
    rho (p.comp g) ≤ rho g ∧ rho g ≤ rho (p.comp g) + 1 := by
  have k : ((p.domRestrict g.range).ker.map g.range.subtype) ≤ p.ker := by
    rintro _ ⟨x,h,rfl⟩
    exact h
  have t := Submodule.finrank_mono k
  rw [Submodule.finrank_map_subtype_eq,d] at t
  have z := (p.domRestrict g.range).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at z
  unfold rho
  rw [LinearMap.range_comp]
  omega

omit [FiniteDimensional F Y] in
theorem kept_kernel (g : MatL X Y) (p : MatL Y Z) (e : rho g = rho (p.comp g)) :
    g.ker = (p.comp g).ker := by
  apply Submodule.eq_of_le_of_finrank_eq (LinearMap.ker_le_ker_comp g p)
  exact Nat.add_left_cancel (show rho g + finrank F g.ker =
      rho g + finrank F (p.comp g).ker from
    g.finrank_range_add_finrank_ker.trans (by
      rw [e]; exact (p.comp g).finrank_range_add_finrank_ker.symm))

theorem projected_ranks {u v : MatL X Y} {b : D X} {t : Y}
    (sum : u + v = b.smulRight t) (nb : b ≠ 0) (nt : t ≠ 0)
    {p : MatL Y Z} (kill : p t = 0) (d : finrank F p.ker = 1)
    (dim : finrank F X = 3) :
    rho (p.comp u) ≤ rho u ∧ rho (u.domRestrict b.ker) ≤ rho u ∧
    rho (u.domRestrict b.ker) ≤ 2 ∧ rho v ≤ rho (p.comp u)+1 ∧
    (rho u = 1 → rho v = 1 → rho (p.comp u) = 1 → rho (u.domRestrict b.ker) = 0) := by
  have eq : p.comp u = p.comp v := by
    apply LinearMap.ext
    intro x
    apply (add_zero_iff _ _).mp
    change p (u x) + p (v x) = _
    rw [← map_add,← LinearMap.add_apply,sum,LinearMap.smulRight_apply,map_smul,kill,smul_zero]
  have bound := (drop_rank v p d).2
  rw [← eq] at bound
  have kd : finrank F b.ker = 2 := by
    have := Dual.finrank_ker_add_one_of_ne_zero nb
    omega
  refine ⟨(drop_rank u p d).1, Submodule.finrank_mono (LinearMap.range_comp_le_range
    b.ker.subtype u), (LinearMap.finrank_range_le _).trans kd.le,bound,?_⟩
  intro ru rv rj
  have same := (kept_kernel u p (ru.trans rj.symm)).trans
    (show (p.comp u).ker = v.ker by rw [eq]; exact (kept_kernel v p (by rw [← eq,rj,rv])).symm)
  have le : u.ker ≤ b.ker := by
    intro x h
    have z : b x • t = 0 := by
      change b.smulRight t x = _
      rw [← sum,LinearMap.add_apply,LinearMap.mem_ker.mp h,
        LinearMap.mem_ker.mp (show x ∈ v.ker from same ▸ h),add_zero]
    exact LinearMap.mem_ker.mpr ((smul_eq_zero.mp z).resolve_right nt)
  have kr : u.ker = b.ker := by
    apply Submodule.eq_of_le_of_finrank_eq le
    have a := u.finrank_range_add_finrank_ker
    unfold rho at ru
    omega
  rw [rho_zero]
  apply LinearMap.ext
  intro x
  exact LinearMap.mem_ker.mp (show x.val ∈ u.ker by rw [kr]; exact x.property)
end

-- SmallRectangles
/-! Embedding the two smaller rectangles and restricting their dual frequencies. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

def pre (p : MatL X Z) : MatL (MatL Z Y) (MatL X Y) where
  toFun x := x.comp p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def post (b : D Y) : MatL (MatL X b.ker) (MatL X Y) where
  toFun x := b.ker.subtype.comp x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pre_inj {p : MatL X Z} (sur : Function.Surjective p) :
    Function.Injective (pre (Y:=Y) p) := by
  intro u v e
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := sur x
  exact DFunLike.congr_fun e y

theorem post_inj (b : D Y) : Function.Injective (post (X:=X) b) := by
  intro u v e
  exact LinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun e x)

theorem pre_rho {p : MatL X Z} (sur : Function.Surjective p) (x : MatL Z Y) :
    rho (pre p x) = rho x := by
  change finrank F (x.comp p).range = _
  rw [LinearMap.range_comp_of_range_eq_top x (LinearMap.range_eq_top.mpr sur)]

theorem post_rho (b : D Y) (x : MatL X b.ker) : rho (post b x) = rho x := by
  change finrank F (b.ker.subtype.comp x).range = _
  rw [LinearMap.range_comp,Submodule.finrank_map_subtype_eq]

theorem post_iff (b : D Y) (x : MatL X Y) :
    x ∈ (post b).range ↔ ∀ t, b (x t) = 0 := by
  constructor
  · rintro ⟨y,rfl⟩ t
    exact LinearMap.mem_ker.mp (y t).property
  intro h
  exact ⟨x.codRestrict b.ker (fun t => LinearMap.mem_ker.mpr (h t)),rfl⟩

variable [FiniteDimensional F X]

theorem pull_pre [FiniteDimensional F Z] (p : MatL X Z) (l : D (MatL X Y)) :
    pull (l.comp (pre p)) = p.comp (pull l) := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F Z).injective
  apply LinearMap.ext
  intro b
  change b (pull _ y) = b (p (pull l y))
  rw [pull_apply,← LinearMap.comp_apply, pull_apply]
  rfl

theorem pull_post (b : D Y) (l : D (MatL X Y)) :
    pull (l.comp (post b)) = (pull l).domRestrict b.ker := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F X).injective
  apply LinearMap.ext
  intro f
  change f (pull _ y) = f (pull l y.val)
  rw [pull_apply,pull_apply]
  rfl

theorem pull_add (l k : D (MatL X Y)) : pull (l+k) = pull l + pull k := by
  apply LinearMap.ext
  intro y
  apply (Module.evalEquiv F X).injective
  apply LinearMap.ext
  intro f
  change f (pull _ y) = f (pull l y + pull k y)
  rw [map_add,pull_apply,pull_apply,pull_apply]
  rfl

namespace Chart
variable (c : Chart E X Y)

def window (j : MatL Z (MatL X Y)) (n : ℕ) (x : E) :=
  if c.i x ∈ j.range then c.baseLayer n x else 0

omit [FiniteDimensional F X] in
theorem restrict_window [Fintype E] [Fintype Z] {j : MatL Z (MatL X Y)}
    (inj : Function.Injective j) (inside : ∀ z, c.W (j z) = 0) (n : ℕ)
    (l : D E) (f : D (MatL X Y)) (ext : f.comp c.i = l) :
    walsh (c.window j n) l = walsh (fun z => layer n (j z)) (f.comp j) := by
  have eq (z) := c.right (inside z)
  let a := c.back.comp j
  have mem (z) : c.i (a z) = j z := eq z
  have ai : Function.Injective a := by
    intro x y e
    apply inj
    rw [← mem,← mem,e]
  symm
  apply Fintype.sum_of_injective a ai
  · intro x off
    have h : c.i x ∉ j.range := by
      rintro ⟨y,t⟩
      exact off ⟨y,c.inj ((mem y).trans t)⟩
    rw [window,ite_eq_right h,zero_mul]
  intro z
  have ext' : l (a z) = f (j z) := by rw [← ext,LinearMap.comp_apply,mem]
  rw [window,baseLayer,mem,ite_eq_left (show j z ∈ j.range from ⟨z,rfl⟩),ext']
  rfl

end Chart
end

-- RankOneCuts
/-! The two projected ranks for a rank-one equation. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

structure Cut (c : Chart E X Y) where
  t : X
  b : D Y
  nt : t ≠ 0
  nb : b ≠ 0
  eq : c.W = probeL b t

theorem cut_exists (one : c.a = 1) : Nonempty (Cut c) := by
  have r : rho (pull c.W) = 1 := congrArg Fin.val one
  obtain ⟨b,t,m,n,e⟩ := atom_of_rank r
  exact ⟨⟨t,b,n,m,pull_ext (by rw [pull_probe,e])⟩⟩

namespace Cut
variable {c} (w : Cut c)

abbrev axis := Submodule.span F {w.t}
abbrev proj := w.axis.mkQ

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem kill : w.proj w.t = 0 := by
  apply LinearMap.mem_ker.mp
  rw [proj,Submodule.ker_mkQ]
  exact Submodule.subset_span (Set.mem_singleton _)

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem drop_one : finrank F w.proj.ker = 1 := by
  rw [proj,Submodule.ker_mkQ,axis,finrank_span_singleton w.nt]

omit [FiniteDimensional F Y] in
theorem input_dim : finrank F (X ⧸ w.axis) = 3 := by
  have u := w.proj.finrank_range_add_finrank_ker
  rw [w.drop_one,LinearMap.range_eq_top.mpr w.axis.mkQ_surjective,finrank_top,c.dx] at u
  omega

omit [FiniteDimensional F X] in
theorem output_dim : finrank F w.b.ker = 2 := by
  have t := Dual.finrank_ker_add_one_of_ne_zero w.nb
  rw [c.dy] at t
  omega

def j (l : D E) := dr ((c.p l).comp (pre w.proj)) c.dy.le
def k (l : D E) := dr ((c.p l).comp (post w.b))
  (w.output_dim.le.trans (by decide : 2 ≤ 3))

theorem at_zero : w.j 0 = 0 ∧ w.k 0 = 0 := by
  have z := ((c.pair 0).2.2.2.2 rfl).1
  constructor <;> apply (dr_zero _ _).mpr <;> rw [z,LinearMap.zero_comp]

theorem legal {l : D E} (ne : l ≠ 0) : Rect.legal c.a (c.r l) (c.s l) (w.j l) (w.k l) := by
  refine ⟨(c.order ne).1,(c.order ne).2,fun _ => ?_⟩
  have e : pull (c.p l) + pull (c.q l) = w.b.smulRight w.t := by
    rw [← pull_add,(c.pair l).2.2.1,w.eq,pull_probe]
  have u := projected_ranks e w.nb w.nt w.kill w.drop_one c.dy
  have r : (c.r l).val = rho (pull (c.p l)) := rfl
  have s : (c.s l).val = rho (pull (c.q l)) := rfl
  have a : (w.j l).val = rho (w.proj.comp (pull (c.p l))) := by
    unfold j dr; simp only [pull_pre]
  have d : (w.k l).val = rho ((pull (c.p l)).domRestrict w.b.ker) := by
    unfold k dr; simp only [pull_post]
  rw [← r,← s,← a,← d] at u
  exact ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1,
    fun r1 s1 j1 => Fin.ext (u.2.2.2.2 (congrArg Fin.val r1) (congrArg Fin.val s1)
      (congrArg Fin.val j1))⟩

end Cut

end Chart
end

-- WindowData
/-! The extra weights when the equation itself has rank one. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

variable [Fintype E]

structure Extras (c : Chart E X Y) where
  j : D E → Fin 4
  k : D E → Fin 4
  sq : E → ℤ
  low : E → ℤ
  z : j 0 = 0 ∧ k 0 = 0
  legal : ∀ l, l ≠ 0 → Rect.legal c.a (c.r l) (c.s l) (j l) (k l)
  bound : ∀ x, sq x = 0 ∨ sq x = c.baseLayer 3 x
  only_low : ∀ x, low x = 0 ∨ low x = c.baseLayer 1 x
  sf : c.a = 1 → ∀ l, walsh sq l = Rect.square (j l)
  lf : c.a = 1 → ∀ l, walsh low l = Rect.narrow (k l)
  test : c.a = 1 → ∀ (x : E) (f : D X) (y : Y), f ≠ 0 → y ≠ 0 → c.i x = f.smulRight y →
    low x = if pull c.W y = 0 then 1 else 0

def Cut.extras {c : Chart E X Y} (w : Cut c) : Extras c where
  j := w.j
  k := w.k
  sq := c.window (pre w.proj) 3
  low := c.window (post w.b) 1
  z := w.at_zero
  legal := fun _ n => w.legal n
  bound x := by unfold window; split <;> simp
  only_low x := by unfold window; split <;> simp
  sf _ l := by
    obtain ⟨inst,_⟩ := binary_size (MatL (X ⧸ w.axis) Y)
    have sub (z : MatL (X ⧸ w.axis) Y) : c.W (pre w.proj z) = 0 := by
      rw [w.eq]
      change w.b (z (w.proj w.t)) = 0
      rw [w.kill,map_zero,map_zero]
    rw [c.restrict_window (pre_inj w.axis.mkQ_surjective) sub 3 l _ (c.pair l).1]
    have e (z : MatL (X ⧸ w.axis) Y) : layer 3 (pre w.proj z) = layer 3 z := by
      unfold layer
      rw [pre_rho w.axis.mkQ_surjective]
    simp_rw [e]
    exact three_three _ w.input_dim c.dy
  lf _ l := by
    obtain ⟨inst,_⟩ := binary_size (MatL X w.b.ker)
    have sub (z : MatL X w.b.ker) : c.W (post w.b z) = 0 := by
      rw [w.eq]
      exact LinearMap.mem_ker.mp (z w.t).property
    rw [c.restrict_window (post_inj _) sub 1 l _ (c.pair l).1]
    have e (z : MatL X w.b.ker) : layer 1 (post w.b z) = layer 1 z := by
      unfold layer
      rw [post_rho]
    simp_rw [e]
    exact two_four _ c.dx w.output_dim
  test _ x f y nf ny e := by
    have iff : c.i x ∈ (post w.b).range ↔ pull c.W y = 0 := by
      rw [post_iff,w.eq,pull_probe,LinearMap.smulRight_apply,smul_eq_zero,or_iff_left w.nt]
      constructor
      · intro h
        obtain ⟨t,a⟩ := hits nf
        specialize h t
        rwa [e,LinearMap.smulRight_apply,a,one_smul] at h
      intro h t
      rw [e,LinearMap.smulRight_apply,map_smul,h,smul_zero]
    simp only [window,iff]
    simp [baseLayer,layer,e,atom_rho nf ny]

theorem has_extras : Nonempty (Extras c) := by
  by_cases h : c.a = 1
  · obtain ⟨w⟩ := c.cut_exists h
    exact ⟨w.extras⟩
  exact ⟨⟨0,0,0,0,⟨rfl,rfl⟩,fun _ n =>
    ⟨(c.order n).1,(c.order n).2,fun e => (h e).elim⟩,fun _ => Or.inl rfl,
    fun _ => Or.inl rfl,fun e => (h e).elim,fun e => (h e).elim,fun e => (h e).elim⟩⟩

end Chart
end

-- RectangleWeights
/-! Building the two weighted functions and their simultaneous obstruction. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

namespace Extras
variable {c} [Fintype E] (d : Extras c)

def heavy (x : E) : ℤ :=
  if c.a = 1 then 2 * c.baseLayer 3 x + d.sq x else 3 * c.baseLayer 3 x

def addend (x : E) : ℤ :=
  if c.a = 1 then 2 * c.baseLayer 1 x + 5 * d.low x else 10 * c.baseLayer 1 x

def combined (x : E) := d.heavy x + d.addend x

theorem support (x : E) :
    (0 ≤ d.heavy x ∧ d.heavy x ≤ 3) ∧ (d.heavy x ≠ 0 → rho (c.i x) = 3) := by
  have b := d.bound x
  unfold heavy
  simp only [baseLayer,layer] at b ⊢
  split at b <;> split <;> omega

theorem outside {x : E} (n : rho (c.i x) ≠ 1) : d.addend x = 0 := by
  have e : c.baseLayer 1 x = 0 := ite_eq_right n
  have h := d.only_low x
  rw [e] at h
  simp [addend,e,h.elim id id]

theorem line (x : E) (f : D X) (y : Y) (nf : f ≠ 0) (ny : y ≠ 0)
    (e : c.i x = f.smulRight y) :
    d.addend x = if c.a = 1 then (if pull c.W y = 0 then 7 else 2) else 10 := by
  have z : c.baseLayer 1 x = 1 := by simp [baseLayer,layer,e,atom_rho nf ny]
  rw [addend,z]
  split
  next h =>
    rw [d.test h x f y nf ny e]
    split <;> decide
  rfl

theorem first (l : D E) :
    2 * walsh d.heavy l = Rect.dualH c.a (c.r l) (c.s l) (d.j l) := by
  have a := (c.tables l).2
  by_cases z : c.a = 1
  · have b := d.sf z l
    simp only [walsh] at a b
    simp only [Rect.dualH,ite_eq_left z,walsh,heavy,add_mul,mul_assoc,
      Finset.sum_add_distrib,← Finset.mul_sum]
    omega
  simp only [walsh] at a
  simp only [Rect.dualH,ite_eq_right z,walsh,heavy,mul_assoc,← Finset.mul_sum]
  omega

theorem both (l : D E) :
    2 * walsh d.combined l = Rect.dualTotal c.a (c.r l) (c.s l) (d.j l) (d.k l) := by
  have e : walsh d.combined l = walsh d.heavy l + walsh d.addend l := by
    simp only [combined,walsh,add_mul,Finset.sum_add_distrib]
  rw [e,mul_add,d.first,Rect.dualTotal]
  congr 1
  have a := (c.tables l).1
  by_cases z : c.a = 1
  · have b := d.lf z l
    simp only [walsh] at a b
    simp only [ite_eq_left z,walsh,addend,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
    omega
  simp only [walsh] at a
  simp only [ite_eq_right z,walsh,addend,mul_assoc,← Finset.mul_sum]
  omega

def witness [FiniteDimensional F E] (rank : E → ℕ) (e : ∀ x, rank x = rho (c.i x)) :
    Rectangle rank where
  a := c.a
  nz := c.a_ne
  h := d.heavy
  H := d.combined
  small x := (d.support x).1
  full x n := (e x).trans ((d.support x).2 n)
  r := c.r
  s := c.s
  j := d.j
  k := d.k
  origin := ⟨c.origin.1,c.origin.2,d.z⟩
  ranks := d.legal
  first := d.first
  both := d.both
  count P := by
    obtain ⟨inst,_⟩ := binary_size (D E)
    exact c.count_le P
  double P := by
    obtain ⟨inst,_⟩ := binary_size (D E)
    exact (c.double_le P).trans (by decide)

end Extras

end Chart
end

-- ImageGroups
/-! The dimension and weight of every fixed-image group inside a rectangular hyperplane. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

def group (y : Y) : Submodule F E :=
  ((LinearMap.smulRightₗ.flip y : D X →ₗ[F] MatL X Y).range).comap c.i

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem mem_group {y : Y} {x : E} : x ∈ c.group y ↔ ∃ b : D X, b.smulRight y = c.i x := Iff.rfl

omit [FiniteDimensional F Y] in
theorem group_dim (y : Y) (ny : y ≠ 0) :
    finrank F (c.group y) = if pull c.W y = 0 then 4 else 3 := by
  let T : MatL (D X) (MatL X Y) := LinearMap.smulRightₗ.flip y
  let g := c.W.comp T
  let j := (c.back.comp T).domRestrict g.ker
  have er (b : g.ker) : c.i (j b) = T b.val := c.right (LinearMap.mem_ker.mp b.property)
  have inj : Function.Injective j := by
    intro b f e
    have eq : b.val.smulRight y = f.val.smulRight y := (er b).symm.trans
      ((congrArg c.i e).trans (er f))
    exact Subtype.ext (LinearMap.ext fun x => smul_left_injective F ny (DFunLike.congr_fun eq x))
  have im : j.range = c.group y := by
    apply le_antisymm
    · rintro _ ⟨b,rfl⟩
      exact (c.mem_group).mpr ⟨b.val,(er b).symm⟩
    intro x h
    obtain ⟨b,eq⟩ := c.mem_group.mp h
    have m : b ∈ g.ker := LinearMap.mem_ker.mpr ((congrArg c.W eq).trans (c.on_image x))
    exact ⟨⟨b,m⟩,c.inj ((er _).trans eq)⟩
  have u : g = Module.evalEquiv F X (pull c.W y) :=
    LinearMap.ext fun b => (pull_apply c.W y b).symm
  rw [← im,LinearMap.finrank_range_of_inj inj]
  split
  next h => rw [u,h,map_zero,LinearMap.ker_zero,finrank_top,finrank_linearMap_self,c.dx]
  next h =>
    have nz : g ≠ 0 := by rw [u]; exact (map_ne_zero_iff _ (Module.evalEquiv F X).injective).mpr h
    have t := Dual.finrank_ker_add_one_of_ne_zero nz
    rw [finrank_linearMap_self,c.dx] at t
    omega

def coeff (y : Y) : ℤ := if c.a = 1 then (if pull c.W y = 0 then 7 else 2) else 10

theorem coeff_pos (y : Y) : 0 ≤ c.coeff y := by unfold coeff; split <;> first | decide | split <;> decide

theorem sum_groups [Fintype E] (d : Extras c) (z : Fin 7 ≃ {y : Y // y ≠ 0})
    (x : E) (nx : x ≠ 0) :
    d.addend x = ∑ i, if x ∈ c.group (z i).val then c.coeff (z i).val else 0 := by
  have ne : c.i x ≠ 0 := (map_ne_zero_iff _ c.inj).mpr nx
  have nz (i) (b : D X) (e : b.smulRight (z i).val = c.i x) : b ≠ 0 :=
    fun a => ne (e.symm.trans ((atom_zero _ _).mpr (Or.inl a)))
  by_cases h : rho (c.i x) = 1
  · obtain ⟨f,y,n,m,e⟩ := atom_of_rank h
    obtain ⟨i,zi⟩ := z.surjective ⟨y,m⟩
    have eq : (z i).val = y := congrArg Subtype.val zi
    subst y
    have t : x ∈ c.group (z i).val := c.mem_group.mpr ⟨f,e⟩
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),ite_eq_left t]
    · exact d.line _ _ _ n (z i).property e.symm
    intro j _ nj
    refine ite_eq_right fun w => ?_
    obtain ⟨b,u⟩ := c.mem_group.mp w
    exact nj (z.injective (Subtype.ext (smul_unique (nz j b u) (z j).property
      (u.trans e.symm)).2))
  rw [d.outside h]
  symm
  refine Finset.sum_eq_zero fun i _ => ite_eq_right fun t => ?_
  obtain ⟨b,u⟩ := c.mem_group.mp t
  exact h (u ▸ atom_rho (nz i b u) (z i).property)

end Chart
end

-- GroupCredit
/-! Counting the seven groups, with their exact aggregate contribution to the weighted length. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

variable {E : Type} [AddCommGroup E] [Module F E]

namespace Chart
variable [FiniteDimensional F X] [FiniteDimensional F Y] (c : Chart E X Y)

theorem seven (dim : finrank F Y = 3) : Nonempty (Fin 7 ≃ {y : Y // y ≠ 0}) := by
  obtain ⟨i,_⟩ := binary_size Y
  have e := pts_count (X:=Y)
  rw [dim] at e
  have n : Fintype.card {y : Y // y ≠ 0} = 7 := by
    rw [Fintype.card_subtype]
    change (pts Y).card = 7
    omega
  exact ⟨(Fintype.equivFinOfCardEq n).symm⟩

theorem count_kernel (z : Fin 7 ≃ {y : Y // y ≠ 0}) :
    (∑ i, if pull c.W (z i).val = 0 then (1:ℤ) else 0) =
      (2:ℤ)^(3-c.a.val) - 1 := by
  let K := (pull c.W).ker
  obtain ⟨inst,_⟩ := binary_size K
  let A := Finset.univ.filter (fun i => pull c.W (z i).val = 0)
  have bij : A.card = (pts K).card := by
    apply Finset.card_bij
      (fun i m => (⟨(z i).val, LinearMap.mem_ker.mpr (Finset.mem_filter.mp m).2⟩ : K))
    · exact fun i _ => mem_pts.mpr fun h => (z i).property (congrArg Subtype.val h)
    · intro i mi j mj e
      exact z.injective (Subtype.ext (congrArg (fun x : K => x.val) e))
    intro x hx
    have n : x.val ≠ 0 := fun u => mem_pts.mp hx (Subtype.ext u)
    obtain ⟨i,hi⟩ := z.surjective ⟨x.val,n⟩
    have eq : (z i).val = x.val := congrArg Subtype.val hi
    have m : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [eq]; exact LinearMap.mem_ker.mp x.property⟩
    exact ⟨i,m,Subtype.ext eq⟩
  have k : finrank F K = 3 - c.a.val := by
    have t := (pull c.W).finrank_range_add_finrank_ker
    change c.a.val + finrank F K = _ at t
    rw [c.dy] at t
    omega
  have e := pts_count (X:=K)
  rw [k] at e
  rw [Finset.sum_boole]
  change (A.card : ℤ) = _
  rw [bij,← Nat.cast_ofNat (R:=ℤ) (n:=2),← Nat.cast_pow,← e]
  omega

theorem credit_sum (z : Fin 7 ≃ {y : Y // y ≠ 0}) :
    (∑ i, c.coeff (z i).val * (if finrank F (c.group (z i).val) = 4 then (232:ℤ) else 108)) =
      Rect.credit c.a := by
  let A : ℤ := if c.a = 1 then 216 else 1080
  let B : ℤ := if c.a = 1 then 1408 else 1240
  have val (i : Fin 7) :
      c.coeff (z i).val * (if finrank F (c.group (z i).val) = 4 then (232:ℤ) else 108) =
      A + B * (if pull c.W (z i).val = 0 then 1 else 0) := by
    rw [c.group_dim _ (z i).property,coeff]
    unfold A B
    by_cases e : c.a = 1 <;> by_cases t : pull c.W (z i).val = 0 <;> simp [e,t]
  simp_rw [val]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,
    ← Finset.mul_sum,c.count_kernel]
  unfold A B
  have n := c.a_ne
  rcases four_ranks c.a with a|a|a|a
  · contradiction
  all_goals rw [a]; decide

end Chart
end

-- AmbientModel
/-! The rank-preserving compression of the original four-by-four matrix subspace. -/
section
variable {X Y Z : Type} [AddCommGroup X] [Module F X]
  [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]

abbrev Out (U : Space) := (pairOn (orth (rev U))).ker

theorem out_dim (U : Space) : finrank F (Out U) = height U := by
  have e := pair_dim (orth (rev U))
  have u := dims (rev U)
  exact Nat.add_right_cancel (e.trans u.symm)

theorem image_three (U : Space) (d : finrank F U = 11) (h : height U ≤ 3) :
    finrank F (Out U) = 3 := by
  have w : width U ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
  have e := (rectangle U).trans (Nat.mul_le_mul_right _ w)
  rw [out_dim]
  omega

theorem values (U : Space) (x : U) (t : V) : mv x.val t ∈ Out U := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro z
  exact (Submodule.mem_dualAnnihilator _).mp (annihilates x.property t) _ z.property

def compress (U : Space) : MatL U (MatL V (Out U)) where
  toFun x := ((evaluate U).flip x).codRestrict (Out U) (values U x)
  map_add' x y := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact map_add (evaluate U v) x y
  map_smul' a x := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact map_smul (evaluate U v) a x

theorem compress_inj (U : Space) : Function.Injective (compress U) := by
  intro x y e
  apply Subtype.ext
  ext i j
  have a : mv x.val (unit j) = mv y.val (unit j) :=
    congrArg (fun z : Out U => z.val) (DFunLike.congr_fun e (unit j))
  rw [Costing.entry,Costing.entry] at a
  exact congrFun a i

theorem compress_rank (U : Space) (x : U) :
    rk x.val = rho (compress U x) := by
  have eq : (compress U x).ker = orth (lineOf x.val) := by
    ext y
    rw [LinearMap.mem_ker,mem_orth]
    have h : compress U x y = 0 ↔ mv x.val y = 0 := by
      constructor
      · intro m
        exact congrArg (fun z : Out U => z.val) m
      intro m
      apply Subtype.ext
      exact m
    rw [h]
    constructor
    · intro t z m
      rcases on_line m with rfl|rfl
      · ext; simp [mv]
      exact t
    exact fun f => f _ (mem_line _)
  have t := (compress U x).finrank_range_add_finrank_ker
  rw [eq,vdim] at t
  exact Nat.add_right_cancel ((dims (lineOf x.val)).trans t.symm)

theorem compress_thin (U : Space) {y : Out U} (n : y ≠ 0) (G : Space)
    (h : ∀ x ∈ G, ∃ v : U, v.val = x ∧ ∃ b : D V, b.smulRight y = compress U v) :
    height G ≤ 1 := by
  have nz : y.val ≠ 0 := fun k => n (Subtype.ext k)
  apply (height_le (P:=Submodule.span F {y.val}) _).trans_eq (finrank_span_singleton nz)
  intro x m t
  obtain ⟨v,rfl,b,e⟩ := h x m
  have q : mv v.val t = b t • y.val := by
    exact congrArg (fun z : Out U => z.val) (DFunLike.congr_fun e.symm t)
  exact Submodule.mem_span_singleton.mpr ⟨_,q.symm⟩
end

end Audit43.Binary.Eight.Geo
end

-- RealizeShapes
/-! Construction of Shapes for all eleven-dimensional matrix spaces of height at most three. -/
noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Geo
open scoped Classical

theorem shapes : Shapes := by
  intro U inst dim ht
  obtain ⟨c,i⟩ := Geo.Chart.exists_chart (compress U) (compress_inj U) dim vdim
    (image_three U dim ht)
  obtain ⟨d⟩ := c.has_extras
  obtain ⟨z⟩ := Geo.Chart.seven c.dy
  have r (x : U) : rk x.val = rho (c.i x) := by rw [i]; exact compress_rank U x
  let G (j : Fin 7) := (c.group (z j).val).map U.subtype
  have size (j) : finrank F (G j) = finrank F (c.group (z j).val) :=
    Submodule.finrank_map_subtype_eq _ _
  refine ⟨⟨d.witness (fun x : U => rk x.val) r,G,fun j => c.coeff (z j).val,
    fun j => U.map_subtype_le _,?_,?_,fun j => c.coeff_pos _,?_,?_⟩⟩
  · intro j
    apply compress_thin U (z j).property
    rintro _ ⟨x,h,rfl⟩
    exact ⟨x,rfl,by rw [← i]; exact c.mem_group.mp h⟩
  · intro j
    rw [size,c.group_dim _ (z j).property]
    split <;> simp
  · change Rect.credit c.a ≤ _
    simp only [allowance,size]
    exact (c.credit_sum z).symm.le
  intro x n
  change d.combined x - d.heavy x = _
  rw [Chart.Extras.combined,add_sub_cancel_left,
    c.sum_groups d z x (fun e => n (congrArg (fun t : U => t.val) e))]
  apply Finset.sum_congr rfl
  intro j _
  have eq : x.val ∈ G j ↔ x ∈ c.group (z j).val := by
    constructor
    · rintro ⟨y,h,e⟩
      exact (show y = x from Subtype.ext e) ▸ h
    exact fun h => ⟨x,h,rfl⟩
  simp only [eq]

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}

/-- Equation (92) under the stated support and minimum-weight conditions. -/
theorem Setup.ten (f : Setup a b c u v) (low : MinimumEight a) :
    finrank F (away a (supp b (ruling u v))) = 10 ∧
    finrank F (away c (supp b (ruling u v))) = 10 :=
  f.ten_each low shapes

end Audit43.Binary.Eight
end

noncomputable section
namespace Audit43.Binary.Eight
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

-- TenKernels
/-! A short rank-two test with only a plane disjoint in the ruling saturates its other neighbour. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {H G Z : Space} {s p q : Finset I} {x y z : M} {u v w : V}

abbrev nullPlane (x : M) := orth (lineOf x)

structure Short (b c : M →ₗ[F] (I → F)) (u v : V) (x : M) : Prop where
  mem : x ∈ neighbour b c u v
  rank : rk x = 2
  size : weight c x ≤ 10

structure TightTwo (b c : M →ₗ[F] (I → F)) (u v : V) (x : M) : Prop extends Short b c u v x where
  small : finrank F (hidden b c u x) = 2

theorem Short.nz (m : Short b c u v x) : x ≠ 0 := by
  intro h
  have t := m.rank
  rw [h] at t
  have z : lineOf 0 = ⊥ := by simp [lineOf]
  have bot : orth (lineOf 0) = ⊤ := by
    rw [z]
    refine eq_top_iff.mpr fun y _ => mem_orth.mpr fun w n => ?_
    rw [show w = 0 from n]
    ext; simp [mv]
  have p := dims (lineOf 0)
  rw [bot,finrank_top,vdim] at p
  unfold rk at t
  omega

theorem Short.dim (m : Short b c u v x) : finrank F (nullPlane x) = 2 := by
  have t := dims (lineOf x)
  rw [show width (lineOf x) = 2 from m.rank] at t
  unfold nullPlane
  omega

theorem Setup.saturates (f : Setup a b c u v) (m : TightTwo b c u v x) :
    weight c x = 10 ∧ finrank F (away a (supp c x)) = 8 := by
  have charge := f.mask_bound m.mem
  have eq := exact_charge_right f.exact.cycle.cycle (fits c x)
  rw [height_line,m.rank] at eq
  have h := test_budget f.exact x
  dsimp only at h
  rw [m.rank] at h
  have p := m.small
  have q := m.size
  constructor <;> omega

theorem pack_columns (H : Space) (x : M) :
    x ∈ (pack H).range ↔ ∀ j : Fin 4, (fun i => x i j) ∈ orth H := by
  constructor
  · rintro ⟨v,rfl⟩ j
    exact (v j).property
  exact fun g => ⟨fun j => ⟨_,g j⟩,rfl⟩

theorem Setup.all_columns (f : Setup a b c u v) (m : TightTwo b c u v x) :
    away a (supp c x) = (pack (lineOf x)).range := by
  have sm := packed_off f.exact.cycle.cycle (fits c x)
  apply Submodule.eq_of_le_of_finrank_eq sm
  apply le_antisymm (Submodule.finrank_mono sm)
  apply le_trans (LinearMap.finrank_range_le _)
  rw [(f.saturates m).2]
  simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  rw [show finrank F (orth (lineOf x)) = 2 from m.dim]

theorem Setup.same_kernel (f : Setup a b c u v)
    (m : TightTwo b c u v x) (n : TightTwo b c u v y) (k : nullPlane x = nullPlane y) :
    away a (supp c x) = away a (supp c y) := by
  rw [f.all_columns m,f.all_columns n]
  ext z
  rw [pack_columns,pack_columns]
  unfold nullPlane at k
  rw [k]
end

-- NoSharedKernel
/-! Two saturated rank-two tests cannot have the same kernel. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {H G Z : Space} {s p q : Finset I} {x y z : M} {u v w : V}

omit [Fintype I] in
theorem nineteen (h : Profile23 a) : Plane19 a := by
  intro v n
  exact ⟨fun P d s fit => le_trans (by decide : 19 ≤ 23) ((h v n).1.1 P d s fit),
    fun P d s fit => le_trans (by decide : 19 ≤ 23) ((h v n).2.1 P d s fit)⟩

theorem need_fifteen (low : MinimumEight c) (fit : Fits c G s)
    (d : finrank F G = 3) (hx : x ∈ G) (hy : y ∈ G) (ne : x ≠ y)
    (wx : weight c x = 10) (wy : weight c y = 10) : 15 ≤ s.card := by
  let S : Finset M := Finset.univ.filter fun t => t ∈ G
  have large : S.card = 8 := by
    obtain ⟨inst,h⟩ := binary_size G
    rw [d,Fintype.card_subtype] at h
    exact h
  have small : ({0,x,y,x+y} : Finset M).card ≤ 4 := by
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨z,m,t⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt
    (show 4 < S.card by omega))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at t
  have cap := triple_hits (fit x hx) (fit y hy) (fit z (Finset.mem_filter.mp m).2)
  have a₁ := weight_low low t.1
  have a₂ := weight_low low (show x+y ≠ 0 from (add_zero_iff x y).not.mpr ne)
  have a₃ := weight_low low ((add_zero_iff x z).not.mpr (Ne.symm t.2.1))
  have a₄ := weight_low low ((add_zero_iff y z).not.mpr (Ne.symm t.2.2.1))
  have a₅ := weight_low low ((add_zero_iff (x+y) z).not.mpr (Ne.symm t.2.2.2))
  omega

theorem Setup.distinct (f : Setup a b c u v)
    (m : TightTwo b c u v x) (n : TightTwo b c u v y) (k : nullPlane x = nullPlane y) :
    x = y := by
  by_contra ne
  let L := away a (supp c x)
  have l : L = away a (supp c y) := f.same_kernel m n k
  have fitx : Fits a L (supp c x)ᶜ := off_fit _ _
  have fity : Fits a L (supp c y)ᶜ := l.symm ▸ off_fit _ _
  obtain ⟨wx,d⟩ := f.saturates m
  change finrank F L = 8 at d
  have wy := (f.saturates n).1
  have d₁ := behind f.exact fitx (fits c x) (fun _ h j => Finset.mem_compl.mp h j)
  change height L + rk x ≤ 4 at d₁
  rw [m.rank] at d₁
  have bound : width L ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
  have t := rectangle L
  have ht : height L = 2 := by have := t.trans (Nat.mul_le_mul_right _ bound); omega
  rw [ht] at t
  have wd : width L = 4 := by omega
  let R := a.domRestrict L
  let p := Finset.univ.filter fun i => ∃ z, R z i ≠ 0
  have act : IsSupport R p := fun i => by simp [p]
  have inside : Fits a L p := fun z hz => on_actual act ⟨z,hz⟩
  have tx : x ∈ away c p := by
    apply away_iff.mpr
    intro i h
    obtain ⟨z,hz⟩ := (act i).mp h
    exact miss (fun j => hz (fitx z.val z.property i (by simpa using j)))
  have ty : y ∈ away c p := by
    apply away_iff.mpr
    intro i h
    obtain ⟨z,hz⟩ := (act i).mp h
    exact miss (fun j => hz (fity z.val z.property i (by simpa using j)))
  have cost := pay_pair f.exact.cycle act (retain_cost L (by omega))
  have eq := exact_charge_right f.exact inside
  have narrow := behind f.exact inside (off_fit c p) (fun _ h j => Finset.mem_compl.mp j h)
  have fit := off_fit c p
  have pair := pair_hits (fit x tx) (fit y ty)
  have z := weight_low f.low ((add_zero_iff _ _).not.mpr ne)
  have cap := f.card
  have sc := Finset.card_compl p
  have block := (automatic_four f.exact cap (nineteen f.pa) (nineteen f.pb) (nineteen f.pc)).2.2
  have lim : finrank F (away c p) ≤ 3 := by
    by_contra! no
    have := (block _ _ fit (by omega) no).1
    omega
  have := need_fifteen f.low fit (by omega) tx ty ne wx wy
  omega
end

-- DisjointTen
/-! Pairwise complementary kernel planes use disjoint ten-position sets. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {H G Z : Space} {s p q : Finset I} {x y z : M} {u v w : V}

namespace Setup
variable (f : Setup a b c u v) (ind : IndependentPairs a b)
include f ind

theorem disjoint_tens (m : TightTwo b c u v x) (n : TightTwo b c u v y)
    (d : Disjoint (nullPlane x) (nullPlane y)) : Disjoint (supp c x) (supp c y) := by
  let G := away a (supp c x)
  let H := away a (supp c y)
  have g : Disjoint G H := by
    apply Submodule.disjoint_def.mpr
    intro z mx my
    unfold G at mx
    unfold H at my
    rw [f.all_columns m,pack_columns] at mx
    rw [f.all_columns n,pack_columns] at my
    ext i j
    exact congrFun (Submodule.disjoint_def.mp d _ (mx j) (my j)) i
  have both : G ⊔ H = ⊤ := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq G H
    rw [g.eq_bot,finrank_bot,show finrank F G = 8 from (f.saturates m).2,
      show finrank F H = 8 from (f.saturates n).2] at e
    apply Submodule.eq_top_of_finrank_eq
    rw [show finrank F M = 16 by simp [M,Mat,finrank_pi_fintype]]
    omega
  apply Finset.disjoint_left.mpr
  intro i h k
  obtain ⟨z,nz⟩ := (ind.live i).1
  obtain ⟨r,mr,t,mt,rfl⟩ := Submodule.mem_sup.mp
    (show z ∈ G ⊔ H by rw [both]; exact Submodule.mem_top)
  exact nz (by rw [map_add,Pi.add_apply,away_iff.mp mr i h,away_iff.mp mt i k,add_zero])

theorem three_tens (A : Finset M) (t : ∀ x ∈ A, TightTwo b c u v x)
    (d : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → Disjoint (nullPlane x) (nullPlane y)) :
    A.card ≤ 3 := by
  have e : (A.biUnion (supp c)).card = ∑ x ∈ A, (supp c x).card :=
    Finset.card_biUnion (fun x mx y my n =>
      f.disjoint_tens ind (t _ mx) (t _ my) (d _ mx _ my n))
  have sub : A.biUnion (supp c) ⊆ (supp b (ruling u v))ᶜ := by
    intro i h
    obtain ⟨x,m,n⟩ := Finset.mem_biUnion.mp h
    apply Finset.mem_compl.mpr
    intro yes
    exact one_ne_zero ((Finset.mem_filter.mp n).2.symm.trans
      (away_iff.mp (t x m).mem i yes))
  have lim := Finset.card_le_card sub
  have row (x) (m : x ∈ A) : (supp c x).card = 10 := (f.saturates (t x m)).1
  rw [e,Finset.sum_eq_card_nsmul row,smul_eq_mul,Finset.card_compl] at lim
  have small : (supp b (ruling u v)).card = 8 := f.eight
  have := f.card
  omega

end Setup
end

-- HiddenTriple
/-! The other short rank-two tests inject into the seven three-spaces through the chosen eight. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
  {H G Z : Space} {s p q : Finset I} {x y z : M} {u v w : V}

namespace Setup
variable (f : Setup a b c u v)
include f

theorem triple_unique (m : Short b c u v x) (n : Short b c u v y)
    (dim : finrank F (hidden b c u x) = 3) (e : hidden b c u x = hidden b c u y) : x = y := by
  by_contra ne
  let s := supp c x ∪ supp c y
  have fit (w : hidden b c u x) : onSet sᶜ ((b.comp (ruling u)) w.val) := by
    intro i no
    have h : i ∈ s := by simpa using no
    rcases Finset.mem_union.mp h with k|k
    · exact congrFun (LinearMap.mem_ker.mp w.property) ⟨i,k⟩
    exact congrFun (LinearMap.mem_ker.mp (show w.val ∈ hidden b c u y by rw [← e]; exact w.property))
      ⟨i,k⟩
  have size := (residual_bound (f.pb u f.row).1.1 f.col (contains m.mem) fit).1 dim
  rw [show (ones (b.comp (ruling u)) Finset.univ v).card = 8 from f.eight,Finset.card_compl] at size
  have mx : onSet s (c x) := fun _ no => miss fun j => no (Finset.mem_union_left _ j)
  have my : onSet s (c y) := fun _ no => miss fun j => no (Finset.mem_union_right _ j)
  have bound := pair_hits mx my
  have c1 := weight_low f.low m.nz
  have c2 := weight_low f.low n.nz
  have c3 := weight_low f.low ((add_zero_iff _ _).not.mpr ne)
  have lim := f.card
  omega

set_option maxHeartbeats 800000 in
theorem triple_count (A : Finset M) (t : ∀ x ∈ A, Short b c u v x)
    (d : ∀ x ∈ A, finrank F (hidden b c u x) = 3) : A.card ≤ 7 := by
  let K := (Submodule.span F {v}).dualAnnihilator
  obtain ⟨inst,_⟩ := binary_size K
  have size : (pts K).card = 7 := by
    have k := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span F {v})
    rw [finrank_span_singleton f.col,vdim] at k
    change 1 + finrank F K = _ at k
    have e := pts_count (X:=K)
    rw [show finrank F K = 3 by omega] at e
    omega
  have label (x : A) : ∃ l : pts K, l.val.val.ker = hidden b c u x.val := by
    let H := hidden b c u x.val
    have dim : finrank F H = 3 := d _ x.property
    have k := Subspace.finrank_add_finrank_dualAnnihilator_eq H
    rw [dim,vdim] at k
    obtain ⟨l,h,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p:=H.dualAnnihilator) (by intro no; rw [no,finrank_bot] at k; omega)
    have eq : H = l.ker := by
      apply Submodule.eq_of_le_of_finrank_eq
      · exact fun y m => LinearMap.mem_ker.mpr ((Submodule.mem_dualAnnihilator _).mp h y m)
      have z := Dual.finrank_ker_add_one_of_ne_zero n
      rw [vdim] at z
      omega
    have le : Submodule.span F {v} ≤ H :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (contains (t _ x.property).mem)
    have m : l ∈ K := (Submodule.mem_dualAnnihilator _).mpr
      fun y h' => (Submodule.mem_dualAnnihilator _).mp h y (le h')
    exact ⟨⟨⟨l,m⟩,(mem_pts (X:=↥K) (x:=(⟨l,m⟩:K))).mpr (fun z => n (congrArg Subtype.val z))⟩,eq.symm⟩
  let j := fun x => (label x).choose
  have inj : Function.Injective j := by
    intro x y e
    apply Subtype.ext
    apply f.triple_unique (t _ x.property) (t _ y.property) (d _ x.property)
    exact (label x).choose_spec.symm.trans
      ((congrArg (fun z : pts K => z.val.val.ker) e).trans (label y).choose_spec)
  simpa only [Fintype.card_coe,size] using Fintype.card_le_of_injective j inj

end Setup
end

end Audit43.Binary.Eight
end
