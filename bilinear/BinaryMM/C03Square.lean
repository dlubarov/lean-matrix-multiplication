import BinaryMM.C02Equality

/-!
# 3. Counting weights in a square
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Square
open Module Costing Twenty
open scoped Classical

-- SquareSpace
/-! Incidence in a five-dimensional square. Directions are the seven
nonzero elements of the three-dimensional evaluation space. -/
section
variable {X U : Type} [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U]

theorem twice (x : X) : x + x = 0 := by
  have e : (1 : F) + 1 = 0 := by decide
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun c : F => c • x) e

theorem add_zero_iff (x y : X) : x + y = 0 ↔ x = y :=
  ⟨fun h => add_right_cancel (h.trans (twice y).symm),fun h => h ▸ twice y⟩

theorem cardF (X : Type) [AddCommGroup X] [Module F X] [FiniteDimensional F X] [Fintype X] :
    Fintype.card X = 2 ^ finrank F X := by
  obtain ⟨inst,h⟩ := binary_size X
  exact (congrArg (@Fintype.card X) (Subsingleton.elim _ inst)).trans h

def pts (X : Type) [Zero X] [Fintype X] := Finset.univ.filter fun x : X => x ≠ 0

omit [Module F X] in
@[simp] theorem mem_pts [Fintype X] {x : X} : x ∈ pts X ↔ x ≠ 0 := by simp [pts]

theorem pts_count [Fintype X] [FiniteDimensional F X] :
    (pts X).card + 1 = 2 ^ finrank F X := by
  rw [← cardF X,← Finset.card_univ]
  have a := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun x : X => x ≠ 0)
  have z : (Finset.univ.filter fun x : X => ¬x ≠ 0) = {0} := by ext; simp
  rw [z,Finset.card_singleton] at a
  exact a

theorem card_in [Fintype X] [FiniteDimensional F X] (P : Submodule F X) :
    ((pts X).filter fun x => x ∈ P).card + 1 = 2 ^ finrank F P := by
  obtain ⟨inst,d⟩ := binary_size P
  rw [← d,Fintype.card_subtype]
  have e := Finset.card_filter_add_card_filter_not
    (s:=Finset.univ.filter fun x : X => x ∈ P) (fun x => x ≠ 0)
  have z : ((Finset.univ.filter fun x : X => x ∈ P).filter fun x => ¬x ≠ 0) = {0} := by
    ext x
    simp
    exact fun h => h ▸ P.zero_mem
  rw [z,Finset.card_singleton] at e
  simpa [pts,Finset.filter_filter,and_comm] using e

variable [FiniteDimensional F X] [FiniteDimensional F U]
  {E : Submodule F (X →ₗ[F] U)}

/-- The two no-four-in-a-plane conditions. The last field rules out two
independent directions with a common image plane. -/
structure Regular (E : Submodule F (X →ₗ[F] U)) : Prop where
  dim : finrank F X = 5
  width : finrank F E = 3
  sep : Expansion.Separates E
  bounds : ∀ e : E, e ≠ 0 → 2 ≤ finrank F e.val.range ∧ finrank F e.val.range ≤ 3
  apart : ∀ e f : E, e ≠ 0 → f ≠ 0 → e ≠ f → finrank F e.val.range = 2 →
    f.val.range ≠ e.val.range

def ev (E : Submodule F (X →ₗ[F] U)) (x : X) : E →ₗ[F] U :=
  (LinearMap.applyₗ x).comp E.subtype

theorem Regular.bound (R : Regular E) (x : X) (nx : x ≠ 0) :
    finrank F (ev E x).ker ≤ 2 := by
  have d := (ev E x).finrank_range_add_finrank_ker
  have a := R.width
  have z : finrank F (ev E x).range ≠ 0 := by
    intro eq
    have zero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp eq)
    exact nx (R.sep x fun e he => DFunLike.congr_fun zero ⟨e,he⟩)
  omega

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem two_points {A : Type} [AddCommGroup A] [Module F A] [FiniteDimensional F A]
    (P : Submodule F A) {e f : A} (me : e ∈ P) (mf : f ∈ P)
    (ne : e ≠ 0) (nf : f ≠ 0) (diff : e ≠ f) : 2 ≤ finrank F P := by
  by_contra! lt
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (show finrank F P ≤ 1 by omega)
  have eq (x : A) (m : x ∈ P) (n : x ≠ 0) : x = v.val := by
    obtain ⟨c,hc⟩ := hv ⟨x,m⟩
    rcases Expansion.binary_scalar c with rfl|rfl
    · rw [zero_smul] at hc
      exact (n (congrArg Subtype.val hc.symm)).elim
    rw [one_smul] at hc
    exact congrArg Subtype.val hc.symm
  exact diff ((eq e me ne).trans (eq f mf nf).symm)

variable {Z : Space}

/-- A nonzero direction always has image dimension at least two. -/
theorem at_least_two (base : Base Z) (w : width Z = 3) (v : V)
    (m : evaluate Z v ≠ 0) : 2 ≤ finrank F (evaluate Z v).range := by
  have lt := slice_width (H:=Z) (v:=v) (fun h => m (LinearMap.mem_ker.mp h))
  have k : finrank F (slice Z v) < 4 := by
    by_contra! high
    have := (base.four _ (slice_le Z v) high).1
    omega
  have := base.dim
  have d := slice_rank Z v
  omega

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem small_hyp {a b c : ℕ} (eq : a + b = c) (w : c = 3) (d : 2 ≤ b) : a ≤ 1 := by omega

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem tiny_span {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (r : W →ₗ[F] X →ₗ[F] F) (w : finrank F W = 3)
    {e f : W} (ne : e ≠ 0) (nf : f ≠ 0) (diff : e ≠ f) (me : e ∈ r.ker) (mf : f ∈ r.ker) :
    ∃ a : X →ₗ[F] F, ∀ x, a x = 0 → ∀ g : W, r g x = 0 := by
  have d := two_points _ me mf ne nf diff
  have rk := r.finrank_range_add_finrank_ker
  by_cases zero : ∀ a, r a = 0
  · refine ⟨0,fun x _ g => ?_⟩
    rw [zero]; rfl
  push Not at zero
  obtain ⟨t,nt⟩ := zero
  have le : Submodule.span F {r t} ≤ r.range := by
    apply Submodule.span_le.mpr
    rintro _ m
    rw [Set.mem_singleton_iff.mp m]
    exact ⟨t,rfl⟩
  have d1 : finrank F r.range ≤ 1 := small_hyp rk w d
  have eq := Submodule.eq_of_le_of_finrank_le le (d1.trans_eq (finrank_span_singleton nt).symm)
  refine ⟨r t,?_⟩
  intro x hx g
  have m : r g ∈ Submodule.span F {r t} := by rw [eq]; exact ⟨g,rfl⟩
  rcases Expansion.on_line m with z|z
  · rw [z]; rfl
  rw [z]; exact hx

theorem common_eq (w : finrank F E = 3) (l : U →ₗ[F] F)
    {e f : E} (ne : e ≠ 0) (nf : f ≠ 0) (diff : e ≠ f) (eq : f.val.range = e.val.range)
    (z : ∀ x, l (e.val x) = 0) :
    ∃ a : X →ₗ[F] F, ∀ x, a x = 0 → ∀ g : E, l (g.val x) = 0 := by
  let r := (Expansion.post X l).comp E.subtype
  have me : e ∈ r.ker := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    exact z x
  have mf : f ∈ r.ker := by
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    obtain ⟨y,hy⟩ := eq.le (show f.val x ∈ f.val.range from ⟨x,rfl⟩)
    change l (f.val x) = 0
    rw [← hy]; exact z y
  exact tiny_span r w ne nf diff me mf

theorem no_common_eq (base : Base Z) {u : V} (nu : u ∉ orth (rev Z))
    (a : Z →ₗ[F] F) (all : ∀ x, a x = 0 → ∀ g : (evaluate Z).range, dot u (g.val x) = 0) :
    False := by
  let K := a.ker.map Z.subtype
  have d : 4 ≤ finrank F K := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    have := scalar_cut a
    have := base.dim
    omega
  have sub : rev K ≤ slice (rev Z) u := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine mem_slice.mpr ⟨rev_mem x.property,?_⟩
    ext j
    have z : dot u (mv x.val (unit j)) = 0 :=
      all x (LinearMap.mem_ker.mp hx) ⟨_,⟨unit j,rfl⟩⟩
    rw [entry] at z
    change ∑ i, u i * x.val i j = 0 at z
    change ∑ i, x.val i j * u i = 0
    simpa only [mul_comm] using z
  have lo := (base.four K (Z.map_subtype_le _) d).2
  have lt := (width_mono sub).trans_lt (slice_width nu)
  exact (Nat.not_lt_of_ge lo) (lt.trans_eq base.ht)

theorem regular (base : Base Z) (dim : finrank F Z = 5) (w : width Z = 3) :
    Regular (evaluate Z).range := by
  refine ⟨dim,w,separate_eval Z,?_,?_⟩
  · rintro ⟨_,v,rfl⟩ ne
    exact ⟨at_least_two base w v (fun m => ne (Subtype.ext m)),
      (image_bound Z v).trans_eq base.ht⟩
  intro e f ne nf diff low eq
  obtain ⟨u,m,n⟩ : ∃ u ∈ (pairOn e.val.range).ker, u ∉ orth (rev Z) := by
    by_contra! no
    have le : (pairOn e.val.range).ker ≤ orth (rev Z) := fun u hu => no u hu
    have d := Submodule.finrank_mono le
    have pd := pair_dim e.val.range
    have dz := dims (rev Z)
    have ht : width (rev Z) = 3 := base.ht
    simp only [V,Vec] at pd d dz ht low
    omega
  have z (x : Z) : dot u (e.val x) = 0 := by
    have zero : pairOn e.val.range u = 0 := LinearMap.mem_ker.mp m
    exact DFunLike.congr_fun zero (⟨e.val x,x,rfl⟩ : e.val.range)
  obtain ⟨a,all⟩ := common_eq (E:=(evaluate Z).range) w (dot u) ne nf diff eq z
  exact no_common_eq base n a all
end

-- Kernels
/-! Count nonzero matrices, then count ordered pairs of deficient directions.
Each pair has one common nonzero kernel point or more. When the third
direction on its line is also deficient it has at least three. -/
section
variable {X U : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U] {E : Submodule F (X →ₗ[F] U)}
  [Fintype X] [Fintype E]

def weakDirs (E : Submodule F (X →ₗ[F] U)) [Fintype E] :=
  (pts E).filter (fun e => finrank F e.val.range = 2)

def holes (E : Submodule F (X →ₗ[F] U)) [Fintype E] (x : X) :=
  (pts E).filter fun e => e.val x = 0

def full (E : Submodule F (X →ₗ[F] U)) [Fintype E] :=
  (pts X).filter fun x => (holes E x).card = 0

omit [Fintype X] in
theorem holes_count (x : X) : (holes E x).card + 1 = 2 ^ finrank F (ev E x).ker :=
  card_in (ev E x).ker

omit [Fintype X] in
theorem hole_options (R : Regular E) {x : X} (nx : x ≠ 0) :
    (holes E x).card = 0 ∨ (holes E x).card = 1 ∨ (holes E x).card = 3 := by
  have h := holes_count (E:=E) x
  have d := R.bound x nx
  have t : finrank F (ev E x).ker = 0 ∨ finrank F (ev E x).ker = 1 ∨
      finrank F (ev E x).ker = 2 := by omega
  rcases t with e|e|e <;> rw [e] at h <;> omega

theorem incidence (R : Regular E) :
    ∑ x ∈ pts X, (holes E x).card = 21 + 4 * (weakDirs E).card := by
  have count (e : E) (ne : e ∈ pts E) :
      (∑ x ∈ pts X, if e.val x = 0 then 1 else 0 : ℕ) =
        3 + (if finrank F e.val.range = 2 then 4 else 0) := by
    rw [Finset.sum_boole,Nat.cast_id]
    have d := e.val.finrank_range_add_finrank_ker
    rw [R.dim] at d
    obtain ⟨l,u⟩ := R.bounds e (mem_pts.mp ne)
    have c := card_in e.val.ker
    change ((pts X).filter fun x => e.val x = 0).card + 1 = _ at c
    by_cases t : finrank F e.val.range = 2
    · rw [ite_eq_left t]; rw [show finrank F e.val.ker = 3 by omega] at c; omega
    rw [ite_eq_right t]; rw [show finrank F e.val.ker = 2 by omega] at c; omega
  have pe := pts_count (X:=E)
  rw [R.width] at pe
  have as_sum (x : X) : (holes E x).card = ∑ e ∈ pts E, if e.val x = 0 then 1 else 0 := by
    rw [Finset.sum_boole,Nat.cast_id]; rfl
  unfold weakDirs
  simp_rw [as_sum]
  rw [Finset.sum_comm,Finset.sum_congr rfl count,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul]
  simp only [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_comm]
  omega

omit [FiniteDimensional F U] [Fintype X] [Fintype E] in
theorem pair_intersection (R : Regular E) {e f : E}
    (ne : e ≠ 0) (nf : f ≠ 0) (diff : e ≠ f)
    (a : finrank F e.val.range = 2) (b : finrank F f.val.range = 2) :
    let P := (e.val.ker ⊓ f.val.ker : Submodule F X)
    1 ≤ finrank F P ∧ (finrank F (e+f).val.range = 2 → 2 ≤ finrank F P) := by
  have d := e.val.finrank_range_add_finrank_ker
  have h := f.val.finrank_range_add_finrank_ker
  have sum := Submodule.finrank_sup_add_finrank_inf_eq e.val.ker f.val.ker
  have up := Submodule.finrank_le (e.val.ker ⊔ f.val.ker)
  rw [R.dim] at d h up
  refine ⟨by omega,?_⟩
  intro c
  have lc : e + f ≠ 0 := mt (add_zero_iff e f).mp diff
  have other : e ≠ e + f := fun eq => nf (add_left_cancel (eq.symm.trans (add_zero e).symm))
  have bad := R.apart e (e+f) ne lc other a
  have lt : (e.val.range ⊓ (e+f).val.range : Submodule F U) < e.val.range := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro back
    exact bad (Submodule.eq_of_le_of_finrank_le (back.trans inf_le_right) (by omega)).symm
  let r := e.val.domRestrict f.val.ker
  have sub : r.range ≤ e.val.range ⊓ (e+f).val.range := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨x.val,rfl⟩,x.val,?_⟩
    change e.val x.val + f.val x.val = e.val x.val
    rw [LinearMap.mem_ker.mp x.property,add_zero]
  have lo := (Submodule.finrank_mono sub).trans_lt (Submodule.finrank_lt_finrank_of_lt lt)
  have k : r.ker.map f.val.ker.subtype ≤ e.val.ker ⊓ f.val.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx,x.property⟩
  have lim := Submodule.finrank_mono k
  rw [Submodule.finrank_map_subtype_eq] at lim
  have dr := r.finrank_range_add_finrank_ker
  omega

/-- Each ordered pair costs three units. A point counted along all
three directions of its kernel gets charged one unit instead of three. -/
def fee (D : Finset E) (e f : E) : ℕ := if e+f ∈ D then 1 else 3

def bill (D : Finset E) (e f : E) (x : X) : ℕ :=
  if e.val x = 0 ∧ f.val x = 0 then fee D e f else 0

omit [FiniteDimensional F U] in
theorem pair_bill (R : Regular E) {e f : E}
    (he : e ∈ weakDirs E) (hf : f ∈ (weakDirs E).erase e) :
    3 ≤ ∑ x ∈ pts X, bill (weakDirs E) e f x := by
  obtain ⟨diff,mf⟩ := Finset.mem_erase.mp hf
  obtain ⟨ne,a⟩ := Finset.mem_filter.mp he
  obtain ⟨nf,b⟩ := Finset.mem_filter.mp mf
  obtain ⟨one,two⟩ := pair_intersection R (mem_pts.mp ne) (mem_pts.mp nf) diff.symm a b
  let P := (e.val.ker ⊓ f.val.ker : Submodule F X)
  have sz := card_in P
  unfold bill
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  have same : ((pts X).filter fun x => e.val x = 0 ∧ f.val x = 0) =
      ((pts X).filter fun x => x ∈ P) := by
    ext x
    simp only [Finset.mem_filter]
    rfl
  rw [same]
  by_cases m : e + f ∈ weakDirs E
  · have dt : 2 ≤ finrank F P := two (Finset.mem_filter.mp m).2
    have pd : 2^2 ≤ 2^finrank F P := Nat.pow_le_pow_right (by decide) dt
    rw [fee,ite_eq_left m]; omega
  have pd : 2^1 ≤ 2^finrank F P := Nat.pow_le_pow_right (by decide) one
  rw [fee,ite_eq_right m]; omega

omit [Fintype X] [Fintype E] [FiniteDimensional F X] [FiniteDimensional F U] in
theorem reduce_bill (D : Finset E) (x : X) :
    let A := D.filter (fun e => e.val x = 0)
    ∑ e ∈ D, ∑ f ∈ D.erase e, bill D e f x = ∑ e ∈ A, ∑ f ∈ A.erase e, fee D e f := by
  dsimp only
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : e.val x = 0
  · rw [ite_eq_left h,← Finset.filter_erase,Finset.sum_filter]
    simp only [bill,h,true_and]
  simp [bill,h]

theorem per_matrix (R : Regular E) (x : X) (nx : x ∈ pts X) :
    let D := weakDirs E
    (∑ e ∈ D, ∑ f ∈ D.erase e, bill D e f x) ≤
      if (holes E x).card = 3 then 6 else 0 := by
  dsimp only
  rw [reduce_bill]
  let D := weakDirs E
  let A := D.filter fun e => e.val x = 0
  have sub : A ⊆ holes E x := by
    intro e m
    obtain ⟨me,h⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp me).1,h⟩
  have le := Finset.card_le_card sub
  have opts := hole_options R (mem_pts.mp nx)
  by_cases big : A.card = 3
  · have ha : (holes E x).card = 3 := by omega
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [ite_eq_left ha]
    have one (e) (me : e ∈ A) (f) (mf : f ∈ A.erase e) : fee D e f = 1 := by
      obtain ⟨ne,n⟩ := Finset.mem_erase.mp mf
      have live : e+f ∈ holes E x := by
        apply Finset.mem_filter.mpr
        refine ⟨mem_pts.mpr (mt (add_zero_iff e f).mp ne.symm),?_⟩
        change e.val x + f.val x = 0
        rw [(Finset.mem_filter.mp me).2,(Finset.mem_filter.mp n).2,add_zero]
      exact ite_eq_left (Finset.mem_filter.mp (eq.symm ▸ live : e+f ∈ A)).1
    have two (e) (me : e ∈ A) : (∑ f ∈ A.erase e, fee D e f) ≤ 2 := by
      rw [Finset.sum_eq_card_nsmul (one e me),Finset.card_erase_of_mem me,big]
      decide
    exact (Finset.sum_le_card_nsmul A _ _ two).trans (by rw [big]; decide)
  have max (e) (m : e ∈ A) : (∑ f ∈ A.erase e, fee D e f) ≤ (A.card-1)*3 := by
    have h := Finset.sum_le_card_nsmul (A.erase e) (fee D e) 3
      (fun _ _ => by unfold fee; split <;> decide)
    rwa [Finset.card_erase_of_mem m,smul_eq_mul] at h
  refine (Finset.sum_le_card_nsmul A _ _ max).trans ?_
  rw [smul_eq_mul]
  have small : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  split <;> rcases small with d|d|d <;> rw [d] <;> omega

theorem pair_count (R : Regular E) :
    (weakDirs E).card * ((weakDirs E).card - 1) * 3 ≤
      ((pts X).filter fun x => (holes E x).card = 3).card * 6 := by
  let D := weakDirs E
  have per (e) (he : e ∈ D) :
      (D.card-1) * 3 ≤ ∑ f ∈ D.erase e, ∑ x ∈ pts X, bill D e f x := by
    have z := Finset.sum_le_sum (fun f (hf : f ∈ D.erase e) => pair_bill R he hf)
    rwa [Finset.sum_const,smul_eq_mul,Finset.card_erase_of_mem he] at z
  have cost := Finset.sum_le_sum per
  rw [Finset.sum_const,smul_eq_mul,← mul_assoc] at cost
  have swap (e : E) : (∑ f ∈ D.erase e, ∑ x ∈ pts X, bill D e f x) =
      ∑ x ∈ pts X, ∑ f ∈ D.erase e, bill D e f x := Finset.sum_comm
  simp_rw [swap] at cost
  rw [Finset.sum_comm] at cost
  have b := Finset.sum_le_sum (fun x (h : x ∈ pts X) => per_matrix R x h)
  rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul] at b
  exact cost.trans b

theorem at_least_four (R : Regular E) : 4 ≤ (full E).card := by
  let S := (pts X).filter fun x => (holes E x).card = 3
  have eq (x) (m : x ∈ pts X) :
      (holes E x).card + (if (holes E x).card = 0 then 1 else 0) =
        1 + (if (holes E x).card = 3 then 2 else 0) := by
    rcases hole_options R (mem_pts.mp m) with z|z|z <;> rw [z] <;> decide
  have t := Finset.sum_congr rfl eq
  rw [Finset.sum_add_distrib,incidence R,Finset.sum_boole,Nat.cast_id,
    Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul] at t
  have px := pts_count (X:=X)
  have pe := pts_count (X:=E)
  rw [R.dim] at px
  rw [R.width] at pe
  have upper : (weakDirs E).card ≤ 7 := (Finset.card_filter_le _ _).trans (by omega)
  have lower := pair_count R
  unfold full
  generalize d : (weakDirs E).card = n at *
  interval_cases n <;> omega
end

-- FullParity
/-! Parity from kernels, without determinants. -/
section
variable {X U : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U] {E : Submodule F (X →ₗ[F] U)}
  [Fintype X] [Fintype E]

omit [Fintype E] in
theorem even_space (P : Submodule F X) (d : 1 ≤ finrank F P) :
    (∑ x : X, if x ∈ P then (1 : F) else 0) = 0 := by
  obtain ⟨inst,_⟩ := binary_size P
  rw [Finset.sum_boole,← Fintype.card_subtype]
  have cast : (Fintype.card P : F) = 0 := by
    rw [cardF P,Nat.cast_pow,show (↑(2:ℕ) : F) = 0 from ZMod.natCast_self 2,
      zero_pow (show finrank F P ≠ 0 by omega)]
  exact cast

omit [Fintype E] in
theorem balanced_space (P : Submodule F X) (d : 2 ≤ finrank F P) (l : X →ₗ[F] F) :
    (∑ x : X, if x ∈ P then l x else 0) = 0 := by
  let A := (l.domRestrict P).ker.map P.subtype
  have da : 1 ≤ finrank F A := by
    unfold A
    rw [Submodule.finrank_map_subtype_eq]
    have := scalar_cut (l.domRestrict P)
    omega
  have test (x : X) : x ∈ A ↔ x ∈ P ∧ l x = 0 := by
    constructor
    · rintro ⟨v,h,rfl⟩; exact ⟨v.property,h⟩
    rintro ⟨m,h⟩
    exact ⟨⟨x,m⟩,LinearMap.mem_ker.mpr h,rfl⟩
  have eq (x : X) : (if x ∈ P then l x else 0) =
      (if x ∈ P then 1 else 0) - (if x ∈ A then 1 else 0) := by
    by_cases h : x ∈ P
    · rcases Expansion.binary_scalar (l x) with e|e <;> simp [test,h,e]
    simp [test,h]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib,even_space A da,even_space P (by omega),sub_zero]

theorem even_full (R : Regular E) (g : X → F)
    (ok : ∀ P : Submodule F X, 2 ≤ finrank F P → (∑ x : X, if x ∈ P then g x else 0) = 0) :
    ∑ x ∈ full E, g x = 0 := by
  have d (e : E) : 2 ≤ finrank F e.val.ker := by
    by_cases h : e = 0
    · rw [h,Submodule.coe_zero,LinearMap.ker_zero,finrank_top,R.dim]; decide
    have rk := e.val.finrank_range_add_finrank_ker
    rw [R.dim] at rk
    have hi := (R.bounds e h).2
    omega
  have test (x : X) : (∑ e : E, if x ∈ e.val.ker then g x else 0) =
      if x ∈ full E then g x else 0 := by
    have rows : (Finset.univ.filter fun e : E => x ∈ e.val.ker).card =
        (holes E x).card + 1 := by
      have t := Finset.card_filter_add_card_filter_not
        (s:=Finset.univ.filter fun e : E => x ∈ e.val.ker) (fun e => e ≠ 0)
      have z : ((Finset.univ.filter fun e : E => x ∈ e.val.ker).filter fun e => ¬e ≠ 0) = {0} := by
        ext e
        simp [LinearMap.mem_ker]
        exact fun h => by rw [h]; rfl
      rw [z,Finset.card_singleton] at t
      have same : ((Finset.univ.filter fun e : E => x ∈ e.val.ker).filter fun e => e ≠ 0) =
          holes E x := by ext; simp [holes,and_comm]
      rw [same] at t
      exact t.symm
    rw [← Finset.sum_filter,Finset.sum_const,rows]
    have bit : ∀ a : F, (2:ℕ) • a = 0 ∧ (4:ℕ) • a = 0 ∧ (8:ℕ) • a = 0 := by decide
    by_cases nx : x = 0
    · subst x
      have h : (holes E 0).card + 1 = 8 := by
        rw [holes_count,show ev E 0 = 0 from LinearMap.ext (fun e => map_zero e.val),
          LinearMap.ker_zero,finrank_top,R.width]; decide
      rw [h,(bit _).2.2]
      simp [full]
    simp only [full,Finset.mem_filter,mem_pts,ne_eq,nx,not_false_eq_true,true_and]
    rcases hole_options R nx with h|h|h
    · rw [h]; simp
    · rw [h,ite_eq_right (by decide)]; exact (bit _).1
    rw [h,ite_eq_right (by decide)]; exact (bit _).2.1
  have pair : (∑ x : X, ∑ e : E, if x ∈ e.val.ker then g x else 0) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun e _ => ok _ (d e))
  simp_rw [test] at pair
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at pair
  exact pair

theorem full_parity (R : Regular E) :
    2 ∣ (full E).card ∧ ∀ l : X →ₗ[F] F, 2 ∣ ((full E).filter fun x => l x = 1).card := by
  constructor
  · have a := even_full R (fun _ => 1) (fun P d => even_space P (by omega))
    rw [Finset.sum_const,nsmul_eq_mul,mul_one] at a
    exact (ZMod.natCast_eq_zero_iff _ 2).mp a
  intro l
  have h := even_full R l (fun P d => balanced_space P d l)
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  refine Eq.trans ?_ h
  rw [← Finset.sum_boole]
  exact Finset.sum_congr rfl (fun x _ => by rcases Expansion.binary_scalar (l x) with e|e <;> simp [e])
end

-- Characters
/-! Three character identities on a binary space of dimension five. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
  [Fintype (X →ₗ[F] F)]

def sign (b : F) : ℤ := if b = 1 then -1 else 1

def bias (S : Finset X) (l : X →ₗ[F] F) : ℤ := ∑ x ∈ S, sign (l x)

omit [FiniteDimensional F X] [Fintype (X →ₗ[F] F)] in
theorem bias_count (S : Finset X) (l : X →ₗ[F] F) :
    bias S l = S.card - 2 * (((S.filter fun x => l x = 1).card : ℕ) : ℤ) := by
  have form (x) : sign (l x) = 1 - 2 * (if l x = 1 then 1 else 0) := by
    unfold sign; split <;> decide
  unfold bias
  simp_rw [form]
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_boole]
  simp

theorem cards (d : finrank F X = 5) : Fintype.card (X →ₗ[F] F) = 32 := by
  rw [cardF,finrank_linearMap_self,d]; decide

theorem character (d : finrank F X = 5) (x : X) :
    (∑ l : X →ₗ[F] F, sign (l x)) = if x = 0 then 32 else 0 := by
  by_cases h : x = 0
  · simp [h,sign,cards d]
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

theorem first_moment (d : finrank F X = 5) {S : Finset X} (nz : 0 ∉ S) :
    ∑ l : X →ₗ[F] F, bias S l = 0 := by
  unfold bias
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  rw [character d,ite_eq_right (show x ≠ 0 by rintro rfl; exact nz hx)]

theorem second_moment (d : finrank F X = 5) (S : Finset X) :
    ∑ l : X →ₗ[F] F, bias S l * bias S l = 32 * S.card := by
  have pair (l : X →ₗ[F] F) (x y : X) : sign (l x) * sign (l y) = sign (l (x+y)) := by
    rw [map_add]
    exact (show ∀ a b : F, sign a * sign b = sign (a+b) by decide) _ _
  have row (x : X) (m : x ∈ S) :
      ∑ l : X →ₗ[F] F, ∑ y ∈ S, sign (l (x+y)) = 32 := by
    rw [Finset.sum_comm]
    simp_rw [character d,add_zero_iff]
    rw [Finset.sum_ite_eq _ x (fun _ => (32:ℤ)),ite_eq_left m]
  unfold bias
  simp_rw [Finset.sum_mul_sum,pair]
  rw [Finset.sum_comm,Finset.sum_eq_card_nsmul row,nsmul_eq_mul,mul_comm]

theorem third_moment (d : finrank F X = 5) (S : Finset X)
    (free : ∀ x ∈ S, ∀ y ∈ S, x+y ∉ S) :
    ∑ l : X →ₗ[F] F, bias S l * bias S l * bias S l = 0 := by
  have tri (l : X →ₗ[F] F) (x y z : X) :
      sign (l x) * sign (l y) * sign (l z) = sign (l (x+y+z)) := by
    rw [map_add,map_add]
    exact (show ∀ a b c : F, sign a * sign b * sign c = sign (a+b+c) by decide) _ _ _
  unfold bias
  simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul,tri]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro y hy
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro z hz
  rw [character d,add_zero_iff,ite_eq_right (show x+z ≠ y by rintro eq; exact free x hx z hz (eq.symm ▸ hy))]
end

-- Moments
/-! The first two moments force exactly six invertibles. A third
moment finds a line. No extra positions are added to the formula. -/
section
variable {L : Type} [Fintype L]
/-- The labels in A have a large total negative bias. Bound the
squared bias by a different affine function on each side. -/
theorem linear_budget (A : Finset L) (w : L → ℤ) (r a b c d : ℤ)
    (zero : ∑ i, w i = 0) (sq : ∑ i, w i * w i = 32*r)
    (sel : ∀ i ∈ A, a*w i + b ≤ w i * w i)
    (rest : ∀ i ∈ Aᶜ, c*w i + d ≤ w i * w i) :
    let t := ∑ i ∈ A, w i
    let val := (a*t + A.card*b) + (c*(-t) + Aᶜ.card*d)
    val ≤ 32*r ∧ (val = 32*r →
      (∀ i ∈ A, a*w i + b = w i * w i) ∧
      ∀ i ∈ Aᶜ, c*w i + d = w i * w i) := by
  dsimp only
  have u := Finset.sum_le_sum sel
  have v := Finset.sum_le_sum rest
  have e := Finset.sum_add_sum_compl A (fun i => w i * w i)
  rw [sq] at e
  have z := Finset.sum_add_sum_compl A w
  rw [zero] at z
  have h : ∑ i ∈ Aᶜ, w i = -(∑ i ∈ A, w i) := by omega
  have left : ∑ i ∈ A, (a*w i+b) = a*(∑ i ∈ A, w i) + A.card*b := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  have right : ∑ i ∈ Aᶜ, (c*w i+d) = c*(-(∑ i ∈ A, w i)) + Aᶜ.card*d := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,h]
  rw [← left,← right]
  refine ⟨by omega,fun eq => ⟨(Finset.sum_eq_sum_iff_of_le sel).mp ?_,
    (Finset.sum_eq_sum_iff_of_le rest).mp ?_⟩⟩ <;> omega

theorem six (A : Finset L) (w : L → ℤ) (r : ℕ) (all : Fintype.card L = 32)
    (lo : 4 ≤ r) (even : 2 ∣ r) (zero : ∑ i, w i = 0)
    (sq : ∑ i, w i * w i = 32*(r:ℤ)) (neg : ∑ i ∈ A, w i ≤ -6*(r:ℤ))
    (form : ∀ i, ∃ t : ℕ, t ≤ r ∧ 2 ∣ t ∧ w i = (r:ℤ) - 2*t) : r = 6 := by
  have count : A.card + Aᶜ.card = 32 := by rw [Finset.card_add_card_compl,all]
  have low (x : ℤ) : -6*x + -9 ≤ x*x := by
    have h := sq_nonneg (x+3)
    rw [show (x+3)^2 = x*x+6*x+9 by ring] at h
    omega
  have high (x : ℤ) : 6*x + -9 ≤ x*x := by
    have h := low (-x)
    simp only [neg_mul_neg] at h
    omega
  have u := (linear_budget A w r (-6) (-9) 6 (-9) zero sq
    (fun i _ => low _) (fun i _ => high _)).1
  have opt : r = 4 ∨ r = 6 := by omega
  rcases opt with eq|eq
  · subst r
    have values (i) : w i = 4 ∨ w i = 0 ∨ w i = -4 := by
      obtain ⟨t,_,_,_⟩ := form i
      omega
    have t := (linear_budget A w 4 (-4) 0 4 0 zero sq
      (fun i _ => by rcases values i with e|e|e <;> rw [e] <;> decide)
      (fun i _ => by rcases values i with e|e|e <;> rw [e] <;> decide)).1
    omega
  exact eq

theorem forced (A : Finset L) (w : L → ℤ) (all : Fintype.card L = 32)
    (cap : A.card ≤ 18) (zero : ∑ i, w i = 0)
    (sq : ∑ i, w i * w i = 32*6) (neg : ∑ i ∈ A, w i ≤ ((A.card:ℤ)-24)*6)
    (form : ∀ i, ∃ t : ℕ, t ≤ 6 ∧ 2 ∣ t ∧ w i = 6 - 2*(t:ℤ)) :
    A.card = 18 ∧ (∑ i ∈ A, w i = -36) ∧ (∀ i ∈ A, w i = -2) ∧
      ∀ i ∈ Aᶜ, w i = 2 ∨ w i = 6 := by
  have count : A.card + Aᶜ.card = 32 := by rw [Finset.card_add_card_compl,all]
  have values (i) : w i = 6 ∨ w i = 2 ∨ w i = -2 ∨ w i = -6 := by
    obtain ⟨t,_,_,_⟩ := form i
    omega
  obtain ⟨le,eq⟩ := linear_budget A w 6 (-4) (-4) 8 (-12) zero sq
    (fun i _ => by rcases values i with e|e|e|e <;> rw [e] <;> decide)
    (fun i _ => by rcases values i with e|e|e|e <;> rw [e] <;> decide)
  obtain ⟨s,t⟩ := eq (by omega)
  refine ⟨by omega,by omega,?_,?_⟩
  · intro i m
    have h := s i m
    rcases values i with e|e|e|e <;> rw [e] at h <;> omega
  intro i m
  have h := t i m
  rcases values i with e|e|e|e <;> rw [e] at h <;> omega

theorem cube_forces_line {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [Fintype (X →ₗ[F] F)] (d : finrank F X = 5) {S : Finset X} (nz : 0 ∉ S) (r : S.card = 6)
    (vals : ∀ l, bias S l = -2 ∨ bias S l = 2 ∨ bias S l = 6) :
    ∃ x ∈ S, ∃ y ∈ S, x+y ∈ S := by
  by_contra! free
  have le (l : X →ₗ[F] F) (_ : l ∈ Finset.univ) :
      4*bias S l ≤ bias S l * bias S l * bias S l := by
    rcases vals l with e|e|e <;> rw [e] <;> decide
  have eq := (Finset.sum_eq_sum_iff_of_le le).mp (by
    rw [← Finset.mul_sum,first_moment d nz,third_moment d S free,mul_zero])
  have bad := eq 0 (Finset.mem_univ _)
  have z : bias S 0 = 6 := by simp [bias,sign,r]
  rw [z] at bad
  omega

variable {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [Fintype (X →ₗ[F] F)]

omit [FiniteDimensional F X] [Fintype (X →ₗ[F] F)] in
theorem selected_sum {I : Type} [Fintype I] (h : X →ₗ[F] (I → F))
    (inj : Function.Injective (fun i => (LinearMap.proj i).comp h)) (S : Finset X) :
    (∑ l ∈ Finset.univ.image (fun i => (LinearMap.proj i).comp h), bias S l) =
      ∑ x ∈ S, ((Fintype.card I : ℤ) - 2 * (ones h Finset.univ x).card) := by
  rw [Finset.sum_image inj.injOn]
  unfold bias
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have form (i : I) : sign (((LinearMap.proj i).comp h) x) =
      1 - 2 * (if h x i = 1 then 1 else 0) := by
    change sign (h x i) = _
    unfold sign; split <;> decide
  simp_rw [form]
  rw [Finset.sum_sub_distrib,Finset.sum_const,← Finset.mul_sum,Finset.sum_boole]
  simp [ones]

omit [FiniteDimensional F X] in
theorem extension_bound {I : Type} (h : X →ₗ[F] (I → F))
    (inj : Function.Injective (fun i => (LinearMap.proj i).comp h)) (S : Finset X)
    (A : Finset (X →ₗ[F] F)) (ca : A.card = 18) (cu : Fintype.card (X →ₗ[F] F) = 32)
    (sz : S.card = 6) (zero : ∑ l : X →ₗ[F] F, bias S l = 0)
    (part : ∀ i ∈ A, bias S i = -2) (other : ∀ i ∈ Aᶜ, bias S i = 2 ∨ bias S i = 6)
    (T : Finset I) (same : ∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ S, h x i = h x j) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with z|⟨i,m⟩
  · simp [z]
  let f := fun j => (LinearMap.proj j).comp h
  let g := fun j => f j - f i
  let B := T.image g
  have cb : B.card = T.card := Finset.card_image_of_injective _
    (fun _ _ e => inj (sub_left_inj.mp e))
  have val (l) (hl : l ∈ B) : bias S l = 6 := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hl
    have eq (x) (hx : x ∈ S) : sign (g j x) = 1 := by
      change sign (h x j - h x i) = 1
      rw [same j hj i m x hx,sub_self]; decide
    rw [bias,Finset.sum_eq_card_nsmul eq,sz]; decide
  have sub : B ⊆ Aᶜ := by
    intro l hl
    apply Finset.mem_compl.mpr
    intro mem
    have := part l mem
    rw [val l hl] at this; omega
  have low (l) (hl : l ∈ Aᶜ) : (2:ℤ) + (if l ∈ B then 4 else 0) ≤ bias S l := by
    split
    · next m => rw [val l m]; decide
    rcases other l hl with e|e <;> rw [e] <;> decide
  have e := Finset.sum_le_sum low
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.sum_filter,
    Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub,Finset.sum_const,nsmul_eq_mul,
    Finset.card_compl,ca,cu,cb] at e
  have total := Finset.sum_add_sum_compl A (bias S)
  rw [zero,Finset.sum_eq_card_nsmul part,ca,nsmul_eq_mul] at total
  omega

theorem exact_hits {I : Type} [Fintype I] (h : X →ₗ[F] (I → F))
    (inj : Function.Injective (fun i => (LinearMap.proj i).comp h)) (cap : Fintype.card I ≤ 18)
    (d : finrank F X = 5) {S : Finset X} (nz : 0 ∉ S) (lo : 4 ≤ S.card)
    (even : 2 ∣ S.card) (parity : ∀ l : X →ₗ[F] F, 2 ∣ (S.filter fun x => l x = 1).card)
    (heavy : ∀ x ∈ S, 12 ≤ (ones h Finset.univ x).card) :
    S.card = 6 ∧ Fintype.card I = 18 ∧ (∀ x ∈ S, (ones h Finset.univ x).card = 12) ∧
    (∀ i, (S.filter fun x => h x i = 1).card = 4) ∧
    (∀ T : Finset I, (∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ S, h x i = h x j) → T.card ≤ 2) ∧
    ∃ x ∈ S, ∃ y ∈ S, x+y ∈ S := by
  let A := Finset.univ.image (fun i => (LinearMap.proj i).comp h)
  have cnt : A.card = Fintype.card I :=
    (Finset.card_image_of_injective _ inj).trans Finset.card_univ
  have eq : (∑ l ∈ A, bias S l) =
      ∑ x ∈ S, ((Fintype.card I : ℤ) - 2 * (ones h Finset.univ x).card) :=
    selected_sum h inj S
  have weight (x) (m : x ∈ S) :
      (Fintype.card I : ℤ) - 2 * (ones h Finset.univ x).card ≤ (Fintype.card I : ℤ) - 24 := by
    have := heavy x m
    omega
  have neg := Finset.sum_le_sum weight
  rw [← eq,Finset.sum_const,nsmul_eq_mul,mul_comm] at neg
  have le := mul_le_mul_of_nonneg_right (show (Fintype.card I : ℤ) - 24 ≤ -6 by omega)
    (Int.natCast_nonneg S.card)
  have form (i) : ∃ t : ℕ, t ≤ S.card ∧ 2 ∣ t ∧ bias S i = (S.card:ℤ) - 2*t :=
    ⟨_,Finset.card_filter_le _ _,parity i,bias_count S i⟩
  have first := first_moment d nz
  have second := second_moment d S
  have sixS := six A _ S.card (cards d) lo even first second (neg.trans le) form
  rw [sixS] at second neg form
  rw [← cnt] at neg
  obtain ⟨n,tot,part,other⟩ := forced A _ (cards d) (cnt.le.trans cap) first second neg form
  have exactN := cnt.symm.trans n
  refine ⟨sixS,exactN,?_,?_,extension_bound h inj S A n (cards d) sixS first part other,?_⟩
  · have tight := (Finset.sum_eq_sum_iff_of_le weight).mp (by
      rw [← eq,tot,Finset.sum_const,nsmul_eq_mul,exactN,sixS]; decide)
    intro x hx
    have t := tight x hx
    omega
  · intro i
    let l := (LinearMap.proj i).comp h
    have t := part l (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    rw [bias_count,sixS] at t
    change (S.filter fun x => l x = 1).card = 4
    omega
  apply cube_forces_line d nz sixS
  intro i
  by_cases m : i ∈ A
  · exact Or.inl (part _ m)
  exact Or.inr (other _ (Finset.mem_compl.mpr m))
end

-- SquareWeights
/-! Apply the counts to the actual square, without a choice of coordinates
on the row and image spaces. -/
section
variable {I : Type} [Fintype I] {Z : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)}

def xr {Z : Space} (x : Z) := finrank F (ev (evaluate Z).range x).range

theorem single_width (x : Z) : xr x ≤ width (Submodule.span F {x.val}) := by
  let K := Submodule.span F {x.val}
  let t : K := ⟨x.val,Submodule.subset_span (Set.mem_singleton _)⟩
  have le : (ev (evaluate Z).range x).range ≤ (ev (evaluate K).range t).range := by
    rintro _ ⟨⟨_,u,rfl⟩,rfl⟩
    exact ⟨⟨_,u,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono le).trans (LinearMap.finrank_range_le _)

theorem word_cost (rep : Formula Z h a b) (x : Z) :
    4 * xr x ≤ (ones h Finset.univ x).card := by
  let K := Submodule.span F {x.val}
  have le : K ≤ Z := Submodule.span_le.mpr (by
    intro z m
    rw [Set.mem_singleton_iff.mp m]
    exact x.property)
  let r := h.comp (Submodule.inclusion le)
  have sh : Formula K r a b := fun z => rep (Submodule.inclusion le z)
  let t := ones h Finset.univ x
  have sup : IsSupport r t := by
    intro i
    unfold t ones
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨_,e⟩
      refine ⟨⟨x.val,Submodule.subset_span (Set.mem_singleton _)⟩,?_⟩
      change h x i ≠ 0
      rw [e]; exact one_ne_zero
    rintro ⟨z,n⟩
    refine ⟨Finset.mem_univ _,(Expansion.binary_scalar _).resolve_left ?_⟩
    intro p
    have m : z.val ∈ Submodule.span F {x.val} := z.property
    apply n
    change h (Submodule.inclusion le z) i = 0
    rcases Expansion.on_line m with eq|eq
    · rw [show Submodule.inclusion le z = 0 from Subtype.ext eq,map_zero]; rfl
    rw [show Submodule.inclusion le z = x from Subtype.ext eq,p]
  have bound := flat K t _ _ _ (short_identity sh sup)
  rw [Fintype.card_coe] at bound
  exact (Nat.mul_le_mul_left 4 (single_width x)).trans bound

theorem full_iff {X U : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {E : Submodule F (X →ₗ[F] U)}
    [Fintype X] [Fintype E] (wid : finrank F E = 3) (x : X) :
    x ∈ full E ↔ finrank F (ev E x).range = 3 := by
  have d := (ev E x).finrank_range_add_finrank_ker
  have e := holes_count (E:=E) x
  change (x ∈ (pts X).filter (fun y => (holes E y).card = 0)) ↔
    finrank F (ev E x).range = 3
  rw [Finset.mem_filter,mem_pts]
  constructor
  · rintro ⟨_,h⟩
    have z : finrank F (ev E x).ker = 0 := by
      by_contra! big
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ finrank F (ev E x).ker by omega)
      omega
    omega
  intro r
  rw [show finrank F (ev E x).ker = 0 by omega] at e
  refine ⟨?_,by omega⟩
  rintro rfl
  rw [show ev E 0 = 0 from LinearMap.ext (fun t => map_zero t.val),
    LinearMap.range_zero,finrank_bot] at r
  omega

variable [Fintype Z] [Fintype (evaluate Z).range]

theorem is_full (w : width Z = 3) (x : Z) :
    x ∈ full (evaluate Z).range ↔ xr x = 3 :=
  full_iff (E:=(evaluate Z).range) w x

theorem matrix_hits (rep : Formula Z h a b) (base : Base Z) (dim : finrank F Z = 5)
    (w : width Z = 3) (cap : Fintype.card I ≤ 18)
    (inj : Function.Injective (fun i => (LinearMap.proj i).comp h)) :
    let S := full (evaluate Z).range
    S.card = 6 ∧ Fintype.card I = 18 ∧ (∀ x ∈ S, (ones h Finset.univ x).card = 12) ∧
      (∀ i, (S.filter fun x => h x i = 1).card = 4) ∧
      (∀ T : Finset I, (∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ S, h x i = h x j) → T.card ≤ 2) ∧
      ∃ x ∈ S, ∃ y ∈ S, x+y ∈ S := by
  have R := regular base dim w
  obtain ⟨inst,_⟩ := binary_size (Z →ₗ[F] F)
  have nz : 0 ∉ full (evaluate Z).range := by simp [full]
  obtain ⟨p,q⟩ := full_parity R
  apply exact_hits h inj cap dim nz (at_least_four R) p q
  intro x m
  have k := word_cost rep x
  rw [(is_full w x).mp m] at k
  exact k

theorem sum_full (R : Regular (evaluate Z).range) : ∑ x ∈ full (evaluate Z).range, x = 0 := by
  by_contra bad
  obtain ⟨l,p⟩ := Projective.exists_dual_eq_one F bad
  rw [map_sum,even_full R l (fun P d => balanced_space P d l)] at p
  exact zero_ne_one p
end

-- Lines
/-! The six invertibles split into two disjoint binary lines.
We work with their sets of nonzero points. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {A B S : Finset X}

structure Line (A : Finset X) : Prop where
  size : A.card = 3
  nz : 0 ∉ A
  zero : ∑ x ∈ A, x = 0

theorem Line.close (l : Line A) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (ne : x ≠ y) :
    x+y ∈ A := by
  have m : x ∈ A.erase y := Finset.mem_erase.mpr ⟨ne,hx⟩
  have d : ((A.erase y).erase x).card = 1 := by
    rw [Finset.card_erase_of_mem m,Finset.card_erase_of_mem hy,l.size]
  obtain ⟨z,e⟩ := Finset.card_eq_one.mp d
  have s := Finset.sum_erase_add A (fun a => a) hy
  rw [← Finset.sum_erase_add _ _ m,e,Finset.sum_singleton,l.zero,add_assoc] at s
  have eq := (add_zero_iff z (x+y)).mp s
  exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
    (show x + y ∈ (A.erase y).erase x by rw [e,eq]; simp))

theorem split_lines (n : S.card = 6) (nz : 0 ∉ S) (zero : ∑ x ∈ S, x = 0)
    (tr : ∃ x ∈ S, ∃ y ∈ S, x+y ∈ S) :
    ∃ A B, Line A ∧ Line B ∧ Disjoint A B ∧ S = A ∪ B := by
  obtain ⟨x,hx,y,hy,hxy⟩ := tr
  have ne : x ≠ y := fun e => nz ((add_zero_iff x y).mpr e ▸ hxy)
  have nx : x ≠ 0 := fun e => nz (e ▸ hx)
  have ny : y ≠ 0 := fun e => nz (e ▸ hy)
  have u : x ≠ x+y := fun e => ny (add_left_cancel (e.symm.trans (add_zero _).symm))
  have v : y ≠ x+y := fun e => nx (add_right_cancel (e.symm.trans (zero_add _).symm))
  let A : Finset X := {x,y,x+y}
  have sub : A ⊆ S := by
    intro a ma
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ma
    rcases ma with rfl|rfl|rfl <;> assumption
  have l : Line A := by
    refine ⟨by simp [A,ne,u,v],fun h => nz (sub h),?_⟩
    unfold A
    rw [Finset.sum_insert (by simp [ne,u]),Finset.sum_insert (by simp [v]),
      Finset.sum_singleton,← add_assoc,twice]
  refine ⟨A,S \ A,l,?_,Finset.disjoint_sdiff,(Finset.union_sdiff_of_subset sub).symm⟩
  refine ⟨by rw [Finset.card_sdiff_of_subset sub,n,l.size],fun h => nz (Finset.mem_sdiff.mp h).1,?_⟩
  have t := Finset.sum_sdiff sub (f:=fun x => x)
  rwa [zero,l.zero,add_zero] at t

variable {I : Type} [Fintype I] {h : X →ₗ[F] (I → F)}

omit [Fintype I] in
theorem Line.hits (l : Line A) (h : X →ₗ[F] (I → F)) (i : I) :
    (A.filter fun x => h x i = 1).card ≤ 2 := by
  have eq : (↑(A.filter fun x => h x i = 1).card : F) = 0 := by
    have t : ∑ x ∈ A, h x i = 0 := by rw [← Finset.sum_apply,← map_sum,l.zero,map_zero]; rfl
    refine Eq.trans ?_ t
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl (fun x _ => by
      rcases Expansion.binary_scalar (h x i) with e|e <;> simp [e])
  have b := (ZMod.natCast_eq_zero_iff _ 2).mp eq
  have le := (Finset.card_filter_le A (fun x => h x i = 1)).trans_eq l.size
  omega

omit [Fintype I] in
theorem unique_miss (l : Line A) (r : Line B) (dis : Disjoint A B)
    (all : ∀ i, ((A ∪ B).filter fun x => h x i = 1).card = 4)
    (i : I) : ∃! x, x ∈ A ∧ h x i = 0 := by
  have la := l.hits h i
  have lb := r.hits h i
  have cnt := all i
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (dis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at cnt
  have d := Finset.card_filter_add_card_filter_not (s:=A) (fun x => h x i = 1)
  rw [l.size] at d
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp
    (show (A.filter fun x => ¬h x i = 1).card = 1 by omega)
  have m : x ∈ A ∧ h x i ≠ 1 := Finset.mem_filter.mp (hx.symm ▸ Finset.mem_singleton_self x)
  refine ⟨x,⟨m.1,(Expansion.binary_scalar _).resolve_right m.2⟩,?_⟩
  rintro y ⟨hy,ey⟩
  have e : y ∈ A.filter (fun z => ¬h z i = 1) := Finset.mem_filter.mpr
    ⟨hy,by rw [ey]; exact zero_ne_one⟩
  rwa [hx,Finset.mem_singleton] at e

def missing (h : X →ₗ[F] (I → F)) (x : X) :=
  Finset.univ.filter fun i => h x i = 0

@[simp] theorem mem_missing {x : X} {i : I} : i ∈ missing h x ↔ h x i = 0 := by
  simp [missing]

structure Pattern (h : X →ₗ[F] (I → F)) (A B : Finset X) : Prop where
  left : Line A
  right : Line B
  dis : Disjoint A B
  length : Fintype.card I = 18
  wt : ∀ x ∈ A ∪ B, (ones h Finset.univ x).card = 12
  col : ∀ i, ((A ∪ B).filter fun x => h x i = 1).card = 4
  limit : ∀ T : Finset I, (∀ i ∈ T, ∀ j ∈ T, ∀ x ∈ A ∪ B, h x i = h x j) → T.card ≤ 2

namespace Pattern
variable (p : Pattern h A B)
include p

theorem flip : Pattern h B A := by
  refine ⟨p.right,p.left,p.dis.symm,p.length,?_,?_,?_⟩ <;> rw [Finset.union_comm]
  · exact p.wt
  · exact p.col
  exact p.limit

theorem miss (i : I) : ∃! x, x ∈ A ∧ h x i = 0 :=
  unique_miss p.left p.right p.dis p.col i

theorem at_other {x y : X} (mx : x ∈ A) (my : y ∈ A) (ne : x ≠ y)
    {i : I} (mi : i ∈ missing h x) : h y i = 1 :=
  (Expansion.binary_scalar _).resolve_left (fun d =>
    ne ((p.miss i).unique ⟨mx,mem_missing.mp mi⟩ ⟨my,d⟩))

theorem agree {x : X} (mx : x ∈ A) {i j : I} (mi : i ∈ missing h x)
    (mj : j ∈ missing h x) (y) (my : y ∈ A) : h y i = h y j := by
  by_cases e : x = y
  · subst y; exact (mem_missing.mp mi).trans (mem_missing.mp mj).symm
  exact (p.at_other mx my e mi).trans (p.at_other mx my e mj).symm

theorem group_size {x : X} (mx : x ∈ A) : (missing h x).card = 6 := by
  have n := p.wt x (Finset.mem_union_left _ mx)
  have z : (Finset.univ.filter fun i => ¬ h x i = 1) = missing h x := by
    ext i
    rcases Expansion.binary_scalar (h x i) with e|e <;> simp [e]
  have k := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => h x i = 1)
  rw [z,Finset.card_univ,p.length] at k
  unfold ones at n
  omega

theorem cells {x y : X} (mx : x ∈ A) (my : y ∈ B) :
    (missing h x ∩ missing h y).card = 2 := by
  let T := fun z => missing h x ∩ missing h z
  have lim (z) (mz : z ∈ B) : (T z).card ≤ 2 := by
    apply p.limit
    intro i mi j mj w mw
    obtain ⟨ix,iz⟩ := Finset.mem_inter.mp mi
    obtain ⟨jx,jz⟩ := Finset.mem_inter.mp mj
    rcases Finset.mem_union.mp mw with m|m
    · exact p.agree mx ix jx w m
    exact p.flip.agree mz iz jz w m
  have sub : missing h x ⊆ B.biUnion T := by
    intro i mi
    obtain ⟨z,⟨mz,n⟩,_⟩ := p.flip.miss i
    exact Finset.mem_biUnion.mpr ⟨z,mz,Finset.mem_inter.mpr ⟨mi,mem_missing.mpr n⟩⟩
  have d : (∑ z ∈ B, (T z).card) = ∑ _ ∈ B, 2 := by
    refine le_antisymm (Finset.sum_le_sum lim) ?_
    rw [Finset.sum_const,p.right.size,smul_eq_mul]
    exact (p.group_size mx).symm.le.trans ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
  exact (Finset.sum_eq_sum_iff_of_le lim).mp d y my

theorem cross_weight {x y : X} (mx : x ∈ A) (my : y ∈ B) :
    (ones h Finset.univ (x+y)).card = 8 := by
  let P := missing h x
  let Q := missing h y
  have eq : ones h Finset.univ (x+y) = (P ∪ Q) \ (P ∩ Q) := by
    ext i
    rcases Expansion.binary_scalar (h x i) with a|a <;>
      rcases Expansion.binary_scalar (h y i) with b|b <;>
        simp [ones,P,Q,a,b,twice]
  have sub : P ∩ Q ⊆ P ∪ Q := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [eq,Finset.card_sdiff_of_subset sub]
  have e := Finset.card_union_add_card_inter P Q
  have u : P.card = 6 := p.group_size mx
  have v : Q.card = 6 := p.flip.group_size my
  have w : (P ∩ Q).card = 2 := p.cells mx my
  omega
end Pattern
end

end Audit43.Binary.Square
end

-- Mixed
/-! Finding a row on which all three mixed sums have rank two. -/
noncomputable section
namespace Audit43.Binary.Square
open Module Costing Twenty
open scoped Classical
open Expansion

variable {Z : Space} {I : Type} [Fintype I] {h : Z →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}

theorem rank_sum (x y : Z) : xr (x+y) ≤ xr x + xr y := by
  let E := (evaluate Z).range
  let p := (ev E x).range
  let q := (ev E y).range
  have le : (ev E (x+y)).range ≤ p ⊔ q := by
    rintro _ ⟨v,rfl⟩
    change v.val (x+y) ∈ _
    rw [map_add]
    exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨v,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono le).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq p q))

theorem rank_small {x : Z} (low : xr x ≤ 1) :
    ∃ v : V, Thin (evaluate Z).range x v := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp
    (show finrank F (ev (evaluate Z).range x).range ≤ 1 from low)
  refine ⟨v.val,?_⟩
  intro e he
  let g : (evaluate Z).range := ⟨e,he⟩
  obtain ⟨c,hc⟩ := hv ⟨e x,g,rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩

theorem line_impossible {x y : Z} (ap : Apart (evaluate Z).range)
    (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) {v w t : V}
    (tx : Thin (evaluate Z).range x v) (ty : Thin (evaluate Z).range y w)
    (tz : Thin (evaluate Z).range (x+y) t) : False := by
  obtain ⟨e,he,ex,ey⟩ := ap.rows nx ny ne tx ty
  have z := tz e he
  rw [map_add,ey,add_zero] at z
  have eq : v = t := ((on_line (tx e he)).resolve_left ex).symm.trans
    ((on_line z).resolve_left ex)
  have bad := ap.images nx (mt (add_zero_iff x y).mp ne) tx (eq.symm ▸ tz)
  exact ny (add_left_cancel (bad.symm.trans (add_zero _).symm))

theorem small_union {x y : Z} (hx : (ones h Finset.univ x).card = 8)
    (hy : (ones h Finset.univ y).card = 8)
    (hz : (ones h Finset.univ (x+y)).card = 8) :
    (ones h Finset.univ x ∪ ones h Finset.univ y).card = 12 := by
  let P := ones h Finset.univ x
  let Q := ones h Finset.univ y
  have eq : ones h Finset.univ (x+y) = (P ∪ Q) \ (P ∩ Q) := by
    ext i
    rcases binary_scalar (h x i) with a|a <;>
      rcases binary_scalar (h y i) with b|b <;>
        simp [ones,P,Q,a,b,twice]
  have sub : P ∩ Q ⊆ P ∪ Q := Finset.inter_subset_left.trans Finset.subset_union_left
  rw [eq,Finset.card_sdiff_of_subset sub] at hz
  have e := Finset.card_union_add_card_inter P Q
  change P.card = 8 at hx
  change Q.card = 8 at hy
  change (P ∪ Q).card = 12
  omega

theorem no_light_line (planes : PlaneBound h 13) {x y : Z}
    (hx : (ones h Finset.univ x).card = 8) (hy : (ones h Finset.univ y).card = 8)
    (hz : (ones h Finset.univ (x+y)).card = 8)
    (a : xr x ≤ 1) (b : xr y ≤ 1) (c : xr (x+y) ≤ 1) : False := by
  classical
  let s := ones h Finset.univ x ∪ ones h Finset.univ y
  let q := (readAt sᶜ).comp h
  let K := q.ker.map Z.subtype
  have le : K ≤ Z := Z.map_subtype_le _
  have free : NoRuling K := by
    intro L l r
    have d := planes L (l.trans le) r s (by
      intro z m i miss
      obtain ⟨u,hu,e⟩ := l m
      rw [← show u = z from Subtype.ext e]
      exact congrFun (LinearMap.mem_ker.mp hu) ⟨i,Finset.mem_compl.mpr miss⟩)
    have ct : s.card = 12 := small_union hx hy hz
    omega
  have member (z : Z) (sub : ones h Finset.univ z ⊆ s) : z.val ∈ K := by
    refine ⟨z,LinearMap.mem_ker.mpr ?_,rfl⟩
    ext i
    exact (binary_scalar (h z i.val)).resolve_right (fun e =>
      Finset.mem_compl.mp i.property (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)))
  let u : K := ⟨x.val,member x Finset.subset_union_left⟩
  let v : K := ⟨y.val,member y Finset.subset_union_right⟩
  have nz (z : Z) (d : (ones h Finset.univ z).card = 8) : z ≠ 0 := by
    intro e
    simp [e,ones] at d
  have thin (z : K) (low : xr (Submodule.inclusion le z) ≤ 1) :
      ∃ w, Thin (evaluate K).range z w := by
    obtain ⟨w,t⟩ := rank_small low
    refine ⟨w,?_⟩
    rintro _ ⟨j,rfl⟩
    exact t _ ⟨j,rfl⟩
  obtain ⟨_,tu⟩ := thin u a
  obtain ⟨_,tv⟩ := thin v b
  obtain ⟨_,ts⟩ := thin (u+v) c
  exact line_impossible (x:=u) (y:=v) free.apart (fun e => nz _ hx (Subtype.ext (congrArg (fun t : K => t.val) e)))
    (fun e => nz _ hy (Subtype.ext (congrArg (fun t : K => t.val) e)))
    (fun e => nz _ hz ((add_zero_iff x y).mpr (Subtype.ext (congrArg (fun t : K => t.val) e)))) tu tv ts

variable {A B : Finset Z}

theorem pair_add (x y z : Z) : (x+z)+(y+z) = x+y := by
  rw [add_add_add_comm,twice,add_zero]

theorem all_twos (rep : Formula Z h a b) (planes : PlaneBound h 13)
    (p : Pattern h A B) (fullRank : ∀ x ∈ A ∪ B, xr x = 3) :
    ∃ x ∈ A, ∀ y ∈ B, xr (x+y) = 2 := by
  classical
  by_contra! bad
  have every (x) (mx : x ∈ A) : ∃ y ∈ B, xr (x+y) ≤ 1 := by
    obtain ⟨y,my,n⟩ := bad x mx
    have low := word_cost rep (x+y)
    rw [p.cross_weight mx my] at low
    exact ⟨y,my,by omega⟩
  choose f belong low using every
  let g := fun x => if m : x ∈ A then f x m else 0
  have inB (x) (m : x ∈ A) : g x ∈ B := by
    rw [show g x = f x m from dite_eq_left m]
    exact belong _ _
  have rank (x) (m : x ∈ A) : xr (x+g x) ≤ 1 := by
    rw [show g x = f x m from dite_eq_left m]
    exact low _ _
  have inj : Set.InjOn g A := by
    intro x mx y my eq
    by_contra ne
    have sum := rank_sum (x+g x) (y+g y)
    rw [eq,pair_add,fullRank _ (Finset.mem_union_left _ (p.left.close mx my ne))] at sum
    have k := rank x mx
    rw [eq] at k
    have := rank y my
    omega
  have onto : A.image g = B := by
    apply Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr inB)
    rw [Finset.card_image_of_injOn inj,p.left.size,p.right.size]
  obtain ⟨x,y,z,xy,xz,yz,hA⟩ := Finset.card_eq_three.mp p.left.size
  have mx : x ∈ A := by simp [hA]
  have my : y ∈ A := by simp [hA]
  have mz : z ∈ A := by simp [hA]
  have add : (x+g x)+(y+g y) = z+g z := by
    have l := p.left.zero
    have r := p.right.zero
    rw [← onto,Finset.sum_image inj] at r
    rw [hA,Finset.sum_insert (by simp [xy,xz]),Finset.sum_insert (by simp [yz]),
      Finset.sum_singleton,← add_assoc] at l r
    rw [add_add_add_comm,(add_zero_iff _ _).mp l,(add_zero_iff _ _).mp r]
  apply no_light_line planes (p.cross_weight mx (inB x mx)) (p.cross_weight my (inB y my))
    _ (rank x mx) (rank y my)
  · rw [add]; exact rank z mz
  rw [add]; exact p.cross_weight mz (inB z mz)

end Audit43.Binary.Square
end

noncomputable section
namespace Audit43.Binary.Square
open Module Costing Twenty
open scoped Classical

-- Axes
/-! A coordinate-free obstruction for three rank-two maps on a binary
three-space. Only images and kernels are used. -/
section
namespace Pencil
variable {T U : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    [AddCommGroup U] [Module F U] {X Y Z : T →ₗ[F] U}

theorem outside {P D : Submodule F T} (le : P ≤ D)
    (lim : finrank F D ≤ finrank F P + 1)
    {a b : T} (ad : a ∈ D) (bd : b ∈ D) (ae : a ∉ P) (be : b ∉ P) :
    a+b ∈ P := by
  let L := P ⊔ Submodule.span F {b}
  have up : P < L := lt_of_le_not_ge le_sup_left
    (fun s => be (s ((le_sup_right : Submodule.span F {b} ≤ L) (Submodule.subset_span (Set.mem_singleton _)))))
  have sub : L ≤ D := sup_le le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr bd))
  have less := Submodule.finrank_lt_finrank_of_lt up
  have eq : L = D := Submodule.eq_of_le_of_finrank_le sub (by omega)
  obtain ⟨u,hu,t,ht,rfl⟩ := Submodule.mem_sup.mp (show a ∈ L from eq.symm ▸ ad)
  rcases Expansion.on_line ht with e|e
  · exact False.elim (ae (by simpa [e] using hu))
  simpa only [e,add_assoc,twice,add_zero] using hu

theorem third {P : Submodule F T} (size : finrank F P = 2)
    {x y z : T} (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    x+y = z := by
  have le : Submodule.span F {z} ≤ P := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  have m := outside le (by rw [size,finrank_span_singleton nz]) hx hy
    (fun h => xz ((Expansion.on_line h).resolve_left nx))
    (fun h => yz ((Expansion.on_line h).resolve_left ny))
  exact (Expansion.on_line m).resolve_left (mt (add_zero_iff _ _).mp xy)

structure Axis (X : T →ₗ[F] U) (a : T) : Prop where
  rank : finrank F X.range = 2
  nz : a ≠ 0
  zero : X a = 0
  unique : ∀ x, X x = 0 → x ≠ 0 → x = a

theorem axis (dim : finrank F T = 3) (rk : finrank F X.range = 2) : ∃ a, Axis X a := by
  have d := X.finrank_range_add_finrank_ker
  have dk : finrank F X.ker = 1 := by omega
  have : Nontrivial X.ker := finrank_pos_iff.mp (by omega : 0 < finrank F X.ker)
  obtain ⟨a,na⟩ := exists_ne (0 : X.ker)
  have nz : a.val ≠ 0 := fun h => na (Subtype.ext h)
  refine ⟨a.val,rk,nz,LinearMap.mem_ker.mp a.property,?_⟩
  intro x hx nx
  by_contra ne
  have := two_points X.ker (LinearMap.mem_ker.mpr hx) a.property nx nz ne
  omega

omit [FiniteDimensional F T] in
theorem shared_zero (inj : Function.Injective (X+Y)) {t : T}
    (xt : X t = 0) (yt : Y t = 0) : t = 0 :=
  inj (by rw [map_zero,LinearMap.add_apply,xt,yt,add_zero])

theorem choose_side (dim : finrank F T = 3)
    {a b : T} (A : Axis X a) (B : Axis Y b) (inj : Function.Injective (X+Y))
    {u : U} (hx : u ∈ X.range) (hy : u ∈ Y.range) (nz : u ≠ 0) :
    u = X b ∨ u = Y a := by
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  let P := X.ker ⊔ Y.ker
  have ne : a ≠ b := by
    rintro rfl
    exact A.nz (shared_zero inj A.zero B.zero)
  have big : 2 ≤ finrank F P := two_points P
    ((le_sup_left : X.ker ≤ P) (show a ∈ X.ker from LinearMap.mem_ker.mpr A.zero))
    ((le_sup_right : Y.ker ≤ P) (show b ∈ Y.ker from LinearMap.mem_ker.mpr B.zero)) A.nz B.nz ne
  by_cases mx : x ∈ P
  · obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp mx
    rw [map_add,LinearMap.mem_ker.mp hp,zero_add] at hx
    have e := B.unique q (LinearMap.mem_ker.mp hq)
      (fun z => nz (by rw [← hx,z,map_zero]))
    exact Or.inl (by rw [← e,hx])
  by_cases my : y ∈ P
  · obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp my
    rw [map_add,LinearMap.mem_ker.mp hq,add_zero] at hy
    have e := A.unique p (LinearMap.mem_ker.mp hp)
      (fun z => nz (by rw [← hy,z,map_zero]))
    exact Or.inr (by rw [← e,hy])
  have m := outside (show P ≤ ⊤ from le_top) (by rw [finrank_top]; omega)
    (show x ∈ (⊤ : Submodule F T) from trivial) (show y ∈ (⊤ : Submodule F T) from trivial) mx my
  obtain ⟨p,hp,q,hq,eq⟩ := Submodule.mem_sup.mp m
  have same : x+p = y+q := by
    apply (add_zero_iff _ _).mp
    rw [add_add_add_comm,eq,twice]
  have z := inj (a₁:=x+p) (a₂:=0) (by
    rw [map_zero,LinearMap.add_apply,show X (x+p) = u by
      rw [map_add,LinearMap.mem_ker.mp hp,add_zero,hx],same,map_add,
      LinearMap.mem_ker.mp hq,add_zero,hy,twice])
  exact False.elim (nz (by rw [← hx,(add_zero_iff _ _).mp z,LinearMap.mem_ker.mp hp]))

theorem same (dim : finrank F T = 3)
    {a b : T} (A : Axis X a) (B : Axis Y b) (inj : Function.Injective (X+Y))
    {u v : U} (hx : u ∈ X.range) (hy : u ∈ Y.range) (nz : u ≠ 0)
    (kx : v ∈ X.range) (ky : v ∈ Y.range) (nv : v ≠ 0) : u = v := by
  by_contra ne
  have e := choose_side dim A B inj hx hy nz
  have f := choose_side dim A B inj kx ky nv
  have g := choose_side dim A B inj (X.range.add_mem hx kx) (Y.range.add_mem hy ky)
    (mt (add_zero_iff _ _).mp ne)
  have nu : u+v ≠ u := fun h => nv (add_left_cancel (h.trans (add_zero u).symm))
  have nw : u+v ≠ v := fun h => nz (add_right_cancel (h.trans (zero_add v).symm))
  rcases e with e|e <;> rcases f with f|f <;> rcases g with g|g <;> first
    | exact ne (e.trans f.symm)
    | exact nu (g.trans e.symm)
    | exact nw (g.trans f.symm)

structure Guard (X Y Z : T →ₗ[F] U) (u : U) : Prop where
  nz : u ≠ 0
  left : u ∈ X.range
  right : u ∈ Y.range
  one : u ∉ (X.ker ⊔ Y.ker).map (Z+X)
  two : u ∉ (X.ker ⊔ Y.ker).map (Z+Y)

omit [FiniteDimensional F T] in
theorem Guard.flip {u : U} (h : Guard X Y Z u) : Guard Y X Z u :=
  ⟨h.nz,h.right,h.left,by rw [sup_comm]; exact h.two,by rw [sup_comm]; exact h.one⟩

omit [FiniteDimensional F T] in
theorem flip (inj : Function.Injective (X+Y)) : Function.Injective (Y+X) :=
  add_comm X Y ▸ inj

end Pencil
end

-- Path
/-! Three pairwise guards would force a directed path of length two.
Its middle map gives two incompatible descriptions of an image vector. -/
section
namespace Pencil
variable {T U : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    {X Y Z : T →ₗ[F] U} {u v w : U} {a b c : T}

omit [FiniteDimensional F T] in
theorem no_path (A : Axis X a) (B : Axis Y b) (C : Axis Z c)
    (xy : Function.Injective (X+Y)) (yz : Function.Injective (Y+Z))
    (zx : Function.Injective (Z+X)) (p : Guard X Y Z u) (q : Guard Y Z X v)
    (e : u = X b) (f : v = Y c) : False := by
  have ma : a ∈ X.ker ⊔ Y.ker := (le_sup_left : X.ker ≤ X.ker ⊔ Y.ker)
    (LinearMap.mem_ker.mpr A.zero)
  have mb : b ∈ X.ker ⊔ Y.ker := (le_sup_right : Y.ker ≤ X.ker ⊔ Y.ker)
    (LinearMap.mem_ker.mpr B.zero)
  have ab : a ≠ b := by
    rintro rfl
    exact A.nz (shared_zero xy A.zero B.zero)
  have ut : (X+Y) b = u := by rw [LinearMap.add_apply,B.zero,add_zero,e]
  have pt : (X+Y) a = Y a := by rw [LinearMap.add_apply,A.zero,zero_add]
  have uv : u ≠ v := fun eq => q.one ⟨b,
    (le_sup_left : Y.ker ≤ Y.ker ⊔ Z.ker) (LinearMap.mem_ker.mpr B.zero),ut.trans eq⟩
  have pn : Y a ≠ 0 := fun h => A.nz (shared_zero xy A.zero h)
  have pu : u ≠ Y a := fun eq => ab (xy (pt.trans (eq.symm.trans ut.symm)))
  have pv : v ≠ Y a := by
    intro h
    have yac : a+c ∈ Y.ker := LinearMap.mem_ker.mpr (by rw [map_add,← f,h,twice])
    exact q.one ⟨a, Submodule.mem_sup.mpr
      ⟨a+c,yac,c,LinearMap.mem_ker.mpr C.zero,by rw [add_assoc,twice,add_zero]⟩,pt.trans h.symm⟩
  have add := third B.rank p.right q.left (LinearMap.mem_range_self Y a) p.nz q.nz pn uv pu pv
  have zn : Z a ≠ 0 := fun h => A.nz (shared_zero zx h A.zero)
  have bn : Z b ≠ 0 := fun h => B.nz (shared_zero yz B.zero h)
  have za : Z a ≠ Z b := by
    intro h
    have ac := C.unique (a+b) (by rw [map_add,h,twice]) (mt (add_zero_iff _ _).mp ab)
    exact pv (by rw [f,← ac,map_add,B.zero,add_zero])
  have zb : Z b ≠ v := by
    intro h
    have bc : b = c := yz (by rw [LinearMap.add_apply,LinearMap.add_apply,B.zero,C.zero,
      zero_add,add_zero,h,f])
    exact B.nz (shared_zero yz B.zero (bc.symm ▸ C.zero))
  by_cases zv : Z a = v
  · exact p.two ⟨a,ma,by rw [LinearMap.add_apply,zv,← add,add_left_comm,twice,add_zero]⟩
  have z := third C.rank (LinearMap.mem_range_self Z a) (LinearMap.mem_range_self Z b)
    q.right zn bn q.nz za zv zb
  exact p.two ⟨a+b,Submodule.add_mem _ ma mb,by
    rw [LinearMap.add_apply,map_add,z,map_add,B.zero,add_zero,← add,add_left_comm,twice,add_zero]⟩

theorem no_triangle (dim : finrank F T = 3)
    (A : Axis X a) (B : Axis Y b) (C : Axis Z c)
    (xy : Function.Injective (X+Y)) (yz : Function.Injective (Y+Z))
    (zx : Function.Injective (Z+X)) (p : Guard X Y Z u) (q : Guard Y Z X v)
    (r : Guard Z X Y w) : False := by
  have e := choose_side dim A B xy p.left p.right p.nz
  have f := choose_side dim B C yz q.left q.right q.nz
  have g := choose_side dim C A zx r.left r.right r.nz
  rcases e with e|e
  · rcases f with f|f
    · exact no_path A B C xy yz zx p q e f
    rcases g with g|g
    · exact no_path C A B zx xy yz r p g e
    exact no_path A C B (flip zx) (flip yz) (flip xy) r.flip q.flip g f
  rcases f with f|f
  · rcases g with g|g
    · exact no_path B C A yz zx xy q r f g
    exact no_path B A C (flip xy) (flip zx) (flip yz) p.flip r.flip e g
  exact no_path C B A (flip yz) (flip xy) (flip zx) q.flip p.flip f e

end Pencil
end

-- Output
/-! In a tight slice the active output matrices are a basis for the
space of all four columns in its image. -/
section
variable {Z : Space} {I : Type} [Fintype I] {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)}

def col (H : Space) (A : M) (j : Fin 4) : (evaluate H).range :=
  ⟨_,(fun i => A i j),rfl⟩

theorem col_add (H : Space) (A B : M) (j : Fin 4) :
    col H (A+B) j = col H A j + col H B j :=
  Subtype.ext (map_add (evaluate H) (fun i => A i j) (fun i => B i j))

theorem columns_onto (H : Space) (f : Fin 4 → (evaluate H).range) :
    ∃ A : M, ∀ j, col H A j = f j := by
  have pre (j) : ∃ t, evaluate H t = (f j).val := (f j).property
  choose t ht using pre
  exact ⟨fun i j => t j i,fun j => Subtype.ext (ht j)⟩

def action (x : Z) (A : M) : Fin 4 → V :=
  fun j => ev (evaluate Z).range x (col Z A j)

def out (b : M →ₗ[F] (I → F)) (i : I) : Fin 4 → V :=
  fun j k => b (ruling (unit k) (unit j)) i

def synth (b : M →ₗ[F] (I → F)) (s : Finset I) : (s → F) →ₗ[F] (Fin 4 → V) :=
  ∑ i : s, (LinearMap.proj i).smulRight (out b i.val)

omit [Fintype I] in
theorem synth_apply (b : M →ₗ[F] (I → F)) (s : Finset I) (w : s → F) :
    synth b s w = ∑ i : s, w i • out b i.val := by
  simp [synth,LinearMap.sum_apply]

omit [Fintype I] in
theorem synth_unit (b : M →ₗ[F] (I → F)) (s : Finset I) (i : s) :
    synth b s (fun j => if j = i then 1 else 0) = out b i.val := by
  rw [synth_apply,Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem from_formula (rep : Formula Z h a b) (x : Z) (A : M) :
    action x A = synth b (ones h Finset.univ x) (readAt (ones h Finset.univ x) (a A)) := by
  ext j k
  change mv x.val (fun i => A i j) k = _
  rw [← probe,rep,synth_apply]
  simp only [tri,Finset.sum_apply,Pi.smul_apply,readAt_apply,out,smul_eq_mul]
  rw [← Finset.sum_subtype (ones h Finset.univ x) (fun _ => Iff.rfl)
    (fun i => a A i * b (ruling (unit k) (unit j)) i),ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases Expansion.binary_scalar (h x i) with e|e <;> simp [e]

theorem full_rank_inj {T U : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    [AddCommGroup U] [Module F U] {f : T →ₗ[F] U}
    (big : finrank F T ≤ finrank F f.range) : Function.Injective f := by
  have := f.finrank_range_add_finrank_ker
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

def inc (P : Submodule F V) : (Fin 4 → P) →ₗ[F] (Fin 4 → V) :=
  LinearMap.pi fun j => P.subtype.comp (LinearMap.proj j)

theorem inc_dim (P : Submodule F V) : finrank F (inc P).range = 4 * finrank F P := by
  have inj : Function.Injective (inc P) := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  rw [LinearMap.finrank_range_of_inj inj]
  simp [finrank_pi_fintype]

theorem covers (rep : Formula Z h a b) (x : Z) :
    (inc (ev (evaluate Z).range x).range).range ≤ (synth b (ones h Finset.univ x)).range := by
  rintro _ ⟨w,rfl⟩
  have pre (j) : ∃ t, ev (evaluate Z).range x t = (w j).val := (w j).property
  choose t ht using pre
  obtain ⟨A,g⟩ := columns_onto Z t
  refine ⟨_, (from_formula rep x A).symm.trans ?_⟩
  funext j
  rw [action,g]
  exact ht j

structure Tight (x : Z) (a : M →ₗ[F] (I → F)) (i : I) (D : Fin 4 → V) : Prop where
  image : ∀ j, D j ∈ (ev (evaluate Z).range x).range
  zero : ∀ A, action x A = 0 → a A i = 0
  one : ∀ A, action x A = D → a A i = 1

theorem tight (rep : Formula Z h a b) {x : Z} (eq : (ones h Finset.univ x).card = 4 * xr x)
    {i : I} (hi : h x i = 1) : Tight x a i (out b i) := by
  let s := ones h Finset.univ x
  let k : s := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let P := (ev (evaluate Z).range x).range
  have dim : finrank F (s → F) = finrank F (inc P).range := by
    rw [inc_dim,finrank_pi,Fintype.card_coe]
    exact eq
  have le : (inc P).range ≤ (synth b s).range := covers rep x
  have inj : Function.Injective (synth b s) :=
    full_rank_inj (dim.le.trans (Submodule.finrank_mono le))
  have same := Submodule.eq_of_le_of_finrank_le le ((synth b s).finrank_range_le.trans_eq dim)
  refine ⟨?_,?_,?_⟩
  · have m : out b i ∈ (inc P).range := same.symm ▸
      (show out b i ∈ (synth b s).range from ⟨_,synth_unit b s k⟩)
    obtain ⟨w,e⟩ := m
    intro j
    rw [← e]
    exact (w j).property
  · intro A h0
    have z := inj (((from_formula rep x A).symm.trans h0).trans (map_zero (synth b s)).symm)
    exact congrFun z k
  · intro A h1
    have z := inj (((from_formula rep x A).symm.trans h1).trans (synth_unit b s k).symm)
    exact (congrFun z k).trans (ite_eq_left rfl)

omit [Fintype I] in
theorem Tight.nz {x : Z} {i : I} {D : Fin 4 → V} (t : Tight x a i D) : ∃ j, D j ≠ 0 := by
  by_contra! bad
  have z : action x 0 = 0 := by
    funext j
    have eq : col Z 0 j = 0 := Subtype.ext (map_zero (evaluate Z))
    rw [action,eq,map_zero]
    rfl
  exact zero_ne_one ((t.zero 0 z).symm.trans (t.one 0 (z.trans (funext bad).symm)))
end

end Audit43.Binary.Square
end

noncomputable section
namespace Audit43.Binary.Square
open Module Costing Twenty
open scoped Classical
open Pencil

-- Guard
/-! A common active position in four tight words protects the image
intersection of a pair from two sums of kernels. -/
section
variable {Z : Space} {I : Type} {a : M →ₗ[F] (I → F)}
    {x y z w : Z} {i : I} {D : Fin 4 → V}

abbrev act {H : Space} (v : H) := ev (evaluate H).range v

theorem act_add (v w : Z) : act (v+w) = act v + act w :=
  LinearMap.ext fun t => map_add t.val v w

theorem avoid (tx : Tight x a i D) (ty : Tight y a i D) (tw : Tight w a i D)
    (inside : ∀ j, D j ∈ ((act x).ker ⊔ (act y).ker).map (act w)) : False := by
  have decomp (j) : ∃ t s : (evaluate Z).range, act x t = 0 ∧ act y s = 0 ∧
      act w (t+s) = D j := by
    obtain ⟨r,m,h⟩ := inside j
    obtain ⟨t,ht,s,hs,rfl⟩ := Submodule.mem_sup.mp m
    exact ⟨t,s,LinearMap.mem_ker.mp ht,LinearMap.mem_ker.mp hs,h⟩
  choose t s ht hs hw using decomp
  obtain ⟨A,g⟩ := columns_onto Z t
  obtain ⟨B,f⟩ := columns_onto Z s
  have z := tx.zero A (funext fun j => by rw [action,g]; exact ht j)
  have v := ty.zero B (funext fun j => by rw [action,f]; exact hs j)
  have o := tw.one (A+B) (funext fun j => by rw [action,col_add,g,f]; exact hw j)
  rw [map_add,Pi.add_apply,z,v,add_zero] at o
  exact zero_ne_one o

theorem common_only {T U : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    [AddCommGroup U] [Module F U] {X Y : T →ₗ[F] U}
    (dim : finrank F T = 3) (rx : finrank F X.range = 2) (ry : finrank F Y.range = 2)
    (inj : Function.Injective (X+Y)) {D : Fin 4 → U} (tx : ∀ k, D k ∈ X.range)
    (ty : ∀ k, D k ∈ Y.range) {j : Fin 4} (nz : D j ≠ 0)
    (P : Submodule F U) (m : D j ∈ P) (k : Fin 4) : D k ∈ P := by
  obtain ⟨u,A⟩ := axis dim rx
  obtain ⟨v,B⟩ := axis dim ry
  by_cases n : D k = 0
  · rw [n]; exact P.zero_mem
  rw [Pencil.same dim A B inj (tx k) (ty k) n (tx j) (ty j) nz]
  exact m

theorem common_ev {W U : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {E : Submodule F (W →ₗ[F] U)}
    {x y : W} (dim : finrank F E = 3) (rx : finrank F (ev E x).range = 2)
    (ry : finrank F (ev E y).range = 2) (inj : Function.Injective (ev E x+ev E y))
    {D : Fin 4 → U} (tx : ∀ k, D k ∈ (ev E x).range)
    (ty : ∀ k, D k ∈ (ev E y).range) {j : Fin 4} (nz : D j ≠ 0)
    (P : Submodule F U) (m : D j ∈ P) (k : Fin 4) : D k ∈ P :=
  common_only (X:=ev E x) (Y:=ev E y) dim rx ry inj tx ty nz P m k

theorem avoid_one (dim : width Z = 3) (rx : xr x = 2) (ry : xr y = 2)
    (inj : Function.Injective (act x + act y)) (tx : Tight x a i D) (ty : Tight y a i D)
    (tw : Tight w a i D) {j : Fin 4} (nz : D j ≠ 0) :
    D j ∉ ((act x).ker ⊔ (act y).ker).map (act w) := by
  intro m
  apply avoid tx ty tw
  exact common_ev (E:=(evaluate Z).range) (x:=x) (y:=y) (D:=D) dim rx ry inj tx.image ty.image nz _ m

theorem guard_of_tight (dim : width Z = 3) (rx : xr x = 2) (ry : xr y = 2)
    (inj : Function.Injective (act x + act y)) (tx : Tight x a i D) (ty : Tight y a i D)
    (tzx : Tight (z+x) a i D) (tzy : Tight (z+y) a i D) :
    ∃ u, Guard (act x) (act y) (act z) u := by
  obtain ⟨j,nz⟩ := tx.nz
  refine ⟨D j,nz,tx.image j,ty.image j,?_,?_⟩
  · rw [← act_add]
    exact avoid_one dim rx ry inj tx ty tzx nz
  rw [← act_add]
  exact avoid_one dim rx ry inj tx ty tzy nz

theorem three_guards {T U : Type} [AddCommGroup T] [Module F T] [FiniteDimensional F T]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {X Y Z : T →ₗ[F] U}
    (dim : finrank F T = 3) (rx : finrank F X.range = 2) (ry : finrank F Y.range = 2)
    (rz : finrank F Z.range = 2)
    (xy : Function.Injective (X+Y)) (yz : Function.Injective (Y+Z))
    (zx : Function.Injective (Z+X)) (p : ∃ u, Guard X Y Z u)
    (q : ∃ v, Guard Y Z X v) (r : ∃ w, Guard Z X Y w) : False := by
  obtain ⟨u,A⟩ := axis dim rx
  obtain ⟨v,B⟩ := axis dim ry
  obtain ⟨w,C⟩ := axis dim rz
  exact no_triangle dim A B C xy yz zx p.choose_spec q.choose_spec r.choose_spec

variable {W U : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] {E : Submodule F (W →ₗ[F] U)}

theorem three_ev {x y z : W} (dim : finrank F E = 3)
    (rx : finrank F (ev E x).range = 2) (ry : finrank F (ev E y).range = 2)
    (rz : finrank F (ev E z).range = 2)
    (xy : Function.Injective (ev E x + ev E y)) (yz : Function.Injective (ev E y + ev E z))
    (zx : Function.Injective (ev E z + ev E x)) (p : ∃ u, Guard (ev E x) (ev E y) (ev E z) u)
    (q : ∃ v, Guard (ev E y) (ev E z) (ev E x) v)
    (r : ∃ w, Guard (ev E z) (ev E x) (ev E y) w) : False :=
  three_guards (X:=ev E x) (Y:=ev E y) (Z:=ev E z) dim rx ry rz xy yz zx p q r

theorem inj_ev {x : W} (dim : finrank F E = 3) (rx : finrank F (ev E x).range = 3) :
    Function.Injective (ev E x) :=
  full_rank_inj (f:=ev E x) (dim.le.trans_eq rx.symm)
end

-- Upgrade
/-! The support pattern supplies all three forbidden intersections. -/
section
variable {Z : Space} {I : Type} [Fintype I] {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {A B : Finset Z}

theorem copy_union {X : Type} {d e : DecidableEq X} {S T : Finset X} {x : X}
    (m : x ∈ @max (Finset X) (@Finset.instMax X d) S T) : x ∈ @max (Finset X) (@Finset.instMax X e) S T := by
  have : d = e := Subsingleton.elim _ _
  subst d
  exact m

theorem row_false (rep : Formula Z h a b) (dim : width Z = 3)
    (p : Pattern h A B) (fp : ∀ x ∈ A ∪ B, xr x = 3)
    {i : Z} (mi : i ∈ A) (r : ∀ j ∈ B, xr (i+j) = 2) : False := by
  have sum (j k : Z) (mj : j ∈ B) (mk : k ∈ B) (ne : j ≠ k) :
      (i+j)+(i+k) ∈ A ∪ B := by
    rw [add_add_add_comm,twice,zero_add]
    exact Finset.mem_union_right _ (p.right.close mj mk ne)
  have inj (j k : Z) (mj : j ∈ B) (mk : k ∈ B) (ne : j ≠ k) :
      Function.Injective (act (i+j)+act (i+k)) := by
    rw [← act_add]
    exact inj_ev (E:=(evaluate Z).range) dim (fp _ (sum j k mj mk ne))
  have small (j : Z) (mj : j ∈ B) : (ones h Finset.univ (i+j)).card = 4 * xr (i+j) := by
    rw [p.cross_weight mi mj,r j mj]
  have big (x : Z) (mx : x ∈ A ∪ B) : (ones h Finset.univ x).card = 4 * xr x := by
    rw [p.wt x (copy_union mx),fp x mx]
  have pair (j k l : Z) (mj : j ∈ B) (mk : k ∈ B) (ml : l ∈ B)
      (jk : j ≠ k) (kl : k ≠ l) (lj : l ≠ j) :
      ∃ u, Guard (act (i+j)) (act (i+k)) (act (i+l)) u := by
    obtain ⟨t,mt⟩ := Finset.card_pos.mp (show 0 < (missing h i ∩ missing h l).card by
      rw [p.cells mi ml]; decide)
    obtain ⟨it,lt⟩ := Finset.mem_inter.mp mt
    have ij : h (i+j) t = 1 := by
      rw [map_add,Pi.add_apply,mem_missing.mp it,zero_add,p.flip.at_other ml mj lj lt]
    have ik : h (i+k) t = 1 := by
      rw [map_add,Pi.add_apply,mem_missing.mp it,zero_add,p.flip.at_other ml mk kl.symm lt]
    have il : h (i+l) t = 0 := by
      rw [map_add,Pi.add_apply,mem_missing.mp it,mem_missing.mp lt,add_zero]
    exact guard_of_tight dim (r j mj) (r k mk) (inj j k mj mk jk)
      (tight rep (small j mj) ij) (tight rep (small k mk) ik)
      (tight rep (big _ (sum l j ml mj lj)) (by rw [map_add,Pi.add_apply,il,zero_add,ij]))
      (tight rep (big _ (sum l k ml mk kl.symm)) (by rw [map_add,Pi.add_apply,il,zero_add,ik]))
  obtain ⟨j,k,l,jk,jl,kl,eq⟩ := Finset.card_eq_three.mp p.right.size
  have mj : j ∈ B := by simp [eq]
  have mk : k ∈ B := by simp [eq]
  have ml : l ∈ B := by simp [eq]
  exact three_ev (E:=(evaluate Z).range) (x:=i+j) (y:=i+k) (z:=i+l)
    dim (r j mj) (r k mk) (r l ml)
    (inj j k mj mk jk) (inj k l mk ml kl) (inj l j ml mj jl.symm)
    (pair j k l mj mk ml jk kl jl.symm) (pair k l j mk ml mj kl jl.symm jk)
    (pair l j k ml mj mk jl.symm jk kl)

theorem no_distinct : ¬ DistinctSquare := by
  rintro ⟨J,inst,H,f,g,d,base,dim,w,cap,rep,planes,_,inj⟩
  obtain ⟨ix,_⟩ := binary_size H
  obtain ⟨ie,_⟩ := binary_size (evaluate H).range
  obtain ⟨n,m,wt,col,lim,tr⟩ := matrix_hits rep base dim w cap inj
  have nz : 0 ∉ full (evaluate H).range := by simp [full]
  obtain ⟨L,R,l,r,dis,eq⟩ := split_lines n nz (sum_full (regular base dim w)) tr
  rw [eq] at wt col lim
  have p : Pattern f L R := ⟨l,r,dis,m,wt,col,lim⟩
  have fp : ∀ x ∈ L ∪ R, xr x = 3 := by
    intro x m
    apply (is_full w x).mp
    rw [eq]
    exact copy_union m
  obtain ⟨i,mi,all⟩ := all_twos rep planes p fp
  exact row_false rep w p fp mi all
end

end Audit43.Binary.Square
end
