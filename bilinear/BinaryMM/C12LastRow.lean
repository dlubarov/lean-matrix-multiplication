import BinaryMM.C11Invertibles

/-!
# 12. The remaining row of equations
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.RowEnd
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- RowEndMixed
/-! Mixed differences exclude a single exceptional ordered pair. -/
section
variable {X : Type} [AddCommGroup X] [Module F X]

theorem separating {x y : X} (nx : x ≠ 0) (ne : x ≠ y) :
    ∃ h : Frequencies X, h x = 1 ∧ h y = 0 := by
  obtain ⟨l,e⟩ := Projective.exists_dual_eq_one F ((add_zero_iff x y).not.mpr ne)
  rw [map_add] at e
  rcases binary_scalar (l y) with z|o
  · exact ⟨l,by rwa [z,add_zero] at e,z⟩
  rw [o] at e
  have f : l x = 0 := add_right_cancel (e.trans (zero_add 1).symm)
  obtain ⟨p,one⟩ := Projective.exists_dual_eq_one F nx
  rcases binary_scalar (p y) with a|b
  · exact ⟨p,one,a⟩
  exact ⟨l+p, by rw [LinearMap.add_apply,f,zero_add,one],
    by rw [LinearMap.add_apply,o,b,twice]⟩

variable [Fintype X] [Fintype (Frequencies X)]

/-- A discrepancy at just one point is impossible by taking the mixed
difference and interchanging the two directions. -/
theorem no_single (size : Fintype.card X = 8) (A : Mask X → ℤ) (p : X × X)
    (ok : p ∈ pairs X) (sp : ∀ z ∈ pairs X, signal A z = if z = p then -8 else 0) :
    False := by
  rcases p with ⟨x,y⟩
  obtain ⟨_,nx,ny,ne⟩ := Finset.mem_filter.mp ok
  change x ≠ 0 at nx
  change y ≠ 0 at ny
  change x ≠ y at ne
  obtain ⟨h,hx,hy⟩ := separating nx ne
  obtain ⟨k,ky,kx⟩ := separating ny ne.symm
  have eq (s t : Frequencies X) :
      -8 * sign (s x + t y) =
      64*A (s,t) - 8*(fiber Prod.fst A s + fiber Prod.snd A t +
        fiber across A (s+t)) + 2*(∑ l, A l) := by
    have e := transform size A (s,t)
    have r : (∑ z ∈ pairs X, signal A z * chi (s,t) z) =
        ∑ z ∈ pairs X, if z = (x,y) then -8*chi (s,t) z else 0 := by
      exact Finset.sum_congr rfl (fun z m => by rw [sp z m,ite_mul,zero_mul])
    rw [r,Finset.sum_ite_eq' _ (x,y),ite_eq_left ok] at e
    exact e
  have hk := eq h k
  have kh := eq k h
  have hz := eq h 0
  have zh := eq 0 h
  have kz := eq k 0
  have zk := eq 0 k
  rw [add_comm k h] at kh
  have o : sign 1 = -1 := by decide
  have z : sign 0 = 1 := by decide
  simp only [hx,hy,ky,kx,LinearMap.zero_apply,add_zero,zero_add,twice,o,z] at hk kh hz zh kz zk
  omega

/-- Restricted signals with either pattern from Section 66 contain a full
line of unit coefficients. -/
theorem forced_line (size : Fintype.card X = 8) (d : Fintype.card (Frequencies X) = 8)
    (A : Mask X → ℤ) (c : A (0,0) = 1) (cap : ∑ l, |A l| ≤ 12)
    (alts : (∀ z ∈ pairs X, signal A z = 0) ∨
      ∃ p ∈ pairs X, ∀ z ∈ pairs X, signal A z = if z = p then -8 else 0) :
    (∀ x, A (x,0) = 1) ∨ (∀ y, A (0,y) = 1) ∨ (∀ z, A (z,z) = 1) := by
  rcases alts with zero | ⟨p,m,t⟩
  · apply line_values d (fiber_budget Prod.fst A cap) (fiber_budget Prod.snd A cap)
      (fiber_budget across A cap) c
    intro x y
    have t := transform size A (x,y)
    rw [Finset.sum_eq_zero (fun z u => by rw [zero z u,zero_mul])] at t
    exact t.symm
  exact (no_single size A p m t).elim
end

-- RowEndMiss
/-! At most one of seven nonzero masks can be supplied by the parity correction. -/
section
variable {D : Type} [AddCommGroup D] [Fintype D] {I : Type}

theorem six_misses (d : Fintype.card D = 8) (u : D → D × D)
    (inj : Function.Injective u) (m : I → D × D)
    (avail : Finset I) (dim : avail.card ≤ 34) (P : Finset I) (sub : P ⊆ avail)
    (extra : D × D) (nz : ∀ x : D, x ≠ 0 → u x = extra ∨ ∃ i ∈ avail, m i = u x)
    (miss : ∀ i ∈ P, ∀ x : D, x ≠ 0 → m i ≠ u x) : P.card ≤ 28 := by
  let T := (Finset.univ.erase (0:D)).image u
  have size : T.card = 7 := by
    unfold T
    rw [Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,d]
  have part : T ⊆ insert extra ((avail \ P).image m) := by
    intro t a
    obtain ⟨x,mem,rfl⟩ := Finset.mem_image.mp a
    have live := (Finset.mem_erase.mp mem).1
    rw [Finset.mem_insert]
    rcases nz x live with e|⟨i,h,v⟩
    · exact Or.inl e
    exact Or.inr (Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr
      ⟨h, fun p => miss i p x live v⟩,v⟩)
  have b := Finset.card_le_card part
  have w := Finset.card_insert_le extra ((avail \ P).image m)
  have k := Finset.card_image_le (s := avail \ P) (f := m)
  rw [Finset.card_sdiff_of_subset sub] at k
  omega

variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X] [Fintype (Frequencies X)]

/-- The three full rulings on the two bottom rows have supports inside the
34 positions. A column on the corresponding mask line misses that ruling. -/
structure Rulings (avail : Finset I) (m : I → Mask X) : Prop where
  cap : avail.card ≤ 34
  first : ∃ P ⊆ avail, 29 ≤ P.card ∧ ∀ i ∈ P, ∀ x : Frequencies X, x ≠ 0 → m i ≠ (x,0)
  second : ∃ P ⊆ avail, 29 ≤ P.card ∧ ∀ i ∈ P, ∀ x : Frequencies X, x ≠ 0 → m i ≠ (0,x)
  diag : ∃ P ⊆ avail, 29 ≤ P.card ∧ ∀ i ∈ P, ∀ x : Frequencies X, x ≠ 0 → m i ≠ (x,x)

/-- Final contradiction from compressed coefficients. The extra mask covers
the one possible nonconstant character contributed by the parity bit. -/
theorem exclude (size : Fintype.card X = 8) (d : Fintype.card (Frequencies X) = 8)
    (A : Mask X → ℤ) (c : A (0,0) = 1) (cap : ∑ l, |A l| ≤ 12)
    (alts : (∀ z ∈ pairs X, signal A z = 0) ∨
      ∃ p ∈ pairs X, ∀ z ∈ pairs X, signal A z = if z = p then -8 else 0)
    {avail : Finset I} {m : I → Mask X} (support : Rulings avail m)
    (extra : Mask X) (covers : ∀ l ≠ (0,0), A l = 1 → l = extra ∨ ∃ i ∈ avail, m i = l) :
    False := by
  rcases forced_line size d A c cap alts with H|H|H
  · obtain ⟨P,u,w,miss⟩ := support.first
    have v := six_misses d (fun x => (x,0)) (fun _ _ e => congrArg Prod.fst e)
      m avail support.cap P u extra (fun x h => covers _ (by simp [h]) (H x)) miss
    omega
  · obtain ⟨P,u,w,miss⟩ := support.second
    have v := six_misses d (fun x => (0,x)) (fun _ _ e => congrArg Prod.snd e)
      m avail support.cap P u extra (fun x h => covers _ (by simp [h]) (H x)) miss
    omega
  · obtain ⟨P,u,w,miss⟩ := support.diag
    have v := six_misses d (fun x => (x,x)) (fun _ _ e => congrArg Prod.fst e)
      m avail support.cap P u extra (fun x h => covers _ (by simp [h]) (H x)) miss
    omega
end

-- RowEndHits
/-! Counting hits of affine bits and summing lower bounds on rows. -/
section
variable {J : Type}

/-- The hit set of a bit on a restricted domain. -/
def active (S : Finset J) (q : J → F) := S.filter fun x => q x = 1

theorem card_active (S : Finset J) (q : J → F) :
    2 * ((active S q).card : ℤ) = S.card - ∑ x ∈ S, sign (q x) := by
  have t (a : F) : sign a = 1 - 2 * (if a = 1 then 1 else 0) := by
    revert a; decide
  simp only [active,t,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole,
    Finset.sum_const,nsmul_eq_mul,mul_one]
  ring

variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

/-- A nonconstant bit on eight points takes each value four times. -/
theorem half (size : Fintype.card X = 8) (l : Frequencies X) (nz : l ≠ 0) (a : F) :
    (active Finset.univ (fun x => l x + a)).card = 4 := by
  have e := card_active Finset.univ (fun x => l x + a)
  simp only [sign_add,← Finset.sum_mul,lin_sum,ite_eq_right nz,zero_mul,
    Finset.card_univ,size] at e
  omega

omit [Module F X] in
theorem pairs_size (size : Fintype.card X = 8) : (pairs X).card = 42 := by
  have t := pair_sum (X := X) (fun _ => 1)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,size] at t
  norm_num at t
  omega

/-- The affine restriction bound on the 42 pairs. -/
theorem affine18 (size : Fintype.card X = 8) (l : Mask X) (a : F)
    (nz : l ≠ 0 ∨ a ≠ 0) :
    18 ≤ (active (pairs X) (fun z => l.1 z.1 + l.2 z.2 + a)).card := by
  by_cases e : l = 0
  · have t := (binary_scalar a).resolve_left (nz.resolve_left (not_not.mpr e))
    subst l
    rw [t]
    simpa [active] using (show 18 ≤ (pairs X).card by rw [pairs_size size]; decide)
  have t := card_active (pairs X) (fun z => l.1 z.1 + l.2 z.2 + a)
  have identity (z : X × X) :
      sign (l.1 z.1 + l.2 z.2 + a) = chi l z * sign a := sign_add _ _
  simp_rw [identity,← Finset.sum_mul,mask_sum size,pairs_size size,ite_eq_right e] at t
  have base : (l.1 = 0 → l.2 ≠ 0) := by
    intro x y
    exact e (Prod.ext x y)
  have non : l.1 + l.2 = 0 → l.1 ≠ 0 ∧ l.2 ≠ 0 := by
    intro h
    rw [add_zero_iff] at h
    exact ⟨fun m => base m (h.symm.trans m),fun m => base (h.trans m) m⟩
  have sg : sign a = 1 ∨ sign a = -1 := by unfold sign; split <;> simp
  rcases sg with u|u <;> rw [u] at t <;> split_ifs at t <;> first | omega | tauto

omit [Module F X] [AddCommGroup X] [Fintype X] in
theorem count_rows (S : Finset (X × X)) (T : Finset X) (k : ℕ)
    (h : ∀ y ∈ T, ∃ R : Finset X, k ≤ R.card ∧ ∀ x ∈ R, (x,y) ∈ S) :
    T.card * k ≤ S.card := by
  let L (y : X) := S.filter fun z => z.2 = y
  have row (y : X) (m : y ∈ T) : k ≤ (L y).card := by
    obtain ⟨R,p,q⟩ := h y m
    have inc : R.image (fun x => (x,y)) ⊆ L y := by
      intro z mz
      obtain ⟨x,mx,rfl⟩ := Finset.mem_image.mp mz
      exact Finset.mem_filter.mpr ⟨q x mx,rfl⟩
    have high := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)] at high
    exact p.trans high
  have dis : Set.PairwiseDisjoint (↑T) L := by
    intro x _ y _ ne
    refine Finset.disjoint_left.mpr ?_
    intro z a b
    exact ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)
  have sub : T.biUnion L ⊆ S := by
    intro z a
    obtain ⟨_,_,m⟩ := Finset.mem_biUnion.mp a
    exact (Finset.mem_filter.mp m).1
  have m := Finset.sum_le_sum row
  rw [Finset.sum_const,smul_eq_mul,← Finset.card_biUnion dis] at m
  exact m.trans (Finset.card_le_card sub)
end

-- RowEndOverlap
/-! For a fixed second row the excluded first rows are 0, a, y and y+a. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

/-- Intersection of the independent pairs and their translate in the first variable. -/
def overlap (a : X) := (pairs X).filter fun z => (z.1+a,z.2) ∈ pairs X

theorem in_overlap {x y a : X} (ny : y ≠ 0) (n : x ≠ 0) (s : x ≠ a)
    (t : x ≠ y) (u : x ≠ y+a) : (x,y) ∈ overlap a :=
  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,n,ny,t⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(add_zero_iff _ _).not.mpr s,ny,
      fun eq => u (by change x+a = y at eq; rw [← eq,add_assoc,twice,add_zero])⟩⟩

omit [Module F X] [AddCommGroup X] [Fintype X] in
theorem lose_two (R : Finset X) (x y : X) :
    R.card ≤ ((R.erase x).erase y).card + 2 := by
  have step (S : Finset X) (a : X) : S.card ≤ (S.erase a).card + 1 := by
    by_cases m : a ∈ S
    · exact (Finset.card_erase_add_one m).symm.le
    rw [Finset.erase_eq_of_notMem m]
    omega
  have := step R x
  have := step (R.erase x) y
  omega

theorem two (size : Fintype.card X = 8) (a : X) (l : Frequencies X)
    (nz : l ≠ 0) (v : l a = 0) (y : X) (ny : y ≠ 0) (ok : y = a ∨ l y = 1)
    (b : F) :
    ∃ R : Finset X, 2 ≤ R.card ∧ ∀ x ∈ R, (x,y) ∈ overlap a ∧ l x + b = 1 := by
  let U := active Finset.univ (fun x => l x + b)
  have n : U.card = 4 := half size l nz b
  by_cases p : y = a ∨ b = 1
  · refine ⟨(U.erase 0).erase a,by have := lose_two U 0 a; omega,?_⟩
    intro x hx
    obtain ⟨s,m⟩ := Finset.mem_erase.mp hx
    obtain ⟨w,k⟩ := Finset.mem_erase.mp m
    have hit : l x + b = 1 := (Finset.mem_filter.mp k).2
    refine ⟨in_overlap ny w s ?_ ?_,hit⟩
    · intro eq
      rcases ok with u|u
      · exact s (eq.trans u)
      rw [eq,u,p.resolve_left (fun e => by rw [e,v] at u; contradiction),twice] at hit
      contradiction
    intro eq
    rcases ok with u|u
    · exact w (by rw [eq,u,twice])
    rw [eq,map_add,v,add_zero,u,p.resolve_left (fun e => by rw [e,v] at u; contradiction),
      twice] at hit
    contradiction
  push Not at p
  refine ⟨(U.erase y).erase (y+a),by have := lose_two U y (y+a); omega,?_⟩
  intro x hx
  obtain ⟨s,m⟩ := Finset.mem_erase.mp hx
  obtain ⟨w,k⟩ := Finset.mem_erase.mp m
  have hit : l x + b = 1 := (Finset.mem_filter.mp k).2
  refine ⟨in_overlap ny ?_ ?_ w s,hit⟩
  · intro e; rw [e,map_zero,zero_add] at hit; exact p.2 hit
  intro e; rw [e,v,zero_add] at hit; exact p.2 hit

theorem four (size : Fintype.card X = 8) (a y : X) (ny : y ≠ 0) :
    ∃ R : Finset X, 4 ≤ R.card ∧ ∀ x ∈ R, (x,y) ∈ overlap a := by
  let U := ((Finset.univ : Finset X).erase 0).erase a
  refine ⟨(U.erase y).erase (y+a),?_,?_⟩
  · have b : 8 ≤ U.card + 2 := by
      unfold U; rw [← size,← Finset.card_univ]; apply lose_two
    have := lose_two U y (y+a)
    omega
  intro x hx
  obtain ⟨s,i⟩ := Finset.mem_erase.mp hx
  obtain ⟨w,j⟩ := Finset.mem_erase.mp i
  obtain ⟨t,h⟩ := Finset.mem_erase.mp j
  exact in_overlap ny (Finset.mem_erase.mp h).1 t w s
end

-- RowEndDerivative
/-! Affine derivatives on a translated set of independent pairs. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

/-- An affine bit with period (a,0) which is nonzero anywhere has at least ten
hits on the overlap. -/
theorem affine10 (size : Fintype.card X = 8) {a : X} (na : a ≠ 0)
    (f : X × X → F) (l m : Frequencies X) (b : F)
    (eqn : ∀ x y, f (x,y) = l x + (m y + b)) (period : l a = 0)
    (nz : ∃ p, f p ≠ 0) : 10 ≤ (active (overlap a) f).card := by
  by_cases z : l = 0
  · let K := active Finset.univ (fun y => m y + b)
    have n : 4 ≤ K.card := by
      by_cases zero : m = 0
      · obtain ⟨⟨x,y⟩,w⟩ := nz
        rw [eqn,z,zero,LinearMap.zero_apply,LinearMap.zero_apply,zero_add,zero_add] at w
        have o := (binary_scalar b).resolve_left w
        simpa [K,zero,o,active] using (show 4 ≤ Fintype.card X by omega)
      exact (half size m zero b).symm.le
    have big : 3 ≤ (K.erase 0).card := by
      by_cases h : 0 ∈ K
      · have := Finset.card_erase_add_one h
        omega
      rw [Finset.erase_eq_of_notMem h]; omega
    apply le_trans (show 10 ≤ (K.erase 0).card * 4 by omega)
    apply count_rows
    intro y t
    obtain ⟨ny,hy⟩ := Finset.mem_erase.mp t
    obtain ⟨R,count,incl⟩ := four size a y ny
    refine ⟨R,count,fun x u => Finset.mem_filter.mpr ⟨incl x u,?_⟩⟩
    rw [eqn,z,LinearMap.zero_apply,zero_add]
    exact (Finset.mem_filter.mp hy).2
  let T := active Finset.univ l
  have q : T.card = 4 := by simpa [T] using half size l z 0
  have w : a ∉ T := by simp [T,active,period]
  have card : (insert a T).card = 5 := by rw [Finset.card_insert_of_notMem w,q]
  apply le_trans (show 10 ≤ (insert a T).card * 2 by omega)
  apply count_rows
  intro y hy
  have mem : y = a ∨ l y = 1 := by
    rcases Finset.mem_insert.mp hy with u|u
    · exact Or.inl u
    exact Or.inr (Finset.mem_filter.mp u).2
  have ny : y ≠ 0 := by
    intro h
    rcases mem with u|u
    · exact na (u.symm.trans h)
    rw [h,map_zero] at u
    contradiction
  obtain ⟨R,count,incl⟩ := two size a l z period y ny mem (m y + b)
  refine ⟨R,count,fun x u => Finset.mem_filter.mpr ⟨(incl x u).1,?_⟩⟩
  rw [eqn]
  exact (incl x u).2

def deriv (q : X × X → F) (a : X) (z : X × X) : F :=
  q z + q (z.1+a,z.2)

/-- If a hit exits the set of independent pairs, it cannot contribute to
either side of the derivative on the overlap. -/
theorem derivative_count (q : X × X → F) (a : X)
    {p : X × X} (m : p ∈ active (pairs X) q) (out : (p.1+a,p.2) ∉ pairs X)
    (few : (active (pairs X) q).card ≤ 5) :
    (active (overlap a) (deriv q a)).card ≤ 8 := by
  let R := (active (pairs X) q).erase p
  have n : R.card ≤ 4 := by
    unfold R; have := Finset.card_erase_add_one m; omega
  let f (z : X × X) := (z.1+a,z.2)
  have inv (z : X × X) : f (f z) = z := by simp [f,add_assoc,twice]
  have introR (z : X × X) (u : z ∈ pairs X) (v : f z ∈ pairs X) (h : q z = 1) :
      z ∈ R := Finset.mem_erase.mpr ⟨by rintro rfl; exact out v,Finset.mem_filter.mpr ⟨u,h⟩⟩
  have sub : active (overlap a) (deriv q a) ⊆ R ∪ R.image f := by
    intro z t
    obtain ⟨s,h⟩ := Finset.mem_filter.mp t
    obtain ⟨u,v⟩ := Finset.mem_filter.mp s
    change q z + q (f z) = 1 at h
    rw [Finset.mem_union]
    rcases binary_scalar (q z) with zero|one
    · rw [zero,zero_add] at h
      exact Or.inr (Finset.mem_image.mpr ⟨f z,introR _ v (by rw [inv];exact u) h,inv z⟩)
    exact Or.inl (introR _ u v one)
  have t := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have y : (R.image f).card ≤ R.card := Finset.card_image_le
  omega
end

-- RowEndPeriods
/-! A quadratic hit forces all six independent pairs on its plane if there are at most five independent hits. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

def Horizontal (q : X × X → F) : Prop :=
  ∀ a : X, ∃ l m : Frequencies X, ∃ b : F,
    ∀ x y, q (x,y) + q (x+a,y) = l x + (m y + b)

/-- On a quadratic with at most five independent hits, a horizontal
translation taking any hit outside the domain must be a period. -/
theorem is_period (size : Fintype.card X = 8) {q : X × X → F}
    (quad : Horizontal q) (few : (active (pairs X) q).card ≤ 5)
    {p : X × X} (m : p ∈ active (pairs X) q) (a : X)
    (out : (p.1+a,p.2) ∉ pairs X) : ∀ x y, q (x+a,y) = q (x,y) := by
  have na : a ≠ 0 := by
    rintro rfl
    apply out
    rw [add_zero]
    exact (Finset.mem_filter.mp m).1
  obtain ⟨l,f,b,e⟩ := quad a
  have per : l a = 0 := by
    have x := e 0 0
    have y := e a 0
    rw [zero_add,map_zero,zero_add,add_comm] at x
    rw [twice,x] at y
    exact (add_right_cancel (y.symm.trans (zero_add _).symm))
  intro x y
  by_contra bad
  have lo := affine10 size na (deriv q a) l f b e per
    ⟨(x,y),(add_zero_iff _ _).not.mpr (Ne.symm bad)⟩
  have hi := derivative_count q a m out few
  omega

omit [Fintype X] in
theorem through {x y : X}
    (q : X → F) (a : ∀ z, q (z+x) = q z) (b : ∀ z, q (z+(x+y)) = q z) :
    ∀ z ∈ ({x,y,x+y} : Finset X), q z = q x := by
  intro z h
  simp only [Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · rfl
  · have t := b x
    rwa [← add_assoc,twice,zero_add] at t
  have v := a 0
  have t := b 0
  rw [zero_add] at v t
  exact t.trans v.symm

theorem period_plane (size : Fintype.card X = 8) {q : X × X → F}
    (quad : Horizontal q) (few : (active (pairs X) q).card ≤ 5)
    {x y : X} (m : (x,y) ∈ active (pairs X) q) :
    ∀ v, ∀ u ∈ ({x,y,x+y} : Finset X), q (u,v) = q (x,v) := by
  have ex := is_period size quad few m x (by simp [pairs,twice])
  have ey := is_period size quad few m (x+y) (by simp [pairs,← add_assoc,twice])
  intro v
  exact through (fun u => q (u,v)) (fun z => ex z v) (fun z => ey z v)

omit [Module F X] in
theorem swap_active (q : X × X → F) (z : X × X) :
    z ∈ active (pairs X) (q ∘ Prod.swap) ↔ z.swap ∈ active (pairs X) q := by
  simp only [active,pairs,Finset.mem_filter,Finset.mem_univ,Function.comp_apply,
    Prod.fst_swap,Prod.snd_swap]
  rw [ne_comm (a := z.1) (b := z.2)]
  tauto

omit [Module F X] in
theorem swap_count (q : X × X → F) :
    (active (pairs X) (q ∘ Prod.swap)).card ≤ (active (pairs X) q).card :=
  Finset.card_le_card_of_injOn Prod.swap (fun z m => (swap_active q z).mp m)
    (fun _ _ _ _ e => congrArg Prod.swap e)
end

-- RowEndSix
/-! If any hit exists, the two sets of periods force six ordered pairs at once. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]

/-- Restriction bound (132), using only affine horizontal and vertical derivatives. -/
theorem six_hits (size : Fintype.card X = 8) {q : X × X → F}
    (hor : Horizontal q) (vert : Horizontal (q ∘ Prod.swap))
    (few : (active (pairs X) q).card ≤ 5) :
    ∀ z ∈ pairs X, q z = 0 := by
  rintro ⟨x,y⟩ p
  by_contra bad
  have hit := (binary_scalar _).resolve_left bad
  have m : (x,y) ∈ active (pairs X) q := Finset.mem_filter.mpr ⟨p,hit⟩
  have n : (y,x) ∈ active (pairs X) (q ∘ Prod.swap) := (swap_active q _).mpr m
  have hor' := period_plane size hor few m
  have vert' := period_plane size vert ((swap_count q).trans few) n
  obtain ⟨_,nx,ny,ne⟩ := Finset.mem_filter.mp p
  change x ≠ 0 at nx
  change y ≠ 0 at ny
  change x ≠ y at ne
  let T : Finset X := {x,y,x+y}
  have nt : ∀ v ∈ T, v ≠ 0 := by
    intro v h
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · exact nx
    · exact ny
    exact (add_zero_iff x y).not.mpr ne
  have card : T.card = 3 := by
    unfold T
    rw [Finset.card_insert_of_notMem (by simp [ne,ny]),Finset.card_insert_of_notMem
      (by simp [nx]),Finset.card_singleton]
  have low : T.card * 2 ≤ (active (pairs X) q).card := by
    apply count_rows
    intro v hv
    refine ⟨T.erase v,by have := Finset.card_erase_add_one hv; omega,?_⟩
    intro u hu
    obtain ⟨uv,h⟩ := Finset.mem_erase.mp hu
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,nt u h,nt v hv,uv⟩,?_⟩
    have vv : v ∈ ({y,x,y+x} : Finset X) := by
      rw [add_comm y x,Finset.insert_comm]
      exact hv
    exact (hor' v u h).trans ((vert' x v vv).trans hit)
  omega
end

-- RowEndAffine
/-! Parity of a halved integer character sum is affine, without any normal form conversion. -/
section
/-- Parity of a signed integer, as a field element. -/
def lowbit (x : ℤ) : F := if 2 ∣ x then 0 else 1

theorem lowbit_add (x y : ℤ) : lowbit (x+y) = lowbit x + lowbit y := by
  unfold lowbit
  split_ifs <;> first | decide | omega

theorem lowbit_same (x y : ℤ) (p : 2 ∣ x-y) : lowbit x = lowbit y := by
  unfold lowbit
  split_ifs <;> first | rfl | omega

variable {X : Type} [AddCommGroup X] [Module F X] [Fintype (Frequencies X)]

omit [Fintype (Frequencies X)] in
theorem chi_shift (l : Mask X) (z t : X × X) :
    chi l (z+t) = chi l z * chi l t := by
  simp only [chi,Prod.fst_add,Prod.snd_add,map_add,← sign_add]
  congr 1
  abel

/-- The half difference of a character sum is another integral character sum. -/
def difference (A : Mask X → ℤ) (t : X × X) (l : Mask X) : ℤ :=
  if chi l t = 1 then 0 else -A l

theorem signal_diff (A : Mask X → ℤ) (z t : X × X) :
    signal A (z+t) - signal A z = 2 * signal (difference A t) z := by
  simp only [signal,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [chi_shift]
  unfold difference
  have u : chi l t = 1 ∨ chi l t = -1 := by unfold chi sign; split <;> simp
  rcases u with u|u <;> rw [u] <;> simp
  ring

theorem same_parity (A : Mask X → ℤ) (z w : X × X) :
    2 ∣ signal A z - signal A w :=
  ⟨signal (difference A (w+z)) w, by
    simpa only [← add_assoc,twice,zero_add] using signal_diff A w (w+z)⟩

def halfbit (A : Mask X → ℤ) (z : X × X) := lowbit (signal A z / 2)

/-- Dividing an integral character sum by two and taking the low bit gives
an affine function. The division is Euclidean, even for odd totals. -/
theorem halfbit_add (A : Mask X → ℤ) (z t : X × X) :
    halfbit A (z+t) = halfbit A z + halfbit A t + halfbit A 0 := by
  have d := signal_diff A z t
  have w := signal_diff A 0 t
  rw [zero_add] at w
  have p := same_parity (difference A t) z 0
  unfold halfbit
  rw [←lowbit_add,←lowbit_add]
  apply lowbit_same
  omega

omit [Fintype (Frequencies X)] in
theorem affine_of_add (f : X × X → F)
    (e : ∀ z t, f (z+t) = f z + f t + f 0) :
    ∃ l m : Frequencies X, ∃ b : F, ∀ x y, f (x,y) = l x + (m y + b) := by
  let d : X × X →ₗ[F] F :=
    { toFun := fun z => f z + f 0
      map_add' := by
        intro z t
        rw [e]
        abel
      map_smul' := by
        intro c z
        rcases binary_scalar c with rfl|rfl <;> simp [twice] }
  refine ⟨d.comp (LinearMap.inl F X X),d.comp (LinearMap.inr F X X),f 0,?_⟩
  intro x y
  change f (x,y) = f (x,0) + f 0 + (f (0,y) + f 0 + f 0)
  have t := e (x,0) (0,y)
  rw [Prod.mk_add_mk,add_zero,zero_add] at t
  rw [t,add_assoc (f (0,y)),twice,add_zero]
  abel
end

-- RowEndDivisibility
/-! A small integral signal has restricted values divisible by eight. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype (Frequencies X)]

def quarterbit (A : Mask X → ℤ) (z : X × X) := lowbit (signal A z / 4)

/-- Once the signal is divisible by four, dividing by four gives a low
bit whose derivatives are affine. -/
theorem quarter_diff (A : Mask X → ℤ) (div : ∀ z, 4 ∣ signal A z) (t z : X × X) :
    quarterbit A z + quarterbit A (z+t) = halfbit (difference A t) z := by
  have a := div z
  have b := div (z+t)
  have e := signal_diff A z t
  unfold quarterbit halfbit
  rw [←lowbit_add]
  apply lowbit_same
  omega

theorem horizontal (A : Mask X → ℤ) (div : ∀ z, 4 ∣ signal A z) :
    Horizontal (quarterbit A) ∧ Horizontal (quarterbit A ∘ Prod.swap) := by
  constructor
  · intro a
    obtain ⟨l,m,b,h⟩ := affine_of_add _ (halfbit_add (difference A (a,0)))
    refine ⟨l,m,b,fun x y => ?_⟩
    have t := quarter_diff A div (a,0) (x,y)
    rw [Prod.mk_add_mk,add_zero,h] at t
    exact t
  intro a
  obtain ⟨l,m,b,h⟩ := affine_of_add _ (halfbit_add (difference A (0,a)))
  refine ⟨m,l,b,fun x y => ?_⟩
  have t := quarter_diff A div (0,a) (y,x)
  rw [Prod.mk_add_mk,add_zero,h,add_left_comm (l y)] at t
  exact t

variable [Fintype X]

omit [Fintype X] in
theorem hit_price (S : Finset (X × X)) (f : X × X → F) (A : Mask X → ℤ) (k : ℤ)
    (lo : ∀ z, f z = 1 → k ≤ |signal A z|) :
    (active S f).card * k ≤ ∑ z ∈ S, |signal A z| := by
  have t := Finset.sum_le_sum (s := active S f)
    (fun z m => lo z (Finset.mem_filter.mp m).2)
  rw [Finset.sum_const,nsmul_eq_mul] at t
  exact t.trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ S) (fun _ _ _ => abs_nonneg _))

theorem even_all (size : Fintype.card X = 8) (A : Mask X → ℤ)
    (lo : ∑ z ∈ pairs X, |signal A z| ≤ 22) (p : X × X) :
    2 ∣ signal A p := by
  by_contra bad
  have lower (z : X × X) (_ : z ∈ pairs X) : (1:ℤ) ≤ |signal A z| := by
    have := same_parity A z p
    have u := le_abs_self (signal A z)
    have v := neg_le_abs (signal A z)
    omega
  have t := Finset.sum_le_sum lower
  rw [Finset.sum_const,pairs_size size,nsmul_eq_mul] at t
  omega

theorem four_all (size : Fintype.card X = 8) (A : Mask X → ℤ)
    (lo : ∑ z ∈ pairs X, |signal A z| ≤ 22) (p : X × X) :
    4 ∣ signal A p := by
  have hi := hit_price (pairs X) (halfbit A) A 2 (by
    intro z hz
    have d := even_all size A lo z
    have u := le_abs_self (signal A z)
    have v := neg_le_abs (signal A z)
    unfold halfbit lowbit at hz
    split at hz <;> first | contradiction | omega)
  obtain ⟨l,m,b,e⟩ := affine_of_add _ (halfbit_add A)
  by_cases nz : (l,m) ≠ (0,0) ∨ b ≠ 0
  · have t := affine18 size (l,m) b nz
    have eq : halfbit A = (fun z : X × X => l z.1 + m z.2 + b) := by
      funext z
      rcases z with ⟨x,y⟩
      exact (e x y).trans (add_assoc _ _ _).symm
    rw [eq] at hi
    change 18 ≤ (active (pairs X) (fun z => l z.1 + m z.2 + b)).card at t
    omega
  push Not at nz
  obtain ⟨a,b'⟩ := Prod.mk.inj nz.1
  subst l; subst m
  rcases p with ⟨x,y⟩
  have t := e x y
  simp only [LinearMap.zero_apply,nz.2,zero_add,halfbit,lowbit] at t
  have u := even_all size A lo (x,y)
  split at t <;> first | contradiction | omega

theorem eight_on_pairs (size : Fintype.card X = 8) (A : Mask X → ℤ)
    (lo : ∑ z ∈ pairs X, |signal A z| ≤ 22) (p : X × X) (hp : p ∈ pairs X) :
    8 ∣ signal A p := by
  have div := four_all size A lo
  have hi := hit_price (pairs X) (quarterbit A) A 4 (by
    intro z hz
    have d := div z
    have u := le_abs_self (signal A z)
    have v := neg_le_abs (signal A z)
    unfold quarterbit lowbit at hz
    split at hz <;> first | contradiction | omega)
  obtain ⟨hor,vert⟩ := horizontal A div
  have t := six_hits size hor vert (by omega) p hp
  unfold quarterbit lowbit at t
  have g := div p
  split at t <;> first | contradiction | omega
end

-- RowEndSignal
/-! Combining rounding and Fourier expansion for the last type. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X] [Fintype (Frequencies X)]

/-- Both inequalities in (131) and the pointwise lower bound for the
deviation, in terms of the unscaled signed signal. -/
structure Light (f : X × X → ℤ) : Prop where
  mass : ∑ z ∈ pairs X, |f z| ≤ 22
  lower : -14 ≤ ∑ z ∈ pairs X, f z
  upper : ∀ z ∈ pairs X, f z ≤ 4

theorem alternatives (size : Fintype.card X = 8) {A : Mask X → ℤ}
    (small : Light (signal A)) :
    (∀ z ∈ pairs X, signal A z = 0) ∨
      ∃ p ∈ pairs X, ∀ z ∈ pairs X, signal A z = if z = p then -8 else 0 := by
  have div := eight_on_pairs size A small.mass
  have neg (z : X × X) (m : z ∈ pairs X) : signal A z ≤ 0 := by
    have := div z m
    have h := small.upper z m
    omega
  by_cases e : ∀ z ∈ pairs X, signal A z = 0
  · exact Or.inl e
  push Not at e
  obtain ⟨p,m,hp⟩ := e
  have lower := small.lower
  rw [← Finset.sum_erase_add _ _ m] at lower
  have n : (∑ z ∈ (pairs X).erase p, signal A z) ≤ 0 :=
    Finset.sum_nonpos (fun z u => neg z (Finset.mem_erase.mp u).2)
  have val : signal A p = -8 := by
    have := div p m
    have u := neg p m
    omega
  right
  refine ⟨p,m,?_⟩
  intro z t
  split
  next u => exact u.symm ▸ val
  next u =>
    have q := div z t
    have v := neg z t
    rw [← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨u,t⟩)] at lower
    have b : (∑ x ∈ ((pairs X).erase p).erase z, signal A x) ≤ 0 :=
      Finset.sum_nonpos (fun x y => neg x (Finset.mem_erase.mp (Finset.mem_erase.mp y).2).2)
    omega

/-- Both rounding and Fourier exclusion, starting from the three bounds
on the signal and the available mask data. -/
theorem signal_out {I : Type} (size : Fintype.card X = 8)
    (d : Fintype.card (Frequencies X) = 8)
    {A : Mask X → ℤ} (c : A (0,0) = 1) (cap : ∑ l, |A l| ≤ 12)
    (small : Light (signal A)) {avail : Finset I} {m : I → Mask X}
    (support : Rulings avail m) (extra : Mask X)
    (covers : ∀ l ≠ (0,0), A l = 1 → l = extra ∨ ∃ i ∈ avail, m i = l) :
    False :=
  exclude size d A c cap (alternatives size small) support extra covers
end

-- RowEndList
/-! Expand a list of original columns and one parity term, and bound the total absolute coefficient sum. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type}

def series (J : Finset I) (m : I → Mask X) (d : I → F)
    (p : Mask X) (e : ℤ) (z : X × X) :=
  1 + (∑ i ∈ J, sign (d i) * chi (m i) z) + e * chi p z

def coeff (J : Finset I) (m : I → Mask X) (d : I → F)
    (p : Mask X) (e : ℤ) (l : Mask X) :=
  (if l = 0 then 1 else 0 : ℤ) +
    (∑ i ∈ J, if m i = l then sign (d i) else 0) + (if p = l then e else 0)

variable {J : Finset I} {m : I → Mask X} {d : I → F} {p : Mask X} {e : ℤ}

theorem sign_abs (b : F) : |sign b| = 1 := by revert b; decide

theorem coeff_zero (nz : ∀ i ∈ J, m i ≠ 0) (extra : p = 0 → e = 0) :
    coeff J m d p e (0,0) = 1 := by
  change coeff J m d p e 0 = 1
  unfold coeff
  rw [Finset.sum_eq_zero (fun i h => ite_eq_right (nz i h))]
  by_cases t : p = 0
  · simp [extra t]
  simp [t]

theorem coeff_present (l : Mask X) (nz : l ≠ (0,0)) (v : coeff J m d p e l = 1) :
    l = p ∨ ∃ i ∈ J, m i = l := by
  change l ≠ 0 at nz
  by_contra! bad
  unfold coeff at v
  rw [ite_eq_right nz,ite_eq_right (Ne.symm bad.1),
    Finset.sum_eq_zero (fun i h => ite_eq_right (bad.2 i h))] at v
  norm_num at v

variable [Fintype (Frequencies X)]

theorem coeff_series (J : Finset I) (m : I → Mask X) (d : I → F) (p : Mask X) (e : ℤ) :
    signal (coeff J m d p e) = series J m d p e := by
  funext z
  simp only [signal,coeff,series,add_mul,Finset.sum_add_distrib,Finset.sum_mul,ite_mul,
    zero_mul,one_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := J)]
  simp [chi,sign]

theorem coeff_bound (J : Finset I) (m : I → Mask X) (d : I → F) (p : Mask X) (e : ℤ) :
    ∑ l, |coeff J m d p e l| ≤ 1 + J.card + |e| := by
  have row (l : Mask X) (_ : l ∈ Finset.univ) :
      |coeff J m d p e l| ≤
      (if l = 0 then 1 else 0) + (∑ i ∈ J, if m i = l then (1:ℤ) else 0) +
      (if p = l then |e| else 0) := by
    unfold coeff
    refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
    · refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · split <;> simp
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      exact Finset.sum_le_sum (fun i _ => by split <;> simp [sign_abs])
    split <;> simp
  have s := Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_comm (s := Finset.univ) (t := J)] at s
  simpa using s
end

-- RowEndPrices
/-! Direct pricing of each signed term gives the row weight estimates in the character domain. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X] {I : Type}

theorem table (size : Fintype.card X = 8) (l : Mask X) (nz : l ≠ 0) :
    (∑ z ∈ pairs X, chi l z) = -6 ∨ (∑ z ∈ pairs X, chi l z) = 2 := by
  have base : (l.1 = 0 → l.2 ≠ 0) := by
    intro x y
    exact nz (Prod.ext x y)
  have non : l.1 + l.2 = 0 → l.1 ≠ 0 ∧ l.2 ≠ 0 := by
    intro h
    rw [add_zero_iff] at h
    exact ⟨fun m => base m (h.symm.trans m),fun m => base (h.trans m) m⟩
  rw [mask_sum size,ite_eq_right nz]
  split_ifs <;> first | decide | tauto

theorem price (size : Fintype.card X = 8) (l : Mask X) (nz : l ≠ 0) (d : F) :
    -6 + 4*(one d : ℤ) ≤ ∑ z ∈ pairs X, sign d * chi l z := by
  rw [← Finset.mul_sum]
  rcases table size l nz with h|h <;> rw [h] <;> revert d <;> decide

theorem extra_price (size : Fintype.card X = 8) (p : Mask X) (e : ℤ) (z : p = 0 → e = 0) :
    -6 * |e| ≤ ∑ x ∈ pairs X, e * chi p x := by
  by_cases u : p = 0
  · simp [z u]
  have h := le_abs_self e
  have g := neg_le_abs e
  rw [← Finset.mul_sum]
  rcases table size p u with t|t <;> rw [t] <;> omega

theorem series_total (size : Fintype.card X = 8) (J : Finset I) (m : I → Mask X)
    (d : I → F) (p : Mask X) (e : ℤ) (nz : ∀ i ∈ J, m i ≠ 0) (z : p = 0 → e = 0) :
    42 - 6*((J.card : ℤ)+|e|) + 4*(∑ i ∈ J, (one (d i) : ℤ)) ≤
      ∑ x ∈ pairs X, series J m d p e x := by
  have high := Finset.sum_le_sum (s := J) (fun i h => price size _ (nz i h) (d i))
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,
    Finset.sum_comm (s := J)] at high
  have ex := extra_price size p e z
  unfold series
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    pairs_size size]
  omega

omit [Module F X] in
theorem mass_bound (f E : X × X → ℤ)
    (en : ∀ z ∈ pairs X, 0 ≤ E z) (le : ∀ z ∈ pairs X, f z ≤ E z) :
    ∑ z ∈ pairs X, |f z| ≤ 2 * (∑ z ∈ pairs X, E z) - ∑ z ∈ pairs X, f z := by
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun z h => abs_le.mpr ⟨by have := en z h;omega,
    by have := le z h;omega⟩)
end

-- RowEndBudget
/-! Combining the affine and quadratic restrictions with the three original ruling supports. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X] {I : Type}

omit [Fintype X] in
theorem series_parity (J : Finset I) (m : I → Mask X) (d : I → F)
    (p : Mask X) (e : ℤ) (x : X × X) :
    2 ∣ series J m d p e x - (1 + (J.card : ℤ) + |e|) := by
  have part (i : I) (_ : i ∈ J) :
      2 ∣ sign (d i) * chi (m i) x - 1 := by
    unfold chi
    rw [←sign_add]
    unfold sign
    split <;> decide
  have u := Finset.dvd_sum part
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one] at u
  unfold series
  have w : chi p x = 1 ∨ chi p x = -1 := by unfold chi sign; split <;> simp
  rcases w with v|v <;> rw [v] <;> rw [abs_eq_max_neg] <;> omega

theorem term_count (size : Fintype.card X = 8) (J : Finset I)
    (m : I → Mask X) (d : I → F) (p : Mask X) (e : ℤ)
    (cap : ∑ z ∈ pairs X, |series J m d p e z| ≤ 24) :
    2 ∣ 1 + (J.card : ℤ) + |e| := by
  by_contra bad
  have row (z : X × X) (_ : z ∈ pairs X) : 1 ≤ |series J m d p e z| := by
    have := series_parity J m d p e z
    have u := le_abs_self (series J m d p e z)
    have v := neg_le_abs (series J m d p e z)
    omega
  have g := Finset.sum_le_sum row
  rw [Finset.sum_const,pairs_size size,nsmul_eq_mul] at g
  omega

/-- The first branch is the row through a position vanishing on the entire
bottom block. In the second branch we use a row with at most three exceptions. -/
def Capacity (J : Finset I) (d : I → F) (e : ℤ) (E : X × X → ℤ) : Prop :=
  (J.card ≤ 10 ∧ (J.card : ℤ) ≤ (∑ i ∈ J, (one (d i) : ℤ)) + 6 ∧ e = 0 ∧
    (∑ z ∈ pairs X, E z) ≤ 11) ∨
  (J.card ≤ 11 ∧ (J.card : ℤ) ≤ (∑ i ∈ J, (one (d i) : ℤ)) + 7 ∧ |e| ≤ 1 ∧
    (∑ z ∈ pairs X, E z) ≤ 3)

theorem light_series (size : Fintype.card X = 8) {J : Finset I} {m : I → Mask X}
    {d : I → F} {p : Mask X} {e : ℤ} {E : X × X → ℤ}
    (nz : ∀ i ∈ J, m i ≠ 0) (z : p = 0 → e = 0)
    (cap : Capacity J d e E) (range : ∀ x ∈ pairs X, 0 ≤ E x ∧ E x ≤ 4)
    (est : ∀ x ∈ pairs X, series J m d p e x ≤ E x) :
    Light (series J m d p e) ∧ (J.card : ℤ) + |e| ≤ 11 := by
  have low := series_total size J m d p e nz z
  have cost := mass_bound _ E (fun x h => (range x h).1) est
  have up (x) (h : x ∈ pairs X) := (est x h).trans (range x h).2
  have parity := term_count size J m d p e (by
    rcases cap with ⟨_,_,h,_⟩|other
    · have t : |e| = 0 := by rw [h,abs_zero]
      omega
    omega)
  rcases cap with ⟨_,_,h,_⟩|other
  · have t : |e| = 0 := by rw [h,abs_zero]
    exact ⟨⟨by omega,by omega,up⟩,by omega⟩
  exact ⟨⟨by omega,by omega,up⟩,by omega⟩

theorem series_out [Fintype (Frequencies X)] (size : Fintype.card X = 8)
    (dual : Fintype.card (Frequencies X) = 8) {J avail : Finset I} {m : I → Mask X}
    {d : I → F} {p : Mask X} {e : ℤ} {E : X × X → ℤ}
    (nz : ∀ i ∈ J, m i ≠ 0) (z : p = 0 → e = 0)
    (cap : Capacity J d e E) (range : ∀ x ∈ pairs X, 0 ≤ E x ∧ E x ≤ 4)
    (est : ∀ x ∈ pairs X, series J m d p e x ≤ E x)
    (sub : J ⊆ avail) (support : Rulings avail m) : False := by
  obtain ⟨light,n⟩ := light_series size nz z cap range est
  refine signal_out size dual (A := coeff J m d p e) (coeff_zero nz z)
    ((coeff_bound _ _ _ _ _).trans (by omega)) ?_ support p ?_
  · rwa [coeff_series]
  intro l h v
  rcases coeff_present l h v with eq|⟨i,t,a⟩
  · exact Or.inl eq
  exact Or.inr ⟨i,sub t,a⟩
end

-- RowEndLift
/-! Derive the four-lift weight sum from a slice of the actual third word map. -/
section
/-- The two independent choices of lifting a pair of quotient rows. -/
abbrev Bits := F × F

theorem four_bits : Fintype.card Bits = 4 := by
  rw [Fintype.card_prod]
  decide

variable (X : Type) [AddCommGroup X] [Module F X]

/-- A fixed top row and linear choices of representatives for the two
quotient rows, with separate lift differences. -/
structure Slice where
  top : M
  row : X × X →ₗ[F] M
  shift : Bits →ₗ[F] M

variable {X} {I : Type} [Fintype I] {b c : M →ₗ[F] (I → F)} {u v : V}

namespace Slice

def test (s : Slice X) (z : X × X) (w : Bits) := s.top + s.row z + s.shift w

def lin (s : Slice X) (l : M →ₗ[F] F) : Mask X :=
  ((l.comp s.row).comp (LinearMap.inl F X X),(l.comp s.row).comp (LinearMap.inr F X X))

def proj (c : M →ₗ[F] (I → F)) (i : I) := (LinearMap.proj i).comp c

def free (s : Slice X) (c : M →ₗ[F] (I → F)) (B : Finset I) :=
  B.filter (fun i => (proj c i).comp s.shift = 0)

def masks (s : Slice X) (c : M →ₗ[F] (I → F)) (B : Finset I) (i : I) : Mask X :=
  if i ∈ s.free c B then s.lin (proj c i) else 0

theorem lin_eval (s : Slice X) (l : M →ₗ[F] F) (z : X × X) :
    chi (s.lin l) z = sign (l (s.row z)) := by
  rcases z with ⟨x,y⟩
  change sign ((l.comp s.row) (x,0) + (l.comp s.row) (0,y)) = _
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

theorem signs (s : Slice X) (l : M →ₗ[F] F) (z : X × X) :
    ∑ w, sign (l (s.test z w)) =
      if l.comp s.shift = 0 then 4*(sign (l s.top) * chi (s.lin l) z) else 0 := by
  have step (w : Bits) : sign (l (s.test z w)) =
      sign (l s.top) * chi (s.lin l) z * sign ((l.comp s.shift) w) := by
    rw [lin_eval]
    simp only [test,map_add,sign_add,LinearMap.comp_apply]
  simp_rw [step,← Finset.mul_sum,lin_sum,four_bits]
  split <;> simp [mul_comm]

theorem full_sum (c : M →ₗ[F] (I → F)) (B : Finset I) (x : M) (h : onSet B (c x)) :
    ∑ i ∈ B, sign (c x i) = (B.card : ℤ) - 2*weight c x := by
  have t : active B (c x) = supp c x := by
    ext i
    simp only [active,supp,ones,Finset.mem_filter,Finset.mem_univ,true_and]
    refine ⟨fun j => j.2,fun j => ⟨?_,j⟩⟩
    by_contra m
    exact one_ne_zero (j.symm.trans (h i m))
  have u := card_active B (c x)
  rw [t] at u
  unfold weight
  omega

theorem weight_sum (s : Slice X) (B : Finset I) (c : M →ₗ[F] (I → F)) (z : X × X)
    (fit : ∀ w, onSet B (c (s.test z w))) :
    (∑ w, (weight c (s.test z w) : ℤ)) =
     2*(B.card : ℤ) - 2*(∑ i ∈ s.free c B, sign (c s.top i) * chi (s.masks c B i) z) := by
  have h (i : I) (m : i ∈ B) :
      (∑ w, sign (c (s.test z w) i)) =
      if (proj c i).comp s.shift = 0 then 4*(sign (c s.top i) * chi (s.masks c B i) z)
      else 0 := by
    have t := s.signs (proj c i) z
    by_cases n : (proj c i).comp s.shift = 0
    · have live : i ∈ s.free c B := Finset.mem_filter.mpr ⟨m,n⟩
      rw [masks,ite_eq_left live]
      exact t
    rw [ite_eq_right n] at t ⊢
    exact t
  have t := Finset.sum_congr rfl h
  rw [Finset.sum_comm,← Finset.sum_filter,← Finset.mul_sum] at t
  simp_rw [fun w => full_sum c B _ (fit w),Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,four_bits,nsmul_eq_mul,← Finset.mul_sum] at t
  unfold free at *
  omega

end Slice
end

-- RowEndShort
/-! From the rank-three estimates of Setup to the short character series for every slice. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type} [Fintype I]
  {a b c : M →ₗ[F] (I → F)} {u v : V}

def short (c : M →ₗ[F] (I → F)) (x : M) : ℤ :=
  if weight c x ≤ 16 then 1 else 0

/-- Baseline weight with the cost of one exceptional test on the right. -/
theorem baseline (f : Setup a b c u v) {x : M}
    (m : x ∈ neighbour b c u v) (rank : rk x = 3) :
    35 + sign (parity c x) ≤ 2*(weight c x : ℤ) + 4*short c x := by
  have h := (f.high m rank).1
  have e : weight c x = mass (c x) := by
    simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl
  have r := padded c x
  rw [← e] at r
  have s : sign (parity c x) = 1 - 2*(one (parity c x) : ℤ) :=
    (show ∀ a : F, sign a = 1 - 2*(one a : ℤ) by decide) _
  rw [s]
  unfold short
  split <;> omega

namespace Slice

def exceptions (s : Slice X) (c : M →ₗ[F] (I → F)) (z : X × X) :=
  ∑ w, short c (s.test z w)

theorem exc_range (s : Slice X) (c : M →ₗ[F] (I → F)) (z : X × X) :
    0 ≤ s.exceptions c z ∧ s.exceptions c z ≤ 4 := by
  constructor
  · exact Finset.sum_nonneg (fun w _ => by unfold short; split <;> omega)
  have u := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => show short c (s.test z w) ≤ 1 by unfold short; split <;> omega)
  rw [Finset.sum_const,Finset.card_univ,four_bits,nsmul_eq_mul] at u
  exact u

variable [Fintype X]

def tests (s : Slice X) : Finset M :=
  ((pairs X) ×ˢ Finset.univ).image (fun zw => s.test zw.1 zw.2)

/-- A chart of 168 distinct rank-three tests of the neighbour. -/
structure Good (s : Slice X) (b c : M →ₗ[F] (I → F)) (u v : V) : Prop where
  inj : Set.InjOn (fun zw : (X × X) × Bits => s.test zw.1 zw.2)
    (↑((pairs X) ×ˢ (Finset.univ : Finset Bits)))
  mem : ∀ z ∈ pairs X, ∀ w, s.test z w ∈ neighbour b c u v
  high : ∀ z ∈ pairs X, ∀ w, rk (s.test z w) = 3

theorem sum_exceptions {s : Slice X} (g : s.Good b c u v) :
    (∑ z ∈ pairs X, s.exceptions c z) = ∑ x ∈ s.tests, short c x := by
  rw [tests,Finset.sum_image g.inj,Finset.sum_product]
  rfl

theorem bound {s : Slice X} (g : s.Good b c u v) (f : Setup a b c u v)
    {B : Finset I} (z : X × X) (m : z ∈ pairs X)
    (fit : ∀ w, onSet B (c (s.test z w))) :
    4 * (1 + ∑ i ∈ s.free c B, sign (c s.top i) * chi (s.masks c B i) z) +
      (∑ w, sign (parity c (s.test z w))) ≤
      4*s.exceptions c z + 4*((B.card : ℤ)-34) := by
  have t := Finset.sum_le_sum (s := Finset.univ)
    (fun w _ => baseline f (g.mem z m w) (g.high z m w))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    four_bits,nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum,s.weight_sum B c z fit] at t
  unfold exceptions
  omega

end Slice
end

-- RowEndGeometry
/-! The active labels and both row size estimates from support hypotheses on subspaces. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type}
  {c : M →ₗ[F] (I → F)} {s : Slice X} {B : Finset I}

namespace Slice

def Wide (s : Slice X) (c : M →ₗ[F] (I → F)) (L : X → X × X) :=
  ∀ S, (∀ x w, onSet S (c (s.row (L x) + s.shift w))) → 29 ≤ S.card

/-- All geometric support inputs on a fixed top-row chart. The three
domains in Wide each contain a full four-dimensional ruling. -/
structure Geometry (s : Slice X) (c : M →ₗ[F] (I → F)) (B : Finset I) : Prop where
  cap : B.card ≤ 34
  bottom : ∀ i, i ∈ B ↔ ∃ z w, c (s.row z + s.shift w) i ≠ 0
  plane : ∀ S, (∀ w, onSet S (c (s.shift w))) → 23 ≤ S.card
  triple : ∀ S, (∀ w, onSet S (c (s.shift w))) → onSet S (c s.top) → 27 ≤ S.card
  left : s.Wide c (fun x => (0,x))
  right : s.Wide c (fun x => (x,0))
  diag : s.Wide c (fun x => (x,x))

theorem row_value (z : X × X) {i : I} (m : i ∈ s.free c B) :
    c (s.row z) i = (s.masks c B i).1 z.1 + (s.masks c B i).2 z.2 := by
  rw [masks,ite_eq_left m]
  rcases z with ⟨x,y⟩
  change _ = (proj c i ∘ₗ s.row) (x,0) + (proj c i ∘ₗ s.row) (0,y)
  rw [←map_add,Prod.mk_add_mk,add_zero,zero_add]
  rfl

theorem shift_zero (w : Bits) {i : I} (m : i ∈ s.free c B) : c (s.shift w) i = 0 :=
  DFunLike.congr_fun (Finset.mem_filter.mp m).2 w

theorem Geometry.support (g : s.Geometry c B) (z : X × X) (w : Bits) :
    onSet B (c (s.row z + s.shift w)) :=
  fun i n => of_not_not fun h => n ((g.bottom i).mpr ⟨z,w,h⟩)

theorem Geometry.live (g : s.Geometry c B) (i : I) (m : i ∈ s.free c B) :
    s.masks c B i ≠ 0 := by
  intro e
  obtain ⟨z,w,n⟩ := (g.bottom i).mp (Finset.mem_filter.mp m).1
  apply n
  rw [map_add,Pi.add_apply,shift_zero w m,row_value z m,e]
  simp

theorem Geometry.shifts (g : s.Geometry c B) (w : Bits) :
    onSet (B \ s.free c B) (c (s.shift w)) := by
  intro i n
  by_cases m : i ∈ B
  · exact shift_zero w (of_not_not fun u => n (Finset.mem_sdiff.mpr ⟨m,u⟩))
  simpa using g.support 0 w i m

theorem Geometry.sizes (g : s.Geometry c B) (fit : onSet B (c s.top)) :
    (s.free c B).card + 23 ≤ B.card ∧
    ((s.free c B).card : ℤ) + 27 ≤ B.card + ∑ i ∈ s.free c B, (one (c s.top i) : ℤ) := by
  let U := B \ s.free c B
  let T := active (s.free c B) (c s.top)
  have lo : 23 ≤ U.card := g.plane _ g.shifts
  have p : 27 ≤ (U ∪ T).card := by
    apply g.triple
    · intro w i h
      exact g.shifts w i (fun m => h (Finset.mem_union_left _ m))
    intro i h
    by_cases m : i ∈ B
    · have j : i ∈ s.free c B :=
        of_not_not fun k => h (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨m,k⟩))
      exact (binary_scalar _).resolve_right (fun q =>
        h (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨j,q⟩)))
    exact fit i m
  have t := p.trans (Finset.card_union_le U T)
  have k : U.card = B.card - (s.free c B).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have y : ∑ i ∈ s.free c B, (one (c s.top i) : ℤ) = T.card := by
    simp [one,Finset.sum_boole,T,active]
  rw [y]
  omega

end Slice
end

-- RowEndAxes
/-! Pull the three lines of masks back to the original ruling supports, and express lift parity as one signed character. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {I : Type}
  {c : M →ₗ[F] (I → F)} {s : Slice X} {B : Finset I}

namespace Slice

theorem Geometry.axis (g : s.Geometry c B)
    {L : X → X × X} (big : s.Wide c L)
    (u : Frequencies X → Mask X) (live : ∀ x, x ≠ 0 → u x ≠ 0)
    (vanish : ∀ x z, (u x).1 (L z).1 + (u x).2 (L z).2 = 0) :
    ∃ P ⊆ B, 29 ≤ P.card ∧ ∀ i ∈ P, ∀ x, x ≠ 0 → s.masks c B i ≠ u x := by
  let P := B.filter fun i => ∀ x, x ≠ 0 → s.masks c B i ≠ u x
  refine ⟨P,Finset.filter_subset _ _,big _ ?_,fun i h => (Finset.mem_filter.mp h).2⟩
  intro z w i n
  by_cases m : i ∈ B
  · have bad : ¬ ∀ x, x ≠ 0 → s.masks c B i ≠ u x :=
      fun a => n (Finset.mem_filter.mpr ⟨m,a⟩)
    push Not at bad
    obtain ⟨x,nx,e⟩ := bad
    have h : i ∈ s.free c B := by
      by_contra k
      rw [masks,ite_eq_right k] at e
      exact live x nx e.symm
    rw [map_add,Pi.add_apply,shift_zero w h,add_zero,row_value _ h,e,vanish]
  exact g.support (L z) w i m

theorem Geometry.rulings (g : s.Geometry c B) : Rulings B (s.masks c B) :=
  ⟨g.cap,g.axis g.left (fun x => (x,0))
     (fun _ h u => h (congrArg Prod.fst u)) (by simp),
    g.axis g.right (fun x => (0,x))
     (fun _ h u => h (congrArg Prod.snd u)) (by simp),
    g.axis g.diag (fun x => (x,x))
     (fun _ h u => h (congrArg Prod.fst u)) (by simp [twice])⟩

theorem Geometry.fit (g : s.Geometry c B) (h : onSet B (c s.top))
    (z : X × X) (w : Bits) : onSet B (c (s.test z w)) := by
  intro i n
  rw [test,add_assoc,map_add,Pi.add_apply,h i n,g.support z w i n,zero_add]

/-- Vanishing of parity on the bottom block is intrinsic, even if different
row charts use different splittings of that block. -/
def BottomParity (s : Slice X) (c : M →ₗ[F] (I → F)) [Fintype I] : Prop :=
  ∀ z w, parity c (s.row z + s.shift w) = 0

variable [Fintype I]

theorem parity_row (s : Slice X) (c : M →ₗ[F] (I → F))
    (n : ¬ s.BottomParity c) :
    ∃ p : Mask X, ∃ e : ℤ, |e| ≤ 1 ∧ (p = 0 → e = 0) ∧
      ∀ z, (∑ w, sign (parity c (s.test z w))) = 4*(e * chi p z) := by
  by_cases h : (parity c).comp s.shift = 0
  · refine ⟨s.lin (parity c),sign (parity c s.top),(sign_abs _).le,?_,?_⟩
    · intro eq
      apply False.elim
      apply n
      intro z w
      have k := s.lin_eval (parity c) z
      rw [eq] at k
      have t : parity c (s.shift w) = 0 := DFunLike.congr_fun h w
      rw [map_add,t,add_zero]
      apply (binary_scalar _).resolve_right
      intro one
      rw [one] at k
      simp [chi,sign] at k
    intro z
    rw [signs,ite_eq_left h]
  exact ⟨0,0,by simp,fun _ => rfl,fun z => by rw [signs,ite_eq_right h];simp⟩

end Slice
end

-- RowEndSlice
/-! Three fixed-row contradictions. The sparse row only requires three exceptions in that row and the rank and geometry data. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
    {B : Finset I} {s : Slice X}

namespace Slice

/-- A row with top supported on an undersized bottom block is impossible.
We can drop parity outright, saving the step that forced all lifts odd. -/
theorem spare [Fintype (Frequencies X)] (size : Fintype.card X = 8)
    (dual : Fintype.card (Frequencies X) = 8) (f : Setup a b c u v)
    (g : s.Good b c u v) (r : s.Geometry c B) (top : onSet B (c s.top))
    (n : B.card ≤ 33) (few : ∑ z ∈ pairs X, s.exceptions c z ≤ 11) : False := by
  obtain ⟨lo,hi⟩ := r.sizes top
  refine series_out size dual (J := s.free c B) (d := c s.top) (p := 0)
    (e := 0) (E := s.exceptions c) r.live (fun _ => rfl)
    (Or.inl ⟨by omega,by omega,rfl,few⟩) (fun z _ => s.exc_range c z) ?_
    (Finset.filter_subset _ _) r.rulings
  intro z h
  have k := bound g f z h (r.fit top z)
  have price (w : Bits) (_ : w ∈ Finset.univ) :
      -1 ≤ sign (parity c (s.test z w)) := by unfold sign; split <;> decide
  have l := Finset.sum_le_sum price
  rw [Finset.sum_const,Finset.card_univ,four_bits,nsmul_eq_mul] at l
  unfold series
  rw [zero_mul,add_zero]
  omega

/-- Constant even parity leaves an impossible total weight on any row. -/
theorem even_out (size : Fintype.card X = 8) (f : Setup a b c u v)
    (g : s.Good b c u v) (r : s.Geometry c B) (top : onSet B (c s.top))
    (few : ∑ z ∈ pairs X, s.exceptions c z ≤ 11)
    (bot : s.BottomParity c) (t : parity c s.top = 0) : False := by
  obtain ⟨lo,hi⟩ := r.sizes top
  have high := series_total size _ _ (c s.top) 0 0 r.live (fun _ => rfl)
  have point (z : X × X) (h : z ∈ pairs X) :
      series (s.free c B) (s.masks c B) (c s.top) 0 0 z ≤ s.exceptions c z - 1 := by
    have k := bound g f z h (r.fit top z)
    have e (w) : sign (parity c (s.test z w)) = 1 := by
      rw [test,add_assoc,map_add,bot z w,t,add_zero]
      decide
    simp_rw [e,Finset.sum_const,Finset.card_univ,four_bits,nsmul_eq_mul] at k
    unfold series
    rw [zero_mul,add_zero]
    have := r.cap
    omega
  have h := Finset.sum_le_sum point
  rw [Finset.sum_sub_distrib,Finset.sum_const,pairs_size size,nsmul_eq_mul] at h
  have := r.cap
  rw [abs_zero] at high
  omega

/-- With nontrivial parity on the bottom block, use a row containing at most
three of the eleven exceptions. -/
theorem sparse [Fintype (Frequencies X)] (size : Fintype.card X = 8)
    (dual : Fintype.card (Frequencies X) = 8) (f : Setup a b c u v)
    (g : s.Good b c u v) (r : s.Geometry c B) (top : onSet B (c s.top))
    (few : ∑ z ∈ pairs X, s.exceptions c z ≤ 3) (bot : ¬ s.BottomParity c) :
    False := by
  obtain ⟨lo,hi⟩ := r.sizes top
  obtain ⟨p,e,n,h,H⟩ := parity_row s c bot
  have w := r.cap
  refine series_out size dual (J := s.free c B) (d := c s.top)
    (E := s.exceptions c) r.live h (Or.inr ⟨by omega,by omega,n,few⟩)
    (fun z _ => s.exc_range c z) ?_ (Finset.filter_subset _ _) r.rulings
  intro z m
  have k := bound g f z m (r.fit top z)
  rw [H] at k
  unfold series
  omega

end Slice
end

-- RowEndThree
/-! The three distinct cosets share a single budget of eleven exceptions. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
    {H : Space} {B : Finset I} {s t r : Slice X}

namespace Slice

def total (s : Slice X) (c : M →ₗ[F] (I → F)) : ℤ :=
  ∑ z ∈ pairs X, s.exceptions c z

theorem total_nonneg (s : Slice X) (c : M →ₗ[F] (I → F)) :
    0 ≤ s.total c :=
  Finset.sum_nonneg (fun z _ => (s.exc_range c z).1)

/-- A slice exhausts its entire bottom block (including pairs of lower
rank) and has a good chart on the independent pairs. -/
structure Form (s : Slice X) (b c : M →ₗ[F] (I → F)) (u v : V)
    (H : Space) (B : Finset I) : Prop where
  good : s.Good b c u v
  geometry : s.Geometry c B
  top : s.top ∈ neighbour b c u v
  all : ∀ y, y ∈ H ↔ ∃ z w, y = s.row z + s.shift w

theorem Form.hit (f : s.Form b c u v H B) (x : M) (m : x ∈ s.tests) :
    (x ∈ neighbour b c u v ∧ rk x = 3) ∧ x - s.top ∈ H := by
  obtain ⟨⟨z,w⟩,h,rfl⟩ := Finset.mem_image.mp m
  have j := (Finset.mem_product.mp h).1
  refine ⟨⟨f.good.mem z j w,f.good.high z j w⟩,
    (f.all _).mpr ⟨z,w,?_⟩⟩
  change s.top + s.row z + s.shift w - s.top = _
  abel

theorem Form.apart (f : s.Form b c u v H B) (g : t.Form b c u v H B)
    (e : s.top - t.top ∉ H) : Disjoint s.tests t.tests := by
  refine Finset.disjoint_left.mpr fun x m n => e ?_
  have h := H.sub_mem (g.hit x n).2 (f.hit x m).2
  rwa [show s.top - t.top = x - t.top - (x - s.top) by abel]

theorem combined (f : Setup a b c u v)
    (g : s.Form b c u v H B) (h : t.Form b c u v H B) (k : r.Form b c u v H B)
    (st : s.top - t.top ∉ H) (sr : s.top - r.top ∉ H) (tr : t.top - r.top ∉ H) :
    s.total c + t.total c + r.total c ≤ 11 := by
  let U := s.tests ∪ t.tests ∪ r.tests
  have m (x) (hx : x ∈ U) : x ∈ neighbour b c u v ∧ rk x = 3 := by
    rcases Finset.mem_union.mp hx with y|z
    · rcases Finset.mem_union.mp y with i|j
      · exact (g.hit x i).1
      · exact (h.hit x j).1
    · exact (k.hit x z).1
  have bound := (f.long_count (U.filter fun x => weight c x ≤ 16)
    (fun x hx => (m x (Finset.mem_filter.mp hx).1).1)
    (fun x hx => (m x (Finset.mem_filter.mp hx).1).2)
    (fun x hx => (Finset.mem_filter.mp hx).2)).1
  unfold total
  rw [sum_exceptions g.good,sum_exceptions h.good,sum_exceptions k.good,
    ← Finset.sum_union (g.apart h st),
    ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨g.apart k sr,h.apart k tr⟩)]
  unfold short
  rw [Finset.sum_boole]
  exact_mod_cast bound

end Slice
end

-- RowEndChoice
/-! With all available positions in use, choose by parity or by the number of exceptions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
    {H : Space} {B : Finset I}

theorem room (f : Setup a b c u v) : (supp b (ruling u v))ᶜ.card ≤ 34 := by
  rw [Finset.card_compl,show (supp b (ruling u v)).card = 8 from f.eight]
  have := f.card
  omega

theorem choice (l : M →ₗ[F] F) {x y z : M} (e : x + y + z = 0) :
    l x = 0 ∨ l y = 0 ∨ l z = 0 := by
  have t := congrArg l e
  rw [map_add,map_add,map_zero] at t
  exact (show ∀ a b c : F, a+b+c = 0 → a = 0 ∨ b = 0 ∨ c = 0 by decide) _ _ _ t

variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {s t r : Slice X}
namespace Slice

theorem Form.parity_iff (f : s.Form b c u v H B) :
    s.BottomParity c ↔ ∀ x ∈ H, parity c x = 0 := by
  constructor
  · intro h x m
    obtain ⟨z,w,rfl⟩ := (f.all _).mp m
    exact h z w
  · intro h z w
    exact h _ ((f.all _).mpr ⟨z,w,rfl⟩)

theorem full [Fintype (Frequencies X)] (size : Fintype.card X = 8)
    (dual : Fintype.card (Frequencies X) = 8) (f : Setup a b c u v)
    (g : s.Form b c u v H B) (h : t.Form b c u v H B) (k : r.Form b c u v H B)
    (sum : s.top + t.top + r.top = 0) (cap : s.total c + t.total c + r.total c ≤ 11)
    (fit : Fits c (neighbour b c u v) B) : False := by
  have p := s.total_nonneg c
  have q := t.total_nonneg c
  have u := r.total_nonneg c
  unfold total at *
  by_cases even : ∀ x ∈ H, parity c x = 0
  · rcases choice (parity c) sum with x|y|z
    · exact even_out size f g.good g.geometry (fit _ g.top) (by omega)
        (g.parity_iff.mpr even) x
    · exact even_out size f h.good h.geometry (fit _ h.top) (by omega)
        (h.parity_iff.mpr even) y
    · exact even_out size f k.good k.geometry (fit _ k.top) (by omega)
        (k.parity_iff.mpr even) z
  by_cases x : (∑ z ∈ pairs X, s.exceptions c z) ≤ 3
  · exact sparse size dual f g.good g.geometry (fit _ g.top) x (even ∘ g.parity_iff.mp)
  by_cases y : (∑ z ∈ pairs X, t.exceptions c z) ≤ 3
  · exact sparse size dual f h.good h.geometry (fit _ h.top) y (even ∘ h.parity_iff.mp)
  exact sparse size dual f k.good k.geometry (fit _ k.top) (by omega)
    (even ∘ k.parity_iff.mp)

end Slice
end

-- RowEndClose
/-! All three rows together, including the case of a spare position. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
    {H : Space} {B : Finset I} {s t r : Slice X}

namespace Slice

/-- No three such cosets occur once the bottom block needs 33 positions. -/
theorem close [Fintype (Frequencies X)] (size : Fintype.card X = 8)
    (dual : Fintype.card (Frequencies X) = 8) (f : Setup a b c u v)
    (g : s.Form b c u v H B) (h : t.Form b c u v H B) (k : r.Form b c u v H B)
    (sum : s.top + t.top + r.top = 0)
    (st : s.top - t.top ∉ H) (sr : s.top - r.top ∉ H) (tr : t.top - r.top ∉ H)
    (inc : H ≤ neighbour b c u v) (price : 33 ≤ B.card) : False := by
  have cap := combined f g h k st sr tr
  let N := (supp b (ruling u v))ᶜ
  have fit : Fits c (neighbour b c u v) N := off_fit c _
  have sub : B ⊆ N := by
    intro i m
    obtain ⟨z,w,d⟩ := (g.geometry.bottom i).mp m
    exact of_not_not (fun j => d (fit _ (inc ((g.all _).mpr ⟨z,w,rfl⟩)) i j))
  by_cases eq : B = N
  · rw [←eq] at fit
    exact full size dual f g h k sum cap fit
  have slt : B.card < N.card :=
    lt_of_not_ge (fun e => eq (Finset.eq_of_subset_of_card_le sub e))
  have bound : N.card ≤ 34 := room f
  have count : (N \ B).card = 1 := by rw [Finset.card_sdiff_of_subset sub]; omega
  obtain ⟨i,e⟩ := Finset.card_eq_one.mp count
  have fits (x) (m : x ∈ neighbour b c u v) (z : proj c i x = 0) :
      onSet B (c x) := by
    intro j n
    by_cases p : j ∈ N
    · have t := Finset.mem_sdiff.mpr ⟨p,n⟩
      rw [e,Finset.mem_singleton] at t
      subst j
      exact z
    exact fit _ m j p
  have p := s.total_nonneg c
  have q := t.total_nonneg c
  have u := r.total_nonneg c
  unfold total at *
  rcases choice (proj c i) sum with x|y|z
  · exact spare size dual f g.good g.geometry (fits _ g.top x) (by omega) (by omega)
  · exact spare size dual f h.good h.geometry (fits _ h.top y) (by omega) (by omega)
  · exact spare size dual f k.good k.geometry (fits _ k.top z) (by omega) (by omega)

end Slice
end

-- RowEndFrame
/-! Elementary coordinates for the bottom two rows and the top allowed row. -/
section
/-- The column frame of the three-by-four block, or dually three rows. -/
def frame (d h k : V) : F × Bits →ₗ[F] V :=
  ((LinearMap.id : F →ₗ[F] F).smulRight d).coprod
    (((LinearMap.id : F →ₗ[F] F).smulRight h).coprod
      ((LinearMap.id : F →ₗ[F] F).smulRight k))

abbrev Free (d h k : V) := Function.Injective (frame d h k)

theorem combo (d h k : V) (x : F × Bits) :
    frame d h k x = x.1 • d + (x.2.1 • h + x.2.2 • k) := rfl

variable {d h k t p q : V}

theorem frame_dim (free : Free d h k) : finrank F (frame d h k).range = 3 := by
  rw [LinearMap.finrank_range_of_inj free,finrank_prod,finrank_prod,finrank_self]

theorem independent (free : Free d h k) {a b c : F}
    (e : a • d + (b • h + c • k) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have j : ((a,b,c) : F × Bits) = 0 := free (e.trans (map_zero _).symm)
  simpa using j

theorem nz (free : Free d h k) : h ≠ 0 ∧ k ≠ 0 ∧ h + k ≠ 0 := by
  refine ⟨fun e => one_ne_zero (independent free (a:=0) (b:=1) (c:=0) ?_).2.1,
    fun e => one_ne_zero (independent free (a:=0) (b:=0) (c:=1) ?_).2.2,
    fun e => one_ne_zero (independent free (a:=0) (b:=1) (c:=1) ?_).2.1⟩ <;>
    simp [e]

def mat (d h k t p q : V) := ruling t d + (ruling p h + ruling q k)

theorem mat_mv (d h k t p q y : V) :
    mv (mat d h k t p q) y =
      frame d h k (dot t y,dot p y,dot q y) := by
  rw [mat,mv_sum,mv_sum,mv_simple,mv_simple,mv_simple]; rfl

theorem mat_entry (d h k t p q : V) (j : Fin 4) :
    (fun i => mat d h k t p q i j) = frame d h k (t j,p j,q j) := by
  ext i
  change d i * t j + (h i * p j + k i * q j) =
    t j * d i + (p j * h i + q j * k i)
  simp only [mul_comm]

theorem mat_inj (free : Free d h k) {t' p' q' : V}
    (e : mat d h k t p q = mat d h k t' p' q') : t = t' ∧ p = p' ∧ q = q' := by
  have a (j) : ((t j,p j,q j) : F × Bits) = (t' j,p' j,q' j) := by
    apply free
    rw [←mat_entry,←mat_entry,e]
  exact ⟨funext (fun j => congrArg Prod.fst (a j)),
    funext (fun j => congrArg (fun w => w.2.1) (a j)),
    funext (fun j => congrArg (fun w => w.2.2) (a j))⟩
end

-- RowEndRank
/-! Exact matrix rank when both column and row triples are independent. -/
section
variable {d h k t p q : V}

theorem flipdot (x y : V) : dot y x = dot x y := by
  change ∑ j, y j * x j = ∑ j, x j * y j
  simp only [mul_comm]

theorem mat_rank (free : Free d h k) (ind : Free t p q) :
    rk (mat d h k t p q) = 3 := by
  let x := mat d h k t p q
  have top : rk x ≤ 3 := by
    rw [←height_line,←frame_dim free]
    apply height_le
    intro y m z
    rcases on_line m with rfl|rfl
    · rw [show mv 0 z = 0 by ext; simp [mv]]
      exact Submodule.zero_mem _
    exact ⟨_,(mat_mv d h k t p q z).symm⟩
  have inc : orth (lineOf x) ≤ (pairOn (frame t p q).range).ker := by
    intro y n
    have a := mem_orth.mp n _ (mem_line x)
    rw [show x = mat d h k t p q from rfl,mat_mv] at a
    have z : (dot t y,dot p y,dot q y) = (0 : F × Bits) :=
      free (a.trans (map_zero _).symm)
    have e : dot t y = 0 ∧ dot p y = 0 ∧ dot q y = 0 := by simpa using z
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    rintro ⟨_,⟨w,rfl⟩⟩
    change dot y (frame t p q w) = 0
    rw [flipdot,combo]
    simp [e.1,e.2.1,e.2.2]
  have lo := Submodule.finrank_mono inc
  have l := pair_dim (frame t p q).range
  rw [frame_dim ind] at l
  have r : rk x + finrank F (orth (lineOf x)) = 4 := dims _
  change rk x = 3
  have lk : finrank F (orth (lineOf x)) + 3 ≤ 4 :=
    (Nat.add_le_add_right lo 3).trans_eq l
  omega
end

-- RowEndComplement
/-! A linear complement to a nonzero allowed top row and independence of its lifts. -/
section
abbrev QuotRow := F × Bits

theorem quotient_dim : finrank F QuotRow = 3 := by
  rw [finrank_prod,finrank_prod,finrank_self]

/-- A linear choice of representatives for row vectors modulo the top row. -/
def extendRow (t : V) (L : QuotRow →ₗ[F] V) : QuotRow × F →ₗ[F] V :=
  L.coprod ((LinearMap.id : F →ₗ[F] F).smulRight t)

abbrev Splits (t : V) (L : QuotRow →ₗ[F] V) := Function.Bijective (extendRow t L)

theorem complement {t : V} (n : t ≠ 0) : ∃ L, Splits t L := by
  obtain ⟨l,e⟩ := Projective.exists_dual_eq_one F n
  have nl : l ≠ 0 := fun h => one_ne_zero (e.symm.trans (DFunLike.congr_fun h t))
  have d := Dual.finrank_ker_add_one_of_ne_zero nl
  rw [vdim] at d
  let i := LinearEquiv.ofFinrankEq QuotRow l.ker (by rw [quotient_dim]; omega)
  let L := l.ker.subtype.comp i.toLinearMap
  have eq (x : QuotRow) : l (L x) = 0 := LinearMap.mem_ker.mp (i x).property
  have inj : Function.Injective (extendRow t L) := by
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change L x + a • t = L y + b • t at h
    have m := congrArg l h
    simp only [map_add,map_smul,eq,zero_add,e,smul_eq_mul,mul_one] at m
    subst b
    have a : i x = i y := Subtype.ext (add_right_cancel h)
    rw [i.injective a]
  exact ⟨L,inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [vdim,finrank_prod,quotient_dim,finrank_self])).mp inj⟩

theorem two_coeff {x y : QuotRow} (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    {a b : F} (h : a • x + b • y = 0) : a = 0 ∧ b = 0 := by
  rcases binary_scalar a with rfl|rfl <;> rcases binary_scalar b with rfl|rfl <;>
    simp_all [add_zero_iff]

theorem conditions {X : Type} [Fintype X] [Zero X] {z : X × X} (m : z ∈ pairs X) :
    z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.1 ≠ z.2 := (Finset.mem_filter.mp m).2

theorem free_lifts {t : V} {L : QuotRow →ₗ[F] V} (g : Splits t L)
    (z : QuotRow × QuotRow) (m : z ∈ pairs QuotRow) (w : Bits) :
    Free t (L z.1 + w.1 • t) (L z.2 + w.2 • t) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a,b,c⟩ h
  change a • t + (b • (L z.1 + w.1 • t) + c • (L z.2 + w.2 • t)) = 0 at h
  have e : (b • z.1 + c • z.2,a + (b*w.1+c*w.2)) = (0 : QuotRow × F) := by
    apply g.1
    rw [map_zero]
    change L (b • z.1 + c • z.2) + (a + (b*w.1+c*w.2)) • t = 0
    rw [←h]
    simp only [map_add,map_smul,smul_add,add_smul,mul_smul]
    abel
  obtain ⟨nx,ny,ne⟩ := conditions m
  obtain ⟨rfl,rfl⟩ := two_coeff nx ny ne (congrArg Prod.fst e)
  simpa using (congrArg Prod.snd e : a + ((0:F)*w.1+0*w.2) = 0)
end

-- RowEndBottom
/-! The free two-by-four rectangle has height at most two and separates different top rows. -/
section
/-- The full two-row piece with arbitrary left frame. -/
def block (h k : V) : Space := ((imageRuling h).coprod (imageRuling k)).range

variable {d h k t p q : V}

theorem block_iff {y : M} : y ∈ block h k ↔ ∃ p q, y = imageRuling h p + imageRuling k q := by
  constructor
  · rintro ⟨⟨p,q⟩,rfl⟩
    exact ⟨_,_,rfl⟩
  · rintro ⟨p,q,rfl⟩
    exact ⟨(p,q),rfl⟩

theorem block_height (h k : V) : height (block h k) ≤ 2 := by
  let P := ((LinearMap.id : F →ₗ[F] F).smulRight h).coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight k)
  apply le_trans (b := finrank F P.range)
  · apply height_le
    intro y m v
    obtain ⟨p,q,rfl⟩ := block_iff.mp m
    change mv (ruling p h + ruling q k) v ∈ P.range
    rw [mv_sum,mv_simple,mv_simple]
    exact ⟨(dot p v,dot q v),rfl⟩
  simpa only [finrank_prod,finrank_self] using LinearMap.finrank_range_le P

theorem top_disjoint (free : Free d h k) {t' : V} (ne : t ≠ t') :
    imageRuling d t - imageRuling d t' ∉ block h k := by
  intro m
  rw [← map_sub] at m
  obtain ⟨x,y,e⟩ := block_iff.mp m
  apply sub_ne_zero.mpr ne
  refine (mat_inj free (t:=t-t') (t':=0) (p:=0) (q:=0) (p':=x) (q':=y) ?_).1
  change imageRuling d (t-t') + (imageRuling h 0 + imageRuling k 0) =
    imageRuling d 0 + (imageRuling h x + imageRuling k y)
  simpa using e

theorem block_support {I : Type} {c : M →ₗ[F] (I → F)} {B : Finset I}
    (m : IsSupport (c.domRestrict (block h k)) B) (i : I) :
    i ∈ B ↔ ∃ p q, c (imageRuling h p + imageRuling k q) i ≠ 0 := by
  rw [m]
  constructor
  · rintro ⟨⟨y,n⟩,e⟩
    obtain ⟨p,q,rfl⟩ := block_iff.mp n
    exact ⟨_,_,e⟩
  · rintro ⟨p,q,e⟩
    exact ⟨⟨_,block_iff.mpr ⟨p,q,rfl⟩⟩,e⟩
end

-- RowEndChart
/-! Each allowed nonzero top row defines an injective chart of rank-three tests. -/
section
def chart (d h k t : V) (L : QuotRow →ₗ[F] V) : Slice QuotRow where
  top := imageRuling d t
  row := ((imageRuling h).comp L).coprod ((imageRuling k).comp L)
  shift := ((LinearMap.id : F →ₗ[F] F).smulRight (imageRuling h t)).coprod
    ((LinearMap.id : F →ₗ[F] F).smulRight (imageRuling k t))

variable {d h k t : V} {L : QuotRow →ₗ[F] V}

theorem chart_sum (d h k t : V) (L : QuotRow →ₗ[F] V) (z : QuotRow × QuotRow) (w : Bits) :
    (chart d h k t L).row z + (chart d h k t L).shift w =
    imageRuling h (L z.1 + w.1 • t) + imageRuling k (L z.2 + w.2 • t) := by
  change imageRuling h (L z.1) + imageRuling k (L z.2) +
    (w.1 • imageRuling h t + w.2 • imageRuling k t) = _
  rw [map_add,map_add,map_smul,map_smul]
  abel

theorem chart_test (d h k t : V) (L : QuotRow →ₗ[F] V) (z : QuotRow × QuotRow) (w : Bits) :
    (chart d h k t L).test z w =
    mat d h k t (L z.1 + w.1 • t) (L z.2 + w.2 • t) := by
  rw [Slice.test,add_assoc,chart_sum]; rfl

theorem chart_all (d h k : V) (g : Splits t L) (y : M) :
    y ∈ block h k ↔ ∃ z w, y = (chart d h k t L).row z + (chart d h k t L).shift w := by
  rw [block_iff]
  simp_rw [chart_sum]
  constructor
  · rintro ⟨p,q,rfl⟩
    obtain ⟨⟨x,a⟩,rfl⟩ := g.2 p
    obtain ⟨⟨y,b⟩,rfl⟩ := g.2 q
    exact ⟨(x,y),(a,b),rfl⟩
  rintro ⟨z,w,rfl⟩
  exact ⟨_,_,rfl⟩

theorem chart_good {I : Type} [Fintype I] {b c : M →ₗ[F] (I → F)} {u v : V}
    (free : Free d h k) (g : Splits t L) (top : imageRuling d t ∈ neighbour b c u v)
    (inc : block h k ≤ neighbour b c u v) :
    (chart d h k t L).Good b c u v := by
  constructor
  · rintro ⟨⟨x,y⟩,a,b⟩ _ ⟨⟨x',y'⟩,a',b'⟩ _ e
    simp only [chart_test] at e
    obtain ⟨_,ex,ey⟩ := mat_inj free e
    have h : (x,a) = (x',a') := g.1 ex
    have k : (y,b) = (y',b') := g.1 ey
    simp only [Prod.mk.injEq] at h k
    rw [h.1,h.2,k.1,k.2]
  · intro z _ w
    rw [Slice.test,add_assoc]
    exact Submodule.add_mem _ top (inc ((chart_all d h k g _).mpr ⟨z,w,rfl⟩))
  · intro z m w
    rw [chart_test]
    exact mat_rank free (free_lifts g z m w)
end

-- RowEndShifts
/-! The support requirements 23 and 27 follow from the profile of the third word map. -/
section
variable {d h k t : V} {L : QuotRow →ₗ[F] V}
    {I : Type} {c : M →ₗ[F] (I → F)} {S : Finset I}

theorem chart_shift (d h k t : V) (L : QuotRow →ₗ[F] V) (w : Bits) :
    (chart d h k t L).shift w = ruling t (w.1 • h + w.2 • k) := by
  rw [map_add,map_smul,map_smul]; rfl

theorem shift_plane (p : Profile23 c) (free : Free d h k) (n : t ≠ 0)
    (fit : ∀ w, onSet S (c ((chart d h k t L).shift w))) : 23 ≤ S.card := by
  obtain ⟨nh,nk,ne⟩ := nz free
  apply pair_plane (p t n).1.1 nh nk ((add_zero_iff h k).not.mp ne)
  · have e := fit (1,0)
    rw [chart_shift] at e
    simpa using e
  have e := fit (0,1)
  rw [chart_shift] at e
  simpa using e

theorem shift_triple (p : Profile23 c) (free : Free d h k) (n : t ≠ 0)
    (fit : ∀ w, onSet S (c ((chart d h k t L).shift w)))
    (top : onSet S (c (imageRuling d t))) : 27 ≤ S.card := by
  apply (p t n).1.2.1 _ (frame_dim free) S
  rintro ⟨_,⟨w,rfl⟩⟩ i m
  change c (ruling t (frame d h k w)) i = 0
  rw [combo,map_add,map_smul,←chart_shift d h k t L,map_add,map_smul,Pi.add_apply,
    Pi.smul_apply,fit w.2 i m,add_zero]
  rw [show c (ruling t d) i = 0 from top i m,smul_zero]
end

-- RowEndRulings
/-! Each missing ruling leaves a full four-dimensional family on the other positions. -/
section
variable {d h k t : V} {L : QuotRow →ₗ[F] V}
    {I : Type} {c : M →ₗ[F] (I → F)} {S : Finset I}

theorem full_ruling (p : Profile23 c) {y : V} (n : y ≠ 0)
    (fit : ∀ x, onSet S (c (imageRuling y x))) : 29 ≤ S.card :=
  (p y n).2.2.2 ⊤ (by rw [finrank_top,vdim]) S (fun x => fit x)

theorem wide_left (p : Profile23 c) (n : k ≠ 0) (g : Splits t L) (d h : V) :
    (chart d h k t L).Wide c (fun x => (0,x)) := by
  intro S fit
  apply full_ruling p n
  intro y
  obtain ⟨⟨z,b⟩,rfl⟩ := g.2 y
  have m := fit z (0,b)
  rw [chart_sum] at m
  change onSet S (c (imageRuling k (L z + b • t)))
  simpa using m

theorem wide_right (p : Profile23 c) (n : h ≠ 0) (g : Splits t L) (d k : V) :
    (chart d h k t L).Wide c (fun x => (x,0)) := by
  intro S fit
  apply full_ruling p n
  intro y
  obtain ⟨⟨z,b⟩,rfl⟩ := g.2 y
  have m := fit z (b,0)
  rw [chart_sum] at m
  change onSet S (c (imageRuling h (L z + b • t)))
  simpa using m

theorem wide_diag (p : Profile23 c) (n : h + k ≠ 0) (g : Splits t L) (d : V) :
    (chart d h k t L).Wide c (fun x => (x,x)) := by
  intro S fit
  apply full_ruling p n
  intro y
  obtain ⟨⟨z,b⟩,rfl⟩ := g.2 y
  have m := fit z (b,b)
  rw [chart_sum] at m
  change onSet S (c (ruling (L z + b • t) (h + k)))
  rw [map_add]
  exact m
end

-- RowEndModel
/-! A chart for the remaining row configuration. -/
section
variable {d h k t : V} {L : QuotRow →ₗ[F] V}
    {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V} {B : Finset I}

theorem chart_form (f : Setup a b c u v) (free : Free d h k) (g : Splits t L)
    (n : t ≠ 0) (top : imageRuling d t ∈ neighbour b c u v)
    (inc : block h k ≤ neighbour b c u v)
    (loc : IsSupport (c.domRestrict (block h k)) B)
    (sz : B.card ≤ 34) :
    (chart d h k t L).Form b c u v (block h k) B := by
  obtain ⟨nh,nk,ne⟩ := nz free
  refine ⟨chart_good free g top inc,?_,top,chart_all d h k g⟩
  refine ⟨sz,?_,fun _ => shift_plane f.pc free n,
    fun _ => shift_triple f.pc free n,wide_left f.pc nk g _ _,
    wide_right f.pc nh g _ _,wide_diag f.pc ne g _⟩
  intro i
  rw [loc]
  constructor
  · rintro ⟨⟨y,m⟩,e⟩
    obtain ⟨z,w,rfl⟩ := (chart_all d h k g y).mp m
    exact ⟨z,w,e⟩
  · rintro ⟨z,w,e⟩
    exact ⟨⟨_,(chart_all d h k g _).mpr ⟨z,w,rfl⟩⟩,e⟩
end

-- RowEndExternal
/-! A single trilinear rank input suffices for every two-row rectangle. -/
section
/-- External lower bound, stated on the ordinary matrix product of a
four-by-two matrix and a two-by-four matrix. The two vectors in `y` are
columns, those in `z` are rows, and `x` is paired by trace. -/
def Rank26 : Prop :=
  ∀ (J : Type) [Fintype J] (l : V × V →ₗ[F] (J → F))
    (m : M →ₗ[F] (J → F)) (n : V × V →ₗ[F] (J → F)),
    (∀ (z : V × V) (x : M) (y : V × V),
      (∑ i, ∑ j, x i j * (y.1 j * z.1 i + y.2 j * z.2 i)) =
      tri (l z) (m x) (n y)) → 26 ≤ Fintype.card J

variable {h k : V}

theorem dual_vec (nh : h ≠ 0) (ne : h ≠ k) :
    ∃ v : V, dot v h = 1 ∧ dot v k = 0 := by
  obtain ⟨l,a,b⟩ := separating nh ne
  have sur : Function.Surjective dot := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_linearMap_self])).mp dot_inj
  obtain ⟨v,rfl⟩ := sur l
  exact ⟨v,a,b⟩

theorem two_columns (nh : h ≠ 0) (nk : k ≠ 0) (ne : h ≠ k) :
    ∃ R : V × V →ₗ[F] M, ∀ y : V × V, mv (R y) h = y.1 ∧ mv (R y) k = y.2 := by
  obtain ⟨p,ph,pk⟩ := dual_vec nh ne
  obtain ⟨q,qk,qh⟩ := dual_vec nk (Ne.symm ne)
  refine ⟨(ruling p).coprod (ruling q),fun y => ?_⟩
  change mv (ruling p y.1 + ruling q y.2) h = y.1 ∧
    mv (ruling p y.1 + ruling q y.2) k = y.2
  simp only [mv_sum,mv_simple,ph,pk,qh,qk,one_smul,zero_smul,add_zero,zero_add,and_self]

theorem block_trace (h k : V) (x y : M) (p q : V) :
    trABC x y (imageRuling h p + imageRuling k q) =
      ∑ i, ∑ j, x i j * (mv y h j * p i + mv y k j * q i) := by
  change (∑ i, ∑ j, x i j * ∑ r, y j r * (h r * p i + k r * q i)) = _
  simp only [mv,mul_add,Finset.sum_add_distrib,Finset.sum_mul,mul_assoc]

theorem block_cost (cost : Rank26) (nh : h ≠ 0) (nk : k ≠ 0) (ne : h ≠ k) :
    Cost (block h k) 26 := by
  intro J inst l m n e
  obtain ⟨R,r⟩ := two_columns nh nk ne
  let T : V × V →ₗ[F] block h k := ((imageRuling h).coprod (imageRuling k)).rangeRestrict
  apply cost J (l.comp T) m (n.comp R)
  intro z x y
  have eq := e (T z) x (R y)
  change trABC x (R y) (imageRuling h z.1 + imageRuling k z.2) = _ at eq
  rw [block_trace,(r y).1,(r y).2] at eq
  exact eq
end

-- RowEndPlanes
/-! Two distinct nonzero members of a plane. -/
section
theorem two_members {X : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    (P : Submodule F X) (dim : finrank F P = 2) :
    ∃ h k : X, h ∈ P ∧ k ∈ P ∧ h ≠ 0 ∧ k ≠ 0 ∧ h ≠ k := by
  let i := LinearEquiv.ofFinrankEq Bits P (by rw [dim,finrank_prod,finrank_self])
  let j := P.subtype.comp i.toLinearMap
  have inj : Function.Injective j := P.injective_subtype.comp i.injective
  exact ⟨j (1,0),j (0,1),(i _).property,(i _).property,
    fun e => (show ((1,0) : Bits) ≠ 0 by decide) (inj (e.trans (map_zero _).symm)),
    fun e => (show ((0,1) : Bits) ≠ 0 by decide) (inj (e.trans (map_zero _).symm)),
    fun e => (show ((1,0) : Bits) ≠ (0,1) by decide) (inj e)⟩
end

-- RowEndColumns
/-! A frame adapted to the functional in (126) and the allowed plane of top rows. -/
section
variable {P : Submodule F V} {l : P →ₗ[F] F}

theorem free_of_kernel {d h k : P} (m : l h = 0) (n : l k = 0)
    (o : l d = 1) (nh : h ≠ 0) (nk : k ≠ 0) (ne : h ≠ k) :
    Free d.val h.val k.val := by
  obtain ⟨p,ph,pk⟩ := separating nh ne
  obtain ⟨q,qk,qh⟩ := separating nk (Ne.symm ne)
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y,z⟩ e
  have a : x • d + (y • h + z • k) = 0 := Subtype.ext e
  have b := congrArg l a
  simp only [map_add,map_smul,map_zero,m,n,o,mul_zero,add_zero,smul_eq_mul,mul_one] at b
  subst x
  rw [zero_smul,zero_add] at a
  have c := congrArg p a
  have f := congrArg q a
  simp only [map_add,map_smul,map_zero,ph,pk,qh,qk,mul_zero,add_zero,zero_add,
    smul_eq_mul,mul_one] at c f
  rw [c,f]; rfl

theorem kernel_frame (dim : finrank F P = 3) (nl : l ≠ 0) :
    ∃ d h k : P, l h = 0 ∧ l k = 0 ∧ Free d.val h.val k.val := by
  obtain ⟨d,o⟩ := Geo.hits nl
  have kdim := Dual.finrank_ker_add_one_of_ne_zero nl
  obtain ⟨h,k,m,n,nh,nk,ne⟩ := two_members l.ker (by omega)
  rw [LinearMap.mem_ker] at m n
  exact ⟨d,h,k,m,n,free_of_kernel m n o nh nk ne⟩

theorem top_plane (L : Submodule F V) (dim : finrank F L = 2) :
    ∃ p q : V, (∀ t ∈ L, dot p t = 0) ∧ (∀ t ∈ L, dot q t = 0) ∧
      p ≠ 0 ∧ q ≠ 0 ∧ p ≠ q := by
  have d := pair_dim L
  obtain ⟨p,q,m,n,np,nq,ne⟩ := two_members (pairOn L).ker (by omega)
  rw [LinearMap.mem_ker] at m n
  exact ⟨p,q,fun t h => DFunLike.congr_fun m ⟨t,h⟩,
    fun t h => DFunLike.congr_fun n ⟨t,h⟩,np,nq,ne⟩
end

end Audit43.Binary.Eight.RowEnd
end

noncomputable section
namespace Audit43.Binary.Eight.RowEnd
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo

-- RowEndTerminal
/-! Lifting a rank-one member through compression. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}
    {P L : Submodule F V} {l : P →ₗ[F] F}

theorem pull_row {U : Space} {y : Out U} {p : V}
    (m : (dot p).smulRight y ∈ (compress U).range) :
    imageRuling y.val p ∈ U := by
  obtain ⟨x,e⟩ := m
  have a : x.val = imageRuling y.val p := by
    ext i j
    have b : mv x.val (unit j) = dot p (unit j) • y.val :=
      congrArg Subtype.val (DFunLike.congr_fun e (unit j))
    rw [Costing.entry] at b
    have z := congrFun b i
    change x.val i j = dot p (unit j) * y.val i at z
    change x.val i j = y.val i * p j
    rw [z,mul_comm]
    congr 1
    change ∑ i, p i * (if i = j then 1 else 0) = p j
    simp
  exact a ▸ x.property
end

-- RowEndPencil
/-! A binary rank-one pencil has a common factor, and two generators already cut out its annihilator. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

theorem separate_dual {f g : D X} (n : f ≠ 0) (e : f ≠ g) :
    ∃ x, f x = 1 ∧ g x = 0 := by
  obtain ⟨l,a,b⟩ := separating n e
  obtain ⟨x,rfl⟩ := (Module.evalEquiv F X).surjective l
  exact ⟨x,a,b⟩

theorem common_factor {f g : D Y} {x y : X}
    (nf : f ≠ 0) (ng : g ≠ 0) (nx : x ≠ 0) (ny : y ≠ 0)
    (r : rho (f.smulRight x + g.smulRight y) = 1) : f = g ∨ x = y := by
  by_cases e : f = g
  · exact Or.inl e
  obtain ⟨a,ha,ka⟩ := separate_dual nf e
  obtain ⟨b,hb,kb⟩ := separate_dual ng (Ne.symm e)
  by_contra! no
  have i : x ∈ (f.smulRight x + g.smulRight y).range := by
    exact ⟨a,by simp [ha,ka]⟩
  have j : y ∈ (f.smulRight x + g.smulRight y).range := by
    exact ⟨b,by simp [hb,kb]⟩
  have q := two_points _ i j nx ny no.2
  unfold rho at r
  omega

theorem equations {E : Submodule F X} (d : finrank F E.dualAnnihilator = 2)
    {f g : D X} (mf : f ∈ E.dualAnnihilator) (mg : g ∈ E.dualAnnihilator)
    (nf : f ≠ 0) (ng : g ≠ 0) (ne : f ≠ g) (x : X) (a : f x = 0) (b : g x = 0) :
    x ∈ E := by
  have sub : E ≤ (f.prod g).ker := by
    intro y m
    apply LinearMap.mem_ker.mpr
    exact Prod.ext ((Submodule.mem_dualAnnihilator _).mp mf y m)
      ((Submodule.mem_dualAnnihilator _).mp mg y m)
  obtain ⟨u,hu,ku⟩ := separate_dual nf ne
  obtain ⟨v,hv,kv⟩ := separate_dual ng (Ne.symm ne)
  have m : ((1,0) : Bits) ∈ (f.prod g).range := ⟨u,Prod.ext hu ku⟩
  have n : ((0,1) : Bits) ∈ (f.prod g).range := ⟨v,Prod.ext kv hv⟩
  have lo := two_points _ m n (by decide) (by decide) (by decide)
  have p := Subspace.finrank_add_finrank_dualAnnihilator_eq E
  have q := (f.prod g).finrank_range_add_finrank_ker
  have r := Submodule.finrank_mono sub
  rw [Submodule.eq_of_le_of_finrank_eq sub (by omega)]
  exact LinearMap.mem_ker.mpr (Prod.ext a b)
end

-- RowEndTypes
/-! The passage from (98) to two intrinsic alternatives in the three-by-four rectangle. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

theorem plane_for {x y : V} (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) :
    ∃ L : Submodule F V, x ∈ L ∧ y ∈ L ∧ finrank F L = 2 := by
  let A := Submodule.span F {x}
  let B := Submodule.span F {y}
  have a : finrank F A = 1 := finrank_span_singleton nx
  have b : finrank F B = 1 := finrank_span_singleton ny
  have m : x ∈ A ⊔ B := (le_sup_left : A ≤ A ⊔ B) (Submodule.subset_span rfl)
  have n : y ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) (Submodule.subset_span rfl)
  have e := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h := two_points _ m n nx ny ne
  exact ⟨_,m,n,by omega⟩

/-- Rank one for every nonzero equation, as in (98). -/
def Atoms (E : Submodule F (MatL V Y)) :=
  ∀ l ∈ E.dualAnnihilator, l ≠ 0 → rho (pull l) = 1

/-- All maps factoring through a common three-dimensional quotient. -/
def HasSquare (E : Submodule F (MatL V Y)) :=
  ∃ t : V, t ≠ 0 ∧ ∀ x : MatL V Y, x t = 0 → x ∈ E

/-- Terminal geometry (126). Only containment is needed. -/
def HasRows (E : Submodule F (MatL V Y)) :=
  ∃ (l : D Y) (L : Submodule F V), l ≠ 0 ∧ finrank F L = 2 ∧
    ∀ x : MatL V Y, (∀ t ∈ L, l (x t) = 0) → x ∈ E

theorem types {E : Submodule F (MatL V Y)}
    (d : finrank F E.dualAnnihilator = 2) (r : Atoms E) :
    HasRows E ∨ HasSquare E := by
  obtain ⟨a,b,ma,mb,na,nb,ne⟩ := two_members E.dualAnnihilator d
  obtain ⟨f,p,nf,np,eq⟩ := atom_of_rank (r a ma na)
  obtain ⟨g,q,ng,nq,eg⟩ := atom_of_rank (r b mb nb)
  have e : a = probeL f p := pull_ext (eq.symm.trans (pull_probe _ _).symm)
  have k : b = probeL g q := pull_ext (eg.symm.trans (pull_probe _ _).symm)
  have h := r (a+b) (Submodule.add_mem _ ma mb) ((add_zero_iff _ _).not.mpr ne)
  rw [pull_add,←eq,←eg] at h
  rcases common_factor nf ng np nq h with rfl|rfl
  · obtain ⟨L,m,n,t⟩ := plane_for np nq (fun h => ne (by rw [e,k,h]))
    exact Or.inl ⟨f,L,nf,t,fun x hit => equations d ma mb na nb ne x
      (by rw [e]; exact hit p m) (by rw [k]; exact hit q n)⟩
  right
  refine ⟨p,np,fun x hit => equations d ma mb na nb ne x ?_ ?_⟩
  · rw [e]
    change f (x p) = 0
    rw [hit,map_zero]
  rw [k]
  change g (x p) = 0
  rw [hit,map_zero]
end

-- RowEndReduction
/-! The dimensions of a compressed neighbour and its annihilator. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}

theorem pencil_dim {Y Z : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
    (i : MatL Z (MatL V Y)) (h : Function.Injective i)
    (d : finrank F Z = 10) (dim : finrank F Y = 3) :
    finrank F i.range.dualAnnihilator = 2 := by
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq i.range
  rw [LinearMap.finrank_range_of_inj h,d,finrank_linearMap,vdim,dim] at e
  omega

theorem neighbour_dims (f : Setup a b c u v) (low : MinimumEight a) :
    finrank F (Out (neighbour b c u v)) = 3 ∧
      finrank F (compress (neighbour b c u v)).range.dualAnnihilator = 2 := by
  let U := neighbour b c u v
  have d : finrank F U = 10 := (f.ten low).2
  have ht : height U ≤ 3 := into_three f.row (fun _ m => LinearMap.mem_ker.mpr (f.kills m))
  have w : width U ≤ 4 := (LinearMap.finrank_range_le _).trans vdim.le
  have e := (rectangle U).trans (Nat.mul_le_mul_right _ w)
  have dim : finrank F (Out U) = 3 := by rw [out_dim]; omega
  refine ⟨dim,?_⟩
  exact pencil_dim (compress U) (compress_inj U) d dim
end

-- RowEndSquare
/-! Construct an injective rank-preserving square directly inside the uncompressed neighbour. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {U : Space} {t : V}

theorem backward {A B : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (i : MatL A B) (inj : Function.Injective i) : ∃ b : MatL B A, ∀ x, b (i x) = x := by
  obtain ⟨b,r⟩ := LinearMap.exists_leftInverse_of_injective i (LinearMap.ker_eq_bot.mpr inj)
  exact ⟨b,fun x => DFunLike.congr_fun r x⟩

/-- Map the square back to the original matrices. Every one of these
matrices kills the same vector t. -/
theorem square_map {p : MatL V X} (sur : Function.Surjective p) (zero : p t = 0)
    (all : ∀ x : MatL V (Out U), x t = 0 → x ∈ (compress U).range) :
    ∃ j : MatL (MatL X (Out U)) M, Function.Injective j ∧
      (∀ x, rk (j x) = rho x) ∧ j.range ≤ U ∧ t ∈ orth j.range := by
  obtain ⟨b,r⟩ := backward (compress U) (compress_inj U)
  let k := b.comp (pre p)
  have killed (x : MatL X (Out U)) : pre p x t = 0 := by
    change x (p t) = 0
    rw [zero,map_zero]
  have back (x : MatL X (Out U)) : compress U (k x) = pre p x := by
    obtain ⟨z,e⟩ := all _ (killed x)
    change compress U (b (pre p x)) = pre p x
    rw [←e,r]
  refine ⟨U.subtype.comp k,?_,?_,?_,?_⟩
  · intro x y e
    have eq : k x = k y := Subtype.ext e
    exact pre_inj sur (by rw [←back,←back,eq])
  · intro x
    change rk (k x).val = _
    rw [compress_rank,back,pre_rho sur]
  · rintro _ ⟨x,rfl⟩
    exact (k x).property
  · apply mem_orth.mpr
    rintro _ ⟨x,rfl⟩
    exact congrArg Subtype.val ((DFunLike.congr_fun (back x) t).trans (killed x))

abbrev Domain (t : V) := V ⧸ (Submodule.span F {t} : Submodule F V)

theorem square_chart (sq : HasSquare (compress U).range) :
    ∃ t : V, t ≠ 0 ∧ finrank F (Domain t) = 3 ∧
      ∃ j : MatL (MatL (Domain t) (Out U)) M, Function.Injective j ∧
      (∀ x, rk (j x) = rho x) ∧ j.range ≤ U ∧ t ∈ orth j.range := by
  obtain ⟨t,nt,h⟩ := sq
  let L := Submodule.span F {t}
  have kill : L.mkQ t = 0 := by
    apply LinearMap.mem_ker.mp
    rw [Submodule.ker_mkQ]
    exact Submodule.subset_span (Set.mem_singleton _)
  have e := L.mkQ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr L.mkQ_surjective,finrank_top,Submodule.ker_mkQ,vdim,
    show finrank F L = 1 from finrank_span_singleton nt] at e
  exact ⟨t,nt,Nat.add_right_cancel e,square_map L.mkQ_surjective kill h⟩
end

-- RowEndFinal
/-! The square obstruction on a subspace. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}

/-- Signature of the remaining full-square exclusion. -/
def NoSquare (U : Space) : Prop :=
  ∀ {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y],
    finrank F X = 3 → finrank F Y = 3 →
    ∀ (j : MatL (MatL X Y) M) (t : V), Function.Injective j →
      (∀ x, rk (j x) = rho x) → j.range ≤ U → t ∈ orth j.range → t ≠ 0 → False
end

end Audit43.Binary.Eight.RowEnd
end

-- Terminal
/-! Neither possible rank-one plane of equations can occur at a weight-eight test. -/
noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {u v : V}

theorem no_square (f : Setup a b c u v) (low : MinimumEight a) :
    NoSquare (neighbour b c u v) := by
  intro X Y _ _ _ _ _ _ dx dy j t inj rank sub kill nt
  obtain ⟨_,_⟩ := binary_size (MatL X Y)
  have size : (free b u v).card ≤ 34 := by
    have p : (supp b (ruling u v)).card = 8 := f.eight
    have h := f.card
    rw [free,Finset.card_compl]
    omega
  have g : Model j c (free b u v) := by
    refine ⟨dx,dy,inj,rank,f.pc,size,?_⟩
    intro x i n
    exact away_iff.mp (sub ⟨x,rfl⟩) i (by simpa using n)
  have W : Window a b c u v t (invertibles j) := by
    apply InvPair.window f nt
    intro x m
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp m
    exact ⟨sub ⟨y,rfl⟩,(rank y).trans (Finset.mem_filter.mp p).2,
      mem_orth.mp kill _ ⟨y,rfl⟩⟩
  exact g.no_square W kill low

end Audit43.Binary.Eight.Block
end

-- TwoSpectrum
/-! The support of size four forces an OR, and its first test uses just the same four coefficients. -/
noncomputable section
namespace Audit43.Binary.Eight.Coverage
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

variable {X : Type} [AddCommGroup X] [Module F X] [Fintype X]
    {r : X → ℕ} {q : X → F} {P N : Finset (Frequencies X)}

def eitherBit (l m : Frequencies X) (x : X) : F :=
  if l x = 0 ∧ m x = 0 then 0 else 1

omit [Fintype X] in
theorem either_form {l m : Frequencies X} (a : l ≠ 0) (b : m ≠ 0) (ne : l ≠ m)
    (inv : ∀ x, 2 * sign (q x) =
      (∑ k ∈ ({l,m,l+m} : Finset (Frequencies X)), sign (k x)) -
      ∑ k ∈ ({0} : Finset (Frequencies X)), sign (k x)) : q = eitherBit l m := by
  have s : l ∉ ({m,l+m} : Finset (Frequencies X)) := by simp [ne,b]
  have t : m ∉ ({l+m} : Finset (Frequencies X)) := by simp [a]
  funext x
  have h := inv x
  rw [Finset.sum_insert s,Finset.sum_insert t,Finset.sum_singleton,Finset.sum_singleton,
      LinearMap.zero_apply,LinearMap.add_apply] at h
  exact (show ∀ u v w : F, 2 * sign w = sign u + (sign v + sign (u+v)) - sign 0 →
    w = if u = 0 ∧ v = 0 then 0 else 1 by decide) _ _ _ h

omit [Fintype X] in
theorem pair_support {B : Submodule F (Frequencies X)}
    (p : P.card = 3) (n : N.card = 1) (z : 0 ∈ N) (dis : Disjoint P N)
    (cov : ∀ l, l ∈ P ∪ N ↔ l ∈ B) :
    ∃ l m : Frequencies X, l ≠ 0 ∧ m ≠ 0 ∧ l ≠ m ∧ P = {l,m,l+m} ∧ N = {0} := by
  have zero : N = {0} := Eq.symm <| Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr z)
    (by rw [n,Finset.card_singleton])
  obtain ⟨l,a⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨m,b,d⟩ := Finset.exists_mem_ne (show 1 < P.card by omega) l
  have nl : l ≠ 0 := fun e => Finset.disjoint_left.mp dis a (e.symm ▸ z)
  have nm : m ≠ 0 := fun e => Finset.disjoint_left.mp dis b (e.symm ▸ z)
  have add : l+m ∈ P ∪ N := (cov _).mpr (B.add_mem
    ((cov _).mp (Finset.mem_union_left _ a)) ((cov _).mp (Finset.mem_union_left _ b)))
  have h : l+m ∈ P := (Finset.mem_union.mp add).resolve_right (by
    rw [zero,Finset.mem_singleton]; exact (add_zero_iff _ _).not.mpr d.symm)
  refine ⟨l,m,nl,nm,d.symm,?_,zero⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff,a,b,h]
  have s : l ∉ ({m,l+m} : Finset (Frequencies X)) := by simp [Ne.symm d,nm]
  have t : m ∉ ({l+m} : Finset (Frequencies X)) := by simp [nl]
  rw [p,Finset.card_insert_of_notMem s,Finset.card_insert_of_notMem t,Finset.card_singleton]

end Audit43.Binary.Eight.Coverage
end
