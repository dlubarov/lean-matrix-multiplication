import BinaryMM.C43LastCases

/-!
# 44. The two support bounds and ordinary matrix multiplication
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.DualGain
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset SquareGrowth WideGrowth Weak Weak.Fifteen Boundary ShortFour Edge TableProof

-- DualSupportSeven
/-! With the earlier triple bound of nineteen, seven dimensions already need twenty-six positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem seven26 (r : Strong a b c) (fit : Fits c H S) (d : finrank F H = 7)
    (h : height H = 3) : 26 ≤ S.card := by
  obtain ⟨T,t,m⟩ := trim fit
  have f : Fits c H T := fun x hx => on_actual t ⟨x,hx⟩
  have low := r.seven d.ge h.le f
  have n := r.n
  have sub := card_le_card m
  obtain ⟨aH,bH⟩ := neighbour_caps r.exact.cycle.cycle f
  have cap := r.thin19 (off_fit b T) (.inl (by omega))
  rw [card_compl] at cap
  by_cases w : width H = 4
  · have := (containing_cost r.exact.cycle.cycle (FrobeniusRows.eight_extra H h.le (by omega)) f).2
    omega
  have := (Eighteen.area H).1
  have := (rectangle H).trans (Nat.mul_le_mul_left _ h.le)
  have also := r.cycle.cycle.thin19 (off_fit a T) (.inr (by omega))
  rw [card_compl] at also
  have := actual_cost r.exact.cycle.cycle (Weak.all_seven sq22 H d.ge h.le) t
  omega
end

-- DualPlane18
/-! The ruling plane bound eighteen now precedes the last three triple cases. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem no17 (r : Strong a b c) (n : u ≠ 0) (d : finrank F P = 2)
    (t : IsSupport ((b.comp (ruling u)).domRestrict P) S) : S.card ≠ 17 := by
  intro eq
  have g := ruling_neighbours r.exact n (show 0 < finrank F P by omega) t
  obtain ⟨z,h⟩ := r.six_pivots (.inr eq) d g
  have dim : finrank F (away c S) = 7 := by
    have := r.eight28 (off_fit c S) (h:=h.le)
    rw [card_compl] at this
    have := r.n
    omega
  have := seven26 r (off_fit c S) dim h
  rw [card_compl] at this
  have := r.n
  omega

theorem planes18 (r : Strong a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 2 18 := by
  intro P d T fit
  let f := (b.comp (ruling u)).domRestrict P
  let S := univ.filter fun i => ∃ x, f x i ≠ 0
  have act : IsSupport f S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (act i).mp hi
    exact of_not_not fun no => m (fit x i no)
  apply le_trans _ (card_le_card sub)
  have := r.lower17 u hu P d S (on_actual act)
  have := no17 r hu d act
  omega

theorem triples21 (r : Strong a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 3 21 :=
  next_lower (planes18 r u hu) (by intro m le h; change m ≤ 7*(m-18) at h; omega)

theorem thin21 (r : Strong a b c) (fit : Fits b H S)
    (sm : width H ≤ 1 ∨ height H ≤ 1) (d : 3 ≤ finrank F H) : 21 ≤ S.card := by
  have bound {a b c : M →ₗ[F] (I → F)} {H : Space} (p : Strong a b c)
      (f : Fits b H S) (w : width H ≤ 1) (m : 3 ≤ finrank F H) : 21 ≤ S.card := by
    obtain ⟨L,le,ld⟩ := take_dim H m
    obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
    exact triples21 p v nv Q (dq.trans ld) S (fun z => f _ (le (inc z)))
  rcases sm with w|h
  · exact bound r fit w d
  exact bound r.back (fits_flip fit) h (by rwa [dim_rev])
end

-- DualSupportSix
/-! Six dimensions of height at most three require twenty-four positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

theorem six24 (r : Strong a b c) (fit : Fits c H S) (d : 6 ≤ finrank F H)
    (h : height H ≤ 3) : 24 ≤ S.card := by
  by_cases high : 7 ≤ finrank F H
  · exact r.seven high h fit
  by_cases narrow : width H ≤ 2 ∨ height H ≤ 2
  · exact le_trans (by decide : 24 ≤ 25) (r.cycle.cycle.five25 fit narrow (by omega))
  push Not at narrow
  obtain ⟨T,t,m⟩ := trim fit
  have f : Fits c H T := fun x hx => on_actual t ⟨x,hx⟩
  have sub := card_le_card m
  have n := r.n
  obtain ⟨aH,bH⟩ := neighbour_caps r.exact.cycle.cycle f
  have b3 := thin21 r (off_fit b T) (.inl (by omega))
  rw [card_compl] at b3
  by_cases w : width H = 4
  · have q := FrobeniusRows.six_extra H h (by omega)
    have := Weak.basic_cost r.exact q f
    have := (containing_cost r.exact.cycle.cycle q f).2
    omega
  have := (Eighteen.area H).1
  have pay := FrobeniusRows.eight_extra H h (by omega)
  have low := Weak.basic_cost r.exact pay f
  have b4 := (r.thin (off_fit b T) (.inl (by omega))).2.2.2
  have a3 := thin21 r.next.next (off_fit a T) (.inr (by omega))
  have a4 := (r.cycle.cycle.thin (off_fit a T) (.inr (by omega))).2.2.2
  rw [card_compl] at b4 a3 a4
  have := actual_cost r.exact.cycle.cycle pay t
  omega
end

end Audit43.Binary.Eight.Early.DualGain
end

noncomputable section
namespace Audit43.Binary.Eight.Early.DualGain.Gap
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open NextFull
open NextFull (checks)
open Edge Geo RowEnd Boundary Finset SquareGrowth WideGrowth

-- DualSplit
/-! Equality in the ruling-neighbour inequality splits the residual
code as a sum of codes confined to one ruling label. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {H : Space} {P : Submodule F V}

abbrev labels (b : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S : Finset I) :=
  (ruled b u S).domRestrict P

theorem msg_allowed (e : Exact a b c)
    (act : IsSupport ((b.comp (ruling u)).domRestrict P) S) :
    MSG c u S ≤ Binary.allowed (labels b u P S) (checks a S) := by
  rintro _ ⟨z,rfl⟩ y x
  let w := ruling u y.val
  let r (i : I) := a x i * b w i * c z.val i
  calc
    _ = ∑ i : S, r i := by
      apply sum_congr rfl
      intro i _
      change a x i * (b w i * c z.val i) = a x i * b w i * c z.val i
      rw [mul_assoc]
    _ = ∑ i ∈ S, r i := (sum_subtype S (fun _ => Iff.rfl) r).symm
    _ = ∑ i, r i := by
      apply sum_subset (subset_univ S)
      intro i _ hi
      have hi' : b w i = 0 := on_actual act y _ hi
      simp [r,hi']
    _ = 0 := (e x w z.val).symm.trans (kills x u y.val z)

omit [Fintype I] in
theorem check_lim (a : M →ₗ[F] (I → F)) (S : Finset I) :
    16 + finrank F (checks a S) ≤ S.card + finrank F (away a S) := by
  have h := Weak.guards_bound ((readAt S).comp a) (checks a S).subtype (fun x z => by
    refine Eq.trans ?_ (x.property z)
    exact sum_congr rfl (fun _ _ => mul_comm _ _))
  rw [Submodule.range_subtype,Fintype.card_coe] at h
  have d := ((readAt S).comp a).finrank_range_add_finrank_ker
  rw [Weak.matrix_dim] at d
  unfold away
  omega

omit [Fintype I] in
theorem msg_low (c : M →ₗ[F] (I → F)) (S : Finset I) (u : V) :
    12 ≤ finrank F (MSG c u S) + finrank F (away c S) := by
  have d := (rowAction u).finrank_range_add_finrank_ker
  have lim := (rowAction u).range.finrank_le
  rw [Weak.matrix_dim] at d
  rw [vdim] at lim
  have h := project_balance c (rowAction u).ker S
  apply le_trans _ (Nat.add_le_add_left (Submodule.finrank_mono (inf_le_right (a:=(rowAction u).ker)
    (b:=away c S))) (finrank F (MSG c u S)))
  rw [show finrank F (MSG c u S) + finrank F ↥((rowAction u).ker ⊓ away c S) =
      finrank F (rowAction u).ker from h]
  omega

theorem split (e : Exact a b c)
    (act : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (eq : S.card + finrank F (away a S) + finrank F (away c S) = 28) :
    MSG c u S = checks a S ∧ checks a S ≤ pieces (labels b u P S) (checks a S) := by
  let D := Binary.allowed (labels b u P S) (checks a S)
  have ac : Active (labels b u P S) := fun i => (act i).mp i.property
  have inc : MSG c u S ≤ D := msg_allowed e act
  have q := Submodule.finrank_mono inc
  have lim := check_lim a S
  have lo := msg_low c S u
  obtain ⟨_,_,_,_,w,_,hi⟩ := systematic ac (checks a S)
  change _ + finrank F D = _ at hi
  have sp : D ≤ pieces (labels b u P S) (checks a S) := exact_split ac (by
    change finrank F (checks a S) = finrank F D
    omega)
  have m := inc.trans sp
  have same := Submodule.eq_of_le_of_finrank_le (m.trans (show pieces (labels b u P S)
    (checks a S) ≤ checks a S from Submodule.span_le.mpr fun _ v => v.1)) (by omega)
  exact ⟨same,same.ge.trans m⟩
end

-- DualLift
/-! A split code with seven dimensions on twenty-two positions supplies
a word of weight at most three. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
  {u v : V} {H : Space} {P : Submodule F V}

open Weak (used piecesWords)

omit [Fintype I] in
theorem group_bound {m : ℕ} (planes : Lower (b.comp (ruling u)) 2 m)
    (dp : finrank F P = 3) (act : IsSupport ((b.comp (ruling u)).domRestrict P) S) (i : S) :
    m + (group (labels b u P S) i).card ≤ S.card := by
  let g := group (labels b u P S) i
  let f := (LinearMap.proj i).comp (labels b u P S)
  have nz : f ≠ 0 := by
    obtain ⟨x,hx⟩ := (act i).mp i.property
    exact fun e => hx (DFunLike.congr_fun e x)
  let Q := f.ker.map P.subtype
  have d : finrank F Q = 2 := by
    unfold Q
    rw [Submodule.finrank_map_subtype_eq]
    have := Dual.finrank_ker_add_one_of_ne_zero nz
    exact Nat.add_right_cancel (show finrank F f.ker + 1 = 2 + 1 from this.trans dp)
  have sub : g.image Subtype.val ⊆ S := by
    intro j hj
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    exact x.property
  have lo : m ≤ (S \ g.image Subtype.val).card := by
    apply planes Q d
    rintro ⟨_,y,hy,rfl⟩ j no
    by_cases hj : j ∈ S
    · have hi : j ∈ g.image Subtype.val := of_not_not fun n => no (mem_sdiff.mpr ⟨hj,n⟩)
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact ((mem_filter.mp hz).2 y).symm.trans (LinearMap.mem_ker.mp hy)
    exact on_actual act y _ hj
  have size := card_sdiff_add_card_eq_card sub
  rw [card_image_of_injective _ Subtype.val_injective] at size
  exact (Nat.add_le_add_right lo _).trans_eq size

theorem short (e : Exact a b c)
    (act : IsSupport ((b.comp (ruling u)).domRestrict P) S)
    (eq : S.card + finrank F (away a S) + finrank F (away c S) = 28)
    (small : ∀ i, (group (labels b u P S) i).card ≤ 5)
    (few : S.card + 4 * finrank F (away c S) < 48) :
    ∃ w ∈ MSG c u S, w ≠ 0 ∧ (used w).card ≤ 3 := by
  obtain ⟨same,inc⟩ := split e act eq
  by_contra! bad
  have long (x) (m : x ∈ piecesWords (labels b u P S) (checks a S)) : 4 ≤ (used x).card :=
    bad x (same.ge m.1) m.2.1
  have high := count4 small long (T:=univ) (fun _ _ i ni => (ni (mem_univ i)).elim)
  rw [card_univ,Fintype.card_coe] at high
  have := Submodule.finrank_mono (same.le.trans inc)
  have := msg_low c S u
  omega

theorem lift (killed : away c S ≤ (rowAction u).ker) {w : S → F}
    (m : w ∈ MSG c u S) (n : w ≠ 0) :
    ∃ T : Finset I, ∃ K : Space, T.card ≤ Sᶜ.card + (used w).card ∧
      K ≤ (rowAction u).ker ∧ Fits c K T ∧ finrank F (away c S) < finrank F K := by
  let T := Sᶜ ∪ (used w).image Subtype.val
  let K := part c T ⊓ (rowAction u).ker
  have sub : Sᶜ ⊆ T := subset_union_left
  have le : away c S ≤ K := le_inf (off_le c (by simpa using compl_le_compl sub)) killed
  have size := card_union_le Sᶜ ((used w).image Subtype.val)
  rw [card_image_of_injective _ Subtype.val_injective] at size
  refine ⟨T,K,size,inf_le_right,fun x hx => inside_fit c T _ hx.1,?_⟩
  by_contra! bad
  have eq := Submodule.eq_of_le_of_finrank_le le bad
  obtain ⟨x,hx⟩ := m
  have xk : x.val ∈ K := by
    refine ⟨away_iff.mpr ?_,x.property⟩
    intro i hi
    have ins : i ∈ S := of_not_not fun h => mem_compl.mp hi (sub (mem_compl.mpr h))
    by_contra ne
    apply mem_compl.mp hi
    refine mem_union_right _ (mem_image.mpr ⟨⟨i,ins⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩)
    rw [← hx]
    exact ne
  rw [←eq] at xk
  apply n
  rw [← hx]
  ext j
  exact away_iff.mp xk j j.property
end

end Audit43.Binary.Eight.Early.DualGain.Gap
end

-- DualTriple23
/-! A triple on twenty-one positions leaves too little room for six dimensions. At twenty-two, add a single short word. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.DualGain
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset SquareGrowth WideGrowth Weak Weak.Fifteen Boundary ShortFour Edge TableProof

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

open NextFull
open Weak (used)

theorem small22 (r : Strong a b c) (hu : u ≠ 0) (dp : finrank F P = 3)
    (act : IsSupport ((b.comp (ruling u)).domRestrict P) S) (len : S.card ≤ 22) :
    finrank F (away a S) ≤ 1 := by
  have near := ruling_neighbours r.exact hu (P:=P) (by omega) act
  have w : width (away a S) ≤ 1 := by have := near.small_width; omega
  have lo := triples21 r u hu P dp S (on_actual act)
  have n := r.n
  have ct : Sᶜ.card ≤ 21 := by rw [card_compl];omega
  have g : finrank F (away a S) ≤ 2 := by
    by_cases h : S.card ≤ 21
    · exact r.small21 hu dp act h
    have := thin21 r.next.next (off_fit a S) (.inl w)
    rw [card_compl] at this
    omega
  have z : 26 ≤ S.card + finrank F (away c S) := by have := near.budget;omega
  by_contra! bad
  have d2 : finrank F (away a S) = 2 := by omega
  obtain ⟨v,nv,Q,d,inc⟩ := row_rep (away a S) w (by omega)
  let E := univ.filter fun i => ∃ x : Q, a (ruling v x.val) i ≠ 0
  have actual : IsSupport ((a.comp (ruling v)).domRestrict Q) E :=
    fun i => mem_filter.trans (and_iff_right (mem_univ _))
  have sub : E ⊆ Sᶜ := by
    intro i m
    obtain ⟨x,xh⟩ := (actual i).mp m
    exact of_not_not fun n => xh (off_fit a S _ (inc x) i n)
  have e18 := planes18 r.next.next v nv Q (d.trans d2) E (on_actual actual)
  have g' := ruling_neighbours r.exact.cycle.cycle nv (P:=Q) (by omega) actual
  have w2 : width (away c E) ≤ 2 := by have := g'.small_width; omega
  have dlim := r.cycle.cycle.five25 (off_fit c E) (.inl w2)
  rw [card_compl] at dlim
  have charge (J : Finset I) (sub' : S ⊆ J) (size : J.card ≤ 22) (e : E ⊆ Jᶜ) :
      28 ≤ Jᶜ.card + finrank F (away c E) + 3 := by
    have y := grow_off c sub'
    have := card_le_card sub'
    have high : 3 ≤ height (away c J) := by
      by_contra! bad
      have := r.cycle.cycle.four (off_fit c J) (.inr (by omega)) (by omega)
      have := r.cycle.cycle.five25 (off_fit c J) (.inr (by omega))
      have := card_compl J
      omega
    have bw : width (part b J) ≤ 1 := by
      have := (neighbour_caps r.exact.cycle.cycle (off_fit c J)).2
      unfold part
      omega
    have lim := (r.thin (inside_fit b J) (.inl bw)).2.2.2
    have := (g'.shorten e).2
    omega
  have eqS := card_compl S
  have c21 := charge S (Subset.refl _) len sub
  have sz : 23 ≤ Eᶜ.card := by
    apply Sixteen.support23 r.next.next
    · rwa [part,compl_compl]
    rw [part,compl_compl]
    omega
  rw [card_compl] at sz
  obtain ⟨i,m,ne⟩ : ∃ i ∈ Sᶜ, i ∉ E := by
    by_contra! all
    have := card_le_card (show Sᶜ ⊆ E from fun _ m => all _ m)
    omega
  have h : E ⊆ (insert i S)ᶜ := by
    intro k hk
    exact mem_compl.mpr fun t => (mem_insert.mp t).elim (fun e => ne (e ▸ hk))
      (mem_compl.mp (sub hk))
  have l := card_insert_of_notMem (mem_compl.mp m)
  have := charge (insert i S) (subset_insert _ _) (by omega) h
  rw [card_compl] at this
  omega

theorem no_short (r : Strong a b c) (hu : u ≠ 0) (dp : finrank F P = 3)
    (act : IsSupport ((b.comp (ruling u)).domRestrict P) S) (len : S.card ≤ 22) : False := by
  have g := small22 r hu dp act len
  have h := ruling_neighbours r.exact hu (P:=P) (by omega) act
  have := h.budget
  have n := r.n
  have lo := triples21 r u hu P dp S (on_actual act)
  have z : finrank F (away c S) = 5 := by
    have := six24 r (off_fit c S) (h:=h.large_height)
    rw [card_compl] at this
    omega
  obtain ⟨w,m,nw,sz⟩ := Gap.short r.exact act (by omega) (fun i => by
    have := Gap.group_bound (planes18 r u hu) dp act i
    omega) (by omega)
  obtain ⟨T,K,size,ker,fit,low⟩ := Gap.lift h.killed m nw
  have := six24 r fit (by omega) (into_three hu ker)
  rw [card_compl] at size
  omega

theorem triples23 (r : Strong a b c) (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 3 23 := by
  intro P p Q fit
  let f := (b.comp (ruling u)).domRestrict P
  let S := univ.filter fun i => ∃ x, f x i ≠ 0
  have act : IsSupport f S := fun i => by simp [S]
  have sub : S ⊆ Q := by
    intro i hi
    obtain ⟨x,m⟩ := (act i).mp hi
    exact of_not_not fun no => m (fit x i no)
  apply le_trans _ (card_le_card sub)
  by_contra! bad
  exact no_short r hu p act (by omega)

end Audit43.Binary.Eight.Early.DualGain
end

-- DualCompletion
/-! A single exact plane size suffices for the binary lower bound. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

def NoTwelve : Prop :=
  ∀ (I : Type) [Fintype I] (a b c : M →ₗ[F] (I → F)) u P S,
    TwelveCase a b c u P S → False

theorem lift_size {m : ℕ} (r : Lower (b.comp (ruling u)) 2 m)
    (ex : ∀ P : Submodule F V, finrank F P = 2 →
      ∀ S, IsSupport ((b.comp (ruling u)).domRestrict P) S → S.card ≠ m) :
    Lower (b.comp (ruling u)) 2 (m+1) := by
  intro P d T fit
  let h := (b.comp (ruling u)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,y⟩ := (s i).mp hi
    exact of_not_not fun f => y (fit x i f)
  have := card_le_card sub
  have := r P d S (on_actual s)
  have := ex P d S s
  omega

theorem NoTwelve.thirteen (n : NoTwelve) : Thirteen := by
  intro I inst a b c r u hu
  apply lift_size (r.plane12 u hu)
  intro P d S s eq
  exact n I a b c u P S (r.at_twelve hu d s eq)

theorem rank43_of_twelve (n : NoTwelve) : Shortest 43 := by
  apply Global.rank43_of_rulings
  intro I inst a b c e len least u hu
  have r : Ready a b c := ⟨e,len,least⟩
  have f := r.strong n.thirteen
  exact ⟨DualGain.planes18 f u hu, DualGain.triples23 f u hu⟩

end Audit43.Binary.Eight.Early.PlaneRise
end

-- BinaryLowerBound
/-! Closing the twelve-position case and the binary four by four lower bound. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.PlaneRise
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect Finset WideGrowth ShortPlane Advance Weak Weak.Fifteen Boundary ShortFour Edge TableProof

variable {I : Type} [Fintype I] {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {T S J : Finset I}

variable {X : Type} [AddCommGroup X] [Module F X] {f : X →ₗ[F] (I → F)} {L : Submodule F (I → F)}

open FullFive TableProof.Board

open FullThirtyThree

open Change

namespace Wing
variable {K L : Space} {U R W Ω : Finset I} {k : I}

theorem close_run (g : Wing a b c u P S T H) {t : Test}
    (run : Run t (front a H T) ((readAt T).comp c) (echoes b H T))
    (len : t.positions = 30) (rk : t.relations = 6)
    (kind : 16 ≤ t.forms ∨ t = low ∧ height H = 3) (ck : confirmed t) : False := by
  have small : SmallPair (front a H T) ((readAt T).comp c) (echoes b H T) := by
    intro e s p q r B n l lo fp fr
    apply g.five_three e B n l lo _ fr
    convert fp using 2
    congr 2
    exact Subsingleton.elim _ _
  exact play_from (guard:=finalStep) run len rk (g.blocked run len rk kind)
    ck (g.price_all small) (g.begin30 g.full)

theorem impossible (g : Wing a b c u P S T H) : False := by
  obtain ⟨h,z,k⟩|⟨h,k,_⟩ := g.costs
  · exact g.close_run (g.run_high h z k) rfl rfl (.inl le_rfl) final_checks.1
  have := g.cc
  by_cases l : finrank F (away c T) = 0
  · exact g.close_run (g.run_mid h l k) rfl rfl (.inl le_rfl) final_checks.2.1
  exact g.close_run (g.run_low h (by omega) k) rfl rfl (.inr ⟨rfl,h⟩) final_checks.2.2

end Wing

theorem no_twelve : NoTwelve := by
  intro I inst a b c u P S g
  exact g.active.impossible

end Audit43.Binary.Eight.Early.PlaneRise

namespace Audit43.Binary
open TwentyThree Eight.Early.PlaneRise

theorem rank43 : Shortest 43 := rank43_of_twelve no_twelve

end Audit43.Binary
end

-- MatrixMultiplication
/-! A public statement with Mathlib matrix multiplication and no project-specific definitions. -/
noncomputable section
namespace Audit43.Binary
open Costing Finset

def testOutput (z : M) : Matrix (Fin 4) (Fin 4) F →ₗ[F] F where
  toFun X := ∑ i, ∑ k, X i k * z k i
  map_add' X Y := by simp only [Matrix.add_apply,add_mul,sum_add_distrib]
  map_smul' r X := by
    simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

theorem test_product (x y z : M) :
    trABC x y z = testOutput z (Matrix.of x * Matrix.of y) := by
  change _ = ∑ i, ∑ k, (Matrix.of x * Matrix.of y) i k * z k i
  unfold trABC
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mul_apply, Matrix.of_apply, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

def outputForms {J : Type} (p : J → Matrix (Fin 4) (Fin 4) F) : M →ₗ[F] (J → F) where
  toFun z i := testOutput z (p i)
  map_add' x y := by
    funext i
    change ∑ j, ∑ k, p i j k * (x k j + y k j) =
      (∑ j, ∑ k, p i j k * x k j) + ∑ j, ∑ k, p i j k * y k j
    simp only [mul_add,sum_add_distrib]
  map_smul' r x := by
    funext i
    change ∑ j, ∑ k, p i j k * (r * x k j) = r * ∑ j, ∑ k, p i j k * x k j
    simp only [mul_sum,mul_left_comm _ r]

/-- Every bilinear algorithm for multiplication of two binary four by four matrices
requires at least 43 products of linear forms. -/
theorem matrix_multiplication {J : Type} [Fintype J]
    (a b : J → Matrix (Fin 4) (Fin 4) (ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (p : J → Matrix (Fin 4) (Fin 4) (ZMod 2))
    (formula : ∀ A B, A * B = ∑ i, (a i A * b i B) • p i) :
    43 ≤ Fintype.card J := by
  let asMat : M →ₗ[F] Matrix (Fin 4) (Fin 4) F := (Matrix.ofLinearEquiv F).toLinearMap
  apply rank43 J (LinearMap.pi fun i => (a i).comp asMat)
    (LinearMap.pi fun i => (b i).comp asMat) (outputForms p)
  intro x y z
  rw [test_product,formula,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  rfl

end Audit43.Binary
end
