import BinaryMM.C03Square

/-!
# 4. Ruling planes and the two complementary spaces
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Nineteen
open Module Expansion Costing Twenty
open Square (twice add_zero_iff)
open scoped Classical

-- SixColumn
/-! A bound on the dimension of the checks. -/
section
variable {X U Y I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [Fintype I]
    {E : Submodule F (X →ₗ[F] U)} {g : I → (Y →ₗ[F] X →ₗ[F] U)}

theorem check_budget (cov : Covers E g) :
    finrank F Y * finrank F E + finrank F (checks E g) ≤
      finrank F (Submodule.span F (Set.range g)) := by
  obtain ⟨J,a,ia,span,lin⟩ := exists_linearIndependent' F g
  let : Fintype J := Fintype.ofInjective a ia
  have sub : Covers E (g ∘ a) := by intro l; rw [span]; exact cov l
  have eq : checks E g = checks E (g ∘ a) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have m : g i ∈ Submodule.span F (Set.range (g ∘ a)) := by
        rw [span]; exact Submodule.subset_span ⟨_,rfl⟩
      exact send_span (mark Y E) _ m
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨a i,rfl⟩
  rw [eq,← span,finrank_span_eq_card lin]
  exact span_budget E _ sub
end

-- CheckLines
/-! A rank-one factor and its label. -/
section
variable {X U Y I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] [Fintype I]
    {E : Submodule F (X →ₗ[F] U)} {g : I → (Y →ₗ[F] X →ₗ[F] U)}

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem factor {a : X →ₗ[F] U} {l : X →ₗ[F] F} (z : ∀ x, l x = 0 → a x = 0)
    (f : U →ₗ[F] F) : f.comp a = 0 ∨ f.comp a = l := by
  by_cases nz : ∃ x, (f.comp a) x ≠ 0
  · obtain ⟨x,m⟩ := nz
    have e := (binary_scalar _).resolve_left m
    refine Or.inr (LinearMap.ext fun t => ?_)
    have miss (y) (h : l y = 0) : f.comp a y = 0 := by rw [LinearMap.comp_apply,z _ h,map_zero]
    rw [at_active miss m t,e,smul_eq_mul,mul_one]
  exact Or.inl (LinearMap.ext fun x => not_ne_iff.mp (fun n => nz ⟨x,n⟩))

omit [FiniteDimensional F X] [FiniteDimensional F U] in
theorem isolated {a b c : X →ₗ[F] U} {l m n : X →ₗ[F] F}
    (ha : ∀ x, l x = 0 → a x = 0) (hb : ∀ x, m x = 0 → b x = 0)
    (hc : ∀ x, n x = 0 → c x = 0) (lm : l ≠ m) (ln : l ≠ n) (bad : l+m ≠ n)
    (sum : a+b+c = 0) : a = 0 := by
  apply LinearMap.ext
  intro x
  change a x = 0
  by_contra ne
  obtain ⟨f,h⟩ := Projective.exists_dual_eq_one F ne
  have nz : f.comp a ≠ 0 := fun e => zero_ne_one ((DFunLike.congr_fun e x).symm.trans h)
  have e : f.comp a + f.comp b + f.comp c = 0 := by
    rw [← LinearMap.comp_add,← LinearMap.comp_add,sum,LinearMap.comp_zero]
  have al := (factor ha f).resolve_left nz
  rcases factor hb f with r|r <;> rcases factor hc f with s|s <;> rw [r,s] at e
  · exact nz (by simpa using e)
  · rw [add_zero,al] at e
    exact ln ((add_zero_iff _ _).mp e)
  · rw [add_zero,al] at e
    exact lm ((add_zero_iff _ _).mp e)
  rw [al] at e
  exact bad ((add_zero_iff _ _).mp e)

def HasLabel (a : Y →ₗ[F] X →ₗ[F] U) (l : X →ₗ[F] F) :=
  ∀ y x, l x = 0 → a y x = 0
end

-- PivotBounds
/-! Ruling bounds and ranks on the actual support. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V} {Z : Space}
    {p : Finset I} {t : Finset p}

def Plane19 (r : M →ₗ[F] (I → F)) : Prop :=
  ∀ v : V, v ≠ 0 → Lower (r.comp (ruling v)) 2 19 ∧ Lower (r.comp (imageRuling v)) 2 19

/-- The two incidences needed before nineteen. -/
def At18 (r : V →ₗ[F] (I → F)) := Lower r 2 18 ∧ Lower r 3 23

def Start18 (r : M →ₗ[F] (I → F)) : Prop :=
  ∀ v : V, v ≠ 0 → At18 (r.comp (ruling v)) ∧ At18 (r.comp (imageRuling v))

theorem Plane19.flip (pa : Plane19 a) : Plane19 (a.comp transpose4) := by
  intro v nv
  rw [flip_row,flip_col]
  exact (pa v nv).symm

theorem Start18.flip (pa : Start18 a) : Start18 (a.comp transpose4) := by
  intro v nv
  rw [flip_row,flip_col]
  exact (pa v nv).symm

variable [Fintype I]

theorem Plane19.start (pa : Plane19 a) : Start18 a := by
  have aux (r : V →ₗ[F] (I → F)) (p : Lower r 2 19) : At18 r :=
    ⟨fun L d s f => le_trans (by decide : 18 ≤ 19) (p L d s f),
      next_lower p (by intro m he hh; change m ≤ 7*(m-19) at hh; omega)⟩
  intro v nv
  exact ⟨aux _ (pa v nv).1,aux _ (pa v nv).2⟩

/-- At most seventeen terms already force all labels distinct.
    The square weight count then requires eighteen terms. -/
theorem short_square {h : Z →ₗ[F] (I → F)}
    (rep : Formula Z h a b) (base : Base Z) (w : width Z = 3)
    (cap : Fintype.card I ≤ 17) : False := by
  obtain ⟨H,le,d⟩ := take_dim Z base.dim
  have both := base.four H le (by omega)
  have bk : Base H :=
    ⟨d.ge,le_antisymm ((height_mono le).trans_eq base.ht) both.2,
      fun L sub => base.four L (sub.trans le)⟩
  have wk := le_antisymm ((width_mono le).trans_eq w) both.1
  let r := h.comp (Submodule.inclusion le)
  have form : Formula H r a b := fun z => rep (Submodule.inclusion le z)
  let l := fun j => (LinearMap.proj j).comp r
  have inj : Function.Injective l := by
    intro i j e
    by_contra ne
    let K := (l i).ker.map H.subtype
    have lk : K ≤ H := H.map_subtype_le (l i).ker
    have dk : 4 ≤ finrank F K := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      exact Nat.le_of_succ_le_succ (d.ge.trans (scalar_cut (l i)))
    have kw := le_antisymm ((width_mono lk).trans_eq wk) (bk.four K lk dk).1
    let k := r.comp (Submodule.inclusion lk)
    let s := Finset.univ.filter fun j => ∃ z : K, k z j ≠ 0
    have sup : IsSupport k s := fun j => by simp [s]
    have miss (z : I) (eq : l z = l i) : z ∉ s := by
      intro bad
      obtain ⟨⟨_,x,hx,rfl⟩,live⟩ := (sup z).mp bad
      exact live ((DFunLike.congr_fun eq x).trans (LinearMap.mem_ker.mp hx))
    have sub : s ⊆ (Finset.univ.erase i).erase j :=
      fun z m => Finset.mem_erase.mpr ⟨fun g => miss j e.symm (g ▸ m),
        Finset.mem_erase.mpr ⟨fun g => miss i rfl (g ▸ m),Finset.mem_univ _⟩⟩
    have sz := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (by simp [Ne.symm ne]),Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ] at sz
    have q : Formula K k a b := fun z => form (Submodule.inclusion lk z)
    have fee := surplus K (by omega) s _ _ _ (short_identity q sup)
    rw [Fintype.card_coe] at fee
    omega
  obtain ⟨ix,_⟩ := binary_size H
  obtain ⟨ie,_⟩ := binary_size (evaluate H).range
  have := (Square.matrix_hits form bk d wk (by omega) inj).2.1
  omega

theorem ranks {r : V →ₗ[F] (I → F)} (p : At18 r)
    (n : Fintype.card I ≤ 42) (s : Finset I)  :
    (19 ≤ s.card → 1 ≤ finrank F ((readAt s).comp r).range) ∧
    (20 ≤ s.card → 2 ≤ finrank F ((readAt s).comp r).range) := by
  classical
  let f := (readAt s).comp r
  have df := f.finrank_range_add_finrank_ker
  have dm : finrank F V = 4 := vdim
  have tr : Lower r 3 23 := p.2
  have fu : Lower r 4 25 :=
    next_lower tr (by intro m he hh; change m ≤ 15*(m-23) at hh; omega)
  have h (z : f.ker) : onSet sᶜ (r z.val) := by
    intro i hi
    have mem : i ∈ s := by simpa using hi
    exact congrFun (LinearMap.mem_ker.mp z.property) ⟨i,mem⟩
  have card := Finset.card_compl s
  change (19 ≤ s.card → 1 ≤ finrank F f.range) ∧ (20 ≤ s.card → 2 ≤ finrank F f.range)
  constructor
  · intro l
    by_contra! bad
    have := fu f.ker (by omega) _ h
    omega
  intro l
  by_contra! bad
  by_cases k : finrank F f.ker = 3
  · have := tr f.ker k _ h
    omega
  · have := fu f.ker (by omega) _ h
    omega

def Edge (a b : M →ₗ[F] (I → F)) (u : V) (p : Finset I) : Prop :=
  (∀ v : V, v ≠ 0 → 4 ≤ finrank F (((readAt p).comp a).comp (imageRuling v)).range) ∧
  finrank F (((readAt p).comp b).comp (ruling u)).range ≤ 2

theorem all_four (e : Exact a b c) (w : width Z = 4)
    (fit : Fits c Z p) :
    ∀ v : V, v ≠ 0 → 4 ≤ finrank F (((readAt p).comp a).comp (imageRuling v)).range := by
    intro v nv
    let l := ((readAt p).comp a).comp (imageRuling v)
    have ker : l.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro t ht
      by_contra nt
      have van (x) (hx : x ∈ Z) : mv x v = 0 := by
        have d := miss_row (u:=v) (x:=transpose4 x) e.cycle.cycle.reverse nt (by
          intro i hi
          apply fit _ hx
          intro m
          have eq := congrFun ht ⟨i,m⟩
          apply hi
          change (((a.comp transpose4).comp (ruling v)) t) i = 0
          rw [flip_row]
          exact eq)
        ext j
        simpa [mv,rowAction,transpose4,mul_comm] using congrFun d j
      have := Twenty.narrow nv van
      omega
    have d := l.finrank_range_add_finrank_ker
    rw [ker,finrank_bot,vdim,add_zero] at d
    exact d.ge

theorem at_edge (e : Exact a b c) (w : width Z = 4)
    (fit : Fits c Z p) {P : Submodule F V} (dp : finrank F P = 2)
    (zero : ∀ y : P, ∀ i ∈ p, b (ruling u y.val) i = 0) : Edge a b u p := by
  constructor
  · exact all_four e w fit
  · let r := ((readAt p).comp b).comp (ruling u)
    have sub : P ≤ r.ker := by
      intro y hy
      apply LinearMap.mem_ker.mpr
      exact funext fun i => zero ⟨y,hy⟩ _ i.property
    have d := r.finrank_range_add_finrank_ker
    have l : finrank F P ≤ finrank F r.ker := Submodule.finrank_mono sub
    rw [vdim] at d
    change finrank F r.range ≤ 2
    omega
end

-- ThinFour
/-! A width-four space of dimension four with image in a plane
and cost at most seventeen contains a ruling plane. -/
section
variable {Z : Space} {I : Type} [Fintype I] {a b : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)}

def images (Z : Space) := (orth (rev Z)).dualAnnihilator.comap dot

theorem images_dim (Z : Space) : finrank F (images Z) ≤ height Z := by
  let P := (orth (rev Z)).dualAnnihilator
  let f := (dot.comp (images Z).subtype).codRestrict P (fun v => v.property)
  have inj : Function.Injective f := fun _ _ e =>
    Subtype.ext (dot_inj (congrArg (fun x : P => x.val) e))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  have a := Subspace.finrank_add_finrank_dualAnnihilator_eq (orth (rev Z))
  have b := dims (rev Z)
  change finrank F (orth (rev Z)) + finrank F P = finrank F V at a
  rw [vdim] at a
  change finrank F (images Z) ≤ finrank F P at d
  unfold height
  omega

theorem projection (Z : Space) :
    ∃ p : V →ₗ[F] V, p.range ≤ images Z ∧ ∀ f ∈ (evaluate Z).range, p.comp f = f := by
  let T := images Z
  obtain ⟨r,e⟩ := T.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr T.injective_subtype)
  refine ⟨T.subtype.comp r,?_,?_⟩
  · rintro _ ⟨v,rfl⟩; exact (r v).property
  rintro _ ⟨v,rfl⟩
  apply LinearMap.ext
  intro x
  let y : T := ⟨_,annihilates x.property v⟩
  exact congrArg Subtype.val (DFunLike.congr_fun e y)

theorem zero_column (E : Submodule F (Z →ₗ[F] V)) (g : I → (V →ₗ[F] Z →ₗ[F] V))
    (cov : Covers E g) (cap : Fintype.card I ≤ 17) (d : finrank F E = 4)
    (small : ∀ i, ∃ y : V, y ≠ 0 ∧ g i y = 0) :
    ∃ y : V, y ≠ 0 ∧ Submodule.span F (Set.range fun i => g i y) ≤ E := by
  have low : finrank F (checks E g) ≤ 1 := by
    have e := span_budget E g cov
    rw [vdim,d] at e
    unfold checks
    omega
  let q := fun i => mark V E (g i)
  suffices h : ∃ y : V, y ≠ 0 ∧ ∀ i, q i y = 0 by
    obtain ⟨y,ny,z⟩ := h
    refine ⟨y,ny,Submodule.span_le.mpr ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (mark_zero _ _ _).mp (z i)
  by_cases nz : ∃ i, q i ≠ 0
  · obtain ⟨i,ni⟩ := nz
    have le : Submodule.span F {q i} ≤ checks E g := Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨i,rfl⟩))
    have eq := Submodule.eq_of_le_of_finrank_le le (by rw [finrank_span_singleton ni]; exact low)
    obtain ⟨y,ny,zy⟩ := small i
    refine ⟨y,ny,fun j => ?_⟩
    have m : q j ∈ checks E g := Submodule.subset_span ⟨j,rfl⟩
    rw [← eq] at m
    rcases on_line m with z|z
    · rw [z]; rfl
    rw [z]
    exact (mark_zero _ _ _).mpr (by rw [zy]; exact E.zero_mem)
  push Not at nz
  obtain ⟨y,ny⟩ := exists_ne (0 : V)
  exact ⟨y,ny,fun i => by rw [nz i]; rfl⟩
theorem contains_plane (rep : Formula Z h a b) (cap : Fintype.card I ≤ 17)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z ≤ 2) :
    ¬ NoRuling Z := by
  intro free
  obtain ⟨p,rp,fix⟩ := projection Z
  let E := (evaluate Z).range
  let T := post V (post Z p)
  let g := fun i => T (generator h b i)
  have cov : Covers E g := by
    intro f
    have eq : T (E.subtype.comp f) = E.subtype.comp f :=
      LinearMap.ext fun y => fix _ (f y).property
    rw [← eq]
    have le : Submodule.span F (Set.range (generator h b)) ≤
        (Submodule.span F (Set.range g)).comap T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨i,rfl⟩
    exact le (covers_trace rep f)
  have small (i) : ∃ y : V, y ≠ 0 ∧ g i y = 0 := by
    let D : V →ₗ[F] V :=
      { toFun := fun y k => b (ruling (unit k) y) i
        map_add' := by intros; ext; simp
        map_smul' := by intros; ext; simp }
    have le : (p.comp D).range ≤ images Z :=
      le_trans (LinearMap.range_comp_le_range _ _) rp
    have top := (Submodule.finrank_mono le).trans ((images_dim Z).trans ht)
    have sizes := (p.comp D).finrank_range_add_finrank_ker
    rw [vdim] at sizes
    have : Nontrivial (p.comp D).ker := finrank_pos_iff.mp
      (show 0 < finrank F (p.comp D).ker by omega)
    obtain ⟨y,ny⟩ := exists_ne (0 : (p.comp D).ker)
    refine ⟨y.val,fun z => ny (Subtype.ext z),?_⟩
    apply LinearMap.ext
    intro x
    change p (h x i • D y.val) = 0
    rw [map_smul,show p (D y.val) = 0 from y.property,smul_zero]
  obtain ⟨y,ny,le⟩ := zero_column E g cov cap w small
  have simple (i) : ∃ l : Z →ₗ[F] F, ∀ x, l x = 0 → g i y x = 0 := by
    obtain ⟨l,hl⟩ := simple_gen h b i
    refine ⟨l,fun x hx => ?_⟩
    change p (generator h b i y x) = 0
    rw [hl _ _ hx,map_zero]
  obtain ⟨J,inst,c,q,grid,sp⟩ := grid_exists (separate_eval Z) (scalar_span E g cov ny)
    ((Submodule.finrank_mono le).trans (show finrank F E ≤ finrank F Z from (w.trans d.symm).le))
    simple
  let v := fun j => q j (c j)
  have live (j) : v j ∈ images Z := by
    have m : q j ∈ Submodule.span F (Set.range q) := Submodule.subset_span ⟨j,rfl⟩
    rw [sp] at m
    obtain ⟨t,e⟩ := le m
    rw [show v j = mv (c j).val t from DFunLike.congr_fun e.symm (c j)]
    exact annihilates (c j).property t
  let f : J → images Z := fun j => ⟨_, live j⟩
  have inj : Function.Injective f :=
    fun _ _ he => grid.distinct free.apart (congrArg Subtype.val he)
  obtain ⟨inst,card⟩ := binary_size (images Z)
  have bound := (images_dim Z).trans ht
  have cc : Fintype.card J = 4 := (finrank_eq_card_basis c).symm.trans d
  have eq : Fintype.card J = Fintype.card (images Z) := by
    refine le_antisymm (Fintype.card_le_of_injective f inj) ?_
    rw [card,cc]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) bound
  obtain ⟨j,e⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2 0
  exact grid.live j (congrArg Subtype.val e)
end

-- ImageLine
/-! The rectangle surviving beyond an image line. -/
section
variable {Z K : Space} {I : Type} [Fintype I] {a b : M →ₗ[F] (I → F)}
    {h : Z →ₗ[F] (I → F)}

/-- Restriction of the full matrix pairing to any two vector subspaces. -/
def pairBlock (R Y : Submodule F V) : M →ₗ[F] (Y →ₗ[F] R →ₗ[F] F) :=
  let lift : M →ₗ[F] (Y →ₗ[F] V) :=
    { toFun := fun x => ((evaluate (⊤ : Space)).flip ⟨x,Submodule.mem_top⟩).domRestrict Y
      map_add' := by intros; ext; simp [evaluate,mv,add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [evaluate,mv,mul_assoc,Finset.mul_sum] }
  (post Y (pairOn R)).comp lift

theorem pair_surj (R Y : Submodule F V) : Function.Surjective (pairBlock R Y) := by
  have sur : Function.Surjective (pairOn R) := by
    have onto : Function.Surjective dot := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_linearMap_self])).mp dot_inj
    intro l
    obtain ⟨k,hk⟩ := l.exists_extend
    obtain ⟨u,rfl⟩ := onto k
    exact ⟨u,hk⟩
  intro z
  obtain ⟨f,ef⟩ := Module.projective_lifting_property (pairOn R) z sur
  obtain ⟨g,eg⟩ := f.exists_extend
  let x : M := fun i j => g (unit j) i
  have e : (evaluate (⊤ : Space)).flip ⟨x,Submodule.mem_top⟩ = g := by
    apply on_units
    intro j
    exact entry x j
  refine ⟨x,?_⟩
  change (pairOn R).comp (((evaluate (⊤ : Space)).flip ⟨x,Submodule.mem_top⟩).comp Y.subtype) = z
  rwa [e,eg]

theorem rectangle_misses (rep : Formula Z h a b) {s : Finset I} {u : V}
    (R : Submodule F V) (realized : ∀ r : R, ∃ z : Z, rowAction u z.val = r.val)
    (Y : Submodule F V) (dead : ∀ y : Y, ∀ i ∈ s, b (ruling u y.val) i = 0) :
    finrank F Y * finrank F R + s.card ≤ Fintype.card I := by
  classical
  let f := (readAt sᶜ).comp a
  have sub : f.ker ≤ (pairBlock R Y).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro r
    obtain ⟨z,hz⟩ := realized r
    change ∑ i, mv x y.val i * r.val i = 0
    rw [← hz,← trace_ruling,rep]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ s
    · rw [dead y _ hi,mul_zero]
    have zf : a x i = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨i,Finset.mem_compl.mpr hi⟩
    rw [zf,mul_zero,zero_mul]
  have k := Submodule.finrank_mono sub
  have m := LinearMap.finrank_range_add_finrank_ker (K:=F) (V:=M) (V₂:=Y →ₗ[F] R →ₗ[F] F) (pairBlock R Y)
  have d := f.finrank_range_add_finrank_ker
  have c := Submodule.finrank_le f.range
  rw [LinearMap.range_eq_top.mpr (pair_surj R Y),finrank_top,finrank_linearMap,
    finrank_linearMap_self] at m
  rw [finrank_pi,Fintype.card_coe,Finset.card_compl] at c
  have := Finset.card_le_univ s
  omega

def LinesHold (h : Z →ₗ[F] (I → F)) :=
  ∀ L : Space, L ≤ Z → height L ≤ 1 → 2 ≤ finrank F L →
    ∀ s : Finset I, (∀ z : Z, z.val ∈ L → onSet s (h z)) →
    Fintype.card I ≤ s.card + 5 ∧ (3 ≤ finrank F L → Fintype.card I ≤ s.card)

theorem large_line (rep : Formula Z h a b) (cap : Fintype.card I ≤ 17)
    (w : width Z = 4) (ht : height Z = 2) (hold : LinesHold h)
    (le : K ≤ Z) (one : height K ≤ 1) (d : 3 ≤ finrank F K) : False := by
  let k := h.comp (Submodule.inclusion le)
  let s := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have sup : IsSupport k s := fun i => by simp [s]
  have big := (hold K le one (by omega) s (hits le rfl sup)).2 d
  have price := support_cost rep le sup (flat K)
  omega

theorem image_gap (rep : Formula Z h a b) (cap : Fintype.card I ≤ 17)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z = 2)
    (hold : LinesHold h) (le : K ≤ Z) (one : height K = 1)
    (dk : 2 ≤ finrank F K) : False := by
  obtain ⟨u,hu,nu⟩ : ∃ u ∈ orth (rev K), u ∉ orth (rev Z) := by
    by_contra! no
    have l : orth (rev K) ≤ orth (rev Z) := fun u h => no u h
    have f := Submodule.finrank_mono l
    have e := dims (rev K)
    have g := dims (rev Z)
    unfold height at *
    omega
  let R := (evaluate (rev Z) u).range
  have high : 2 ≤ finrank F R := by
    by_contra! small
    have dk' := slice_rank (rev Z) u
    rw [dim_rev] at dk'
    change finrank F R + _ = _ at dk'
    have lt := slice_width nu
    apply large_line rep cap w ht hold (K:=rev (slice (rev Z) u))
    · simpa only [rev_rev] using rev_mono (slice_le (rev Z) u)
    · unfold height at *
      rw [rev_rev]
      omega
    · rw [dim_rev]; omega
  have re (r : R) : ∃ z : Z, rowAction u z.val = r.val := by
    obtain ⟨x,e⟩ := r.property
    refine ⟨turn Z x,?_⟩
    rw [← e]
    ext j
    change ∑ k, u k * x.val j k = ∑ k, x.val j k * u k
    simp only [mul_comm]
  let k := h.comp (Submodule.inclusion le)
  let s := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have sup : IsSupport k s := fun i => by simp [s]
  have big := (hold K le one.le dk s (hits le rfl sup)).1
  have price := local_pays rep le sup (flat K)
  let f := (readAt s).comp (b.comp (ruling u))
  have sub : f.range ≤ ((readAt s).comp (gap K b)).range := by
    rintro _ ⟨v,rfl⟩
    let q := fun j => v j • (⟨u,hu⟩ : orth (rev K))
    have eq : ruling u v = transpose4 (pack (rev K) q) := by ext; rfl
    exact ⟨q,by change _ = readAt s (b (ruling u v)); rw [eq]; rfl⟩
  have rk := Submodule.finrank_mono sub
  have eq := f.finrank_range_add_finrank_ker
  rw [vdim] at eq
  have yy : 3 ≤ finrank F f.ker := by omega
  have dead (y : f.ker) (i) (hi : i ∈ s) : b (ruling u y.val) i = 0 :=
    congrFun (LinearMap.mem_ker.mp y.property) ⟨i,hi⟩
  have use := rectangle_misses rep R re f.ker dead
  have six := (Nat.add_le_add (Nat.mul_le_mul yy high) (le_refl s.card)).trans use
  omega

theorem no_seventeen (rep : Formula Z h a b) (cap : Fintype.card I ≤ 17)
    (d : finrank F Z = 4) (w : width Z = 4) (ht : height Z = 2)
    (hold : LinesHold h) : False := by
  apply contains_plane rep cap d w ht.le
  intro K le pl
  have op := ruling_dims pl
  have bound := cut le (n:=20) op.2
  obtain ⟨v,P,nv,dp,e|e⟩ := pl
  · have wk := (ruling_size nv dp e).1
    have := bound (by omega) I _ _ _ rep
    omega
  have rt : rev K = ((ruling v).domRestrict P).range := by
    rw [e]
    ext x
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨x,by ext; exact mul_comm _ _⟩
    rintro ⟨x,rfl⟩
    exact ⟨_,⟨x,rfl⟩,by ext; exact mul_comm _ _⟩
  have hk : height K = 1 := (ruling_size nv dp rt).1
  have inj : Function.Injective ((ruling v).domRestrict P) := by
    obtain ⟨j,nj⟩ : ∃ j, v j ≠ 0 := by
      by_contra! no; exact nv (funext no)
    intro x y hx
    ext i
    exact mul_right_cancel₀ nj (congrFun (congrFun hx i) j)
  apply image_gap rep cap d w ht hold le hk
  rw [← dim_rev K,rt,LinearMap.finrank_range_of_inj inj,dp]
end

-- ShortBlocks
/-! Control of blocks and rulings on complementary supports. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

structure Inputs (a : M →ₗ[F] (I → F)) : Prop where
  ruling : Start18 a
  four : BlockFour a

theorem Inputs.flip (h : Inputs a) : Inputs (a.comp transpose4) := by
  refine ⟨?_,?_⟩
  · intro v hv
    rw [flip_row,flip_col]
    exact ⟨(h.ruling v hv).2,(h.ruling v hv).1⟩
  · intro L s fit cs dim
    have ft : Fits a (rev L) s := by
      rintro _ ⟨x,hx,rfl⟩
      exact fit _ hx
    have k := h.four (rev L) s ft cs (by rw [dim_rev]; exact dim)
    unfold height at *
    rw [rev_rev] at k
    exact k.symm

def Small (a : M →ₗ[F] (I → F)) (s : Finset I) :=
  ∀ H : Space, Fits a H s → finrank F H ≤ 2

theorem Small.flip (h : Small a s) : Small (a.comp transpose4) s := by
  intro L fit
  rw [← dim_rev]
  apply h
  rintro _ ⟨x,hx,rfl⟩
  exact fit _ hx

theorem fits_flip (fit : Fits a H s) : Fits (a.comp transpose4) (rev H) s := by
  rintro _ ⟨x,hx,rfl⟩
  exact fit _ hx

theorem row_rep (K : Space) (w : width K ≤ 1) (d : 0 < finrank F K) :
    ∃ v : V, v ≠ 0 ∧ ∃ P : Submodule F V,
      finrank F P = finrank F K ∧ ∀ x : P, ruling v x.val ∈ K := by
  obtain ⟨y,hy⟩ := active (H:=K) (by omega)
  have hn : ¬ ∀ z ∈ K, mv z y = 0 := mt mem_orth.mpr hy
  push Not at hn
  obtain ⟨z,hz,nz⟩ := hn
  obtain ⟨i,hi⟩ : ∃ i, mv z y i ≠ 0 := by
    by_contra! bad
    exact nz (funext bad)
  let l : V →ₗ[F] F := (LinearMap.proj i).comp ((evaluate K).flip ⟨z,hz⟩)
  have ly : l y = 1 := (binary_scalar _).resolve_left hi
  have nl : l ≠ 0 := fun e => hi (DFunLike.congr_fun e y)
  have sub : orth K ≤ l.ker :=
    fun _ hx => LinearMap.mem_ker.mpr (congrFun (mem_orth.mp hx z hz) i)
  have dl : finrank F l.ker + 1 = 4 := (Dual.finrank_ker_add_one_of_ne_zero nl).trans vdim
  have dk := dims K
  have eq := Submodule.eq_of_le_of_finrank_le sub ((Nat.le_of_succ_le_succ dl.le).trans (show 3 ≤ finrank F (orth K) by omega))
  let v : V := fun j => l (unit j)
  have fac (x : K) : ruling v (evaluate K y x) = x.val := by
    apply factor_row l y ly
    intro t ht
    have m : t ∈ orth K := by rw [eq]; exact LinearMap.mem_ker.mpr ht
    exact mem_orth.mp m x x.property
  have inj : Function.Injective (evaluate K y) := by
    intro a b he
    exact Subtype.ext ((fac a).symm.trans ((congrArg (ruling v) he).trans (fac b)))
  have nv : v ≠ 0 := by
    intro e
    have zz : z = 0 := by
      change (⟨z,hz⟩ : K).val = 0
      rw [← fac ⟨z,hz⟩,e]
      ext j k
      simp [ruling]
    exact hi (by simp [zz,mv])
  refine ⟨v,nv,(evaluate K y).range,LinearMap.finrank_range_of_inj inj,?_⟩
  rintro ⟨_,x,rfl⟩
  exact (fac x).symm ▸ x.property

variable [Fintype I]
theorem row_limits (p : Start18 a) (fit : Fits a H s) (w : width H ≤ 1) :
    (finrank F H = 2 → 18 ≤ s.card) ∧ (finrank F H = 3 → 23 ≤ s.card) ∧
    (finrank F H = 4 → 25 ≤ s.card) := by
  by_cases pos : 0 < finrank F H
  · obtain ⟨v,nv,P,d,inc⟩ := row_rep H w pos
    have lo := (p v nv).1.1
    have tr : Lower (a.comp (ruling v)) 3 23 :=
      (p v nv).1.2
    have fu : Lower (a.comp (ruling v)) 4 25 :=
      next_lower tr (by intro m he hh; change m ≤ 15*(m-23) at hh; omega)
    have l (x : P) : onSet s ((a.comp (ruling v)) x.val) := fit _ (inc x)
    exact ⟨fun e => lo P (d.trans e) s l,fun e => tr P (d.trans e) s l,
      fun e => fu P (d.trans e) s l⟩
  omega

theorem line_limits (pa : Inputs a) (fit : Fits a H s) (ht : height H ≤ 1) :
    (finrank F H = 2 → 18 ≤ s.card) ∧ (finrank F H = 3 → 23 ≤ s.card) ∧
    (finrank F H = 4 → 25 ≤ s.card) := by
  have := row_limits pa.flip.ruling (fits_flip fit) ht
  rwa [dim_rev] at this

theorem on_short (pa : Inputs a) (fit : Fits a H s) (ht : height H ≤ 1)
    (cs : s.card ≤ 19) : finrank F H ≤ 2 := by
  by_contra! big
  obtain ⟨K,le,eq⟩ := take_dim H (show 3 ≤ finrank F H by omega)
  have sub : Fits a K s := fun x hx => fit x (le hx)
  have := (line_limits pa sub ((height_mono le).trans ht)).2.1 eq
  omega

omit [Fintype I] in
theorem drop_label {n : ℕ} (fit : Fits a H s) (dim : n+1 ≤ finrank F H) (pos : 0 < s.card) :
    ∃ K : Space, K ≤ H ∧ n ≤ finrank F K ∧ ∃ t : Finset I, Fits a K t ∧ t.card + 1 = s.card := by
  classical
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  let r := (LinearMap.proj i).comp (a.domRestrict H)
  refine ⟨r.ker.map H.subtype,H.map_subtype_le r.ker,?_,s.erase i,?_,?_⟩
  · rw [Submodule.finrank_map_subtype_eq]
    exact Nat.le_of_succ_le_succ (dim.trans (scalar_cut r))
  · rintro _ ⟨x,hx,rfl⟩ j ne
    by_cases eq : j = i
    · subst j; exact LinearMap.mem_ker.mp hx
    exact fit _ x.property _ (fun m => ne (Finset.mem_erase.mpr ⟨eq,m⟩))
  · rw [Finset.card_erase_of_mem hi]; omega

omit [Fintype I] in
theorem before_edge (pa : Inputs a) (fit : Fits a H p) (sz : p.card ≤ 23)
    (dim : 5 ≤ finrank F H) : 3 ≤ width H ∧ 3 ≤ height H := by
  by_cases small : p.card ≤ 22
  · exact pa.four H p fit small (by omega)
  obtain ⟨K,le,dk,t,ft,eq⟩ := drop_label (n:=4) fit dim (by omega)
  have q := pa.four K t ft (by omega) dk
  exact ⟨q.1.trans (width_mono le),q.2.trans (height_mono le)⟩

theorem disjoint_small (e : Exact a b c) (pa : Inputs a) (cs : s.card ≤ 19)
    (fit : Fits c Z p) (disj : ∀ i ∈ s, i ∉ p) (w : 3 ≤ width Z) : Small a s := by
  intro H m
  apply on_short pa m _ cs
  apply le_trans (height_le (P:=orth Z) ?_) (show finrank F (orth Z) ≤ 1 by
    have := dims Z; omega)
  intro x hx y
  apply mem_orth.mpr
  intro z hz
  ext i
  have eq : trABC x (ruling (unit i) y) z = 0 := by
    rw [e]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : j ∈ s
    · rw [fit _ hz j (disj j h),mul_zero]
    rw [m _ hx j h,zero_mul,zero_mul]
  rw [trace_ruling] at eq
  have r (k) : rowAction (unit i) z k = z i k := by
    change ∑ j, unit i j * z j k = _
    simp [unit]
  simp_rw [r] at eq
  simpa only [mv,Pi.zero_apply,mul_comm] using eq

omit [Fintype I] in
theorem thirteen (d : finrank F H = 4) (w : width H = 2) (ht : height H = 2) :
    Cost H 13 := by
  classical
  intro J inst h f g rep
  have nz := flat H J h f g rep
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  let r := (LinearMap.proj i).comp h
  let K := r.ker.map H.subtype
  have le : K ≤ H := H.map_subtype_le r.ker
  have dk : 3 ≤ finrank F K := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    exact Nat.le_of_succ_le_succ (d.ge.trans (scalar_cut r))
  have wk := width_mono le
  have b := (rectangle K).trans (Nat.mul_le_mul_left _ ((height_mono le).trans ht.le))
  let t := Finset.univ.filter fun j => ∃ z : K, h (Submodule.inclusion le z) j ≠ 0
  have sup : IsSupport (h.comp (Submodule.inclusion le)) t := fun j => by simp [t]
  have miss : i ∉ t := by
    intro bad
    obtain ⟨⟨_,x,hx,rfl⟩,ne⟩ := (sup i).mp bad
    exact ne (LinearMap.mem_ker.mp hx)
  have l : t.card < Fintype.card J :=
    Finset.card_lt_univ_of_notMem miss
  have k : Formula K (h.comp (Submodule.inclusion le)) f g := fun z => rep (Submodule.inclusion le z)
  have q := surplus K (by omega) t _ _ _ (short_identity k sup)
  rw [Fintype.card_coe] at q
  omega
end

-- EdgeBlock
/-! Every four-space in a neighbour spans at least three rows and three
columns, including when the neighbour has all 23 positions. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {u : V}
    {Z K H : Space} {p s : Finset I}

variable [Fintype I]

theorem pay_block (pa : Inputs a) (cs : s.card ≤ 19) (cover : ∀ i, i ∉ p → i ∈ s)
    :
    let r := (readAt p).comp (a.comp (pack H))
    (width H = 3 → 2 ≤ finrank F r.range) ∧
    (width H = 2 → 5 ≤ finrank F r.range) ∧
    (width H = 2 → Small a s → 6 ≤ finrank F r.range) := by
  let r := (readAt p).comp (a.comp (pack H))
  let L := r.ker.map (pack H)
  have inj : Function.Injective (pack H) := by
    intro x y e
    exact funext fun j => Subtype.ext (funext fun i => congrFun (congrFun e i) j)
  have dim : finrank F L = finrank F r.ker := by
    unfold L
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj (fun _ _ e => Subtype.ext (inj e))
  have fit : Fits a L s := by
    rintro _ ⟨x,hx,rfl⟩ i hi
    have m : i ∈ p := of_not_not fun n => hi (cover i n)
    exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,m⟩
  have ht : height L ≤ finrank F (orth H) := by
    apply height_le
    rintro _ ⟨x,hx,rfl⟩ y
    have mem := Submodule.sum_mem (orth H) (t:=Finset.univ)
      (f:=fun j => y j • (x j).val) (fun j _ => (orth H).smul_mem _ (x j).property)
    have e : mv (pack H x) y = ∑ j, y j • (x j).val := by
      ext i
      simp [mv,pack,Finset.sum_apply,mul_comm]
    rwa [e]
  have eq := r.finrank_range_add_finrank_ker
  simp only [finrank_pi_fintype,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at eq
  have total := dims H
  refine ⟨fun d => ?_,fun d => ?_,fun d sh => ?_⟩ <;> change _ ≤ finrank F r.range
  · have := on_short pa fit (by omega) cs
    omega
  · have u : finrank F L ≤ 3 := by
      by_contra! bad
      have := (pa.four L s fit (by omega) bad).2
      omega
    omega
  · have := sh L fit
    omega

theorem lines_retained (pc : Inputs c) (hp : IsSupport (c.domRestrict H) p)
    (cp : p.card ≤ 23) (t : Finset p) : LinesHold (surviving c H p t) := by
  intro L le ht dim s hs
  obtain ⟨q,fq,sz⟩ := lost_positions hp le s hs
  have low : 18 ≤ q.card := by
    obtain ⟨K,lk,dk⟩ := take_dim L dim
    have fk : Fits c K q := fun x hx => fq x (lk hx)
    exact (line_limits pc fk ((height_mono lk).trans ht)).1 dk
  rw [Fintype.card_coe]
  refine ⟨by omega,fun big => ?_⟩
  obtain ⟨K,lk,dk⟩ := take_dim L big
  have fk : Fits c K q := fun x hx => fq x (lk hx)
  have := (line_limits pc fk ((height_mono lk).trans ht)).2.1 dk
  omega

theorem no_low_image (e : Exact a b c) (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card ≤ 19) (cp : p.card ≤ 23) (cover : ∀ i, i ∉ p → i ∈ s)
    (sh : Small b s) (fit : Fits c H p) (d : finrank F H = 4) (ht : height H ≤ 2) : False := by
  classical
  obtain ⟨q,hq,qp⟩ := trim fit
  have eq : q = p := Finset.eq_of_subset_of_card_le qp (by
    by_contra! less
    have hf : Fits c H q := fun x hx => on_actual hq ⟨x,hx⟩
    have := (pc.four H q hf (by omega) d.ge).2
    omega)
  subst q
  have full : height H = 2 := by
    by_contra ne
    have := (line_limits pc fit (by omega)).2.2 d
    omega
  have bound : 2 ≤ width H := by
    by_contra! ne
    have := (row_limits pc.ruling fit (by omega)).2.2 d
    omega
  let h := (readAt p).comp (c.domRestrict H)
  let f := (readAt p).comp a
  let g := (readAt p).comp b
  let l := (readAt p).comp (a.comp (pack H))
  let r := (readAt p).comp (gap H b)
  have rep (z : H) (x y : M) : tri (h z) (f x) (g y) = trABC x y z.val :=
    (restricted_identity e H p hq z x y).symm
  have zero (z : H) (x : Fin 4 → orth H) (y : M) : tri (h z) (l x) (g y) = 0 :=
    (rep z _ _).trans (vanish H z x y)
  have other (z : H) (x : M) (y : Fin 4 → orth (rev H)) : tri (h z) (f x) (r y) = 0 := by
    change tri (h z) (f x) (g (transpose4 (pack (rev H) y))) = 0
    rw [rep,trace_reverse,trace_cycle]
    exact vanish (rev H) ((turn H).symm z) y (transpose4 x)
  obtain ⟨t,f',g',size,del⟩ := two_sided_elimination h f g l r
    (fun i => (hq i).mp i.property) zero other
    (fun z x y => zero z x (transpose4 (pack (rev H) y)))
  have form : Formula H (surviving c H p t) ((readAt t).comp f') ((readAt t).comp g') := by
    intro z x y
    rw [← rep,del]
    exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => h z i * f' x i * g' y i)
  have rr : 6 ≤ finrank F r.range :=
    (pay_block (H:=rev H) pb.flip cs cover).2.2 full sh.flip
  rw [Fintype.card_coe] at size
  have ct : Fintype.card t = t.card := Fintype.card_coe _
  have too : ∀ n, Cost H n → n ≤ t.card := fun n fee => (fee t _ _ _ form).trans ct.le
  by_cases w : width H = 2
  · have ll : 5 ≤ finrank F l.range := (pay_block (H:=H) pa cs cover).2.1 w
    have := too 13 (thirteen d w full)
    omega
  by_cases j : width H = 3
  · have ll : 2 ≤ finrank F l.range := (pay_block (H:=H) pa cs cover).1 j
    have := too 16 (width_three d.ge j.ge)
    omega
  have := dims H
  exact no_seventeen form (by omega) d (by omega) full (lines_retained pc hq cp t)

theorem high_width (e : Exact a b c) (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card ≤ 19) (cp : p.card ≤ 23) (cover : ∀ i, i ∉ p → i ∈ s)
    (sh : Small a s) (fit : Fits c H p) (d : 4 ≤ finrank F H) : 3 ≤ width H := by
  by_contra! low
  obtain ⟨K,le,dk⟩ := take_dim H d
  have sub : Fits c K p := fun x hx => fit x (le hx)
  have ht : height (rev K) ≤ 2 := by
    unfold height
    rw [rev_rev]
    exact (width_mono le).trans (by omega)
  exact no_low_image e.reverse.cycle pb.flip pa.flip pc.flip cs cp cover sh.flip
    (fits_flip sub) ((dim_rev K).trans dk) ht

theorem high_image (e : Exact a b c) (pa : Inputs a) (pb : Inputs b) (pc : Inputs c)
    (cs : s.card ≤ 19) (cp : p.card ≤ 23) (cover : ∀ i, i ∉ p → i ∈ s)
    (sh : Small b s) (fit : Fits c H p) (d : 4 ≤ finrank F H) : 3 ≤ height H := by
  by_contra! low
  obtain ⟨K,le,dk⟩ := take_dim H d
  have sub : Fits c K p := fun x hx => fit x (le hx)
  exact no_low_image e pa pb pc cs cp cover sh sub dk ((height_mono le).trans (by omega))
end

end Audit43.Binary.Nineteen
end
