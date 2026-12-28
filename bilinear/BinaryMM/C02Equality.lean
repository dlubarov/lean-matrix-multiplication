import BinaryMM.C01Foundations

/-!
# 2. Equality in the width bound
-/

set_option autoImplicit false

-- Classify
/-! Classification of every individual generator, including those in
a redundant list. The column domain may have dimension one to four. -/
noncomputable section
namespace Audit43.Binary.Expansion
open Module

variable {X Y V I J : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [Fintype I]
    {E : Submodule F (X →ₗ[F] V)} {g : I → (Y →ₗ[F] X →ₗ[F] V)}

omit [FiniteDimensional F V] [FiniteDimensional F X] in
theorem image_line {a : X →ₗ[F] V} {l : X →ₗ[F] F} (h : ∀ t, l t = 0 → a t = 0)
    {x : X} (nz : a x ≠ 0) (t : X) : a t ∈ Submodule.span F {a x} :=
  Submodule.mem_span_singleton.mpr ⟨l t,(at_active h nz t).symm⟩

omit [Fintype I] in
/-- The dual tests have pairwise distinct nonzero image directions. -/
theorem distinct_images {a : I → (X →ₗ[F] V)} (s : Short E a)
    (f : J → I) (inj : Function.Injective (a ∘ f)) (b : Basis J F X)
    (at_b : ∀ j, ∀ r ∈ Submodule.span F (Set.range a),
      r (b j) ∈ Submodule.span F {a (f j) (b j)}) :
    (∀ j, a (f j) (b j) ≠ 0) ∧ Function.Injective (fun j => a (f j) (b j)) := by
  have ne (j) : a (f j) (b j) ≠ 0 := by
    intro e
    apply b.ne_zero j
    apply s.separates
    intro t m
    simpa [e] using at_b j _ (s.covers m)
  refine ⟨ne,?_⟩
  intro j k e
  change a (f j) (b j) = a (f k) (b k) at e
  have nj := ne j
  have nk := ne k
  obtain ⟨l,hl⟩ := s.labels (f j)
  obtain ⟨r,hr⟩ := s.labels (f k)
  apply inj
  apply sub_eq_zero.mp
  have n (i) : a (f i) ≠ 0 := fun h => ne i (DFunLike.congr_fun h _)
  apply no_line s.expands (s.diff (n j) (n k)) (v:=a (f k) (b k))
  intro x
  exact Submodule.sub_mem _ (e ▸ image_line hl nj x) (image_line hr nk x)

/-- All generators respect a single system of image lines. -/
theorem diagonal (ex : Expands E) (sep : Separates E)
    (wide : 3 ≤ finrank F E) (big : finrank F E < finrank F X)
    (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (lo : 1 ≤ finrank F Y) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J F X) (v : J → V),
      (∀ j, v j ≠ 0) ∧ Function.Injective v ∧
      (∀ j, ∀ e ∈ E, e (b j) ∈ Submodule.span F {v j}) ∧
      ∀ i y j, g i y (b j) ∈ Submodule.span F {v j} := by
  classical
  obtain ⟨y,_,s⟩ := short_exists ex sep wide big cov sim lo hi lim
  let a := fun i => g i y
  obtain ⟨J,f,inj,sp,li⟩ := exists_linearIndependent' F a
  let : Fintype J := Fintype.ofInjective f inj
  obtain ⟨b,hb⟩ := s.dual_tests f sp li
  obtain ⟨nz,distinct⟩ := distinct_images s f li.injective b hb
  let v := fun j => a (f j) (b j)
  have line (j) : ∀ e ∈ E, e (b j) ∈ Submodule.span F {v j} :=
    fun _ m => hb j _ (s.covers m)
  refine ⟨J,inferInstance,b,v,nz,distinct,line,?_⟩
  intro i z j
  exact preserves_lines ex sep wide big cov sim hi lim _ _ (line j) _
    (Submodule.subset_span ⟨i,rfl⟩) z

omit [FiniteDimensional F X] [FiniteDimensional F V] [FiniteDimensional F Y] in
/-- A single label on a diagonal family can use only one basis test. -/
theorem one_test {r : Y →ₗ[F] X →ₗ[F] V} (simple : Simple r)
    (b : Basis J F X) {v : J → V} (inj : Function.Injective v)
    (line : ∀ y j, r y (b j) ∈ Submodule.span F {v j}) (nz : r ≠ 0) :
    ∃ j, (∀ y k, k ≠ j → r y (b k) = 0) ∧ ∃ z, r z (b j) ≠ 0 := by
  obtain ⟨z,j,n⟩ : ∃ z j, r z (b j) ≠ 0 := by
    by_contra! no
    exact nz (LinearMap.ext fun t => b.ext (no t))
  refine ⟨j,?_,z,n⟩
  obtain ⟨l,h⟩ := simple
  intro y k hk
  apply h y
  rcases binary_scalar (l (b k)) with e|e
  · exact e
  have eq : r z (b k) = r z (b j) := by rw [at_active (h z) n (b k),e,one_smul]
  have nk : r z (b k) ≠ 0 := eq.symm ▸ n
  exact False.elim (hk (inj (((on_line (line z k)).resolve_left nk).symm.trans
    (eq.trans ((on_line (line z j)).resolve_left n)))))

omit [FiniteDimensional F X] [FiniteDimensional F V] [FiniteDimensional F Y] in
theorem rank_one_output {r : Y →ₗ[F] X →ₗ[F] V} (simple : Simple r)
    (b : Basis J F X) {v : J → V} (inj : Function.Injective v)
    (line : ∀ y j, r y (b j) ∈ Submodule.span F {v j}) :
    finrank F r.range ≤ 1 := by
  by_cases nz : r = 0
  · rw [nz,LinearMap.range_zero,finrank_bot]; omega
  obtain ⟨j,miss,z,n⟩ := one_test simple b inj line nz
  have live : r z ≠ 0 := fun e => n (DFunLike.congr_fun e _)
  have sub : r.range ≤ Submodule.span F {r z} := by
    rintro _ ⟨y,rfl⟩
    have e := (on_line (line z j)).resolve_left n
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (line y j)
    refine Submodule.mem_span_singleton.mpr ⟨c,b.ext ?_⟩
    intro k
    rw [LinearMap.smul_apply]
    by_cases eq : k = j
    · rw [eq,e,hc]
    rw [miss z k eq,miss y k eq,smul_zero]
  exact (Submodule.finrank_mono sub).trans (finrank_span_singleton live).le

theorem classify (ex : Expands E) (sep : Separates E)
    (wide : 3 ≤ finrank F E) (big : finrank F E < finrank F X)
    (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (lo : 1 ≤ finrank F Y) (hi : finrank F Y ≤ 4)
    (lim : finrank F (checks E g) ≤ finrank F Y) (i : I) :
    finrank F (g i).range ≤ 1 := by
  obtain ⟨_,_,b,_,_,inj,_,line⟩ := diagonal ex sep wide big cov sim lo hi lim
  exact rank_one_output (sim i) b inj (line i)

end Audit43.Binary.Expansion
end

-- Cases
/-! Reduction to the square configuration, with no premise on
the rank of a square. The labels are the restrictions of the original
C evaluations to the retained positions. -/
noncomputable section
namespace Audit43.Binary.Twenty
open Module Costing

variable {I : Type} {Z : Space}

def Plane20 (r : M →ₗ[F] (I → F)) : Prop :=
  ∀ v : V, v ≠ 0 → Lower (r.comp (ruling v)) 2 20 ∧ Lower (r.comp (imageRuling v)) 2 20

def RulingPlane (K : Space) : Prop :=
  ∃ (v : V) (P : Submodule F V), v ≠ 0 ∧ finrank F P = 2 ∧
    (K = ((ruling v).domRestrict P).range ∨ K = ((imageRuling v).domRestrict P).range)

def Uses (h : Z →ₗ[F] (I → F)) (K : Space) (d : ℕ) : Prop :=
  ∀ s : Finset I, (∀ z : Z, z.val ∈ K → onSet s (h z)) → d ≤ s.card

def PlaneBound (h : Z →ₗ[F] (I → F)) (d : ℕ) : Prop :=
  ∀ K : Space, K ≤ Z → RulingPlane K → Uses h K d

def NoBlock (Z : Space) : Prop :=
  ∀ L : Space, L ≤ Z → 4 ≤ finrank F L → 3 ≤ width L ∧ 3 ≤ height L

variable {c : M →ₗ[F] (I → F)} {p : Finset I} {t : Finset p}

def surviving (c : M →ₗ[F] (I → F)) (Z : Space) (p : Finset I) (t : Finset p) :=
  (readAt t).comp ((readAt p).comp (c.domRestrict Z))

theorem lost_positions (hp : IsSupport (c.domRestrict Z) p)
    {K : Space} (le : K ≤ Z) (s : Finset t)
    (onS : ∀ z : Z, z.val ∈ K → onSet s (surviving c Z p t z)) :
    ∃ r : Finset I, Fits c K r ∧ r.card + t.card ≤ s.card + p.card := by
  classical
  let r := (tᶜ ∪ s.image Subtype.val).image (fun i : p => i.val)
  refine ⟨r,?_,?_⟩
  · intro x hx i hi
    let z : Z := ⟨x,le hx⟩
    by_cases m : i ∈ p
    · let j : p := ⟨i,m⟩
      have jt : j ∈ t := by
        by_contra bad
        exact hi (Finset.mem_image.mpr ⟨j,Finset.mem_union_left _ (Finset.mem_compl.mpr bad),rfl⟩)
      exact onS z hx ⟨j,jt⟩ (fun h => hi (Finset.mem_image.mpr
        ⟨j,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨j,jt⟩,h,rfl⟩),rfl⟩))
    exact on_actual hp z i m
  have hi : r.card ≤ (tᶜ ∪ s.image Subtype.val).card := Finset.card_image_le
  have hu := Finset.card_union_le tᶜ (s.image Subtype.val)
  have ht := Finset.card_le_univ t
  have hs : (s.image Subtype.val).card ≤ s.card := Finset.card_image_le
  rw [Finset.card_compl,Fintype.card_coe] at hu
  rw [Fintype.card_coe] at ht
  omega

theorem keep_planes (pc : Plane20 c) (hp : IsSupport (c.domRestrict Z) p)
    {d : ℕ} (size : p.card + d ≤ t.card + 20) : PlaneBound (surviving c Z p t) d := by
  intro K le k s supp
  obtain ⟨r,fit,lim⟩ := lost_positions hp le s supp
  obtain ⟨v,P,nv,dim,e|e⟩ := k
  · have b := (pc v nv).1 P dim r (fun z => fit _ (e.symm ▸
      (LinearMap.mem_range_self ((ruling v).domRestrict P) z)))
    omega
  · have b := (pc v nv).2 P dim r (fun z => fit _ (e.symm ▸
      (LinearMap.mem_range_self ((imageRuling v).domRestrict P) z)))
    omega

variable [Fintype I] {a b : M →ₗ[F] (I → F)} {u : V}

structure Base (Z : Space) : Prop where
  dim : 5 ≤ finrank F Z
  ht : height Z = 3
  four : NoBlock Z

/-- The three-by-three alternative. -/
def SquareCase : Prop :=
  ∃ (J : Type) (_ : Fintype J) (Z : Space) (h : Z →ₗ[F] (J → F))
    (a b : M →ₗ[F] (J → F)), Base Z ∧ width Z = 3 ∧ Fintype.card J ≤ 18 ∧
      Formula Z h a b ∧ PlaneBound h 13

theorem to_square (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (pa : Plane20 a) (pb : Plane20 b) (pc : Plane20 c) (hu : u ≠ 0)
    (base : Base Z) (sub : Z ≤ (rowAction u).ker) (w : width Z = 3)
    (hp : IsSupport (c.domRestrict Z) p) (cp : p.card ≤ 22) : SquareCase := by
  have d := dims Z
  have pos : Nontrivial (orth Z) := Module.finrank_pos_iff.mp (show 0 < finrank F (orth Z) by omega)
  obtain ⟨v,nv⟩ := exists_ne (0 : orth Z)
  have nz : v.val ≠ 0 := fun h => nv (Subtype.ext h)
  let h := (readAt p).comp (c.domRestrict Z)
  let f := (readAt p).comp a
  let g := (readAt p).comp b
  let l := f.comp (imageRuling v.val)
  let r := g.comp (ruling u)
  have rep (z : Z) (x y : M) : tri (h z) (f x) (g y) = trABC x y z.val :=
    (restricted_identity e Z p hp z x y).symm
  have zero (z : Z) (x : V) (y : M) : tri (h z) (l x) (g y) = 0 :=
    (rep z _ _).trans (common_kills v.val x y z.val (mem_orth.mp v.property _ z.property))
  obtain ⟨t,f',g',size,del⟩ := two_sided_elimination h f g l r
    (fun i => (hp i).mp i.property) zero
    (fun z x y => (rep z _ _).trans (kills x u y ⟨z.val,sub z.property⟩))
    (fun z x y => zero z x (ruling u y))
  rw [Fintype.card_coe] at size
  have bd : t.card ≤ 18 := by
    by_cases sm : p.card ≤ 18
    · omega
    have a1 : 2 ≤ finrank F l.range := pivots (pa v.val nz).2 n p (by omega)
    have b1 : 2 ≤ finrank F r.range := pivots (pb u hu).1 n p (by omega)
    omega
  have formula : Formula Z (surviving c Z p t) ((readAt t).comp f') ((readAt t).comp g') := by
    intro z x y
    rw [← rep,del]
    exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => h z i * f' x i * g' y i)
  have dz := base.dim
  have pay := surplus Z (by omega) t _ _ _ formula
  rw [Fintype.card_coe] at pay
  exact ⟨t,inferInstance,Z,_,_,_,base,w,by rw [Fintype.card_coe]; exact bd,formula,
    keep_planes pc hp (by omega)⟩

end Audit43.Binary.Twenty
end

-- Descent
/-! Transfer from a minimum-width subspace back
to the given (possibly wider) formula. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module Expansion

variable {I : Type} [Fintype I] {Z K : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)}

theorem separate_eval (Z : Space) : Separates (evaluate Z).range := by
  intro x hx
  apply Subtype.ext
  ext i j
  have z : mv x.val (unit j) = 0 := hx _ ⟨unit j,rfl⟩
  rw [entry] at z
  exact congrFun z i

theorem limited (rep : Formula Z h a b) (cap : Fintype.card I ≤ 4 * width Z + 4) :
    finrank F (checks (evaluate Z).range (generator h b)) ≤ 4 := by
  have d := span_budget _ _ (covers_trace rep)
  rw [vdim] at d
  unfold width at cap
  unfold checks
  omega

def descend (le : K ≤ Z) :
    ((Z →ₗ[F] V) ⧸ (evaluate Z).range) →ₗ[F] ((K →ₗ[F] V) ⧸ (evaluate K).range) :=
  let r : (Z →ₗ[F] V) →ₗ[F] (K →ₗ[F] V) :=
    { toFun := fun x => x.comp (Submodule.inclusion le)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  (evaluate Z).range.liftQ ((evaluate K).range.mkQ.comp r) (by
    rintro _ ⟨v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change (evaluate K).range.mkQ (evaluate K v) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨v,rfl⟩)

omit [Fintype I] in
theorem checks_onto (le : K ≤ Z) (h : Z →ₗ[F] (I → F)) (b : M →ₗ[F] (I → F)) :
    (checks (evaluate Z).range (generator h b)).map (post V (descend le)) =
      checks (evaluate K).range (generator (h.comp (Submodule.inclusion le)) b) := by
  unfold checks
  rw [Submodule.map_span,← Set.range_comp]
  rfl

/-- A space with no rank-one evaluations needs all four check
dimensions once each generator has rank at most one. -/
theorem all_four (rep : Formula Z h a b) (ex : Expands (evaluate Z).range)
    (wide : 1 ≤ width Z) (rank : ∀ i, finrank F (generator h b i).range ≤ 1) :
    4 ≤ finrank F (checks (evaluate Z).range (generator h b)) := by
  let E := (evaluate Z).range
  let g := generator h b
  let q := fun i => mark V E (g i)
  have sm : ∀ f ∈ Set.range q, finrank F f.range ≤ 1 := by
    rintro _ ⟨i,rfl⟩
    change finrank F (E.mkQ.comp (g i)).range ≤ 1
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (rank i)
  obtain ⟨P,hp,van⟩ := common_kernel (Set.range q) sm
  have d : finrank F P = 0 := by
    by_contra ne
    have pos := Module.finrank_pos_iff.mp (show 0 < finrank F P by omega)
    obtain ⟨y,ny⟩ := exists_ne (0 : P)
    have nz : y.val ≠ 0 := fun e => ny (Subtype.ext e)
    have sub : Submodule.span F (Set.range fun i => g i y.val) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact seen ex (simple_gen h b i) y.val (van _ (Submodule.subset_span ⟨i,rfl⟩) y)
    have eq : E = ⊥ := le_bot_iff.mp ((scalar_span E g (covers_trace rep) nz).trans sub)
    change 1 ≤ finrank F E at wide
    rw [eq,finrank_bot] at wide
    omega
  rw [vdim,d,zero_add] at hp
  exact hp

theorem onto_equal {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] (r : X →ₗ[F] Y)
    (small : finrank F X ≤ 4) (big : 4 ≤ finrank F r.range) :
    finrank F X = 4 ∧ Function.Injective r := by
  have d := r.finrank_range_add_finrank_ker
  have z : finrank F r.ker = 0 := by omega
  exact ⟨by omega,LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp z)⟩

theorem on_span {X Y : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y] (r : X →ₗ[F] Y)
    (W : Submodule F X) (small : finrank F W ≤ 4) (big : 4 ≤ finrank F (W.map r)) :
    finrank F W = 4 ∧ Set.InjOn r W := by
  rw [← LinearMap.range_domRestrict] at big
  obtain ⟨dr,inj⟩ := onto_equal (r.domRestrict W) small big
  exact ⟨dr,fun x hx y hy e => congrArg Subtype.val (inj (a₁:=⟨x,hx⟩) (a₂:=⟨y,hy⟩) e)⟩

/-- Even when many entries coincide on K, restriction induces an
isomorphism of the four-dimensional check spaces. All generators
meeting K have rank at most one already on Z. -/
theorem lift_small (rep : Formula Z h a b) (cap : Fintype.card I ≤ 4 * width Z + 4)
    (le : K ≤ Z) (m : MinimalWidth K) (wide : 1 ≤ width K)
    (small : ∀ i, finrank F (generator (h.comp (Submodule.inclusion le)) b i).range ≤ 1) :
    let W := checks (evaluate Z).range (generator h b)
    finrank F W = 4 ∧
    Set.InjOn (post V (descend le)) W ∧
    (∀ i, (∃ x : K, h (Submodule.inclusion le x) i ≠ 0) →
      finrank F (generator h b i).range ≤ 1) ∧
    ∀ i, finrank F (mark V (evaluate Z).range (generator h b i)).range ≤ 1 := by
  let k := h.comp (Submodule.inclusion le)
  let W := checks (evaluate Z).range (generator h b)
  let L := checks (evaluate K).range (generator k b)
  let r := post V (descend le)
  have eq : W.map r = L := checks_onto le h b
  have d : finrank F W ≤ 4 := limited rep cap
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  have ex := expansion_of_minimal m.1 m.2
  have lo : 4 ≤ finrank F L := all_four rk ex wide small
  have high : 4 ≤ finrank F (W.map r) := by rw [eq]; exact lo
  obtain ⟨dr,inj⟩ := on_span r W d high
  have kept (i) (hit : ∃ x : K, h (Submodule.inclusion le x) i ≠ 0) :
      finrank F (generator h b i).range ≤ 1 := by
    obtain ⟨x,nx⟩ := hit
    have sub : (generator k b i).ker ≤ (generator h b i).ker := by
      intro y hy
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro z
      ext j
      have a0 : h (Submodule.inclusion le x) i * b (ruling (unit j) y) i = 0 :=
        congrFun (DFunLike.congr_fun (LinearMap.mem_ker.mp hy) x) j
      change h z i * b (ruling (unit j) y) i = 0
      rw [(mul_eq_zero.mp a0).resolve_left nx,mul_zero]
    have t := Submodule.finrank_mono sub
    have u := (generator h b i).finrank_range_add_finrank_ker
    have v := (generator k b i).finrank_range_add_finrank_ker
    have e : finrank F (generator k b i).range ≤ 1 := small i
    omega
  refine ⟨dr,inj,kept,?_⟩
  intro i
  by_cases hit : ∃ x : K, h (Submodule.inclusion le x) i ≠ 0
  · change finrank F ((evaluate Z).range.mkQ.comp (generator h b i)).range ≤ 1
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans (kept i hit)
  push Not at hit
  have zero : generator k b i = 0 := by
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro x
    ext j
    change h (Submodule.inclusion le x) i * b (ruling (unit j) y) i = 0
    rw [hit,zero_mul]
  let q := mark V (evaluate Z).range (generator h b i)
  have mq : q ∈ W := Submodule.subset_span ⟨i,rfl⟩
  have killed : r q = 0 := by
    change mark V (evaluate K).range (generator k b i) = 0
    rw [zero,map_zero]
  have z : mark V (evaluate Z).range (generator h b i) = 0 :=
    inj mq W.zero_mem (killed.trans (map_zero r).symm)
  rw [z,LinearMap.range_zero,finrank_bot]
  omega

theorem lifted_checks (rep : Formula Z h a b) (cap : Fintype.card I ≤ 4 * width Z + 4)
    (le : K ≤ Z) (m : MinimalWidth K) (wide : 3 ≤ width K) :
    let W := checks (evaluate Z).range (generator h b)
    finrank F W = 4 ∧
    Set.InjOn (post V (descend le)) W ∧
    (∀ i, (∃ x : K, h (Submodule.inclusion le x) i ≠ 0) →
      finrank F (generator h b i).range ≤ 1) ∧
    ∀ i, finrank F (mark V (evaluate Z).range (generator h b i)).range ≤ 1 := by
  let k := h.comp (Submodule.inclusion le)
  let W := checks (evaluate Z).range (generator h b)
  let L := checks (evaluate K).range (generator k b)
  let r := post V (descend le)
  have eq : W.map r = L := checks_onto le h b
  have d : finrank F W ≤ 4 := limited rep cap
  have kd : finrank F L ≤ 4 := by rw [← eq]; exact (Submodule.finrank_map_le _ _).trans d
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  have ex := expansion_of_minimal m.1 m.2
  have small : ∀ i, finrank F (generator k b i).range ≤ 1 :=
    classify ex (separate_eval K) wide m.1 (covers_trace rk) (simple_gen k b)
      (by rw [vdim]; decide) vdim.le (by rw [vdim]; exact kd)
  exact lift_small rep cap le m (by omega) small

end Audit43.Binary.Costing
end

noncomputable section
namespace Audit43.Binary.Expansion
open Module

-- Lift
/-! A short column from independent rank-one checks. -/
section
variable {X V Y I : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

theorem small_column (E : Submodule F (X →ₗ[F] V)) (g : I → (Y →ₗ[F] X →ₗ[F] V))
    (lo : 1 ≤ finrank F Y) (lim : finrank F (checks E g) ≤ finrank F Y)
    (low : ∀ i, finrank F (mark Y E (g i)).range ≤ 1) :
    ∃ y : Y, y ≠ 0 ∧
      finrank F (Submodule.span F (Set.range fun i => g i y)) ≤ finrank F E + 1 := by
  generalize bound : finrank F Y = n at *
  induction n using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    by_cases little : finrank F (checks E g) ≤ 1
    · have : Nontrivial Y := Module.finrank_pos_iff.mp (show 0 < finrank F Y by omega)
      obtain ⟨y,hy⟩ := exists_ne (0 : Y)
      exact ⟨y,hy,at_column E g little y⟩
    obtain ⟨j,nj⟩ : ∃ i, mark Y E (g i) ≠ 0 := by
      by_contra! no
      have eq : checks E g ≤ ⊥ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact no i
      rw [le_bot_iff.mp eq,finrank_bot] at little
      omega
    let q := mark Y E (g j)
    let G := fun i => (g i).domRestrict q.ker
    have loss : finrank F (checks E G) < finrank F (checks E g) :=
      lose_check (fun i => mark Y E (g i)) q (Submodule.subset_span ⟨j,rfl⟩) nj
    have pos : finrank F q.range ≠ 0 :=
      fun z => nj (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z))
    have small (i) : finrank F (mark q.ker E (G i)).range ≤ 1 := by
      have le : (mark q.ker E (G i)).range ≤ (mark Y E (g i)).range := by
        rintro _ ⟨y,rfl⟩
        exact ⟨y.val,rfl⟩
      exact (Submodule.finrank_mono le).trans (low i)
    have d : finrank F q.range ≤ 1 := low j
    have eq := q.finrank_range_add_finrank_ker
    obtain ⟨y,hy,short⟩ := ih (finrank F q.ker) (by omega) G small rfl (by omega) (by omega)
    exact ⟨y.val,fun e => hy (Subtype.ext e),short⟩
end

-- ScalarTests
/-! Scalar columns with just enough values to separate the tests. -/
section
variable {X V I J : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup V] [Module F V] {E : Submodule F (X →ₗ[F] V)}
    {a : I → (X →ₗ[F] V)}

def Thin (E : Submodule F (X →ₗ[F] V)) (x : X) (v : V) : Prop :=
  ∀ e ∈ E, e x ∈ Submodule.span F {v}

/-- Distinct rank-one tests have distinct image and row directions. -/
structure Apart (E : Submodule F (X →ₗ[F] V)) : Prop where
  images : ∀ {x z v}, x ≠ 0 → z ≠ 0 → Thin E x v → Thin E z v → x = z
  rows : ∀ {x z v w}, x ≠ 0 → z ≠ 0 → x ≠ z → Thin E x v → Thin E z w →
    ∃ e ∈ E, e x ≠ 0 ∧ e z = 0

theorem coordinate_tests (sep : Separates E) (cov : E ≤ Submodule.span F (Set.range a))
    (lim : finrank F (Submodule.span F (Set.range a)) ≤ finrank F X)
    (simple : ∀ i, ∃ l : X →ₗ[F] F, ∀ z, l z = 0 → a i z = 0) {J : Type} [Fintype J] (f : J → I)
    (sp : Submodule.span F (Set.range (a ∘ f)) = Submodule.span F (Set.range a))
    (li : LinearIndependent F (a ∘ f)) :
    ∃ b : Basis J F X, ∀ j k, k ≠ j → a (f k) (b j) = 0 := by
  classical
  choose l hl using simple
  let m : X →ₗ[F] (J → F) := LinearMap.pi (l ∘ f)
  have inj : Function.Injective m := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let ev : (X →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ x
    have sub : Submodule.span F (Set.range a) ≤ ev.ker := by
      rw [← sp]
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact LinearMap.mem_ker.mpr (hl (f j) x (congrFun hx j))
    exact sep x (fun e he => LinearMap.mem_ker.mp (sub (cov he)))
  rw [← sp,finrank_span_eq_card li] at lim
  have bd := LinearMap.finrank_le_finrank_of_injective inj
  have dim : finrank F X = finrank F (J → F) := by rw [finrank_pi] at bd ⊢; omega
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
  let b := Basis.ofEquivFun (LinearEquiv.ofBijective m ⟨inj,sur⟩)
  refine ⟨b,?_⟩
  intro j k ne
  have r := b.equivFun_self j k
  unfold b at r
  rw [Basis.equivFun_ofEquivFun,ite_eq_right (Ne.symm ne)] at r
  exact hl _ _ r

/-- A simple generating basis, with separate coordinates on its tests. -/
structure Grid (E : Submodule F (X →ₗ[F] V)) (b : Basis J F X)
    (d : J → (X →ₗ[F] V)) : Prop where
  cov : E ≤ Submodule.span F (Set.range d)
  off : ∀ j k, k ≠ j → d k (b j) = 0
  live : ∀ j, d j (b j) ≠ 0
  simple : ∀ i z, d i z = 0 ∨ d i z = d i (b i)

namespace Grid
variable {b : Basis J F X} {d : J → (X →ₗ[F] V)} (G : Grid E b d)
include G

omit [FiniteDimensional F X] in
theorem thin (i : J) : Thin E (b i) (d i (b i)) := by
  let ev : (X →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ (b i)
  have le : Submodule.span F (Set.range d) ≤ (Submodule.span F {d i (b i)}).comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change d j (b i) ∈ Submodule.span F {d i (b i)}
    by_cases h : j = i
    · subst j; exact Submodule.subset_span (Set.mem_singleton _)
    rw [G.off _ _ h]
    exact Submodule.zero_mem _
  exact fun _ m => le (G.cov m)

omit [FiniteDimensional F X] in
theorem distinct (ap : Apart E) : Function.Injective (fun i => d i (b i)) := by
  intro i j e
  change d i (b i) = d j (b j) at e
  exact b.injective (ap.images (b.ne_zero i) (b.ne_zero j) (G.thin i) (e.symm ▸ G.thin j))

end Grid

theorem grid_exists [Fintype I] (sep : Separates E) (cov : E ≤ Submodule.span F (Set.range a))
    (lim : finrank F (Submodule.span F (Set.range a)) ≤ finrank F X)
    (simple : ∀ i, ∃ l : X →ₗ[F] F, ∀ z, l z = 0 → a i z = 0) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J F X) (d : J → (X →ₗ[F] V)), Grid E b d ∧
      Submodule.span F (Set.range d) = Submodule.span F (Set.range a) := by
  classical
  obtain ⟨J,f,inj,sp,li⟩ := exists_linearIndependent' F a
  let : Fintype J := Fintype.ofInjective f inj
  obtain ⟨b,hb⟩ := coordinate_tests sep cov lim simple f sp li
  have live (j) : a (f j) (b j) ≠ 0 := by
    intro z
    apply li.ne_zero j
    apply b.ext
    intro k
    by_cases e : j = k
    · subst k; exact z
    exact hb k j e
  refine ⟨J,inferInstance,b,a ∘ f,⟨by rw [sp]; exact cov,hb,live,?_⟩,sp⟩
  intro i z
  obtain ⟨l,hl⟩ := simple (f i)
  exact on_line (image_line hl (live i) z)
end

-- AffineLine
/-! A rank-one test sees only its own line on every short column.
Two exceptional entries would force a common row. -/
section
variable {X V I J : Type} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {E : Submodule F (X →ₗ[F] V)}
    {a : I → (X →ₗ[F] V)}

namespace Grid
variable {b : Basis J F X} {d : J → (X →ₗ[F] V)} (G : Grid E b d)
include G

omit [FiniteDimensional F X] [FiniteDimensional F V] in
theorem third (ap : Apart E) (i j : J) (ne : i ≠ j) (hi : d i ∉ E) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ d k ∉ E := by
  by_contra! no
  obtain ⟨e,he,ei,ej⟩ := ap.rows (b.ne_zero i) (b.ne_zero j) (fun h => ne (b.injective h))
    (G.thin i) (G.thin j)
  obtain ⟨l,hl⟩ := Projective.exists_dual_eq_one F (G.live i)
  obtain ⟨r,hr⟩ := Projective.exists_dual_eq_one F (G.live j)
  let f : (X →ₗ[F] V) →ₗ[F] (X →ₗ[F] V) := LinearMap.id -
    (l.comp (LinearMap.applyₗ (b i))).smulRight (d i) -
    (r.comp (LinearMap.applyₗ (b j))).smulRight (d j)
  have sub : Submodule.span F (Set.range d) ≤ E.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change d k - l (d k (b i)) • d i - r (d k (b j)) • d j ∈ E
    by_cases a : k = i
    · subst k; simp [hl,G.off j i ne]
    by_cases c : k = j
    · subst k; simp [hr,G.off i j ne.symm]
    simpa [G.off i k a,G.off j k c] using no k a c
  have me : e - l (e (b i)) • d i - r (e (b j)) • d j ∈ E := sub (G.cov he)
  have val := (on_line (G.thin i e he)).resolve_left ei
  rw [val,hl,one_smul,ej,map_zero,zero_smul,sub_zero] at me
  exact hi (by simpa using E.sub_mem he me)

/-- With at most one extra dimension, all the simple values outside E
give the same coset at x. If the coset misses zero then there are at
most two such values, contradicting row separation. -/
theorem protects [Fintype J] (ap : Apart E) (big : 2 ≤ finrank F X)
    (lim : finrank F (Submodule.span F (Set.range d)) ≤ finrank F E + 1)
    (x : X) (v : V) (line : Thin E x v) :
    Thin (Submodule.span F (Set.range d)) x v := by
  let L := Submodule.span F {v}
  let ev : (X →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ x
  suffices le : Submodule.span F (Set.range d) ≤ L.comap ev from fun _ m => le m
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  change d i x ∈ L
  by_contra bad
  have ni : d i ∉ E := fun m => bad (line _ m)
  have card : 1 < Fintype.card J := by rw [← finrank_eq_card_basis b]; exact big
  obtain ⟨u,nu⟩ := Fintype.exists_ne_of_one_lt_card card i
  obtain ⟨j,nj,_,mj⟩ := G.third ap i u nu.symm ni
  obtain ⟨k,nk,nkj,mk⟩ := G.third ap i j nj.symm ni
  have vals (t : J) (mt : d t ∉ E) :
      d t x = d t (b t) ∧ (d t x - d i x = 0 ∨ d t x - d i x = v) := by
    have dm := outside_coset G.cov lim (Submodule.subset_span ⟨t,rfl⟩)
      (Submodule.subset_span ⟨i,rfl⟩) mt ni
    have m : d t x - d i x ∈ L := line _ dm
    have nz : d t x ≠ 0 := by
      intro z
      exact bad (by simpa [z] using L.neg_mem m)
    exact ⟨(G.simple t x).resolve_left nz,on_line m⟩
  have neq (s t : J) (ms : d s ∉ E) (mt : d t ∉ E) (ne : s ≠ t) : d s x ≠ d t x :=
    fun e => ne (G.distinct ap (((vals s ms).1.symm.trans e).trans (vals t mt).1))
  have jv := (vals j mj).2.resolve_left (sub_ne_zero.mpr (neq j i mj ni nj))
  have kv := (vals k mk).2.resolve_left (sub_ne_zero.mpr (neq k i mk ni nk))
  exact neq k j mk mj nkj (sub_left_inj.mp (kv.trans jv.symm))
end Grid

variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
  {g : I → (Y →ₗ[F] X →ₗ[F] V)} [Fintype I]

omit [FiniteDimensional F V] [FiniteDimensional F Y] in
theorem scalar_dimension (sep : Separates E) (cov : Covers E g)
    (sim : ∀ i, Simple (g i)) {y : Y} (hy : y ≠ 0)
    (lim : finrank F (Submodule.span F (Set.range fun i => g i y)) ≤ finrank F X) :
    finrank F (Submodule.span F (Set.range fun i => g i y)) = finrank F X := by
  classical
  let d := fun i => g i y
  obtain ⟨J,f,inj,sp,li⟩ := exists_linearIndependent' F d
  let : Fintype J := Fintype.ofInjective f inj
  obtain ⟨b,_⟩ := coordinate_tests sep (scalar_span _ g cov hy) lim
    (fun i => by obtain ⟨l,h⟩ := sim i; exact ⟨l,h y⟩) f sp li
  change finrank F (Submodule.span F (Set.range d)) = _
  rw [← sp,finrank_span_eq_card li,finrank_eq_card_basis b]

omit [FiniteDimensional F Y] in
theorem detected (sep : Separates E) (cov : Covers E g)
    (sim : ∀ i, Simple (g i)) (big : finrank F E < finrank F X)
    {y : Y} (hy : y ≠ 0) : ∃ i, mark Y E (g i) y ≠ 0 := by
  by_contra! no
  have sub : Submodule.span F (Set.range fun i => g i y) ≤ E := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (mark_zero _ _ _).mp (no i)
  have d := Submodule.finrank_mono sub
  exact big.not_ge ((scalar_dimension sep cov sim hy (d.trans big.le)).symm.le.trans d)

omit [FiniteDimensional F X] [FiniteDimensional F V] [Fintype I] in
theorem find_kernel {D R : Type} [AddCommGroup D] [Module F D] [FiniteDimensional F D]
    [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    (q : I → (Y →ₗ[F] D)) (low : ∀ i, finrank F (q i).range ≤ 1)
    (detect : ∀ y : Y, y ≠ 0 → ∃ i, q i y ≠ 0) (n : 1 < finrank F Y)
    (p : Y →ₗ[F] R) (bad : p ≠ 0) :
    ∃ i, q i ≠ 0 ∧ p.domRestrict (q i).ker ≠ 0 := by
  by_contra! no
  have pos : 0 < finrank F p.range := Nat.pos_of_ne_zero fun z =>
    bad (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z))
  have dp := p.finrank_range_add_finrank_ker
  have eq (i) (hi : q i ≠ 0) : (q i).ker = p.ker := by
    have le : (q i).ker ≤ p.ker := fun y hy => LinearMap.mem_ker.mpr
      (DFunLike.congr_fun (no i hi) (⟨y,hy⟩ : (q i).ker))
    have r := (q i).finrank_range_add_finrank_ker
    have lim := low i
    exact Submodule.eq_of_le_of_finrank_le le (by omega)
  have : Nontrivial Y := Module.finrank_pos_iff.mp (by omega : 0 < finrank F Y)
  obtain ⟨z,nz⟩ := exists_ne (0 : Y)
  obtain ⟨i,hi⟩ := detect z nz
  have d := (q i).finrank_range_add_finrank_ker
  have e := eq i (fun h => hi (DFunLike.congr_fun h z))
  rw [e] at d
  have lim := low i
  have : Nontrivial p.ker := Module.finrank_pos_iff.mp (by omega : 0 < finrank F p.ker)
  obtain ⟨y,ny⟩ := exists_ne (0 : p.ker)
  obtain ⟨j,hj⟩ := detect y.val (fun h => ny (Subtype.ext h))
  apply hj
  apply LinearMap.mem_ker.mp
  rw [eq j (fun h => hj (DFunLike.congr_fun h y.val))]
  exact y.property

/-- There is a short column outside any prescribed proper kernel. -/
theorem active_column {R : Type} [AddCommGroup R] [Module F R] [FiniteDimensional F R]
    (sep : Separates E) (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (big : finrank F E < finrank F X) (lim : finrank F (checks E g) ≤ finrank F Y)
    (low : ∀ i, finrank F (mark Y E (g i)).range ≤ 1)
    (p : Y →ₗ[F] R) (bad : p ≠ 0) :
    ∃ y : Y, p y ≠ 0 ∧
      finrank F (Submodule.span F (Set.range fun i => g i y)) ≤ finrank F E + 1 := by
  classical
  generalize bound : finrank F Y = n at *
  induction n using Nat.strong_induction_on generalizing Y with
  | ind n ih =>
    by_cases little : finrank F (checks E g) ≤ 1
    · obtain ⟨y,hy⟩ : ∃ y, p y ≠ 0 := by
        by_contra! no
        exact bad (LinearMap.ext no)
      exact ⟨y,hy,at_column E g little y⟩
    obtain ⟨j,ne,hit⟩ := find_kernel (fun i => mark Y E (g i)) low
      (fun _ h => detected sep cov sim big h) (by omega) p bad
    let q := mark Y E (g j)
    let G := fun i => (g i).domRestrict q.ker
    have loss : finrank F (checks E G) < finrank F (checks E g) :=
      lose_check (fun i => mark Y E (g i)) q (Submodule.subset_span ⟨j,rfl⟩) ne
    have red : Covers E G := by
      have r : Covers E (fun i : (Finset.univ : Finset I) => (g i.val).domRestrict q.ker) :=
        restrict_cover E g cov q.ker _ (by simp)
      intro l
      exact (Submodule.span_mono (show Set.range (fun i : (Finset.univ : Finset I) =>
        (g i.val).domRestrict q.ker) ⊆ Set.range G from by
          rintro _ ⟨i,rfl⟩; exact ⟨i.val,rfl⟩)) (r l)
    have simple (i) : Simple (G i) := by
      obtain ⟨l,h⟩ := sim i
      exact ⟨l,fun y => h y.val⟩
    have small (i) : finrank F (mark q.ker E (G i)).range ≤ 1 := by
      have le : (mark q.ker E (G i)).range ≤ (mark Y E (g i)).range := by
        rintro _ ⟨y,rfl⟩
        exact ⟨y.val,rfl⟩
      exact (Submodule.finrank_mono le).trans (low i)
    have pos : finrank F q.range ≠ 0 :=
      fun z => ne (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp z))
    have d : finrank F q.range ≤ 1 := low j
    have eq := q.finrank_range_add_finrank_ker
    obtain ⟨y,hy,short⟩ := ih (finrank F q.ker) (by omega) (g:=G)
      red simple small (p.domRestrict q.ker) hit rfl (by omega)
    exact ⟨y.val,hy,short⟩

theorem common_lines (sep : Separates E) (ap : Apart E) (cov : Covers E g)
    (sim : ∀ i, Simple (g i)) (two : 2 ≤ finrank F X) (big : finrank F E < finrank F X)
    (lim : finrank F (checks E g) ≤ finrank F Y)
    (low : ∀ i, finrank F (mark Y E (g i)).range ≤ 1)
    {x : X} {v : V} (line : Thin E x v) (i : I) (y : Y) : g i y x ∈ Submodule.span F {v} := by
  let L := Submodule.span F {v}
  let p := L.mkQ.comp ((LinearMap.applyₗ x).comp (g i))
  by_contra bad
  have nz : p ≠ 0 := by
    intro z
    apply bad
    change g i y x ∈ L
    rw [← Submodule.ker_mkQ L]
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun z y)
  obtain ⟨u,hu,short⟩ := active_column sep cov sim big lim low p nz
  have nu : u ≠ 0 := by rintro rfl; exact hu (map_zero p)
  obtain ⟨J,inst,b,d,G,sp⟩ := grid_exists sep (scalar_span E g cov nu) (short.trans big)
    (fun j => by obtain ⟨l,h⟩ := sim j; exact ⟨l,h u⟩)
  rw [← sp] at short
  have m := G.protects ap two short x v line
  rw [sp] at m
  apply hu
  have mem : g i u x ∈ L := m _ (Submodule.subset_span ⟨i,rfl⟩)
  rw [← Submodule.ker_mkQ L] at mem
  exact LinearMap.mem_ker.mp mem
end

-- TestCost
/-! A test needs four positions. Equality controls every active output. -/
section
variable {X Y V I J : Type} [AddCommGroup X] [Module F X]
    [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {E : Submodule F (X →ₗ[F] V)} {g : I → (Y →ₗ[F] X →ₗ[F] V)}

/-- Keep any list of positions containing all those active at x. -/
theorem test_cost [Nontrivial Y] (sep : Separates E) (cov : Covers E g) {x : X} (nx : x ≠ 0)
    (s : Finset I) (off : ∀ i, i ∉ s → ∀ y, g i y x = 0) :
    finrank F Y ≤ s.card ∧ (s.card ≤ finrank F Y →
      ∃ v, v ≠ 0 ∧ Thin E x v ∧ ∀ i y, g i y x ∈ Submodule.span F {v}) := by
  classical
  obtain ⟨e,he,ne⟩ : ∃ e ∈ E, e x ≠ 0 := by
    by_contra! no
    exact nx (sep x no)
  let ev : (Y →ₗ[F] X →ₗ[F] V) →ₗ[F] (Y →ₗ[F] V) := post Y (LinearMap.applyₗ x)
  let D := Submodule.span F (Set.range fun i : s => ev (g i.val))
  have sub : Submodule.span F (Set.range g) ≤ D.comap ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change ev (g i) ∈ D
    by_cases hi : i ∈ s
    · exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    rw [show ev (g i) = 0 from LinearMap.ext (off i hi)]
    exact D.zero_mem
  let l : (Y →ₗ[F] F) →ₗ[F] (Y →ₗ[F] V) :=
    { toFun := fun a => a.smulRight (e x)
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [mul_smul] }
  have inj : Function.Injective l := by
    intro a b eq
    apply LinearMap.ext
    intro y
    exact smul_left_injective F ne (DFunLike.congr_fun eq y)
  have low : l.range ≤ D := by
    rintro _ ⟨a,rfl⟩
    exact sub (cov (a.smulRight (⟨e,he⟩ : E)))
  have d : finrank F l.range = finrank F Y := by
    rw [LinearMap.finrank_range_of_inj inj,finrank_linearMap_self]
  have u : finrank F D ≤ s.card := (finrank_range_le_card _).trans_eq (Fintype.card_coe s)
  refine ⟨d.symm.le.trans ((Submodule.finrank_mono low).trans u),?_⟩
  intro tight
  have eq := Submodule.eq_of_le_of_finrank_le low (u.trans (tight.trans_eq d.symm))
  have line (i y) : g i y x ∈ Submodule.span F {e x} := by
    have m : ev (g i) ∈ D := sub (Submodule.subset_span ⟨i,rfl⟩)
    rw [← eq] at m
    obtain ⟨a,ha⟩ := m
    exact Submodule.mem_span_singleton.mpr ⟨a y,DFunLike.congr_fun ha y⟩
  refine ⟨e x,ne,?_,line⟩
  obtain ⟨y,ny⟩ := exists_ne (0 : Y)
  let a : (X →ₗ[F] V) →ₗ[F] V := LinearMap.applyₗ x
  have le : Submodule.span F (Set.range fun i => g i y) ≤ (Submodule.span F {e x}).comap a := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact line i y
  exact fun _ m => le (scalar_span E g cov ny m)

variable [Fintype I] [Fintype J] [Nontrivial Y]

theorem count_tests (sep : Separates E) (cov : Covers E g) (sim : ∀ i, Simple (g i))
    (b : Basis J F X) {v : J → V} (inj : Function.Injective v)
    (line : ∀ i y j, g i y (b j) ∈ Submodule.span F {v j})
    (lim : Fintype.card I ≤ Fintype.card J * finrank F Y) :
    ∃ S : J → Finset I, (∀ j, (S j).card = finrank F Y) ∧
      (∀ i, ∃! j, i ∈ S j) ∧ ∀ j i, i ∈ S j ↔ ∃ y, g i y (b j) ≠ 0 := by
  classical
  let S := fun j => Finset.univ.filter (fun i => ∃ y, g i y (b j) ≠ 0)
  have hit (j i) : i ∈ S j ↔ ∃ y, g i y (b j) ≠ 0 := by simp [S]
  have unique {j k i} (h : i ∈ S j) (m : i ∈ S k) : j = k := by
    obtain ⟨y,hy⟩ := (hit _ _).mp h
    obtain ⟨z,hz⟩ := (hit _ _).mp m
    obtain ⟨t,off,_⟩ := one_test (sim i) b inj (line i)
      (fun e => hy (by rw [e]; rfl))
    exact (show j = t by by_contra n; exact hy (off y j n)).trans
      (show k = t by by_contra n; exact hz (off z k n)).symm
  have dis : (↑(Finset.univ : Finset J) : Set J).PairwiseDisjoint S :=
    fun _ _ _ _ n => Finset.disjoint_left.mpr fun _ h m => n (unique h m)
  have cost (j) (_ : j ∈ (Finset.univ : Finset J)) : finrank F Y ≤ (S j).card :=
    (test_cost sep cov (b.ne_zero j) (S j) (fun i hi y =>
      of_not_not fun h => hi ((hit _ _).mpr ⟨y,h⟩))).1
  have eq := Finset.card_biUnion dis
  have up := Finset.card_le_univ (Finset.univ.biUnion S)
  have lo := Finset.sum_le_sum cost
  have d : (∑ _ : J, finrank F Y) = Fintype.card J * finrank F Y := by simp
  have tight := (Finset.sum_eq_sum_iff_of_le cost).mp (by omega)
  have all := Finset.eq_univ_of_card (Finset.univ.biUnion S) (by omega)
  refine ⟨S,fun j => (tight j (Finset.mem_univ _)).symm,?_,hit⟩
  intro i
  obtain ⟨j,_,m⟩ := Finset.mem_biUnion.mp (all.symm ▸ Finset.mem_univ i :
    i ∈ Finset.univ.biUnion S)
  exact ⟨j,m,fun _ h => unique h m⟩
end

end Audit43.Binary.Expansion
end

-- Partition
/-! Exact support partitions, both with four checks and at equality
in the ordinary flattening bound. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module Expansion

variable {I J : Type} {Z : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)}

def Blocks (h : Z →ₗ[F] (I → F)) (c : Basis J F Z) : Prop :=
  ∃ S : J → Finset I, (∀ j, (S j).card = 4) ∧ (∀ i, ∃! j, i ∈ S j) ∧
    ∀ j i, i ∈ S j ↔ h (c j) i ≠ 0

def Split (h : Z →ₗ[F] (I → F)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (c : Basis J F Z) (v : J → V),
    (∀ j, v j ≠ 0) ∧ Function.Injective v ∧
      (∀ j, Thin (evaluate Z).range (c j) (v j)) ∧ Blocks h c

variable [Fintype I]

theorem blocks_of_lines (rep : Formula Z h a b) (cap : Fintype.card I ≤ 4 * finrank F Z)
    [Fintype J] (c : Basis J F Z) {v : J → V} (inj : Function.Injective v)
    (line : ∀ i y j, generator h b i y (c j) ∈ Submodule.span F {v j}) :
    Blocks h c := by
  rw [finrank_eq_card_basis c,mul_comm] at cap
  obtain ⟨S,d,part,hit⟩ := count_tests (separate_eval Z) (covers_trace rep) (simple_gen h b)
    c inj line (by rw [vdim]; exact cap)
  refine ⟨S,fun j => (d j).trans vdim,part,?_⟩
  intro j i
  rw [hit]
  have live (k : J) (y : V) (n : generator h b i y (c k) ≠ 0) : h (c k) i = 1 := by
    apply (binary_scalar _).resolve_left
    intro z
    exact n (by ext t; simp [generator,z])
  constructor
  · rintro ⟨y,ny⟩
    rw [live j y ny]; exact one_ne_zero
  intro nz
  obtain ⟨k,hk,_⟩ := part i
  obtain ⟨y,ny⟩ := (hit _ _).mp hk
  have e : generator h b i y (c j) = generator h b i y (c k) := by
    ext t
    simp [generator,live k y ny,(binary_scalar _).resolve_left nz]
  exact ⟨y,e.symm ▸ ny⟩

/-- The four-check case. -/
theorem split_low (rep : Formula Z h a b) (cap : Fintype.card I ≤ 4 * width Z + 4)
    (ap : Apart (evaluate Z).range) (two : 2 ≤ finrank F Z) (big : width Z < finrank F Z)
    (low : ∀ i, finrank F (mark V (evaluate Z).range (generator h b i)).range ≤ 1) :
    finrank F Z = width Z + 1 ∧ Split h := by
  have sep := separate_eval Z
  have cov := covers_trace rep
  have sim := simple_gen h b
  have lim := (limited rep cap).trans_eq vdim.symm
  obtain ⟨y,ny,short⟩ := small_column _ _ (by rw [vdim]; decide) lim low
  obtain ⟨J,inst,c,d,G,_⟩ := grid_exists sep (scalar_span _ _ cov ny) (short.trans big)
    (fun i => by obtain ⟨l,t⟩ := sim i; exact ⟨l,t y⟩)
  have eq := scalar_dimension sep cov sim ny (short.trans big)
  rw [eq] at short
  have dim : finrank F Z = width Z + 1 := le_antisymm short big
  refine ⟨dim,J,inst,c,_,G.live,G.distinct ap,G.thin,?_⟩
  apply blocks_of_lines rep (by omega) c (G.distinct ap)
  exact fun i t j => common_lines sep ap cov sim two big lim low (G.thin j) i t

/-- Equality in a flattening suffices when the dimension is at
least the width. Used in the opposite orientation at width two. -/
theorem split_flat (rep : Formula Z h a b) (cap : Fintype.card I ≤ 4 * width Z)
    (ap : Apart (evaluate Z).range) (size : width Z ≤ finrank F Z) : Split h := by
  have cov := covers_trace rep
  have bd := span_budget _ _ cov
  unfold width at cap
  rw [vdim] at bd
  have z : checks (evaluate Z).range (generator h b) = ⊥ :=
    Submodule.finrank_eq_zero.mp (by unfold checks; omega)
  have all (i : I) (y : V) : generator h b i y ∈ (evaluate Z).range := by
    have m : mark V (evaluate Z).range (generator h b i) ∈
        checks (evaluate Z).range (generator h b) := Submodule.subset_span ⟨i,rfl⟩
    rw [z,Submodule.mem_bot] at m
    exact (mark_zero _ _ _).mp (DFunLike.congr_fun m y)
  obtain ⟨y,ny⟩ := exists_ne (0 : V)
  have sub : Submodule.span F (Set.range fun i => generator h b i y) ≤ (evaluate Z).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact all _ _
  obtain ⟨J,inst,c,d,G,_⟩ := grid_exists (separate_eval Z) (scalar_span _ _ cov ny)
    ((Submodule.finrank_mono sub).trans size)
    (fun i => by obtain ⟨l,t⟩ := simple_gen h b i; exact ⟨l,t y⟩)
  refine ⟨J,inst,c,_,G.live,G.distinct ap,G.thin,?_⟩
  exact blocks_of_lines rep (cap.trans (Nat.mul_le_mul_left 4 size)) c (G.distinct ap)
    (fun i t j => G.thin j _ (all i t))

end Audit43.Binary.Costing
end

-- Apart
/-! Translate the absence of a ruling plane into separation of rank-one
tests in both orientations. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module Expansion Twenty

variable {Z K : Space}

def NoRuling (Z : Space) : Prop := ∀ K : Space, K ≤ Z → ¬ RulingPlane K

def NoSmallTriple (Z : Space) : Prop :=
  ∀ K : Space, K ≤ Z → finrank F K = 3 → width K ≤ 2 → 3 ≤ height K

theorem take_dim {X : Type} [AddCommGroup X] [Module F X] (P : Submodule F X)
    {n : ℕ} (d : n ≤ finrank F P) : ∃ Q : Submodule F X, Q ≤ P ∧ finrank F Q = n := by
  obtain ⟨f,hf⟩ := exists_linearIndependent_of_le_finrank d
  let S := Submodule.span F (Set.range f)
  exact ⟨S.map P.subtype,P.map_subtype_le S,by
    rw [Submodule.finrank_map_subtype_eq,finrank_span_eq_card hf,Fintype.card_fin]⟩

theorem NoRuling.sub (h : NoRuling Z) (le : K ≤ Z) : NoRuling K :=
  fun L l => h L (l.trans le)

theorem NoRuling.reverse (h : NoRuling Z) : NoRuling (rev Z) := by
  rintro K le ⟨v,P,nv,d,eq|eq⟩
  · refine h ((imageRuling v).domRestrict P).range ?_ ⟨v,P,nv,d,Or.inr rfl⟩
    rintro _ ⟨x,rfl⟩
    have mem := rev_mem (le (show ruling v x.val ∈ K from eq.symm ▸ ⟨x,rfl⟩))
    rw [rev_rev,show transpose4 (ruling v x.val) = imageRuling v x.val by
      ext i j; exact mul_comm _ _] at mem
    exact mem
  · refine h ((ruling v).domRestrict P).range ?_ ⟨v,P,nv,d,Or.inl rfl⟩
    rintro _ ⟨x,rfl⟩
    have mem := rev_mem (le (show imageRuling v x.val ∈ K from eq.symm ▸ ⟨x,rfl⟩))
    rw [rev_rev,show transpose4 (imageRuling v x.val) = ruling v x.val by
      ext i j; exact mul_comm _ _] at mem
    exact mem

theorem NoRuling.one (h : NoRuling Z) {v : V} (nv : v ≠ 0) (g : V →ₗ[F] M)
    (side : g = ruling v ∨ g = imageRuling v) {a b : V} (ma : g a ∈ Z) (mb : g b ∈ Z)
    (na : g a ≠ 0) (nb : g b ≠ 0) : g a = g b := by
  let P := Z.comap g
  have d : finrank F P ≤ 1 := by
    by_contra! large
    obtain ⟨Q,l,d⟩ := take_dim P (show 2 ≤ finrank F P from large)
    apply h (g.domRestrict Q).range
    · rintro _ ⟨x,rfl⟩
      exact l x.property
    exact ⟨v,Q,nv,d,by rcases side with rfl|rfl; exact Or.inl rfl; exact Or.inr rfl⟩
  obtain ⟨u,hu⟩ := finrank_le_one_iff.mp d
  have same (x : V) (m : g x ∈ Z) (n : g x ≠ 0) : x = u.val := by
    obtain ⟨c,eq⟩ := hu ⟨x,m⟩
    rcases binary_scalar c with rfl|rfl
    · rw [zero_smul] at eq
      exact False.elim (n (by rw [show x = 0 from congrArg Subtype.val eq.symm,map_zero]))
    rw [one_smul] at eq
    exact congrArg Subtype.val eq.symm
  rw [same a ma na,same b mb nb]

theorem NoRuling.wide (h : NoRuling Z) (big : width Z < finrank F Z) : 2 ≤ width Z := by
  by_contra! small
  have rect := rectangle Z
  have nz : width Z ≠ 0 := by intro z; rw [z,zero_mul] at rect; omega
  obtain ⟨L,le,d⟩ := take_dim Z (show 2 ≤ finrank F Z by omega)
  obtain ⟨v,nv,P,e,m⟩ := row_plane L ((width_mono le).trans (by omega)) d
  refine h ((ruling v).domRestrict P).range ?_ ⟨v,P,nv,e,Or.inl rfl⟩
  rintro _ ⟨x,rfl⟩
  exact le (m x)

open Classical in
def rowBits (x : Z) : V := fun j => if evaluate Z (unit j) x = 0 then 0 else 1

theorem outer_bits {x : Z} {v : V} (nx : x ≠ 0) (t : Thin (evaluate Z).range x v) :
    rowBits x ≠ 0 ∧ v ≠ 0 ∧ x.val = ruling (rowBits x) v := by
  classical
  have eq : x.val = ruling (rowBits x) v := by
    ext i j
    have e : evaluate Z (unit j) x = fun k => x.val k j := entry x.val j
    change x.val i j = v i * rowBits x j
    rw [← congrFun e i]
    unfold rowBits
    split
    · next a => rw [a,mul_zero]; rfl
    · next a => rw [(on_line (t _ ⟨unit j,rfl⟩)).resolve_left a,mul_one]
  refine ⟨?_,?_,eq⟩
  · intro z
    apply nx
    apply Subtype.ext
    rw [eq,z]; ext i j; exact mul_zero _
  · intro z
    exact nx (Subtype.ext (eq.trans (by rw [z,map_zero]; rfl)))

theorem NoRuling.apart (h : NoRuling Z) : Apart (evaluate Z).range where
  images := by
    intro x z v nx nz tx tz
    obtain ⟨_,nv,ex⟩ := outer_bits nx tx
    obtain ⟨_,_,ez⟩ := outer_bits nz tz
    have mx : imageRuling v (rowBits x) ∈ Z := ex ▸ x.property
    have mz : imageRuling v (rowBits z) ∈ Z := ez ▸ z.property
    have ax : imageRuling v (rowBits x) ≠ 0 := fun e => nx (Subtype.ext (ex.trans e))
    have az : imageRuling v (rowBits z) ≠ 0 := fun e => nz (Subtype.ext (ez.trans e))
    exact Subtype.ext (ex.trans ((h.one nv _ (Or.inr rfl) mx mz ax az).trans ez.symm))
  rows := by
    classical
    intro x z v w nx nz ne tx tz
    obtain ⟨nr,_,ex⟩ := outer_bits nx tx
    obtain ⟨_,_,ez⟩ := outer_bits nz tz
    by_contra! no
    obtain ⟨e,he,n⟩ : ∃ e ∈ (evaluate Z).range, e x ≠ 0 := by
      by_contra! none
      exact nx (separate_eval Z x none)
    have live := (on_line (tz e he)).resolve_left (no e he n)
    have same (a) (ma : a ∈ (evaluate Z).range) : a x = 0 ↔ a z = 0 := by
      refine ⟨?_,fun zero => of_not_not fun non => no a ma non zero⟩
      intro zero
      by_contra bad
      have eq := (on_line (tz a ma)).resolve_left bad
      apply no (e - a) ((evaluate Z).range.sub_mem he ma)
      · simpa only [LinearMap.sub_apply,zero,sub_zero] using n
      rw [LinearMap.sub_apply,live,eq,sub_self]
    have r : rowBits x = rowBits z := by
      ext j
      simp only [rowBits,same _ ⟨unit j,rfl⟩]
    rw [← r] at ez
    have mx : ruling (rowBits x) v ∈ Z := ex ▸ x.property
    have mz : ruling (rowBits x) w ∈ Z := ez ▸ z.property
    have ax : ruling (rowBits x) v ≠ 0 := fun e => nx (Subtype.ext (ex.trans e))
    have az : ruling (rowBits x) w ≠ 0 := fun e => nz (Subtype.ext (ez.trans e))
    exact ne (Subtype.ext (ex.trans ((h.one nr _ (Or.inl rfl) mx mz ax az).trans ez.symm)))

end Audit43.Binary.Costing
end

-- Opposite
/-! At width two, transpose the shortened formula. The partition
obtained on that side fixes the outputs on the original side. -/
noncomputable section
namespace Audit43.Binary.Costing
open Module Expansion

variable {I J : Type} {K Z : Space} {h : K →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)}

def turn (K : Space) : rev K ≃ₗ[F] K where
  toFun z := ⟨transpose4 z.val,by simpa only [rev_rev] using rev_mem z.property⟩
  invFun z := ⟨transpose4 z.val,rev_mem z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable [Fintype I]

theorem opposite (rep : Formula K h a b) :
    Formula (rev K) (h.comp (turn K).toLinearMap) (b.comp transpose4) (a.comp transpose4) := by
  intro z x y
  rw [trace_reverse,trace_cycle]
  change trABC (transpose4 y) (transpose4 x) (turn K z).val = _
  rw [rep]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_right_comm _ _ _

theorem flat_blocks (rep : Formula K h a b) (free : NoRuling K)
    (cap : Fintype.card I ≤ 4 * height K) (size : height K ≤ finrank F K) :
    ∃ (J : Type) (_ : Fintype J) (c : Basis J F K), Blocks h c := by
  obtain ⟨J,inst,c,_,_,_,_,bl⟩ := split_flat (opposite rep) cap free.reverse.apart
    (by rw [dim_rev]; exact size)
  refine ⟨J,inst,c.map (turn K),?_⟩
  obtain ⟨S,d,part,hit⟩ := bl
  refine ⟨S,d,part,?_⟩
  intro j i
  rw [Basis.map_apply]
  exact hit j i

theorem block_lines (rep : Formula K h a b) (free : NoRuling K)
    {c : Basis J F K} (bl : Blocks h c) :
    ∃ v : J → V, Function.Injective v ∧ (∀ j, Thin (evaluate K).range (c j) (v j)) ∧
      ∀ i y j, generator h b i y (c j) ∈ Submodule.span F {v j} := by
  obtain ⟨S,d,_,hit⟩ := bl
  have off (j i) (m : i ∉ S j) (y : V) : generator h b i y (c j) = 0 := by
    have z : h (c j) i = 0 := of_not_not fun n => m ((hit j i).mpr n)
    ext k
    simp [generator,z]
  choose v _ thin line using fun j =>
    (test_cost (separate_eval K) (covers_trace rep) (c.ne_zero j) (S j)
      (off j)).2 (by rw [d,vdim])
  refine ⟨v,?_,thin,fun i y j => line j i y⟩
  intro j k e
  exact c.injective (free.apart.images (c.ne_zero j) (c.ne_zero k) (thin j)
    (e.symm ▸ thin k))

/-- Membership of a check in the span of other checks transfers
every line respected by that family and the core. -/
theorem inherit_line {X U Y T : Type}
    [AddCommGroup X] [Module F X] [AddCommGroup U] [Module F U] [AddCommGroup Y] [Module F Y]
    {E : Submodule F (X →ₗ[F] U)} {g : T → (Y →ₗ[F] X →ₗ[F] U)}
    {r : Y →ₗ[F] X →ₗ[F] U} (m : mark Y E r ∈ checks E g) {x : X} {v : U}
    (t : Thin E x v) (line : ∀ i y, g i y x ∈ Submodule.span F {v}) (y : Y) :
    r y x ∈ Submodule.span F {v} := by
  let L := Submodule.span F {v}
  let p : (X →ₗ[F] U) →ₗ[F] (U ⧸ L) := L.mkQ.comp (LinearMap.applyₗ x)
  have le : E ≤ p.ker := by
    intro e he
    apply LinearMap.mem_ker.mpr
    change L.mkQ (e x) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact t e he
  let f := (E.liftQ p le).comp (LinearMap.applyₗ y)
  have sub : checks E g ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    change L.mkQ (g i y x) = 0
    rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
    exact line i y
  have z : L.mkQ (r y x) = 0 := LinearMap.mem_ker.mp (sub m)
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ] at z
  exact z

omit [Fintype I] in
theorem restore_outputs (m : MinimalWidth K) (wide : 1 ≤ width K) (free : NoRuling K)
    (lim : finrank F (checks (evaluate K).range (generator h b)) ≤ 4)
    (s : Finset I) {u : M →ₗ[F] (s → F)}
    (rep : Formula K ((readAt s).comp h) u ((readAt s).comp b))
    (cap : Fintype.card s ≤ 4 * height K) (size : height K ≤ finrank F K) :
    ∀ i, finrank F (generator h b i).range ≤ 1 := by
  let g := generator ((readAt s).comp h) ((readAt s).comp b)
  let E := (evaluate K).range
  obtain ⟨J,inst,c,bl⟩ := flat_blocks rep free cap size
  obtain ⟨v,inj,thin,line⟩ := block_lines rep free bl
  have d : 4 ≤ finrank F (checks E g) :=
    all_four rep (expansion_of_minimal m.1 m.2) wide (fun i =>
      rank_one_output (simple_gen _ _ i) c inj (line i))
  have le : checks E g ≤ checks E (generator h b) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,rfl⟩
  have eq := Submodule.eq_of_le_of_finrank_le le (lim.trans d)
  intro i
  have mi : mark V E (generator h b i) ∈ checks E g := by
    rw [eq]
    exact Submodule.subset_span ⟨i,rfl⟩
  exact rank_one_output (simple_gen h b i) c inj (fun y j =>
    inherit_line mi (thin j) (fun k t => line k t j) y)

/-- The narrow witness is forced to be a three-dimensional space
with three four-position groups on the retained list. -/
theorem narrow {r : Z →ₗ[F] (I → F)} (rep : Formula Z r a b)
    (cap : Fintype.card I ≤ 4 * width Z + 4) (free : NoRuling Z)
    (avoid : NoSmallTriple Z) (le : K ≤ Z) (m : MinimalWidth K) (w : width K = 2) :
    ∀ i, finrank F (generator (r.comp (Submodule.inclusion le)) b i).range ≤ 1 := by
  have d : 3 ≤ finrank F K := by have := m.1; omega
  obtain ⟨L,l,dl⟩ := take_dim K d
  have lo := (avoid L (l.trans le) dl ((width_mono l).trans_eq w)).trans (height_mono l)
  obtain ⟨s,f,short,bd⟩ := shorten le rep
  have up : Fintype.card s ≤ 12 := by rw [Fintype.card_coe]; omega
  have high : height K ≤ 3 := by
    have e := span_budget _ _ (covers_trace (opposite short))
    rw [vdim] at e
    unfold height width
    omega
  have lim := limited rep cap
  have lim' := Submodule.finrank_map_le (post V (descend le))
    (checks (evaluate Z).range (generator r b))
  rw [checks_onto le] at lim'
  exact restore_outputs m (by omega) (free.sub le) (lim'.trans lim) s short (by omega)
    (high.trans d)

/-- Splitting at the additive-four bound. The two exclusions concern
only subspaces of dimensions two and three. -/
theorem splitting {r : Z →ₗ[F] (I → F)} (rep : Formula Z r a b)
    (cap : Fintype.card I ≤ 4 * width Z + 4) (big : width Z < finrank F Z)
    (free : NoRuling Z) (avoid : NoSmallTriple Z) :
    finrank F Z = width Z + 1 ∧ Split r := by
  obtain ⟨K,le,m⟩ := minimal_width big
  have w := (free.sub le).wide m.1
  have wz := free.wide big
  apply split_low rep cap free.apart (by omega) big
  by_cases high : 3 ≤ width K
  · exact (lifted_checks rep cap le m high).2.2.2
  have small := narrow rep cap free avoid le m (by omega)
  exact (lift_small rep cap le m (by omega) small).2.2.2

end Audit43.Binary.Costing
end

noncomputable section
namespace Audit43.Binary.Costing
open Module Twenty

-- LocalBudget
/-! Simultaneous elimination on a subspace of an already restricted
formula. Deleting a position loses at most one direction on each side. -/
section
variable {I : Type} [Fintype I] {K Z : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I}

theorem rank_after {X : Type} [AddCommGroup X] [Module F X]
    (r : X →ₗ[F] (I → F)) (s : Finset I) :
    finrank F r.range + s.card ≤ finrank F ((readAt s).comp r).range + Fintype.card I := by
  classical
  let l := (readAt s).domRestrict r.range
  let k := ((readAt sᶜ).comp r.range.subtype).domRestrict l.ker
  have inj : Function.Injective k := by
    intro x y e
    apply Subtype.ext
    apply Subtype.ext
    ext i
    by_cases m : i ∈ s
    · exact congrFun ((LinearMap.mem_ker.mp x.property).trans
        (LinearMap.mem_ker.mp y.property).symm) ⟨i,m⟩
    exact congrFun e ⟨i,Finset.mem_compl.mpr m⟩
  have d := LinearMap.finrank_le_finrank_of_injective inj
  have e := l.finrank_range_add_finrank_ker
  have eq : l.range = ((readAt s).comp r).range := by
    unfold l
    rw [LinearMap.range_domRestrict,LinearMap.range_comp]
  rw [eq] at e
  rw [finrank_pi,Fintype.card_coe,Finset.card_compl] at d
  have := Finset.card_le_univ s
  omega

omit [Fintype I] in
theorem hits {r : K →ₗ[F] (I → F)} (l : K ≤ Z) (eq : r = h.comp (Submodule.inclusion l))
    (sup : IsSupport r s) (x : Z) (m : x.val ∈ K) : onSet s (h x) := by
  intro i hi
  exact of_not_not fun n => hi ((sup i).mpr ⟨⟨x.val,m⟩,by rw [eq]; exact n⟩)

theorem short_identity {k : K →ₗ[F] (I → F)}
    (rep : Formula K k a b) (sup : IsSupport k s) :
    Formula K ((readAt s).comp k) ((readAt s).comp a) ((readAt s).comp b) := by
  intro z x y
  rw [rep]
  let t (i : I) := k z i * a x i * b y i
  change ∑ i, t i = ∑ i : s, t i.val
  rw [← Finset.sum_subtype s (fun _ => Iff.rfl) t]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have zero : k z i = 0 := of_not_not fun n => hi ((sup i).mpr ⟨z,n⟩)
  simp [t,zero]

def gap (K : Space) (b : M →ₗ[F] (I → F)) :=
  (b.comp transpose4).comp (pack (rev K))

/-- The rank still spent on the opposite side after paying for K. -/
theorem local_pays (rep : Formula Z h a b) (le : K ≤ Z)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) s)
    {n : ℕ} (price : Cost K n) :
    n + 4 * width Z + finrank F ((readAt s).comp (gap K b)).range ≤
      Fintype.card I + 4 * width K := by
  let k := h.comp (Submodule.inclusion le)
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  let g := (readAt s).comp k
  let f := (readAt s).comp a
  let j := (readAt s).comp b
  let xx := (readAt s).comp (a.comp (pack K))
  let yy := (readAt s).comp (gap K b)
  have act : ∀ i : s, ∃ z, g z i ≠ 0 := fun i => (sup i).mp i.property
  have sh := short_identity rk sup
  have zero (z x y) : tri (g z) (xx x) (j y) = 0 :=
    (sh z _ y).symm.trans (vanish K z x y)
  have other (z x y) : tri (g z) (f x) (yy y) = 0 := by
    change tri (g z) (f x) (j (transpose4 (pack (rev K) y))) = 0
    rw [← show trABC _ _ _ = tri (g z) (f x) (j _) from sh z x _,trace_reverse,trace_cycle]
    exact vanish (rev K) ((turn K).symm z) y (transpose4 x)
  obtain ⟨t,f',j',size,del⟩ := two_sided_elimination g f j xx yy act zero other
    (fun z p q => zero z p (transpose4 (pack (rev K) q)))
  have bound := price t ((readAt t).comp g) ((readAt t).comp f') ((readAt t).comp j')
    (fun z v w => by
      rw [show trABC _ _ _ = tri (g z) (f v) (j w) from sh z v w,del]
      exact Finset.sum_subtype t (fun _ => Iff.rfl) (fun i => g z i * f' v i * j' w i))
  rw [Fintype.card_coe] at size bound
  have d := directions (K:=K) rep
  have r := rank_after (a.comp (pack K)) s
  unfold xx yy at size
  omega

theorem support_cost (rep : Formula Z h a b) (le : K ≤ Z)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) s)
    {n : ℕ} (price : Cost K n) :
    n + 4 * width Z + 4 * height Z + s.card ≤
      2 * Fintype.card I + 4 * width K + 4 * height K := by
  have pay := local_pays rep le sup price
  have d : 4 * height Z ≤ finrank F (gap K b).range + 4 * height K :=
    directions (K:=rev K) (opposite rep)
  have r := rank_after (gap K b) s
  omega

/-- At equality every surviving output annihilates the irrelevant inputs
on the opposite side, even before choosing any shorter formula. -/
theorem gap_zero (rep : Formula Z h a b) (le : K ≤ Z)
    (cap : Fintype.card I ≤ 4 * width Z + 4) (big : width K < finrank F K)
    {i : I} (hit : ∃ z : K, h (Submodule.inclusion le z) i ≠ 0)
    (q : Fin 4 → orth (rev K)) : gap K b q i = 0 := by
  classical
  let k := h.comp (Submodule.inclusion le)
  let t := Finset.univ.filter fun i => ∃ z : K, k z i ≠ 0
  have s : IsSupport (h.comp (Submodule.inclusion le)) t := fun j => by simp [t,k]
  have lim := local_pays rep le s (surplus K big)
  have z : (readAt t).comp (gap K b) = 0 :=
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  exact congrFun (DFunLike.congr_fun z q) ⟨i,(s i).mpr hit⟩

theorem gap_ruling (rep : Formula Z h a b) (le : K ≤ Z)
    (cap : Fintype.card I ≤ 4 * width Z + 4) (big : width K < finrank F K)
    {i : I} (hit : ∃ z : K, h (Submodule.inclusion le z) i ≠ 0)
    {u : V} (hu : u ∈ orth (rev K)) (v : V) : b (ruling u v) i = 0 := by
  let q := fun j => v j • (⟨u,hu⟩ : orth (rev K))
  have e : ruling u v = transpose4 (pack (rev K) q) := by ext; rfl
  rw [e]
  exact gap_zero rep le cap big hit q
end

-- RulingSize
/-! The same support inequality excludes both kinds of ruling plane. -/
section
variable {K Z : Space}

def pairOn (P : Submodule F V) : V →ₗ[F] (P →ₗ[F] F) := dot.flip.comp P.subtype |>.flip

theorem pair_dim (P : Submodule F V) : finrank F (pairOn P).ker + finrank F P = 4 := by
  have sur : Function.Surjective dot := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_linearMap_self])).mp dot_inj
  have onto : Function.Surjective (pairOn P) := by
    intro l
    obtain ⟨k,hk⟩ := l.exists_extend
    obtain ⟨u,rfl⟩ := sur k
    exact ⟨u,hk⟩
  have eq := (pairOn P).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_linearMap_self,vdim] at eq
  omega

theorem height_le {P : Submodule F V} (m : ∀ x ∈ K, ∀ y, mv x y ∈ P) :
    height K ≤ finrank F P := by
  have le : (pairOn P).ker ≤ orth (rev K) := by
    intro u hu
    apply mem_orth.mpr
    rintro _ ⟨x,hx,rfl⟩
    ext j
    have ker : pairOn P u = 0 := LinearMap.mem_ker.mp hu
    have e : dot u (mv x (unit j)) = 0 :=
      DFunLike.congr_fun ker (⟨_,m x hx (unit j)⟩ : P)
    rw [entry] at e
    change ∑ i, x i j * u i = 0
    change ∑ i, u i * x i j = 0 at e
    simpa only [mul_comm] using e
  have l := Submodule.finrank_mono le
  have d := pair_dim P
  have r := dims (rev K)
  change width (rev K) ≤ _
  suffices hh : width (rev K) + finrank F (orth (rev K)) ≤
      finrank F P + finrank F (orth (rev K)) from Nat.add_le_add_iff_right.mp hh
  exact r.le.trans (d.symm.le.trans ((Nat.add_le_add_right l _).trans_eq (Nat.add_comm _ _)))

theorem mv_simple (v w y : V) : mv (ruling v w) y = dot v y • w := by
  ext i
  change ∑ j, w i * v j * y j = (∑ j, v j * y j) * w i
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,mul_comm]

theorem ruling_size {v : V} {P : Submodule F V} (nv : v ≠ 0)
    (d : finrank F P = 2) (eq : K = ((ruling v).domRestrict P).range) :
    width K = 1 ∧ height K = 2 := by
  obtain ⟨j,nj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! no
    exact nv (funext no)
  have inj : Function.Injective ((ruling v).domRestrict P) := by
    intro a b e
    ext i
    exact mul_right_cancel₀ nj (congrFun (congrFun e i) j)
  have dim : finrank F K = 2 := by rw [eq,LinearMap.finrank_range_of_inj inj,d]
  have h : height K ≤ 2 := by
    rw [← d]
    apply height_le
    rw [eq]
    rintro _ ⟨x,rfl⟩ y
    exact (mv_simple v x.val y).symm ▸ P.smul_mem _ x.property
  have w : height (rev K) ≤ 1 := by
    rw [← finrank_span_singleton (K:=F) nv]
    apply height_le
    rw [eq]
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ y
    change mv (transpose4 (ruling v x.val)) y ∈ Submodule.span F {v}
    rw [show transpose4 (ruling v x.val) = ruling x.val v by ext; exact mul_comm _ _,
      mv_simple]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  unfold height at w
  rw [rev_rev] at w
  have rect := rectangle K
  have f := Nat.mul_le_mul_right (height K) w
  have g := Nat.mul_le_mul_left (width K) h
  omega

theorem ruling_dims (r : RulingPlane K) : width K + height K = 3 ∧ Cost K 8 := by
  obtain ⟨v,P,nv,d,eq|eq⟩ := r
  · obtain ⟨w,h⟩ := ruling_size nv d eq
    exact ⟨by omega,cost_rev (weak (flat _) (by change 8 ≤ 4 * height K; omega))⟩
  have revEq : rev K = ((ruling v).domRestrict P).range := by
    rw [eq]
    ext x
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨u,by ext; exact mul_comm _ _⟩
    rintro ⟨u,rfl⟩
    exact ⟨_,⟨u,rfl⟩,by ext; exact mul_comm _ _⟩
  obtain ⟨h,w⟩ := ruling_size nv d revEq
  unfold height at w
  rw [rev_rev] at w
  change height K = 1 at h
  exact ⟨by omega,weak (flat _) (by omega)⟩

theorem exclude_ruling {I : Type} [Fintype I] {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} (rep : Formula Z h a b) (ht : height Z = 3)
    (cap : Fintype.card I ≤ 4 * width Z + 4) (planes : PlaneBound h (4 * width Z + 1)) :
    NoRuling Z := by
  classical
  intro K le plane
  let k := h.comp (Submodule.inclusion le)
  let s := Finset.univ.filter fun i => ∃ z, k z i ≠ 0
  have sup : IsSupport k s := fun i => by simp [s]
  have low := planes K le plane s (hits le rfl sup)
  obtain ⟨eq,cost⟩ := ruling_dims plane
  have high := support_cost rep le sup cost
  omega
end

-- Missing
/-! Project the original product to one output row after restriction.
Only positions missing a small three-space can contribute to that row. -/
section
variable {I : Type} [Fintype I] {K Z : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)}

omit [Fintype I] in
theorem contraction {u : V} {x : M}
    (zero : ∀ z : Z, ∀ y : V, trABC x (ruling u y) z.val = 0) (j : Fin 4) :
    (fun i => x i j) ∈ (pairOn (evaluate (rev Z) u).range).ker := by
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  rintro ⟨_,z,rfl⟩
  have e := zero (turn Z z) (unit j)
  rw [trace_ruling,entry] at e
  change ∑ i, x i j * (∑ k, z.val i k * u k) = 0
  change ∑ i, x i j * (∑ k, u k * z.val i k) = 0 at e
  simpa only [mul_comm] using e

theorem row_positions (rep : Formula Z h a b) (u : V) (s : Finset I)
    (off : ∀ i ∈ s, ∀ v, b (ruling u v) i = 0) :
    4 * finrank F (evaluate (rev Z) u).range + s.card ≤ Fintype.card I := by
  classical
  let P := (evaluate (rev Z) u).range
  let f := (readAt sᶜ).comp a
  have zero (x : f.ker) (z : Z) (y : V) : trABC x.val (ruling u y) z.val = 0 := by
    rw [rep]
    apply Finset.sum_eq_zero
    intro i _
    by_cases m : i ∈ s
    · rw [off _ m,mul_zero]
    have e : a x.val i = 0 :=
      congrFun (LinearMap.mem_ker.mp x.property) ⟨i,Finset.mem_compl.mpr m⟩
    rw [e,mul_zero,zero_mul]
  let inc : f.ker →ₗ[F] (Fin 4 → (pairOn P).ker) :=
    { toFun := fun x j => ⟨_,contraction (zero x) j⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have inj : Function.Injective inc := by
    intro x y e
    apply Subtype.ext
    ext i j
    exact congrFun (congrArg (fun w : (pairOn P).ker => w.val) (congrFun e j)) i
  have k := LinearMap.finrank_le_finrank_of_injective inj
  have d := f.finrank_range_add_finrank_ker
  have r := Submodule.finrank_le f.range
  have pd := pair_dim P
  rw [finrank_pi,Fintype.card_coe,Finset.card_compl] at r
  have m : finrank F M = 16 := by simp [M,Mat,finrank_pi_fintype]
  rw [m] at d
  simp only [finrank_pi_fintype,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul] at k
  have := Finset.card_le_univ s
  have bound : 4 * finrank F P + s.card ≤ Fintype.card I := by
    simp only [V,Vec] at pd k ⊢
    omega
  exact bound

theorem eight_miss (rep : Formula Z h a b) (base : Base Z) (ht : height K ≤ 2)
    (s : Finset I) (off : ∀ i ∈ s, ∀ u ∈ orth (rev K), ∀ v, b (ruling u v) i = 0) :
    8 + s.card ≤ Fintype.card I := by
  have high := base.ht
  have non : ¬ orth (rev K) ≤ orth (rev Z) := by
    intro le
    have := Submodule.finrank_mono le
    have a1 := dims (rev K)
    have a2 := dims (rev Z)
    unfold height at high ht
    omega
  obtain ⟨u,hu,nu⟩ := Set.not_subset.mp non
  have ew := slice_width nu
  let L := rev (slice (rev Z) u)
  have le : L ≤ Z := by simpa only [rev_rev] using rev_mono (slice_le (rev Z) u)
  have sm : finrank F L < 4 := by
    by_contra! big
    have h := (base.four L le big).2
    unfold height L at h
    rw [rev_rev] at h
    unfold height at high
    omega
  unfold L at sm
  rw [dim_rev] at sm
  have rk := slice_rank (rev Z) u
  rw [dim_rev] at rk
  have d := base.dim
  have low := row_positions rep u s (fun i m => off i m u hu)
  omega

theorem binary_size (X : Type) [AddCommGroup X] [Module F X] [FiniteDimensional F X] :
    ∃ t : Fintype X, @Fintype.card X t = 2^finrank F X := by
  let e := (Module.finBasis F X).equivFun.toEquiv
  let t := Fintype.ofEquiv _ e.symm
  refine ⟨t,?_⟩
  rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin,ZMod.card]
end

end Audit43.Binary.Costing
end

noncomputable section
namespace Audit43.Binary.Twenty
open Module Costing Expansion

-- Double
/-! Equality on a repeated label's kernel, with the original position
indices retained. -/
section
variable {I J : Type} {Z K : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {s : Finset I}

theorem keep_bound (pl : PlaneBound h 13) (le : K ≤ Z)
    (sup : IsSupport (h.comp (Submodule.inclusion le)) s) :
    PlaneBound ((readAt s).comp (h.comp (Submodule.inclusion le))) 13 := by
  classical
  intro L sub r t fit
  apply le_trans _ (Finset.card_image_le (f:=fun i : s => i.val) (s:=t))
  apply pl L (sub.trans le) r
  intro x hx i mi
  let z : K := ⟨x.val,sub hx⟩
  by_cases m : i ∈ s
  · exact fit z hx ⟨i,m⟩ (fun yes => mi (Finset.mem_image.mpr ⟨⟨i,m⟩,yes,rfl⟩))
  exact on_actual sup z i m

structure Parts (r : K →ₗ[F] (I → F)) (c : Basis J F K) (S : J → Finset I) : Prop where
  size : ∀ j, (S j).card = 4
  hit : ∀ j i, i ∈ S j ↔ r (c j) i ≠ 0
  unique : ∀ {i j k}, i ∈ S j → i ∈ S k → j = k

theorem restore_parts {r : K →ₗ[F] (I → F)} (sup : IsSupport r s)
    (sp : Split ((readAt s).comp r)) :
    ∃ (J : Type) (_ : Fintype J) (c : Basis J F K) (S : J → Finset I), Parts r c S := by
  classical
  obtain ⟨J,inst,c,_,_,_,_,T,card,part,hit⟩ := sp
  let S := fun j => (T j).image (fun i => i.val)
  have mem (i : s) (j) : i.val ∈ S j ↔ i ∈ T j :=
    by
      constructor
      · intro m
        obtain ⟨k,h,e⟩ := Finset.mem_image.mp m
        exact (show k = i from Subtype.ext e) ▸ h
      exact fun m => Finset.mem_image.mpr ⟨i,m,rfl⟩
  refine ⟨J,inst,c,S,?_,?_,?_⟩
  · intro j
    exact (Finset.card_image_of_injective _ Subtype.val_injective).trans (card j)
  · intro j i
    by_cases m : i ∈ s
    · exact (mem ⟨i,m⟩ j).trans (hit j ⟨i,m⟩)
    constructor
    · intro t
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp t
      exact False.elim (m k.property)
    exact fun n => False.elim (n (on_actual sup _ _ m))
  · intro i j k m n
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp m
    exact (part t).unique ht ((mem t k).mp n)

variable [Fintype I]

theorem square_subspace (rep : Formula Z h a b) (base : Base Z)
    (w : width Z = 3) (size : Fintype.card I ≤ 18) (pl : PlaneBound h 13)
    (le : K ≤ Z) (dim : 4 ≤ finrank F K) (sup : IsSupport (h.comp (Submodule.inclusion le)) s)
    (small : s.card ≤ 16) :
    s.card = 16 ∧ finrank F K = 4 ∧
      ∃ (J : Type) (_ : Fintype J) (c : Basis J F K) (S : J → Finset I),
        Parts (h.comp (Submodule.inclusion le)) c S := by
  classical
  let k := h.comp (Submodule.inclusion le)
  have rk : Formula K k a b := fun z => rep (Submodule.inclusion le z)
  have short := short_identity rk sup
  have widthK := le_antisymm ((width_mono le).trans_eq w) (base.four K le dim).1
  have ht := le_antisymm ((height_mono le).trans_eq base.ht) (base.four K le dim).2
  have cap : Fintype.card s ≤ 4 * width K + 4 := by rw [Fintype.card_coe,widthK]; omega
  have cost := surplus K (by omega) s _ _ _ short
  rw [Fintype.card_coe] at cost
  have free := exclude_ruling short ht cap (by rw [widthK]; exact keep_bound pl le sup)
  have avoid : NoSmallTriple K := by
    intro L sub d low
    by_contra! two
    let r := h.comp (Submodule.inclusion (sub.trans le))
    let t := Finset.univ.filter fun i => ∃ z, r z i ≠ 0
    have st : IsSupport r t := fun i => by simp [t]
    have form : Formula L r a b := fun z => rep (Submodule.inclusion (sub.trans le) z)
    have need : 12 ≤ t.card := by
      have l := rectangle L
      have u := Nat.mul_le_mul_left (width L) (show height L ≤ 2 by omega)
      have price := surplus L (by omega) t _ _ _ (short_identity form st)
      rw [Fintype.card_coe] at price
      omega
    have off (i) (m : i ∈ t) (u) (hu : u ∈ orth (rev L)) (v : V) :
        b (ruling u v) i = 0 := by
      obtain ⟨x,n⟩ := (st i).mp m
      have hi : i ∈ s := (sup i).mpr ⟨Submodule.inclusion sub x,n⟩
      exact gap_ruling short sub cap (by omega) (i:=⟨i,hi⟩) ⟨x,n⟩ hu v
    have bad := eight_miss rep base (K:=L) (by omega) t off
    omega
  obtain ⟨equal,sp⟩ := splitting short cap (by omega) free avoid
  exact ⟨by omega,by omega,restore_parts sup sp⟩

/-- A repeated label cuts out a hyperplane split into four blocks.
We keep the two missing positions in the ambient index type. -/
theorem on_double (rep : Formula Z h a b) (base : Base Z)
    (w : width Z = 3) (size : Fintype.card I ≤ 18) (pl : PlaneBound h 13)
    {i j : I} (ne : i ≠ j) (same : ∀ x, h x i = h x j) :
    ∃ (K : Space) (le : K ≤ Z) (J : Type) (_ : Fintype J)
      (c : Basis J F K) (S : J → Finset I),
      (∀ x : Z, x.val ∈ K ↔ h x i = 0) ∧ Fintype.card J = 4 ∧
      Parts (h.comp (Submodule.inclusion le)) c S ∧
      ∀ T : Finset I, (∀ k ∈ T, ∀ x, h x k = h x i) → T.card ≤ 2 := by
  classical
  let f := (LinearMap.proj i).comp h
  let K := f.ker.map Z.subtype
  let le : K ≤ Z := Z.map_subtype_le _
  have ker (x : Z) : x.val ∈ K ↔ h x i = 0 := by
    constructor
    · rintro ⟨y,m,e⟩
      rw [← show y = x from Subtype.ext e]
      exact LinearMap.mem_ker.mp m
    exact fun t => ⟨x,LinearMap.mem_ker.mpr t,rfl⟩
  have dk : 4 ≤ finrank F K := by
    unfold K
    rw [Submodule.finrank_map_subtype_eq]
    have := scalar_cut f
    have := base.dim
    omega
  let r := h.comp (Submodule.inclusion le)
  let t := Finset.univ.filter fun i => ∃ z, r z i ≠ 0
  have sup : IsSupport r t := fun l => by simp [t]
  have miss (k) (e : ∀ x, h x k = h x i) : k ∈ tᶜ := by
    apply Finset.mem_compl.mpr
    intro m
    obtain ⟨x,n⟩ := (sup _).mp m
    exact n ((e _).trans ((ker (Submodule.inclusion le x)).mp x.property))
  have low : 2 ≤ tᶜ.card := by
    have sub : ({i,j} : Finset I) ⊆ tᶜ := by
      intro k hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact miss _ (fun _ => rfl)
      exact miss _ (fun x => (same x).symm)
    simpa [ne] using Finset.card_le_card sub
  rw [Finset.card_compl] at low
  obtain ⟨ct,d,J,inst,c,S,p⟩ := square_subspace rep base w size pl le dk sup (by omega)
  refine ⟨K,le,J,inst,c,S,ker,(finrank_eq_card_basis c).symm.trans d,p,?_⟩
  intro T all
  have sub : T ⊆ tᶜ := fun k m => miss k (all k m)
  have n := Finset.card_le_card sub
  rw [Finset.card_compl] at n
  omega
end

-- Distinct
/-! Two distinct four-position groups on the first hyperplane suffice.
The second hyperplane forces agreement on an entire group. -/
section
variable {I J : Type} {Z K : Space} {h : Z →ₗ[F] (I → F)}
    {a b : M →ₗ[F] (I → F)} {S : J → Finset I} {c : Basis J F K}
    {r : K →ₗ[F] (I → F)}

theorem Parts.agree (p : Parts r c S) {j : J} {u v : I}
    (mu : u ∈ S j) (mv : v ∈ S j) (x : K) : r x u = r x v := by
  suffices eq : (LinearMap.proj u).comp r = (LinearMap.proj v).comp r from
    DFunLike.congr_fun eq x
  apply c.ext
  intro k
  change r (c k) u = r (c k) v
  by_cases eq : j = k
  · subst k
    exact ((binary_scalar _).resolve_left ((p.hit j u).mp mu)).trans
      ((binary_scalar _).resolve_left ((p.hit j v).mp mv)).symm
  have zero (i) (m : i ∈ S j) : r (c k) i = 0 :=
    of_not_not fun n => eq (p.unique m ((p.hit k i).mpr n))
  rw [zero u mu,zero v mv]

theorem Parts.four (p : Parts r c S) {T : Finset I} (ct : T.card = 4)
    {y : K} (supp : ∀ i, i ∈ T ↔ r y i ≠ 0) {u v : I}
    (mu : u ∈ T) (mv : v ∈ T) (x : K) : r x u = r x v := by
  obtain ⟨j,m⟩ : ∃ j, u ∈ S j := by
    by_contra! no
    have z : (LinearMap.proj u).comp r = 0 := by
      apply c.ext
      intro j
      exact of_not_not fun n => no j ((p.hit j u).mpr n)
    exact (supp u).mp mu (DFunLike.congr_fun z y)
  have sub : S j ⊆ T := fun i mi =>
    (supp i).mpr (by rw [p.agree mi m]; exact (supp u).mp mu)
  have eq := Finset.eq_of_subset_of_card_le sub (ct.trans (p.size j).symm).le
  exact p.agree m (eq.symm ▸ mv) x

theorem extend_agreement {u v i : I} (zero : ∀ x, h x i = 0 → h x u = h x v)
    {y : Z} (hy : h y i ≠ 0) (eq : h y u = h y v) (x : Z) : h x u = h x v := by
  by_cases nx : h x i = 0
  · exact zero x nx
  have e : h (x - y) i = 0 := by
    rw [map_sub,Pi.sub_apply,(binary_scalar _).resolve_left nx,
      (binary_scalar _).resolve_left hy,sub_self]
  have a := zero (x - y) e
  rw [map_sub,Pi.sub_apply,Pi.sub_apply,eq] at a
  exact sub_left_inj.mp a

theorem Parts.duplicate (le : K ≤ Z) (i : I)
    (ker : ∀ x : Z, x.val ∈ K ↔ h x i = 0)
    (p : Parts (h.comp (Submodule.inclusion le)) c S) (j : J) :
    ∃ u ∈ S j, ∃ v ∈ S j, u ≠ v ∧ ∀ x, h x u = h x v := by
  classical
  let agree := fun (u v : S j) (x : Z) (hx : h x i = 0) =>
    p.agree u.property v.property (⟨x.val,(ker x).mpr hx⟩ : K)
  obtain ⟨y,hy⟩ : ∃ y : Z, ∀ x, h y i = 0 → h x i = 0 := by
    by_cases all : ∀ x, h x i = 0
    · exact ⟨0,fun x _ => all x⟩
    push Not at all
    obtain ⟨z,nz⟩ := all
    exact ⟨z,fun _ m => (nz m).elim⟩
  let f : S j → F := fun u => h y u
  have bad : ¬ Function.Injective f := by
    intro inj
    have := Fintype.card_le_of_injective f inj
    rw [Fintype.card_coe,p.size,ZMod.card] at this
    omega
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨u,v,e,n⟩ := bad
  refine ⟨u,u.property,v,v.property,fun he => n (Subtype.ext he),?_⟩
  by_cases m : h y i = 0
  · exact fun x => agree u v x (hy x m)
  exact extend_agreement (fun x k => agree u v x k) m e

variable [Fintype I]

theorem distinct_labels (rep : Formula Z h a b) (base : Base Z)
    (w : width Z = 3) (size : Fintype.card I ≤ 18) (pl : PlaneBound h 13) :
    Function.Injective (fun i => (LinearMap.proj i).comp h) := by
  intro i j eq
  by_contra ne
  obtain ⟨K,le,J,inst,c,S,ker,card,p,_⟩ := on_double rep base w size pl ne
    (fun x => DFunLike.congr_fun eq x)
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card J by omega)
  obtain ⟨l,nl⟩ := Fintype.exists_ne_of_one_lt_card (by omega) k
  obtain ⟨u,mu,v,_,uv,agree⟩ := p.duplicate le i ker k
  obtain ⟨L,sub,_,_,_,_,second,_,q,_⟩ := on_double rep base w size pl uv agree
  let x := Submodule.inclusion le (c k)
  let y := Submodule.inclusion le (c l)
  have nx : h x u ≠ 0 := (p.hit k u).mp mu
  have zy : h y u = 0 := of_not_not fun n => nl (p.unique ((p.hit l u).mpr n) mu)
  let t : L := ⟨y.val,(second y).mpr zy⟩
  have supp (m) : m ∈ S l ↔ (h.comp (Submodule.inclusion sub)) t m ≠ 0 := p.hit l m
  have zero (m) (hm : m ∈ S l) : h x m = 0 :=
    of_not_not fun n => nl (p.unique hm ((p.hit k m).mpr n))
  have all (m n) (hm : m ∈ S l) (hn : n ∈ S l) : ∀ z, h z m = h z n := by
    apply extend_agreement _ nx ((zero m hm).trans (zero n hn).symm)
    intro z hz
    exact q.four (p.size l) supp hm hn ⟨z.val,(second z).mpr hz⟩
  obtain ⟨r,mr,s,ms,rs,same⟩ := p.duplicate le i ker l
  obtain ⟨_,_,_,_,_,_,_,_,_,lim⟩ := on_double rep base w size pl rs same
  have bad := lim (S l) (fun m hm => all m r hm mr)
  rw [p.size] at bad
  omega
end

end Audit43.Binary.Twenty
end

-- Reduction
/-! Reduce to the five-dimensional square
with distinct nonzero labels. -/
noncomputable section
namespace Audit43.Binary.Twenty
open Module Costing

def DistinctSquare : Prop :=
  ∃ (J : Type) (_ : Fintype J) (Z : Space) (h : Z →ₗ[F] (J → F))
    (a b : M →ₗ[F] (J → F)), Base Z ∧ finrank F Z = 5 ∧ width Z = 3 ∧
      Fintype.card J ≤ 18 ∧ Formula Z h a b ∧ PlaneBound h 13 ∧
      (∀ i, ∃ z, h z i ≠ 0) ∧ Function.Injective (fun i => (LinearMap.proj i).comp h)

theorem distinct_square (sq : SquareCase) : DistinctSquare := by
  classical
  obtain ⟨I,inst,Z,h,a,b,base,w,n,rep,pl⟩ := sq
  obtain ⟨K,le,d⟩ := take_dim Z base.dim
  have both := base.four K le (by omega)
  have bk : Base K :=
    ⟨d.ge,le_antisymm ((height_mono le).trans_eq base.ht) both.2,
      fun L sub => base.four L (sub.trans le)⟩
  have wk := le_antisymm ((width_mono le).trans_eq w) both.1
  let r := h.comp (Submodule.inclusion le)
  let t := Finset.univ.filter fun i => ∃ z, r z i ≠ 0
  have sup : IsSupport r t := fun i => by simp [t]
  have nk : Fintype.card t ≤ 18 := (Fintype.card_coe t).le.trans ((Finset.card_le_univ t).trans n)
  have pk := keep_bound pl le sup
  have rk : Formula K r a b := fun z => rep (Submodule.inclusion le z)
  have sh := short_identity rk sup
  exact ⟨t,inferInstance,K,_,_,_,bk,d,wk,nk,sh,pk,fun i => (sup i).mp i.property,
    distinct_labels sh bk wk nk pk⟩

end Audit43.Binary.Twenty
end
