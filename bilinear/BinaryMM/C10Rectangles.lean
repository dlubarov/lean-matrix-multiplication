import BinaryMM.C09EquationPlanes

/-!
# 10. Scalar extension and products of words
-/

set_option autoImplicit false

-- RectExtension
/-! An information set of a binary code remains an information set over any
extension field. The reconstruction formula also identifies the words whose
restriction vanishes at all but one pivot. -/
noncomputable section
namespace Audit43.Binary.Eight.Rect
open Module Finset
open scoped Classical

variable (K : Type) [Field K] [Algebra F K] {S : Type} [Fintype S]

def extend (D : Submodule F (S → F)) : Submodule K (S → K) :=
  Submodule.span K ((fun d : S → F => fun i => algebraMap F K (d i)) '' (D : Set _))

theorem extended_pivots (D : Submodule F (S → F)) :
    ∃ (s : Finset S) (w : s → S → F), s.card = finrank F D ∧
      (∀ i, w i ∈ D) ∧ (∀ i j : s, w i j = if j = i then 1 else 0) ∧
      ∀ x ∈ extend K D, ∀ q, x q = ∑ i : s, x i * algebraMap F K (w i q) := by
  obtain ⟨s,-,sc,h⟩ := information D.subtype _ (all_detect D.injective_subtype)
  have one (i : s) : ∃ v : D, ∀ j : s, v.val j = if j = i then 1 else 0 := by
    obtain ⟨v,hv⟩ := h.2 (fun j => if j = i then 1 else 0)
    exact ⟨v,fun j => congrFun hv j⟩
  choose w hw using one
  refine ⟨s,fun i => (w i).val,sc,fun i => (w i).property,hw,?_⟩
  intro x hx q
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,hu,rfl⟩ := hv
    have eq : (⟨u,hu⟩ : D) = ∑ i : s, u i • w i := by
      apply h.1
      ext j
      simp [map_sum, Finset.sum_apply,hw]
    have e : u q = ∑ i : s, u i * (w i).val q := by
      simpa [map_sum, Finset.sum_apply] using congrFun (congrArg D.subtype eq) q
    simpa [map_sum] using congrArg (algebraMap F K) e
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, add_mul, sum_add_distrib, ← hx, ← hy]
  | smul a y _ hy => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, ← hy]

theorem extension_dim (D : Submodule F (S → F)) :
    finrank K (Submodule.span K ((fun d : S → F => fun i => algebraMap F K (d i)) ''
      (D : Set _))) = finrank F D := by
  obtain ⟨s,w,sc,hw,ew,rep⟩ := extended_pivots K D
  let E := extend K D
  have bij : Function.Bijective ((readAt s).comp E.subtype) := by
    refine ⟨?_,?_⟩
    · intro x y e
      apply Subtype.ext
      funext q
      rw [rep _ x.property q,rep _ y.property q]
      exact sum_congr rfl (fun i _ => congrArg (· * _) (congrFun e i))
    · intro v
      let z (i : s) : E := ⟨fun q => algebraMap F K (w i q),
        Submodule.subset_span ⟨w i,hw i,rfl⟩⟩
      refine ⟨∑ i, v i • z i,?_⟩
      ext j
      simp [z, map_sum, Finset.sum_apply,ew, apply_ite]
  have dim := (LinearEquiv.ofBijective _ bij).finrank_eq
  rw [finrank_pi,Fintype.card_coe,sc] at dim
  exact dim

end Audit43.Binary.Eight.Rect
end

-- GrowthStep
/-! Dimension increments for adjoining the image of a subspace. -/
noncomputable section
namespace Audit43.Growth
open Module

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

def step (V : Submodule K E) (a b c : E →ₗ[K] E) :=
  V ⊔ V.map a ⊔ V.map b ⊔ V.map c

def pure (V : Submodule K E) (a b c : E →ₗ[K] E) :=
  step V a b c ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c

variable {A B C : Submodule K E} {f g : E →ₗ[K] E}

private theorem image_dim (B : Submodule K E) (f : E →ₗ[K] E) :
    finrank K (B.map f) + finrank K (B ⊓ f.ker : Submodule K E) = finrank K B := by
  have e : (f.domRestrict B).ker.map B.subtype = B ⊓ f.ker := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_add_finrank_ker]

theorem increment (A B : Submodule K E) (f : E →ₗ[K] E) :
    finrank K (A ⊔ B.map f : Submodule K E) +
      finrank K (B ⊓ A.comap f : Submodule K E) = finrank K A + finrank K B := by
  have e : (B ⊓ A.comap f : Submodule K E).map f = A ⊓ B.map f := by
    ext x
    constructor
    · rintro ⟨y,⟨m,h⟩,rfl⟩
      exact ⟨h,⟨y,m,rfl⟩⟩
    rintro ⟨h,y,m,rfl⟩
    exact ⟨y,⟨m,h⟩,rfl⟩
  have z : B ⊓ A.comap f ⊓ f.ker = B ⊓ f.ker := by
    ext x
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    rintro ⟨h,n⟩
    exact ⟨⟨h,Submodule.mem_comap.mpr (by rw [LinearMap.mem_ker.mp n]; exact A.zero_mem)⟩,n⟩
  have t := image_dim (B ⊓ A.comap f) f
  rw [e,z] at t
  have := image_dim B f
  have := Submodule.finrank_sup_add_finrank_inf_eq A (B.map f)
  omega

theorem bound (inc : C ≤ B) (small : C.map f ≤ A) :
    finrank K (A ⊔ B.map f : Submodule K E) + finrank K C ≤ finrank K A + finrank K B := by
  rw [← increment A B f]
  exact Nat.add_le_add_left
    (Submodule.finrank_mono (le_inf inc (Submodule.map_le_iff_le_comap.mp small))) _

theorem tight (inc : C ≤ B) (small : C.map f ≤ A)
    (large : finrank K A + finrank K B ≤ finrank K (A ⊔ B.map f : Submodule K E) + finrank K C) :
    B ⊓ A.comap f = C := by
  symm
  apply Submodule.eq_of_le_of_finrank_le (le_inf inc (Submodule.map_le_iff_le_comap.mp small))
  have := increment A B f
  omega

omit [FiniteDimensional K E] in
theorem swap (h : Commute f g) (x : E) : f (g x) = g (f x) :=
  LinearMap.congr_fun h.eq x

omit [FiniteDimensional K E] in
theorem commute_map (h : Commute f g) (a : C.map g ≤ B) :
    (C.map f).map g ≤ B.map f := by
  rintro _ ⟨_,⟨x,m,rfl⟩,rfl⟩
  exact ⟨g x,a ⟨_,m,rfl⟩,swap h x⟩

omit [FiniteDimensional K E] in
theorem square_le (sub : B.map f ≤ A)
    (inside : C ≤ B ⊓ B.comap f) : C.map (f.comp f) ≤ A := by
  rintro _ ⟨x,m,rfl⟩
  exact sub ⟨f x,(inside m).2,rfl⟩

omit [FiniteDimensional K E] in
theorem sq_image (B : Submodule K E) (f : E →ₗ[K] E) :
    B.map (f.comp f) = (B.map f).map f := by
  ext x
  constructor
  · rintro ⟨y,m,rfl⟩
    exact ⟨_,⟨y,m,rfl⟩,rfl⟩
  rintro ⟨_,⟨y,m,rfl⟩,rfl⟩
  exact ⟨y,m,rfl⟩

theorem square_bound (sub : B.map f ≤ A) :
    finrank K (A ⊔ (B.map f).map f : Submodule K E) + finrank K B ≤
      finrank K A + finrank K (B ⊔ B.map f : Submodule K E) := by
  have t := bound (C:=B ⊓ B.comap f) (B:=B) inf_le_left (square_le sub le_rfl)
  rw [sq_image] at t
  have := increment B B f
  omega

end Audit43.Growth
end

noncomputable section
namespace Audit43.Binary.Eight.Rect
open Module
open scoped Classical

-- RectNormalize
/-! A linear combination nonzero on the joint support, and a basis for the normalized span. -/
section
variable {K S : Type} [Field K] [Fintype S]

theorem avoid [Infinite K] (x y : S → K) :
    ∃ a : K, ∀ i : S, (x + a • y) i = 0 → x i = 0 ∧ y i = 0 := by
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image (fun i : S => -x i / y i))
  refine ⟨a,fun i z => ?_⟩
  change x i + a * y i = 0 at z
  by_cases zero : y i = 0
  · exact ⟨by simpa [zero] using z,zero⟩
  have e : a = -x i / y i := (eq_div_iff zero).mpr (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans z))
  exact (ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)).elim

def pivot (X : Fin 4 → S → K) (a b c : K) :=
  X 0 + a • X 1 + b • X 2 + c • X 3

theorem pivot_exists [Infinite K] (X : Fin 4 → S → K)
    (active : ∀ i, ∃ j, X j i ≠ 0) :
    ∃ a b c : K, ∀ i : S, pivot X a b c i ≠ 0 := by
  obtain ⟨a,p⟩ := avoid (X 0) (X 1)
  obtain ⟨b,q⟩ := avoid (X 0 + a • X 1) (X 2)
  obtain ⟨c,r⟩ := avoid (X 0 + a • X 1 + b • X 2) (X 3)
  refine ⟨a,b,c,fun i z => ?_⟩
  obtain ⟨e,h3⟩ := r i z
  obtain ⟨f,h2⟩ := q i e
  obtain ⟨h0,h1⟩ := p i f
  obtain ⟨j,n⟩ := active i
  apply n
  fin_cases j <;> assumption

def times (x : S → K) : (S → K) →ₗ[K] (S → K) :=
  LinearMap.mulLeft K x

omit [Fintype S] in
theorem times_comm (x y : S → K) : Commute (times x) (times y) := by
  apply LinearMap.ext
  intro z
  change x * (y * z) = y * (x * z)
  exact mul_left_comm _ _ _

omit [Fintype S] in
theorem scale_sq [CharP K 2] (x y : S → K) (a : K) :
    (x + a • y)^2 = x^2 + a^2 • y^2 := by
  ext i
  simp only [Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [add_sq,show (2:K) = 0 by exact CharP.cast_eq_zero K 2,zero_mul,
    zero_mul,add_zero,mul_pow]

omit [Fintype S] in
theorem pivot_sq [CharP K 2] (X : Fin 4 → S → K) (a b c : K) :
    pivot X a b c ^ 2 = X 0^2 + a^2 • X 1^2 + b^2 • X 2^2 + c^2 • X 3^2 := by
  rw [pivot,scale_sq,scale_sq,scale_sq]

omit [Fintype S] in
theorem cancel_pivot {u : S → K} (hu : ∀ i, u i ≠ 0) (x y : S → K) :
    u * (x / u * y) = x * y := by
  ext i
  simp only [Pi.mul_apply,Pi.div_apply,← mul_assoc,mul_div_cancel₀ _ (hu i)]

omit [Fintype S] in
theorem cancel_square {u : S → K} (hu : ∀ i, u i ≠ 0) (x y : S → K) :
    u^2 * ((x / u)^2 * y) = x^2 * y := by
  rw [div_pow]
  exact cancel_pivot (u:=u^2) (fun i => by rw [Pi.pow_apply]; exact pow_ne_zero _ (hu i)) _ _
end

-- RectPure
/-! The first products cancel. The squared rows see the full output. -/
section
variable {K S : Type} [Field K] [Fintype S]

def normalStep (H : Submodule K (S → K)) (X : Fin 4 → S → K) (u : S → K) :=
  Growth.step H (times (X 1 / u)) (times (X 2 / u)) (times (X 3 / u))

def normalPure (H : Submodule K (S → K)) (X : Fin 4 → S → K) (u : S → K) :=
  Growth.pure H (times (X 1 / u)) (times (X 2 / u)) (times (X 3 / u))

variable {X B : Fin 4 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 4 → K)} {u : S → K} {a b c : K}

omit [Fintype S] in
theorem normal_inc (H : Submodule K (S → K)) (X : Fin 4 → S → K) (u : S → K) :
    H ≤ normalPure H X u := by
  unfold normalPure Growth.pure Growth.step
  exact le_sup_left.trans (le_sup_left.trans (le_sup_left.trans
    (le_sup_left.trans (le_sup_left.trans le_sup_left))))

omit [Fintype S] in
theorem mul_row [CharP K 2] {H : Submodule K (S → K)} (hu : ∀ i, pivot X a b c i ≠ 0)
    (j : Fin 4) {y : S → K} (hy : y ∈ H) :
    (X j / pivot X a b c)^2 * y ∈ normalPure H X (pivot X a b c) := by
  let u := pivot X a b c
  let T := normalPure H X u
  have inc : H ≤ T := normal_inc _ _ _
  have row (l : Fin 4) (p : (H.map (times (X l/u))).map (times (X l/u)) ≤ T) :
      (X l/u)^2*y ∈ T := by
    rw [sq,mul_assoc]
    exact p (Submodule.mem_map.mpr ⟨_,Submodule.mem_map.mpr ⟨y,hy,rfl⟩,rfl⟩)
  have m1 := row 1 (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have m2 := row 2 (le_sup_right.trans le_sup_left)
  have m3 := row 3 le_sup_right
  fin_cases j
  · have h0 : (X 0/u)^2*y + a^2 • ((X 1/u)^2*y) + b^2 • ((X 2/u)^2*y) +
        c^2 • ((X 3/u)^2*y) = y := by
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,Pi.pow_apply,Pi.mul_apply,Pi.div_apply,smul_eq_mul,div_pow]
      have he := congrFun (pivot_sq X a b c) i
      simp only [Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
      change (u i)^2 = _ at he
      have h := hu i
      change u i ≠ 0 at h
      field_simp
      rw [← he,mul_comm]
    have t3 := (T.add_mem_iff_left (T.smul_mem (c^2) m3)).mp
      (h0.symm ▸ inc hy : _ + c^2 • ((X 3/u)^2*y) ∈ T)
    have t2 := (T.add_mem_iff_left (T.smul_mem (b^2) m2)).mp t3
    exact (T.add_mem_iff_left (T.smul_mem (a^2) m1)).mp t2
  · exact m1
  · exact m2
  exact m3
end

-- RectRoom
/-! Count the available columns by projecting to one row or to all sixteen outputs. -/
section
variable {K S : Type} [Field K] [Fintype S]

abbrev Out16 (K : Type) := Fin 4 × Fin 4 → K

def words (D : Submodule K (S → K)) (B : Fin 4 → S → K) :=
  D ⊔ Submodule.span K (Set.range B)

omit [Fintype S] in
theorem words_mem (B : Fin 4 → S → K) (D : Submodule K (S → K)) (i : Fin 4) :
    B i ∈ words D B :=
  (show Submodule.span K (Set.range B) ≤ words D B from le_sup_right)
    (Submodule.subset_span (Set.mem_range_self i))

omit [Fintype S] in
theorem single_surjective {J E : Type} [Fintype J] [AddCommGroup E] [Module K E]
    [DecidableEq J] (A : E →ₗ[K] (J → K))
    (h : ∀ j : J, ∃ x, A x = Pi.single j 1) : Function.Surjective A := by
  choose f g using h
  intro y
  refine ⟨∑ j, y j • f j,?_⟩
  rw [map_sum]
  ext k
  simp [map_smul,g,Finset.sum_apply,Pi.single_apply]

theorem room_for_output {J : Type} [Fintype J] (A : (S → K) →ₗ[K] (J → K))
    (H : Submodule K (S → K)) (sur : Function.Surjective (A.domRestrict H)) :
    Fintype.card J + finrank K (H ⊓ A.ker : Submodule K (S → K)) = finrank K H := by
  have eq : (A.domRestrict H).ker.map H.subtype = H ⊓ A.ker := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact ⟨y.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  rw [← eq,Submodule.finrank_map_subtype_eq]
  have q := (A.domRestrict H).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi] at q

variable {X B : Fin 4 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 4 → K)} {u : S → K} {a b c : K}

theorem words_dim
    (zero : ∀ j, ∀ d ∈ D, P (X j^2*d) = 0)
    (paid : ∀ j k, P (X j^2 * B k) = Pi.single (j,k) 1) :
    finrank K D + 4 ≤ finrank K (words D B) := by
  let J : Out16 K →ₗ[K] (Fin 4 → K) :=
    LinearMap.pi fun k => LinearMap.proj (0,k)
  let A := J.comp (P.comp (times (X 0^2)))
  have sur : Function.Surjective (A.domRestrict (words D B)) := by
    apply single_surjective
    intro j
    refine ⟨⟨B j,words_mem B D j⟩,?_⟩
    change J (P (X 0^2*B j)) = _
    rw [paid]
    ext i
    simp [J,Pi.single_apply]
  have eq := room_for_output _ _ sur
  have inc : D ≤ (words D B ⊓ A.ker : Submodule K (S → K)) := by
    apply le_inf le_sup_left
    intro x m
    change J (P (X 0^2*x)) = 0
    rw [zero _ _ m,map_zero]
  rw [Fintype.card_fin] at eq
  have := Submodule.finrank_mono inc
  omega
end

-- RectCancel
/-! After normalization the first products lie in the kernel of a surjective map. -/
section
variable {K S : Type} [Field K] [Fintype S]

variable {X B : Fin 4 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 4 → K)} {u : S → K} {a b c : K}

omit [Fintype S] in
theorem null_words
    (zero : ∀ j, ∀ d ∈ D, P (X j*d) = 0)
    (cancel : ∀ j k, P (X j * B k) = 0)
    (j : Fin 4) : ∀ y ∈ words D B, P (X j*y) = 0 := by
  have h : words D B ≤ (P.comp (times (X j))).ker := by
    refine sup_le (fun d m => zero j d m) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k,rfl⟩
    exact cancel _ _
  exact fun _ m => h m

theorem step_dim
    (zero : ∀ j, ∀ d ∈ D, P (X j*d) = 0)
    (cancel : ∀ j k, P (X j * B k) = 0)
    (paid : ∀ j k, P (X j^2 * B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot X a b c i ≠ 0) :
    finrank K (normalStep (words D B) X (pivot X a b c)) + 16 ≤ Fintype.card S := by
  let u := pivot X a b c
  let A := P.comp (times u)
  have sur : Function.Surjective A := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨(X j^2 / u) * B k,?_⟩
    change P (u*(X j^2 / u * B k)) = _
    rw [cancel_pivot hu,paid]
  have d := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,Fintype.card_prod,
    Fintype.card_fin] at d
  have null := null_words zero cancel
  have main : words D B ≤ A.ker := by
    intro y m
    change P ((X 0 + a • X 1 + b • X 2 + c • X 3)*y) = 0
    simp only [add_mul,smul_mul_assoc,map_add,map_smul,null _ _ m,smul_zero,add_zero]
  have nxt (j : Fin 4) : (words D B).map (times (X j/u)) ≤ A.ker := by
    rintro _ ⟨y,m,rfl⟩
    change P (u*(X j/u*y)) = 0
    rw [cancel_pivot hu,null _ _ m]
  have inc : normalStep (words D B) X (pivot X a b c) ≤ A.ker :=
    sup_le (sup_le (sup_le main (nxt 1)) (nxt 2)) (nxt 3)
  have := Submodule.finrank_mono inc
  omega

omit [Fintype S] in
theorem pivot_blank [CharP K 2] (zero : ∀ j, ∀ d ∈ D, P (X j^2*d) = 0)
    (a b c : K) :
    D ≤ (P.comp (times (pivot X a b c ^ 2))).ker := by
  intro y m
  change P (pivot X a b c ^ 2 * y) = 0
  rw [pivot_sq]
  simp only [add_mul,smul_mul_assoc,map_add,map_smul,zero _ _ m,smul_zero,add_zero]
end

end Audit43.Binary.Eight.Rect
end

noncomputable section
namespace Audit43.Growth
open Module

-- GrowthTight
/-! The only dangerous increment sequence is 3,1,1. Equality in the mixed bound then forces an invariant hyperplane. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

variable {V V₁ V₂ W L : Submodule K E} {a b c : E →ₗ[K] E}

omit [FiniteDimensional K E] in
private theorem stable (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b)
    (inc : V ≤ V₁) (inc' : V₁ ≤ V₂) (inc'' : V₂ ≤ W) (cv : V.map c ≤ W)
    (ta : W ⊓ W.comap a = V)
    (lb : L = V ⊓ V₁.comap b) (lc : L = V ⊓ V₂.comap c)
    (cl : L.map c ≤ V₁) :
    L.map b ≤ V ⊔ L.map a ∧ L.map c ≤ V ⊔ L.map a := by
  have sub (x) (mx : x ∈ L) : b x ∈ V ⊔ L.map a ∧ c x ∈ V ⊔ L.map a := by
    have bx : b x ∈ V₁ := (show x ∈ V ⊓ V₁.comap b from lb ▸ mx).2
    have cx : c x ∈ V₁ := cl ⟨x,mx,rfl⟩
    rw [av] at bx cx
    obtain ⟨u,hu,_,⟨y,hy,rfl⟩,ey⟩ := Submodule.mem_sup.mp bx
    obtain ⟨v,hv,_,⟨z,hz,rfl⟩,ez⟩ := Submodule.mem_sup.mp cx
    have bsmall : V.map b ≤ V₂ := by rw [bv]; exact le_sup_right
    have by' : b z ∈ V₂ := bsmall ⟨z,hz,rfl⟩
    have dz : b z - c y ∈ V := by
      have q : b z - c y ∈ W := W.sub_mem (inc'' by') (cv ⟨y,hy,rfl⟩)
      have r : a (b z - c y) = c u - b v := by
        rw [map_sub,swap ab,swap ac,show a z = c x - v from eq_sub_of_add_eq'
          (by exact ez),show a y = b x - u from eq_sub_of_add_eq' (by exact ey),
          map_sub,map_sub,swap bc]
        abel
      have p : a (b z - c y) ∈ W := by
        rw [r]
        exact W.sub_mem (cv ⟨u,hu,rfl⟩) (inc'' (bsmall ⟨v,hv,rfl⟩))
      rw [← ta]
      exact ⟨q,p⟩
    have cy : c y ∈ V₂ := by
      have := V₂.sub_mem by' (inc' (inc dz))
      rwa [sub_sub_cancel] at this
    have yl : y ∈ L := lc.symm ▸ (show y ∈ V ⊓ V₂.comap c from ⟨hy,cy⟩)
    have bz : b z ∈ V₁ := by
      have := V₁.add_mem (inc dz) (cl ⟨y,yl,rfl⟩)
      rwa [sub_add_cancel] at this
    have zl : z ∈ L := lb.symm ▸ (show z ∈ V ⊓ V₁.comap b from ⟨hz,bz⟩)
    exact ⟨Submodule.mem_sup.mpr ⟨u,hu,_,⟨_,yl,rfl⟩,ey⟩,
      Submodule.mem_sup.mpr ⟨v,hv,_,⟨_,zl,rfl⟩,ez⟩⟩
  constructor
  · rintro _ ⟨x,m,rfl⟩
    exact (sub x m).1
  rintro _ ⟨x,m,rfl⟩
  exact (sub x m).2

omit [FiniteDimensional K E] in
private theorem shifted_square (ab : Commute a b) (av : V.map a ≤ W) (bv : V.map b ≤ W)
    (bl : L.map b ≤ V ⊔ L.map a) (bl' : L.map b ≤ V ⊔ V.map a) :
    L.map (b.comp b) ≤ W ⊔ (V.map a).map a := by
  rw [sq_image]
  apply le_trans (Submodule.map_mono bl)
  rw [Submodule.map_sup]
  refine sup_le (bv.trans le_sup_left) ?_
  apply le_trans (commute_map ab bl')
  rw [Submodule.map_sup]
  exact sup_le (av.trans le_sup_left) le_sup_right

theorem collapse (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (d₁ : finrank K V₁ = finrank K V + 3)
    (d₂ : finrank K V₂ = finrank K V₁ + 1)
    (d₃ : finrank K W = finrank K V₂ + 1)
    (ta : W ⊓ W.comap a = V)
    (tb : W ⊓ (W ⊔ W.map a : Submodule K E).comap b = V₁) :
    finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c : Submodule K E) ≤
      finrank K W + 5 := by
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bW : V.map b ≤ W := by
    apply le_trans _ inc''
    rw [bv]; exact le_sup_right
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  let L := V ⊓ V₁.comap b
  have l : L ≤ V := inf_le_left
  have dL : finrank K L + 1 = finrank K V := by
    have z := increment V₁ V b
    rw [← bv] at z
    change finrank K V₂ + finrank K L = finrank K V₁ + finrank K V at z
    omega
  have cl : L.map c ≤ V₁ := by
    have s : V₁.map c ≤ W ⊔ W.map a := by
      rw [av,Submodule.map_sup]
      exact sup_le (cW.trans le_sup_left) ((commute_map ac cW).trans le_sup_right)
    rintro _ ⟨x,m,rfl⟩
    rw [← tb]
    refine ⟨cW ⟨x,m.1,rfl⟩,Submodule.mem_comap.mpr ?_⟩
    rw [swap bc]
    exact s ⟨b x,m.2,rfl⟩
  have lc : L = V ⊓ V₂.comap c := by
    symm
    apply tight l (cl.trans inc')
    rw [← cv]
    omega
  obtain ⟨p,q⟩ := stable ab ac bc av bv inc inc' inc'' cW ta rfl lc cl
  have h := square_bound aW
  rw [← av] at h
  have s := bound l (shifted_square ab aW bW p (p.trans (sup_le_sup le_rfl
    (Submodule.map_mono l))))
  have z := bound l ((shifted_square ac aW cW q (q.trans (sup_le_sup le_rfl
    (Submodule.map_mono l)))).trans (le_sup_left (b:=(V.map b).map b)))
  rw [sq_image] at s z
  omega
end

-- GrowthOrder
/-! A greedy ordering bounds the three successive contributions of mixed products. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

variable {V V₁ V₂ W : Submodule K E} {a b c : E →ₗ[K] E}

private theorem small_first (aW : V.map a ≤ W) (bW : V.map b ≤ W) (cW : V.map c ≤ W)
    (ba : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (ca : finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (large : finrank K W + 7 <
      finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c : Submodule K E)) :
    finrank K V + 3 ≤ finrank K (V ⊔ V.map a : Submodule K E) := by
  have p := square_bound aW
  have q := square_bound (bW.trans (le_sup_left (b:=(V.map a).map a)))
  have z := square_bound (cW.trans
    ((le_sup_left (b:=(V.map a).map a)).trans (le_sup_left (b:=(V.map b).map b))))
  omega

private theorem ordered_core (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (av : V₁ = V ⊔ V.map a) (bv : V₂ = V₁ ⊔ V.map b) (cv : W = V₂ ⊔ V.map c)
    (ba : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K V₁)
    (ca : finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K V₁)
    (cb : finrank K (V₁ ⊔ V.map c : Submodule K E) ≤ finrank K V₂)
    (h : finrank K W ≤ finrank K V + 5) :
    finrank K (W ⊔ (V.map a).map a ⊔ (V.map b).map b ⊔ (V.map c).map c : Submodule K E) ≤
      finrank K W + 7 := by
  by_contra! large
  have inc : V ≤ V₁ := by rw [av]; exact le_sup_left
  have inc' : V₁ ≤ V₂ := by rw [bv]; exact le_sup_left
  have inc'' : V₂ ≤ W := by rw [cv]; exact le_sup_left
  have i : V ≤ W := inc.trans (inc'.trans inc'')
  have aW : V.map a ≤ W := by
    apply le_trans _ (inc'.trans inc'')
    rw [av]; exact le_sup_right
  have bW : V.map b ≤ W := by
    apply le_trans _ inc''
    rw [bv]; exact le_sup_right
  have cW : V.map c ≤ W := by rw [cv]; exact le_sup_right
  have ma : finrank K V + 3 ≤ finrank K V₁ := by
    rw [av] at ba ca ⊢
    exact small_first aW bW cW ba ca large
  have decr : finrank K W + finrank K V₁ ≤ finrank K V₂ + finrank K V₂ := by
    have z := Submodule.finrank_sup_add_finrank_inf_eq V₂ (V₁ ⊔ V.map c)
    rw [← sup_assoc,sup_eq_left.mpr inc',← cv] at z
    have l := Submodule.finrank_mono
      (le_inf inc' (le_sup_left (b:=V.map c)))
    omega
  have s : V₁.map b ≤ W ⊔ W.map a := by
    rw [av,Submodule.map_sup]
    exact sup_le (bW.trans le_sup_left) ((commute_map ab bW).trans le_sup_right)
  have t : V₂.map c ≤ W ⊔ W.map a ⊔ W.map b := by
    rw [bv,av,Submodule.map_sup,Submodule.map_sup]
    exact sup_le ((sup_le (cW.trans le_sup_left) ((commute_map ac cW).trans le_sup_right)).trans
      le_sup_left) ((commute_map bc cW).trans le_sup_right)
  have m := bound i aW
  have n := bound (inc'.trans inc'') s
  have o := bound inc'' t
  have r := Submodule.finrank_mono (sup_le_sup
    (sup_le_sup (sup_le_sup (le_refl W) (Submodule.map_mono (f:=a) aW))
      (Submodule.map_mono (f:=b) bW)) (Submodule.map_mono (f:=c) cW))
  have d₁ : finrank K V₁ = finrank K V + 3 := by omega
  have d₂ : finrank K V₂ = finrank K V₁ + 1 := by omega
  have d₃ : finrank K W = finrank K V₂ + 1 := by omega
  have ta := tight i aW (by omega)
  have tb := tight (inc'.trans inc'') s (by omega)
  have := collapse ab ac bc av bv cv d₁ d₂ d₃ ta tb
  omega

theorem ordered (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (ba : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (ca : finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (cb : finrank K (V ⊔ V.map a ⊔ V.map c : Submodule K E) ≤
      finrank K (V ⊔ V.map a ⊔ V.map b : Submodule K E))
    (h : finrank K (step V a b c) ≤ finrank K V + 5) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 7 :=
  ordered_core ab ac bc rfl rfl rfl ba ca cb h
end

-- Growth
/-! The pure-square growth bound for any three commuting endomorphisms. -/
section
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

variable {V : Submodule K E} {a b c : E →ₗ[K] E}

private theorem first (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (ba : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (ca : finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K (V ⊔ V.map a : Submodule K E))
    (h : finrank K (step V a b c) ≤ finrank K V + 5) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 7 := by
  rcases le_total (finrank K (V ⊔ V.map a ⊔ V.map c : Submodule K E))
    (finrank K (V ⊔ V.map a ⊔ V.map b : Submodule K E)) with e|e
  · exact ordered ab ac bc ba ca e h
  have s : step V a b c = step V a c b := sup_right_comm _ _ _
  have u : pure V a b c = pure V a c b := by rw [pure,pure,s]; exact sup_right_comm _ _ _
  rw [u,s]
  rw [s] at h
  exact ordered ac ab bc.symm ca ba e h

/-- If the first three images contribute at most five dimensions jointly,
    their squares add at most seven further dimensions. -/
theorem growth (V : Submodule K E) (a b c : E →ₗ[K] E)
    (ab : Commute a b) (ac : Commute a c) (bc : Commute b c)
    (h : finrank K (step V a b c) ≤ finrank K V + 5) :
    finrank K (pure V a b c) ≤ finrank K (step V a b c) + 7 := by
  have second
      (ab' : finrank K (V ⊔ V.map a : Submodule K E) ≤ finrank K (V ⊔ V.map b : Submodule K E))
      (cb' : finrank K (V ⊔ V.map c : Submodule K E) ≤ finrank K (V ⊔ V.map b : Submodule K E)) :
      finrank K (pure V a b c) ≤ finrank K (step V a b c) + 7 := by
    have s : step V a b c = step V b a c := by unfold step; rw [sup_right_comm V]
    have u : pure V a b c = pure V b a c := by
      rw [pure,pure,s,sup_right_comm (step V b a c)]
    rw [u,s]
    rw [s] at h
    exact first ab.symm bc ac ab' cb' h
  have third
      (ac' : finrank K (V ⊔ V.map a : Submodule K E) ≤ finrank K (V ⊔ V.map c : Submodule K E))
      (bc' : finrank K (V ⊔ V.map b : Submodule K E) ≤ finrank K (V ⊔ V.map c : Submodule K E)) :
      finrank K (pure V a b c) ≤ finrank K (step V a b c) + 7 := by
    have s : step V a b c = step V c a b := by
      unfold step
      rw [sup_right_comm (V ⊔ V.map a : Submodule K E),sup_right_comm V]
    have u : pure V a b c = pure V c a b := by
      rw [pure,pure,s,sup_right_comm (step V c a b ⊔ (V.map a).map a : Submodule K E),
        sup_right_comm (step V c a b)]
    rw [u,s]
    rw [s] at h
    exact first ac.symm bc.symm ab ac' bc' h
  rcases le_total (finrank K (V ⊔ V.map b : Submodule K E))
      (finrank K (V ⊔ V.map a : Submodule K E)) with e|e
  · rcases le_total (finrank K (V ⊔ V.map c : Submodule K E))
      (finrank K (V ⊔ V.map a : Submodule K E)) with z|z
    · exact first ab ac bc e z h
    exact third z (e.trans z)
  rcases le_total (finrank K (V ⊔ V.map c : Submodule K E))
      (finrank K (V ⊔ V.map b : Submodule K E)) with z|z
  · exact second e z
  exact third (e.trans z) z
end

end Audit43.Growth
end

-- RectTight
/-! The growth bound forces equality and preservation of the invisible code by every squared row. -/
noncomputable section
namespace Audit43.Binary.Eight.Rect
open Module
open scoped Classical

variable {K S : Type} [Field K] [Fintype S]

variable {X B : Fin 4 → S → K} {D : Submodule K (S → K)}
variable {P : (S → K) →ₗ[K] (Fin 4 × Fin 4 → K)} {u : S → K} {a b c : K}

theorem tight_support [CharP K 2]
    (zero : ∀ j, ∀ d ∈ D, P (X j*d) = 0)
    (square : ∀ j, ∀ d ∈ D, P (X j^2*d) = 0)
    (cancel : ∀ j k, P (X j*B k) = 0)
    (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot X a b c i ≠ 0)
    (lim : Fintype.card S ≤ finrank K D + 25) :
    finrank K D + 25 ≤ Fintype.card S ∧
      ∀ j, ∀ d ∈ D, (X j / pivot X a b c)^2 * d ∈ D := by
  let u := pivot X a b c
  let H := words D B
  let W := normalStep H X u
  let Z := normalPure H X u
  let A := P.comp (times (u^2))
  have upper : finrank K W + 16 ≤ Fintype.card S := step_dim zero cancel paid hu
  have lower : finrank K D + 4 ≤ finrank K H := words_dim square paid
  have gain : finrank K Z ≤ finrank K W + 7 := by
    have gap : finrank K W ≤ finrank K H + 5 := by omega
    exact Growth.growth H (times (X 1/u)) (times (X 2/u)) (times (X 3/u))
      (times_comm _ _) (times_comm _ _) (times_comm _ _) gap
  have sur : Function.Surjective (A.domRestrict Z) := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨⟨_,mul_row hu j (words_mem B D k)⟩,?_⟩
    change P (u^2 * ((X j/u)^2 * B k)) = _
    rw [cancel_square hu,paid]
  have room := room_for_output _ _ sur
  rw [Fintype.card_prod,Fintype.card_fin] at room
  have sub : D ≤ (Z ⊓ A.ker : Submodule K (S → K)) :=
    le_inf (le_sup_left.trans (normal_inc H X u)) (pivot_blank square a b c)
  have small := Submodule.finrank_mono sub
  have eq := Submodule.eq_of_le_of_finrank_le sub (by omega)
  refine ⟨by omega,?_⟩
  intro j d md
  apply eq.ge
  refine ⟨mul_row hu j ((show D ≤ H from le_sup_left) md),?_⟩
  change P (u^2 * ((X j/u)^2 * d)) = 0
  rw [cancel_square hu,square _ _ md]

end Audit43.Binary.Eight.Rect
end

noncomputable section
namespace Audit43.Binary.Eight.Rect
open Module Finset
open scoped Classical

-- RectDirection
/-! A line over the larger field meets the lifted binary labels in dimension at
most two. Two such lines account for at most nine coordinate positions. -/
section
variable {K : Type} [Field K] [Algebra F K]
variable {S : Type}

abbrev Label := (Fin 4 → F) × (Fin 4 → F)

def liftPair (t : K) : Label →ₗ[F] (Fin 4 → K) where
  toFun x := fun j => algebraMap F K (x.1 j) + t * algebraMap F K (x.2 j)
  map_add' x y := by
    ext j
    simp [mul_add,add_add_add_comm]
  map_smul' c x := by
    ext j
    simp [Algebra.smul_def,mul_add,mul_left_comm]

def lineCode (t : K) (v : Fin 4 → K) : Submodule F Label :=
  ((K ∙ v).restrictScalars F).comap (liftPair t)

variable [CharP K 2]

private theorem bit_coeff {t : K} (n : t ≠ 0) (h : t ≠ 1) (a b : F)
    (zero : algebraMap F K a + t * algebraMap F K b = 0) : a = 0 ∧ b = 0 := by
  have bit (r : F) : r = 0 ∨ r = 1 := by revert r; decide
  have nz : 1 + t ≠ 0 := fun e => h ((eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _))
  rcases bit a with rfl|rfl <;> rcases bit b with rfl|rfl <;> simp_all

theorem line_dim {t : K} (n : t ≠ 0) (h : t ≠ 1) (v : Fin 4 → K) :
    finrank F (lineCode t v) ≤ 2 := by
  have ex : ∃ j, v j = 0 → v = 0 := by
    by_cases zv : v = 0
    · exact ⟨0,fun _ => zv⟩
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp zv
      exact ⟨j,fun e => False.elim (hj e)⟩
  obtain ⟨j,hj⟩ := ex
  let read : Label →ₗ[F] F × F :=
    ((LinearMap.proj j).comp (LinearMap.fst F _ _)).prod
      ((LinearMap.proj j).comp (LinearMap.snd F _ _))
  have inj : Function.Injective (read.comp (lineCode t v).subtype) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change (x.val.1 j,x.val.2 j) = (0,0) at hx
    obtain ⟨ha,hb⟩ := Prod.mk.inj hx
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show liftPair t x.val ∈ K ∙ v from x.property)
    have z : c * v j = 0 := by
      change (c • v) j = 0
      rw [hc]
      simp [liftPair,ha,hb]
    have liftzero : liftPair t x.val = 0 := by
      rw [← hc]
      rcases mul_eq_zero.mp z with rfl|e
      · exact zero_smul _ _
      · simp [hj e]
    have both (i : Fin 4) := bit_coeff n h (x.val.1 i) (x.val.2 i) (congrFun liftzero i)
    exact Subtype.ext (Prod.ext (funext fun i => (both i).1) (funext fun i => (both i).2))
  simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj

def direction (t : K) (a b : Fin 4 → S → F) (u : S → K) (i : S) (j : Fin 4) : K :=
  (algebraMap F K (a j i) + t * algebraMap F K (b j i)) / u i

theorem two_lines {t : K} (n : t ≠ 0) (h : t ≠ 1) (a b : Fin 4 → S → F)
    (cSupp : ∀ (W : Submodule F Label) (T : Finset S), finrank F W ≤ 4 →
      (∀ i ∈ T, ((fun j => a j i),(fun j => b j i)) ∈ W) → T.card ≤ 9)
    (u : S → K) (hu : ∀ i, u i ≠ 0) (T : Finset S) (v w : Fin 4 → K)
    (union : ∀ i ∈ T, direction t a b u i = v ∨ direction t a b u i = w) : T.card ≤ 9 := by
  refine cSupp (lineCode t v ⊔ lineCode t w) T ?_ ?_
  · have d := Submodule.finrank_sup_add_finrank_inf_eq (lineCode t v) (lineCode t w)
    have dv := line_dim n h v
    have dw := line_dim n h w
    omega
  · intro i hi
    have mem : ((fun j => a j i),(fun j => b j i)) ∈ lineCode t (direction t a b u i) := by
      apply Submodule.mem_span_singleton.mpr
      refine ⟨u i, ?_⟩
      ext j
      simp only [direction,liftPair,Pi.smul_apply,smul_eq_mul,LinearMap.coe_mk,AddHom.coe_mk]
      exact mul_div_cancel₀ _ (hu i)
    rcases union i hi with ev|ew
    · rw [ev] at mem
      exact Submodule.mem_sup_left mem
    · rw [ew] at mem
      exact Submodule.mem_sup_right mem
end

-- RectTriples
/-! A pivot triple spans a three-dimensional subcode. Pair supports of size
at most nine and triple supports of size at least thirteen are incompatible
if every support lies in one fibre of a labelling whose two fibres always
cover at most nine positions. -/
section
variable {S : Type}

theorem triple_pivots [Fintype S] (D : Submodule F (S → F))
    (dSupp : ∀ (W : Submodule F (S → F)) (T : Finset S), W ≤ D → 3 ≤ finrank F W →
      (∀ x ∈ W, ∀ i ∉ T, x i = 0) → 13 ≤ T.card)
    {s : Finset S} (w : s → S → F) (hw : ∀ i, w i ∈ D)
    (ew : ∀ i j : s, w i j = if j = i then 1 else 0)
    (p q r : s) (hp : p ≠ q) (hq : p ≠ r) (hr : q ≠ r)
    (T : Finset S) (supp : ∀ j ∈ ({p,q,r} : Finset s), ∀ i ∉ T, w j i = 0) :
    13 ≤ T.card := by
  let U : Finset s := {p,q,r}
  let W := Submodule.span F (w '' (U : Set s))
  apply dSupp W
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,_,rfl⟩
    exact hw i
  · let f : W →ₗ[F] (U → F) := LinearMap.pi fun i =>
      (LinearMap.proj i.val.val).comp W.subtype
    let b (i : U) : W := ⟨w i,Submodule.subset_span ⟨i,i.property,rfl⟩⟩
    have onto : Function.Surjective f := by
      intro v
      refine ⟨∑ i, v i • b i,?_⟩
      ext j
      simp [f,map_sum,b,ew]
    have le := LinearMap.finrank_le_finrank_of_surjective onto
    rw [finrank_pi,Fintype.card_coe] at le
    simpa [U,hp,hq,hr] using le
  · intro x hx i hi
    have le : W ≤ (LinearMap.proj i : (S → F) →ₗ[F] F).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact LinearMap.mem_ker.mpr (supp j hj i hi)
    exact LinearMap.mem_ker.mp (le hx)

private theorem four_impossible (a b c d : ℕ) (ab : a+b ≤ 9) (ac : a+c ≤ 9) (ad : a+d ≤ 9)
    (bc : b+c ≤ 9) (bd : b+d ≤ 9) (cd : c+d ≤ 9)
    (abc : 13 ≤ a+b+c) (abd : 13 ≤ a+b+d) (acd : 13 ≤ a+c+d) (bcd : 13 ≤ b+c+d) :
    False := by
  by_cases p : 5 ≤ a <;> by_cases q : 5 ≤ b <;> omega

theorem incompatible_fibres {H : Type} (d : S → H) (f : Fin 7 → H) (U : Fin 7 → Finset S)
    (uniform : ∀ i, ∀ x ∈ U i, d x = f i)
    (upper : ∀ (T : Finset S) (v w : H), (∀ x ∈ T, d x = v ∨ d x = w) → T.card ≤ 9)
    (lower : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 13 ≤ (U i ∪ U j ∪ U k).card) : False := by
  have small (i j : Fin 7) (h : i ≠ j) : (U i).card + (U j).card ≤ 9 := by
    have dis : Disjoint (U i) (U j) := by
      apply disjoint_left.mpr
      intro x hx hy
      have eq : f j = f i := (uniform j x hy).symm.trans (uniform i x hx)
      obtain ⟨k,hk,hl⟩ : ∃ k : Fin 7, i ≠ k ∧ j ≠ k :=
        (by decide : ∀ a b : Fin 7, ∃ k, a ≠ k ∧ b ≠ k) i j
      have a := lower i j k h hk hl
      have b := upper (U i ∪ U j ∪ U k) (f i) (f k) (by
        intro y hy
        rcases mem_union.mp hy with hij|hk
        · rcases mem_union.mp hij with hi|hj
          · exact .inl (uniform i y hi)
          · exact .inl ((uniform j y hj).trans eq)
        · exact .inr (uniform k y hk))
      omega
    rw [← card_union_of_disjoint dis]
    refine upper _ (f i) (f j) ?_
    intro x hx
    exact (mem_union.mp hx).imp (uniform i x) (uniform j x)
  have large (i j k : Fin 7) (h : i ≠ j) (e : i ≠ k) (g : j ≠ k) :
      13 ≤ (U i).card + (U j).card + (U k).card := by
    have t := lower i j k h e g
    have a := card_union_le (U i) (U j)
    have b := card_union_le (U i ∪ U j) (U k)
    omega
  exact four_impossible _ _ _ _
    (small 0 1 (by decide)) (small 0 2 (by decide)) (small 0 3 (by decide))
    (small 1 2 (by decide)) (small 1 3 (by decide)) (small 2 3 (by decide))
    (large 0 1 2 (by decide) (by decide) (by decide))
    (large 0 1 3 (by decide) (by decide) (by decide))
    (large 0 2 3 (by decide) (by decide) (by decide))
    (large 1 2 3 (by decide) (by decide) (by decide))
end

-- RectStable
/-! The final stable case for the two-row rectangle. The argument uses only
the third support bound of the projected opposite code and the fourth
support bound of the given block, in restriction form. -/
section
variable {K : Type} [Field K] [Algebra F K] [CharP K 2]
variable {S : Type} [Fintype S]

theorem stable (D : Submodule F (S → F)) (dimD : finrank F D = 7)
    (dSupp : ∀ (W : Submodule F (S → F)) (T : Finset S), W ≤ D → 3 ≤ finrank F W →
      (∀ x ∈ W, ∀ i ∉ T, x i = 0) → 13 ≤ T.card)
    (a b : Fin 4 → S → F)
    (cSupp : ∀ (W : Submodule F ((Fin 4 → F) × (Fin 4 → F))) (T : Finset S),
      finrank F W ≤ 4 →
      (∀ i ∈ T, ((fun j => a j i),(fun j => b j i)) ∈ W) → T.card ≤ 9)
    (t : K) (n : t ≠ 0) (h : t ≠ 1) (u : S → K) (hu : ∀ i, u i ≠ 0)
    (stableD : ∀ (j : Fin 4) (d : S → F), d ∈ D →
      (fun i => ((algebraMap F K (a j i) + t * algebraMap F K (b j i)) / u i)^2 *
        algebraMap F K (d i)) ∈ Submodule.span K
          ((fun d : S → F => fun i => algebraMap F K (d i)) '' (D : Set _))) : False := by
  obtain ⟨s,w,sc,hw,ew,rep⟩ := extended_pivots K D
  let e : Fin 7 ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,sc,dimD])).symm
  let v := direction t a b u
  let U (i : Fin 7) := univ.filter (fun x => w (e i) x ≠ 0)
  refine incompatible_fibres v (fun i => v (e i)) U ?_ (two_lines n h a b cSupp u hu) ?_
  · intro i x hx
    have z := (mem_filter.mp hx).2
    ext j
    have eq := rep _ (stableD j _ (hw (e i))) x
    change v x j ^ 2 * algebraMap F K (w (e i) x) =
      ∑ k : s, (v k j ^ 2 * algebraMap F K (w (e i) k)) * algebraMap F K (w k x) at eq
    rw [sum_eq_single (e i)] at eq
    · rw [ew, ite_eq_left rfl, map_one,mul_one] at eq
      apply (frobenius K 2).injective
      exact mul_right_cancel₀ (show algebraMap F K (w (e i) x) ≠ 0 by simpa using z)
        eq
    · intro k _ ne
      rw [ew,ite_eq_right ne,map_zero,mul_zero,zero_mul]
    · simp
  · intro i j k hij hik hjk
    apply triple_pivots D dSupp w hw ew (e i) (e j) (e k)
      (e.injective.ne hij) (e.injective.ne hik) (e.injective.ne hjk)
    intro z hz x hx
    simp only [U,mem_union,mem_filter,mem_univ,true_and,not_or,not_not] at hx
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hx.1.1
    · exact hx.1.2
    · exact hx.2
end

end Audit43.Binary.Eight.Rect
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- IncidenceWindow
/-! The two common rulings of a square, with the pair bound separated from the counts. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

structure Window (a b c : M →ₗ[F] (I → F)) (u v t : V) (D : Finset M) : Prop where
  setup : Setup a b c u v
  point : t ≠ 0
  tests : ∀ x ∈ D, x ∈ neighbour b c u v ∧ rk x = 3 ∧ mv x t = 0
  pair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ s : Finset I,
    onSet s (c x) → onSet s (c y) → 22 ≤ s.card

abbrev partners (a c : M →ₗ[F] (I → F)) (t : V) (x : M) :=
  hidden (a.comp transpose4) c t x

abbrev rankA (a c : M →ₗ[F] (I → F)) (t : V) (x : M) :=
  finrank F (partners a c t x)

abbrev extras (b c : M →ₗ[F] (I → F)) (u : V) (x : M) :=
  if 2 ≤ finrank F (hidden b c u x) then (1 : ℤ) else 0

abbrev mates (a c : M →ₗ[F] (I → F)) (t : V) (D : Finset M) (w : V) :=
  D.filter (fun x => w ∈ partners a c t x)

def counts (a c : M →ₗ[F] (I → F)) (t : V) (D : Finset M) (w : V) : ℤ :=
  (mates a c t D w).card

def degree (a c : M →ₗ[F] (I → F)) (t : V) (x : M) : ℤ :=
  ((dirs V).filter (fun w => w ∈ partners a c t x)).card

theorem degree_eq (a c : M →ₗ[F] (I → F)) (t : V) (x : M) :
    degree a c t x + 1 = 2 ^ rankA a c t x := by
  let K := partners a c t x
  let A := Finset.univ.filter fun w => w ∈ K
  have z : (0 : V) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,K.zero_mem⟩
  have eq : (dirs V).filter (fun w => w ∈ K) = A.erase 0 := by
    ext w
    simp [A,dirs]
  have d : A.card = 2 ^ finrank F K := by rw [← cardF K,Fintype.card_subtype]
  unfold degree
  rw [eq,← Nat.cast_add_one,Finset.card_erase_add_one z,d,Nat.cast_pow,Nat.cast_ofNat]

theorem total_eq (a c : M →ₗ[F] (I → F)) (t : V) (D : Finset M) :
    ∑ w ∈ dirs V, counts a c t D w = ∑ x ∈ D, degree a c t x := by
  simp only [counts,mates,degree,← Finset.sum_boole]
  rw [Finset.sum_comm]

theorem left_charge (a c : M →ₗ[F] (I → F)) (m : mv x t = 0) :
    4 ≤ charge a (lineOf x) (supp c x) + rankA a c t x := by
  let K := lineOf x
  have mu : t ∈ orth K := by
    apply mem_orth.mpr
    intro y hy
    rcases on_line hy with rfl|rfl
    · ext; simp [mv]
    exact m
  let L := ruled (a.comp transpose4) t (supp c x)
  let g := (readAt (supp c x)).comp (a.comp (pack K))
  have sub : L.range ≤ g.range := by
    rintro _ ⟨y,rfl⟩
    let z := fun i => y i • (⟨t,mu⟩ : orth K)
    exact ⟨z,rfl⟩
  have d := L.finrank_range_add_finrank_ker
  rw [vdim] at d
  exact d.symm.le.trans (Nat.add_le_add (Submodule.finrank_mono sub) le_rfl)

namespace Window
variable (g : Window a b c u v t D)
include g

theorem pointwise (m : x ∈ D) :
    15 ≤ weight c x ∧ rankA a c t x ≤ 4 ∧
    19 ≤ (weight c x : ℤ) + rankA a c t x + extras b c u x := by
  obtain ⟨mem,r,k⟩ := g.tests x m
  have z := g.setup.room mem
  have p := g.setup.mask_bound mem
  have q := left_charge a c k
  have l := pay_pair g.setup.exact (support c x) (flat (lineOf x))
  change 4 * rk x + _ + _ ≤ (supp c x).card at l
  rw [r] at l
  have hi := (g.setup.high mem r).1
  have d : rankA a c t x ≤ 4 := (Submodule.finrank_le _).trans vdim.le
  refine ⟨hi,d,?_⟩
  unfold extras
  dsimp only at z
  unfold weight at *
  split <;> omega

end Window
end

-- PlaneLoss
/-! Only one invertible can avoid each plane. Count both nonzero representatives of a quotient direction. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

namespace Window
variable (g : Window a b c u v t D)
include g

theorem plane_count {r : M →ₗ[F] (I → F)} {h : V}
    (lo : Lower (r.comp (ruling h)) 2 23) (nw : w ≠ 0) (sub : E ⊆ D)
    (all : ∀ x ∈ E, w ∈ hidden r c h x) :
    (∑ x ∈ E, (((directions w).filter fun z => z ∈ hidden r c h x).card : ℤ)) ≤ 14 := by
  have one (z : V) (mem : z ∈ directions w) :
      (∑ x ∈ E, if z ∈ hidden r c h x then (1:ℤ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    suffices (E.filter fun x => z ∈ hidden r c h x).card ≤ 1 from by exact_mod_cast this
    apply Finset.card_le_one.mpr
    intro x mx y my
    obtain ⟨ex,zx⟩ := Finset.mem_filter.mp mx
    obtain ⟨ey,zy⟩ := Finset.mem_filter.mp my
    by_contra ne
    let s := supp c x ∪ supp c y
    have hit : 22 ≤ s.card :=
      g.pair x (sub ex) y (sub ey) ne s
        (fun _ o => miss (fun k => o (Finset.mem_union_left _ k)))
        (fun _ o => miss (fun k => o (Finset.mem_union_right _ k)))
    have out (d : V) (p : d ∈ hidden r c h x) (q : d ∈ hidden r c h y) :
        onSet sᶜ ((r.comp (ruling h)) d) := by
      intro i n
      rcases Finset.mem_union.mp (show i ∈ s by simpa using n) with l|l
      · exact congrFun (LinearMap.mem_ker.mp p) ⟨i,l⟩
      exact congrFun (LinearMap.mem_ker.mp q) ⟨i,l⟩
    obtain ⟨ne',mz⟩ := Finset.mem_erase.mp mem
    have bd := pair_plane lo nw (Finset.mem_erase.mp mz).1 ne'.symm
      (out w (all _ ex) (all _ ey)) (out z zx zy)
    rw [Finset.card_compl] at bd
    have n := g.setup.card
    omega
  have z := Finset.sum_le_sum one
  rw [Finset.sum_comm,Finset.sum_const,direction_count nw,nsmul_eq_mul] at z
  simpa only [Finset.sum_boole, Nat.cast_ofNat, mul_one] using z

theorem seven (sub : E ⊆ D) : (∑ x ∈ E, extras b c u x) ≤ 7 := by
  have hi := g.plane_count (g.setup.pb u g.setup.row).1.1 g.setup.col sub
    (fun x m => Setup.contains (g.tests x (sub m)).1)
  have point (x : M) (_ : x ∈ E) :
      2 * extras b c u x ≤ (((directions v).filter fun z => z ∈ hidden b c u x).card : ℤ) := by
    unfold extras
    split
    · next h => simpa using (show (2:ℤ) ≤
        (((directions v).filter fun z => z ∈ hidden b c u x).card : ℤ) by
          exact_mod_cast hidden_count x c b u v h)
    simp
  have y := (Finset.sum_le_sum point).trans hi
  rw [← Finset.mul_sum] at y
  omega

theorem fourteen (nw : w ≠ 0) (sub : E ⊆ D) (all : ∀ x ∈ E, w ∈ partners a c t x) :
    18 * (E.card : ℤ) - 14 ≤ ∑ x ∈ E, (weight c x : ℤ) := by
  let f := fun x => (((directions w).filter fun z => z ∈ partners a c t x).card : ℤ)
  have cap : ∑ x ∈ E, f x ≤ 14 := g.plane_count
    (flip_profile g.setup.pa t g.point).1.1 nw sub all
  have point (x : M) (m : x ∈ E) :
      36 ≤ 2 * (weight c x : ℤ) + f x + 2 * extras b c u x := by
    obtain ⟨_,lim,h⟩ := g.pointwise (sub m)
    have eq := degree_eq a c t x
    have d : degree a c t x ≤ f x + 1 := by
      let P := (dirs V).filter fun z => z ∈ partners a c t x
      have e : (directions w).filter (fun z => z ∈ partners a c t x) = P.erase w := by
        ext i; simp [directions,P,dirs,and_assoc]
      unfold f
      rw [e]
      have k := Finset.pred_card_le_card_erase (s:=P) (a:=w)
      change (P.card : ℤ) ≤ _
      omega
    interval_cases k : rankA a c t x <;> norm_num at eq <;> omega
  have s := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at s
  have o := g.seven sub
  omega

end Window
end

-- SevenTurns
/-! A cubic recurrence covers all seven nonzero vectors of a binary three-space. -/
section
variable {X : Type} [AddCommGroup X] [Module F X] {q : X → F}

def bonus (q : X → F) (p : X →ₗ[F] F) (x : X) : ℤ :=
  if q x = p x then 1 else 0

theorem seven_sum (a : Quadratic q) (p : X →ₗ[F] F) (x y z : X) :
    1 ≤ bonus q p x + bonus q p y + bonus q p z +
      bonus q p (x+y) + bonus q p (y+z) + bonus q p (x+y+z) + bonus q p (x+z) := by
  have none (i : X) (h : q i ≠ p i) : q i + p i = 1 :=
    (binary_scalar _).resolve_left fun e => h ((add_zero_iff _ _).mp e)
  have pos (i : X) : 0 ≤ bonus q p i := by unfold bonus; split <;> decide
  have miss (i : X) (h : bonus q p i < 1) : q i + p i = 1 := by
    apply none
    intro e
    simp [bonus,e] at h
  by_contra! bad
  have u := pos x
  have v := pos y
  have w := pos z
  have l := pos (x+y)
  have r := pos (y+z)
  have s := pos (x+y+z)
  have t := pos (x+z)
  have e : q (x+y+z) + p (x+y+z) =
      (q (x+y) + p (x+y)) + (q (x+z) + p (x+z)) + (q (y+z) + p (y+z)) +
      (q x + p x) + (q y + p y) + (q z + p z) := by
    simp only [a.shift,map_add]
    generalize q x = c, q y = d, q z = e, a.diff y x = f, a.diff z x = g,
      a.diff z y = h, p x = i, p y = j, p z = k
    ring_nf
    simp [show (3:F)=1 by decide]
  rw [miss _ (show bonus q p (x+y+z) < 1 by omega),
      miss _ (show bonus q p (x+y) < 1 by omega),miss _ (show bonus q p (x+z) < 1 by omega),
      miss _ (show bonus q p (y+z) < 1 by omega),miss _ (show bonus q p x < 1 by omega),
      miss _ (show bonus q p y < 1 by omega),miss _ (show bonus q p z < 1 by omega)] at e
  exact (by decide : (1:F) ≠ 1+1+1+1+1+1) e

theorem seven_turns (S : Finset X) (a : Quadratic q) (p : X →ₗ[F] F) (T : X → X)
    (cubic : ∀ x ∈ S, T (T (T x)) = x + T x)
    (into : ∀ x ∈ S, T x ∈ S) (inj : Set.InjOn T S) :
    (S.card : ℤ) ≤ 7 * ∑ x ∈ S, bonus q p x := by
  have perm (f : X → ℤ) : ∑ x ∈ S, f (T x) = ∑ x ∈ S, f x := by
    have eq : S.image T = S := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr into) (Finset.card_image_of_injOn inj).ge
    exact (Finset.sum_image inj).symm.trans (congrArg (fun s => ∑ x ∈ s, f x) eq)
  let f := bonus q p
  have lo (x) (m : x ∈ S) : 1 ≤ f x + f (T x) + f (T (T x)) + f (T (T (T x))) +
      f (T (T (T (T x)))) + f (T (T (T (T (T x))))) + f (T (T (T (T (T (T x)))))) := by
    have m1 := into _ m
    have m2 := into _ m1
    have m3 := into _ m2
    rw [cubic _ m3,cubic _ m2,cubic _ m1,cubic _ m]
    have u : T (T x) + (x + T x) = x + T x + T (T x) := add_comm _ _
    have v : x + T x + (T x + T (T x)) = x + T (T x) := by
      rw [← add_assoc,add_assoc x,twice,add_zero]
    rw [u,v]
    exact seven_sum a p x (T x) (T (T x))
  have h := Finset.sum_le_sum lo
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_add_distrib] at h
  rw [perm (fun x => f (T (T (T (T (T x)))))),perm (fun x => f (T (T (T (T x))))),
      perm (fun x => f (T (T (T x)))),perm (fun x => f (T (T x))),perm (fun x => f (T x)),
      perm f] at h
  unfold f at h
  omega
end

end Audit43.Binary.Eight.Block
end

-- CubicSquare
/-! A basis shift on the domain supplies the seven choices without constructing an extension field. -/
noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo

variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

abbrev Trip := Fin 3 → F

def shift3 : Trip →ₗ[F] Trip where
  toFun x := ![x 1, x 2, x 0 + x 1]
  map_add' x y := by ext i; fin_cases i <;> simp; abel
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_add]

theorem shift3_cube (x : Trip) : shift3 (shift3 (shift3 x)) = x + shift3 x := by
  ext i
  fin_cases i <;> rfl

theorem get_turn (d : finrank F X = 3) :
    ∃ L : MatL X X, (∀ x, L (L (L x)) = x + L x) ∧ Function.Surjective L := by
  let e : X ≃ₗ[F] Trip := LinearEquiv.ofFinrankEq X Trip (by simpa [Trip] using d)
  let L := e.symm.toLinearMap.comp (shift3.comp e.toLinearMap)
  have cube (x) : L (L (L x)) = x + L x := by
    apply e.injective
    simpa [L] using shift3_cube (e x)
  refine ⟨L,cube,fun x => ⟨L (L x) + x,?_⟩⟩
  rw [map_add,cube,add_assoc,twice,add_zero]

variable [Fintype (MatL X Y)]

def omega3 (X Y : Type) [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [Fintype (MatL X Y)] := Finset.univ.filter fun A : MatL X Y => rho A = 3

omit [FiniteDimensional F Y] in
theorem turn_bound (d : finrank F X = 3) {q : MatL X Y → F} (a : Quadratic q)
    (p : Geo.D (MatL X Y)) :
    ((omega3 X Y).card : ℤ) ≤ 7 * ∑ x ∈ omega3 X Y, bonus q p x := by
  obtain ⟨L,cube,sur⟩ := get_turn d
  apply seven_turns _ a p (fun A => A.comp L)
  · intro A _
    apply LinearMap.ext
    intro x
    change A (L (L (L x))) = A x + A (L x)
    rw [cube,map_add]
  · intro A h
    have eq : rho (A.comp L) = rho A := by
      unfold rho
      rw [LinearMap.range_comp_of_range_eq_top A (LinearMap.range_eq_top.mpr sur)]
    simpa only [omega3,Finset.mem_filter,Finset.mem_univ,eq] using h
  intro A _ B _ e
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := sur x
  exact DFunLike.congr_fun e y

end Audit43.Binary.Eight.Block
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- Agreement
/-! Compare agreement of the two parity bits with the actual disjoint dimensions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

abbrev saved (c : M →ₗ[F] (I → F)) (x : M) := bonus (quadBit c) (parity c) x

theorem wmass (c : M →ₗ[F] (I → F)) (x : M) : weight c x = mass (c x) := by
  simp only [mass,one,Finset.sum_boole,Nat.cast_id]; rfl

theorem parity_w (c : M →ₗ[F] (I → F)) (x : M) :
    (parity c x).val = weight c x % 2 ∧
    (quadBit c x).val = ((weight c x + 1) / 2) % 2 := by
  rw [wmass,← parity_cast,quadBit]
  simp only [ZMod.val_natCast, and_self]

theorem saved_le (c : M →ₗ[F] (I → F)) (x : M) :
    saved c x ≤ 1 ∧ (weight c x = 15 ∨ weight c x = 18 ∨ weight c x = 19 → saved c x = 0) := by
  unfold saved bonus
  split
  · next e =>
    refine ⟨le_rfl,?_⟩
    have k := congrArg ZMod.val e
    have d := parity_w c x
    omega
  exact ⟨by decide,fun _ => rfl⟩

def gain (c : M →ₗ[F] (I → F)) (D : Finset M) :=
  ∑ x ∈ D, (19 - (weight c x : ℤ))

namespace Window
variable (g : Window a b c u v t D)
include g

theorem surplus (m : x ∈ D) :
    19 - (weight c x : ℤ) + saved c x ≤ 2 * extras b c u x + degree a c t x := by
  obtain ⟨lo,lim,h⟩ := g.pointwise m
  have d := degree_eq a c t x
  obtain ⟨k,r⟩ := saved_le c x
  have nc : 0 ≤ degree a c t x := Int.natCast_nonneg _
  have e : 0 ≤ extras b c u x ∧ extras b c u x ≤ 1 := by
    unfold extras; split <;> decide
  interval_cases l : rankA a c t x <;> norm_num at d <;> omega

theorem lower (enough : 24 ≤ ∑ x ∈ D, saved c x) :
    gain c D + 10 ≤ ∑ w ∈ dirs V, counts a c t D w := by
  have h := Finset.sum_le_sum (fun x m => g.surplus m)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have k := g.seven (Finset.Subset.refl _)
  rw [total_eq]
  unfold gain
  omega

theorem paid (m : x ∈ D) (nw : w ≠ 0) :
    19 - (weight c x : ℤ) ≤ extras b c u x + degree a c t x ∧
    (w ∈ partners a c t x → 1 ≤ degree a c t x) := by
  obtain ⟨lo,lim,h⟩ := g.pointwise m
  have d := degree_eq a c t x
  constructor
  · interval_cases l : rankA a c t x <;> norm_num at d <;> omega
  intro h
  have u : 0 < ((dirs V).filter (fun z => z ∈ partners a c t x)).card :=
    Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨mem_dirs.mpr nw,h⟩⟩
  unfold degree
  omega

end Window
end

-- SingleLoss
/-! Keep one column and charge agreement or disagreement to the other incidences. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

def debit (h : M →ₗ[F] F) (x : M) : ℤ := if h x = 0 then 1 else 0

def toll (c : M →ₗ[F] (I → F)) (D : Finset M) (h : M →ₗ[F] F) (x : M) : ℤ :=
  if ∀ y ∈ D, parity c y = h y then 2 * saved c x else (one ((parity c + h) x) : ℤ)

theorem toll_bound (c : M →ₗ[F] (I → F)) (D : Finset M) (h : M →ₗ[F] F)
    (m : x ∈ D) {k : ℤ} (nonneg : 0 ≤ k)
    (short : 19 - (weight c x : ℤ) ≤ debit h x + k) :
    19 - (weight c x : ℤ) + toll c D h x ≤ debit h x + 2*k := by
  have z0 : (0:F).val = 0 := by decide
  have z1 : (1:F).val = 1 := by decide
  have p := (parity_w c x).1
  have r := saved_le c x
  unfold toll
  split
  · next eq =>
    rw [eq _ m] at p
    unfold debit at *
    rcases binary_scalar (h x) with e|e <;> rw [e] at short p ⊢ <;>
      simp only [z0,z1] at p <;> simp only [ite_true,one_ne_zero,ite_false] at short ⊢ <;> omega
  unfold debit at *
  simp only [LinearMap.add_apply]
  rcases binary_scalar (h x) with he|he <;>
    rcases binary_scalar (parity c x) with pe|pe <;>
      rw [he] at short <;> rw [pe] at p <;> rw [he,pe] <;>
      simp only [z0,z1] at p <;> simp [one,show (1:F)+1=0 by decide] at short ⊢ <;> omega

namespace Window
variable (g : Window a b c u v t D)
include g

theorem other_count (nw : w ≠ 0) (h : M →ₗ[F] F)
    (vanish : ∀ x ∈ D, w ∈ partners a c t x → h x = 0)
    (debt : ∑ x ∈ D, debit h x ≤ gain c D)
    (save : 24 ≤ ∑ x ∈ D, saved c x)
    (different : (¬ ∀ x ∈ D, parity c x = h x) →
      48 ≤ ∑ x ∈ D, (one ((parity c + h) x) : ℤ)) :
    counts a c t D w + 17 ≤ ∑ z ∈ dirs V, counts a c t D z := by
  have enough : 48 ≤ ∑ x ∈ D, toll c D h x := by
    unfold toll
    by_cases e : ∀ y ∈ D, parity c y = h y
    · simp only [ite_eq_left e,← Finset.mul_sum]; omega
    simp only [ite_eq_right e]
    exact different e
  let d : M → ℤ := fun x => if w ∈ partners a c t x then 1 else 0
  have each (x : M) (m : x ∈ D) : 19 - (weight c x : ℤ) + toll c D h x ≤
      debit h x + 2*(extras b c u x + degree a c t x - d x) := by
    obtain ⟨p,q⟩ := g.paid m nw
    have z : 0 ≤ extras b c u x := by unfold extras; split <;> decide
    have k : 0 ≤ degree a c t x := Int.natCast_nonneg _
    apply toll_bound _ _ _ m
    · unfold d; split
      · next h => have := q h; omega
      omega
    unfold d
    by_cases e : w ∈ partners a c t x
    · rw [ite_eq_left e,debit,ite_eq_left (vanish _ m e)]
      omega
    rw [ite_eq_right e,debit]
    split <;> omega
  have sum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib] at sum
  have hit : ∑ x ∈ D, d x = counts a c t D w := by
    rw [counts,mates]
    simp only [d,Finset.sum_boole]
  have fe := g.seven (Finset.Subset.refl _)
  rw [total_eq]
  unfold gain at debt
  rw [Finset.sum_sub_distrib] at debt
  omega

end Window
end

end Audit43.Binary.Eight.Block
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo

-- OrbitMass
/-! The rank-three transform and parity count on the actual image of a square. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable [Fintype (MatL X Y)] {j : MatL (MatL X Y) M}
variable (nx : finrank F X = 3) (ny : finrank F Y = 3)

def invertibles (j : MatL (MatL X Y) M) := (omega3 X Y).image j

def colRank (j : MatL (MatL X Y) M) (l : Geo.D M) := rho (pull (l.comp j))

include nx ny in
theorem on_invertibles (l : Geo.D (MatL X Y)) :
    bias (omega3 X Y) l = Rect.square (dr l ny.le) := by
  rw [← three_three l nx ny]
  simp only [bias,omega3,walsh,layer,ite_mul,one_mul,zero_mul,Finset.sum_filter]

include nx ny in
theorem omega_size : (omega3 X Y).card = 168 := by
  have r := on_invertibles nx ny 0
  rw [(dr_zero _ _).mpr rfl] at r
  simp [bias,sign,Rect.square] at r
  omega

include nx ny in
theorem orbit_size (inj : Function.Injective j) : (invertibles j).card = 168 := by
  rw [invertibles,Finset.card_image_of_injective _ inj,omega_size nx ny]

def record (S : Finset M) (l : Geo.D M) : ℤ := ∑ x ∈ S, (one (l x) : ℤ)

include nx ny in
theorem record_table (inj : Function.Injective j) (l : Geo.D M) :
    let r := colRank j l
    let b := record (invertibles j) l
    (r = 0 ∧ b = 0) ∨ (r = 1 ∧ b = 96) ∨ (r = 2 ∧ b = 80) ∨ (r = 3 ∧ b = 88) := by
  have e := on_invertibles nx ny (l.comp j)
  rw [bias_count,omega_size nx ny] at e
  have hits : record (invertibles j) l =
      (((omega3 X Y).filter fun x => (l.comp j) x = 1).card : ℤ) := by
    rw [record,invertibles,Finset.sum_image inj.injOn]
    simp only [LinearMap.comp_apply,one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_boole]
  dsimp only
  rw [hits]
  have tag : colRank j l = (dr (l.comp j) ny.le).val := rfl
  rw [tag]
  generalize dr (l.comp j) ny.le = r at *
  generalize ((omega3 X Y).filter fun x => (l.comp j) x = 1).card = b at *
  rcases four_ranks r with h|h|h|h <;> subst r <;> norm_num [Rect.square] at e ⊢ <;> omega

include nx ny in
theorem disagree (inj : Function.Injective j) (p h : Geo.D M)
    (n : ¬ ∀ x ∈ invertibles j, p x = h x) : 48 ≤ record (invertibles j) (p+h) := by
  rcases record_table nx ny inj (p+h) with h'|h'|h'|h'
  · have eq : (p+h).comp j = 0 := (pull_zero _).mp ((rho_zero _).mp h'.1)
    exfalso; apply n
    intro x m
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
    exact (add_zero_iff _ _).mp (DFunLike.congr_fun eq y)
  all_goals omega

variable {I : Type} [Fintype I]
include nx ny in
theorem orbit_saved (inj : Function.Injective j) (c : M →ₗ[F] (I → F)) :
    24 ≤ ∑ x ∈ invertibles j, saved c x := by
  have count := turn_bound nx (paddedQuadratic (c.comp j)) (parity (c.comp j))
  rw [omega_size nx ny] at count
  rw [invertibles,Finset.sum_image inj.injOn]
  change 24 ≤ ∑ x ∈ omega3 X Y, bonus (quadBit (c.comp j)) (parity (c.comp j)) x
  omega
end

-- SliceSupport
/-! Every three-dimensional linear family of rank-one tests occupies at least 27 positions. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

theorem two_members (P : Submodule F X) (sz : finrank F P = 2) :
    ∃ x y : P, x.val ≠ 0 ∧ y.val ≠ 0 ∧ x.val ≠ y.val := by
  obtain ⟨_,_⟩ := binary_size P
  have e := pts_count (X:=P)
  rw [sz] at e
  obtain ⟨x,h⟩ := Finset.card_pos.mp (show 0 < (pts P).card by omega)
  obtain ⟨y,m,n⟩ := Finset.exists_mem_ne (show 1 < (pts P).card by omega) x
  exact ⟨x,y,fun k => mem_pts.mp h (Subtype.ext k),fun k => mem_pts.mp m (Subtype.ext k),
    fun k => n (Subtype.ext k.symm)⟩

omit [Fintype I] in
theorem rank_one_plane (pc : Profile23 c) (j : MatL X M)
    (one : ∀ x, x ≠ 0 → rk (j x) = 1) : Lower (c.comp j) 2 23 := by
  intro P dim s fit
  obtain ⟨x,y,h,k,n⟩ := two_members P dim
  have r := one (x.val+y.val) ((add_zero_iff _ _).not.mpr n)
  rw [map_add] at r
  have mx : onSet s (c (j x.val)) := fit x
  have my : onSet s (c (j y.val)) := fit y
  obtain ⟨a,b,d,na,nb,nd,ne,e⟩ := common_factor (one _ h) (one _ k) r
  rcases e with ⟨u,v⟩|⟨u,v⟩
  · rw [u] at mx; rw [v] at my
    exact pair_plane (pc a na).1.1 nb nd ne mx my
  rw [u] at mx; rw [v] at my
  exact pair_plane (pc a na).2.1 nb nd ne mx my

theorem rank_one_triple (pc : Profile23 c) (j : MatL X M)
    (one : ∀ x, x ≠ 0 → rk (j x) = 1) : Lower (c.comp j) 3 27 :=
  next_lower (rank_one_plane pc j one) (by intro m h1 h2; change m ≤ 7*(m-23) at h2; omega)

def column (c : M →ₗ[F] (I → F)) (i : I) : Geo.D M := (LinearMap.proj i).comp c

theorem slice_misses (pc : Profile23 c) (j : MatL X M)
    (one : ∀ x, x ≠ 0 → rk (j x) = 1) (nx : finrank F X = 3)
    (s : Finset I) (fit : ∀ x, onSet s (c (j x))) :
    ((s.filter fun i => ∀ x, c (j x) i = 0).card) + 27 ≤ s.card := by
  let B := s.filter fun i => ∀ x, c (j x) i = 0
  have lo := rank_one_triple pc j one ⊤ (by rw [finrank_top,nx]) (s \ B) (by
    intro x i n
    by_cases m : i ∈ s
    · have b : i ∈ B := by by_contra out; exact n (Finset.mem_sdiff.mpr ⟨m,out⟩)
      exact (Finset.mem_filter.mp b).2 x.val
    exact fit _ _ m)
  rw [Finset.card_sdiff_of_subset (show B ⊆ s from Finset.filter_subset _ _)] at lo
  change B.card + 27 ≤ _
  omega
end

-- FanoMiss
/-! A rank-one column misses three rulings. Count incidences on each line of the Fano plane. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} (R : Finset I) (k : I → Geo.D Y)
    (dim : finrank F Y = 3)
    (nz : ∀ i ∈ R, k i ≠ 0)
    (misses : ∀ y : Y, y ≠ 0 → (R.filter fun i => k i y = 0).card ≤ 7)

include dim nz misses in
theorem factor_bound (h : Geo.D Y) (ne : h ≠ 0) :
    R.card + 2*(R.filter fun i => k i = h).card ≤ 21 := by
  obtain ⟨_,_⟩ := binary_size Y
  let P := (pts Y).filter fun y => y ∈ h.ker
  have hd := Dual.finrank_ker_add_one_of_ne_zero ne
  have sz : P.card = 3 := by
    have a := card_in h.ker
    rw [show finrank F h.ker = 2 by omega] at a
    change P.card + 1 = 4 at a
    omega
  let pay (y : Y) (i : I) := if k i y = 0 then 1 else (0:ℕ)
  have upper (y : Y) (m : y ∈ P) : ∑ i ∈ R, pay y i ≤ 7 := by
    simp only [pay,Finset.sum_boole,Nat.cast_id]
    exact misses y (mem_pts.mp (Finset.mem_filter.mp m).1)
  have lower (i : I) (m : i ∈ R) :
      1+2*(if k i = h then 1 else 0) ≤ ∑ y ∈ P, pay y i := by
    by_cases e : k i = h
    · have point (y : Y) (a : y ∈ P) : pay y i = 1 := by
        have z := LinearMap.mem_ker.mp (Finset.mem_filter.mp a).2
        simp [pay,e,z]
      rw [Finset.sum_congr rfl point,Finset.sum_const,sz,ite_eq_left e]
      decide
    rw [ite_eq_right e]
    have t := Dual.finrank_ker_add_one_of_ne_zero (nz i m)
    have d := Submodule.finrank_sup_add_finrank_inf_eq h.ker (k i).ker
    have hi := Submodule.finrank_le (h.ker ⊔ (k i).ker)
    have non : h.ker ⊓ (k i).ker ≠ ⊥ := by
      intro a
      rw [a,finrank_bot] at d
      omega
    obtain ⟨y,b,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot non
    have pm : y ∈ P := Finset.mem_filter.mpr ⟨mem_pts.mpr n,b.1⟩
    have p : pay y i = 1 := ite_eq_left (LinearMap.mem_ker.mp b.2)
    exact p.ge.trans (Finset.single_le_sum (f:=fun y => pay y i) (fun _ _ => Nat.zero_le _) pm)
  have hi := Finset.sum_le_sum upper
  have lo := Finset.sum_le_sum lower
  rw [Finset.sum_comm] at hi
  have v := lo.trans hi
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,smul_eq_mul,
    mul_one,Finset.sum_boole,Nat.cast_id,sz] using v

include dim nz misses in
theorem at_most_fifteen : R.card ≤ 15 := by
  by_contra! big
  obtain ⟨_,_⟩ := binary_size (Geo.D Y)
  have bound (h) (m : h ∈ pts (Geo.D Y)) : (R.filter fun i => k i = h).card ≤ 2 := by
    have t := factor_bound R k dim nz misses h (mem_pts.mp m)
    omega
  have z := Finset.sum_le_sum bound
  have size := pts_count (X:=Geo.D Y)
  rw [finrank_linearMap_self,dim] at size
  have pay (i) (m : i ∈ R) :
      (∑ h ∈ pts (Geo.D Y), if k i = h then 1 else (0:ℕ)) = 1 := by
    rw [Finset.sum_ite_eq,ite_eq_left (mem_pts.mpr (nz i m))]
  have eq (h : Geo.D Y) : (R.filter fun i => k i = h).card =
      ∑ i ∈ R, if k i = h then (1:ℕ) else 0 := by simp only [Finset.sum_boole,Nat.cast_id]
  simp_rw [eq] at z
  rw [Finset.sum_comm,Finset.sum_congr rfl pay,Finset.sum_const,Finset.sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at z
  omega
end

-- SquareLabels
/-! Rank-one columns in a square are controlled by the support of each three-space. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

structure Model (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (s : Finset I) : Prop where
  nx : finrank F X = 3
  ny : finrank F Y = 3
  inj : Function.Injective j
  rank : ∀ x, rk (j x) = rho x
  profile : Profile23 c
  len : s.card ≤ 34
  fit : ∀ x, onSet s (c (j x))

def rankSet (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (s : Finset I) (r : ℕ) :=
  s.filter fun i => colRank j (column c i) = r

def howMany (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (s : Finset I) (r : ℕ) : ℤ :=
  (rankSet j c s r).card

def blank (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (s : Finset I) : ℤ :=
  34 - s.card + howMany j c s 0

namespace Model
variable (g : Model j c s)
include g

omit [FiniteDimensional F Y] in
theorem miss_slice (y : Y) (n : y ≠ 0) :
    (s.filter fun i => pull ((column c i).comp j) y = 0).card ≤ 7 := by
  let k : MatL (Geo.D X) M := j.comp (LinearMap.smulRightₗ.flip y)
  have one (b : Geo.D X) (h : b ≠ 0) : rk (k b) = 1 :=
    (g.rank (b.smulRight y)).trans (atom_rho h n)
  have dim : finrank F (Geo.D X) = 3 := by rw [finrank_linearMap_self,g.nx]
  have bd := slice_misses g.profile k one dim s (fun b => g.fit (b.smulRight y))
  have sub : (s.filter fun i => pull ((column c i).comp j) y = 0) ⊆
      s.filter fun i => ∀ b, c (k b) i = 0 := by
    intro i m
    obtain ⟨a,b⟩ := Finset.mem_filter.mp m
    refine Finset.mem_filter.mpr ⟨a,fun f => ?_⟩
    change (column c i).comp j (f.smulRight y) = 0
    rw [← pull_apply,b,map_zero]
  have l := g.len
  have w := Finset.card_le_card sub
  omega

omit [FiniteDimensional F Y] in
theorem factors :
    ∃ k : I → Geo.D Y, (∀ i ∈ rankSet j c s 1, k i ≠ 0) ∧
      (∀ i ∈ rankSet j c s 1, ∃ t : X, t ≠ 0 ∧ (k i).smulRight t = pull ((column c i).comp j)) ∧
      ∀ y : Y, y ≠ 0 → ((rankSet j c s 1).filter fun i => k i y = 0).card ≤ 7 := by
  let R := rankSet j c s 1
  have get (i : I) : ∃ f : Geo.D Y, i ∈ R →
      f ≠ 0 ∧ ∃ t : X, t ≠ 0 ∧ f.smulRight t = pull ((column c i).comp j) := by
    by_cases h : i ∈ R
    · obtain ⟨f,t,b,d,e⟩ := atom_of_rank (x:=pull ((column c i).comp j)) (Finset.mem_filter.mp h).2
      exact ⟨f,fun _ => ⟨b,t,d,e⟩⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose k ok using get
  refine ⟨k,fun i h => (ok i h).1,fun i h => (ok i h).2,?_⟩
  intro y n
  apply le_trans _ (g.miss_slice y n)
  apply Finset.card_le_card
  intro i m
  obtain ⟨q,r⟩ := Finset.mem_filter.mp m
  obtain ⟨t,_,e⟩ := (ok i q).2
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp q).1,?_⟩
  rw [← e,LinearMap.smulRight_apply,r,zero_smul]

theorem count_one : howMany j c s 1 ≤ 15 := by
  obtain ⟨k,n,_,m⟩ := g.factors
  unfold howMany
  exact_mod_cast at_most_fifteen _ k g.ny n m

end Model
end

-- SquareGain
/-! Adding all columns of the square, including the unused allowance in length 34. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

namespace Model
variable (g : Model j c s)
include g

omit [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem weight_sum :
    ∑ x ∈ invertibles j, (weight c x : ℤ) =
       ∑ i ∈ s, record (invertibles j) (column c i) := by
  unfold record
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x m
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
  rw [support_sum (g.fit y),Nat.cast_sum]
  rfl

theorem formula : gain c (invertibles j) =
    200 + 88 * blank j c s - 8 * howMany j c s 1 + 8 * howMany j c s 2 := by
  let H (r : ℕ) (i : I) : ℤ := if colRank j (column c i) = r then 1 else 0
  have n (r : ℕ) : ∑ i ∈ s, H r i = howMany j c s r := by
    simp only [H,Finset.sum_boole,howMany,rankSet]
  have eq (i : I) (_ : i ∈ s) : record (invertibles j) (column c i) =
      88 - 88 * H 0 i + 8 * H 1 i - 8 * H 2 i := by
    unfold H
    rcases record_table g.nx g.ny g.inj (column c i) with l|l|l|l <;>
      rw [l.1,l.2] <;> decide
  have m := Finset.sum_congr rfl eq
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,← Finset.mul_sum,n] at m
  rw [gain,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      orbit_size g.nx g.ny g.inj,g.weight_sum,m,blank]
  ring

omit g [Fintype I] [Fintype (MatL X Y)] [FiniteDimensional F Y] in
theorem how_positive (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (s : Finset I)
    {r : ℕ} {i : I} (m : i ∈ s) (d : colRank j (column c i) = r) : 1 ≤ howMany j c s r := by
  have pos : 0 < (rankSet j c s r).card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨m,d⟩⟩
  unfold howMany
  omega

omit [Fintype I] [Fintype (MatL X Y)] [FiniteDimensional F Y] in
theorem pos : 0 ≤ blank j c s ∧ 0 ≤ howMany j c s 2 ∧ howMany j c s 0 ≤ blank j c s := by
  have l := g.len
  unfold blank howMany
  omega

theorem one_debit {i : I} (m : i ∈ s) :
    ∑ x ∈ invertibles j, debit (column c i) x ≤ gain c (invertibles j) := by
  have eq (x : M) (_ : x ∈ invertibles j) :
      debit (column c i) x = 1 - (one (column c i x) : ℤ) := by
    unfold debit
    rcases binary_scalar (column c i x) with h|h <;> rw [h] <;> decide
  rw [Finset.sum_congr rfl eq,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
    orbit_size g.nx g.ny g.inj]
  change (↑(168:ℕ) : ℤ)*1 - record (invertibles j) (column c i) ≤ _
  have d := g.formula
  have r := g.count_one
  obtain ⟨a,b,f⟩ := g.pos
  rcases record_table g.nx g.ny g.inj (column c i) with k|k|k|k
  · have := how_positive j c s m k.1; omega
  · omega
  · have := how_positive j c s m k.1; omega
  omega

end Model
end

end Audit43.Binary.Eight.Block
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical

-- Projected
/-! Project the opposite ruling away from the eight occupied positions. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

abbrev free (b : M →ₗ[F] (I → F)) (u v : V) := (supp b (ruling u v))ᶜ

abbrev rowA (a : M →ₗ[F] (I → F)) (t : V) := (a.comp transpose4).comp (ruling t)

abbrev mark (a b : M →ₗ[F] (I → F)) (u v t w : V) :=
  ones (rowA a t) (free b u v) w

def projected (a b : M →ₗ[F] (I → F)) (u v t w : V) : ℤ := (mark a b u v t w).card

theorem low_width {H : Space} (nt : t ≠ 0) (m : t ∈ orth H) : width H ≤ 3 := by
  have pos : 0 < finrank F (orth H) := by
    by_contra! no
    rw [Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero no)] at m
    exact nt m
  have := dims H
  omega

theorem low_height (f : Setup a b c u v) : height (neighbour b c u v) ≤ 3 := by
  apply low_width f.row
  apply mem_orth.mpr
  rintro _ ⟨y,h,rfl⟩
  rw [see_row]
  exact f.kills h

theorem some_mark (f : Setup a b c u v) (low : MinimumEight a) (nt : t ≠ 0) (nw : w ≠ 0) :
    (mark a b u v t w).Nonempty := by
  by_contra no
  let U := neighbour b c u v
  have mem : t ∈ orth U := by
    apply mem_orth.mpr
    intro z m
    apply mv_zero nw
    intro y
    rw [trace_cycle,f.exact]
    apply Finset.sum_eq_zero
    intro i _
    by_cases s : i ∈ supp b (ruling u v)
    · rw [away_iff.mp m i s,mul_zero]
    have h : rowA a t w i = 0 :=
      (binary_scalar _).resolve_right fun h => no ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr s,h⟩⟩
    change a (transpose4 (ruling t w)) i = 0 at h
    have e : transpose4 (ruling t w) = ruling w t := by ext; exact mul_comm _ _
    rw [e] at h
    rw [h,zero_mul,zero_mul]
  have dim : finrank F U = 10 := (f.ten low).2
  have b0 := (rectangle U).trans (Nat.mul_le_mul (low_width nt mem) (low_height f))
  omega

theorem off_mark {i : I} (hit : i ∈ mark a b u v t w)
    (away : w ∈ partners a c t x) : c x i = 0 := by
  by_contra nz
  have m : i ∈ supp c x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(binary_scalar _).resolve_left nz⟩
  exact one_ne_zero ((Finset.mem_filter.mp hit).2.symm.trans
    (congrFun (LinearMap.mem_ker.mp away) ⟨i,m⟩))

namespace Window
variable (g : Window a b c u v t D)
include g

theorem count_support (w : V) (m : x ∈ mates a c t D w) :
    onSet (free b u v \ mark a b u v t w) (c x) := by
  intro i n
  obtain ⟨p,q⟩ := Finset.mem_filter.mp m
  by_cases h : i ∈ free b u v
  · apply off_mark (b:=b) (u:=u) (v:=v) _ q
    by_contra no
    exact n (Finset.mem_sdiff.mpr ⟨h,no⟩)
  exact away_iff.mp (g.tests x p).1 i (by simpa using h)

theorem high_proj (w : V) (l : 13 ≤ projected a b u v t w) : counts a c t D w ≤ 1 := by
  suffices (mates a c t D w).card ≤ 1 from by unfold counts; exact_mod_cast this
  apply Finset.card_le_one.mpr
  intro x m y n
  by_contra d
  have z := g.pair _ (Finset.mem_filter.mp m).1 _ (Finset.mem_filter.mp n).1 d _
    (g.count_support _ m) (g.count_support _ n)
  rw [Finset.card_sdiff_of_subset (show mark a b u v t w ⊆ free b u v from Finset.filter_subset _ _),
    Finset.card_compl] at z
  have e : (supp b (ruling u v)).card = 8 := g.setup.eight
  have h := g.setup.card
  unfold projected at l
  omega

end Window
end

-- ProjectedSets
/-! Ruling support on a projected set of directions from the size of that set. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

def used (r : V →ₗ[F] (I → F)) (s : Finset I) (A : Finset V) :=
  s.filter fun i => ∃ z ∈ A, r z i = 1

theorem used_lower {r : V →ₗ[F] (I → F)} {s : Finset I} {A : Finset V}
    (sz : sᶜ.card = 8) {k n : ℕ} (lo : Lower r k n) (big : 2^k ≤ 2*A.card)
    (nz : ∀ z ∈ A, z ≠ 0) : n ≤ (used r s A).card + 8 := by
  let B := used r s A ∪ sᶜ
  let P := ((readAt Bᶜ).comp r).ker
  have fit (z : V) (m : z ∈ P) : onSet B (r z) := fun i h =>
    congrFun (LinearMap.mem_ker.mp m) ⟨i,Finset.mem_compl.mpr h⟩
  have sub : A ⊆ (pts V).filter fun z => z ∈ P := by
    intro z m
    refine Finset.mem_filter.mpr ⟨mem_pts.mpr (nz z m),LinearMap.mem_ker.mpr ?_⟩
    funext i
    apply (binary_scalar (r z i.val)).resolve_right
    intro e
    have nb := Finset.mem_compl.mp i.property
    by_cases u : i.val ∈ s
    · exact nb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨u,z,m,e⟩))
    exact nb (Finset.mem_union_right _ (Finset.mem_compl.mpr u))
  have d : k ≤ finrank F P := by
    by_contra! bad
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) bad
    rw [pow_succ] at p
    have l := Finset.card_le_card sub
    have h := card_in P
    omega
  obtain ⟨K,inc,dim⟩ := take_dim P d
  have x := lo K dim B (fun z => fit z.val (inc z.property))
  exact x.trans ((Finset.card_union_le _ _).trans_eq (by rw [sz]))

omit [Fintype I] in
theorem row_sum (r : V →ₗ[F] (I → F)) (s : Finset I) (x : V) :
    ((ones r s x).card : ℤ) = ∑ i ∈ s, (one (r x i) : ℤ) := by
  simp only [one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_boole,ones]

omit [Fintype I] in
theorem used_sum (r : V →ₗ[F] (I → F)) (s : Finset I) (A : Finset V) (x : V)
    (m : x ∈ A) : ((ones r s x).card : ℤ) = ∑ i ∈ used r s A, (one (r x i) : ℤ) := by
  rw [row_sum]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i j n
  have no : r x i ≠ 1 := fun e => n (Finset.mem_filter.mpr ⟨j,x,m,e⟩)
  simp [one,no]

theorem pair_project (r : V →ₗ[F] (I → F)) (s : Finset I)
    (sz : sᶜ.card = 8) (lo : Lower r 2 23)
    {x y : V} (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y) :
    15 ≤ ((ones r s x).card : ℤ) + (ones r s y).card ∧
    30 ≤ ((ones r s x).card : ℤ) + (ones r s y).card + (ones r s (x+y)).card := by
  let A : Finset V := {x,y}
  have base := used_lower (A:=A) sz lo (by simp [A,ne]) (by simp [A,nx,ny])
  have one1 : used r s A ⊆ ones r s x ∪ ones r s y := by
    intro i m
    simp only [used,A,Finset.mem_filter,Finset.mem_insert,Finset.mem_singleton,ones,Finset.mem_union] at *
    grind
  have one2 := (Finset.card_le_card one1).trans (Finset.card_union_le _ _)
  refine ⟨by omega,?_⟩
  have e (i) (m : i ∈ used r s A) :
      (2:ℤ) ≤ (one (r x i) : ℤ) + one (r y i) + one (r (x+y) i) := by
    obtain ⟨_,z,k,l⟩ := Finset.mem_filter.mp m
    rw [map_add,Pi.add_apply]
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|rfl <;> rw [l] <;> first
    | exact (show ∀ u : F, (2:ℤ) ≤ (one 1 : ℤ) + one u + one (1+u) by decide) _
    | exact (show ∀ u : F, (2:ℤ) ≤ (one u : ℤ) + one 1 + one (u+1) by decide) _
  have z := Finset.sum_le_sum e
  rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib,Finset.sum_add_distrib] at z
  rw [used_sum r s A x (by simp [A]),used_sum r s A y (by simp [A])]
  have h : ∑ i ∈ used r s A, (one (r (x+y) i) : ℤ) ≤ (ones r s (x+y)).card := by
    rw [row_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Int.natCast_nonneg _)
  omega
end

-- ProjectedSums
/-! The four-direction inequality and total mass after puncturing. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t w : V} {x y : M} {D E : Finset M}

theorem four_project (r : V →ₗ[F] (I → F)) (s : Finset I) (sz : sᶜ.card = 8)
    (lo : Lower r 3 27) {x y u v : V} (nx : x ≠ 0) (ny : y ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0)
    (xy : x ≠ y) (xu : x ≠ u) (xv : x ≠ v) (e : x+y = u+v) :
    38 ≤ ((ones r s x).card : ℤ) + (ones r s y).card + (ones r s u).card + (ones r s v).card := by
  have yu : y ≠ u := fun h => xv (add_right_cancel (e.trans (by rw [h,add_comm])))
  have yv : y ≠ v := fun h => xu (add_right_cancel (e.trans (by rw [h])))
  have uv : u ≠ v := fun h => xy ((add_zero_iff _ _).mp (e.trans ((add_zero_iff _ _).mpr h)))
  let A : Finset V := {x,y,u,v}
  have base := used_lower (A:=A) sz lo (by simp [A,xy,xu,xv,yu,yv,uv]) (by simp [A,nx,ny,nu,nv])
  have bit : ∀ a b c d : F, a+b = c+d → (a = 1 ∨ b = 1 ∨ c = 1 ∨ d = 1) →
      (2:ℤ) ≤ (one a : ℤ) + one b + one c + one d := by decide
  have point (i) (m : i ∈ used r s A) : (2:ℤ) ≤ (one (r x i) : ℤ) +
      one (r y i) + one (r u i) + one (r v i) := by
    apply bit
    · simpa only [map_add,Pi.add_apply] using congrFun (congrArg r e) i
    obtain ⟨_,z,k,l⟩ := Finset.mem_filter.mp m
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at k
    grind
  have z := Finset.sum_le_sum point
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib] at z
  rw [used_sum r s A x (by simp [A]),used_sum r s A y (by simp [A]),
     used_sum r s A u (by simp [A]),used_sum r s A v (by simp [A])]
  omega

theorem all_project (r : V →ₗ[F] (I → F)) (s : Finset I)
    (sz : sᶜ.card = 8) (lo : Lower r 4 29) :
    168 ≤ ∑ x ∈ dirs V, ((ones r s x).card : ℤ) := by
  have num : Fintype.card V = 16 := by rw [cardF,vdim]; decide
  have b := used_lower (A:=dirs V) sz lo (by rw [total_directions num]; decide)
    (fun _ h => mem_dirs.mp h)
  have each (i : I) (m : i ∈ used r s (dirs V)) :
      (∑ x ∈ dirs V, (one (r x i) : ℤ)) = 8 := by
    obtain ⟨_,x,_,e⟩ := Finset.mem_filter.mp m
    let f := (LinearMap.proj i).comp r
    have nz : f ≠ 0 := fun z => one_ne_zero (e.symm.trans (DFunLike.congr_fun z x))
    have d := Dual.finrank_ker_add_one_of_ne_zero nz
    rw [vdim] at d
    have t := card_in f.ker
    rw [show finrank F f.ker = 3 by omega] at t
    have k : (pts V).filter (fun z => z ∈ f.ker) = (dirs V).filter fun z => ¬ r z i = 1 := by
      ext z
      simp only [Finset.mem_filter,mem_pts,mem_dirs,LinearMap.mem_ker]
      change (_ ∧ r z i = 0) ↔ _
      rcases binary_scalar (r z i) with h|h <;> simp [h]
    rw [k] at t
    simp only [one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_boole]
    have a := Finset.card_filter_add_card_filter_not (s:=dirs V) (fun z => r z i = 1)
    rw [total_directions num] at a
    omega
  rw [Finset.sum_congr rfl (fun x h => used_sum r s (dirs V) x h),Finset.sum_comm,
    Finset.sum_congr rfl each,Finset.sum_const,nsmul_eq_mul]
  omega
end

end Audit43.Binary.Eight.Block
end

noncomputable section
namespace Audit43.Binary.Eight.Block
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo

-- ProjectionBudget
/-! The lower bounds on incidences and on each projected weight, from actual matrix data. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W

theorem total_incidence :
    210 + 88*blank j c (free b u v) - 8*howMany j c (free b u v) 1 +
    8*howMany j c (free b u v) 2 ≤ ∑ z ∈ dirs V, counts a c t (invertibles j) z := by
  have lo := W.lower (orbit_saved g.nx g.ny g.inj c)
  rw [g.formula] at lo
  omega

theorem ninety :
    90 + 88*blank j c (free b u v) + 8*howMany j c (free b u v) 2 ≤
      ∑ z ∈ dirs V, counts a c t (invertibles j) z := by
  have h := g.total_incidence W
  have m := g.count_one
  omega

theorem seventeen (low : MinimumEight a) (nw : w ≠ 0) :
    counts a c t (invertibles j) w + 17 ≤ ∑ z ∈ dirs V, counts a c t (invertibles j) z := by
  obtain ⟨i,p⟩ := some_mark W.setup low W.point nw
  exact W.other_count nw (column c i) (fun _ _ m => off_mark p m)
    (g.one_debit (Finset.mem_filter.mp p).1) (orbit_saved g.nx g.ny g.inj c)
    (fun n => (show (48:ℤ) ≤ 48 by decide).trans
      (disagree g.nx g.ny g.inj (parity c) (column c i) n))

theorem three_hits (low : MinimumEight a) (nw : w ≠ 0) : 3 ≤ projected a b u v t w := by
  by_contra! small
  let k := counts a c t (invertibles j)
  have num : Fintype.card V = 16 := by rw [cardF,vdim]; decide
  have m := mem_dirs.mpr nw
  have p := g.seventeen W low nw
  have r : Bounds23 (rowA a t) := (flip_profile W.setup.pa t W.point).1
  have sz : (free b u v)ᶜ.card = 8 := by rw [free,compl_compl]; exact W.setup.eight
  have all (x) (h : x ∈ (dirs V).erase w) : k x ≤ 1 := by
    obtain ⟨ne,n⟩ := Finset.mem_erase.mp h
    have d := (pair_project _ _ sz r.1 nw (mem_dirs.mp n) ne.symm).1
    apply W.high_proj
    unfold projected mark at *
    omega
  have bound := Finset.sum_le_sum all
  have size := total_directions num
  have sub := Finset.sum_erase_add _ k m
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_erase_of_mem m,size] at bound
  change k w + 17 ≤ ∑ z ∈ dirs V, k z at p
  omega

end Model

def SmallCaps (m k : V → ℤ) : Prop :=
  ∀ w ∈ dirs V, (8 ≤ m w → k w ≤ 12) ∧ (9 ≤ m w → k w ≤ 6) ∧
    (11 ≤ m w → k w ≤ 4) ∧ (12 ≤ m w → k w ≤ 3)

theorem Window.projected_bounds {D : Finset M} (W : Window a b c u v t D)
    (short : SmallCaps (projected a b u v t) (counts a c t D)) :
    Bounds (projected a b u v t) (counts a c t D) := by
  have r : Bounds23 (rowA a t) := (flip_profile W.setup.pa t W.point).1
  have sz : (free b u v)ᶜ.card = 8 := by rw [free,compl_compl]; exact W.setup.eight
  refine ⟨by rw [cardF,vdim]; decide,?_,?_,all_project _ _ sz r.2.2,?_⟩
  · exact fun _ x _ y => pair_project _ _ sz r.1 (mem_dirs.mp x) (mem_dirs.mp y)
  · exact fun _ x _ y _ i _ j => four_project _ _ sz r.2.1 (mem_dirs.mp x)
      (mem_dirs.mp y) (mem_dirs.mp i) (mem_dirs.mp j)
  intro w m
  obtain ⟨i,j,k,l⟩ := short w m
  exact ⟨i,j,k,l,W.high_proj w⟩
end

-- MarkedPair
/-! Two distinct nonzero equations leave at most 48 invertibles. Their ranks matter at 41. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

theorem hit_count (D : Finset M) (l : Geo.D M) :
    record D l = ((D.filter (fun x => l x = 1)).card : ℤ) := by
  simp only [record,one,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_boole]

theorem zero_count (D : Finset M) (l : Geo.D M) :
    ((D.filter (fun x => l x = 0)).card : ℤ) + record D l = D.card := by
  have e := Finset.card_filter_add_card_filter_not (s:=D) (fun x => l x = 1)
  have eq : D.filter (fun x => ¬l x = 1) = D.filter (fun x => l x = 0) := by
    ext x
    rcases binary_scalar (l x) with h|h <;> simp [h]
  rw [eq] at e
  rw [hit_count]
  omega

theorem paired_count {D : Finset M} (size : D.card = 168)
    {i k : I} (p : i ∈ mark a b u v t w) (q : k ∈ mark a b u v t w) :
    2 * counts a c t D w + record D (column c i) + record D (column c k) +
      record D (column c i + column c k) ≤ 336 := by
  let l := column c i
  let l' := column c k
  have sub : mates a c t D w ⊆ D.filter (fun x => l x = 0 ∧ l' x = 0) := by
    intro x m
    obtain ⟨h,r⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨h,off_mark p r,off_mark q r⟩
  have eq := two_equations D (l:=l) (j:=l') size
  dsimp only at eq
  rw [bias_count,bias_count,bias_count,← hit_count,← hit_count,← hit_count] at eq
  have le := Finset.card_le_card sub
  change 2 * ((mates a c t D w).card : ℤ) + record D l + record D l' + record D (l+l') ≤ 336
  omega

namespace Model
variable (g : Model j c s)
include g

omit [Fintype I] in
theorem nonzero_record {l : Geo.D M} (n : l.comp j ≠ 0) :
    80 ≤ record (invertibles j) l ∧ (colRank j l ≠ 2 → 88 ≤ record (invertibles j) l) := by
  have r : colRank j l ≠ 0 := fun h => n ((pull_zero _).mp ((rho_zero _).mp h))
  have p := record_table g.nx g.ny g.inj l
  dsimp only at p
  omega

theorem two_distinct {i k : I} (p : i ∈ mark a b u v t w) (q : k ∈ mark a b u v t w)
    (ni : (column c i).comp j ≠ 0) (nk : (column c k).comp j ≠ 0)
    (ne : (column c i).comp j ≠ (column c k).comp j) :
    counts a c t (invertibles j) w ≤ 48 ∧
     (colRank j (column c i) ≠ 2 → colRank j (column c k) ≠ 2 →
      counts a c t (invertibles j) w ≤ 40) := by
  have r : (column c i + column c k).comp j ≠ 0 :=
    fun e => ne ((add_zero_iff _ _).mp e)
  have h₁ := g.nonzero_record ni
  have h₂ := g.nonzero_record nk
  have h₃ := g.nonzero_record r
  have u := paired_count (c:=c) (orbit_size g.nx g.ny g.inj) p q
  omega

end Model
end

-- CommonMark
/-! All marked columns have the same nonzero restriction, without constructing an annihilator. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W
variable (near : (∑ z ∈ dirs V, counts a c t (invertibles j) z) ≤
    counts a c t (invertibles j) w + 49)
include near

theorem no_blank (three : 3 ≤ projected a b u v t w) : blank j c (free b u v) = 0 := by
  have lo := g.ninety W
  have limits := g.pos
  have size := orbit_size g.nx g.ny g.inj
  have up : counts a c t (invertibles j) w ≤ 168 := by
    have x := Finset.card_filter_le (invertibles j) (fun x => w ∈ partners a c t x)
    unfold counts mates
    omega
  by_contra bad
  have big : 129 ≤ counts a c t (invertibles j) w := by omega
  have sub : mark a b u v t w ⊆ rankSet j c (free b u v) 0 := by
    intro i m
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp m).1,?_⟩
    have s : mates a c t (invertibles j) w ⊆
        (invertibles j).filter fun x => column c i x = 0 := by
      intro x p
      obtain ⟨e,r⟩ := Finset.mem_filter.mp p
      exact Finset.mem_filter.mpr ⟨e,off_mark m r⟩
    have e := Finset.card_le_card s
    have z := zero_count (invertibles j) (column c i)
    have d := record_table g.nx g.ny g.inj (column c i)
    dsimp only at d
    unfold counts at big
    omega
  have le : projected a b u v t w ≤ howMany j c (free b u v) 0 := by
    unfold projected howMany
    exact_mod_cast Finset.card_le_card sub
  omega

theorem same_mark (three : 3 ≤ projected a b u v t w)
    (forty : 41 ≤ counts a c t (invertibles j) w) :
    ∃ i ∈ mark a b u v t w, (column c i).comp j ≠ 0 ∧
       ∀ k ∈ mark a b u v t w, (column c k).comp j = (column c i).comp j := by
  have nz := g.no_blank W near three
  have r := g.pos
  have ne (l) (m : l ∈ mark a b u v t w) : (column c l).comp j ≠ 0 := by
    intro e
    have z : colRank j (column c l) = 0 := (rho_zero _).mpr ((pull_zero _).mpr e)
    have h := how_positive j c _ (Finset.mem_filter.mp m).1 z
    omega
  have sz : 0 < (mark a b u v t w).card := by unfold projected at three; omega
  obtain ⟨i,p⟩ := Finset.card_pos.mp sz
  refine ⟨i,p,ne i p,?_⟩
  intro k q
  by_contra d
  obtain ⟨h,f⟩ := g.two_distinct q p (ne k q) (ne i p) d
  have low := g.ninety W
  have rule (l) (m : l ∈ mark a b u v t w) : colRank j (column c l) ≠ 2 := by
    intro e
    have z := how_positive j c _ (Finset.mem_filter.mp m).1 e
    omega
  have := f (rule k q) (rule i p)
  omega

end Model
end

-- CutSet
/-! The common restriction identifies the exact set on which the hits will be counted. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W
variable {l : Geo.D M} (eq : ∀ i ∈ mark a b u v t w, (column c i).comp j = l.comp j)
include eq

omit g [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem cut_mate {x : M} (m : x ∈ invertibles j) (h : l x = 0) :
    w ∈ partners a c t x := by
  apply LinearMap.mem_ker.mpr
  funext i
  have e : c x i.val = 1 := (Finset.mem_filter.mp i.property).2
  have f : i.val ∈ free b u v := by
    apply Finset.mem_compl.mpr
    intro n
    exact one_ne_zero (e.symm.trans (away_iff.mp (W.tests _ m).1 _ n))
  change rowA a t w i.val = 0
  apply (binary_scalar _).resolve_right
  intro hit
  have q := eq i.val (Finset.mem_filter.mpr ⟨f,hit⟩)
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
  exact one_ne_zero (e.symm.trans ((DFunLike.congr_fun q y).trans h))

omit g [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem cut_eq (p : (mark a b u v t w).Nonempty) :
    mates a c t (invertibles j) w = (invertibles j).filter (fun x => l x = 0) := by
  ext x
  simp only [mates,Finset.mem_filter]
  refine ⟨fun ⟨m,e⟩ => ⟨m,?_⟩,fun ⟨m,h⟩ => ⟨m,cut_mate W eq m h⟩⟩
  obtain ⟨i,s⟩ := p
  have z := off_mark s e
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
  exact (DFunLike.congr_fun (eq i s) y).symm.trans z

theorem cut_size (p : (mark a b u v t w).Nonempty) :
    counts a c t (invertibles j) w + record (invertibles j) l = 168 := by
  rw [counts,cut_eq W eq p,zero_count,orbit_size g.nx g.ny g.inj]
  rfl

omit W eq [Fintype (MatL X Y)] [FiniteDimensional F X] [FiniteDimensional F Y] in
theorem remaining (three : 3 ≤ projected a b u v t w) :
    (free b u v \ mark a b u v t w).card ≤ 31 := by
  rw [Finset.card_sdiff_of_subset (show mark a b u v t w ⊆ free b u v from Finset.filter_subset _ _)]
  have len := g.len
  unfold projected at three
  omega

end Model
end

-- CutHits
/-! Individual hits on a hyperplane and the total demand on any subset of it. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

abbrev rest (a b : M →ₗ[F] (I → F)) (u v t w : V) := free b u v \ mark a b u v t w
abbrev cut (D : Finset M) (l : Geo.D M) := D.filter (fun x => l x = 0)

theorem cut_record (D : Finset M) (l h : Geo.D M) :
    2 * record (cut D h) l = record D l + record D (l+h) - record D h := by
  have point (x : M) (_ : x ∈ D) :
      2 * (if h x = 0 then (one (l x) : ℤ) else 0) =
        (one (l x) : ℤ) + one ((l+h) x) - one (h x) := by
    rw [LinearMap.add_apply]
    exact (show ∀ a b : F, 2 * (if b = 0 then (one a : ℤ) else 0) =
        (one a : ℤ) + one (a+b) - one b by decide) _ _
  rw [record,cut,Finset.sum_filter,Finset.mul_sum,Finset.sum_congr rfl point,
      Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rfl

theorem Window.demand {D E : Finset M} (W : Window a b c u v t D) (nw : w ≠ 0)
    (inc : E ⊆ mates a c t D w) :
    18*(E.card : ℤ)-14 ≤ ∑ i ∈ rest a b u v t w, record E (column c i) := by
  have sub : E ⊆ D := inc.trans (Finset.filter_subset _ _)
  refine (W.fourteen nw sub (fun _ m => (Finset.mem_filter.mp (inc m)).2)).trans_eq ?_
  unfold record
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x m
  rw [support_sum (W.count_support _ (inc m)),Nat.cast_sum]
  rfl

omit [Fintype (MatL X Y)] in
theorem rank_add_cap (l h : Geo.D M) (j : MatL (MatL X Y) M) :
    colRank j (l+h) ≤ colRank j l + colRank j h := by
  let A := pull (l.comp j)
  let B := pull (h.comp j)
  have sub : (A+B).range ≤ A.range ⊔ B.range := by
    rintro _ ⟨x,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,⟨x,rfl⟩,_,⟨x,rfl⟩,rfl⟩
  have fin : FiniteDimensional F (A.range ⊔ B.range : Submodule F X) := by infer_instance
  have le := Submodule.finrank_mono sub
  have d := Submodule.finrank_sup_add_finrank_inf_eq A.range B.range
  rw [colRank,LinearMap.add_comp,pull_add]
  exact le.trans (Nat.le.intro d)
end

-- AtomSides
/-! Two binary atoms with rank-one sum share an input or an output factor. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

omit [FiniteDimensional F Y] in
theorem distinguish {f g : Geo.D Y} (nf : f ≠ 0) (ne : f ≠ g) :
    ∃ y, f y = 1 ∧ g y = 0 := by
  obtain ⟨a,p⟩ := Geo.hits nf
  by_contra! no
  have d (y : Y) (m : f y = 1) : g y = 1 := (binary_scalar _).resolve_left (no y m)
  apply ne
  apply LinearMap.ext
  intro y
  rcases binary_scalar (f y) with h|h
  · have t := d (a+y) (by rw [map_add,p,h,add_zero])
    rw [map_add,d _ p] at t
    exact h.trans (add_left_cancel (t.trans (add_zero _).symm)).symm
  exact h.trans (d _ h).symm

omit [FiniteDimensional F Y] in
theorem same_side {f g : Geo.D Y} {p q : X} (nf : f ≠ 0) (ng : g ≠ 0)
    (np : p ≠ 0) (nq : q ≠ 0)
    (one : rho (f.smulRight p + g.smulRight q) = 1) : f = g ∨ p = q := by
  by_cases h : f = g
  · exact Or.inl h
  obtain ⟨y,r,s⟩ := distinguish nf h
  obtain ⟨z,d,e⟩ := distinguish ng (Ne.symm h)
  obtain ⟨k,x,_,_,w⟩ := atom_of_rank one
  have a := DFunLike.congr_fun w y
  have b := DFunLike.congr_fun w z
  simp only [LinearMap.add_apply,LinearMap.smulRight_apply,r,s,d,e,one_smul,zero_smul,
    add_zero,zero_add] at a b
  rcases binary_scalar (k y) with i|i
  · rw [i,zero_smul] at a; exact (np a.symm).elim
  rcases binary_scalar (k z) with l|l
  · rw [l,zero_smul] at b; exact (nq b.symm).elim
  rw [i,one_smul] at a
  rw [l,one_smul] at b
  exact Or.inr (a.symm.trans b)
end

-- TwoFactors
/-! The multiplicity bound holds in both rulings, including the domain side. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

namespace Model
variable (g : Model j c s)
include g

theorem both_factors :
    let R := rankSet j c s 1
    ∃ (f : I → Geo.D Y) (p : I → X),
      (∀ i ∈ R, f i ≠ 0 ∧ p i ≠ 0 ∧ (f i).smulRight (p i) = pull ((column c i).comp j)) ∧
      (∀ h : Geo.D Y, h ≠ 0 → R.card + 2*(R.filter fun i => f i = h).card ≤ 21) ∧
      (∀ t : X, t ≠ 0 → R.card + 2*(R.filter fun i => p i = t).card ≤ 21) := by
  intro R
  obtain ⟨f,n,all,miss⟩ := g.factors
  have choose (i : I) : ∃ t : X, i ∈ R →
      t ≠ 0 ∧ (f i).smulRight t = pull ((column c i).comp j) := by
    by_cases m : i ∈ R
    · obtain ⟨t,a⟩ := all i m
      exact ⟨t,fun _ => a⟩
    exact ⟨0,fun h => (m h).elim⟩
  choose p hp using choose
  refine ⟨f,p,fun i m => ⟨n i m,hp i m⟩,factor_bound R f g.ny n miss,?_⟩
  let e := Module.evalEquiv F X
  have dx : finrank F (Geo.D X) = 3 := by rw [finrank_linearMap_self,g.nx]
  have mn (i) (m : i ∈ R) : e (p i) ≠ 0 := fun z => (hp i m).1 (e.injective (z.trans (map_zero e).symm))
  have ms (b : Geo.D X) (nb : b ≠ 0) : (R.filter (fun i => e (p i) b = 0)).card ≤ 7 := by
    let l : MatL Y M := j.comp (LinearMap.smulRightₗ b)
    have one (y : Y) (h : y ≠ 0) : rk (l y) = 1 :=
      (g.rank (b.smulRight y)).trans (atom_rho nb h)
    have r := slice_misses g.profile l one g.ny s (fun y => g.fit (b.smulRight y))
    have sub : R.filter (fun i => e (p i) b = 0) ⊆ s.filter fun i => ∀ y, c (l y) i = 0 := by
      intro i m
      obtain ⟨d,k⟩ := Finset.mem_filter.mp m
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp d).1,fun y => ?_⟩
      change (column c i).comp j (b.smulRight y) = 0
      change b (p i) = 0 at k
      rw [← pull_apply,← (hp i d).2,LinearMap.smulRight_apply,map_smul,k,smul_zero]
    have h := Finset.card_le_card sub
    have len := g.len
    omega
  intro t nt
  have nz : e t ≠ 0 := fun z => nt (e.injective (z.trans (map_zero e).symm))
  have w := factor_bound R (fun i => e (p i)) dx mn ms (e t) nz
  simpa only [EmbeddingLike.apply_eq_iff_eq] using w

end Model
end

-- FewShared
/-! In the rank-one case at most two remaining positions can have two rank-one lifts. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

theorem few_shared (one : colRank j l = 1) (inc : T ⊆ s) (sz : 3 ≤ T.card)
    (same : ∀ i ∈ T, (column c i).comp j = l.comp j)
    (many : 12 ≤ howMany j c s 1) :
    ((s \ T).filter fun i => colRank j (column c i) = 1 ∧ colRank j (column c i+l) = 1).card ≤ 2 := by
  let R := rankSet j c s 1
  obtain ⟨f,p,ok,mf,mp⟩ := g.both_factors
  obtain ⟨h,t,nh,nt,e⟩ := atom_of_rank (x:=pull (l.comp j)) one
  let A := R.filter fun i => f i = h
  let B := R.filter fun i => p i = t
  have inside : T ⊆ A ∩ B := by
    intro i m
    have r : i ∈ R := Finset.mem_filter.mpr ⟨inc m,by rw [colRank,same i m]; exact one⟩
    obtain ⟨a,b,d⟩ := ok i r
    rw [same i m,← e] at d
    obtain ⟨x,y⟩ := smul_unique a b d
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨r,x⟩,Finset.mem_filter.mpr ⟨r,y⟩⟩
  have sub : (s \ T).filter (fun i => colRank j (column c i) = 1 ∧
      colRank j (column c i+l) = 1) ⊆ (A ∪ B) \ T := by
    intro i m
    obtain ⟨q,r,d⟩ := Finset.mem_filter.mp m
    obtain ⟨s0,s1⟩ := Finset.mem_sdiff.mp q
    have z : i ∈ R := Finset.mem_filter.mpr ⟨s0,r⟩
    obtain ⟨a,b,k⟩ := ok i z
    rw [colRank,LinearMap.add_comp,pull_add,← k,← e] at d
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr ?_,s1⟩
    rcases same_side a nh b nt d with v|v
    · exact Or.inl (Finset.mem_filter.mpr ⟨z,v⟩)
    exact Or.inr (Finset.mem_filter.mpr ⟨z,v⟩)
  refine (Finset.card_le_card sub).trans ?_
  have l1 : T ⊆ A ∪ B := fun i m => Finset.mem_union_left _ (Finset.mem_inter.mp (inside m)).1
  rw [Finset.card_sdiff_of_subset l1]
  have u := Finset.card_union_add_card_inter A B
  have v := Finset.card_le_card inside
  have wa : R.card + 2*A.card ≤ 21 := mf h nh
  have wb : R.card + 2*B.card ≤ 21 := mp t nt
  change 12 ≤ (R.card : ℤ) at many
  omega

end Model
end

-- OneHits
/-! Counting hits on all 72 invertibles killed by a rank-one equation. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

omit [Fintype I] in
theorem per_one (one : colRank j l = 1) (r : Geo.D M) :
    record (cut (invertibles j) l) r ≤
      40 + 8*(if colRank j r = 1 ∧ colRank j (r+l) = 1 then 1 else 0) := by
  have p := record_table g.nx g.ny g.inj r
  have q := record_table g.nx g.ny g.inj (r+l)
  have e := record_table g.nx g.ny g.inj l
  have a := rank_add_cap r l j
  have b := rank_add_cap (r+l) l j
  rw [add_assoc,twice,add_zero] at b
  have d := cut_record (invertibles j) r l
  dsimp only at p q e
  split <;> omega

theorem one_hits (one : colRank j l = 1) (inc : T ⊆ s) (sz : 3 ≤ T.card)
    (same : ∀ i ∈ T, (column c i).comp j = l.comp j)
    (many : 12 ≤ howMany j c s 1) :
    ∑ i ∈ s \ T, record (cut (invertibles j) l) (column c i) ≤ 1256 := by
  have low := g.few_shared one inc sz same many
  have up := Finset.sum_le_sum (s:=s \ T) (fun i _ => g.per_one one (column c i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,
    Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset inc] at up
  have size := g.len
  omega

end Model

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W
variable {l : Geo.D M} (eq : ∀ i ∈ mark a b u v t w, (column c i).comp j = l.comp j)
include eq
variable (near : (∑ z ∈ dirs V, counts a c t (invertibles j) z) ≤
    counts a c t (invertibles j) w + 49)
include near

theorem exclude_one (nw : w ≠ 0) (three : 3 ≤ projected a b u v t w) (one : colRank j l = 1) :
    False := by
  have sz : 3 ≤ (mark a b u v t w).card := by unfold projected at three; omega
  have mem := Finset.card_pos.mp (show 0 < (mark a b u v t w).card by omega)
  have p := g.cut_size W eq mem
  have d := record_table g.nx g.ny g.inj l
  dsimp only at d
  have m := g.total_incidence W
  have r := g.pos
  have many : 12 ≤ howMany j c (free b u v) 1 := by omega
  have big := W.demand nw (Finset.Subset.refl (mates a c t (invertibles j) w))
  have hits := g.one_hits (T:=mark a b u v t w) one (Finset.filter_subset _ _) sz eq many
  have count : counts a c t (invertibles j) w = 72 := by omega
  unfold counts at count
  rw [count,cut_eq W eq mem] at big
  unfold rest cut at *
  omega

end Model
end

-- KernelCover
/-! The two lifts of a column miss at least five directions when both have rank one. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable [Fintype Y]
variable {l : Geo.D M} {T : Finset I}

def missesOf (j : MatL (MatL X Y) M) (r : Geo.D M) :=
  (pts Y).filter fun y => y ∈ (pull (r.comp j)).ker

def cover (j : MatL (MatL X Y) M) (l r : Geo.D M) := missesOf j r ∪ missesOf j (r+l)

omit [Fintype (MatL X Y)] in
theorem misses_of_rank (ny : finrank F Y = 3) (j : MatL (MatL X Y) M) (r : Geo.D M) :
    (colRank j r = 1 → (missesOf j r).card = 3) ∧
    (colRank j r = 2 → (missesOf j r).card = 1) := by
  have k := card_in (pull (r.comp j)).ker
  have d := (pull (r.comp j)).finrank_range_add_finrank_ker
  unfold missesOf colRank rho
  constructor
  · intro h
    rw [show finrank F (pull (r.comp j)).ker = 2 by omega] at k
    omega
  intro h
  rw [show finrank F (pull (r.comp j)).ker = 1 by omega] at k
  omega

omit [Fintype (MatL X Y)] [FiniteDimensional F Y] in
theorem common_miss (j : MatL (MatL X Y) M) (l r : Geo.D M) :
    missesOf j r ∩ missesOf j (r+l) ⊆ missesOf j l := by
  intro y h
  obtain ⟨a,b⟩ := Finset.mem_inter.mp h
  obtain ⟨m,e⟩ := Finset.mem_filter.mp a
  have d := LinearMap.mem_ker.mp (Finset.mem_filter.mp b).2
  rw [LinearMap.add_comp,pull_add,LinearMap.add_apply,LinearMap.mem_ker.mp e,zero_add] at d
  exact Finset.mem_filter.mpr ⟨m,LinearMap.mem_ker.mpr d⟩

namespace Model
variable (g : Model j c s)
include g

omit [Fintype I] in
theorem per_two (two : colRank j l = 2) (r : Geo.D M) :
    5 * record (cut (invertibles j) l) r ≤ 240 + 8*(cover j l r).card ∧
    4 ∣ record (cut (invertibles j) l) r := by
  have p := record_table g.nx g.ny g.inj r
  have q := record_table g.nx g.ny g.inj (r+l)
  have e := record_table g.nx g.ny g.inj l
  have d := cut_record (invertibles j) r l
  dsimp only at p q e
  have a := (misses_of_rank g.ny j r).1
  have b := (misses_of_rank g.ny j (r+l)).1
  have c := (misses_of_rank g.ny j l).2 two
  have le := Finset.card_le_card (common_miss j l r)
  have k := Finset.card_union_add_card_inter (missesOf j r) (missesOf j (r+l))
  have l1 := Finset.card_le_card (show missesOf j r ⊆ missesOf j r ∪ missesOf j (r+l) from Finset.subset_union_left)
  have l2 := Finset.card_le_card (show missesOf j (r+l) ⊆ missesOf j r ∪ missesOf j (r+l) from Finset.subset_union_right)
  unfold cover
  omega

end Model
end

-- CutRulings
/-! Count the lost positions on each of the seven rulings cut by the equation. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype Y]
variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

variable (same : ∀ i ∈ T, (column c i).comp j = l.comp j) (cap : (s \ T).card ≤ 31)
include same cap

omit [FiniteDimensional F Y] in
theorem cut_slice (y : Y) (ny : y ≠ 0) :
    (((s \ T).filter (fun i => y ∈ cover j l (column c i))).card : ℤ) ≤
      8 - 4 * (if y ∈ missesOf j l then 1 else 0) := by
  let J := j.comp (LinearMap.smulRightₗ.flip y)
  let h := l.comp J
  let B := (s \ T).filter fun i => y ∈ cover j l (column c i)
  let A := (s \ T) \ B
  have fit (b : Geo.D X) (e : h b = 0) : onSet A (c (J b)) := by
    intro i n
    by_cases m : i ∈ s
    · by_cases k : i ∈ T
      · exact (DFunLike.congr_fun (same i k) (b.smulRight y)).trans e
      have d : i ∈ B := by
        by_contra out
        exact n (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨m,k⟩,out⟩)
      have lost (r : Geo.D M) (a : y ∈ missesOf j r) : r (J b) = 0 := by
        change r.comp j (b.smulRight y) = _
        rw [← pull_apply,LinearMap.mem_ker.mp (Finset.mem_filter.mp a).2,map_zero]
      rcases Finset.mem_union.mp (Finset.mem_filter.mp d).2 with w|w
      · exact lost _ w
      have p := lost _ w
      change l (J b) = 0 at e
      rw [LinearMap.add_apply,e,add_zero] at p
      exact p
    exact g.fit _ _ m
  have one (b : Geo.D X) (n : b ≠ 0) : rk (J b) = 1 :=
    (g.rank (b.smulRight y)).trans (atom_rho n ny)
  have dim : finrank F (Geo.D X) = 3 := by rw [finrank_linearMap_self,g.nx]
  have len : A.card + B.card = (s \ T).card := Finset.card_sdiff_add_card_eq_card
    (show B ⊆ s \ T from Finset.filter_subset _ _)
  change (B.card : ℤ) ≤ _
  have full (z : h = 0) : 27 ≤ A.card := rank_one_triple g.profile J one ⊤
    (by rw [finrank_top,dim]) A (fun b => fit b.val (by rw [z]; rfl))
  by_cases z : h = 0
  · have := full z
    split <;> omega
  have k : y ∉ missesOf j l := by
    intro d
    apply z
    apply LinearMap.ext
    intro b
    change l.comp j (b.smulRight y) = 0
    rw [← pull_apply,LinearMap.mem_ker.mp (Finset.mem_filter.mp d).2,map_zero]
  have lo := lower_hyper (rank_one_plane g.profile J one) dim h z A fit
  rw [ite_eq_right k]
  omega

end Model
end

-- TwoHits
/-! The rank-two single equation violates the support demand by two hits. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable [Fintype Y]
variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

variable (same : ∀ i ∈ T, (column c i).comp j = l.comp j) (cap : (s \ T).card ≤ 31)
include same cap

omit [Fintype (MatL X Y)] in
theorem two_misses (two : colRank j l = 2) :
    ∑ i ∈ s \ T, ((cover j l (column c i)).card : ℤ) ≤ 52 := by
  have k := Finset.sum_le_sum (s:=pts Y) (fun y m => g.cut_slice same cap y (mem_pts.mp m))
  have point (y : Y) (_ : y ∈ pts Y) :
      (((s \ T).filter (fun i => y ∈ cover j l (column c i))).card : ℤ) =
      ∑ i ∈ s \ T, if y ∈ cover j l (column c i) then (1 : ℤ) else 0 := by rw [Finset.sum_boole]
  have size := pts_count (X:=Y)
  rw [g.ny] at size
  rw [Finset.sum_congr rfl point,Finset.sum_comm,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,
      Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
        (show missesOf j l ⊆ pts Y from Finset.filter_subset _ _),
      (misses_of_rank g.ny j l).2 two] at k
  have step (i) (_ : i ∈ s \ T) :
      (∑ y ∈ pts Y, if y ∈ cover j l (column c i) then (1 : ℤ) else 0) =
      ((cover j l (column c i)).card : ℤ) := by
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr]
    exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.sum_congr rfl step] at k
  omega

theorem two_hits (two : colRank j l = 2) :
    (∑ i ∈ s \ T, record (cut (invertibles j) l) (column c i)) < 18*88-14 :=
  two_bound (by exact_mod_cast cap) _ (g.two_misses same cap two)
    (fun i _ => (g.per_two two (column c i)).1) (fun i _ => (g.per_two two (column c i)).2)

end Model

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W
variable (eq : ∀ i ∈ mark a b u v t w, (column c i).comp j = l.comp j)
include eq

theorem exclude_two (nw : w ≠ 0) (three : 3 ≤ projected a b u v t w) (two : colRank j l = 2) :
    False := by
  have sz : 3 ≤ (mark a b u v t w).card := by unfold projected at three; omega
  have mem := Finset.card_pos.mp (show 0 < (mark a b u v t w).card by omega)
  have p := g.cut_size W eq mem
  have d := record_table g.nx g.ny g.inj l
  dsimp only at d
  have big := W.demand nw (Finset.Subset.refl (mates a c t (invertibles j) w))
  have h := g.two_hits eq (g.remaining three) two
  have count : counts a c t (invertibles j) w = 88 := by omega
  unfold counts at count
  rw [count,cut_eq W eq mem] at big
  exact (not_lt.mpr big) h

end Model
end

-- CycleFrame
/-! Choose coordinates with any prescribed nonzero first vector by a binary transvection. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

omit [FiniteDimensional F Y] in
theorem dual_both {x y : Y} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ b : Geo.D Y, b x = 1 ∧ b y = 1 := by
  obtain ⟨b,p⟩ := Projective.exists_dual_eq_one F nx
  obtain ⟨c,q⟩ := Projective.exists_dual_eq_one F ny
  rcases binary_scalar (b y) with e|e
  · rcases binary_scalar (c x) with d|d
    · exact ⟨b+c,by rw [LinearMap.add_apply,p,d,add_zero],
        by rw [LinearMap.add_apply,e,q,zero_add]⟩
    exact ⟨c,d,q⟩
  exact ⟨b,p,e⟩

omit [FiniteDimensional F Y] in
theorem swap_nonzero {x y : Y} (nx : x ≠ 0) (ny : y ≠ 0) :
    ∃ e : Y ≃ₗ[F] Y, e x = y := by
  obtain ⟨b,p,q⟩ := dual_both nx ny
  let L : MatL Y Y := LinearMap.id + b.smulRight (x+y)
  have inv : Function.Involutive L := by
    intro z
    have r : b (L z) = b z := by
      change b (z + b z • (x+y)) = _
      rw [map_add,map_smul,map_add,p,q,twice,smul_zero,add_zero]
    change L z + b (L z) • (x+y) = z
    rw [r]
    change z + b z • (x+y) + b z • (x+y) = z
    rw [add_assoc,twice,add_zero]
  refine ⟨LinearEquiv.ofBijective L inv.bijective,?_⟩
  change x + b x • (x+y) = y
  rw [p,one_smul,← add_assoc,twice,zero_add]

def e0 : Trip := ![1,0,0]
def e1 : Trip := ![0,1,0]
def e2 : Trip := ![0,0,1]

theorem cycle_frame (d : finrank F Y = 3) {y : Y} (ny : y ≠ 0) :
    ∃ e : Y ≃ₗ[F] Trip, e y = e0 := by
  let L : Y ≃ₗ[F] Trip := LinearEquiv.ofFinrankEq Y Trip (by simpa [Trip] using d)
  have h : L y ≠ 0 := fun k => ny (L.injective (k.trans (map_zero L).symm))
  have n : e0 ≠ 0 := fun t => one_ne_zero (congrFun t 0)
  obtain ⟨A,p⟩ := swap_nonzero h n
  exact ⟨L.trans A,p⟩
end

-- CycleBase
/-! A trace-zero map with one fixed direction and irreducible quotient of dimension two. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

variable {h r : Geo.D (MatL Y Y)}

def frameMap (e : Y ≃ₗ[F] Trip) (x y z : Trip) : MatL Y Y :=
  ((LinearMap.proj 0).comp e.toLinearMap).smulRight (e.symm x) +
  ((LinearMap.proj 1).comp e.toLinearMap).smulRight (e.symm y) +
  ((LinearMap.proj 2).comp e.toLinearMap).smulRight (e.symm z)

omit [FiniteDimensional F Y] in
theorem frame_read (e : Y ≃ₗ[F] Trip) (x y z : Trip) (v : Y) :
    e (frameMap e x y z v) = e v 0 • x + e v 1 • y + e v 2 • z := by
  simp [frameMap]

theorem trace_frame (tr : pull h = LinearMap.id) (e : Y ≃ₗ[F] Trip) (x y z : Trip) :
    h (frameMap e x y z) = x 0 + y 1 + z 2 := by
  simp only [frameMap,map_add,← pull_apply,tr,LinearMap.id_apply,LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply,LinearMap.proj_apply]

theorem identity_trace (d : finrank F Y = 3) (tr : pull h = LinearMap.id) :
    h LinearMap.id = 1 := by
  let e : Y ≃ₗ[F] Trip := LinearEquiv.ofFinrankEq Y Trip (by simpa [Trip] using d)
  have eq : frameMap e e0 e1 e2 = LinearMap.id := by
    apply LinearMap.ext
    intro v
    apply e.injective
    rw [frame_read,LinearMap.id_apply]
    ext i
    fin_cases i <;> simp [e0,e1,e2]
  rw [← eq,trace_frame tr]
  decide

def IsBase (y : Y) (A : MatL Y Y) : Prop :=
  A y = y ∧ ∀ (x : Y) (a b : F), A x = a • x + b • y → x = 0 ∨ x = y

theorem cycle_base (d : finrank F Y = 3) (tr : pull h = LinearMap.id) {y : Y} (ny : y ≠ 0) :
    ∃ A : MatL Y Y, IsBase y A ∧ h A = 0 := by
  obtain ⟨e,p⟩ := cycle_frame d ny
  let A := frameMap e e0 e2 (e1+e2)
  have read (v) : e (A v) = ![e v 0,e v 2,e v 1+e v 2] := by
    unfold A
    rw [frame_read]
    ext i
    fin_cases i <;> simp [e0,e1,e2]
  refine ⟨A,⟨e.injective ?_,?_⟩,by rw [trace_frame tr]; decide⟩
  · rw [read,p]
    simp [e0]
  intro x a b k
  have eq := read x
  rw [k,map_add,map_smul,map_smul,p] at eq
  have k₁ : a * e x 1 = e x 2 := by simpa [e0] using congrFun eq 1
  have k₂ : a * e x 2 = e x 1 + e x 2 := by simpa [e0] using congrFun eq 2
  obtain ⟨r,s⟩ := (show ∀ u v w : F, u*v=w → u*w=v+w → v=0 ∧ w=0 by decide)
    _ _ _ k₁ k₂
  rcases binary_scalar (e x 0) with t|t
  · left; apply e.injective; rw [map_zero]; ext i; fin_cases i <;> simp [r,s,t]
  right; apply e.injective; rw [p]; ext i; fin_cases i <;> simp [e0,r,s,t]
end

-- CycleOrbit
/-! The eight variations of a base are invertible with the same unique fixed point. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

variable {h r : Geo.D (MatL Y Y)}
variable {A : MatL Y Y} {y z : Y}

def vary (A : MatL Y Y) (y : Y) (b : Geo.D Y) : MatL Y Y :=
  A + b.smulRight y + (b y) • LinearMap.id

omit [FiniteDimensional F Y] in
theorem vary_same (base : IsBase y A) (b : Geo.D Y) : vary A y b y = y := by
  change A y + b y • y + b y • y = _
  rw [base.1,add_assoc,twice,add_zero]

omit [FiniteDimensional F Y] in
theorem vary_only (base : IsBase y A) (b : Geo.D Y) (x : Y) (a : F)
    (p : vary A y b x = a • x) : x = 0 ∨ x = y := by
  apply base.2 x (a+b y) (b x)
  change A x + b x • y + b y • x = _ at p
  rw [add_smul,← p,add_assoc (A x + _),twice,add_zero,add_assoc,twice,add_zero]

omit [FiniteDimensional F Y] in
theorem vary_rank (d : finrank F Y = 3) (base : IsBase y A) (b : Geo.D Y) :
    rho (vary A y b) = 3 := by
  have inj : Function.Injective (vary A y b) := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have p := LinearMap.mem_ker.mp hx
    rcases vary_only base b x 0 (by rw [p,zero_smul]) with e|e
    · exact e
    rw [e,vary_same base] at p
    exact e.trans p
  exact (LinearMap.finrank_range_of_inj inj).trans d

omit [FiniteDimensional F Y] in
theorem vary_inj (d : finrank F Y = 3) (A : MatL Y Y) (ny : y ≠ 0) :
    Function.Injective (vary A y) := by
  suffices trivial : ∀ b : Geo.D Y, b.smulRight y + (b y) • LinearMap.id = 0 → b = 0 by
    intro b c p
    unfold vary at p
    rw [add_assoc,add_assoc] at p
    have s := (add_zero_iff _ _).mpr (add_left_cancel p)
    apply (add_zero_iff _ _).mp
    apply trivial
    rw [LinearMap.add_apply,add_smul,show (b+c).smulRight y = b.smulRight y + c.smulRight y
      by rw [← LinearMap.smulRightₗ_apply, map_add]; rfl,add_add_add_comm]
    exact s
  intro b e
  by_contra nb
  rcases binary_scalar (b y) with z|z
  · rw [z,zero_smul,add_zero] at e
    exact ((atom_zero _ _).mp e).elim nb ny
  rw [z,one_smul] at e
  have p := atom_rho nb ny
  rw [(add_zero_iff _ _).mp e,rho,LinearMap.range_id,finrank_top,d] at p
  contradiction

theorem vary_zero (d : finrank F Y = 3) (tr : pull h = LinearMap.id) (e : h A = 0)
    (y : Y) (b : Geo.D Y) : h (vary A y b) = 0 := by
  rw [vary,map_add,map_add,map_smul,e,identity_trace d tr,← pull_apply,tr,LinearMap.id_apply,
      smul_eq_mul,mul_one,zero_add,twice]
end

-- CycleSigns
/-! Only kernel vectors contribute to the normalized character. Rank one has a positive term. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

variable {h r : Geo.D (MatL Y Y)}
variable [Fintype Y] {C : Y → MatL Y Y}
    (d : finrank F Y = 3) (base : ∀ y ∈ pts Y, IsBase y (C y))

omit [Fintype Y] in
theorem vary_sign [Fintype (Geo.D Y)] (d : finrank F Y = 3) (zero : r LinearMap.id = 0)
    (A : MatL Y Y) (y : Y) :
    ∑ b : Geo.D Y, sign (r (vary A y b)) =
      if pull r y = 0 then sign (r A)*8 else 0 := by
  have i (b : Geo.D Y) :
      sign (r (vary A y b)) = sign (r A) * sign (b (pull r y)) := by
    rw [vary,map_add,map_add,map_smul,zero,smul_zero,add_zero,← pull_apply,sign_add]
  simp_rw [i]
  rw [← Finset.mul_sum,character_all,d]
  split <;> simp

include base in
theorem positive_term (one : rho (pull r) = 1) (zero : r LinearMap.id = 0) :
    ∃ y ∈ (pts Y).filter (fun y => y ∈ (pull r).ker), r (C y) = 0 := by
  obtain ⟨b,y,_,ny,e⟩ := atom_of_rank one
  have p : r = probeL b y := pull_ext (e.symm.trans (pull_probe b y).symm)
  have z : b y = 0 := by rw [p] at zero; exact zero
  have m := mem_pts.mpr ny
  refine ⟨y,Finset.mem_filter.mpr ⟨m,?_⟩,?_⟩
  · rw [← e,LinearMap.mem_ker,LinearMap.smulRight_apply,z,zero_smul]
  rw [p]
  change b (C y y) = 0
  rw [(base y m).1,z]

include d base in
theorem kernel_signs (zero : r LinearMap.id = 0) :
    -1 ≤ ∑ y ∈ (pts Y).filter (fun y => y ∈ (pull r).ker), sign (r (C y)) := by
  let P := (pts Y).filter (fun y => y ∈ (pull r).ker)
  have size := card_in (pull r).ker
  change P.card + 1 = _ at size
  have rank := (pull r).finrank_range_add_finrank_ker
  change rho (pull r) + _ = _ at rank
  have lower (S : Finset Y) : -(S.card : ℤ) ≤ ∑ y ∈ S, sign (r (C y)) := by
    have t := Finset.sum_le_sum (s:=S) (fun y _ => (show ∀ a : F, (-1:ℤ) ≤ sign a by decide) (r (C y)))
    simpa using t
  by_cases z : rho (pull r) = 0
  · rw [(pull_zero _).mp ((rho_zero _).mp z)]
    simp [sign]
  by_cases k : rho (pull r) = 1
  · obtain ⟨y,m,h⟩ := positive_term base k zero
    rw [show finrank F (pull r).ker = 2 by omega] at size
    have q := lower (P.erase y)
    have t := Finset.card_erase_add_one (s:=P) m
    change -1 ≤ ∑ y ∈ P, sign (r (C y))
    rw [← Finset.sum_erase_add P _ m,h,show sign 0 = 1 by decide]
    omega
  have w : finrank F (pull r).ker ≤ 1 := by omega
  have l := lower P
  change -1 ≤ ∑ y ∈ P, sign (r (C y))
  interval_cases hx : finrank F (pull r).ker <;> omega
end

-- SevenBases
/-! The seven affine three-spaces are disjoint and cancel all but at most eight excess hits. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

variable {h r : Geo.D (MatL Y Y)}
variable [Fintype Y] {C : Y → MatL Y Y}
    (d : finrank F Y = 3) (base : ∀ y ∈ pts Y, IsBase y (C y))

variable [Fintype (Geo.D Y)]

def groupAt (C : Y → MatL Y Y) (y : Y) := Finset.univ.image (vary (C y) y)
def cycles (C : Y → MatL Y Y) := (pts Y).biUnion (groupAt C)

include base in
omit [FiniteDimensional F Y] in
theorem disjoint_groups : Set.PairwiseDisjoint (pts Y : Set Y) (groupAt C) := by
  intro y a z b n
  apply Finset.disjoint_left.mpr
  intro X m k
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨g,_,e⟩ := Finset.mem_image.mp k
  have eq : vary (C y) y f z = (1:F) • z := by rw [← e,one_smul,vary_same (base _ b)]
  exact (vary_only (base _ a) f z 1 eq).elim (mem_pts.mp b) (Ne.symm n)

include d base in
theorem cycles_card : (cycles C).card = 56 := by
  have step (y) (m : y ∈ pts Y) : (groupAt C y).card = 8 := by
    rw [groupAt,Finset.card_image_of_injective _ (vary_inj d _ (mem_pts.mp m)),
        Finset.card_univ,cardF,finrank_linearMap_self,d]
    decide
  have k := pts_count (X:=Y)
  rw [d] at k
  rw [cycles,Finset.card_biUnion (disjoint_groups base),Finset.sum_congr rfl step,
      Finset.sum_const,smul_eq_mul]
  omega

include d base in
theorem cycles_bias (zero : r LinearMap.id = 0) : -8 ≤ bias (cycles C) r := by
  have p (y) (m : y ∈ pts Y) :
      (∑ A ∈ groupAt C y, sign (r A)) =
        if y ∈ (pull r).ker then sign (r (C y))*8 else 0 := by
    rw [groupAt,Finset.sum_image (vary_inj d _ (mem_pts.mp m)).injOn,
        vary_sign d zero,LinearMap.mem_ker]
  rw [bias,cycles,Finset.sum_biUnion (disjoint_groups base),Finset.sum_congr rfl p,
      ← Finset.sum_filter,← Finset.sum_mul]
  have k := kernel_signs d base zero
  omega

include d base in
theorem cycle_property (tr : pull h = LinearMap.id) (kill : ∀ y ∈ pts Y, h (C y) = 0)
    {A : MatL Y Y} (m : A ∈ cycles C) : rho A = 3 ∧ h A = 0 := by
  obtain ⟨y,n,s⟩ := Finset.mem_biUnion.mp m
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp s
  exact ⟨vary_rank d (base _ n) _,vary_zero d tr (kill _ n) _ _⟩
end

-- TraceSubset
/-! A 56-element subset of the trace kernel with a uniform bound on every linear test. -/
section
variable {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]

variable {h r : Geo.D (MatL Y Y)}

theorem trace_subset (d : finrank F Y = 3) (tr : pull h = LinearMap.id) :
    ∃ S : Finset (MatL Y Y), S.card = 56 ∧ (∀ A ∈ S, rho A = 3 ∧ h A = 0) ∧
      ∀ r : Geo.D (MatL Y Y), -8 ≤ bias S r := by
  obtain ⟨_,_⟩ := binary_size Y
  obtain ⟨_,_⟩ := binary_size (Geo.D Y)
  have get (y : Y) : ∃ A : MatL Y Y, y ∈ pts Y → IsBase y A ∧ h A = 0 := by
    by_cases n : y = 0
    · exact ⟨0,fun m => (mem_pts.mp m n).elim⟩
    obtain ⟨A,q⟩ := cycle_base d tr n
    exact ⟨A,fun _ => q⟩
  choose C g using get
  have base (y) (m : y ∈ pts Y) := (g y m).1
  have hyp (y) (m : y ∈ pts Y) := (g y m).2
  have inS (A) (m : A ∈ cycles C) := cycle_property d base tr hyp m
  refine ⟨cycles C,cycles_card d base,inS,fun r => ?_⟩
  rcases binary_scalar (r LinearMap.id) with z|z
  · exact cycles_bias d base z
  have e : (r+h) LinearMap.id = 0 := by
    rw [LinearMap.add_apply,z,identity_trace d tr,twice]
  have eq : bias (cycles C) r = bias (cycles C) (r+h) := by
    apply Finset.sum_congr rfl
    intro A m
    rw [LinearMap.add_apply,(inS A m).2,add_zero]
  rw [eq]
  exact cycles_bias d base e
end

-- ThreeHits
/-! Transport through the full-rank restriction and compare the 56-element subset to the demand. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

omit [Fintype I] in
theorem normalized_subset (three : colRank j l = 3) :
    ∃ E : Finset M, E ⊆ cut (invertibles j) l ∧ E.card = 56 ∧
       ∀ r : Geo.D M, record E r ≤ 32 := by
  let H := pull (l.comp j)
  have sur : Function.Surjective H := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (three.trans g.nx.symm))
  have bij : Function.Bijective H :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (g.ny.trans g.nx.symm)).mpr sur,sur⟩
  let p := (LinearEquiv.ofBijective H bij).symm
  let K : MatL (MatL Y Y) M := j.comp (pre p.toLinearMap)
  have inj : Function.Injective K := g.inj.comp (pre_inj p.surjective)
  have tr : pull (l.comp K) = LinearMap.id := by
    change pull ((l.comp j).comp (pre p.toLinearMap)) = _
    rw [pull_pre]
    exact LinearMap.ext fun y => (LinearEquiv.ofBijective H bij).symm_apply_apply y
  obtain ⟨S,d,h,w⟩ := trace_subset g.ny tr
  have size : (S.image K).card = 56 := (Finset.card_image_of_injective S inj).trans d
  refine ⟨S.image K,?_,size,?_⟩
  · intro x m
    obtain ⟨A,n,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨pre p.toLinearMap A,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(pre_rho p.surjective A).trans (h A n).1⟩,rfl⟩,(h A n).2⟩
  intro r
  have lo : -8 ≤ bias (S.image K) r := by
    rw [bias,Finset.sum_image inj.injOn]
    exact w (r.comp K)
  rw [bias_count,size,← hit_count] at lo
  omega

end Model

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W
variable (eq : ∀ i ∈ mark a b u v t w, (column c i).comp j = l.comp j)
include eq

theorem exclude_three (nw : w ≠ 0) (three : 3 ≤ projected a b u v t w)
    (rk3 : colRank j l = 3) : False := by
  obtain ⟨E,sub,size,up⟩ := g.normalized_subset rk3
  have sz : 3 ≤ (mark a b u v t w).card := by unfold projected at three; omega
  have mem := Finset.card_pos.mp (show 0 < (mark a b u v t w).card by omega)
  have inc : E ⊆ mates a c t (invertibles j) w := by rw [cut_eq W eq mem]; exact sub
  have low := W.demand nw inc
  have len : (rest a b u v t w).card ≤ 31 := g.remaining three
  rw [size] at low
  have small := constant_bound (B:=rest a b u v t w) (f:=fun i => record E (column c i))
    (by exact_mod_cast len) (fun i _ => up (column c i))
  omega

end Model
end

-- ProjectionExclusion
/-! Exclusion at the least projected weight, given only the caps for weights seven through twelve. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

def AtSeven (m k : V → ℤ) : Prop :=
  ∀ z ∈ dirs V, m z = 7 → k z ≤ 22 ∨ (k z ≤ 24 ∧ 92 ≤ ∑ x ∈ dirs V, k x)

namespace Model
variable (g : Model j c (free b u v)) (W : Window a b c u v t (invertibles j))
include g W

theorem projected_exclusion (low : MinimumEight a)
    (short : SmallCaps (projected a b u v t) (counts a c t (invertibles j)))
    (seven : AtSeven (projected a b u v t) (counts a c t (invertibles j))) : False := by
  have bnd := W.projected_bounds short
  have len := total_directions bnd.size
  have pos : (dirs V).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w,mw,min⟩ := Finset.exists_min_image (dirs V) (projected a b u v t) pos
  have lo : 90 ≤ ∑ z ∈ dirs V, counts a c t (invertibles j) z := by
    have h := g.ninety W
    have e := g.pos
    omega
  obtain ⟨_,num,near,_⟩ := least_direction bnd mw min lo (seven w mw)
  have nw := mem_dirs.mp mw
  have three := g.three_hits W low nw
  obtain ⟨i,_,nz,eq⟩ := g.same_mark W near three num
  rcases record_table g.nx g.ny g.inj (column c i) with h|h|h|h
  · exact nz ((pull_zero _).mp ((rho_zero _).mp h.1))
  · exact g.exclude_one W eq near nw three h.1
  · obtain ⟨_,_⟩ := binary_size Y
    exact g.exclude_two W eq nw three h.1
  exact g.exclude_three W eq nw three h.1

end Model
end

-- TwoSection
/-! A seven-dimensional section of a square is determined by any two independent active equations. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable {l : Geo.D M} {T : Finset I}
abbrev sectionOf (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (T : Finset I) : Space :=
  j.range ⊓ away c T

def band (j : MatL (MatL X Y) M) (c : M →ₗ[F] (I → F)) (T : Finset I) :=
  (invertibles j).filter fun x => x ∈ away c T

omit [FiniteDimensional F X] [FiniteDimensional F Y] [Fintype (MatL X Y)] in
theorem two_surjective {p q : Geo.D (MatL X Y)} (np : p ≠ 0) (nq : q ≠ 0) (d : p ≠ q) :
    Function.Surjective (p.prod q) := by
  obtain ⟨x,m,n⟩ := distinguish np d
  obtain ⟨y,k,u⟩ := distinguish nq d.symm
  rintro ⟨a,b⟩
  refine ⟨a • x + b • y,?_⟩
  simp [m,n,k,u]

omit [Fintype (MatL X Y)] [Fintype I] in
theorem Model.pair_section (g : Model j c s) (dim : finrank F (sectionOf j c T) = 7)
    {i k : I} (mi : i ∈ T) (mk : k ∈ T) (np : (column c i).comp j ≠ 0)
    (nq : (column c k).comp j ≠ 0) (d : (column c i).comp j ≠ (column c k).comp j) :
    ∀ x : MatL X Y, column c i (j x) = 0 → column c k (j x) = 0 → j x ∈ away c T := by
  let P := ((column c i).comp j).prod ((column c k).comp j)
  have sur : Function.Surjective P := two_surjective np nq d
  have eq : sectionOf j c T = P.ker.map j := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x m
      obtain ⟨⟨y,rfl⟩,e⟩ := m
      exact ⟨y,LinearMap.mem_ker.mpr (Prod.ext (away_iff.mp e _ mi) (away_iff.mp e _ mk)),rfl⟩
    rw [dim,← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (show Function.Injective (j.domRestrict P.ker) from fun _ _ e => Subtype.ext (g.inj e))]
    have a := P.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,finrank_self,
      finrank_linearMap,g.nx,g.ny] at a
    omega
  intro x e f
  have m : j x ∈ P.ker.map j := ⟨x,LinearMap.mem_ker.mpr (Prod.ext e f),rfl⟩
  rw [← eq] at m
  exact m.2
end

-- SevenSection
/-! At most 31 invertibles in a codimension-two section forces three rank-one equations. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

omit [Fintype I] in
theorem exact_low_pair (l h : Geo.D M)
    (small : ((invertibles j).filter fun x => l x = 0 ∧ h x = 0).card ≤ 31) :
    ((invertibles j).filter fun x => l x = 0 ∧ h x = 0).card = 24 ∧
    colRank j l = 1 ∧ colRank j h = 1 ∧ colRank j (l+h) = 1 := by
  have p := record_table g.nx g.ny g.inj l
  have q := record_table g.nx g.ny g.inj h
  have r := record_table g.nx g.ny g.inj (l+h)
  have a := rank_add_cap l h j
  have b := rank_add_cap (l+h) h j
  have e := rank_add_cap (l+h) l j
  rw [add_assoc,twice,add_zero] at b
  rw [add_comm l h,add_assoc,twice,add_zero,add_comm h l] at e
  have size := orbit_size g.nx g.ny g.inj
  have z := two_equations (invertibles j) (l:=l) (j:=h) size
  dsimp only at p q r z
  rw [bias_count,bias_count,bias_count,← hit_count,← hit_count,← hit_count,size] at z
  omega

variable (dim : finrank F (sectionOf j c T) = 7)
    (small : (band j c T).card ≤ 31)
include dim small

omit [Fintype I] in
theorem pair_at_seven {i k : I} (mi : i ∈ T) (mk : k ∈ T) (np : (column c i).comp j ≠ 0)
    (nq : (column c k).comp j ≠ 0) (d : (column c i).comp j ≠ (column c k).comp j) :
    (band j c T).card = 24 ∧ colRank j (column c i) = 1 ∧
    colRank j (column c k) = 1 ∧ colRank j (column c i+column c k) = 1 := by
  have eq : band j c T = (invertibles j).filter fun x => column c i x = 0 ∧ column c k x = 0 := by
    ext x
    simp only [band,Finset.mem_filter]
    refine ⟨fun ⟨a,b⟩ => ⟨a,away_iff.mp b _ mi,away_iff.mp b _ mk⟩,fun ⟨m,e,f⟩ => ⟨m,?_⟩⟩
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp m
    exact g.pair_section dim mi mk np nq d y e f
  rw [eq] at small ⊢
  exact g.exact_low_pair _ _ small

end Model
end

-- SectionLabels
/-! Find independent labels and constrain every other marked restriction. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

omit [Fintype I] in
theorem next_label (small : (band j c T).card ≤ 31) (l : Geo.D M) :
    ∃ i ∈ T, (column c i).comp j ≠ 0 ∧ (column c i).comp j ≠ l.comp j := by
  by_contra! no
  have le : (invertibles j).filter (fun x => l x = 0) ⊆ band j c T := by
    intro x m
    obtain ⟨z,r⟩ := Finset.mem_filter.mp m
    refine Finset.mem_filter.mpr ⟨z,away_iff.mpr ?_⟩
    intro i p
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp z
    by_cases n : (column c i).comp j = 0
    · exact DFunLike.congr_fun n y
    exact (DFunLike.congr_fun (no i p n) y).trans r
  have f := Finset.card_le_card le
  have d := record_table g.nx g.ny g.inj l
  dsimp only at d
  have b := zero_count (invertibles j) l
  have sz := orbit_size g.nx g.ny g.inj
  omega

variable (dim : finrank F (sectionOf j c T) = 7)
    (small : (band j c T).card ≤ 31)
include dim small

omit [Fintype I] in
theorem label_one {i : I} (m : i ∈ T) (n : (column c i).comp j ≠ 0) :
    (band j c T).card = 24 ∧ colRank j (column c i) = 1 := by
  obtain ⟨k,t,o,d⟩ := g.next_label small (column c i)
  have p := g.pair_at_seven dim small m t n o d.symm
  exact ⟨p.1,p.2.1⟩

omit [Fintype I] in
theorem exact_at_seven : (band j c T).card = 24 := by
  obtain ⟨i,m,n,_⟩ := g.next_label small 0
  exact (g.label_one dim small m n).1

end Model
end

-- SevenFactors
/-! Seven nonzero positions cannot all agree with a fixed atom on one side at maximal rank-one count. -/
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y]

variable {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)}
    {j : MatL (MatL X Y) M} {s : Finset I}

variable [Fintype (MatL X Y)] {a b : M →ₗ[F] (I → F)} {u v t w : V}

variable {l : Geo.D M} {T : Finset I}
namespace Model
variable (g : Model j c s)
include g

variable (dim : finrank F (sectionOf j c T) = 7)
    (small : (band j c T).card ≤ 31)
include dim small

theorem seven_penalty (inc : T ⊆ s) (sz : T.card = 7) (many : 15 ≤ howMany j c s 1)
    (none : blank j c s = 0) : False := by
  let R := rankSet j c s 1
  obtain ⟨f,p,ok,mf,mp⟩ := g.both_factors
  have nz (i) (m : i ∈ T) : (column c i).comp j ≠ 0 := by
    intro z
    have l := how_positive j c s (inc m) ((show colRank j (column c i) = 0 from
      (rho_zero _).mpr ((pull_zero _).mpr z)))
    have b := g.pos
    omega
  have sub : T ⊆ R := fun i m => Finset.mem_filter.mpr
    ⟨inc m,(g.label_one dim small m (nz i m)).2⟩
  obtain ⟨i,m⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  obtain ⟨nf,np,e⟩ := ok i (sub m)
  let A := R.filter fun k => f k = f i
  let B := R.filter fun k => p k = p i
  have cover : T ⊆ A ∪ B := by
    intro k u
    have r := sub u
    obtain ⟨a,b,d⟩ := ok k r
    have side : f k = f i ∨ p k = p i := by
      by_cases z : (column c k).comp j = (column c i).comp j
      · rw [z,← e] at d
        exact Or.inl (smul_unique a b d).1
      have l := (g.pair_at_seven dim small u m (nz k u) (nz i m) z).2.2.2
      rw [colRank,LinearMap.add_comp,pull_add,← d,← e] at l
      exact same_side a nf b np l
    exact Finset.mem_union.mpr (side.imp (fun h => Finset.mem_filter.mpr ⟨r,h⟩)
      (fun h => Finset.mem_filter.mpr ⟨r,h⟩))
  have m₁ : R.card + 2*A.card ≤ 21 := mf (f i) nf
  have m₂ : R.card + 2*B.card ≤ 21 := mp (p i) np
  change 15 ≤ (R.card : ℤ) at many
  have h := (Finset.card_le_card cover).trans (Finset.card_union_le A B)
  omega

end Model
end

end Audit43.Binary.Eight.Block
end

noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical

-- InvPairLine
/-! A rank-one difference for two full-rank slices sharing a kernel. -/
section
variable {x y : M} {t : V}

theorem null_iff (x : M) (t : V) : t ∈ nullPlane x ↔ mv x t = 0 := by
  refine ⟨fun h => mem_orth.mp h _ (mem_line _), fun e => mem_orth.mpr ?_⟩
  intro z hz
  rcases on_line hz with rfl|rfl
  · ext; simp [mv]
  exact e

theorem kernel_line (ht : t ≠ 0) (r : rk x = 3) (z : mv x t = 0) :
    nullPlane x = Submodule.span F {t} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · exact (Submodule.span_singleton_le_iff_mem _ _).mpr ((null_iff x t).mpr z)
  rw [finrank_span_singleton ht]
  have d := dims (lineOf x)
  change rk x + finrank F (nullPlane x) = 4 at d
  rw [r] at d
  exact (Nat.add_left_cancel (show 3 + finrank F (nullPlane x) = 3 + 1 from d)).symm

theorem nz_rank {x : M} (ne : x ≠ 0) : 1 ≤ rk x := by
  by_contra! bad
  have d := dims (lineOf x)
  change rk x + finrank F (nullPlane x) = 4 at d
  have h : nullPlane x = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top (by
    rw [finrank_top,vdim]; omega)
  apply ne
  ext i j
  have v := (null_iff x (unit j)).mp (by rw [h]; exact Submodule.mem_top)
  rw [Costing.entry] at v
  exact congrFun v i

/-- If X and Y have the same kernel and X + Y has rank one, then
    (X+Y)z = Xh implies (X+Y)h = 0. This avoids forming a quotient. -/
theorem difference (same : nullPlane x = nullPlane y) (d : rk (x+y) = 1)
    {z h : V} (eq : mv (x+y) z = mv x h) : mv (x+y) h = 0 := by
  by_cases nz : mv (x+y) z = 0
  · have hx : mv x h = 0 := eq.symm.trans nz
    have hy := (null_iff y h).mp (same ▸ (null_iff x h).mpr hx)
    rw [mv_sum,hx,hy,add_zero]
  have hx : mv x h ≠ 0 := eq ▸ nz
  have hy : mv y h ≠ 0 := by
    intro e
    apply hx
    exact (null_iff x h).mp (same.symm ▸ (null_iff y h).mpr e)
  have z₁ := Geo.values (lineOf (x+y)) ⟨x+y,mem_line _⟩ z
  have z₂ := Geo.values (lineOf (x+y)) ⟨x+y,mem_line _⟩ h
  have line : Submodule.span F {mv (x+y) z} = Geo.Out (lineOf (x+y)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr z₁
    rw [finrank_span_singleton nz,Geo.out_dim,height_line,d]
  rw [← line] at z₂
  change mv (x+y) h ∈ Submodule.span F {mv (x+y) z} at z₂
  apply (on_line z₂).resolve_right
  intro e
  rw [mv_sum,eq] at e
  exact hy (add_left_cancel (e.trans (add_zero _).symm))

/-- The dimension of a space of matrices killed on the left by X. -/
theorem annihilator (x : M) : finrank F (pack (lineOf x)).range + 4*rk x ≤ 16 := by
  have h := LinearMap.finrank_range_le (pack (lineOf x))
  simp only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
  have d := dims (lineOf x)
  unfold rk
  omega

theorem ann_iff (x a : M) :
    a ∈ (pack (lineOf x)).range ↔ ∀ j : Fin 4, mv x (fun i => a i j) = 0 := by
  rw [pack_columns]
  exact forall_congr' fun _ => null_iff _ _
end

-- InvPairKernels
/-! Three groups of product terms. Bounding the sum of the dimensions killed by the three lists on one input. -/
section
variable {H K J : Space} {x y : M}

theorem ambient (P : Space) : finrank F P ≤ 16 :=
  P.finrank_le.trans_eq (show finrank F M = 16 by simp [M,Mat,finrank_pi_fintype])

theorem two_bounds (H K : Space) :
    finrank F H + finrank F K ≤ 16 + finrank F (H ⊓ K : Space) := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (ambient _) _

/-- W is the part of H that can be written as j + k. Both W and K ∩ J
    are killed by X + Y. Their overlap is killed by X. -/
theorem rank_one_bound (r : rk x = 3) (d : rk (x+y) = 1)
    (hk : H ⊓ K ≤ (pack (lineOf x)).range)
    (kj : K ⊓ J ≤ (pack (lineOf (x+y))).range)
    (cut : H ⊓ (J ⊔ K) ≤ (pack (lineOf (x+y))).range) :
    finrank F H + finrank F K + finrank F J ≤ 32 := by
  let W := H ⊓ (J ⊔ K)
  have l := Submodule.finrank_mono (show W ⊔ (K ⊓ J) ≤ (pack (lineOf (x+y))).range from
    sup_le cut kj)
  have o : W ⊓ (K ⊓ J) ≤ (pack (lineOf x)).range :=
    le_trans (inf_le_inf (show W ≤ H from inf_le_left) inf_le_left) hk
  have a := Submodule.finrank_mono o
  have p := annihilator x
  have q := annihilator (x+y)
  rw [r] at p
  rw [d] at q
  have u := Submodule.finrank_sup_add_finrank_inf_eq W (K ⊓ J)
  have t := two_bounds H (J ⊔ K)
  have v := Submodule.finrank_sup_add_finrank_inf_eq K J
  rw [sup_comm K J] at v
  unfold W at *
  omega

theorem high_bound (r : rk x = 3) (s : rk y = 3) (d : 2 ≤ rk (x+y))
    (hk : H ⊓ K ≤ (pack (lineOf x)).range)
    (hj : H ⊓ J ≤ (pack (lineOf y)).range)
    (kj : K ⊓ J ≤ (pack (lineOf (x+y))).range) :
    finrank F H + finrank F K + finrank F J ≤ 32 := by
  have p := Submodule.finrank_mono hk
  have q := Submodule.finrank_mono hj
  have t := Submodule.finrank_mono kj
  have i := annihilator x
  have j := annihilator y
  have k := annihilator (x+y)
  have u := two_bounds H K
  have v := two_bounds H J
  have w := two_bounds K J
  omega

/-- A, P and Q are killed on the common positions, the positions
    exclusive to X and the positions exclusive to Y respectively.
    The only needed relation is (X+Y)Q = XA whenever A = Q + P. -/
theorem kernel_bound (r : rk x = 3) (s : rk y = 3) (ne : x ≠ y)
    (same : nullPlane x = nullPlane y)
    (rel : ∀ A ∈ H, ∀ P ∈ K, ∀ Q ∈ J, A = Q + P → ∀ j : Fin 4,
      mv (x+y) (fun i => Q i j) = mv x (fun i => A i j)) :
    finrank F H + finrank F K + finrank F J ≤ 32 := by
  have hk : H ⊓ K ≤ (pack (lineOf x)).range := by
    intro A ha
    apply (ann_iff _ _).mpr
    intro j
    have h := rel A ha.1 A ha.2 0 (J.zero_mem) (zero_add A).symm j
    rw [← h]
    ext; simp [mv]
  have kj : K ⊓ J ≤ (pack (lineOf (x+y))).range := by
    intro A ha
    apply (ann_iff _ _).mpr
    intro j
    rw [rel 0 H.zero_mem A ha.1 A ha.2 (twice _).symm j]
    ext; simp [mv]
  have pos := nz_rank ((Square.add_zero_iff _ _).not.mpr ne)
  by_cases d : rk (x+y) = 1
  · apply rank_one_bound r d hk kj
    intro A ha
    obtain ⟨Q,hq,P,hp,e⟩ := Submodule.mem_sup.mp ha.2
    apply (ann_iff _ _).mpr
    exact fun j => difference same d (rel A ha.1 P hp Q hq e.symm j)
  apply high_bound r s (by omega) hk _ kj
  intro A ha
  apply (ann_iff _ _).mpr
  intro j
  have h := rel A ha.1 0 K.zero_mem A ha.2 (add_zero A).symm j
  rw [mv_sum] at h
  exact add_left_cancel (h.trans (add_zero _).symm)
end

-- InvPairCost
/-! Apply the kernel bound to the actual labels of a trilinear decomposition. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {D : Space} {h : D →ₗ[F] (I → F)}

omit [Fintype I] in
theorem dim_cut (a : M →ₗ[F] (I → F)) (s : Finset I) :
    16 ≤ s.card + finrank F (away a s) := by
  let l := (readAt s).comp a
  have e := l.finrank_range_add_finrank_ker
  rw [show finrank F M = 16 by simp [M,Mat,finrank_pi_fintype]] at e
  have b := Submodule.finrank_le l.range
  rw [finrank_pi,Fintype.card_coe] at b
  exact e.ge.trans (Nat.add_le_add_right b _)

theorem three_cuts (a : M →ₗ[F] (I → F)) (s t : Finset I) :
    48 ≤ Fintype.card I +
      (finrank F (away a (s ∩ t)) + finrank F (away a (s \ t)) + finrank F (away a (t \ s))) := by
  have h := dim_cut a (s ∩ t)
  have k := dim_cut a (s \ t)
  have j := dim_cut a (t \ s)
  have p := Finset.card_sdiff_add_card_inter s t
  have q := Finset.card_sdiff_add_card_inter t s
  have u := Finset.card_union_add_card_inter s t
  rw [Finset.inter_comm t s] at q
  have l := Finset.card_le_univ (s ∪ t)
  omega

theorem product_relation (rep : Formula D h a b) (x y : D)
    (A : M) (ha : A ∈ away a (ones h Finset.univ x ∩ ones h Finset.univ y))
    (P : M) (hp : P ∈ away a (ones h Finset.univ x \ ones h Finset.univ y))
    (Q : M) (hq : Q ∈ away a (ones h Finset.univ y \ ones h Finset.univ x))
    (e : A = Q + P) (j : Fin 4) :
    mv (x.val+y.val) (fun i => Q i j) = mv x.val (fun i => A i j) := by
  ext k
  rw [← probe,← probe]
  change trABC Q _ (x+y).val = _
  rw [rep,rep,map_add]
  unfold tri
  apply Finset.sum_congr rfl
  intro i _
  have ux := Finset.mem_univ i
  change (h x i + h y i) * _ * _ = _
  rcases binary_scalar (h x i) with vx|vx <;> rcases binary_scalar (h y i) with vy|vy
  · rw [vx,vy,zero_add,zero_mul,zero_mul,zero_mul,zero_mul]
  · have z := away_iff.mp hq i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨ux,vy⟩,fun m => zero_ne_one (vx.symm.trans (Finset.mem_filter.mp m).2)⟩)
    simp [vx,z]
  · have z := away_iff.mp hp i (Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨ux,vx⟩,fun m => zero_ne_one (vy.symm.trans (Finset.mem_filter.mp m).2)⟩)
    rw [vy,add_zero,e,map_add,Pi.add_apply,z,add_zero]
  · have z := away_iff.mp ha i
      (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨ux,vx⟩,Finset.mem_filter.mpr ⟨ux,vy⟩⟩)
    simp only [vx,vy,twice,z,zero_mul,mul_zero]

theorem pair_cost {x y : M} (mx : x ∈ D) (my : y ∈ D)
    (r : rk x = 3) (s : rk y = 3) (ne : x ≠ y) (same : nullPlane x = nullPlane y) :
    Cost D 16 := by
  intro I inst h a b rep
  let p : D := ⟨x,mx⟩
  let q : D := ⟨y,my⟩
  have u := kernel_bound r s ne same (product_relation (show Formula D h a b from rep) p q)
  have d := three_cuts a (ones h Finset.univ p) (ones h Finset.univ q)
  omega
end

-- InvPairSupport
/-! Disjoint elimination in the ambient square and the 22-position bound for any pair of invertibles. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {H : Space} {s : Finset I}

theorem pivot_counts {g : V →ₗ[F] (I → F)} (lo : Bounds23 g)
    (cap : Fintype.card I ≤ 42) (p : Finset I) :
    (16 ≤ p.card → 2 ≤ finrank F ((readAt p).comp g).range) ∧
    (20 ≤ p.card → 3 ≤ finrank F ((readAt p).comp g).range) := by
  let l := (readAt p).comp g
  have d := l.finrank_range_add_finrank_ker
  rw [vdim] at d
  have fit (Q : Submodule F V) (le : Q ≤ l.ker) (z : Q) : onSet pᶜ (g z.val) := by
    intro i hi
    exact congrFun (LinearMap.mem_ker.mp (le z.property)) ⟨i,by simpa using hi⟩
  change (16 ≤ p.card → 2 ≤ finrank F l.range) ∧ (20 ≤ p.card → 3 ≤ finrank F l.range)
  constructor
  · intro e
    by_contra! bad
    obtain ⟨Q,le,sz⟩ := take_dim l.ker (show 3 ≤ finrank F l.ker by omega)
    have z := lo.2.1 Q sz _ (fit Q le)
    rw [Finset.card_compl] at z
    omega
  intro e
  by_contra! bad
  obtain ⟨Q,le,sz⟩ := take_dim l.ker (show 2 ≤ finrank F l.ker by omega)
  have z := lo.1 Q sz _ (fit Q le)
  rw [Finset.card_compl] at z
  omega

theorem square_support (e : Exact a b c) (cap : Fintype.card I ≤ 42)
    (pa : Profile23 a) (pb : Profile23 b) (nt : t ≠ 0) (nu : u ≠ 0)
    (kt : t ∈ orth H) (ku : H ≤ (rowAction u).ker)
    {n : ℕ} (price : Cost H n) (floor : 16 ≤ n) (fit : Fits c H s) :
    n + 6 ≤ s.card := by
  obtain ⟨p,hp,ps⟩ := trim fit
  have d := pays e price hp (imageRuling t) (ruling u)
    (fun z v w => common_kills t v w z.val (mem_orth.mp kt _ z.property))
    (fun z x y => Audit43.kills x u y ⟨z.val,ku z.property⟩)
  have al := pivot_counts (pa t nt).2 cap p
  have bl := pivot_counts (pb u nu).1 cap p
  have le := Finset.card_le_card ps
  omega

omit [Fintype I] in
theorem fit_line {x : M} (m : onSet s (c x)) : Fits c (lineOf x) s := by
  intro z hz
  rcases on_line hz with rfl|rfl
  · intro i _; rw [map_zero,Pi.zero_apply]
  exact m

theorem pair_support (f : Setup a b c u v) {D : Finset M} (nt : t ≠ 0)
    (inD : ∀ x ∈ D, x ∈ neighbour b c u v ∧ rk x = 3 ∧ mv x t = 0) :
    ∀ x ∈ D, ∀ y ∈ D, x ≠ y → ∀ s : Finset I, onSet s (c x) → onSet s (c y) → 22 ≤ s.card := by
  intro x hx y hy ne s sx sy
  obtain ⟨mx,rx,zx⟩ := inD x hx
  obtain ⟨my,ry,zy⟩ := inD y hy
  let P := lineOf x ⊔ lineOf y
  have ix : x ∈ P := (show lineOf x ≤ P from le_sup_left) (mem_line _)
  have iy : y ∈ P := (show lineOf y ≤ P from le_sup_right) (mem_line _)
  have same := (kernel_line nt rx zx).trans (kernel_line nt ry zy).symm
  have d := pair_cost ix iy rx ry ne same
  have ku : P ≤ (rowAction u).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (f.kills mx)))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (f.kills my)))
  have kt : t ∈ orth P := by
    apply mem_orth.mpr
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    rw [mv_sum,mem_orth.mp ((null_iff x t).mpr zx) _ hp,
      mem_orth.mp ((null_iff y t).mpr zy) _ hq,add_zero]
  have fit : Fits c P s := by
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hz
    exact on_add (fit_line sx _ hp) (fit_line sy _ hq)
  exact square_support f.exact f.card f.pa f.pb nt f.row kt ku d le_rfl fit
end

end Audit43.Binary.Eight.InvPair
end

-- InvPairWindow
/-! Lower bounds for sums of weights in the invertible window. -/
noncomputable section
namespace Audit43.Binary.Eight.InvPair
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square
open scoped Classical
open Block Fixed

variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {u v t : V} {D E : Finset M} {x y z w : M} {s : Finset I}

theorem window (f : Setup a b c u v) (nt : t ≠ 0)
    (inD : ∀ x ∈ D, x ∈ neighbour b c u v ∧ rk x = 3 ∧ mv x t = 0) :
    Window a b c u v t D := ⟨f,nt,inD,pair_support f nt inD⟩

theorem small_rank (f : Setup a b c u v) (mx : x ∈ neighbour b c u v)
    (nx : x ≠ 0) (wx : weight c x ≤ 8) : rk x = 1 := by
  have p := (test_budget f.exact x).1
  have d := nz_rank nx
  by_contra! bad
  have h := f.middle mx (by omega)
  omega

theorem no_light (f : Setup a b c u v) (mx : x ∈ neighbour b c u v)
    (my : y ∈ neighbour b c u v) (nx : x ≠ 0) (ny : y ≠ 0) (nz : x + y ≠ 0)
    (wx : weight c x ≤ 8) (wy : weight c y ≤ 8) (wz : weight c (x+y) ≤ 8) : False := by
  have h := ruling_sum f.pc
    (common_factor (small_rank f mx nx wx) (small_rank f my ny wy)
      (small_rank f ((neighbour b c u v).add_mem mx my) nz wz))
  omega

variable (g : Window a b c u v t D)
include g

theorem pair_total (mx : x ∈ D) (my : y ∈ D) (ne : x ≠ y) :
    44 ≤ weight c x + weight c y + weight c (x+y) := by
  let p := supp c x ∪ supp c y
  have sx : onSet p (c x) := fun _ n => miss fun t => n (Finset.mem_union_left _ t)
  have sy : onSet p (c y) := fun _ n => miss fun t => n (Finset.mem_union_right _ t)
  have lo := g.pair x mx y my ne p sx sy
  have b := Finset.card_union_add_card_inter (supp c x) (supp c y)
  have k := (TwentyOne.hit_pair (c.domRestrict ⊤) ⟨x,Submodule.mem_top⟩ ⟨y,Submodule.mem_top⟩).1
  change weight c (x+y) + 2 * (supp c x ∩ supp c y).card = weight c x + weight c y at k
  unfold p at lo
  unfold weight at *
  omega

theorem three_total (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (sz : onSet s (c z)) :
    132 + weight c (x+y+z) ≤ weight c x + weight c y + weight c z + 4*s.card := by
  have p := pair_total g mx my xy
  have q := pair_total g mx mz xz
  have r := pair_total g my mz yz
  have k := triple_hits sx sy sz
  omega

theorem fit_triple (mx : x ∈ D) (my : y ∈ D) (mz : z ∈ D)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (sx : onSet s (c x)) (sy : onSet s (c y)) (sz : onSet s (c z)) (cap : s.card ≤ 22) :
    x+y+z ≠ 0 ∧ 52 ≤ weight c x + weight c y + weight c z ∧
    weight c (x+y+z) + 44 ≤ weight c x + weight c y + weight c z := by
  have nz : x+y+z ≠ 0 := by
    intro e
    have i := (g.pointwise mx).1
    have j := (g.pointwise my).1
    have k := (g.pointwise mz).1
    have h := pair_hits sx sy
    rw [(Square.add_zero_iff _ _).mp e] at h
    omega
  have p := three_total g mx my mz xy xz yz sx sy sz
  have q := weight_low g.setup.low nz
  exact ⟨nz, by omega, by omega⟩

end Audit43.Binary.Eight.InvPair
end
