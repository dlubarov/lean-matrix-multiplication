import Binary425

/-!
# The cost of the three projections

Theorem rank32_iff characterizes a length-32 bilinear algorithm by a
12-dimensional subspace and the span of its lifts. Theorem simultaneous bounds
the number of terms with both inputs of rank two. Theorems reduction,
eleven and frontier use explicit finite hypotheses. The C++ searches
are separate from the Lean proof.
-/
set_option autoImplicit false
namespace Projection425
open Module
abbrev F := ZMod 2
abbrev L := Matrix (Fin 4) (Fin 2) F
abbrev R := Matrix (Fin 2) (Fin 5) F
abbrev Z := Matrix (Fin 4) (Fin 5) F
abbrev X := Fin 4 → F
abbrev Y := Fin 5 → F
variable {J : Type} [Fintype J]

noncomputable def combine (a : J → Z) : (J → F) →ₗ[F] Z where
  toFun w := ∑ j, w j • a j
  map_add' w z := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum, mul_smul]

noncomputable def cost (a : J → Z) : ℕ := finrank F (combine a).range

noncomputable def size (h : J → Prop) : ℕ := by
  classical
  exact Fintype.card {i // h i}

theorem one_direction (q m : J → Z) (h : J → Prop)
    (van : ∀ i, ¬h i → q i = 0 ∧ m i = 0)
    (out : ∀ z : Z, ∃ w : J → F, combine q w = 0 ∧ combine m w = z) :
    20 + cost q ≤ size h := by
  classical
  let I := {j // h j}
  let f := combine (fun i : I => q i.val)
  let g := combine (fun i : I => m i.val)
  have cut (a : J → Z) (hz : ∀ i, ¬h i → a i = 0) (w : J → F) :
      combine (fun i : I => a i.val) (fun i => w i.val) = combine a w := by
    change (∑ i : {j // h j}, w i.val • a i.val) = ∑ j, w j • a j
    rw [← Fintype.sum_subtype_add_sum_subtype h (fun j => w j • a j)]
    have z : (∑ j : {j // ¬h j}, w j.val • a j.val) = 0 := by
      apply Finset.sum_eq_zero
      exact fun j _ => by rw [hz j.val j.property, smul_zero]
    rw [z, add_zero]
  have le : (combine q).range ≤ f.range := by
    rintro _ ⟨w, rfl⟩
    exact ⟨fun i => w i.val, cut q (fun j hj => (van j hj).1) w⟩
  have surj : Function.Surjective (g.domRestrict f.ker) := by
    intro z
    obtain ⟨w,hq,hm⟩ := out z
    exact ⟨⟨fun i => w i.val, LinearMap.mem_ker.mpr
      ((cut q (fun j hj => (van j hj).1) w).trans hq)⟩,
      (cut m (fun j hj => (van j hj).2) w).trans hm⟩
  have a := Submodule.finrank_mono le
  have b := LinearMap.finrank_le_finrank_of_surjective surj
  have c := f.finrank_range_add_finrank_ker
  rw [finrank_pi] at c
  have dimZ : finrank F Z = 20 := by simp [Z, finrank_matrix]
  rw [dimZ] at b
  change 20 + finrank F (combine q).range ≤ Fintype.card I
  omega

def prod (x : J → X) (v : J → Y) (i : J) : Z :=
  Matrix.of fun a b => x i a * v i b

def Spans (x y : J → X) (u v : J → Y) : Prop :=
  ∀ z : Z, ∃ w : J → F, combine (prod x v) w = z ∧ combine (prod x u) w = 0 ∧
    combine (prod y v) w = 0 ∧ combine (prod y u) w = z

theorem prodL (x y : J → X) (u : J → Y) (w : J → F) :
    combine (prod (x+y) u) w = combine (prod x u) w + combine (prod y u) w := by
  ext a b
  simp [combine, Matrix.sum_apply, prod, add_mul, mul_add, Finset.sum_add_distrib]
theorem prodR (x : J → X) (u v : J → Y) (w : J → F) :
    combine (prod x (u+v)) w = combine (prod x u) w + combine (prod x v) w := by
  ext a b
  simp [combine, Matrix.sum_apply, prod, mul_add, Finset.sum_add_distrib]

def full {V : Type} [Add V] [Zero V] (a b : J → V) (j : J) : Prop :=
  a j ≠ 0 ∧ b j ≠ 0 ∧ (a+b) j ≠ 0

theorem active {V : Type} [AddMonoid V] (a b : J → V) :
    size (fun j => a j ≠ 0) + size (fun j => b j ≠ 0) + size (fun j => (a+b) j ≠ 0)
    ≤ 2 * Fintype.card J + size (full a b) := by
  classical
  simp only [size, Fintype.card_subtype, Finset.card_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have he : 2 * Fintype.card J = ∑ _j : J, (2 : ℕ) := by simp [Nat.mul_comm]
  rw [he, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [full]
  split_ifs <;> simp_all

noncomputable def total (x y : J → X) (u v : J → Y) : ℕ :=
  cost (prod x u) + cost (prod y v) + cost (prod (x+y) (u+v))

theorem bounds (x y : J → X) (u v : J → Y) (s : Spans x y u v) :
    60 + total x y u v ≤ 2 * Fintype.card J + size (full x y) ∧
    60 + total x y u v ≤ 2 * Fintype.card J + size (full u v) := by
  have left (a : J → X) (b c : J → Y)
      (out : ∀ z : Z, ∃ w, combine (prod a b) w = 0 ∧ combine (prod a c) w = z) :
      20 + cost (prod a b) ≤ size (fun i => a i ≠ 0) := by
    apply one_direction _ _ _ _ out
    intro i hi
    rw [not_ne_iff] at hi
    constructor <;> ext <;> simp [prod,hi]
  have right (a c : J → X) (b : J → Y)
      (out : ∀ z : Z, ∃ w, combine (prod a b) w = 0 ∧ combine (prod c b) w = z) :
      20 + cost (prod a b) ≤ size (fun i => b i ≠ 0) := by
    apply one_direction _ _ _ _ out
    intro i hi
    rw [not_ne_iff] at hi
    constructor <;> ext <;> simp [prod,hi]
  have l₁ := left x u v (by
    intro z
    obtain ⟨w,h₁,h₂,_,_⟩ := s z
    exact ⟨w,h₂,h₁⟩)
  have l₂ := left y v u (by
    intro z
    obtain ⟨w,_,_,h₃,h₄⟩ := s z
    exact ⟨w,h₃,h₄⟩)
  have r₁ := right x y u (by
    intro z
    obtain ⟨w,_,h₂,_,h₄⟩ := s z
    exact ⟨w,h₂,h₄⟩)
  have r₂ := right y x v (by
    intro z
    obtain ⟨w,h₁,_,h₃,_⟩ := s z
    exact ⟨w,h₃,h₁⟩)
  have l₃ := left (x+y) (u+v) v (by
    intro z
    obtain ⟨w,h₁,h₂,h₃,h₄⟩ := s z
    exact ⟨w,by simp only [prodL,prodR,h₁,h₂,h₃,h₄,zero_add,add_zero,ZModModule.add_self],
      by rw [prodL,h₁,h₃,add_zero]⟩)
  have r₃ := right (x+y) x (u+v) (by
    intro z
    obtain ⟨w,h₁,h₂,h₃,h₄⟩ := s z
    exact ⟨w,by simp only [prodL,prodR,h₁,h₂,h₃,h₄,zero_add,add_zero,ZModModule.add_self],
      by rw [prodR,h₂,h₁,zero_add]⟩)
  have al := active x y
  have ar := active u v
  unfold total
  constructor <;> omega

def cols (a : J → L →ₗ[F] F) (k : Fin 2) : J → X := fun t i => a t (Matrix.single i k 1)
def rows (b : J → R →ₗ[F] F) (k : Fin 2) : J → Y := fun t j => b t (Matrix.single k j 1)

theorem realize (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t) :
    Spans (cols a 0) (cols a 1) (rows b 1) (rows b 0) := by
  have unit (i : Fin 4) (j : Fin 5) (k l : Fin 2) :
      combine (prod (cols a k) (rows b l)) (fun t => p t i j) =
        if k = l then Matrix.single i j 1 else 0 := by
    ext s r
    have hh := congrArg (fun M : Z => M i j)
      (formula (Matrix.single s k 1) (Matrix.single l r 1))
    change (∑ t, p t i j • prod (cols a k) (rows b l) t) s r = _
    simp only [Matrix.sum_apply, Matrix.smul_apply,smul_eq_mul,prod,cols,rows,
      Matrix.of_apply, mul_comm (p _ i j)] at *
    by_cases he : k = l
    · subst l
      rw [Matrix.single_mul_single_same] at hh
      rw [ite_eq_left rfl]
      rw [← hh]
      simp [Matrix.single_apply, eq_comm]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ he] at hh
      rw [ite_eq_right he]
      exact hh.symm
  intro z
  refine ⟨∑ i, ∑ j, z i j • (fun t => p t i j), ?_⟩
  simp only [map_sum, map_smul, unit]
  simp [Matrix.smul_single, ← Matrix.matrix_eq_sum_single]

/-- In a length-32 binary algorithm, each input has at least d - 4 coefficient
matrices of rank two, where d is the sum of the three projection dimensions. -/
theorem matrix_multiplication (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    let d := total (cols a 0) (cols a 1) (rows b 1) (rows b 0)
    d ≤ 4 + size (full (cols a 0) (cols a 1)) ∧
    d ≤ 4 + size (full (rows b 1) (rows b 0)) := by
  have h := bounds _ _ _ _ (realize a b p formula)
  dsimp only
  omega

/-! ## Extracting a set of triangles

Here a triangle is represented by its ordered vertices (x,u) and (y,v).
Independence in the quotient forces all six input vectors to be nonzero.
-/

noncomputable def joint (x y : J → X) (u v : J → Y) : Submodule F Z :=
  (combine (prod x u)).range ⊔ (combine (prod y v)).range ⊔
  (combine (prod (x+y) (u+v))).range

theorem joint_le_total (x y : J → X) (u v : J → Y) :
    finrank F (joint x y u v) ≤ total x y u v := by
  have h₁ := Submodule.finrank_sup_add_finrank_inf_eq
    (combine (prod x u)).range (combine (prod y v)).range
  have h₂ := Submodule.finrank_sup_add_finrank_inf_eq
    ((combine (prod x u)).range ⊔ (combine (prod y v)).range)
    (combine (prod (x+y) (u+v))).range
  unfold joint total cost
  omega

theorem restrict_le {I : Type} [Fintype I] (a : J → Z) (f : I → J) :
    (combine (a ∘ f)).range ≤ (combine a).range := by
  classical
  rintro _ ⟨w,rfl⟩
  change ∑ i, w i • a (f i) ∈ (combine a).range
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  exact ⟨Pi.single (f i) 1, by simp [combine, Pi.single_apply, ite_smul]⟩

theorem joint_restrict {I : Type} [Fintype I] (x y : J → X) (u v : J → Y) (f : I → J) :
    joint (x ∘ f) (y ∘ f) (u ∘ f) (v ∘ f) ≤ joint x y u v :=
  sup_le_sup (sup_le_sup (restrict_le (prod x u) f) (restrict_le (prod y v) f))
    (restrict_le (prod (x+y) (u+v)) f)

def IndependentCrosses (x y : J → X) (u v : J → Y) : Prop :=
  LinearIndependent F ((joint x y u v).mkQ ∘ prod x v)

theorem extract (x y : J → X) (u v : J → Y) (s : Spans x y u v)
    {n : ℕ} (hn : n + finrank F (joint x y u v) ≤ 20) :
    ∃ f : Fin n → J, IndependentCrosses (x ∘ f) (y ∘ f) (u ∘ f) (v ∘ f) := by
  let E := joint x y u v
  let c := E.mkQ ∘ prod x v
  have eq : Submodule.span F (Set.range c) = ⊤ := by
    apply top_unique
    intro t _
    obtain ⟨z,rfl⟩ := E.mkQ_surjective t
    obtain ⟨w,hw,_⟩ := s z
    rw [← hw]
    change E.mkQ (∑ i, w i • prod x v i) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have le : n ≤ finrank F (Submodule.span F (Set.range c)) := by
    rw [eq,finrank_top]
    have q := E.finrank_quotient_add_finrank
    have z : finrank F Z = 20 := by simp [Z,finrank_matrix]
    change n + finrank F E ≤ 20 at hn
    omega
  obtain ⟨b,hb,_,li⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range c)
  choose t ht using hb
  let f := t ∘ Fin.castLE le
  refine ⟨f, ?_⟩
  let D := joint (x ∘ f) (y ∘ f) (u ∘ f) (v ∘ f)
  have dle : D ≤ E.comap (LinearMap.id : Z →ₗ[F] Z) := joint_restrict x y u v f
  apply LinearIndependent.of_comp (D.mapQ E LinearMap.id dle)
  have hc : c ∘ t = b := funext ht
  rw [← hc] at li
  exact li.comp _ (Fin.castLE_injective le)

/-! ## The dimension of the space of triples at equality -/
noncomputable def defects (x y : J → X) (u v : J → Y) :
    (J → F) →ₗ[F] (Z × Z × Z) :=
  (combine (prod x u)).prod
    ((combine (prod y v)).prod (combine (prod (x+y) (u+v))))

theorem linear_zero {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (g : Matrix m n F →ₗ[F] F) (h : ∀ i j, g (Matrix.single i j 1) = 0)
    (A : Matrix m n F) : g A = 0 := by
  have e : A = ∑ i, ∑ j, A i j • Matrix.single i j (1 : F) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  rw [e]
  simp only [map_sum,map_smul,h,smul_zero,Finset.sum_const_zero]

theorem zero_relation (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F)
    (w : J → F) (hm : combine (prod (cols a 0) (rows b 0)) w = 0)
    (hw : defects (cols a 0) (cols a 1) (rows b 1) (rows b 0) w = 0) :
    ∀ A B, ∑ j, w j * (a j A * b j B) = 0 := by
  simp only [defects,LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hw
  have p := hw.1
  have q := hw.2.1
  have r := hw.2.2
  rw [prodL,prodR,prodR,hm,p,q,zero_add,zero_add,add_zero] at r
  have coord (k l : Fin 2) : combine (prod (cols a k) (rows b l)) w = 0 := by
    have split (i : Fin 2) : i = 0 ∨ i = 1 := by omega
    rcases split k with rfl|rfl <;> rcases split l with rfl|rfl
    · exact hm
    · exact p
    · exact q
    · exact r
  have right (i : Fin 4) (k : Fin 2) (B : R) :
      ∑ j, w j * (a j (Matrix.single i k 1) * b j B) = 0 := by
    let g := ∑ j, (w j * a j (Matrix.single i k 1)) • b j
    have hg : ∀ l s, g (Matrix.single l s 1) = 0 := by
      intro l s
      have hh := congrArg (fun M : Z => M i s) (coord k l)
      change (∑ j, w j • prod (cols a k) (rows b l) j) i s = 0 at hh
      simpa only [prod,cols,rows,Matrix.sum_apply,Matrix.smul_apply,
        Matrix.of_apply,smul_eq_mul,g,LinearMap.sum_apply,
        LinearMap.smul_apply,mul_assoc] using hh
    simpa only [g, LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc]
      using linear_zero g hg B
  intro A B
  let g := ∑ j, (w j * b j B) • a j
  have hg : ∀ i k, g (Matrix.single i k 1) = 0 := by
    intro i k
    simpa only [g,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc,
      mul_comm (b _ B)] using right i k B
  simpa only [g,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_assoc,
    mul_comm (b _ B)] using linear_zero g hg A

theorem irredundant (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) (w : J → F)
    (hz : ∀ A B, ∑ j, w j * (a j A * b j B) = 0) : w = 0 := by
  classical
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have hi1 : w i = 1 := (show ∀ r : F, r ≠ 0 → r = 1 by decide) _ hi
  let q := fun t => p t + w t • p i
  have qi : q i = 0 := by simp [q,hi1,ZModModule.add_self]
  let I := {j : J // j ≠ i}
  have short : ∀ A B, A * B =
      ∑ j : I, (a j.val A * b j.val B) • q j.val := by
    intro A B
    let g := fun t => (a t A * b t B) • q t
    calc
      A * B = ∑ t, g t := by
        rw [formula]
        simp only [g,q,smul_add,smul_smul,mul_comm _ (w _),Finset.sum_add_distrib,
          ← Finset.sum_smul,hz,zero_smul,add_zero]
      _ = ∑ t ∈ Finset.univ.erase i, g t := by
        rw [← Finset.sum_erase_add _ g (Finset.mem_univ i)]
        simp [g,qi]
      _ = _ := Finset.sum_subtype _ (p := fun t => t ≠ i) (by simp) g
  have bound := Binary425.matrix_multiplication (fun t : I => a t.val)
    (fun t : I => b t.val) (fun t : I => q t.val) short
  have card : Fintype.card I = 31 := by
    change Fintype.card {t : J // ¬t = i} = _
    rw [Fintype.card_subtype_compl]
    simp [len]
  omega

theorem dimension (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    finrank F (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range = 12 := by
  let f := defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)
  let g := combine (prod (cols a 0) (rows b 0))
  have inj : Function.Injective (g.domRestrict f.ker) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext
    exact irredundant a b p formula len w.val (zero_relation a b w.val hw
      (LinearMap.mem_ker.mp w.property))
  have surj : Function.Surjective (g.domRestrict f.ker) := by
    intro z
    obtain ⟨w,h₁,h₂,h₃,h₄⟩ := realize a b p formula z
    have hw : f w = 0 := by
      simp only [f,defects,LinearMap.prod_apply,Function.prod,Prod.mk_eq_zero,
        prodL,prodR,h₁,h₂,h₃,h₄,zero_add,add_zero,ZModModule.add_self,and_self]
    exact ⟨⟨w,LinearMap.mem_ker.mpr hw⟩,h₁⟩
  have low := LinearMap.finrank_le_finrank_of_surjective surj
  have high := LinearMap.finrank_le_finrank_of_injective inj
  have eq := f.finrank_range_add_finrank_ker
  rw [finrank_pi,len] at eq
  have h : finrank F Z = 20 := by simp [Z,finrank_matrix]
  change finrank F f.range = 12
  omega

/-! ## Finite conditions for the search -/

abbrev D := Z × Z × Z
abbrev Space := Submodule F D
def outer (x : X) (u : Y) : Z := Matrix.of fun i j => x i * u j

def blocks (x y : X) (u v : Y) : Z × D :=
  (outer x v, outer x u, outer y v, outer (x+y) (u+v))

def lifts (W : Space) : Set (Z × D) :=
  {t | t.2 ∈ W ∧ ∃ (x y : X) (u v : Y), t = blocks x y u v}

def Complete (W : Space) : Prop :=
  Submodule.span F (lifts W) = (⊤ : Submodule F Z).prod W

noncomputable def first (W : Space) := W.map (LinearMap.fst F Z (Z × Z))
noncomputable def second (W : Space) :=
  W.map ((LinearMap.fst F Z Z).comp (LinearMap.snd F Z (Z × Z)))
noncomputable def third (W : Space) :=
  W.map ((LinearMap.snd F Z Z).comp (LinearMap.snd F Z (Z × Z)))
noncomputable def h (W : Space) := finrank F (first W ⊔ second W ⊔ third W : Submodule F Z)
noncomputable def d (W : Space) := finrank F (first W) + finrank F (second W) + finrank F (third W)

theorem proj (x y : J → X) (u v : J → Y) :
    h (defects x y u v).range = finrank F (joint x y u v) ∧
    d (defects x y u v).range = total x y u v := by
  have e₁ : first (defects x y u v).range = (combine (prod x u)).range :=
    (LinearMap.range_comp (defects x y u v) (LinearMap.fst F Z (Z × Z))).symm
  have e₂ : second (defects x y u v).range = (combine (prod y v)).range :=
    (LinearMap.range_comp (defects x y u v)
      ((LinearMap.fst F Z Z).comp (LinearMap.snd F Z (Z × Z)))).symm
  have e₃ : third (defects x y u v).range = (combine (prod (x+y) (u+v))).range :=
    (LinearMap.range_comp (defects x y u v)
      ((LinearMap.snd F Z Z).comp (LinearMap.snd F Z (Z × Z)))).symm
  unfold h d
  rw [e₁,e₂,e₃]
  exact ⟨rfl,rfl⟩

theorem complete_of_spans (x y : J → X) (u v : J → Y) (s : Spans x y u v) :
    Complete (defects x y u v).range := by
  classical
  let f := defects x y u v
  let W := f.range
  let g := combine (prod x v)
  let S := Submodule.span F (lifts W)
  have mem (w : J → F) : (g w, f w) ∈ S := by
    have part (i : J) : blocks (x i) (y i) (u i) (v i) ∈ S := by
      apply Submodule.subset_span
      refine ⟨⟨Pi.single i 1,?_⟩,x i,y i,u i,v i,rfl⟩
      have delta (a : J → Z) : combine a (Pi.single i 1) = a i := by
        simp [combine,Pi.single_apply,ite_smul]
      simp only [f,defects,LinearMap.prod_apply,Function.prod,delta]
      rfl
    have e : (g w, f w) = ∑ i, w i • blocks (x i) (y i) (u i) (v i) := by
      apply Prod.ext
      · simp [blocks, g, combine,prod,outer,Prod.fst_sum]
      · apply Prod.ext
        · simp [blocks,f,defects,combine,prod,outer,Prod.fst_sum,Prod.snd_sum]
        · apply Prod.ext <;> simp [blocks,f,defects,combine,prod,outer,Prod.fst_sum,Prod.snd_sum]
    rw [e]
    exact S.sum_mem fun i _ => S.smul_mem _ (part i)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro t ht
    exact ⟨Submodule.mem_top,ht.1⟩
  · rintro ⟨z,t⟩ ⟨_,w,rfl⟩
    obtain ⟨w',h₁,h₂,h₃,h₄⟩ := s (z - g w)
    have hw : f w' = 0 := by
      simp only [f,defects,LinearMap.prod_apply,Function.prod,Prod.mk_eq_zero,
        prodL,prodR,h₁,h₂,h₃,h₄,zero_add,add_zero,ZModModule.add_self,and_self]
    have good := mem (w' + w)
    change g w' = z - g w at h₁
    rw [map_add,map_add,h₁,hw,zero_add,sub_add_cancel] at good
    exact good

/-- The two finite exclusions are explicit hypotheses. Neither is a Lean axiom. -/
def NoEight : Prop :=
  ∀ (x y : Fin 8 → X) (u v : Fin 8 → Y), ¬IndependentCrosses x y u v

def NoSmallThirteen : Prop :=
  ∀ W : Space, finrank F W = 12 → h W = 13 → d W ≤ 14 → ¬Complete W

theorem reduction (eight : NoEight) (seven : NoSmallThirteen)
    (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
    13 ≤ h W ∧ (h W = 13 → 15 ≤ d W) ∧ 14 ≤ d W ∧
    10 ≤ size (full (cols a 0) (cols a 1)) ∧ 10 ≤ size (full (rows b 1) (rows b 0)) := by
  let x := cols a 0
  let y := cols a 1
  let u := rows b 1
  let v := rows b 0
  let W := (defects x y u v).range
  have s : Spans x y u v := realize a b p formula
  obtain ⟨hh,hd⟩ := proj x y u v
  have lower : 13 ≤ h W := by
    by_contra! lt
    change h (defects x y u v).range < 13 at lt
    rw [hh] at lt
    obtain ⟨f,hf⟩ := extract x y u v s (n := 8) (by omega)
    exact eight _ _ _ _ hf
  have upper : h W ≤ d W := by
    unfold W
    rw [hh,hd]
    exact joint_le_total x y u v
  have narrow : h W = 13 → 15 ≤ d W := by
    intro h13
    by_contra! lt
    exact seven W (dimension a b p formula len) h13 (by omega) (complete_of_spans x y u v s)
  have bound : 14 ≤ d W := by omega
  refine ⟨lower,narrow,bound,?_⟩
  have counts := matrix_multiplication a b p formula len
  change 14 ≤ d (defects x y u v).range at bound
  rw [hd] at bound
  unfold x y u v at bound
  dsimp only at counts
  omega

/-! ## The converse

A complete space of dimension twelve suffices. Choose a basis of lifts,
then read off the output masks from expansions of the twenty matrix units.
-/

def left (x y : X) : L →ₗ[F] F where
  toFun A := (∑ i, A i 0 * x i) + ∑ i, A i 1 * y i
  map_add' A B := by simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r A := by simp [Finset.mul_sum,mul_add,mul_assoc]

def right (u v : Y) : R →ₗ[F] F where
  toFun B := (∑ j, B 0 j * v j) + ∑ j, B 1 j * u j
  map_add' A B := by simp [add_mul, Finset.sum_add_distrib, add_add_add_comm]
  map_smul' r B := by simp [Finset.mul_sum,mul_add,mul_assoc]

theorem basis_of_spans (x y : J → X) (u v : J → Y) (s : Spans x y u v) :
    ∃ p : J → Z, ∀ (i : Fin 4) (k l : Fin 2) (j : Fin 5),
    Matrix.single i k (1 : F) * Matrix.single l j (1 : F) =
    ∑ t, (left (x t) (y t) (Matrix.single i k 1) *
      right (u t) (v t) (Matrix.single l j 1)) • p t := by
  choose w hw using s
  refine ⟨fun t => Matrix.of fun r c => w (Matrix.single r c 1) t, ?_⟩
  intro i k l j
  ext r c
  let z : Z := Matrix.single r c 1
  have coord (a : J → X) (b : J → Y) (M : Z) (e : combine (prod a b) (w z) = M) :
      ∑ t, (a t i * b t j) * w z t = M i j := by
    rw [← e]
    change _ = (∑ t, w z t • prod a b t) i j
    simp [Matrix.sum_apply, prod,mul_comm (w z _)]
  obtain ⟨e₁,e₂,e₃,e₄⟩ := hw z
  have split (s : Fin 2) : s = 0 ∨ s = 1 := by omega
  rcases split k with rfl|rfl <;> rcases split l with rfl|rfl
  · rw [Matrix.single_mul_single_same]
    simpa [left,right,Matrix.single_apply,Matrix.sum_apply,ite_mul,ite_and,z,eq_comm]
      using (coord _ _ _ e₁).symm
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
    simpa [left,right,Matrix.single_apply,Matrix.sum_apply,ite_mul,ite_and,z]
      using (coord _ _ _ e₂).symm
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
    simpa [left,right,Matrix.single_apply,Matrix.sum_apply,ite_mul,ite_and,z]
      using (coord _ _ _ e₃).symm
  · rw [Matrix.single_mul_single_same]
    simpa [left,right,Matrix.single_apply,Matrix.sum_apply,ite_mul,ite_and,z,eq_comm]
      using (coord _ _ _ e₄).symm

section
variable (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (basis : ∀ (i : Fin 4) (k l : Fin 2) (j : Fin 5),
    Matrix.single i k (1 : F) * Matrix.single l j (1 : F) =
    ∑ t, (a t (Matrix.single i k 1) * b t (Matrix.single l j 1)) • p t)
include basis

theorem arbitrary_right (i : Fin 4) (k : Fin 2) (B : R) :
    Matrix.single i k (1 : F) * B =
    ∑ t, (a t (Matrix.single i k 1) * b t B) • p t := by
  have expand : B = ∑ l, ∑ j, B l j • Matrix.single l j (1 : F) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single B
  rw [expand]
  simp only [Matrix.mul_sum,Matrix.mul_smul,basis,map_sum,map_smul,smul_eq_mul,
    Finset.smul_sum,smul_smul,Finset.mul_sum,Finset.sum_smul]
  rw [Finset.sum_comm (f := fun t l => ∑ j,
    (a t (Matrix.single i k 1) * (B l j * b t (Matrix.single l j 1))) • p t)]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  simp only [mul_left_comm (B l _)]

theorem extend_basis (A : L) (B : R) :
    A * B = ∑ t, (a t A * b t B) • p t := by
  have expand : A = ∑ i, ∑ k, A i k • Matrix.single i k (1 : F) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  rw [expand]
  simp only [Matrix.sum_mul,Matrix.smul_mul,arbitrary_right a b p basis,map_sum,map_smul,smul_eq_mul,
    Finset.smul_sum,smul_smul,Finset.sum_mul,Finset.sum_smul]
  rw [Finset.sum_comm (f := fun t i => ∑ k,
    (A i k * a t (Matrix.single i k 1) * b t B) • p t)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp only [mul_assoc]

end

theorem spans_of_complete (W : Space) (dim : finrank F W = 12) (good : Complete W) :
    ∃ (x y : Fin 32 → X) (u v : Fin 32 → Y), Spans x y u v := by
  classical
  have size : finrank F (Submodule.span F (lifts W)) = 32 := by
    rw [good, (Submodule.prodEquiv (⊤ : Submodule F Z) W).finrank_eq,finrank_prod,
      finrank_top,dim]
    simp [Z,finrank_matrix]
  have base := Submodule.exists_fun_fin_finrank_span_eq F (lifts W)
  rw [size] at base
  obtain ⟨B,mem,sp,_⟩ := base
  choose x y u v hB using (fun i => (mem i).2)
  refine ⟨x,y,u,v,?_⟩
  intro z
  have inside : (z, (0 : D)) ∈ Submodule.span F (Set.range B) := by
    rw [sp,good]
    exact ⟨Submodule.mem_top,W.zero_mem⟩
  obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp inside
  have e : (combine (prod x v) w, defects x y u v w) = (z,(0 : D)) := by
    rw [← hw]
    simp only [hB]
    apply Prod.ext
    · simp [blocks,combine,prod,outer,Prod.fst_sum]
    · apply Prod.ext
      · simp [blocks,defects,combine,prod,outer,Prod.fst_sum,Prod.snd_sum]
      · apply Prod.ext <;> simp [blocks,defects,combine,prod,outer,Prod.fst_sum,Prod.snd_sum]
  simp only [defects,LinearMap.prod_apply,Function.prod,Prod.mk.injEq,Prod.mk_eq_zero] at e
  obtain ⟨e₁,e₂,e₃,e₄⟩ := e
  refine ⟨w,e₁,e₂,e₃,?_⟩
  rw [prodL,prodR,prodR,e₁,e₂,e₃,zero_add,add_zero] at e₄
  exact add_left_cancel (e₄.trans (ZModModule.add_self z).symm)

/-- Exact reformulation of the remaining question as a search for a subspace. -/
theorem rank32_iff :
    (∃ (a : Fin 32 → L →ₗ[F] F) (b : Fin 32 → R →ₗ[F] F) (p : Fin 32 → Z),
      ∀ A B, A * B = ∑ t, (a t A * b t B) • p t) ↔
    ∃ W : Space, finrank F W = 12 ∧ Complete W := by
  constructor
  · rintro ⟨a,b,p,formula⟩
    exact ⟨_,dimension a b p formula (by simp),complete_of_spans _ _ _ _ (realize a b p formula)⟩
  · rintro ⟨W,dim,good⟩
    obtain ⟨x,y,u,v,s⟩ := spans_of_complete W dim good
    obtain ⟨p,basis⟩ := basis_of_spans x y u v s
    exact ⟨fun t => left (x t) (y t),fun t => right (u t) (v t),p,extend_basis _ _ _ basis⟩

/-! ## Counts on both sides and a stronger conditional reduction -/

theorem cross_full (x y : J → X) (u v : J → Y) (i : J)
    (nonzero : (joint x y u v).mkQ (prod x v i) ≠ 0) :
    full x y i ∧ full u v i := by
  classical
  let E := joint x y u v
  have member (a : J → Z) : a i ∈ (combine a).range :=
    ⟨Pi.single i 1,by simp [combine,Pi.single_apply,ite_smul]⟩
  have p : prod x u i ∈ E :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (member _))
  have q : prod y v i ∈ E :=
    Submodule.mem_sup_left (Submodule.mem_sup_right (member _))
  have r : prod (x+y) (u+v) i ∈ E := Submodule.mem_sup_right (member _)
  have out : prod x v i ∉ E := fun h => nonzero ((Submodule.Quotient.mk_eq_zero E).mpr h)
  have same {V : Type} [AddCommGroup V] [Module F V] (a b : V)
      (h : a + b = 0) : a = b := add_right_cancel (h.trans (ZModModule.add_self b).symm)
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro hx
    apply out
    rw [show prod x v i = 0 by ext; simp [prod,hx]]
    exact E.zero_mem
  · intro hy
    apply out
    have eq : prod x v i = prod (x+y) (u+v) i + prod x u i := by
      ext a b
      simp [prod,hy,mul_add]
      rw [add_comm _ (x i a * v i b),add_assoc,ZModModule.add_self,add_zero]
    exact eq.symm ▸ E.add_mem r p
  · intro h
    have e := same (x i) (y i) h
    apply out
    rw [show prod x v i = prod y v i by ext; simp [prod,e]]
    exact q
  · intro hu
    apply out
    have eq : prod x v i = prod (x+y) (u+v) i + prod y v i := by
      ext a b
      simp [prod,hu,add_mul,add_assoc,ZModModule.add_self]
    exact eq.symm ▸ E.add_mem r q
  · intro hv
    apply out
    rw [show prod x v i = 0 by ext; simp [prod,hv]]
    exact E.zero_mem
  · intro h
    have e := same (u i) (v i) h
    apply out
    rw [show prod x v i = prod x u i by ext; simp [prod,e]]
    exact p

/-- At least 20 - h terms have rank two simultaneously on both inputs.
The argument applies at every length. -/
theorem simultaneous (x y : J → X) (u v : J → Y) (s : Spans x y u v) :
    20 - finrank F (joint x y u v) ≤ size (fun j => full x y j ∧ full u v j) := by
  classical
  let n := 20 - finrank F (joint x y u v)
  have top : finrank F (joint x y u v) ≤ 20 := by
    have a := Submodule.finrank_le (joint x y u v)
    simpa [Z,finrank_matrix] using a
  obtain ⟨f,hf⟩ := extract x y u v s (n := n) (by unfold n; omega)
  let T := {j // full x y j ∧ full u v j}
  let emb : Fin n → T := fun i =>
    ⟨f i,cross_full (x ∘ f) (y ∘ f) (u ∘ f) (v ∘ f) i (hf.ne_zero i)⟩
  have inj : Function.Injective emb := by
    intro i j h
    have e : f i = f j := congrArg Subtype.val h
    apply hf.injective
    simp only [Function.comp_apply, prod, e]
  have bound := Fintype.card_le_of_injective emb inj
  rw [Fintype.card_fin] at bound
  unfold size
  rw [Fintype.card_eq_nat_card] at bound ⊢
  exact bound

def NoDirectFourteen : Prop :=
  ∀ W : Space, finrank F W = 12 → h W = 14 → d W = 14 → ¬Complete W

theorem eleven (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
    15 ≤ d W ∧ 11 ≤ size (full (cols a 0) (cols a 1)) ∧ 11 ≤ size (full (rows b 1) (rows b 0)) := by
  let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
  have s := realize a b p formula
  obtain ⟨hh,hd⟩ := proj (cols a 0) (cols a 1) (rows b 1) (rows b 0)
  have upper : h W ≤ d W := by
    unfold W
    rw [hh,hd]
    exact joint_le_total _ _ _ _
  obtain ⟨lo,narrow,_,_⟩ := reduction eight seven a b p formula len
  change 13 ≤ h W at lo
  change h W = 13 → 15 ≤ d W at narrow
  have bound : 15 ≤ d W := by
    by_contra! lt
    exact six W (dimension a b p formula len) (by omega) (by omega) (complete_of_spans _ _ _ _ s)
  refine ⟨bound,?_⟩
  have counts := matrix_multiplication a b p formula len
  unfold W at bound
  rw [hd] at bound
  dsimp only at counts
  omega

def NoOverlapFifteen : Prop :=
  ∀ W : Space, finrank F W = 12 → h W = 13 → d W = 15 → ¬Complete W

/-- The remaining cases if either side attains the bound of eleven. -/
theorem frontier (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (overlap : NoOverlapFifteen)
    (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
    (h W = 13 → 16 ≤ d W) ∧
    ((size (full (cols a 0) (cols a 1)) = 11 ∨ size (full (rows b 1) (rows b 0)) = 11) →
      d W = 15 ∧ (h W = 14 ∨ h W = 15)) := by
  let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
  obtain ⟨lo,_⟩ := reduction eight seven a b p formula len
  change 13 ≤ h W at lo
  obtain ⟨bound,_⟩ := eleven eight seven six a b p formula len
  change 15 ≤ d W at bound
  obtain ⟨hh,hd⟩ := proj (cols a 0) (cols a 1) (rows b 1) (rows b 0)
  have upper : h W ≤ d W := by
    unfold W
    rw [hh,hd]
    exact joint_le_total _ _ _ _
  have narrow : h W = 13 → 16 ≤ d W := by
    intro he
    by_contra! lt
    exact overlap W (dimension a b p formula len) he (by omega)
      (complete_of_spans _ _ _ _ (realize a b p formula))
  refine ⟨narrow,?_⟩
  have counts := matrix_multiplication a b p formula len
  dsimp only at counts
  change d W = _ at hd
  intro H
  change d W = 15 ∧ (h W = 14 ∨ h W = 15)
  clear hh
  by_cases e : h W = 13
  · have q := narrow e
    omega
  · omega

/-- There are at least five rank-two terms on each side in addition
to any set chosen for a quotient basis of the first blocks. -/
theorem extras (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (overlap : NoOverlapFifteen)
    (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
    29 ≤ h W + d W ∧
    20 - h W + 5 ≤ size (full (cols a 0) (cols a 1)) ∧
    20 - h W + 5 ≤ size (full (rows b 1) (rows b 0)) := by
  let W := (defects (cols a 0) (cols a 1) (rows b 1) (rows b 0)).range
  obtain ⟨lo,_⟩ := reduction eight seven a b p formula len
  change 13 ≤ h W at lo
  obtain ⟨bound,cl,cr⟩ := eleven eight seven six a b p formula len
  change 15 ≤ d W at bound
  obtain ⟨narrow,_⟩ := frontier eight seven six overlap a b p formula len
  change h W = 13 → 16 ≤ d W at narrow
  have hd := (proj (cols a 0) (cols a 1) (rows b 1) (rows b 0)).2
  change d W = _ at hd
  have counts := matrix_multiplication a b p formula len
  dsimp only at counts
  have sum : 29 ≤ h W + d W := by
    by_cases e : h W = 13
    · have := narrow e
      omega
    · omega
  refine ⟨sum,?_⟩
  change 20 - h W + 5 ≤ _ ∧ 20 - h W + 5 ≤ _
  omega

end Projection425
