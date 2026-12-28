import BinaryMM.C23Growth

/-!
# 24. Squaring and differentiation in a square
-/

set_option autoImplicit false

noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset

-- SquareProbe
/-! Reading the rows of the matrix parameter from its word after scalar extension. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

def col (K : Type) [Field K] [Algebra F K] (b : M →ₗ[F] (I → F))
    (v : V) (k : Fin 4) := embed K (b (ruling v (unit k)))

def test (j k : Fin 4) := imageRuling (unit j) (unit k)

def probe (K : Type) [Field K] [Algebra F K] (a b : M →ₗ[F] (I → F))
    (v : V) : (I → K) →ₗ[K] (Fin 4 → K) :=
  LinearMap.pi fun j => (LinearMap.proj (test j 0)).comp
    ((traceMap K a).comp (times (col K b v 0)))

omit [CharP K 2] in
theorem eval_binary (rep : Formula H h a b) (x : H) (v : V) (k : Fin 4) (A : M) :
    traceMap K a (col K b v k * embed K (h x)) A =
      ∑ j, algebraMap F K (rowAction v x.val j) * algebraMap F K (A j k) := by
  have r := rep x A (ruling v (unit k))
  rw [trace_ruling,Costing.entry] at r
  have f := congrArg (algebraMap F K) r
  simp only [map_sum,map_mul,tri] at f
  refine Eq.trans ?_ (f.symm.trans ?_)
  · apply sum_congr rfl
    intro i _
    simp only [Pi.mul_apply,col,embed]
    ac_rfl
  · apply sum_congr rfl
    intro i _
    exact mul_comm _ _

omit [CharP K 2] in
theorem probe_binary (rep : Formula H h a b) (x : H) (v : V) :
    probe K a b v (embed K (h x)) = embed K (rowAction v x.val) := by
  ext j
  change traceMap K a (col K b v 0 * embed K (h x)) (test j 0) = _
  rw [eval_binary rep]
  simp [test,imageRuling,unit,embed]

omit [CharP K 2] in
theorem probe_extended (rep : Formula H h a b) (v : V)
    {x : I → K} (m : x ∈ extend K h.range) :
    probe K a b v x ∈ extend K (Out (rev H)) ∧
    ∀ k A, traceMap K a (col K b v k * x) A =
      ∑ j, probe K a b v x j * algebraMap F K (A j k) := by
  induction m using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
    change probe K a b v (embed K (h x)) ∈ _ ∧
      ∀ k A, traceMap K a (col K b v k * embed K (h x)) A =
        ∑ j, probe K a b v (embed K (h x)) j * algebraMap F K (A j k)
    rw [probe_binary rep]
    have mem := values (rev H) ((turn H).symm x) v
    rw [flip_eval] at mem
    exact ⟨Submodule.subset_span ⟨_,mem,rfl⟩,eval_binary rep x v⟩
  | zero => simp
  | add x y _ _ p q =>
    rw [map_add]
    refine ⟨Submodule.add_mem _ p.1 q.1, fun k A => ?_⟩
    simp only [mul_add,map_add,Pi.add_apply,p.2,q.2,add_mul,sum_add_distrib]
  | smul r x _ p =>
    rw [map_smul]
    refine ⟨Submodule.smul_mem _ _ p.1, fun k A => ?_⟩
    simp only [mul_smul_comm,map_smul,Pi.smul_apply,smul_eq_mul,p.2,mul_sum,mul_assoc]

abbrev E (K : Type) [Field K] [Algebra F K] {H : Space} (h : H →ₗ[F] (I → F)) :=
  extend K h.range

abbrev D (K : Type) [Field K] [Algebra F K] (H : Space) :=
  extend K (Out (rev H))

def row (K : Type) [Field K] [Algebra F K] (rep : Formula H h a b) (v : V) :
    E K h →ₗ[K] D K H :=
  ((probe K a b v).comp (E K h).subtype).codRestrict _ (fun x => (probe_extended rep v x.property).1)
end

-- SquareFree
/-! The free binary pair stays free over any extension field. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

omit [CharP K 2] in
theorem frame_size (rep : Formula H h a b) (p : Frame H) :
    finrank K (E K h) = finrank F H := by
  have inj : Function.Injective h := by
    apply (injective_iff_map_eq_zero h).mpr
    intro x hx
    apply p.detect
    all_goals
      have detect (v : V) : rowAction v x.val = 0 := by
        have eq := probe_binary (K:=K) rep x v
        rw [hx,show embed K (0 : I → F) = 0 by ext; simp [embed],map_zero] at eq
        ext i
        exact (algebraMap F K).injective ((congrFun eq.symm i).trans (map_zero _).symm)
      exact detect _
  rw [E,extend,extension_dim,LinearMap.finrank_range_of_inj inj]

omit [CharP K 2] in
theorem free (rep : Formula H h a b) (p : Frame H) (pf : p.Free) :
    Function.Surjective ((row K rep p.f).prod (row K rep p.g)) := by
  have aux (f g : V) (m : ∀ v ∈ Out (rev H),
      ∃ x : H, rowAction f x.val = v ∧ rowAction g x.val = 0)
      (z : Fin 4 → K) (hz : z ∈ D K H) :
      ∃ x : E K h, (row K rep f x).val = z ∧ row K rep g x = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v,hv,rfl⟩ := hz
      obtain ⟨x,px,qx⟩ := m v hv
      refine ⟨⟨embed K (h x),Submodule.subset_span ⟨_,⟨x,rfl⟩,rfl⟩⟩,?_,?_⟩
      · exact (probe_binary rep x f).trans (congrArg (embed K) px)
      apply Subtype.ext
      change probe K a b g (embed K (h x)) = (0 : Fin 4 → K)
      rw [probe_binary rep,qx]
      ext; simp [embed]
    | zero => exact ⟨0,by rw [map_zero]; rfl,map_zero _⟩
    | add x y _ _ m n =>
      obtain ⟨u,pu,qu⟩ := m
      obtain ⟨v,pv,qv⟩ := n
      exact ⟨u+v,by rw [map_add,Submodule.coe_add,pu,pv],by rw [map_add,qu,qv,add_zero]⟩
    | smul r x _ m =>
      obtain ⟨u,pu,qu⟩ := m
      exact ⟨r • u,by rw [map_smul,Submodule.coe_smul_of_tower,pu],by rw [map_smul,qu,smul_zero]⟩
  rintro ⟨x,y⟩
  obtain ⟨u,pu,qu⟩ := aux p.f p.g (fun v m => pf v m 0 (Submodule.zero_mem _)) _ x.property
  obtain ⟨v,pv,qv⟩ := aux p.g p.f (fun v m => by
    obtain ⟨w,z,t⟩ := pf 0 (Submodule.zero_mem _) v m
    exact ⟨w,t,z⟩) _ y.property
  refine ⟨u+v,Prod.ext ?_ ?_⟩
  · change row K rep p.f (u+v) = x
    rw [map_add,qv,add_zero]
    exact Subtype.ext pu
  change row K rep p.g (u+v) = y
  rw [map_add,qu,zero_add]
  exact Subtype.ext pv
end

-- SquareChoose
/-! Choose a square coefficient with two simultaneous rank conditions. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal
abbrev mix {U T : Type} [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]
    (A B C : U →ₗ[K] T) (v w : K) := A + v • B + w • C

theorem sq_inj : Function.Injective (fun s : R => s^2) := by
  intro x y e
  have z : (x-y)^2 = 0 := by
    rw [sub_eq_add_neg,CharTwo.neg_eq,add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2,
      zero_mul,zero_mul,add_zero,show x^2 = y^2 from e,double]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero z)

def Bits (v w : R) : Prop :=
  ∀ x y z : F, algebraMap F R x + v * algebraMap F R y + w * algebraMap F R z = 0 →
    x = 0 ∧ y = 0 ∧ z = 0

theorem choose_parameter {U T : Type} [AddCommGroup U] [Module R U] [AddCommGroup T]
    [Module R T] [FiniteDimensional R T]
    {A B : U →ₗ[R] T} (C : U →ₗ[R] T) (sur : Function.Surjective (A.prod B)) :
    ∃ s : R, Bits t (s^2) ∧ Function.Surjective ((mix A B C t (s^2)).prod B) ∧
      Function.Surjective ((mix A B C t (s^2)).prod (mix A B C (t^2) ((s^2)^2))) := by
  have first : Function.Surjective ((A + t • B).prod B) := by
    rintro ⟨x,y⟩
    obtain ⟨u,e⟩ := sur (x - t • y,y)
    have p : A u = x - t • y := congrArg Prod.fst e
    have q : B u = y := congrArg Prod.snd e
    exact ⟨u,Prod.ext (show A u + t • B u = x by rw [p,q,sub_add_cancel]) q⟩
  have second : Function.Surjective ((A + t • B).prod (A + t^2 • B)) := by
    rintro ⟨x,y⟩
    let v := (t^2+t)⁻¹ • (y-x)
    obtain ⟨u,e⟩ := first (x,v)
    have p : A u + t • B u = x := congrArg Prod.fst e
    have q : B u = v := congrArg Prod.snd e
    refine ⟨u,Prod.ext p (show A u + t^2 • B u = y from ?_)⟩
    have d : t^2 + t = t^2 - t := by rw [sub_eq_add_neg,CharTwo.neg_eq]
    have z : (t^2-t) • B u = y-x := by rw [← d,q]; exact smul_inv_smul₀ t_valid _
    rw [sub_smul] at z
    rw [← sub_add_cancel (A u + t^2 • B u) x,← p,add_sub_add_left_eq_sub,z,p,sub_add_cancel]
  let bad (w : F × F) := -(algebraMap F R w.1 + t * algebraMap F R w.2)
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  have fin := ((Set.finite_range bad).union
    (generic _ (C.prod 0) 0 first)).union (generic _ (C.prod 0) ((0 : U →ₗ[R] T).prod C) second)
  obtain ⟨s,hs⟩ := (fin.preimage sq_inj.injOn).exists_notMem
  obtain ⟨h₁,h₂⟩ := not_or.mp hs
  obtain ⟨h₀,h₁⟩ := not_or.mp h₁
  refine ⟨s,?_,?_,?_⟩
  · intro x y z r
    have bit : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases bit z with rfl|rfl
    · rw [map_zero,mul_zero,add_zero] at r
      have n := t_valid
      have hit := mt (two_bits (K:=R) (t:=t) (x:=x) (y:=y)
        (fun e => n (by simp [e])) (fun e => n (by simp [e,double]))) (not_not.mpr r)
      simpa using hit
    rw [map_one,mul_one] at r
    exact (h₀ ⟨(x,y),(eq_neg_of_add_eq_zero_right r).symm⟩).elim
  · have eq : (mix A B C t (s^2)).prod B =
        (A + t • B).prod B + s^2 • C.prod 0 + (s^2)^2 • (0 : U →ₗ[R] (T × T)) := by
      ext <;> simp [mix]
    rw [eq]
    exact not_not.mp h₁
  have eq : (mix A B C t (s^2)).prod (mix A B C (t^2) ((s^2)^2)) =
      (A + t • B).prod (A + t^2 • B) + s^2 • C.prod 0 + (s^2)^2 • (0 : U →ₗ[R] T).prod C := by
    ext <;> simp [mix]
  rw [eq]
  exact not_not.mp h₂
end

-- SquareTensor
/-! The mixed parameter, its square and the second binary row. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal
def Y (b : M →ₗ[F] (I → F)) (p : Frame H) (v w : R) (k : Fin 4) :=
  col R b p.f k + v • col R b p.g k + w • col R b p.l k

def proj16 (a : M →ₗ[F] (I → F)) : (I → R) →ₗ[R] Out16 R :=
  LinearMap.pi fun q => (LinearMap.proj (test q.2 q.1)).comp (traceMap R a)

abbrev U (rep : Formula H h a b) (p : Frame H) (v w : R) :=
  mix (row R rep p.f) (row R rep p.g) (row R rep p.l) v w

theorem eval_mix (rep : Formula H h a b) (p : Frame H) (v w : R)
    (x : E R h) (k : Fin 4) (A : M) :
    traceMap R a (Y b p v w k * x.val) A =
      ∑ j, (U rep p v w x).val j * algebraMap F R (A j k) := by
  have z (l) := (probe_extended rep l x.property).2 k A
  change _ = ∑ j, (probe R a b p.f x.val j + v * probe R a b p.g x.val j +
      w * probe R a b p.l x.val j) * algebraMap F R (A j k)
  simp only [Y,add_mul,smul_mul_assoc,map_add,map_smul,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,z,mul_sum,sum_add_distrib,mul_assoc]

theorem read_mix (rep : Formula H h a b) (p : Frame H) (v w : R)
    (x : E R h) (k l : Fin 4) :
    readRow R l (proj16 a (Y b p v w k * x.val)) =
      if l = k then (U rep p v w x).val else 0 := by
  ext j
  change traceMap R a (Y b p v w k * x.val) (test j l) = _
  rw [eval_mix rep]
  by_cases e : l = k <;> simp [test,imageRuling,unit,e,Ne.symm]

theorem read_col (rep : Formula H h a b) (v : V)
    (x : E R h) (k l : Fin 4) :
    readRow R l (proj16 a (col R b v k * x.val)) =
      if l = k then (row R rep v x).val else 0 := by
  ext j
  change traceMap R a (col R b v k * x.val) (test j l) = _
  rw [(probe_extended rep v x.property).2]
  by_cases e : l = k <;> simp [test,imageRuling,unit,e,Ne.symm]
  rfl

omit [Fintype I] in
theorem y_square (b : M →ₗ[F] (I → F)) (p : Frame H) (v w : R) (k : Fin 4) :
    (Y b p v w k)^2 = Y b p (v^2) (w^2) k := by
  ext i
  simp only [Y,Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,col,embed,add_sq,
    show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul,add_zero,mul_pow,embedded_square]

omit [Fintype I] in
theorem Bits.square {v w : R} (b : Bits v w) : Bits (v^2) (w^2) := by
  intro x y z eq
  apply b
  apply sq_inj
  simp only [add_sq,show (2:R) = 0 from CharP.cast_eq_zero R 2,zero_mul,add_zero,
    mul_pow,embedded_square,eq,zero_pow (by decide : 2 ≠ 0)]
end

-- SquareSupport
/-! Every nonzero extended word contains the support of a nonzero binary word. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal

omit [Fintype I] in
theorem contract (D : Submodule F (I → F)) (x : I → R) (m : x ∈ extend R D) :
    ∀ r : R →ₗ[F] F, (fun i => r (x i)) ∈ D := by
  induction m using Submodule.span_induction with
  | mem z mz =>
    obtain ⟨y,my,rfl⟩ := mz
    intro r
    have e : (fun i => r (algebraMap F R (y i))) = r 1 • y := by
      ext i
      have bit : ∀ a : F, a = 0 ∨ a = 1 := by decide
      rcases bit (y i) with h|h <;> simp [h]
    rw [e]
    exact D.smul_mem _ my
  | zero => intro r; simp; exact D.zero_mem
  | add x y _ _ p q =>
    intro r
    simpa only [Pi.add_apply,map_add,Pi.add_def] using D.add_mem (p r) (q r)
  | smul c x _ p => exact fun r => p (r.comp (LinearMap.mulLeft F c))

omit [Fintype I] in
theorem binary_inside (x : E R h) (nx : x ≠ 0) :
    ∃ y : H, y ≠ 0 ∧ ∀ i, x.val i = 0 → h y i = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show x.val ≠ 0 from fun e => nx (Subtype.ext e))
  obtain ⟨r,hr⟩ := Projective.exists_dual_eq_one F (show x.val i ≠ 0 from hi)
  obtain ⟨y,hy⟩ := contract h.range x.val x.property r
  refine ⟨y,?_,fun j z => ?_⟩
  · intro e
    have t := congrFun hy i
    simp [e,hr] at t
  simp [hy,z]

theorem sees (rep : Formula H h a b) (p : Frame H) {v w : R} (ok : Bits v w)
    (x : E R h) (nx : x ≠ 0) :
    LinearIndependent R (fun k => Y b p v w k * x.val) := by
  obtain ⟨y,ny,sub⟩ := binary_inside x nx
  let z : E R h := ⟨embed R (h y),Submodule.subset_span ⟨_,⟨y,rfl⟩,rfl⟩⟩
  have nz : (U rep p v w z).val ≠ 0 := by
    intro e
    have empty (j : Fin 4) : rowAction p.f y.val j = 0 ∧ rowAction p.g y.val j = 0 ∧
        rowAction p.l y.val j = 0 := by
      have eq := congrFun e j
      change probe R a b p.f (embed R (h y)) j + v * probe R a b p.g (embed R (h y)) j +
        w * probe R a b p.l (embed R (h y)) j = 0 at eq
      rw [probe_binary rep,probe_binary rep,probe_binary rep] at eq
      exact ok _ _ _ eq
    exact ny (p.detect y (funext fun i => (empty i).1) (funext fun i => (empty i).2.1)
      (funext fun i => (empty i).2.2))
  apply Fintype.linearIndependent_iff.mpr
  intro r hr j
  have t : ∑ i, r i • (Y b p v w i * z.val) = 0 := by
    simp only [← smul_mul_assoc,← sum_mul] at hr ⊢
    ext l
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases q : x.val l = 0
    · have : z.val l = 0 := by change algebraMap F R (h y l) = 0; rw [sub l q,map_zero]
      rw [this,mul_zero]
    have hh := congrFun hr l
    rw [Pi.mul_apply,Pi.zero_apply] at hh
    rw [(mul_eq_zero.mp hh).resolve_right q,zero_mul]
  have zz := congrArg (fun X => readRow R j (proj16 a X)) t
  simp only [map_zero,map_sum,map_smul,read_mix rep] at zz
  simp only [smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at zz
  exact (smul_eq_zero.mp zz).resolve_right nz
end

-- SquareHidden
/-! Twelve visible directions and four independent products in the kernel. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal

theorem dimD (w : width H = 3) : finrank R (D R H) = 3 := by
  rw [D,extend,extension_dim,out_dim,height,rev_rev,w]

theorem dimX (rep : Formula H h a b) (p : Frame H) {v w : R}
    (d : finrank F H = 7) (wh : width H = 3)
    (sur : Function.Surjective ((U rep p v w).prod (U rep p (v^2) (w^2)))) :
    finrank R (U rep p v w).ker = 4 := by
  have full : Function.Surjective (U rep p v w) := by
    intro y
    obtain ⟨x,hx⟩ := sur (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have r := (U rep p v w).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top,dimD wh,frame_size rep p,d] at r
  omega

theorem output_count {L : Submodule R (I → R)} {T : Submodule R (Fin 4 → R)}
    (A B : L →ₗ[R] T) (C : Fin 4 → I → R) (Q : (I → R) →ₗ[R] Out16 R)
    (ev : ∀ y : L, ∀ k l, readRow R l (Q (C k * y.val)) =
      if l = k then (B y).val else 0)
    (li : ∀ x : L, x ≠ 0 → LinearIndependent R (fun i => C i * x.val))
    (d : finrank R L = 7) (sz : finrank R T = 3)
    (sur : Function.Surjective (A.prod B))
    (Z : Submodule R (I → R))
    (all : ∀ x : L, A x = 0 → ∀ i, C i * x.val ∈ Z) :
    16 ≤ finrank R Z := by
  have pos : 0 < finrank R (A.prod B).ker := by
    have eq := (A.prod B).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,sz,d] at eq
    omega
  have nb : (A.prod B).ker ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at pos; omega
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
  have x0 : A x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
  have x1 : B x = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
  obtain ⟨q,z,hz⟩ := picks (R:=T.subtype) T.injective_subtype sz.ge
  let P : (I → R) →ₗ[R] (Fin 4 × Fin 3 → R) :=
    LinearMap.pi fun i => (LinearMap.proj (i.1,q i.2)).comp Q
  have val (y : L) (k l : Fin 4) (j : Fin 3) :
      P (C k * y.val) (l,j) =
        if l = k then (B y).val (q j) else 0 := by
    change readRow R l (Q (C k * y.val)) (q j) = _
    rw [ev]
    split <;> rfl
  have full : Function.Surjective (P.domRestrict Z) := by
    apply single_surjective
    rintro ⟨k,j⟩
    obtain ⟨y,hy⟩ := sur (0,z j)
    have e : B y = z j := congrArg Prod.snd hy
    refine ⟨⟨_,all y (congrArg Prod.fst hy) k⟩,?_⟩
    ext ⟨l,i⟩
    change P (C k * y.val) (l,i) = _
    rw [val,e]
    have id : (z j).val (q i) = _ := hz j i
    simp [id,Pi.single_apply,ite_and]
  have mem : Submodule.span R (Set.range (fun k => C k * x.val)) ≤
      (Z ⊓ P.ker : Submodule R (I → R)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    refine ⟨all _ x0 k,LinearMap.mem_ker.mpr ?_⟩
    ext ⟨l,i⟩
    rw [val,x1]
    simp
  have low := Submodule.finrank_mono mem
  rw [finrank_span_eq_card (li x nx),
    Fintype.card_fin] at low
  have count := room_for_output P Z full
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at count
  omega
end

-- SquareNormalize
/-! Normalize only on the active coordinates of the four generators. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal
variable {X : Type} [AddCommGroup X] [Module R X]
  {C : Fin 4 → I → R} {α β γ : R} {u : I → R}

abbrev Cover (C : Fin 4 → I → R) (u : I → R) :=
  ∀ i, u i = 0 → ∀ k, C k i = 0

theorem get_cover (C : Fin 4 → I → R) : ∃ r s t, Cover C (pivot C r s t) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨a,p⟩ := avoid (C 0) (C 1)
  obtain ⟨b,q⟩ := avoid (C 0 + a • C 1) (C 2)
  obtain ⟨c,r⟩ := avoid (C 0 + a • C 1 + b • C 2) (C 3)
  refine ⟨a,b,c,fun i z j => ?_⟩
  obtain ⟨e,h3⟩ := r i z
  obtain ⟨f,h2⟩ := q i e
  obtain ⟨h0,h1⟩ := p i f
  fin_cases j <;> assumption

abbrev start (u : I → R) (e : X →ₗ[R] (I → R)) := ((times u).comp e).range

omit [Fintype I] in
theorem start_inj (e : X →ₗ[R] (I → R)) (cv : Cover C u)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun k => C k * e x)) :
    Function.Injective ((times u).comp e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra z
  apply (li x z).ne_zero 0
  rw [← cancel _ u _ (fun i h => cv i h 0)]
  change u * e x = 0 at hx
  rw [hx,mul_zero]

omit [Fintype I] in
theorem pure_mem (e : X →ₗ[R] (I → R)) (cv : Cover C u)
    (p : u = pivot C α β γ) (x : X) (k : Fin 4) :
    C k ^ 2 * e x ∈ (normalPure (start u e) C u).map (times u) := by
  let Z := normalPure (start u e) C u
  let W := Z.map (times u)
  have m : u * e x ∈ start u e := ⟨x,rfl⟩
  have aux (i : Fin 4) (s : ((start u e).map (times (C i/u))).map (times (C i/u)) ≤ Z) :
      C i ^ 2 * e x ∈ W := by
    refine ⟨_,s ⟨_,⟨_,m,rfl⟩,rfl⟩,?_⟩
    change u * ((C i/u) * ((C i/u) * (u * e x))) = _
    have z := fun l h => cv l h i
    rw [cancel _ _ _ z,mul_left_comm,cancel _ _ _ z,← mul_assoc,← sq]
  have h1 := aux 1 (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have h2 := aux 2 (le_sup_right.trans le_sup_left)
  have h3 := aux 3 le_sup_right
  fin_cases k
  · have r : u^2 * e x ∈ W := ⟨_,normal_inc _ _ _ m,by change u * _ = _; rw [sq,mul_assoc]⟩
    conv_rhs at r => rw [p,pivot_sq,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
    exact (W.add_mem_iff_left (W.smul_mem (α^2) h1)).mp
      ((W.add_mem_iff_left (W.smul_mem (β^2) h2)).mp ((W.add_mem_iff_left (W.smul_mem (γ^2) h3)).mp r))
  · exact h1
  · exact h2
  exact h3
end

-- SquareRigid
/-! Equality in growth forces a common scalar multiplier on the active support. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal
variable {X : Type} [AddCommGroup X] [Module R X]
  {C : Fin 4 → I → R} {α β γ : R} {u : I → R}

omit [Fintype I] in
theorem step_killed (e : X →ₗ[R] (I → R)) (cv : Cover C u)
    (p : u = pivot C α β γ) (P : Submodule R (I → R))
    (blank : ∀ k x, C k * e x ∈ P) :
    normalStep (start u e) C u ≤ P := by
  have inc : start u e ≤ P := by
    rintro _ ⟨x,rfl⟩
    change u * e x ∈ P
    rw [p,pivot,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
    exact P.add_mem (P.add_mem (P.add_mem (blank _ _) (P.smul_mem _ (blank _ _)))
      (P.smul_mem _ (blank _ _))) (P.smul_mem _ (blank _ _))
  have next (k) : (start u e).map (times (C k/u)) ≤ P := by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    change (C k/u) * (u * e x) ∈ P
    rw [cancel _ _ _ (fun i h => cv i h k)]
    exact blank k x
  exact sup_le (sup_le (sup_le inc (next 1)) (next 2)) (next 3)

theorem rigidity (e : X →ₗ[R] (I → R)) (cv : Cover C u)
    (p : u = pivot C α β γ) (d : finrank R X = 4)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun k => C k * e x))
    (small : finrank R (normalStep (start u e) C u) ≤ 9)
    (large : 16 ≤ finrank R (normalPure (start u e) C u)) :
    ∃ (f : X) (l : I → R) (x : Fin 4 → X), f ≠ 0 ∧ LinearIndependent R x ∧
      (∀ i, u i ≠ 0 → e f i = l i * u i) ∧
      (∀ j i, u i ≠ 0 → e (x j) i = l i * C j i) := by
  let V := start u e
  have dv : finrank R V = 4 := (LinearMap.finrank_range_of_inj (start_inj e cv li)).trans d
  obtain ⟨z,⟨f,rfl⟩,nz,q,r,s⟩ := Growth.rigid V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
    (times_comm _ _) (times_comm _ _) (times_comm _ _) dv small large
  have nf : f ≠ 0 := fun eq => nz (by rw [eq,map_zero])

  have every (j : Fin 4) : C j * e f ∈ V := by
    have aux (i) (h : times (C i / u) (((times u).comp e) f) ∈ V) : C i * e f ∈ V := by
      change C i / u * (u * e f) ∈ V at h
      rwa [cancel _ _ _ (fun t z => cv t z i)] at h
    have h1 := aux 1 q
    have h2 := aux 2 r
    have h3 := aux 3 s
    fin_cases j
    · have m : u * e f ∈ V := ⟨f,rfl⟩
      conv_rhs at m => rw [p,pivot,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
      exact (V.add_mem_iff_left (V.smul_mem α h1)).mp
        ((V.add_mem_iff_left (V.smul_mem β h2)).mp ((V.add_mem_iff_left (V.smul_mem γ h3)).mp m))
    · exact h1
    · exact h2
    exact h3
  have pre (j : Fin 4) : ∃ y, ((times u).comp e) y = C j * e f := every j
  choose x hx using pre
  refine ⟨f,e f/u,x,nf,?_,fun i n => (div_mul_cancel₀ (e f i) n).symm,?_⟩
  · apply LinearIndependent.of_comp ((times u).comp e)
    rw [show ((times u).comp e) ∘ x = (fun j => C j * e f) from funext hx]
    exact li f nf
  intro j i n
  have id : u i * e (x j) i = C j i * e f i := congrFun (hx j) i
  change e (x j) i = e f i / u i * C j i
  apply mul_left_cancel₀ n
  rw [id,← mul_assoc,mul_div_cancel₀ _ n,mul_comm]
end

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- SquareReindex
/-! Order three independent outputs last, and recover their coordinates by linear tests. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module

theorem reindex {K : Type} [Field K] (G : Fin 4 → Fin 4 → K)
    (big : 3 ≤ finrank K (Submodule.span K (Set.range G))) :
    ∃ (e : Equiv.Perm (Fin 4)) (L : Fin 4 → (Fin 4 → K) →ₗ[K] K),
      ∀ i j, 0 < i → 0 < j → L i (G (e j)) = if i = j then 1 else 0 := by
  classical
  obtain ⟨J,f,hf,sp,li⟩ := exists_linearIndependent' K G
  let : Fintype J := Fintype.ofInjective f hf
  rw [← sp,finrank_span_eq_card li] at big
  have small : Fintype.card ↥((Set.range f)ᶜ : Set (Fin 4)) ≤ 1 := by
    rw [Fintype.card_compl_set,Set.card_range_of_injective hf,Fintype.card_fin]
    omega
  obtain ⟨z,hz⟩ : ∃ z, ∀ j, j ≠ z → j ∈ Set.range f := by
    by_cases h : ∀ j, j ∈ Set.range f
    · exact ⟨0,fun j _ => h j⟩
    push Not at h
    obtain ⟨z,mz⟩ := h
    refine ⟨z,fun j ne => ?_⟩
    by_contra bad
    exact ne (congrArg Subtype.val (Fintype.card_le_one_iff.mp small ⟨j,bad⟩ ⟨z,mz⟩))
  let e := Equiv.swap 0 z
  have he (j : Fin 4) (hj : 0 < j) : e j ∈ Set.range f :=
    hz _ (fun h => hj.ne' (e.injective (h.trans (Equiv.swap_apply_left _ _).symm)))
  let B := Basis.span li
  let F (i : Fin 4) := B.constr K (fun k => if e i = f k then (1:K) else 0)
  choose L hL using fun i => (F i).exists_extend
  refine ⟨e,L,?_⟩
  intro i j _ hj
  obtain ⟨k,hk⟩ := he j hj
  have p := DFunLike.congr_fun (hL i) (B k)
  change L i (B k).val = F i (B k) at p
  unfold F at p
  rw [Basis.constr_basis] at p
  simpa [B,hk] using p

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- SquareOff
/-! Three independent polar rows recover six off-diagonal products. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Rect Rect.Formal

private abbrev Pos := {i : Fin 4 // 0 < i}
private abbrev Pair := {p : Fin 4 × Fin 4 // 0 < p.1 ∧ p.1 < p.2}

theorem polar_ten {I : Type} [Fintype I] (Y : Fin 4 → I → R) (l : I → R)
    (G : Fin 4 → Fin 4 → R) (A : (I → R) →ₗ[R] Out16 R) (W : Submodule R (I → R))
    (m : ∀ i j, l * (Y i * Y j) ∈ W)
    (diag : LinearIndependent R (fun i => l * (Y i ^ 2)))
    (big : 3 ≤ finrank R (Submodule.span R (Set.range G)))
    (val : ∀ i j x, readRow R x (A (l * (Y i * Y j))) =
      (if x = i then G j else 0) + (if x = j then G i else 0)) :
    10 ≤ finrank R W := by
  obtain ⟨e,L,hL⟩ := reindex G big
  let B : (I → R) →ₗ[R] (Pos → R) :=
    LinearMap.pi fun y => (L y.val).comp ((readRow R (e 0)).comp A)
  let C : (I → R) →ₗ[R] (Pair → R) :=
    LinearMap.pi fun p => (L p.val.2).comp ((readRow R (e p.val.1)).comp A)
  have first : Function.Surjective (B.domRestrict W) := by
    apply single_surjective
    rintro ⟨j,hj⟩
    refine ⟨⟨_,m (e 0) (e j)⟩,?_⟩
    ext ⟨y,hy⟩
    change L y (readRow R (e 0) (A (l * (Y (e 0) * Y (e j))))) = _
    simp [val,e.injective.eq_iff,hj.ne,hL y j hy hj,Pi.single_apply]
  have second : Function.Surjective (C.domRestrict (W ⊓ B.ker)) := by
    apply single_surjective
    rintro ⟨⟨i,j⟩,hi,ij⟩
    change 0 < i at hi
    change i < j at ij
    have hj := lt_trans hi ij
    have z : l * (Y (e i) * Y (e j)) ∈ B.ker := by
      apply LinearMap.mem_ker.mpr
      ext y
      change L y.val (readRow R (e 0) (A (l * (Y (e i) * Y (e j))))) = 0
      simp [val,e.injective.eq_iff,hi.ne,hj.ne]
    refine ⟨⟨_,m (e i) (e j),z⟩,?_⟩
    ext ⟨⟨x,y⟩,hx,xy⟩
    change 0 < x at hx
    change x < y at xy
    have hy := lt_trans hx xy
    change L y (readRow R (e x) (A (l * (Y (e i) * Y (e j))))) = _
    rw [val,map_add,Pi.single_apply]
    simp only [Subtype.ext_iff,Prod.mk.injEq,e.injective.eq_iff,apply_ite (L y),
      hL y j hy hj,hL y i hy hi,map_zero]
    split_ifs <;> first | omega | simp_all
  have sqr : Submodule.span R (Set.range (fun i => l * (Y i ^ 2))) ≤
      ((W ⊓ B.ker) ⊓ C.ker : Submodule R (I → R)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    simp only [sq]
    have zero (x : Fin 4) : readRow R x (A (l * (Y i * Y i))) = 0 := by
      ext j
      rw [val,Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]
    refine ⟨⟨m i i,LinearMap.mem_ker.mpr ?_⟩,LinearMap.mem_ker.mpr ?_⟩
    · ext y
      change L y.val (readRow R (e 0) (A (l * (Y i * Y i)))) = 0
      rw [zero,map_zero]
    · ext p
      change L p.val.2 (readRow R (e p.val.1) (A (l * (Y i * Y i)))) = 0
      rw [zero,map_zero]
  have a := room_for_output _ _ first
  have b := room_for_output _ _ second
  have c := Submodule.finrank_mono sqr
  rw [show Fintype.card Pos = 3 by decide] at a
  rw [show Fintype.card Pair = 3 by decide] at b
  rw [finrank_span_eq_card diag,Fintype.card_fin] at c
  omega

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- SquareDiff
/-! Differentiate a vanishing product through a binary linear map. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal
open Polynomial in
theorem diff_mul (x y : R) : diff (x*y) = diff x * y + x * diff y := by
  apply diff_of _ (x.num*y.num) (x.denom*y.denom)
    (by rw [map_mul]; exact mul_ne_zero (nz x) (nz y))
  · rw [map_mul,map_mul,← den,← den]; ring
  have p := calc_diff x _ _ (den x)
  have q := calc_diff y _ _ (den y)
  simp only [derivative_mul,map_add,map_mul,← p,← q,← den]
  ring

theorem diff_sq (x : R) : diff (x^2) = 0 := by
  rw [sq,diff_mul,mul_comm,double]

theorem diff_bit (x : F) : diff (algebraMap F R x) = 0 := by
  exact (congrArg diff (embedded_square (K:=R) x)).symm.trans (diff_sq _)

omit [Fintype I] in
theorem diff_y (b : M →ₗ[F] (I → F)) (p : Frame H) (s : R) (k : Fin 4) (i : I) :
    diff (Y b p t (s^2) k i) = col R b p.g k i := by
  simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,col,embed,diff_add,diff_tmul,
    diff_mul (s^2),diff_bit,diff_sq,zero_mul,mul_zero,add_zero,zero_add]

omit [Fintype I] in
theorem sum_diff (f : I → R) (s : Finset I) : diff (∑ i ∈ s, f i) = ∑ i ∈ s, diff (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [diff_zero]
  | @insert x s nx ih => rw [sum_insert nx,sum_insert nx,diff_add,ih]

theorem trace_diff (a : M →ₗ[F] (I → F)) (x : I → R) :
    traceMap R a (diff ∘ x) = diff ∘ (traceMap R a x) := by
  ext A
  change (∑ i, diff (x i) * algebraMap F R (a A i)) =
     diff (∑ i, x i * algebraMap F R (a A i))
  rw [sum_diff]
  simp only [diff_mul,diff_bit,mul_zero,add_zero]

def logMap (a : M →ₗ[F] (I → F)) (l : I → R) :=
  (proj16 a).comp (times ((diff ∘ l) / l))

theorem polar (C C' : Fin 4 → I → R) (dc : ∀ k i, diff (C k i) = C' k i)
    (l : I → R) (i j : Fin 4) (blank : traceMap R a (l * (C i * C j)) = 0) :
    logMap a l (l * (C i * C j)) =
      proj16 a (C' i * (l * C j)) + proj16 a (C' j * (l * C i)) := by
  have e : diff ∘ (l * (C i * C j)) =
      ((diff ∘ l) / l) * (l * (C i * C j)) + (C' i * (l * C j) + C' j * (l * C i)) := by
    ext k
    simp only [Function.comp_apply,Pi.mul_apply,Pi.add_apply,Pi.div_apply,diff_mul,dc]
    by_cases z : l k = 0
    · simp [z,diff_zero]
    rw [← mul_assoc (_ / _) (l k),div_mul_cancel₀ _ z]
    ring
  have z : proj16 a (diff ∘ (l * (C i * C j))) = 0 := by
    ext ⟨x,y⟩
    change traceMap R a (diff ∘ _) (test y x) = 0
    rw [trace_diff,blank]
    exact diff_zero
  rw [e,map_add,map_add] at z
  exact (eq_neg_of_add_eq_zero_left z).trans (funext fun _ => CharTwo.neg_eq _)

end Audit43.Binary.Eight.Early.SquareGrowth
end

noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

-- WideFirst
/-! Two projections of rank seven, with just one parameter derivative. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

variable {J T Z : Type} [AddCommGroup J] [Module R J]
  [AddCommGroup T] [Module R T] [FiniteDimensional R T]
  [AddCommGroup Z] [Module R Z] [FiniteDimensional R Z]

theorem first_choice (A B : J →ₗ[R] T) (π : T →ₗ[R] Z)
    (free : Function.Surjective (A.prod (π.comp B))) :
    ∃ v : R, diff v = 1 ∧ v^2 - v ≠ 0 ∧
      Function.Surjective ((A + v • B).prod (π.comp B)) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  have fin := generic _ (B.prod 0) 0 free
  have inj : Function.Injective (fun x : R => t+x^2) :=
    fun _ _ e => sq_inj (add_left_cancel e)
  obtain ⟨r,ok⟩ := (fin.preimage inj.injOn).exists_notMem
  let v := t + r^2
  have dv : diff v = 1 := by
    have one : diff 1 = 0 := by simpa using diff_bit 1
    have dt := diff_tmul 1
    rw [one,mul_zero,add_zero,mul_one] at dt
    rw [show v = _ from (rfl : v = t + r^2),diff_add,diff_sq,dt,add_zero]
  refine ⟨v,dv,?_,?_⟩
  · intro e
    have z := congrArg diff (sub_eq_zero.mp e)
    rw [diff_sq,dv] at z
    exact zero_ne_one z
  have eq : (A + v • B).prod (π.comp B) =
      A.prod (π.comp B) + v • B.prod 0 + v^2 • (0 : J →ₗ[R] (T × Z)) := by
    ext <;> simp
  rw [eq]
  exact not_not.mp ok

omit [FiniteDimensional R T] [FiniteDimensional R Z] in
theorem reroute {A B : J →ₗ[R] T} {π : T →ₗ[R] Z} {v : R}
    (nz : v^2 - v ≠ 0) (first : Function.Surjective ((A + v • B).prod (π.comp B))) :
    Function.Surjective ((A + v • B).prod (π.comp (A + v^2 • B))) := by
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := first (x,(v^2 - v)⁻¹ • (y - π x))
  have ex : A u + v • B u = x := congrArg Prod.fst hu
  have ey : π (B u) = (v^2 - v)⁻¹ • (y - π x) := congrArg Prod.snd hu
  refine ⟨u,Prod.ext ex (show π (A u + v^2 • B u) = y from ?_)⟩
  have sub : π (A u + v^2 • B u) - π x = y - π x := by
    rw [← ex,← map_sub,add_sub_add_left_eq_sub,← sub_smul,map_smul,ey,
      smul_inv_smul₀ nz,ex]
  exact sub_left_inj.mp sub
end

-- WideChoice
/-! A single derivative and a single Frobenius power give the desired pair of projections. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

variable {J T Z : Type} [AddCommGroup J] [Module R J]
  [AddCommGroup T] [Module R T] [FiniteDimensional R T]
  [AddCommGroup Z] [Module R Z] [FiniteDimensional R Z]

theorem parameters (A B C : J →ₗ[R] T) (π : T →ₗ[R] Z)
    (free : Function.Surjective (A.prod (π.comp B))) :
    ∃ v s : R, diff v = 1 ∧ Bits v (s^2) ∧
      Function.Surjective ((mix A B C v (s^2)).prod (π.comp B)) ∧
      Function.Surjective ((mix A B C v (s^2)).prod (π.comp (mix A B C (v^2) ((s^2)^2)))) := by
  obtain ⟨v,dv,nz,first⟩ := first_choice A B π free
  have second := reroute nz first
  let bad (w : F × F) := -(algebraMap F R w.1 + v * algebraMap F R w.2)
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  have fin := ((Set.finite_range bad).union
    (generic _ (C.prod (0 : J →ₗ[R] Z)) 0 first)).union (generic _ (C.prod (0 : J →ₗ[R] Z)) ((0 : J →ₗ[R] T).prod (π.comp C)) second)
  obtain ⟨s,hs⟩ := (fin.preimage sq_inj.injOn).exists_notMem
  obtain ⟨h₁,h₂⟩ := not_or.mp hs
  obtain ⟨h₀,h₁⟩ := not_or.mp h₁
  refine ⟨v,s,dv,?_,?_,?_⟩
  · intro x y z r
    have bit : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases bit z with rfl|rfl
    · rw [map_zero,mul_zero,add_zero] at r
      have n := nz
      have hit := mt (two_bits (K:=R) (t:=v) (x:=x) (y:=y)
        (fun e => n (by simp [e])) (fun e => n (by simp [e]))) (not_not.mpr r)
      simpa using hit
    rw [map_one,mul_one] at r
    exact (h₀ ⟨(x,y),(eq_neg_of_add_eq_zero_right r).symm⟩).elim
  · have eq : (mix A B C v (s^2)).prod (π.comp B) =
        (A + v • B).prod (π.comp B) + s^2 • C.prod (0 : J →ₗ[R] Z) + (s^2)^2 • (0 : J →ₗ[R] (T × Z)) := by
      ext <;> simp [mix]
    rw [eq]
    exact not_not.mp h₁
  have eq : (mix A B C v (s^2)).prod (π.comp (mix A B C (v^2) ((s^2)^2))) =
      (A + v • B).prod (π.comp (A + v^2 • B)) + s^2 • C.prod (0 : J →ₗ[R] Z) + (s^2)^2 • (0 : J →ₗ[R] T).prod (π.comp C) := by
    ext <;> simp [mix]
  rw [eq]
  exact not_not.mp h₂
end

end Audit43.Binary.Eight.Early.WideGrowth
end

-- WideObstruction
/-! Two four-dimensional images cannot satisfy the polar identities in a five-space. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module

theorem obstruction {K J E T : Type} [Field K]
    [AddCommGroup J] [Module K J] [FiniteDimensional K J]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup T] [Module K T]
    (F G : J →ₗ[K] E) (B : E →ₗ[K] T)
    (j : finrank K J = 4) (d : finrank K E ≤ 5)
    (inj : Function.Injective F) (inj' : Function.Injective G)
    (free : ∀ x : J, x ≠ 0 → ∀ c : K, F x ≠ c • G x)
    (small : finrank K B.ker ≤ 2)
    (rel : ∀ v w v' w', F v = G w → F v' = G w' → ∀ L : T →ₗ[K] K,
      L (B (F w')) • v + L (B (F v)) • w' =
      L (B (F w)) • v' + L (B (F v')) • w) : False := by
  let H := (F.range ⊓ G.range : Submodule K E)
  have three : 3 ≤ finrank K H := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq F.range G.range
    rw [LinearMap.finrank_range_of_inj inj,LinearMap.finrank_range_of_inj inj',j] at e
    have s := (F.range ⊔ G.range : Submodule K E).finrank_le
    unfold H
    omega
  obtain ⟨x,hx,bx⟩ : ∃ x ∈ H, B x ≠ 0 := by
    by_contra! h
    have sub : H ≤ B.ker := fun y hy => LinearMap.mem_ker.mpr (h y hy)
    have := Submodule.finrank_mono sub
    omega
  obtain ⟨v,ev⟩ := hx.1
  obtain ⟨w,ew⟩ := hx.2
  obtain ⟨L,hL⟩ := Projective.exists_dual_eq_one K bx
  obtain ⟨P,hP⟩ := G.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj')
  let f := L.comp B
  let D := (f.prod (f.comp (F.comp P))).domRestrict H
  have good : D.ker ≠ ⊥ := by
    intro bad
    have a := D.finrank_range_add_finrank_ker
    rw [bad,finrank_bot] at a
    have b := D.range.finrank_le
    rw [finrank_prod,finrank_self] at b
    omega
  obtain ⟨y,my,ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot good
  obtain ⟨v',ev'⟩ := y.property.1
  obtain ⟨w',ew'⟩ := y.property.2
  have vv : v' ≠ 0 := by
    intro e
    exact ny (Subtype.ext (ev'.symm.trans (by rw [e,map_zero]; rfl)))
  have u : L (B y.val) = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp my)
  have z : L (B (F (P y.val))) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp my)
  have p : P y.val = w' := by rw [← ew',← LinearMap.comp_apply,hP]; rfl
  rw [p] at z
  have t := rel v w v' w' (ev.trans ew.symm) (ev'.trans ew'.symm) L
  rw [ev,ev',hL,u,z,zero_smul,zero_smul,one_smul,zero_add,add_zero] at t
  exact free v' vv (L (B (F w))) (ev'.trans (ew'.symm.trans (by rw [t,map_smul])))

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- WideCommon
/-! Two independent vectors in the common kernel yield two maps from the
four-space into the five-space, with every member of the pencil injective. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Rect Rect.Formal GrowthProof Finset

variable {I X : Type} [AddCommGroup X] [Module R X]
  {C : Fin 4 → I → R} {α β γ : R} {u : I → R}

private theorem lift_on (e : X →ₗ[R] (I → R)) (cv : Cover C u)
    (pu : u = pivot C α β γ) (z : I → R)
    (hz : z ∈ Growth.fixedPart (start u e) (times (C 1/u)) (times (C 2/u)) (times (C 3/u))) :
    ∃ (f : X) (P : (Fin 4 → R) →ₗ[R] X), ((times u).comp e) f = z ∧
      ∀ j, ((times u).comp e) (P j) = (∑ k, j k • C k) * e f := by
  let V := start u e
  obtain ⟨⟨⟨⟨f,rfl⟩,q⟩,r⟩,s⟩ := hz
  have every (j : Fin 4) : C j * e f ∈ V := by
    have aux (i) (h : times (C i / u) (((times u).comp e) f) ∈ V) : C i * e f ∈ V := by
      change C i / u * (u * e f) ∈ V at h
      rwa [cancel _ _ _ (fun t z => cv t z i)] at h
    have h1 := aux 1 q
    have h2 := aux 2 r
    have h3 := aux 3 s
    fin_cases j
    · have m : u * e f ∈ V := ⟨f,rfl⟩
      conv_rhs at m => rw [pu,pivot,add_mul,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc]
      exact (V.add_mem_iff_left (V.smul_mem α h1)).mp
        ((V.add_mem_iff_left (V.smul_mem β h2)).mp ((V.add_mem_iff_left (V.smul_mem γ h3)).mp m))
    · exact h1
    · exact h2
    exact h3
  have pre (j : Fin 4) : ∃ y, ((times u).comp e) y = C j * e f := every j
  choose x hx using pre
  refine ⟨f,Fintype.linearCombination R x,rfl,fun j => ?_⟩
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,hx,sum_mul,smul_mul_assoc]

private theorem recover (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R) (u : I → R)
    (f : X) (P : (Fin 4 → R) →ₗ[R] X)
    (h : ∀ j, ((times u).comp e) (P j) = (∑ k, j k • C k) * e f) :
    ∃ l : I → R, ∀ j i, u i ≠ 0 → e (P j) i = l i * (∑ k, j k • C k) i := by
  refine ⟨e f / u,fun j i n => ?_⟩
  have id : u i * e (P j) i = (∑ k, j k • C k) i * e f i := congrFun (h j) i
  change e (P j) i = e f i / u i * (∑ k, j k • C k) i
  apply mul_left_cancel₀ n
  rw [id,← mul_assoc,mul_div_cancel₀ _ n,mul_comm]

theorem common_pair [Fintype I] (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R)
    (cv : Cover C u) (pu : u = pivot C α β γ)
    (d : finrank R X = 5)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun k => C k * e x))
    (small : finrank R (normalStep (start u e) C u) ≤ 10)
    (large : 17 ≤ finrank R (normalPure (start u e) C u)) :
    ∃ P Q : (Fin 4 → R) →ₗ[R] X,
      Function.Injective P ∧ Function.Injective Q ∧
      (∀ x, x ≠ 0 → ∀ c : R, P x ≠ c • Q x) ∧
      (∃ l : I → R, ∀ j i, u i ≠ 0 → e (P j) i = l i * (∑ k, j k • C k) i) ∧
      (∃ l : I → R, ∀ j i, u i ≠ 0 → e (Q j) i = l i * (∑ k, j k • C k) i) := by
  let V := start u e
  let W := Growth.fixedPart V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
  have dv : finrank R V = 5 := (LinearMap.finrank_range_of_inj (start_inj e cv li)).trans d
  have dw : finrank R W = 2 := by
    have a := Growth.common5 V (times (C 1/u)) (times (C 2/u)) (times (C 3/u))
      (times_comm _ _) (times_comm _ _) (times_comm _ _) (by rw [dv]; exact small)
      ((Nat.add_le_add_right small 7).trans large)
    change finrank R W + 3 = _ at a
    omega
  let B := finBasisOfFinrankEq R W dw
  obtain ⟨f,P,hf,hP⟩ := lift_on e cv pu _ (B 0).property
  obtain ⟨g,Q,hg,hQ⟩ := lift_on e cv pu _ (B 1).property
  have nf : f ≠ 0 := fun z => B.ne_zero 0 (Subtype.ext (hf.symm.trans (by rw [z,map_zero]; rfl)))
  have ng : g ≠ 0 := fun z => B.ne_zero 1 (Subtype.ext (hg.symm.trans (by rw [z,map_zero]; rfl)))
  have nz (x : X) (nx : x ≠ 0) (j : Fin 4 → R) (z : (∑ k, j k • C k) * e x = 0) :
      j = 0 := by
    simp only [sum_mul,smul_mul_assoc] at z
    exact funext (Fintype.linearIndependent_iff.mp (li x nx) j z)
  refine ⟨P,Q,(injective_iff_map_eq_zero P).mpr ?_,(injective_iff_map_eq_zero Q).mpr ?_,
    ?_,recover e C u f P hP,recover e C u g Q hQ⟩
  · intro x z
    apply nz f nf
    rw [← hP,z,map_zero]
  · intro x z
    apply nz g ng
    rw [← hQ,z,map_zero]
  intro x nx c eq
  apply nx
  have n : f - c • g ≠ 0 := by
    intro h
    have dep : B 0 = c • B 1 := by
      apply Subtype.ext
      rw [Submodule.coe_smul_of_tower,← hf,← hg,sub_eq_zero.mp h,map_smul]
    have id := congrArg (fun b => B.repr b 0) dep
    simp at id
  apply nz (f - c • g) n
  rw [map_sub,map_smul,mul_sub,mul_smul_comm,← hP,← hQ,eq,map_smul,sub_self]

end Audit43.Binary.Eight.Early.SquareGrowth
end

noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

-- WidePolar
/-! Extend the derivative identities bilinearly after differentiating the four generators. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

abbrev J := Fin 4 → R
def basis (i : Fin 4) : J := Pi.single i 1

theorem expand (v : J) : ∑ i, v i • basis i = v := by
  ext j
  simp [basis,Finset.sum_apply,Pi.single_apply]

def combine (C : Fin 4 → I → R) (v : J) := ∑ k, v k • C k

omit [Fintype I] in
theorem generator (C : Fin 4 → I → R) (i : Fin 4) : combine C (basis i) = C i := by
  simp [combine,basis,Pi.single_apply]

omit [Fintype I] in
theorem polar_extend (C : Fin 4 → I → R) (l : I → R)
    (A : (I → R) →ₗ[R] J) (f : J →ₗ[R] R)
    (gen : ∀ i j, A (l * (C i * C j)) =
      f (basis j) • basis i + f (basis i) • basis j)
    (v w : J) :
    A (l * (combine C v * combine C w)) = f w • v + f v • w := by
  have e (x : J) : ∑ k, x k * f (basis k) = f x := by
    simpa only [map_sum,map_smul,smul_eq_mul] using congrArg f (expand x)
  have each (i : Fin 4) : A (l * (C i * combine C w)) =
      f w • basis i + f (basis i) • w := by
    simp only [combine,mul_sum,mul_smul_comm,map_sum,map_smul,gen,smul_add,
      sum_add_distrib,smul_smul,← sum_smul,e]
    have u := congrArg (f (basis i) • ·) (expand w)
    simp only [smul_sum,smul_smul,mul_comm (f (basis i))] at u
    rw [u]
  rw [show combine C v = ∑ k, v k • C k from rfl]
  simp only [sum_mul,smul_mul_assoc,mul_sum,mul_smul_comm,map_sum,map_smul,each,smul_add,
      sum_add_distrib,smul_smul,← sum_smul,e]
  have u := congrArg (f w • ·) (expand v)
  simp only [smul_sum,smul_smul,mul_comm (f w)] at u
  rw [u]
end

-- WideCross
/-! Two common multipliers are incompatible with the derivative on a five-dimensional space. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

variable {X : Type} [AddCommGroup X] [Module R X] [FiniteDimensional R X]

omit [Fintype I] [FiniteDimensional R X] in
theorem cross (C : Fin 4 → I → R) {u : I → R} (cv : Cover C u)
    (e : X →ₗ[R] (I → R)) (P Q : J →ₗ[R] X) (l r : I → R)
    (hp : ∀ v i, u i ≠ 0 → e (P v) i = l i * combine C v i)
    (hq : ∀ w i, u i ≠ 0 → e (Q w) i = r i * combine C w i)
    (v w v' w' : J) (h : P v = Q w) (h' : P v' = Q w') :
    l * (combine C v * combine C w') = l * (combine C v' * combine C w) := by
  ext i
  by_cases z : u i = 0
  · have q (v : J) : combine C v i = 0 := by
      simp [combine,Finset.sum_apply,cv i z]
    simp [q]
  have a := hp v i z
  have b := hp v' i z
  rw [h,hq _ _ z] at a
  rw [h',hq _ _ z] at b
  simp only [Pi.mul_apply,← mul_assoc,← a,← b]
  ring

omit [Fintype I] in
theorem incompatible (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R)
    {u : I → R} (cv : Cover C u) (P Q : J →ₗ[R] X)
    (B : X →ₗ[R] J) (d : finrank R X ≤ 5) (inj : Function.Injective P)
    (inj' : Function.Injective Q) (free : ∀ x, x ≠ 0 → ∀ c : R, P x ≠ c • Q x)
    (small : finrank R B.ker ≤ 2)
    (l r : I → R) (hp : ∀ v i, u i ≠ 0 → e (P v) i = l i * combine C v i)
    (hq : ∀ w i, u i ≠ 0 → e (Q w) i = r i * combine C w i)
    (A : (I → R) →ₗ[R] Out16 R)
    (val : ∀ i j k, readRow R k (A (l * (C i * C j))) =
      (if k = i then B (P (basis j)) else 0) + (if k = j then B (P (basis i)) else 0)) :
    False := by
  apply obstruction P Q B (by rw [finrank_pi,Fintype.card_fin]) d inj inj' free small
  intro v w v' w' h h' L
  let T : (I → R) →ₗ[R] J :=
    LinearMap.pi fun k => L.comp ((readRow R k).comp A)
  let f := L.comp (B.comp P)
  have gen (i j) : T (l * (C i * C j)) =
      f (basis j) • basis i + f (basis i) • basis j := by
    ext k
    change L (readRow R k (A (l * (C i * C j)))) = _
    rw [val,map_add]
    simp [f,basis,apply_ite (L),Pi.single_apply]
  have id := congrArg T (cross C cv e P Q l r hp hq v w v' w' h h')
  rw [polar_extend C l T f gen,polar_extend C l T f gen] at id
  exact id
end

-- WideForce
/-! A first gain of five would force two incompatible multipliers. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem force_eleven {X : Type} [AddCommGroup X] [Module R X] [FiniteDimensional R X]
    (e : X →ₗ[R] (I → R)) (C : Fin 4 → I → R)
    {u : I → R} {α β γ : R} (cv : Cover C u) (pu : u = pivot C α β γ)
    (B : X →ₗ[R] J) (d : finrank R X = 5) (small : finrank R B.ker ≤ 2)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun i => C i * e x))
    (large : 17 ≤ finrank R (normalPure (SquareGrowth.start u e) C u))
    (N : Submodule R (I → R)) (blank : ∀ i x, C i * e x ∈ N)
    (polarizes : ∀ (P : J →ₗ[R] X) (l : I → R),
      (∀ v i, u i ≠ 0 → e (P v) i = l i * combine C v i) →
      ∃ A : (I → R) →ₗ[R] Out16 R,
      ∀ i j k, readRow R k (A (l * (C i * C j))) =
        (if k = i then B (P (basis j)) else 0) + (if k = j then B (P (basis i)) else 0)) :
    11 ≤ finrank R N := by
  by_contra! bad
  have inc := step_killed e cv pu N blank
  have sz := (Submodule.finrank_mono inc).trans (show finrank R N ≤ 10 by omega)
  obtain ⟨P,Q,ip,iq,free,⟨l,hp⟩,⟨r,hq⟩⟩ := common_pair e C cv pu d li sz large
  obtain ⟨A,v⟩ := polarizes P l hp
  exact incompatible e C cv P Q B d.le ip iq free small l r hp hq A v
end

end Audit43.Binary.Eight.Early.WideGrowth
end

noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset

-- SquareScale
/-! A common rescaling gives four squares and three independent derivative rows. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal

theorem big_rows {L : Type} [AddCommGroup L] [Module R L] [FiniteDimensional R L]
    {T : Submodule R (Fin 4 → R)} (A B : L →ₗ[R] T)
    (d : finrank R A.ker = 4) (sz : finrank R T = 3)
    (sur : Function.Surjective (A.prod B)) (x : Fin 4 → A.ker) (li : LinearIndependent R x) :
    3 ≤ finrank R (Submodule.span R (Set.range (fun j => (B (x j).val).val))) := by
  let G := fun j => (B (x j).val).val
  have top : Submodule.span R (Set.range x) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card li,Fintype.card_fin,d])
  suffices sub : T ≤ Submodule.span R (Set.range G) from sz.ge.trans (Submodule.finrank_mono sub)
  intro y m
  obtain ⟨z,e⟩ := sur (0,⟨y,m⟩)
  let u : A.ker := ⟨z,LinearMap.mem_ker.mpr (congrArg Prod.fst e)⟩
  let L := T.subtype.comp (B.comp A.ker.subtype)
  have id : L u = y := congrArg (fun p : T × T => p.2.val) e
  rw [← id]
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (show u ∈
    Submodule.span R (Set.range x) by rw [top]; exact Submodule.mem_top)
  rw [← hr,map_sum]
  exact (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨r,by simp only [map_smul]; rfl⟩

omit [Fintype I] in
theorem diag_free (C : Fin 4 → I → R) (u l y : I → R) (cv : Cover C u)
    (pivot : ∀ i, u i ≠ 0 → y i = l i * u i)
    (li : LinearIndependent R (fun i => C i ^ 2 * y)) :
    LinearIndependent R (fun i => l * (C i ^ 2)) := by
  apply LinearIndependent.of_comp (times u)
  have e : times u ∘ (fun i => l * (C i ^ 2)) = fun i => C i ^ 2 * y := by
    ext k i
    change u i * (l i * (C k i)^2) = (C k i)^2 * y i
    by_cases z : u i = 0
    · simp [cv i z k]
    rw [pivot i z]
    ring
  rw [e]
  exact li

omit [Fintype I] in
theorem cancel_common {u y l c v : I → R} (zero : ∀ i, u i = 0 → v i = 0)
    (eq : ∀ i, u i ≠ 0 → y i = l i * c i) :
    v * y = l * (v * c) := by
  ext i
  by_cases z : u i = 0
  · simp [zero i z]
  simp only [Pi.mul_apply,eq i z,mul_left_comm]
end

-- SquareTen
/-! A common rescaling of the mixed columns forces ten dimensions. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal

abbrev vec (rep : Formula H h a b) (p : Frame H) (v w : R) :=
  (E R h).subtype.comp (U rep p v w).ker.subtype

theorem blank (rep : Formula H h a b) (p : Frame H) (v w : R)
    (i : Fin 4) (x : (U rep p v w).ker) :
    Y b p v w i * vec rep p v w x ∈ (traceMap R a).ker := by
  apply LinearMap.mem_ker.mpr
  ext A
  change traceMap R a (Y b p v w i * x.val.val) A = 0
  rw [eval_mix rep,LinearMap.mem_ker.mp x.property]
  simp

theorem ten_bound (rep : Formula H h a b) (p : Frame H) (s : R) {u : I → R}
    (sz : finrank R (U rep p t (s^2)).ker = 4) (wh : width H = 3)
    (cv : Cover (Y b p t (s^2)) u)
    (sur : Function.Surjective ((U rep p t (s^2)).prod (row R rep p.g)))
    (l : I → R) (x : Fin 4 → (U rep p t (s^2)).ker) (li : LinearIndependent R x)
    (eq : ∀ j i, u i ≠ 0 → vec rep p t (s^2) (x j) i = l i * Y b p t (s^2) j i)
    (diag : LinearIndependent R (fun i => l * (Y b p t (s^2) i ^ 2))) :
    10 ≤ finrank R (traceMap R a).ker := by
  let C := Y b p t (s^2)
  let B := col R b p.g
  let G (j) := (row R rep p.g (x j).val).val
  have inc (i j) : l * (C i * C j) ∈ (traceMap R a).ker := by
    rw [← cancel_common (u:=u) (v:=C i) (fun k z => cv k z i) (eq j)]
    exact blank rep p _ _ _ _
  have big := big_rows _ _ sz (dimD wh) sur x li
  apply polar_ten C l G (logMap a l) _ inc diag big

  intro i j k
  have van (i : Fin 4) (m : I) (z : u m = 0) : B i m = 0 := by
    have e := cv m z i
    have f := congrArg diff e
    rw [diff_y,diff_zero] at f
    exact f
  have aux (i j) : B i * (l * C j) = col R b p.g i * (x j).val.val := by
    rw [mul_left_comm]
    exact (cancel_common (van i) (eq j)).symm
  rw [polar C B (diff_y b p s) l i j (LinearMap.mem_ker.mp (inc i j)),map_add,
    aux,aux,read_col rep,read_col rep]
end

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- WidePair
/-! If every evaluation has rank at most r, equality in the column count
forces all active evaluations to have a common image. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed

private theorem smaller {H L : Space} (sub : L ≤ H) (u : V) :
    (evaluate L u).range ≤ (evaluate H u).range := by
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨_,sub x.property⟩,rfl⟩

private theorem eval_cap (H : Space) (m r : ℕ) (w : width H ≤ m)
    (small : ∀ u, finrank F (evaluate H u).range ≤ r) :
    finrank F H ≤ m*r := by
  induction m generalizing H with
  | zero =>
    have e := rectangle H
    rw [show width H = 0 by omega,zero_mul] at e
    omega
  | succ m ih =>
    by_contra! high
    obtain ⟨u,hu⟩ := active (H:=H) (by omega)
    have := slice_width hu
    have a := ih (slice H u) (by omega)
      (fun v => (Submodule.finrank_mono (smaller (slice_le H u) v)).trans (small v))
    have b := slice_rank H u
    have c := small u
    rw [Nat.succ_mul] at high
    omega

private theorem full_active (H : Space) (m r : ℕ) (w : width H ≤ m+1)
    (small : ∀ u, finrank F (evaluate H u).range ≤ r)
    (d : (m+1)*r ≤ finrank F H) (u : V) (hu : u ∉ orth H) :
    r ≤ finrank F (evaluate H u).range ∧ m*r ≤ finrank F (slice H u) := by
  have := slice_width hu
  have a := eval_cap (slice H u) m r (by omega)
    (fun v => (Submodule.finrank_mono (smaller (slice_le H u) v)).trans (small v))
  have b := slice_rank H u
  have c := small u
  rw [Nat.succ_mul] at d
  omega

theorem eval_rigid (H : Space) (m r : ℕ) (w : width H ≤ m+2)
    (small : ∀ u, finrank F (evaluate H u).range ≤ r)
    (d : (m+2)*r ≤ finrank F H) (pos : 0 < r) : height H ≤ r := by
  obtain ⟨u,hu⟩ := active (H:=H) (lt_of_lt_of_le (Nat.mul_pos (by omega) pos) d)
  let L := slice H u
  let U := (evaluate H u).range
  have wu : width L < width H := slice_width hu
  obtain ⟨du,dl⟩ := full_active H (m+1) r w small d u hu
  have common (v : V) (hv : v ∉ orth L) : (evaluate H v).range ≤ U := by
    have s := fun t => (Submodule.finrank_mono (smaller (slice_le H u) t)).trans (small t)
    have low := (full_active L m r (by omega) s dl v hv).1
    let T := (evaluate H (u+v)).range
    have b : (evaluate L v).range ≤ T := by
      rintro _ ⟨x,rfl⟩
      refine ⟨⟨_,slice_le H u x.property⟩,?_⟩
      rw [map_add,LinearMap.add_apply]
      exact (congrArg (· + evaluate L v x) (mem_slice.mp x.property).2).trans (zero_add _)
    have eq := Submodule.eq_of_le_of_finrank_le (smaller (slice_le H u) v)
      ((small v).trans low)
    have sub : (evaluate H v).range ≤ T := eq.ge.trans b
    have su : U ≤ T := by
      rintro _ ⟨x,rfl⟩
      have both : evaluate H u x + evaluate H v x ∈ T :=
        ⟨x,by rw [map_add,LinearMap.add_apply]⟩
      exact (T.add_mem_iff_left (sub ⟨x,rfl⟩)).mp both
    exact sub.trans (Submodule.eq_of_le_of_finrank_le su ((small _).trans du)).ge
  apply (height_le (P:=U) ?_).trans (small _)
  intro x hx v
  by_cases hv : v ∈ orth L
  · obtain ⟨t,ht⟩ := active (H:=L) (lt_of_lt_of_le (Nat.mul_pos (by omega) pos) dl)
    have h : v+t ∉ orth L := fun e => ht (((orth L).add_mem_iff_right hv).mp e)
    have a : evaluate H (v+t) ⟨x,hx⟩ ∈ U := common _ h ⟨_,rfl⟩
    rw [map_add,LinearMap.add_apply] at a
    exact (U.add_mem_iff_left (common _ ht ⟨⟨x,hx⟩,rfl⟩)).mp a
  exact common _ hv ⟨⟨x,hx⟩,rfl⟩

theorem wide_pair {H : Space} (d : finrank F H = 9) (h : height H = 3)
    (w : width H = 4) :
    ∃ f g, finrank F (slice (rev H) f) = 5 ∧
      finrank F (slice (slice (rev H) f) g) ≤ 2 := by
  let L := rev H
  have wl : width L = 3 := h
  have hl : height L = 4 := by rw [height,show L = rev H from rfl,rev_rev,w]
  have dl : finrank F L = 9 := (dim_rev H).trans d
  obtain ⟨f,hf⟩ : ∃ f, 3 < finrank F (evaluate L f).range := by
    by_contra! bad
    have t := eval_rigid L 1 3 wl.le bad dl.ge (by decide)
    omega
  have a := slice_rank L f
  have b := image_bound L f
  have sf : finrank F (slice L f) = 5 := by omega
  have nf : f ∉ orth L := by
    intro z
    have sub : L ≤ slice L f := fun x hx => mem_slice.mpr ⟨hx,mem_orth.mp z x hx⟩
    have := Submodule.finrank_mono sub
    omega
  have wf := slice_width nf
  obtain ⟨g,hg⟩ : ∃ g, 2 < finrank F (evaluate (slice L f) g).range := by
    by_contra! bad
    have := eval_cap (slice L f) 2 2 (by omega) bad
    omega
  refine ⟨f,g,sf,?_⟩
  change finrank F (slice (slice L f) g) ≤ 2
  have := slice_rank (slice L f) g
  omega

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- WideReady
/-! A binary pair with projection ranks four and three stays free after scalar extension. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth
open Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)}
  {a b : M →ₗ[F] (I → F)}

private theorem active_cut (J : Space) (u : V)
    (lt : finrank F (slice J u) < finrank F J) : width (slice J u) < width J := by
  apply slice_width
  intro z
  have sub : J ≤ slice J u := fun x hx => mem_slice.mpr ⟨hx,mem_orth.mp z x hx⟩
  exact lt.not_ge (Submodule.finrank_mono sub)

private theorem complete_pair (d : finrank F H = 9) (ht : height H = 3)
    (f g : V) (df : finrank F (slice (rev H) f) = 5)
    (dg : finrank F (slice (slice (rev H) f) g) ≤ 2) :
    ∃ p : Frame H, p.f = f ∧ p.g = g := by
  let T := slice (slice (rev H) f) g
  have a := active_cut (rev H) f (by rw [dim_rev,d,df]; decide)
  have b := active_cut (slice (rev H) f) g (by omega)
  have wc : width T ≤ 1 := by
    change width (rev H) = 3 at ht
    unfold T
    omega
  have pos : 0 < finrank F T := by
    have r := (evaluate (slice (rev H) f) g).range.finrank_le
    rw [vdim] at r
    have := slice_rank (slice (rev H) f) g
    unfold T
    omega
  obtain ⟨l,hl⟩ := active pos
  have z : slice T l = ⊥ := by
    have := slice_width hl
    have cap := rectangle (slice T l)
    rw [show width (slice T l) = 0 by omega,zero_mul] at cap
    exact Submodule.finrank_eq_zero.mp (le_antisymm cap (Nat.zero_le _))
  refine ⟨⟨f,g,l,?_⟩,rfl,rfl⟩
  intro x p q t
  rw [← flip_eval] at p q t
  have m : ((turn H).symm x).val ∈ slice T l :=
    mem_slice.mpr ⟨mem_slice.mpr ⟨mem_slice.mpr ⟨((turn H).symm x).property,p⟩,q⟩,t⟩
  rw [z] at m
  apply (turn H).symm.injective
  rw [map_zero]
  exact Subtype.ext m

private def input (h : H →ₗ[F] (I → F)) (x : rev H) : E R h :=
  ⟨embed R (h (turn H x)),Submodule.subset_span ⟨_,⟨_,rfl⟩,rfl⟩⟩

private theorem at_input (rep : Formula H h a b) (x : rev H) (v : V) :
    (row R rep v (input h x)).val = embed R (evaluate (rev H) v x) := by
  change probe R a b v (embed R (h (turn H x))) = _
  rw [probe_binary rep,← flip_eval,LinearEquiv.symm_apply_apply]
  rfl

private theorem first (rep : Formula H h a b) (d : finrank F H = 9)
    (f : V) (df : finrank F (slice (rev H) f) = 5) :
    Function.Surjective (row R rep f) := by
  have full : Function.Surjective (evaluate (rev H) f) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have r := slice_rank (rev H) f
    rw [dim_rev,d,df] at r
    rw [vdim]
    omega
  have all : Function.Surjective (((SquareGrowth.D R H).subtype).comp (row R rep f)) := by
    apply single_surjective
    intro j
    obtain ⟨x,hx⟩ := full (Pi.single j 1)
    refine ⟨input h x,?_⟩
    change (row R rep f (input h x)).val = _
    rw [at_input,hx]
    ext k
    simp [embed,Pi.single_apply,apply_ite (algebraMap F R)]
  intro z
  obtain ⟨x,hx⟩ := all z.val
  exact ⟨x,Subtype.ext hx⟩

private theorem second (rep : Formula H h a b)
    (f g : V) (df : finrank F (slice (rev H) f) = 5)
    (dg : finrank F (slice (slice (rev H) f) g) ≤ 2) :
    ∃ π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R),
      Function.Surjective ((π.comp (row R rep g)).domRestrict (row R rep f).ker) := by
  let J := slice (rev H) f
  let U := (evaluate J g).range
  have big : 3 ≤ finrank F U := by
    have t := slice_rank (slice (rev H) f) g
    unfold U J
    omega
  obtain ⟨q,y,hy⟩ := picks (R := U.subtype) U.injective_subtype big
  let π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R) :=
    LinearMap.pi fun i => (LinearMap.proj (q i)).comp (SquareGrowth.D R H).subtype
  refine ⟨π,?_⟩
  refine single_surjective (K := R) (J := Fin 3) (E := ↥(row R rep f).ker) ((π.comp (row R rep g)).domRestrict (row R rep f).ker) ?_
  intro j
  obtain ⟨x,hx⟩ := (y j).property
  let w : rev H := ⟨x.val,slice_le (rev H) f x.property⟩
  have wz : evaluate (rev H) f w = 0 := (mem_slice.mp x.property).2
  have wh : input h w ∈ (row R rep f).ker := by
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    rw [at_input,wz]
    ext i
    simp [embed]
  refine ⟨⟨_,wh⟩,?_⟩
  ext i
  change (row R rep g (input h w)).val (q i) = _
  rw [at_input]
  have id : (y j).val (q i) = _ := hy j i
  change algebraMap F R ((evaluate J g x) (q i)) = _
  rw [hx,id]
  simp [Pi.single_apply,apply_ite (algebraMap F R)]

theorem wide_ready (rep : Formula H h a b) (d : finrank F H = 9)
    (ht : height H = 3) (wh : width H = 4) :
    ∃ (p : Frame H) (π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R)),
      Function.Surjective ((row R rep p.f).prod (π.comp (row R rep p.g))) := by
  obtain ⟨f,g,df,dg⟩ := wide_pair d ht wh
  obtain ⟨p,pf,pg⟩ := complete_pair d ht f g df dg
  obtain ⟨π,sur⟩ := second rep f g df dg
  refine ⟨p,π,?_⟩
  rw [pf,pg]
  rintro ⟨x,y⟩
  obtain ⟨u,hu⟩ := first rep d f df x
  let B := π.comp (row R rep g)
  obtain ⟨v,hv⟩ := sur (y - B u)
  refine ⟨v.val + u,Prod.ext ?_ ?_⟩
  · change row R rep f (v.val + u) = x
    rw [map_add,LinearMap.mem_ker.mp v.property,zero_add,hu]
  change B (v.val + u) = y
  change B v.val = y - B u at hv
  rw [map_add,hv,sub_add_cancel]

end Audit43.Binary.Eight.Early.WideGrowth
end

-- WideHidden
/-! Visible row outputs, plus the cost of multiplying a hidden subspace. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Rect Rect.Formal

variable {I : Type} [Fintype I] {L : Submodule R (I → R)}

/-- A single coordinate cut costs one dimension on the hidden side and
at least one on the product side. Repeat until only one word remains. -/
theorem hidden_gain (C : Fin 4 → I → R) (N : Submodule R L)
    (li : ∀ x : L, x ≠ 0 → LinearIndependent R (fun i => C i * x.val))
    (Z : Submodule R (I → R))
    (all : ∀ x ∈ N, ∀ i, C i * x.val ∈ Z)
    (n : ℕ) (d : n+1 ≤ finrank R N) : n+4 ≤ finrank R Z := by
  induction n generalizing N Z with
  | zero =>
    have nb : N ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at d; omega
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
    have incl : Submodule.span R (Set.range (fun i => C i * x.val)) ≤ Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact all x hx i
    have low := Submodule.finrank_mono incl
    rw [finrank_span_eq_card (li x nx),Fintype.card_fin] at low
    exact low
  | succ n ih =>
    have nb : N ≠ ⊥ := by intro eq; rw [eq,finrank_bot] at d; omega
    obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nb
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ((li x nx).ne_zero 0)
    let p : (I → R) →ₗ[R] R := LinearMap.proj i
    let q := (p.comp L.subtype).domRestrict N
    have big : n+1 ≤ finrank R (q.ker.map N.subtype) := by
      rw [Submodule.finrank_map_subtype_eq]
      have a := LinearMap.finrank_range_add_finrank_ker (K:=R) (V:=↥N) (V₂:=R) q
      have b := q.range.finrank_le
      rw [finrank_self] at b
      omega
    have sub : (Z ⊓ p.ker : Submodule R (I → R)) < Z := by
      apply lt_of_le_not_ge inf_le_left
      intro incl
      exact hi (LinearMap.mem_ker.mp (incl (all x hx 0)).2)
    have low := ih (q.ker.map N.subtype) (Z ⊓ p.ker) (by
      rintro _ ⟨y,hy,rfl⟩ k
      refine ⟨all _ y.property k,LinearMap.mem_ker.mpr ?_⟩
      have z : y.val.val i = 0 := LinearMap.mem_ker.mp hy
      change C k i * y.val.val i = 0
      rw [z,mul_zero]) big
    have := Submodule.finrank_lt_finrank_of_lt sub
    omega

theorem output_count {T : Submodule R (Fin 4 → R)}
    (A B : L →ₗ[R] T) (π : T →ₗ[R] (Fin 3 → R))
    (C : Fin 4 → I → R) (Q : (I → R) →ₗ[R] Out16 R)
    (ev : ∀ y : L, ∀ k l, readRow R l (Q (C k * y.val)) =
      if l = k then (B y).val else 0)
    (li : ∀ x : L, x ≠ 0 → LinearIndependent R (fun i => C i * x.val))
    (d : finrank R L = 9) (sz : finrank R T = 4)
    (sur : Function.Surjective (A.prod (π.comp B)))
    (Z : Submodule R (I → R))
    (all : ∀ x : L, A x = 0 → ∀ i, C i * x.val ∈ Z) :
    17 ≤ finrank R Z := by
  have pos : 2 ≤ finrank R (A.prod (π.comp B)).ker := by
    have eq := (A.prod (π.comp B)).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_prod,sz,finrank_pi,
      Fintype.card_fin,d] at eq
    omega
  obtain ⟨U,hU⟩ := π.exists_extend
  let P : (I → R) →ₗ[R] (Fin 4 × Fin 3 → R) :=
    LinearMap.pi fun i => (LinearMap.proj i.2).comp
      (U.comp ((readRow R i.1).comp Q))
  have val (y : L) (k l : Fin 4) (j : Fin 3) :
      P (C k * y.val) (l,j) = if l = k then π (B y) j else 0 := by
    change U (readRow R l (Q (C k * y.val))) j = _
    have eq : U (B y).val = π (B y) := DFunLike.congr_fun hU (B y)
    rw [ev]
    split <;> simp [eq]
  have full : Function.Surjective (P.domRestrict Z) := by
    apply single_surjective
    rintro ⟨k,j⟩
    obtain ⟨y,hy⟩ := sur (0,Pi.single j 1)
    have e : π (B y) = Pi.single j 1 := congrArg Prod.snd hy
    refine ⟨⟨_,all y (congrArg Prod.fst hy) k⟩,?_⟩
    ext ⟨l,i⟩
    change P (C k * y.val) (l,i) = _
    rw [val,e]
    simp [Pi.single_apply,ite_and]
  have inc (x : L) (hx : x ∈ (A.prod (π.comp B)).ker) (k) :
      C k * x.val ∈ (Z ⊓ P.ker : Submodule R (I → R)) := by
    have x0 : A x = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hx)
    have x1 : π (B x) = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hx)
    refine ⟨all _ x0 k,LinearMap.mem_ker.mpr ?_⟩
    ext ⟨l,i⟩
    rw [val,x1]
    simp
  have low := hidden_gain C _ li _ inc 1 pos
  have count := room_for_output P Z full
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at count
  omega

end Audit43.Binary.Eight.Early.WideGrowth
end

noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

-- WideRead
/-! Reading the derivative at a regular parameter. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

omit [Fintype I] in
theorem diff_row (b : M →ₗ[F] (I → F)) (p : Frame H) (v s : R) (dv : diff v = 1)
    (k : Fin 4) (i : I) : diff (Y b p v (s^2) k i) = col R b p.g k i := by
  simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,SquareGrowth.col,embed,diff_add,diff_mul,dv,
    diff_bit,diff_sq,zero_mul,mul_zero,one_mul,add_zero,zero_add]

abbrev measured (rep : Formula H h a b) (p : Frame H) (v w : R) :=
  (SquareGrowth.D R H).subtype.comp
    ((row R rep p.g).comp (U rep p v w).ker.subtype)

theorem read_polar (rep : Formula H h a b) (p : Frame H) (v s : R)
    {u : I → R} (dv : diff v = 1) (cv : Cover (Y b p v (s^2)) u)
    (P : J →ₗ[R] (U rep p v (s^2)).ker) (l : I → R)
    (hp : ∀ y i, u i ≠ 0 → vec rep p v (s^2) (P y) i = l i * combine (Y b p v (s^2)) y i) :
    ∃ A : (I → R) →ₗ[R] Out16 R,
      ∀ i j k, readRow R k (A (l * (Y b p v (s^2) i * Y b p v (s^2) j))) =
        (if k = i then measured rep p v (s^2) (P (basis j)) else 0) +
        (if k = j then measured rep p v (s^2) (P (basis i)) else 0) := by
  let C := Y b p v (s^2)
  let B := col R b p.g
  have eq (j i) (z : u i ≠ 0) :
      vec rep p v (s^2) (P (basis j)) i = l i * C j i := by
    rw [hp _ _ z,generator]
  have inc (i j) : l * (C i * C j) ∈ (traceMap R a).ker := by
    rw [← cancel_common (u:=u) (v:=C i) (fun k z => cv k z i) (eq j)]
    exact blank rep p _ _ _ _
  refine ⟨logMap a l,fun i j k => ?_⟩
  have van (i : Fin 4) (m : I) (z : u m = 0) : B i m = 0 := by
    have f := congrArg diff (cv m z i)
    rw [diff_row b p v s dv,diff_zero] at f
    exact f
  have aux (i j) : B i * (l * C j) = col R b p.g i * (P (basis j)).val.val := by
    rw [mul_left_comm]
    exact (cancel_common (van i) (eq j)).symm
  rw [polar C B (diff_row b p v s dv) l i j (LinearMap.mem_ker.mp (inc i j)),map_add,
    aux,aux,read_col rep,read_col rep]
  rfl
end

-- WideDimensions
/-! Dimensions of the first kernel and its derivative kernel. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem dimensions {L : Type} [AddCommGroup L] [Module R L] [FiniteDimensional R L]
    {T : Submodule R J} (A B : L →ₗ[R] T) (π : T →ₗ[R] (Fin 3 → R))
    (d : finrank R L = 9) (sz : finrank R T = 4)
    (sur : Function.Surjective (A.prod (π.comp B))) :
    finrank R A.ker = 5 ∧ finrank R (T.subtype.comp (B.comp A.ker.subtype)).ker ≤ 2 := by
  have full : Function.Surjective A := by
    intro y
    obtain ⟨x,hx⟩ := sur (y,0)
    exact ⟨x,congrArg Prod.fst hx⟩
  have r := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top,sz,d] at r
  let P := π.comp (B.comp A.ker.subtype)
  have next : Function.Surjective P := by
    intro y
    obtain ⟨x,hx⟩ := sur (0,y)
    exact ⟨⟨x,LinearMap.mem_ker.mpr (congrArg Prod.fst hx)⟩,congrArg Prod.snd hx⟩
  have k := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr next,finrank_top,finrank_pi,Fintype.card_fin] at k
  have sub : (T.subtype.comp (B.comp A.ker.subtype)).ker ≤ P.ker := by
    intro x hx
    have e : B x.val = 0 := Subtype.ext (LinearMap.mem_ker.mp hx)
    change π (B x.val) = 0
    rw [e,map_zero]
  exact ⟨by omega,(Submodule.finrank_mono sub).trans (by omega)⟩

theorem width_dim (wh : width H = 4) : finrank R (SquareGrowth.D R H) = 4 := by
  rw [SquareGrowth.D,extend,extension_dim,out_dim,height,rev_rev,wh]
end

-- WideGain
/-! Even with one output column suppressed, the squared products cost seventeen. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

theorem wide_pure (rep : Formula H h a b) (p : Frame H) {v w : R} (ok : Bits v w)
    (d : finrank F H = 9) (wh : width H = 4)
    (π : SquareGrowth.D R H →ₗ[R] (Fin 3 → R))
    (sur : Function.Surjective ((U rep p v w).prod (π.comp (U rep p (v^2) (w^2)))))
    {u : I → R} {α β γ : R} (cv : Cover (Y b p v w) u)
    (pu : u = pivot (Y b p v w) α β γ) :
    17 ≤ finrank R (normalPure (SquareGrowth.start (X:=↥(U rep p v w).ker) u (vec rep p v w)) (Y b p v w) u) := by
  apply le_trans _ (Submodule.finrank_map_le (times u) _)
  apply output_count (U rep p v w) (U rep p (v^2) (w^2)) π (Y b p (v^2) (w^2))
    (proj16 a) (fun y k l => read_mix rep p _ _ y k l) (sees rep p ok.square)
    ((frame_size rep p).trans d) (width_dim wh) sur
  intro x hx k
  rw [← y_square]
  have chk := pure_mem (X:=↥(U rep p v w).ker) (vec rep p v w) cv pu ⟨x,LinearMap.mem_ker.mpr hx⟩ k
  exact chk
end

-- WideTwentySeven
/-! Nine dimensions in a three-by-four block of full width cost at least twenty-seven. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

set_option maxHeartbeats 400000 in
theorem wide_lower (rep : Formula H h a b) (d : finrank F H = 9)
    (ht : height H = 3) (wh : width H = 4) : 27 ≤ Fintype.card I := by
  obtain ⟨p,π,free⟩ := wide_ready rep d ht wh
  obtain ⟨v,s,dv,ok,sur,paid⟩ :=
    parameters (row R rep p.f) (row R rep p.g) (row R rep p.l) π free
  let C := Y b p v (s^2)
  obtain ⟨α,β,γ,cv⟩ := get_cover C
  let u := pivot C α β γ
  have pu : u = pivot C α β γ := rfl
  obtain ⟨sz,small⟩ := dimensions (U rep p v (s^2)) (row R rep p.g) π
    ((frame_size rep p).trans d) (width_dim wh) sur
  have li (x : (U rep p v (s^2)).ker) (nx : x ≠ 0) :
      LinearIndependent R (fun i => C i * vec rep p v (s^2) x) :=
    sees rep p ok x.val (fun q => nx (Subtype.ext q))
  have high := wide_pure rep p ok d wh π paid cv pu
  let N := (traceMap R a).ker
  have lim : finrank R N + 4 * width H ≤ Fintype.card I := room (K:=R) rep N (le_refl N)
  rw [wh] at lim
  have gain : 11 ≤ finrank R N := by
    apply force_eleven (X:=↥(U rep p v (s^2)).ker) (vec rep p v (s^2)) C cv pu
      (measured rep p v (s^2))
    · exact sz
    · exact small
    · exact li
    · exact high
    · exact blank rep p _ _
    exact read_polar rep p v s dv cv
  omega

theorem wide27 (H : Space) (d : finrank F H = 9) (w : width H = 4) (ht : height H = 3) :
    Cost H 27 := by
  intro I inst h a b rep
  exact wide_lower rep d ht w
end

end Audit43.Binary.Eight.Early.WideGrowth
end

-- WeakLevels
/-! The numerical support iteration with ruling bounds 4,8,12,21. -/
namespace Audit43.Binary.Eight.Early.Weak

/-- For the opposite block the short span is bounded by 4-w. -/
def Opposite (x : Level) (w p l : ℕ) : Prop :=
  p ≤ 4*(4-w) ∧ x.allows p l ∧
  (3 ≤ w → 3 ≤ p → 12 ≤ l) ∧ (3 ≤ w → 4 ≤ p → 21 ≤ l)

def Evolves (x y : Level) : Prop :=
  ∀ d w k p q m l, Rate d w k → Opposite x 2 p l → Opposite x w q l →
    m + l ≤ 42 → k + 32 ≤ m + (8 + p) + (4*w + q) → y.allows d m

def start : Level := ⟨12,14,18,20,24,26⟩
def one : Level := ⟨12,14,20,24,28,32⟩
def two : Level := ⟨12,18,21,25,28,32⟩
def three : Level := ⟨12,19,21,26,29,32⟩
def middle : Level := ⟨12,19,22,26,29,32⟩
def done : Level := ⟨12,19,23,26,29,32⟩

def ceiling (x : Level) (w l : ℕ) : ℕ :=
  if w = 2 then x.cap l else if w = 3 then
    (if 21 ≤ l then 4 else if 12 ≤ l then 3 else if 8 ≤ l then 2 else if 4 ≤ l then 1 else 0)
  else 0

theorem opposite_bound {x : Level} {w p l n : ℕ} (h : Opposite x w p l) (lo : 2 ≤ w)
    (le : l ≤ n) : p ≤ ceiling x w n := by
  obtain ⟨k,s,a,b⟩ := h
  unfold ceiling
  by_cases q : w = 2
  · rw [ite_eq_left q]; exact Level.cap_bound s le
  rw [ite_eq_right q]
  have due := s.2.1
  have two := s.2.2.1
  split_ifs <;> omega

def scan (x y : Level) : Bool :=
  (List.range 43).all fun m => (List.range 3).all fun i => (List.range 6).all fun j =>
    let w := 2+i
    let d := 3+j
    decide (d ≤ 2*w → minCost d w + 32 ≤ m + (8 + ceiling x 2 (42-m)) +
      (4*w + ceiling x w (42-m)) → y.allows d m)

theorem checked {x y : Level} (h : scan x y = true) : Evolves x y := by
  intro d w k p q m l r s t n pay
  have lo := r.1
  have hi := r.2.1
  have dd := r.2.2.1
  have up := r.2.2.2.1
  have cost := cost_bound r
  have p' := opposite_bound s (le_refl 2) (show l ≤ 42-m by omega)
  have q' := opposite_bound t lo (show l ≤ 42-m by omega)
  have hs := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h m
    (List.mem_range.mpr (by omega))) (w-2) (List.mem_range.mpr (by omega))) (d-3)
    (List.mem_range.mpr (by omega))
  dsimp only at hs
  rw [Nat.add_sub_of_le lo,Nat.add_sub_of_le dd] at hs
  exact of_decide_eq_true hs up (by omega)

theorem first_step : Evolves start one := checked (by decide +kernel)
theorem second_step : Evolves one two := checked (by decide +kernel)
theorem third_step : Evolves two three := checked (by decide +kernel)

theorem last_step : Evolves middle done := checked (by decide +kernel)

end Audit43.Binary.Eight.Early.Weak

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset

-- WeakIterate
section
variable {I : Type} {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {S : Finset I} {x y : Level}

def RulingStart (a : M →ₗ[F] (I → F)) : Prop :=
  ∀ v : V, v ≠ 0 →
    (Lower (a.comp (ruling v)) 3 12 ∧ Lower (a.comp (ruling v)) 4 21) ∧
    (Lower (a.comp (imageRuling v)) 3 12 ∧ Lower (a.comp (imageRuling v)) 4 21)

theorem RulingStart.flip (p : RulingStart a) : RulingStart (a.comp transpose4) := by
  intro v n
  rw [flip_row,flip_col]
  exact (p v n).symm

theorem RulingStart.thin (p : RulingStart a) (fit : Fits a H S) (sm : width H ≤ 1 ∨ height H ≤ 1) :
    finrank F H ≤ 4 ∧ (3 ≤ finrank F H → 12 ≤ S.card) ∧ (4 ≤ finrank F H → 21 ≤ S.card) := by
  have bound {a : M →ₗ[F] (I → F)} {H : Space} (r : RulingStart a)
      (f : Fits a H S) (w : width H ≤ 1) :
      finrank F H ≤ 4 ∧ (3 ≤ finrank F H → 12 ≤ S.card) ∧ (4 ≤ finrank F H → 21 ≤ S.card) := by
    have use (i : ℕ) (m : ℕ) (l : ∀ v : V, v ≠ 0 → Lower (a.comp (ruling v)) i m)
        (non : 0 < i) (d : i ≤ finrank F H) : m ≤ S.card := by
      obtain ⟨L,le,ld⟩ := take_dim H d
      obtain ⟨v,nv,Q,dq,inc⟩ := row_rep L ((width_mono le).trans w) (by omega)
      exact l v nv Q (dq.trans ld) S (fun z => f _ (le (inc z)))
    exact ⟨(rectangle H).trans (Nat.mul_le_mul w (area H).2),
      use 3 12 (fun v n => (r v n).1.1) (by decide),
      use 4 21 (fun v n => (r v n).1.2) (by decide)⟩
  rcases sm with h|h
  · exact bound p fit h
  have q := bound p.flip (fits_flip fit) h
  rwa [dim_rev] at q

theorem seed_step : Evolves seed start := checked (by decide +kernel)

theorem layer_opposite {w : ℕ} (lo : 2 ≤ w) (old : Layer x a) (r : RulingStart a)
    (fit : Fits a H S) (sm : height H + w ≤ 4 ∨ width H + w ≤ 4) :
    Opposite x w (finrank F H) S.card := by
  have cap : finrank F H ≤ 4 * (4-w) := by
    rcases sm with h|h
    · exact (rectangle _).trans (Nat.mul_le_mul (area _).1 (by omega))
    rw [mul_comm]
    exact (rectangle _).trans (Nat.mul_le_mul (by omega) (area _).2)
  have thin (m : 3 ≤ w) := r.thin fit (by omega)
  exact ⟨cap,old H S fit (by omega),fun m => (thin m).2.1,fun m => (thin m).2.2⟩

variable [Fintype I]

theorem iterate (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ra : RulingStart a) (rb : RulingStart b) (rc : RulingStart c)
    (step : Evolves x y) (sa : Layer x a) (sb : Layer x b) (sc : Layer x c)
    (three : y.three ≤ 12) (four : y.four ≤ 21) : Layer y a := by
  intro H T fit small
  have startA := sa _ _ fit small
  have thin (sm : width H ≤ 1 ∨ height H ≤ 1) : y.allows (finrank F H) T.card := by
    obtain ⟨bound,t,f⟩ := ra.thin fit sm
    obtain ⟨_,u,v,_⟩ := startA
    unfold Level.allows
    omega
  by_cases d : 3 ≤ finrank F H
  swap
  · obtain ⟨_,u,v,_⟩ := startA
    unfold Level.allows
    omega
  by_cases low : width H ≤ 1 ∨ height H ≤ 1
  · exact thin low
  obtain ⟨S,s,sub⟩ := trim fit
  have use : Fits a H S := fun x hx => on_actual s ⟨x,hx⟩
  obtain ⟨l,r⟩ := neighbour_caps e use
  have total : S.card + Sᶜ.card ≤ 42 := by
    rw [card_compl]
    have := card_le_univ S
    omega
  have up (v : y.allows (finrank F H) S.card) : y.allows (finrank F H) T.card := by
    have := card_le_card sub
    unfold Level.allows at *
    omega
  apply up
  rcases small with sm|sm
  · have w : width H = 2 := by omega
    obtain ⟨k,cost,rate⟩ := flipped_rate d w (by omega)
    have p := layer_opposite (w:=2) (by decide) sb rb (off_fit b S) (.inl (by omega))
    have q := layer_opposite (w:=height H) (by omega) sc rc (off_fit c S) (.inr (by omega))
    have := actual_cost e cost s
    exact step _ _ _ _ _ _ _ rate p q total (by omega)
  · have h : height H = 2 := by omega
    obtain ⟨k,cost,rate⟩ := block_rate d (by omega) h
    have p := layer_opposite (w:=2) (by decide) sc rc (off_fit c S) (.inr (by omega))
    have q := layer_opposite (w:=width H) (by omega) sb rb (off_fit b S) (.inl (by omega))
    have := actual_cost e cost s
    exact step _ _ _ _ _ _ _ rate p q total (by omega)
end

-- WeakComplement
/-! One full ruling and a five-space cannot occupy the same 21 positions.
The former forces seven dimensions on the complement, the latter makes
those dimensions a plane block. -/
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {T S : Finset I} {L H : Space}

theorem flip_layer (x : Level) (l : Layer x a) : Layer x (a.comp transpose4) := by
  intro G s f sm
  rw [← dim_rev]
  apply l
  · rintro _ ⟨y,hy,rfl⟩
    exact f _ hy
  rw [height,rev_rev]
  exact sm.symm

variable [Fintype I]

theorem full_off (e : Exact a b c) (f : Fits b H S)
    (thin : width H ≤ 1) (d : 4 ≤ finrank F H) :
    28 ≤ S.card + finrank F (away c S) := by
  obtain ⟨u,nu,P,p,le⟩ := row_rep H thin (by omega)
  let r := (b.comp (ruling u)).domRestrict P
  let T := univ.filter fun i => ∃ x : P, r x i ≠ 0
  have t : IsSupport r T := fun i => by simp [T]
  have sub : T ⊆ S := by
    intro i m
    obtain ⟨x,h⟩ := (t i).mp m
    exact of_not_not fun n => h (f _ (le x) i n)
  have h := ruling_neighbours e nu (P:=P) (by omega) t
  have := h.small_dim
  have := (h.shorten sub).2
  omega

theorem exclusive (e : Exact a b c) (l : Layer three a) (fb : Fits b L Sᶜ) (fc : Fits c H Sᶜ)
    (m : S.card ≤ 21) (n : Sᶜ.card ≤ 21) (p : 5 ≤ finrank F L) (t : width H ≤ 1) :
    finrank F H ≤ 3 := by
  by_contra! q
  have big := full_off e.cycle fc t q
  have cap := (rectangle L).trans (Nat.mul_le_mul_right _ (area L).1)
  have bound := behind e.cycle fb (inside_fit a S) (fun _ k => mem_compl.mp k)
  have ⟨_,_,_,_,_,_,_,s,_⟩ := l _ _ (inside_fit a S) (.inl (by omega))
  change 7 ≤ finrank F (away a Sᶜ) → 29 ≤ S.card at s
  omega

theorem exclusive_rev (e : Exact a b c) (l : Layer three a)
    (m : S.card ≤ 21) (n : Sᶜ.card ≤ 21) (p : 5 ≤ finrank F (away c S))
    (t : height (away b S) ≤ 1) : finrank F (away b S) ≤ 3 := by
  rw [← dim_rev]
  exact exclusive e.cycle.reverse (flip_layer _ l) (fits_flip (off_fit c _))
    (fits_flip (off_fit b _)) m n (by rw [dim_rev]; exact p) t

theorem improve (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (la : Layer three a) (lb : Layer three b) (lc : Layer three c) : Layer middle a := by
  intro G U f sm
  obtain ⟨cap,d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈⟩ := la _ _ f sm
  refine ⟨cap,d₁,d₂,d₃,d₄,?_,d₆,d₇,d₈⟩
  intro d
  change 22 ≤ U.card
  by_contra! h
  obtain ⟨S,s,sub⟩ := trim f
  have use : Fits a G S := fun x hx => on_actual s ⟨x,hx⟩
  have m := (card_le_card sub).trans (Nat.le_of_lt_succ h)
  have n' : Sᶜ.card ≤ 21 := by
    have t : 21 ≤ S.card := (la _ _ use sm).2.2.2.2.2.1 d
    rw [card_compl]; omega
  have lu := (area G).1
  have lv := (area G).2
  have d' (k t : ℕ) (a : width G ≤ k) (b : height G ≤ t) :=
    (rectangle G).trans (Nat.mul_le_mul a b)
  have : 2 ≤ width G := by by_contra! l; have := d' 1 4 (by omega) lv; omega
  have : 2 ≤ height G := by by_contra! l; have := d' 4 1 lu (by omega); omega
  obtain ⟨w,t⟩ := neighbour_caps e use
  have b₀ : finrank F (away b S) ≤ 5 := by
    have k : 6 ≤ finrank F (away b S) → 26 ≤ Sᶜ.card :=
      (lb _ _ (off_fit b S) (.inr (by omega))).2.2.2.2.2.2.1
    omega
  have c' : finrank F (away c S) ≤ 5 := by
    have k : 6 ≤ finrank F (away c S) → 26 ≤ Sᶜ.card :=
      (lc _ _ (off_fit c S) (.inl (by omega))).2.2.2.2.2.2.1
    omega
  rcases sm with sm|sm
  · obtain ⟨k,cost,r⟩ := flipped_rate (H:=G) (by omega) (by omega) (by omega)
    have := actual_cost e cost s
    have := (rectangle (away c S)).trans (Nat.mul_le_mul_left _ (area _).2)
    have := d' 2 2 sm
    have := exclusive e la (off_fit b S) (off_fit c S) m n'
    unfold Rate at r
    omega
  · obtain ⟨k,cost,r⟩ := block_rate (H:=G) (by omega) (by omega) (by omega)
    have := actual_cost e cost s
    have := (rectangle (away b S)).trans (Nat.mul_le_mul_right _ (area _).1)
    have := d' 2 2 (b:=sm)
    have := exclusive_rev e la m n'
    unfold Rate at r
    omega
end

-- WeakBlocks
section
variable {I : Type} {H : Space} {a b c : M →ₗ[F] (I → F)}
    {u : V} {P : Submodule F V} {S : Finset I} {x y : Level}

variable [Fintype I]

theorem advance (s : Simultaneous x a b c)
    (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (ra : RulingStart a) (rb : RulingStart b) (rc : RulingStart c)
    (step : Evolves x y) (three : y.three ≤ 12) (four : y.four ≤ 21) :
    Simultaneous y a b c :=
  ⟨iterate e n ra rb rc step s.1 s.2.1 s.2.2 three four,
   iterate e.cycle n rb rc ra step s.2.1 s.2.2 s.1 three four,
   iterate e.cycle.cycle n rc ra rb step s.2.2 s.1 s.2.1 three four⟩

def Full (a : M →ₗ[F] (I → F)) := ∀ v, v ≠ 0 →
  Lower (a.comp (ruling v)) 4 21 ∧ Lower (a.comp (imageRuling v)) 4 21

theorem weak_start (e : Exact a b c) (r : Full a) : RulingStart a := by
  intro v g
  obtain ⟨l,h⟩ := ruling_lower e.cycle.cycle g 3
  exact ⟨⟨l,(r _ g).1⟩,h,(r _ g).2⟩

/-- Rulings on at least 21 positions force the plane block support
bounds (4,8,12,19,23,26,29,32) without a square table. -/
theorem support_iteration (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (aa : Full a) (ab : Full b) (ac : Full c) : Simultaneous done a b c := by
  have ra := weak_start e aa
  have rb := weak_start e.cycle ab
  have rc := weak_start e.cycle.cycle ac
  have s : Simultaneous seed a b c :=
    ⟨layer_seed e,layer_seed e.cycle,layer_seed e.cycle.cycle⟩
  have t := advance s e n ra rb rc seed_step (by decide) (by decide)
  have u := advance t e n ra rb rc first_step (by decide) (by decide)
  have v := advance u e n ra rb rc second_step (by decide) (by decide)
  obtain ⟨p,q,r⟩ := advance v e n ra rb rc third_step (by decide) (by decide)
  have z : Simultaneous middle a b c :=
    ⟨improve e n p q r,improve e.cycle n q r p,improve e.cycle.cycle n r p q⟩
  exact advance z e n ra rb rc last_step (by decide) (by decide)
end

end Audit43.Binary.Eight.Early.Weak
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak
open Module Finset Boundary
open scoped Classical

-- WeakSplit
/-! At defect one all nonzero outside spaces are the same line. -/
section
variable {X I : Type} [AddCommGroup X] [Module F X] [Fintype I]
    {r : X →ₗ[F] (I → F)} {B J : Submodule F (I → F)}

abbrev confined (J : Submodule F (I → F)) (s : Finset I) :=
  J ⊓ (readAt sᶜ).ker

theorem confine_iff {s : Finset I} {x : I → F} :
    x ∈ confined J s ↔ x ∈ J ∧ onSet s x := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun i h => congrFun (LinearMap.mem_ker.mp b) ⟨i,mem_compl.mpr h⟩⟩
  rintro ⟨a,b⟩
  exact ⟨a,LinearMap.mem_ker.mpr <| funext fun i => b _ (mem_compl.mp i.property)⟩

theorem one_defect (act : Active r) (d : finrank F J ≤ finrank F (Binary.allowed r J) + 1) :
    finrank F (Binary.allowed r J) ≤ finrank F (pieces r J) + 1 := by
  obtain ⟨s,w,K,hw,gen,hk,rank⟩ := systematic act J
  let P (i : s) := outside r i.val (w i)
  have full (i : s) (n : P i ≠ ⊥) : P i = K := by
    have h : 0 < finrank F (P i) := Nat.pos_of_ne_zero (n ∘ Submodule.finrank_eq_zero.mp)
    exact Submodule.eq_of_le_of_finrank_le (hk i) (by omega)
  have pick : ∃ z, ∀ i, P i ≠ ⊥ → w i - z ∈ pieces r J := by
    by_cases m : ∃ i, P i ≠ ⊥
    · obtain ⟨j,u⟩ := m
      exact ⟨w j,fun i n => outside_eq act (hw i) (hw j) ((full i n).trans (full j u).symm)⟩
    exact ⟨0,fun i n => (m ⟨i,n⟩).elim⟩
  obtain ⟨z,hz⟩ := pick
  have le : Binary.allowed r J ≤ pieces r J ⊔ F ∙ z := by
    intro v hv
    rw [gen v hv]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    by_cases h : P i = ⊥
    · exact (le_sup_left : pieces r J ≤ pieces r J ⊔ F ∙ z) (outside_zero act (hw i) h)
    exact Submodule.mem_sup.mpr ⟨_,hz i h,z,Submodule.mem_span_singleton_self _,sub_add_cancel _ _⟩
  have := Submodule.finrank_mono le
  have := Submodule.finrank_sup_add_finrank_inf_eq (pieces r J) (F ∙ z)
  have p : finrank F (F ∙ z) ≤ 1 := by
    by_cases h : z = 0
    · rw [h,Submodule.span_zero_singleton,finrank_bot]; decide
    exact (finrank_span_singleton h).le
  omega

structure SmallLists (r : X →ₗ[F] (I → F)) (B J : Submodule F (I → F)) : Prop where
  active : Active r
  groups : ∀ i, (group r i).card ≤ 10
  n : Fintype.card I ≤ 26
  message : B ≤ Binary.allowed r J
  distance : Distance B
  beta : Fintype.card I ≤ finrank F B + 17
  big : 9 ≤ finrank F (Binary.allowed r J)
  cap : 16 + finrank F J ≤ Fintype.card I

theorem SmallLists.split (h : SmallLists r B J) : Binary.allowed r J = J ∧ J ≤ pieces r J := by
  have n := h.n
  have b := h.beta
  have a := h.big
  have k := h.cap
  obtain ⟨_,_,_,_,_,_,z⟩ := systematic h.active J
  have eq : finrank F J = finrank F (Binary.allowed r J) := by
    by_contra no
    have e := Submodule.eq_of_le_of_finrank_le h.message (by omega)
    have dis := h.distance
    rw [e] at dis
    have bound := sum_rates h.groups dis univ
    rw [card_univ] at bound
    have sub : pieces r J ≤ locals r J univ := by
      apply Submodule.span_le.mpr
      rintro x ⟨m,g⟩
      exact Submodule.subset_span ⟨m,fun i h => (h (mem_univ _)).elim,g⟩
    have := Submodule.finrank_mono sub
    have := one_defect (J:=J) h.active (by omega)
    omega
  have s := exact_split h.active eq
  have p : pieces r J ≤ J := Submodule.span_le.mpr fun _ u => u.1
  have same := Submodule.eq_of_le_of_finrank_le (s.trans p) eq.le
  rw [same] at s; exact ⟨same,s⟩

theorem SmallLists.sparse (h : SmallLists r B J) (s : Finset I) (m : s.card ≤ 10) :
    10 * finrank F (confined J s) ≤ 3 * s.card + 10 := by
  have i : B ≤ J := h.split.1 ▸ h.message
  let D := confined J s
  have v : B ⊔ D ≤ J := sup_le i inf_le_left
  have := Submodule.finrank_mono v
  have := Submodule.finrank_sup_add_finrank_inf_eq B D
  have u := rate (D:=B ⊓ D) m (fun x a => h.distance x a.1)
    (fun _ a => (confine_iff.mp a.2).2)
  have := h.cap
  have := h.beta
  change 10 * finrank F D ≤ _
  omega
end

-- WeakDisjoint
/-! If two independent relations need six positions, then the local
one-dimensional pieces of a split code need at least three on average. -/
section
variable {X I : Type} [AddCommGroup X] [Module F X] [Fintype I]
    {r : X →ₗ[F] (I → F)} {B J : Submodule F (I → F)}

theorem two_members {x y : I → F} (nx : x ≠ 0) (ny : y ≠ 0) (ne : x ≠ y)
    (mx : x ∈ J) (my : y ∈ J) : 2 ≤ finrank F J := by
  by_contra! q
  have eq : F ∙ x = J := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr mx) (by rw [finrank_span_singleton nx]; omega)
  rw [← eq,Submodule.mem_span_singleton] at my
  obtain ⟨a,rfl⟩ := my
  rcases (show a = 0 ∨ a = 1 by exact (show ∀ u : F, u = 0 ∨ u = 1 by decide) a) with rfl|rfl
  · exact ny (zero_smul _ _)
  exact ne (one_smul _ _).symm

theorem many_groups {W : Set (I → F)} (size : 9 ≤ W.toFinset.card)
    (n : Fintype.card I ≤ 26)
    (f : (I → F) → Finset I) (dis : W.PairwiseDisjoint f)
    (bound : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → 6 ≤ (f x ∪ f y).card) : False := by
  have count := card_le_univ (W.toFinset.biUnion f)
  rw [card_biUnion (by simpa using dis)] at count
  have lemma1 (q : Finset (I → F)) (d : ℕ) (l : ∀ x ∈ q, d ≤ (f x).card) :
      q.card * d ≤ ∑ x ∈ q, (f x).card := by
    simpa using (sum_le_sum l : ∑ _ ∈ q, d ≤ ∑ x ∈ q, (f x).card)
  by_cases h : ∀ x ∈ W.toFinset, 3 ≤ (f x).card
  · have := lemma1 _ _ h
    omega
  push Not at h
  obtain ⟨x,hx,p⟩ := h
  have d := lemma1 (W.toFinset.erase x) 4 (by
    intro y hy
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    have := (bound y (Set.mem_toFinset.mp my) x (Set.mem_toFinset.mp hx) ne).trans
      (card_union_le _ _)
    omega)
  rw [card_erase_of_mem hx] at d
  have := sum_erase_add _ (fun i => (f i).card) hx
  omega

def piecesWords (r : X →ₗ[F] (I → F)) (J : Submodule F (I → F)) : Set (I → F) :=
  {x | x ∈ J ∧ x ≠ 0 ∧ ∃ i, onSet (group r i) x}

def used (x : I → F) := univ.filter fun i => x i ≠ 0

theorem SmallLists.singleton (h : SmallLists r B J)
    (pair : ∀ s : Finset I, 2 ≤ finrank F (confined J s) → 6 ≤ s.card)
    (loc : ∀ i, let m := (group r i).card
                let k := finrank F (confined J (group r i))
                m ≤ k+4 ∧ (k+4 ≤ m → 8 ≤ m)) (i : I) : finrank F (confined J (group r i)) ≤ 1 := by
    have size := h.groups i
    obtain ⟨p,q⟩ := loc i
    have := h.sparse _ size
    have := pair (group r i)
    omega

theorem SmallLists.many (h : SmallLists r B J) : 9 ≤ (piecesWords r J).toFinset.card := by
  let W := piecesWords r J
  have sub : pieces r J ≤ Submodule.span F W := by
    apply Submodule.span_le.mpr
    rintro x ⟨a,i,b⟩
    by_cases z : x = 0
    · exact z.symm ▸ Submodule.zero_mem _
    exact Submodule.subset_span ⟨a,z,i,fun j n =>
      b j (fun e => n (mem_filter.mpr ⟨mem_univ _,e⟩))⟩
  have size := (h.big.trans (Submodule.finrank_mono
    (by rw [h.split.1]; exact h.split.2.trans sub : Binary.allowed r J ≤ Submodule.span F W))).trans
      (finrank_span_le_card W)
  exact size

theorem same (x : I → F) (hx : x ∈ piecesWords r J) (j : I) (hj : j ∈ used x) : x ∈ confined J (group r j) := by
    obtain ⟨a,_,i,g⟩ := hx
    have ij : Same r i j := (mem_filter.mp (of_not_not fun n => (mem_filter.mp hj).2 (g j n))).2
    refine confine_iff.mpr ⟨a,fun t nt => g t ?_⟩
    intro m
    exact nt (mem_filter.mpr ⟨mem_univ _,fun u => (ij u).symm.trans ((mem_filter.mp m).2 u)⟩)

theorem different (at_most_one : ∀ i, finrank F (confined J (group r i)) ≤ 1) :
    (piecesWords r J).PairwiseDisjoint used := by
    intro x hx y hy ne
    exact disjoint_left.mpr fun j p q => absurd
      (two_members hx.2.1 hy.2.1 ne (same x hx j p) (same y hy j q))
      (not_le.mpr (Nat.lt_succ_of_le (at_most_one j)))

theorem SmallLists.impossible (h : SmallLists r B J)
    (pair : ∀ s : Finset I, 2 ≤ finrank F (confined J s) → 6 ≤ s.card)
    (loc : ∀ i, let m := (group r i).card
                let k := finrank F (confined J (group r i))
                m ≤ k+4 ∧ (k+4 ≤ m → 8 ≤ m)) : False := by
  apply many_groups h.many h.n used (different (h.singleton pair loc))
  intro x hx y hy ne
  apply pair
  exact two_members hx.2.1 hy.2.1 ne
    (confine_iff.mpr ⟨hx.1,fun i m => of_not_not fun n => m
      (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,n⟩)))⟩)
    (confine_iff.mpr ⟨hy.1,fun i m => of_not_not fun n => m
      (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,n⟩)))⟩)
end

end Audit43.Binary.Eight.Early.Weak
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Boundary

-- WeakGuard
section
variable {I : Type} {a b c : M →ₗ[F] (I → F)} {T : Finset I}
    {J : Submodule F (T → F)}

theorem matrix_dim : finrank F M = 16 := by simp [M,Mat,finrank_pi_fintype]

def guards (c : M →ₗ[F] (I → F)) (T : Finset I) : (T → F) →ₗ[F] D M where
  toFun x :=
    { toFun := fun z => ∑ i : T, x i * c z i
      map_add' := by intros; simp [mul_add,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_left_comm] }
  map_add' := by intros; ext; simp [add_mul,sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum,mul_assoc]

abbrev relations (c : M →ₗ[F] (I → F)) (T : Finset I) := (guards c T).ker

theorem relations_low (c : M →ₗ[F] (I → F)) (T : Finset I) :
    T.card ≤ 16 + finrank F (relations c T) := by
  have h := (guards c T).finrank_range_add_finrank_ker
  have m : finrank F (guards c T).range ≤ 16 := by
    apply (guards c T).range.finrank_le.trans
    exact ((Subspace.dual_finrank_eq (K:=F) (V:=M)).trans matrix_dim).le
  rw [finrank_pi,Fintype.card_coe] at h
  unfold relations
  omega

theorem guards_bound {Q : Type} [Fintype Q] (Y : M →ₗ[F] (Q → F))
    {X : Type} [AddCommGroup X] [Module F X] (p : X →ₗ[F] (Q → F))
    (o : ∀ x z, ∑ i, p x i * Y z i = 0) :
    finrank F p.range + finrank F Y.range ≤ Fintype.card Q := by
  let w : F →ₗ[F] (Q → F) := LinearMap.pi fun _ => LinearMap.id
  apply rank_pair w _ _ (fun i => ⟨1,one_ne_zero⟩)
  intro u x z
  change (∑ i, u * p x i * Y z i) = 0
  simp_rw [mul_assoc,← mul_sum,o,mul_zero]

theorem relations_high (full : finrank F (away c T) = 0) :
    16 + finrank F (relations c T) ≤ T.card := by
  have h := guards_bound ((readAt T).comp c) (relations c T).subtype (fun x z =>
    congrArg (fun f : D M => f z) (LinearMap.mem_ker.mp x.property))
  rw [Submodule.range_subtype,Fintype.card_coe] at h
  have d := ((readAt T).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at d
  unfold away at full
  omega

theorem group_rank (c : M →ₗ[F] (I → F)) (s : Finset T) :
    finrank F (confined (relations c T) s) +
      finrank F ((readAt (s.image Subtype.val)).comp c).range ≤ s.card := by
  let X := confined (relations c T) s
  let p := (readAt s).comp X.subtype
  let Y := (readAt s).comp ((readAt T).comp c)
  have o (x : X) (z : M) : ∑ i, p x i * Y z i = 0 := by
    let f (i : T) := x.val i * c z i
    change (∑ i : s, f i) = 0
    rw [← sum_subtype s (fun i => Iff.rfl),sum_subset (subset_univ s)]
    · exact congrArg (fun g : D M => g z) (LinearMap.mem_ker.mp x.property.1)
    intro i _ ni
    exact mul_eq_zero_of_left ((confine_iff.mp x.property).2 i ni) _
  have inj : Function.Injective p := by
    intro x y g
    apply Subtype.ext
    ext i
    by_cases m : i ∈ s
    · exact congrFun g ⟨i,m⟩
    exact ((confine_iff.mp x.property).2 i m).trans ((confine_iff.mp y.property).2 i m).symm
  have d := guards_bound Y p o
  rw [LinearMap.finrank_range_of_inj inj,Fintype.card_coe] at d
  have er : Y.ker ≤ ((readAt (s.image Subtype.val)).comp c).ker := by
    intro z hz
    apply LinearMap.mem_ker.mpr
    funext i
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,m,rfl⟩ := mem_image.mp hi
    exact congrFun (LinearMap.mem_ker.mp hz) ⟨j,m⟩
  have := Submodule.finrank_mono er
  have := Y.finrank_range_add_finrank_ker
  have := ((readAt (s.image Subtype.val)).comp c).finrank_range_add_finrank_ker
  change finrank F X + _ ≤ _
  omega

theorem split_group {X : Type} [AddCommGroup X] [Module F X] {r : X →ₗ[F] (T → F)}
    (h : J ≤ pieces r J) (i : T) :
    finrank F J ≤ finrank F (confined J (group r i)) + finrank F (confined J (group r i)ᶜ) := by
  have s : pieces r J ≤ confined J (group r i) ⊔ confined J (group r i)ᶜ := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,j,z⟩
    by_cases u : Same r i j
    · refine (le_sup_left : confined J (group r i) ≤ _)
        (confine_iff.mpr ⟨m,fun k nk => z k ?_⟩)
      exact fun t => nk (mem_filter.mpr ⟨mem_univ _,fun v => (u v).trans (t v)⟩)
    refine (le_sup_right : confined J (group r i)ᶜ ≤ _)
      (confine_iff.mpr ⟨m,fun k nk => z k ?_⟩)
    have ik : Same r i k := (mem_filter.mp (not_not.mp (mt mem_compl.mpr nk))).2
    exact fun t => u (fun v => (ik v).trans (t v).symm)
  have := Submodule.finrank_mono (h.trans s)
  have := Submodule.finrank_sup_add_finrank_inf_eq (confined J (group r i))
    (confined J (group r i)ᶜ)
  omega
end

-- WeakFrame
/-! At sixteen positions the full small neighbour misses at most one
of the other positions. A second missed position would force a plane
block of dimension six on at most twenty-four. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

structure Frame (a b c : M →ₗ[F] (I → F)) (u : V) (P : Submodule F V) (S T : Finset I) : Prop where
  exact : Exact a b c
  n : Fintype.card I ≤ 42
  nonzero : u ≠ 0
  dim : finrank F P = 3
  supp : IsSupport ((b.comp (ruling u)).domRestrict P) S
  size : S.card = 16
  full : finrank F (away a S) = 4
  actual : IsSupport (a.domRestrict (away a S)) T
  threes : ∀ v, v ≠ 0 → Lower (a.comp (ruling v)) 3 16
  plane : Layer done c

namespace Frame

theorem along (f : Frame a b c u P S T) : Along a c u P S :=
  ruling_neighbours f.exact f.nonzero (show 0 < finrank F P by rw [f.dim]; decide) f.supp

theorem width_small (f : Frame a b c u P S T) : width (away a S) ≤ 1 := by
  have := f.along.small_width
  have := f.dim
  omega

theorem subset (f : Frame a b c u P S T) : S ⊆ Tᶜ :=
  (f.along.actual f.actual).1

theorem short (f : Frame a b c u P S T) : T.card ≤ 26 := by
  have := card_le_card f.subset
  rw [card_compl,f.size] at this
  have := f.n
  omega

theorem fits (f : Frame a b c u P S T) : Fits a (away a S) T :=
  fun x hx => on_actual f.actual ⟨x,hx⟩

theorem large (f : Frame a b c u P S T) : 8 ≤ finrank F (away c S) := by
  have := f.along.budget
  rw [f.size,f.full] at this
  omega

theorem remains (f : Frame a b c u P S T) {K : Finset I} (m : S ⊆ K) (l : K.card ≤ 18) :
    3 ≤ height (away c K) := by
  by_contra! h
  have := grow_off c m
  have := f.large
  have := f.size
  have := f.n
  obtain ⟨_,_,_,_,_,_,_,b,d⟩ :=
    f.plane _ _ (off_fit c K) (.inr (Nat.le_of_lt_succ h))
  change 7 ≤ finrank F (away c K) → 29 ≤ Kᶜ.card at b
  change 8 ≤ finrank F (away c K) → 32 ≤ Kᶜ.card at d
  have w : 6 ≤ finrank F (away c K) → 26 ≤ Kᶜ.card :=
    (f.plane _ _ (off_fit c K) (.inr (Nat.le_of_lt_succ h))).2.2.2.2.2.2.1
  rw [card_compl] at b d w
  omega

theorem off (f : Frame a b c u P S T) : Tᶜ.card ≤ 17 := by
  by_contra! h
  obtain ⟨K,m,k,l⟩ := exists_subsuperset_card_eq f.subset (by rw [f.size]; decide) h
  have lo := full_off f.exact.cycle.cycle f.fits f.width_small f.full.ge
  have st : T ⊆ Kᶜ := by
    intro i hi
    exact mem_compl.mpr fun r => mem_compl.mp (k r) hi
  have := grow_off b st
  have := f.n
  have := behind f.exact.cycle (off_fit b Kᶜ) f.fits (fun _ hk ht => mem_compl.mp hk (st ht))
  have w := behind f.exact.cycle.cycle (off_fit c K) (inside_fit b K)
    (fun _ hk => mem_compl.mp hk)
  have := f.remains m l.le
  have := (rectangle (away b Kᶜ)).trans
    (Nat.mul_le_mul_right _ (show width (away b Kᶜ) ≤ 1 by omega))
  have a := (rectangle (away a S)).trans (Nat.mul_le_mul_left _ (area _).2)
  have := f.full
  have := card_compl K
  omega

theorem unguarded (f : Frame a b c u P S T) : finrank F (away c T) = 0 := by
  have := behind f.exact f.fits (off_fit c T) (fun _ ht m => mem_compl.mp m ht)
  have := (rectangle (away a S)).trans (Nat.mul_le_mul_right _ f.width_small)
  have := f.full
  have := (rectangle (away c T)).trans (Nat.mul_le_mul (show width (away c T) ≤ 0 by omega)
    (area _).2)
  omega

end Frame
end

-- WeakGroups
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}
abbrev labels (a : M →ₗ[F] (I → F)) (S T : Finset I) := project a (away a S) T

abbrev rest (a : M →ₗ[F] (I → F)) (S : Finset I) {T : Finset I} (i : T) :=
  (group (labels a S T) i)ᶜ.image Subtype.val

omit [Fintype I] in
theorem rest_size (a : M →ₗ[F] (I → F)) (S : Finset I) (i : T) :
    (rest a S i).card + (group (labels a S T) i).card = T.card := by
  have := card_le_univ (group (labels a S T) i)
  rw [Fintype.card_coe] at this
  rw [rest,card_image_of_injective _ Subtype.val_injective,card_compl,Fintype.card_coe]
  omega

namespace Frame
theorem active (f : Frame a b c u P S T) : Active (labels a S T) :=
  fun i => (f.actual i).mp i.property

theorem cut (f : Frame a b c u P S T) (i : T) :
    finrank F (part a (rest a S i)) = 3 ∧ width (part a (rest a S i)) ≤ 1 := by
  have sub : part a (rest a S i) ≤ away a S := by
    apply off_le
    intro j m
    apply mem_compl.mpr
    intro e
    obtain ⟨v,_,rfl⟩ := mem_image.mp e
    exact mem_compl.mp (f.subset m) v.property
  have lt : part a (rest a S i) < away a S := by
    refine lt_of_le_of_ne sub ?_
    obtain ⟨x,hx⟩ := f.active i
    intro eq
    apply hx
    apply inside_fit a (rest a S i) _ (show x.val ∈ part a (rest a S i) by rw [eq]; exact x.property)
    intro m
    obtain ⟨j,hj,e⟩ := mem_image.mp m
    rw [show j = i from Subtype.ext e] at hj
    exact mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,fun _ => rfl⟩)
  let l := (LinearMap.proj i).comp (labels a S T)
  have lo : l.ker.map (away a S).subtype ≤ part a (rest a S i) := by
    apply in_short
    rintro _ ⟨y,hy,rfl⟩ j n
    by_cases m : j ∈ T
    · let k : T := ⟨j,m⟩
      have same : Same (labels a S T) i k := by
        by_contra no
        exact n (mem_image.mpr ⟨k,mem_compl.mpr fun q => no (mem_filter.mp q).2,rfl⟩)
      exact (same y).symm.trans (LinearMap.mem_ker.mp hy)
    exact f.fits y.val y.property j m
  refine ⟨?_,(width_mono sub).trans f.width_small⟩
  have bd := Submodule.finrank_mono lo
  rw [Submodule.finrank_map_subtype_eq] at bd
  have := Submodule.finrank_lt_finrank_of_lt lt
  have q := f.full
  have d : finrank F l.range + finrank F l.ker = 4 := l.finrank_range_add_finrank_ker.trans q
  have r : finrank F l.range ≤ 1 := l.range.finrank_le.trans_eq (Module.finrank_self _)
  have start : 3 ≤ finrank F l.ker := by omega
  have := start.trans bd
  omega

theorem groups (f : Frame a b c u P S T) (i : T) : (group (labels a S T) i).card ≤ 10 := by
  obtain ⟨d,w⟩ := f.cut i
  obtain ⟨v,g,L,e,m⟩ := row_rep _ w (by omega)
  have := f.threes v g L (e.trans d) (rest a S i) (fun x => inside_fit _ _ _ (m x))
  have := f.short
  have := rest_size a S i
  omega

theorem ceiling (f : Frame a b c u P S T) (i : T) :
    finrank F (away c (rest a S i)) ≤ 4 ∧
    (4 ≤ finrank F (away c (rest a S i)) → 8 ≤ (group (labels a S T) i).card) := by
  obtain ⟨d,w⟩ := f.cut i
  have h := (rectangle _).trans (Nat.mul_le_mul_right _ w)
  have q := behind f.exact (inside_fit a (rest a S i)) (off_fit c (rest a S i))
    (fun _ k l => mem_compl.mp l k)
  have thin : width (away c (rest a S i)) ≤ 1 := by
    unfold part at d h; omega
  refine ⟨(rectangle _).trans (Nat.mul_le_mul thin (area _).2),?_⟩
  intro high
  have r := full_off f.exact.cycle (off_fit c (rest a S i)) thin high
  rw [← part,card_compl,d] at r
  have p := f.off
  rw [card_compl] at p
  have := rest_size a S i
  omega

theorem local_limit (f : Frame a b c u P S T) (h : relations c T ≤ pieces (labels a S T) (relations c T))
    (i : T) :
    let m := (group (labels a S T) i).card
    let k := finrank F (confined (relations c T) (group (labels a S T) i))
    m ≤ k+4 ∧ (k+4 ≤ m → 8 ≤ m) := by
  have q := split_group h i
  have p := relations_low c T
  have g := group_rank c (group (labels a S T) i)ᶜ
  rw [card_compl,Fintype.card_coe] at g
  have := rest_size a S i
  have d := ((readAt (rest a S i)).comp c).finrank_range_add_finrank_ker
  rw [matrix_dim] at d
  obtain ⟨x,y⟩ := f.ceiling i
  unfold rest at d
  unfold away rest at x y
  have a : (group (labels a S T) i).card ≤ finrank F (confined (relations c T) (group (labels a S T) i))+4 := by omega
  exact ⟨a,fun u => y (by omega)⟩

end Frame
end

-- WeakWords
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

abbrev selected (b : M →ₗ[F] (I → F)) (P : Submodule F V) (S T : Finset I) :=
  intoP P ⊓ away b (Tᶜ \ S)

abbrev words (b : M →ₗ[F] (I → F)) (P : Submodule F V) (S T : Finset I) :=
  (project b (selected b P S T) T).range

namespace Frame

theorem all_allowed (f : Frame a b c u P S T) :
    (project b (intoP P) T).range ≤ Binary.allowed (labels a S T) (relations c T) := by
  rintro _ ⟨x,rfl⟩ y
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext; intro z
  have vanish : trABC y.val x.val z = 0 := by
    obtain ⟨v,hv⟩ := x.property
    let w (j : Fin 4) : orth (away a S) := ⟨(v j).val,f.along.orthogonal (v j).property⟩
    have eq : pack (away a S) w = x.val := hv
    rw [trace_cycle,← eq]
    exact Costing.vanish _ y w z
  let r (i : I) := a y.val i * b x.val i * c z i
  change (∑ i : T, r i) = 0
  rw [← sum_subtype T (fun _ => Iff.rfl),sum_subset (subset_univ T)]
  · exact (f.exact _ _ _).symm.trans vanish
  intro i _ m
  simp [r,f.fits y.val y.property i m]

theorem some_allowed (f : Frame a b c u P S T) :
    words b P S T ≤ Binary.allowed (labels a S T) (relations c T) := by
  rintro _ ⟨x,rfl⟩
  exact f.all_allowed ⟨⟨x.val,x.property.1⟩,rfl⟩

theorem restricted (f : Frame a b c u P S T) :
    finrank F ↥(intoP P ⊓ away b T) = 3 := by
  have k := kept_of_subset f.supp f.subset
  have h := f.remains f.subset (f.off.trans (by decide))
  have z := zero_messages_of f.exact f.nonzero k h
  rw [part,compl_compl] at z
  rw [z,LinearMap.finrank_range_of_inj (ruling_inj f.nonzero P),f.dim]

theorem nine (f : Frame a b c u P S T) :
    9 ≤ finrank F (Binary.allowed (labels a S T) (relations c T)) := by
  apply le_trans _ (Submodule.finrank_mono f.all_allowed)
  have d := project_balance b (intoP P) T
  rw [f.restricted,intoP_dim,f.dim] at d
  omega

theorem many (f : Frame a b c u P S T) :
    Fintype.card T ≤ finrank F (words b P S T) + 17 := by
  have z := project_balance b (intoP P) (Tᶜ \ S)
  have h : finrank F (project b (intoP P) (Tᶜ \ S)).range ≤ Tᶜ.card - S.card := by
    apply Submodule.finrank_le _ |>.trans
    rw [finrank_pi,Fintype.card_coe,card_sdiff_of_subset f.subset]
  rw [intoP_dim,f.dim] at z
  have k : selected b P S T ⊓ away b T ≤ intoP P ⊓ away b T :=
    inf_le_inf inf_le_left le_rfl
  have p := (Submodule.finrank_mono k).trans_eq f.restricted
  have d := project_balance b (selected b P S T) T
  have q := card_le_card f.subset
  have := f.n
  rw [f.size,card_compl] at q h
  rw [Fintype.card_coe]
  unfold words selected at *
  omega

end Frame
end

-- WeakDistance
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

namespace Frame

theorem dual_word (f : Frame a b c u P S T) {x : T → F} (hx : x ∈ words b P S T)
    (nx : x ≠ 0) (s : Finset T) (m : onSet s x) :
    1 ≤ finrank F (confined (relations c T) s) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
  obtain ⟨w,hw⟩ := f.active i
  let y := labels a S T w * x
  have live : y ∈ confined (relations c T) s := by
    apply confine_iff.mpr
    exact ⟨f.some_allowed hx w,fun j n => mul_eq_zero_of_right _ (m j n)⟩
  have nonzero : y ≠ 0 := fun eq => mul_ne_zero hw (show x i ≠ 0 from hi) (congrFun eq i)
  exact Nat.pos_of_ne_zero fun z => nonzero (show y ∈ (⊥ : Submodule F (T → F)) by
    rwa [Submodule.finrank_eq_zero.mp z] at live)

theorem zero_group (f : Frame a b c u P S T) {x : T → F} (hx : x ∈ words b P S T)
    (nx : x ≠ 0) (s : Finset T) (m : onSet s x) :
    height (away c (S ∪ s.image Subtype.val)) ≤ 2 := by
  obtain ⟨w,rfl⟩ := hx
  let D := univ.filter fun i => i ∉ S ∧ b w.val i ≠ 0
  have h : Joint b P S D := Joint.single w.property.1 (by simp [D])
  have sub : D ⊆ s.image Subtype.val := by
    intro i mi
    obtain ⟨n,p⟩ := (mem_filter.mp mi).2
    by_cases t : i ∈ T
    · exact mem_image.mpr ⟨⟨i,t⟩,of_not_not fun z => p (m ⟨i,t⟩ z),rfl⟩
    exact (p (congrFun (LinearMap.mem_ker.mp w.property.2)
      ⟨i,mem_sdiff.mpr ⟨mem_compl.mpr t,n⟩⟩)).elim
  have live : D.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nx
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,fun v => mem_compl.mp (f.subset v) i.property,hi⟩⟩
  exact (height_mono (off_le c (union_subset_union (Subset.refl S) sub))).trans
    (h.height_drop f.exact f.nonzero f.supp live)

theorem surviving (f : Frame a b c u P S T) {x : T → F} (hx : x ∈ words b P S T)
    (nx : x ≠ 0) (s : Finset T) (m : onSet s x) :
    5 ≤ s.card ∧ (2 ≤ finrank F (confined (relations c T) s) → 6 ≤ s.card) := by
  let D := s.image Subtype.val
  have dis : Disjoint S D := by
    apply disjoint_left.mpr
    intro i p q
    obtain ⟨j,_,rfl⟩ := mem_image.mp q
    exact mem_compl.mp (f.subset p) j.property
  have len : (S ∪ D)ᶜ.card ≤ 26 - s.card := by
    rw [card_compl,card_union_of_disjoint dis,f.size]
    rw [show D.card = s.card from card_image_of_injective _ Subtype.val_injective]
    have := f.n
    omega
  have := f.large
  have g : finrank F (confined (relations c T) s) +
      finrank F ((readAt D).comp c).range ≤ s.card := group_rank c s
  have := loss_le c S D
  have := loss_eq c S D
  have := f.dual_word hx nx s m
  have u := f.plane _ _ (off_fit c (S ∪ D)) (.inr (f.zero_group hx nx s m))
  obtain ⟨_,_,_,_,_,q,r,_⟩ := u
  change 5 ≤ finrank F (away c (S ∪ D)) → 23 ≤ (S ∪ D)ᶜ.card at q
  change 6 ≤ finrank F (away c (S ∪ D)) → 26 ≤ (S ∪ D)ᶜ.card at r
  have nn : s.Nonempty := by
    obtain ⟨i,h⟩ := Function.ne_iff.mp nx
    exact ⟨i,of_not_not fun n => h (m i n)⟩
  have := card_pos.mpr nn
  omega

theorem lists (f : Frame a b c u P S T) :
    SmallLists (labels a S T) (words b P S T) (relations c T) := by
  refine ⟨f.active,f.groups,by rw [Fintype.card_coe]; exact f.short,f.some_allowed,
    fun _ hx nx s m => (f.surviving hx nx s m).1,f.many,f.nine,?_⟩
  rw [Fintype.card_coe]
  exact relations_high f.unguarded

end Frame
end

-- WeakSixteen
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)} {S T : Finset I}
    {P : Submodule F V} {u : V}

theorem SmallLists.pair {X : Type} [AddCommGroup X] [Module F X]
    {r : X →ₗ[F] (I → F)} {B J : Submodule F (I → F)}
    (h : SmallLists r B J) (s : Finset I) (d : 2 ≤ finrank F (confined J s)) :
    ∃ x ∈ B, x ≠ 0 ∧ onSet s x := by
  have inc := h.message
  rw [h.split.1] at inc
  have le : B ⊔ confined J s ≤ J := sup_le inc inf_le_left
  have := Submodule.finrank_mono le
  have := Submodule.finrank_sup_add_finrank_inf_eq B (confined J s)
  have := h.cap
  have := h.beta
  have nz : B ⊓ confined J s ≠ ⊥ := by
    intro e
    have r : finrank F ↥(B ⊓ confined J s) = 0 := Submodule.finrank_eq_zero.mpr e
    omega
  obtain ⟨x,m,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  exact ⟨x,m.1,n,(confine_iff.mp m.2).2⟩

theorem Frame.impossible (f : Frame a b c u P S T) : False := by
  apply f.lists.impossible _ (f.local_limit f.lists.split.2)
  intro s d
  obtain ⟨x,m,n,l⟩ := f.lists.pair s d
  exact (f.surviving m n s l).2 d

/-- A triple with full small neighbour cannot have support sixteen. -/
theorem no_sixteen (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) (dp : finrank F P = 3)
    (s : IsSupport ((b.comp (ruling u)).domRestrict P) S) (size : S.card = 16)
    (g : finrank F (away a S) = 4)
    (threes : ∀ v, v ≠ 0 → Lower (a.comp (ruling v)) 3 16)
    (plane : Layer done c) : False := by
  let T := univ.filter fun i => ∃ x : away a S, a x.val i ≠ 0
  have t : IsSupport (a.domRestrict (away a S)) T := fun i => by simp [T]
  exact (Frame.mk e n hu dp s size g t threes plane).impossible
end

end Audit43.Binary.Eight.Early.Weak
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset

-- WeakRaise
/-! Iterating width-preserving deletion. -/
section
theorem raise_cost (w d t : ℕ) (gt : w < d) (infeasible : 2*w < d)
    (base : ∀ H : Space, finrank F H = d → width H = w → height H = 3 → Cost H (t+d))
    (H : Space) (big : d ≤ finrank F H) (u : width H = w) (v : height H ≤ 3) :
    Cost H (t+finrank F H) := by
  intro J inst r f g rep
  suffices aux : ∀ n, ∀ (L : Space) (I : Type) (_ : Fintype I) (s : L →ₗ[F] (I → F))
      (a b : M →ₗ[F] (I → F)), Formula L s a b → d ≤ finrank F L →
      width L = w → height L ≤ 3 → Fintype.card I = n → t + finrank F L ≤ n from
    aux _ H J inst r f g rep big u v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L I inst s a b h l wu hu eq
    by_cases low : finrank F L = d
    · have hi : height L = 3 := by
        by_contra ne
        have lim := (rectangle L).trans (Nat.mul_le_mul wu.le (show height L ≤ 2 by omega))
        omega
      have := base L low wu hi I s a b h
      omega
    obtain ⟨i,m⟩ := can_kill h (by omega)
    let p := (LinearMap.proj i).comp s
    let K := p.ker.map L.subtype
    have sub : K ≤ L := L.map_subtype_le p.ker
    change width K = width L at m
    have dk : finrank F L ≤ finrank F K + 1 := by
      unfold K
      rw [Submodule.finrank_map_subtype_eq]
      exact scalar_cut p
    let U := univ.filter fun j => ∃ z : K, s (Submodule.inclusion sub z) j ≠ 0
    have t' : IsSupport (s.comp (Submodule.inclusion sub)) U := fun j => by simp [U]
    have miss : i ∉ U := by
      intro bad
      obtain ⟨⟨_,x,hx,rfl⟩,ne⟩ := (t' i).mp bad
      exact ne (LinearMap.mem_ker.mp hx)
    have := card_lt_univ_of_notMem miss
    have sq : Formula K (s.comp (Submodule.inclusion sub)) a b :=
      fun z => h (Submodule.inclusion sub z)
    have next := ih U.card (by omega) K U inferInstance _ _ _ (short_identity sq t')
      (by omega) (m.trans wu) ((height_mono sub).trans hu) (Fintype.card_coe _)
    omega

def Square22 : Prop :=
  ∀ H : Space, 7 ≤ finrank F H → width H = 3 → height H = 3 → Cost H 22

def Wide27 : Prop :=
  ∀ H : Space, finrank F H = 9 → width H = 4 → height H = 3 → Cost H 27

theorem all_wide (wide : Wide27) (H : Space) (d : 9 ≤ finrank F H) (w : width H = 4)
    (h : height H ≤ 3) : Cost H (18+finrank F H) :=
  raise_cost 4 9 18 (by decide) (by decide) wide H d w h

theorem all_square (sq22 : Square22) (H : Space) (d : 7 ≤ finrank F H) (w : width H = 3)
    (h : height H ≤ 3) : Cost H (15+finrank F H) :=
  raise_cost 3 7 15 (by decide) (by decide) (fun L e => sq22 L e.ge) H d w h

theorem all_seven (sq22 : Square22) (H : Space) (d : 7 ≤ finrank F H) (h : height H ≤ 3) :
    Cost H (15+finrank F H) := by
  have cap := (rectangle H).trans (Nat.mul_le_mul_left _ h)
  have := (area H).1
  by_cases w : width H = 3
  · exact all_square sq22 H d w h
  exact weak (retain_cost H (by omega)) (by omega)
end

-- WeakFull
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {P : Submodule F V} {u : V}

theorem basic_cost {H : Space} {S : Finset I} {k : ℕ} (e : Exact a b c) (p : Cost H k)
    (s : Fits c H S) : k ≤ S.card := by
  obtain ⟨T,t,sub⟩ := trim s
  have := pay_pair e t p
  have := card_le_card sub
  omega

theorem row_full (sq22 : Square22) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (hu : u ≠ 0) : Lower (b.comp (ruling u)) 4 22 := by
  intro P p T t
  let h := (b.comp (ruling u)).domRestrict P
  let S := univ.filter fun i => ∃ x, h x i ≠ 0
  have s : IsSupport h S := fun i => by simp [S]
  have sub : S ⊆ T := by
    intro i hi
    obtain ⟨x,m⟩ := (s i).mp hi
    exact of_not_not fun f => m (t x i f)
  apply le_trans _ (card_le_card sub)
  by_contra! bad
  have k := ruling_neighbours e hu (P:=P) (by rw [p]; decide) s
  have bnd := k.small_dim
  rw [p] at bnd
  have := k.budget
  have high := all_seven sq22 (away c S) (by omega) k.large_height
  have pay := basic_cost e high (off_fit c S)
  rw [card_compl] at pay
  omega

theorem full22 (sq22 : Square22) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 4 22 ∧ Lower (b.comp (imageRuling u)) 4 22 := by
  rw [← flip_row]
  exact ⟨row_full sq22 e n hu,row_full sq22 e.reverse n hu⟩

theorem full (sq22 : Square22) (e : Exact a b c) (n : Fintype.card I ≤ 42) : Full b := by
  intro v nv
  obtain ⟨p,q⟩ := full22 sq22 e n v nv
  exact ⟨fun L d s fit => Nat.le_trans (by decide : 21 ≤ 22) (p L d s fit),
    fun L d s fit => Nat.le_trans (by decide : 21 ≤ 22) (q L d s fit)⟩

theorem supports (sq22 : Square22) (e : Exact a b c) (n : Fintype.card I ≤ 42) :
    Simultaneous done a b c :=
  support_iteration e n (full sq22 e.cycle.cycle n) (full sq22 e n) (full sq22 e.cycle n)
end

end Audit43.Binary.Eight.Early.Weak
end

noncomputable section
namespace Audit43.Binary.Eight.Early.Weak
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Finset Block

-- WeakChart
section
abbrev Source (Z : Space) := Vec F ⧸ orth Z
abbrev Board (Z : Space) := MatL (Source Z) (Out Z)

structure Chart (Z : Space) (j : MatL (Board Z) M) : Prop where
  left : finrank F (Source Z) = 3
  right : finrank F (Out Z) = 3
  inj : Function.Injective j
  inc : j.range ≤ Z
  rank : ∀ x, rk (j x) = rho x
  read : ∀ x v, mv (j x) v = (x ((orth Z).mkQ v)).val

variable {Z : Space} {j : MatL (Board Z) M}

theorem make_chart (d : finrank F Z = 9) (w : width Z = 3) (h : height Z = 3) :
    ∃ j, Chart Z j := by
  have e := (orth Z).finrank_quotient_add_finrank
  rw [vdim] at e
  have left : finrank F (Source Z) = 3 := by have := dims Z; change finrank F (Vec F ⧸ orth Z) = _; omega
  have right : finrank F (Out Z) = 3 := (out_dim Z).trans h
  let p : MatL (Board Z) (MatL (Vec F) (Out Z)) := pre (orth Z).mkQ
  have ip : Function.Injective p := pre_inj (orth Z).mkQ_surjective
  have eq : (compress Z).range = p.range := by
    refine Submodule.eq_of_le_of_finrank_le (K:=F) (V:=MatL (Vec F) (Out Z)) (S₁:=(compress Z).range) (S₂:=p.range) ?_ ?_
    · rintro _ ⟨x,rfl⟩
      have l : orth Z ≤ (compress Z x).ker :=
        fun v m => LinearMap.mem_ker.mpr (Subtype.ext (mem_orth.mp m _ x.property))
      exact ⟨(orth Z).liftQ _ l,(orth Z).liftQ_mkQ _ _⟩
    rw [LinearMap.finrank_range_of_inj ip,LinearMap.finrank_range_of_inj
      (compress_inj Z),d]
    change finrank F (Source Z →ₗ[F] Out Z) ≤ _
    exact (Module.finrank_linearMap F F (Source Z) (Out Z)).le.trans (by rw [left,right])
  obtain ⟨b,hb⟩ := backward (compress Z) (compress_inj Z)
  let k := b.comp p
  have r (x : Board Z) : compress Z (k x) = p x := by
    obtain ⟨y,q⟩ := (show p x ∈ (compress Z).range by rw [eq]; exact ⟨x,rfl⟩)
    change compress Z (b (p x)) = _
    rw [← q,hb]
  refine ⟨Z.subtype.comp k,left,right,?_,?_,?_,?_⟩
  · intro x y g
    exact ip (by rw [← r,← r,show k x = k y from Subtype.ext g])
  · rintro _ ⟨x,rfl⟩; exact (k x).property
  · intro x
    change rk (k x).val = _
    rw [compress_rank,r]
    exact pre_rho (orth Z).mkQ_surjective x
  · intro x v
    exact congrArg Subtype.val (DFunLike.congr_fun (r x) v)

theorem dims_map (X Y : Type) [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] :
    finrank F (MatL X Y) = finrank F X * finrank F Y :=
  Module.finrank_linearMap F F X Y

theorem Chart.cuts (p : Chart Z j) (l : D M) (r : colRank j l = 1) :
    ∃ H : Space, H ≤ Z ∧ finrank F H = 6 ∧ height H ≤ 2 ∧ H ≤ l.ker := by
  obtain ⟨f,t,nf,_,e⟩ := atom_of_rank r
  have q : l.comp j = probeL f t := pull_ext (e.symm.trans (pull_probe _ _).symm)
  have dr : finrank F f.ker = 2 := by
    have r := f.finrank_range_add_finrank_ker
    have a : finrank F f.range ≤ 1 := f.range.finrank_le.trans_eq (Module.finrank_self _)
    have b : f.range ≠ ⊥ := mt LinearMap.range_eq_bot.mp nf
    have c : finrank F f.range ≠ 0 := mt Submodule.finrank_eq_zero.mp b
    rw [p.right] at r
    omega
  let k := j.comp (post (U:=↥f.ker) (Source Z) f.ker.subtype)
  have inj : Function.Injective k := by
    intro x y g
    have m := p.inj g
    exact LinearMap.ext (fun v => Subtype.ext (DFunLike.congr_fun m v))
  refine ⟨k.range,(LinearMap.range_comp_le_range _ _).trans p.inc,?_,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj inj]
    exact (dims_map (Source Z) f.ker).trans (by rw [p.left,dr])
  · have lim : finrank F (f.ker.map (Out Z).subtype) = 2 :=
      (Submodule.finrank_map_subtype_eq _ _).trans dr
    apply le_trans _ lim.le
    apply height_le
    rintro _ ⟨x,rfl⟩ v
    change mv (j (post (U:=↥f.ker) (Source Z) f.ker.subtype x)) v ∈ _
    rw [p.read]
    exact ⟨_,(x ((orth Z).mkQ v)).property,rfl⟩
  rintro _ ⟨x,rfl⟩
  apply LinearMap.mem_ker.mpr
  change l.comp j (post (U:=↥f.ker) (Source Z) f.ker.subtype x) = _
  rw [q]
  exact LinearMap.mem_ker.mp (x t).property
end

-- WeakOrbit
section
variable {X Y : Type} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] [FiniteDimensional F Y] [Fintype (MatL X Y)]

theorem few (nx : finrank F X = 3) (ny : finrank F Y = 3)
    (D : Submodule F (MatL X Y)) (small : finrank F D ≤ 6) :
    ((omega3 X Y).filter fun x => x ∈ D).card ≤ 28 := by
  let K := D.dualAnnihilator
  obtain ⟨inst,h⟩ := binary_size K
  have bound : 8 ≤ Fintype.card K := by
    have d := Subspace.finrank_add_finrank_dualAnnihilator_eq D
    have q : finrank F (MatL X Y) = 9 := (dims_map X Y).trans (by rw [nx,ny])
    change finrank F D + finrank F K = finrank F (MatL X Y) at d
    rw [h]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ finrank F K by omega)
  have bias_bound (l : K) (n : l ≠ 0) : bias (omega3 X Y) l.val ≤ 8 := by
    have z : dr l.val ny.le ≠ 0 := fun k => n (Subtype.ext ((dr_zero l.val ny.le).mp k))
    rw [on_invertibles nx ny]
    rcases four_ranks (dr l.val ny.le) with a|a|a|a
    · contradiction
    all_goals rw [a]; decide
  apply le_trans _ (three_equations _ K (omega_size nx ny) bias_bound bound)
  apply card_le_card
  intro x m
  obtain ⟨u,v⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨u,fun l => (Submodule.mem_dualAnnihilator _).mp l.property x v⟩

theorem small_square {j : MatL (MatL X Y) M} (nx : finrank F X = 3) (ny : finrank F Y = 3)
    (inj : Function.Injective j) {Z : Space} (inc : j.range ≤ Z) (h : height Z ≤ 3)
    {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    (e : Exact a b c) (sq : Square22) (D : Finset M) (sub : D ⊆ invertibles j)
    (T : Finset I) (size : T.card ≤ 20) (fit : ∀ x ∈ D, onSet T (c x)) :
    D.card ≤ 28 := by
  let L := (part c T).comap j
  have short : finrank F L ≤ 6 := by
    let k := j.comp L.subtype
    have dim : finrank F k.range = finrank F L :=
      LinearMap.finrank_range_of_inj (inj.comp L.injective_subtype)
    have l : k.range ≤ Z := (LinearMap.range_comp_le_range _ _).trans inc
    have t : Fits c k.range T := by
      rintro _ ⟨x,rfl⟩
      exact inside_fit _ _ _ x.property
    by_contra! gt
    have pay := basic_cost e
      (all_seven sq _ (dim.symm ▸ gt) ((height_mono l).trans h)) t
    omega
  have p : D ⊆ ((omega3 X Y).filter fun x => x ∈ L).image j := by
    intro x m
    obtain ⟨y,u,rfl⟩ := mem_image.mp (sub m)
    have mem : y ∈ L := by
      apply away_iff.mpr
      exact fun i z => fit _ m _ (mem_compl.mp z)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨u,mem⟩,rfl⟩
  exact (card_le_card p).trans (card_image_le.trans (few nx ny L short))

variable {Z : Space} {j : MatL (Board Z) M}
    {I : Type} [Fintype I] {c : M →ₗ[F] (I → F)} {N : Finset I}

omit [Fintype I] in
theorem Chart.column_low (p : Chart Z j) (plane : Layer done c) (f : Fits c Z N)
    (small : N.card ≤ 26) (i : I) (m : i ∈ N) : colRank j (column c i) ≠ 1 := by
  intro eq
  obtain ⟨H,h,d,t,l⟩ := p.cuts _ eq
  have s : Fits c H (N.erase i) := by
    intro x hx k n
    by_cases v : k = i
    · subst k; exact LinearMap.mem_ker.mp (l hx)
    exact f x (h hx) k fun b => n (mem_erase.mpr ⟨v,b⟩)
  have r : 26 ≤ (N.erase i).card := (plane _ _ s (.inr t)).2.2.2.2.2.2.1 d.ge
  rw [card_erase_of_mem m] at r
  omega

variable [Fintype (Board Z)]

theorem Chart.mass (p : Chart Z j) (plane : Layer done c) (f : Fits c Z N)
    (small : N.card ≤ 26) : ∑ x ∈ invertibles j, (weight c x : ℤ) ≤ 2288 := by
  have t : ∑ x ∈ invertibles j, (weight c x : ℤ) =
      ∑ i ∈ N, record (invertibles j) (column c i) := by
    unfold record
    rw [sum_comm]
    apply sum_congr rfl
    intro x m
    obtain ⟨y,_,rfl⟩ := mem_image.mp m
    rw [support_sum (f _ (p.inc ⟨y,rfl⟩)),Nat.cast_sum]
    rfl
  have bound (i : I) (m : i ∈ N) : record (invertibles j) (column c i) ≤ 88 := by
    have l := record_table p.left p.right p.inj (column c i)
    have := p.column_low plane f small i m
    dsimp only at l
    omega
  have q := sum_le_sum bound
  rw [sum_const,nsmul_eq_mul] at q
  omega
end

-- WeakMiss
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {Z : Space} {x : M} {w : V}

theorem reverse_full (e : Exact a b c) (rx : rk x = 3)
    (full : finrank F (away b (supp c x)) = 4) (kx : mv (transpose4 x) w = 0) (t : V) :
    ruling w t ∈ away b (supp c x) := by
  let p := b.comp transpose4
  let q := c.comp transpose4
  have same : supp q (transpose4 x) = supp c x := rfl
  have r : rk (transpose4 x) = 3 := by
    rw [rk,← rev_line]; exact (height_line x).trans rx
  have m : finrank F (away p (supp q (transpose4 x))) = 4 := by
    have bnd := (test_budget e.reverse.cycle (transpose4 x)).2.1
    rw [r] at bnd
    have big := Submodule.finrank_mono (in_away (fits_flip (off_fit b (supp c x))))
    rw [dim_rev,full] at big
    exact le_antisymm (by change finrank F (away (b.comp transpose4)
      (supp (c.comp transpose4) (transpose4 x))) ≤ _; omega) big
  have f := Light.saturated_ruling e.reverse.cycle r m kx t
  rw [same] at f
  apply away_iff.mpr
  intro i hi
  have v := away_iff.mp f i hi
  change (p.comp (imageRuling w)) t i = 0 at v
  rw [show p = b.comp transpose4 from rfl,flip_col] at v
  exact v

theorem exists_kernel (w : width Z = 3) : ∃ t ∈ orth Z, t ≠ 0 := by
  have := dims Z
  exact Submodule.exists_mem_ne_zero_of_ne_bot fun m => by rw [m,finrank_bot] at this; omega

theorem full_short {D : Finset M} {r : V →ₗ[F] (I → F)}
    (l : Lower r 4 22) (n : Fintype.card I ≤ 42)
    (away_r : ∀ x ∈ D, ∀ t : V, ∀ i ∈ supp c x, r t i = 0) :
    ∃ T : Finset I, T.card ≤ 20 ∧ ∀ x ∈ D, onSet T (c x) := by
  let U := univ.filter fun i => ∃ t : V, r t i ≠ 0
  have high : 22 ≤ U.card := by
    apply l ⊤ (by rw [finrank_top,vdim])
    intro x i hi
    exact of_not_not fun v => hi (mem_filter.mpr ⟨mem_univ _,x.val,v⟩)
  refine ⟨Uᶜ,by rw [card_compl]; omega,?_⟩
  intro x m i ni
  have mi : i ∈ U := of_not_not (fun f => ni (mem_compl.mpr f))
  obtain ⟨t,nt⟩ := (mem_filter.mp mi).2
  exact miss fun h => nt (away_r x m t i h)

variable {j : MatL (Board Z) M} [Fintype (Board Z)]

omit [Fintype I] in
theorem Chart.member (p : Chart Z j) (m : x ∈ invertibles j) : x ∈ Z ∧ rk x = 3 := by
  obtain ⟨y,q,rfl⟩ := mem_image.mp m
  exact ⟨p.inc ⟨y,rfl⟩,(p.rank y).trans (mem_filter.mp q).2⟩

theorem Chart.left_miss (p : Chart Z j) (sq : Square22) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (w : width Z = 3) (h : height Z = 3) :
    ((invertibles j).filter fun x => finrank F (away a (supp c x)) = 4).card ≤ 28 := by
  let D := (invertibles j).filter fun x => finrank F (away a (supp c x)) = 4
  obtain ⟨t,m,nt⟩ := exists_kernel w
  obtain ⟨T,l,f⟩ := full_short (D:=D) (c:=c) (full22 sq e.cycle.cycle n _ nt).2 n (by
    intro x hx y
    obtain ⟨u,r⟩ := mem_filter.mp hx
    obtain ⟨v,s⟩ := p.member u
    exact away_iff.mp (Light.saturated_ruling e s r (mem_orth.mp m x v) y))
  exact small_square p.left p.right p.inj p.inc h.le e sq D (filter_subset _ _) T l f

theorem Chart.right_miss (p : Chart Z j) (sq : Square22) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (h : height Z = 3) :
    ((invertibles j).filter fun x => finrank F (away b (supp c x)) = 4).card ≤ 28 := by
  let D := (invertibles j).filter fun x => finrank F (away b (supp c x)) = 4
  obtain ⟨t,m,nt⟩ := exists_kernel (show width (rev Z) = 3 from h)
  obtain ⟨T,l,f⟩ := full_short (D:=D) (c:=c) (full22 sq e n _ nt).1 n (by
    intro x hx y
    obtain ⟨u,r⟩ := mem_filter.mp hx
    obtain ⟨v,s⟩ := p.member u
    exact away_iff.mp (reverse_full e s r (mem_orth.mp m _ (rev_mem v)) y))
  exact small_square p.left p.right p.inj p.inc h.le e sq D (filter_subset _ _) T l f
end

-- WeakNine
/-! On 26 positions a full square has no rank-one coefficient by the
plane support bound. Its 168 invertibles therefore have total weight
at most 2288. Only 28 of them can miss either full ruling, and each
other invertible has weight at least fourteen. -/
section
variable {I : Type} [Fintype I] {a b c : M →ₗ[F] (I → F)}
    {Z : Space} {N : Finset I} {j : MatL (Board Z) M}

theorem Chart.heavy [Fintype (Board Z)] (p : Chart Z j) (sq : Square22) (e : Exact a b c)
    (n : Fintype.card I ≤ 42) (w : width Z = 3) (h : height Z = 3) :
    2296 ≤ ∑ x ∈ invertibles j, (weight c x : ℤ) := by
  let l (x : M) := finrank F (away a (supp c x)) = 4
  let r (x : M) := finrank F (away b (supp c x)) = 4
  have m (x : M) (s : x ∈ invertibles j) :
      (14:ℤ) ≤ (weight c x : ℤ) + (if l x then 1 else 0) + (if r x then 1 else 0) := by
    obtain ⟨_,d,t,u⟩ := test_budget e x
    rw [(p.member s).2] at d t u
    unfold l r
    split_ifs <;> omega
  have bound := sum_le_sum m
  rw [sum_const,nsmul_eq_mul,orbit_size p.left p.right p.inj,
    sum_add_distrib,sum_add_distrib,sum_boole,sum_boole] at bound
  have ml : ((invertibles j).filter fun x => l x).card ≤ 28 := p.left_miss sq e n w h
  have mr : ((invertibles j).filter fun x => r x).card ≤ 28 := p.right_miss sq e n h
  omega

theorem square27 (sq : Square22) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (d : finrank F Z = 9) (w : width Z = 3) (h : height Z = 3)
    (fit : Fits c Z N) : 27 ≤ N.card := by
  by_contra! sm
  obtain ⟨j,p⟩ := make_chart d w h
  obtain ⟨inst,_⟩ := binary_size (Board Z)
  have := p.mass (supports sq e n).2.2 fit (Nat.le_of_lt_succ sm)
  have := p.heavy sq e n w h
  omega

theorem nine27 (sq : Square22) (wide : Wide27) (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (d : 9 ≤ finrank F Z) (h : height Z ≤ 3) (fit : Fits c Z N) : 27 ≤ N.card := by
  have := (rectangle Z).trans (Nat.mul_le_mul_left _ h)
  have := (rectangle Z).trans (Nat.mul_le_mul_right _ (area _).1)
  have := (area Z).1
  by_cases w : width Z = 4
  · have pay := basic_cost e (all_wide wide Z d w h) fit
    omega
  exact square27 sq e n (by omega) (by omega) (by omega) fit
end

end Audit43.Binary.Eight.Early.Weak
end

noncomputable section
namespace Audit43.Binary.Eight.Early.SquareGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset

-- SquareForceTen
/-! Nine dimensions in the first step would contradict polarization. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal
theorem forced_ten {X : Type} [AddCommGroup X] [Module R X] (e : X →ₗ[R] (I → R))
    (C : Fin 4 → I → R) (P : Submodule R (I → R)) {u : I → R} {α β γ : R}
    (cv : Cover C u) (pu : u = pivot C α β γ)
    (d : finrank R X = 4)
    (li : ∀ x : X, x ≠ 0 → LinearIndependent R (fun i => C i * e x))
    (li' : ∀ x : X, x ≠ 0 → LinearIndependent R (fun i => C i ^ 2 * e x))
    (blank : ∀ i, ∀ x : X, C i * e x ∈ P)
    (large : 16 ≤ finrank R (normalPure
      (start u e) C u))
    (polarizes : ∀ (l : I → R) (x : Fin 4 → X), LinearIndependent R x →
      (∀ j i, u i ≠ 0 → e (x j) i = l i * C j i) →
      LinearIndependent R (fun i => l * (C i ^ 2)) → 10 ≤ finrank R P) :
    10 ≤ finrank R P := by
  have inc := step_killed e cv pu P blank
  by_contra! low
  have small := (Submodule.finrank_mono inc).trans (show finrank R P ≤ 9 by omega)
  obtain ⟨f,l,x,nf,ind,piv,eq⟩ := rigidity e cv pu d li small large
  exact low.not_ge (polarizes l x ind eq (diag_free C u l _ cv piv (li' f nf)))
end

-- SquareTwentyTwo
/-! Seven dimensions of a three-by-three matrix space cost at least twenty-two terms. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

open Formal

theorem large_pure (rep : Formula H h a b) (p : Frame H) {v w : R} (ok : Bits v w)
    (d : finrank F H = 7) (wh : width H = 3)
    (sur : Function.Surjective ((U rep p v w).prod (U rep p (v^2) (w^2))))
    {u : I → R} {α β γ : R} (cv : Cover (Y b p v w) u)
    (pu : u = pivot (Y b p v w) α β γ) :
    16 ≤ finrank R (normalPure (start (X:=↥(U rep p v w).ker) u (vec rep p v w)) (Y b p v w) u) := by
  apply le_trans _ (Submodule.finrank_map_le (times u) _)
  apply output_count (U rep p v w) (U rep p (v^2) (w^2)) (Y b p (v^2) (w^2))
    (proj16 a) (fun y k l => read_mix rep p _ _ y k l) (sees rep p ok.square)
    ((frame_size rep p).trans d) (dimD wh) sur
  intro x hx k
  rw [← y_square]
  have chk := pure_mem (X:=↥(U rep p v w).ker) (vec rep p v w) cv pu ⟨x,LinearMap.mem_ker.mpr hx⟩ k
  exact chk

set_option maxHeartbeats 300000 in
theorem square_lower (rep : Formula H h a b) (p : Frame H) (pf : p.Free) (d : finrank F H = 7)
    (wh : width H = 3) : 22 ≤ Fintype.card I := by
  obtain ⟨s,ok,sur,paid⟩ := choose_parameter (row R rep p.l) (free (K:=R) rep p pf)
  let C := Y b p t (s^2)
  obtain ⟨α,β,γ,cv⟩ := get_cover C
  let u := pivot C α β γ
  have pu : u = pivot C α β γ := rfl
  have sz : finrank R (U rep p t (s^2)).ker = 4 := dimX rep p d wh paid
  have li (x : (U rep p t (s^2)).ker) (nx : x ≠ 0) : LinearIndependent R (fun i => C i * vec rep p t (s^2) x) :=
    sees rep p ok x.val (fun q => nx (Subtype.ext q))
  have low : 16 ≤ finrank R (normalPure (start (X:=↥(U rep p t (s^2)).ker) u (vec rep p t (s^2))) C u) :=
    large_pure (α:=α) (β:=β) (γ:=γ) rep p ok d wh paid cv pu

  let P := (traceMap R a).ker
  have li' (x : (U rep p t (s^2)).ker) (nx : x ≠ 0) :
      LinearIndependent R (fun i => C i ^ 2 * vec rep p t (s^2) x) := by
    simp only [C,y_square]
    exact sees rep p ok.square x.val (fun q => nx (Subtype.ext q))
  have lim : finrank R P + 4 * width H ≤ Fintype.card I := room (K:=R) rep P (le_refl P)
  rw [wh] at lim
  have ten : 10 ≤ finrank R P := by
    apply forced_ten (X:=↥(U rep p t (s^2)).ker) (vec rep p t (s^2)) C P cv pu
    · exact sz
    · exact li
    · exact li'
    · exact blank rep p _ _
    · exact low
    exact ten_bound rep p s sz wh cv sur
  omega

theorem sq22 (H : Space) (big : 7 ≤ finrank F H) (w : width H = 3) (hgt : height H = 3) :
    Cost H 22 := by
  by_contra bad
  obtain ⟨d,p,pf⟩ := get_frame hgt w big bad
  apply bad
  intro I inst h a b rep
  exact square_lower rep p pf d w
end

-- SquareSupports
/-! Full rulings in both orientations require at least twenty-two positions. -/
section
variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

variable {c : M →ₗ[F] (I → F)}

theorem full_rulings (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (u : V) (hu : u ≠ 0) :
    Lower (b.comp (ruling u)) 4 22 ∧ Lower (b.comp (imageRuling u)) 4 22 :=
  Weak.full22 sq22 e n u hu
end

end Audit43.Binary.Eight.Early.SquareGrowth
end

-- WideSupports
/-! Every nine-dimensional space of height at most three occupies at least 27 positions. -/
noncomputable section
namespace Audit43.Binary.Eight.Early.WideGrowth
open Module Expansion Costing Twenty Nineteen Eighteen TwentyOne TwentyTwo TwentyThree Square Fixed
open scoped Classical
open Geo RowEnd Rect GrowthProof Finset SquareGrowth Rect.Formal

variable {I : Type} [Fintype I] {H : Space} {h : H →ₗ[F] (I → F)} {a b : M →ₗ[F] (I → F)}
  {K : Type} [Field K] [Algebra F K] [CharP K 2]

variable {c : M →ₗ[F] (I → F)} {Z : Space} {N : Finset I}

theorem supports27 (e : Exact a b c) (n : Fintype.card I ≤ 42)
    (d : 9 ≤ finrank F Z) (h : height Z ≤ 3) (fit : Fits c Z N) : 27 ≤ N.card :=
  Weak.nine27 sq22 wide27 e n d h fit

end Audit43.Binary.Eight.Early.WideGrowth
end
