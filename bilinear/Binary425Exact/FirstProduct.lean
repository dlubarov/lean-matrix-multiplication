import Binary425

/-!
# The first product has dimension at least twelve

Adapted from Binary425.common, Binary425.count and Binary425.binary_cost
in dlubarov/lean-matrix-multiplication, revision a142389d (Apache-2.0).
Here both dimension counts concern the actual span of products, with
no upper bound on the number of positions. This also covers the list
of all nonzero lifts. We retain the same matrix-unit hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace FirstProduct425
open Binary425 Module Finset
open scoped Classical

variable {K S : Type} [Field K] [Fintype S]

def products (X : Fin 4 → S → K) (B : Fin 5 → S → K) :=
  Submodule.span K (Set.range fun p : Fin 4 × Fin 5 => X p.1 * B p.2)

omit [Fintype S] in
theorem mul_mem (X : Fin 4 → S → K) (B : Fin 5 → S → K) (j k) :
    X j * B k ∈ products X B :=
  Submodule.subset_span ⟨(j,k),rfl⟩

variable {X : Fin 4 → S → K} {B : Fin 5 → S → K}
variable {P : (S → K) →ₗ[K] Out20 K} {a b c : K}

theorem normalized (hu : ∀ i, pivot X a b c i ≠ 0) (B : Fin 5 → S → K) :
    finrank K (normalStep (words ⊥ B) X (pivot X a b c)) ≤ finrank K (products X B) := by
  let u := pivot X a b c
  let H := words ⊥ B
  let M := products X B
  have hits (j : Fin 4) (y : S → K) (hy : y ∈ H) : X j * y ∈ M := by
    have inc : H ≤ M.comap (times (X j)) := by
      apply sup_le bot_le
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact mul_mem X B j k
    exact inc hy
  have first : H ≤ M.comap (times u) := by
    intro y hy
    change (X 0 + a • X 1 + b • X 2 + c • X 3) * y ∈ M
    simp only [add_mul,smul_mul_assoc]
    exact M.add_mem (M.add_mem (M.add_mem (hits 0 y hy) (M.smul_mem a (hits 1 y hy)))
        (M.smul_mem b (hits 2 y hy))) (M.smul_mem c (hits 3 y hy))
  have rest (j : Fin 4) : H.map (times (X j/u)) ≤ M.comap (times u) := by
    rintro _ ⟨y,hy,rfl⟩
    change u * (X j / u * y) ∈ M
    rw [cancel_pivot hu]
    exact hits j y hy
  have le : (normalStep H X u).map (times u) ≤ M :=
    Submodule.map_le_iff_le_comap.mpr (sup_le (sup_le (sup_le first (rest 1)) (rest 2)) (rest 3))
  have inj : Function.Injective (times u) := by
    intro x y h
    ext i
    exact mul_left_cancel₀ (hu i) (congrFun h i)
  let f : normalStep H X u →ₗ[K] M := ((times u).domRestrict (normalStep H X u)).codRestrict M
    (fun x => le (Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩))
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  exact LinearMap.finrank_le_finrank_of_injective hf

theorem common_of_small [CharP K 2]
    (paid : ∀ j k, P (X j^2*B k) = Pi.single (j,k) 1)
    (hu : ∀ i, pivot X a b c i ≠ 0) (lim : finrank K (products X B) ≤ 11) :
    ∃ (l : S → K) (G : Fin 4 → Fin 5 → K),
      (∃ i, G i ≠ 0) ∧ ∀ j, ∑ k, G j k • B k = l * X j := by
  let H := words ⊥ B
  let u := pivot X a b c
  let W := normalStep H X u
  let Z := normalPure H X u
  let A := P.comp (times (u^2))
  have upper : finrank K W ≤ 11 := (normalized hu B).trans lim
  have lower : finrank K H = 5 := by
    have h : finrank K (⊥ : Submodule K (S → K)) + 5 ≤ finrank K H :=
      words_dim (by simp) paid
    exact le_antisymm (words_upper B) (by omega)
  have sur : Function.Surjective (A.domRestrict Z) := by
    apply single_surjective
    rintro ⟨j,k⟩
    refine ⟨⟨_,mul_row hu j (words_mem B ⊥ k)⟩,?_⟩
    change P (u^2 * ((X j/u)^2 * B k)) = _
    rw [cancel_square hu,paid]
  have room := room_for_output _ _ sur
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at room
  have w : finrank K W ≤ 11 := by omega
  have z : 20 ≤ finrank K Z := by omega
  obtain ⟨x,mx,nx,p,q,r⟩ := Growth.rigid H (times (X 1/u)) (times (X 2/u)) (times (X 3/u))
    (times_comm _ _) (times_comm _ _) (times_comm _ _) lower w z
  let l := x / u
  have id : l * u = x := by
    ext i
    exact div_mul_cancel₀ (x i) (hu i)
  have xl (j) : l * X j = times (X j/u) x := by
    change x/u * X j = X j/u * x
    ext i
    simp only [Pi.mul_apply, Pi.div_apply]
    ring
  have e : l * X 0 + a • (l * X 1) + b • (l * X 2) + c • (l * X 3) = x := by
    simpa only [u,pivot,mul_add,mul_smul_comm] using id
  rw [← xl] at p q r
  have all (j) : l * X j ∈ H := by
    fin_cases j
    · rw [← e] at mx
      exact (H.add_mem_iff_left (H.smul_mem a p)).mp
        ((H.add_mem_iff_left (H.smul_mem b q)).mp ((H.add_mem_iff_left (H.smul_mem c r)).mp mx))
    · exact p
    · exact q
    exact r
  simp only [H,words,bot_sup_eq,Submodule.mem_span_range_iff_exists_fun] at all
  choose G g using all
  refine ⟨l,G,?_,g⟩
  by_contra! n
  simp only [n,Pi.zero_apply,zero_smul,sum_const_zero] at g
  apply nx
  rw [← e,← g,← g,← g,← g]
  simp

section
variable {X X' : Fin 4 → S → R} {B B' : Fin 5 → S → R}
variable {l : S → R} {G : Fin 4 → Fin 5 → R}
variable {P Q : (S → R) →ₗ[R] Out20 R}

theorem twelve_of_common
    (g : ∀ j, ∑ k, G j k • B k = l * X j)
    (hx : slope X X') (hb : slope B B')
    (cancel : ∀ j k, P (X j*B k) = 0)
    (dx : ∀ j k, P (X' j * B k) = Pi.single (j,k) 1)
    (db : ∀ j k, P (X j * B' k) = Pi.single (j,k) 1)
    (paid : ∀ j k, Q (X j^2 * B k) = Pi.single (j,k) 1)
    (nz : ∃ i, G i ≠ 0) :
    12 ≤ finrank R (products X B) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨D,α,k,d,ag,ak⟩ := dual (independent paid g nz)
  have first := ten g hx hb cancel dx db paid d
  let H := doubles X l
  let T : (S → R) →ₗ[R] (Fin 4 → R) :=
    LinearMap.pi fun i => α.comp ((readRow R i).comp Q)
  have empty (i j : Fin 4) : T (l * X i ^ 2 * X j) = 0 := by
    ext r
    change α (readRow R r (Q (l * X i ^ 2 * X j))) = 0
    have eq : readRow R r (Q (l * X i ^ 2 * X j)) = if r = i then G j else 0 := by
      ext s
      change Q (l * X i ^ 2 * X j) (r,s) = _
      rw [show l * X i ^ 2 * X j = X i ^ 2 * (l * X j) by ac_rfl,eval_row paid g]
      split <;> rfl
    rw [eq]
    split <;> simp [ag]
  have hit (i : Fin 4) : T (B k * X i ^ 2) = Pi.single i 1 := by
    ext r
    change α (readRow R r (Q (B k * X i ^ 2))) = _
    have eq : readRow R r (Q (B k * X i ^ 2)) =
        if r = i then (Pi.single k 1 : Fin 5 → R) else 0 := by
      rw [mul_comm, paid]
      ext s
      change (Pi.single (i,k) 1 : Out20 R) (r,s) = _
      by_cases h : r = i <;> simp [Pi.single_apply,Prod.mk.injEq,h]
    rw [eq]
    by_cases h : r = i <;> simp [h,ak]
  let M := products X B
  let A := H.mkQ.domRestrict M
  let C := combo fun i => B k * X i
  have second : 2 ≤ finrank R (H.mkQ.comp C).range := cubic X l (B k) T empty hit
  have sub : (H.mkQ.comp C).range ≤ A.range := by
    rintro _ ⟨y,rfl⟩
    have z : C y ∈ M := by
      change ∑ i, y i • (B k * X i) ∈ M
      apply M.sum_mem
      intro i _
      rw [mul_comm]
      exact M.smul_mem _ (mul_mem X B _ _)
    exact ⟨⟨_,z⟩,rfl⟩
  have inc : H ≤ M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    change l * X i * X j ∈ M
    rw [← g,mul_comm]
    simp only [mul_sum,mul_smul_comm]
    exact M.sum_mem (fun k _ => M.smul_mem _ (mul_mem X B _ _))
  have ker : A.ker.map M.subtype = doubles X l := by
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero H).mp m
    intro h
    exact ⟨⟨x,inc h⟩,(Submodule.Quotient.mk_eq_zero H).mpr h,rfl⟩
  rw [← ker,Submodule.finrank_map_subtype_eq] at first
  have le := Submodule.finrank_mono sub
  have total := A.finrank_range_add_finrank_ker
  change 12 ≤ finrank R M
  omega
end

variable {P : (S → R) →ₗ[R] Out20 R}

/-- The bound applies whatever the word length. -/
theorem twelve {u v : Fin 4 → S → F} {w z : Fin 5 → S → F}
    (act : ∀ s, ∃ i, u i s ≠ 0 ∨ v i s ≠ 0)
    (h00 : ∀ j k, P (liftB u j * liftB w k) = 0)
    (h01 : ∀ j k, P (liftB u j * liftB z k) = Pi.single (j,k) 1)
    (h10 : ∀ j k, P (liftB v j * liftB w k) = Pi.single (j,k) 1)
    (h11 : ∀ j k, P (liftB v j * liftB z k) = 0) :
    12 ≤ finrank R (products (mixed t u v) (mixed t w z)) := by
  let X := mixed t u v
  let B := mixed t w z
  let Q := (t^2+t)⁻¹ • P
  have dx (j k) : P (liftB v j * B k) = Pi.single (j,k) 1 := by
    rw [show B k = _ from mixed_eq w z k,mul_add,mul_smul_comm,map_add,map_smul,h10,h11,
      smul_zero,add_zero]
  have db (j k) : P (X j * liftB z k) = Pi.single (j,k) 1 := by
    rw [show X j = _ from mixed_eq u v j,add_mul,smul_mul_assoc,map_add,map_smul,h01,h11,
      smul_zero,add_zero]
  have first (j k) : P (liftB u j * B k) = t • Pi.single (j,k) 1 := by
    rw [show B k = _ from mixed_eq w z k,mul_add,mul_smul_comm,map_add,map_smul,h00,h01,zero_add]
  have cancel (j k) : P (X j * B k) = 0 := by
    rw [show X j = _ from mixed_eq u v j,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,
      ← add_smul,double,zero_smul]
  have pay (j k) : Q (X j^2 * B k) = Pi.single (j,k) 1 := by
    change (t^2+t)⁻¹ • P (mixed t u v j^2 * B k) = _
    rw [binary_sq,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,← add_smul,add_comm t,
      inv_smul_smul₀ t_valid]
  have active (s) : ∃ i, X i s ≠ 0 := by
    obtain ⟨i,h⟩ := act s
    have n := t_valid
    exact ⟨i,two_bits (fun e => n (by simp [e])) (fun e => n (by simp [e,double])) h⟩
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  obtain ⟨a,b,c,hu⟩ := pivot_exists X active
  change 12 ≤ finrank R (products X B)
  by_contra! lt
  obtain ⟨l,G,nz,g⟩ := common_of_small pay hu (by omega)
  exact lt.not_ge (twelve_of_common g (mixed_slope u v) (mixed_slope w z) cancel dx db pay nz)

/-- The first product fills any twelve-space containing the three
matched blocks. The output map need not have a twelve-dimensional kernel. -/
theorem fills {u v : Fin 4 → S → F} {w z : Fin 5 → S → F}
    (act : ∀ s, ∃ i, u i s ≠ 0 ∨ v i s ≠ 0)
    (h00 : ∀ j k, P (liftB u j * liftB w k) = 0)
    (h01 : ∀ j k, P (liftB u j * liftB z k) = Pi.single (j,k) 1)
    (h10 : ∀ j k, P (liftB v j * liftB w k) = Pi.single (j,k) 1)
    (h11 : ∀ j k, P (liftB v j * liftB z k) = 0)
    (D : Submodule R (S → R)) (d : finrank R D = 12)
    (p : ∀ i j, liftB u i * liftB w j ∈ D)
    (q : ∀ i j, liftB v i * liftB z j ∈ D)
    (r : ∀ i j, (liftB u i + liftB v i) * (liftB w j + liftB z j) ∈ D) :
    products (mixed t u v) (mixed t w z) = D := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (d.le.trans (twelve act h00 h01 h10 h11))
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,j⟩,rfl⟩
  have cross : liftB u i * liftB z j + liftB v i * liftB w j ∈ D := by
    have h := D.sub_mem (D.sub_mem (r i j) (p i j)) (q i j)
    convert h using 1
    ring
  have h := D.add_mem (D.add_mem (p i j) (D.smul_mem t cross)) (D.smul_mem (t^2) (q i j))
  change mixed t u v i * mixed t w z j ∈ D
  rw [mixed_eq,mixed_eq]
  convert h using 1
  ext s
  simp only [Pi.mul_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end FirstProduct425
end
