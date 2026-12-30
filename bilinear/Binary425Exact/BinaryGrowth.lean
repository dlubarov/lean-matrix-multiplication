import Binary425Exact.WordGrowth
import Binary425Exact.Projection

/-!
# The word spaces of an actual binary matrix formula

The four columns on the left and five rows on the right give two
pencils over F₂(t). At length 32 their first product is exactly the
kernel of the output map. The second product has dimension 20 to 22.
At the upper endpoint it satisfies both hypotheses of the scaled-copy
analysis. This deduction uses no search assumptions.
-/

noncomputable section
namespace BinaryGrowth425
open Binary425 Module FirstProduct425 Directions425 WordGrowth425
open scoped Classical

abbrev Left := Matrix (Fin 4) (Fin 2) F →ₗ[F] F
abbrev Right := Matrix (Fin 2) (Fin 5) F →ₗ[F] F
abbrev Out := Matrix (Fin 4) (Fin 5) F

variable {J : Type} [Fintype J]

def A (a : J → Left) (k : Fin 2) (i : Fin 4) (j : J) : F :=
  a j (Matrix.single i k 1)

def B (b : J → Right) (k : Fin 2) (l : Fin 5) (j : J) : F :=
  b j (Matrix.single k l 1)

def leftWord (a : J → Left) := mixed t (A a 0) (A a 1)
def rightWord (b : J → Right) := mixed t (B b 1) (B b 0)

def output (p : J → Out) : (J → R) →ₗ[R] Out20 R where
  toFun x ij := ∑ j, algebraMap F R (p j ij.1 ij.2) * x j
  map_add' x y := by ext; simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by ext; simp [Finset.mul_sum,mul_left_comm]

def valid (a : J → Left) (b : J → Right) (p : J → Out) : Prop :=
  ∀ X Y, X * Y = ∑ j, (a j X * b j Y) • p j

variable {a : J → Left} {b : J → Right} {p : J → Out}

theorem active (form : valid a b p) (len : Fintype.card J = 32) (j : J) :
    ∃ i, A a 0 i j ≠ 0 ∨ A a 1 i j ≠ 0 := by
  by_contra! no
  have zero (X) : a j X = 0 := by
    apply Projection425.linear_zero
    intro i k
    fin_cases k
    · exact (no i).1
    · exact (no i).2
  have bad := Projection425.irredundant a b p form len (Pi.single j 1) (by
    intro X Y
    simp [Pi.single_apply,ite_mul,zero])
  simpa using congrFun bad j

theorem blocks (form : valid a b p) (k l : Fin 2) (i : Fin 4) (j : Fin 5) :
    output p (liftB (A a k) i * liftB (B b l) j) =
      if k = l then Pi.single (i,j) 1 else 0 := by
  ext ⟨u,v⟩
  have eq := congrArg (fun M : Out => M u v)
    (form (Matrix.single i k 1) (Matrix.single l j 1))
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at eq
  have val : output p (liftB (A a k) i * liftB (B b l) j) (u,v) =
      algebraMap F R ((Matrix.single i k (1:F) * Matrix.single l j (1:F)) u v) := by
    rw [eq,map_sum]
    change (∑ s, algebraMap F R (p s u v) * (liftB (A a k) i s * liftB (B b l) j s)) = _
    simp only [liftB,A,B,map_mul,mul_comm (algebraMap F R (p _ u v))]
  rw [val]
  by_cases h : k = l
  · subst l
    rw [Matrix.single_mul_single_same]
    simp [Matrix.single_apply,Pi.single_apply,Prod.mk.injEq,eq_comm,apply_ite]
  · rw [Matrix.single_mul_single_of_ne _ _ _ _ h]
    simp [h]

def β : R := t^2 + t
def normalized (p : J → Out) := β⁻¹ • output p

theorem rules (form : valid a b p) :
    (∀ i j, output p (leftWord a i * rightWord b j) = 0) ∧
    (∀ i j, output p (leftWord a i ^ 2 * rightWord b j) = β • Pi.single (i,j) 1) := by
  have dx (i j) : output p (liftB (A a 1) i * rightWord b j) = Pi.single (i,j) 1 := by
    rw [rightWord,mixed_eq,mul_add,mul_smul_comm,map_add,map_smul,blocks form,blocks form]
    simp
  have first (i j) : output p (liftB (A a 0) i * rightWord b j) = t • Pi.single (i,j) 1 := by
    rw [rightWord,mixed_eq,mul_add,mul_smul_comm,map_add,map_smul,blocks form,blocks form]
    simp
  constructor
  · intro i j
    rw [leftWord,mixed_eq,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,
      ← add_smul,double,zero_smul]
  · intro i j
    rw [leftWord,binary_sq,add_mul,smul_mul_assoc,map_add,map_smul,first,dx,
      ← add_smul,add_comm t,β]

theorem paid (form : valid a b p) (i j) :
    normalized p (leftWord a i ^ 2 * rightWord b j) = Pi.single (i,j) 1 := by
  change β⁻¹ • output p _ = _
  rw [(rules form).2,inv_smul_smul₀ (show β ≠ 0 from t_valid)]

theorem kernel (form : valid a b p) (len : Fintype.card J = 32) :
    products (leftWord a) (rightWord b) = (output p).ker ∧
    finrank R (products (leftWord a) (rightWord b)) = 12 := by
  have sur : Function.Surjective (output p) := by
    apply single_surjective
    rintro ⟨i,j⟩
    refine ⟨β⁻¹ • (leftWord a i ^ 2 * rightWord b j),?_⟩
    rw [map_smul,(rules form).2,inv_smul_smul₀ (show β ≠ 0 from t_valid)]
  have d := (output p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,len] at d
  have lower : 12 ≤ finrank R (products (leftWord a) (rightWord b)) := by
    apply twelve (P:=output p) (active form len) <;>
      intro i j <;> rw [blocks form] <;> simp
  have e : products (leftWord a) (rightWord b) = (output p).ker := by
    apply Submodule.eq_of_le_of_finrank_le _ (by omega)
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact (rules form).1 i j
  exact ⟨e,by rw [e]; omega⟩

def space (a : J → Left) (b : J → Right) := second (leftWord a) (rightWord b)

theorem growth (form : valid a b p) (len : Fintype.card J = 32) :
    20 + finrank R (space a b ⊓ (output p).ker : Submodule R (J → R)) =
      finrank R (space a b) ∧
    finrank R (space a b) ≤ 22 ∧
    (finrank R (space a b) = 22 → Scaled (leftWord a) (words ⊥ (rightWord b))) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  have nz (s : J) : ∃ i, leftWord a i s ≠ 0 := by
    obtain ⟨i,h⟩ := active form len s
    exact ⟨i,two_bits (fun e => t_valid (by simp [e])) (fun e => t_valid (by simp [e,double])) h⟩
  have e : (normalized p).ker = (output p).ker := by
    ext v
    change β⁻¹ • output p v = 0 ↔ output p v = 0
    exact smul_eq_zero_iff_right (inv_ne_zero (show β ≠ 0 from t_valid))
  have r := WordGrowth425.bounds nz (paid form) (kernel form len).2
  rw [e] at r
  exact r

end BinaryGrowth425
end
