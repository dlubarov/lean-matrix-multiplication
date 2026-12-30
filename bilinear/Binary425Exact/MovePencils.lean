import Binary425Exact.OuterBases

/-!
# Transforming the scaled equations

For binary changes of basis P,Q take G to P⁻¹GQ and l to lQ.
The left and right pencils are multiplied by P⁻¹ and Q⁻¹. Squaring
commutes with these matrices because all their entries are binary.
-/

set_option autoImplicit false
noncomputable section
namespace MovePencils425
open Binary425 BinaryGrowth425 Pencils425 OuterBases425 Multiplier425 Cubics425
open ResidualWords425 Matrix Module
open scoped Classical

variable {n : ℕ}

def mat (P : Square n) := P.map (algebraMap F R)

theorem inv (P : Change n) : mat P.back * mat P.fwd = 1 := by
  rw [mat,mat,← Matrix.map_mul,P.left,Matrix.map_one _ (map_zero _) (map_one _)]

theorem inv' (P : Change n) : mat P.fwd * mat P.back = 1 := by
  rw [mat,mat,← Matrix.map_mul,P.right,Matrix.map_one _ (map_zero _) (map_one _)]

theorem mul_bit (P : Square n) (v : Fin n → F) :
    mat P *ᵥ bitWord v = bitWord (P *ᵥ v) := by
  funext i
  simp [mat,bitWord,mulVec,dotProduct,map_sum]

theorem mul_sq (P : Square n) (v : Fin n → R) :
    (mat P *ᵥ v)^2 = mat P *ᵥ (v^2) := by
  funext i
  simp only [mat,Pi.pow_apply,mulVec,dotProduct,Matrix.map_apply,sum_pow_char,mul_pow,bit_sq]

theorem mul_subspace (P : Square n) (V : Submodule F R) {v : Fin n → R} (h : ∀ i, v i ∈ V)
    (i) : (mat P *ᵥ v) i ∈ V := by
  unfold mulVec dotProduct
  apply V.sum_mem
  intro j _
  change algebraMap F R (P i j) * v j ∈ V
  rw [← Algebra.smul_def]
  exact V.smul_mem _ (h j)

theorem subspace_mul (P : Square n) (V : Submodule F R) {v : Fin n → R} (h : ∀ i, v i ∈ V)
    (i) : (v ᵥ* mat P) i ∈ V := by
  unfold vecMul dotProduct
  apply V.sum_mem
  intro j _
  change v j * algebraMap F R (P j i) ∈ V
  rw [mul_comm,← Algebra.smul_def]
  exact V.smul_mem _ (h j)

def mix (u v : Fin n → F) := bitWord u + t • bitWord v

theorem mix_change (P : Square n) (u v : Fin n → F) :
    mix (P *ᵥ u) (P *ᵥ v) = mat P *ᵥ mix u v := by
  rw [mix,mix,mulVec_add,mulVec_smul,mul_bit,mul_bit]

variable (P : Change 4) (Q : Change 5) {G : Array45} {l : Five}

def transform (P : Change 4) (Q : Change 5) (G : Array45) : Array45 :=
  fun i j => (mat P.back * Matrix.of G * mat Q.fwd) i j

theorem act_eq (G : Array45) (v : Five) :
    act (transform P Q G) v = mat P.back *ᵥ act G (mat Q.fwd *ᵥ v) := by
  change (mat P.back * Matrix.of G * mat Q.fwd) *ᵥ v =
    mat P.back *ᵥ (Matrix.of G *ᵥ (mat Q.fwd *ᵥ v))
  rw [mulVec_mulVec,mulVec_mulVec]

theorem cubics (h : ∀ i j, G i j ∈ Cubic) : ∀ i j, transform P Q G i j ∈ Cubic := by
  intro i j
  apply subspace_mul Q.fwd Cubic _ j
  intro k
  exact mul_subspace P.back Cubic (v:=fun r => G r k) (fun r => h r k) i

theorem target {c : R} (h : Target G c) : Target (transform P Q G) c := by
  intro i
  obtain ⟨w,m,e⟩ := h.lift (P.fwd.col i)
  refine ⟨mat Q.back *ᵥ w,mul_subspace Q.back H m,?_⟩
  rw [act_eq,mulVec_mulVec,inv',one_mulVec,e,mulVec_smul]
  change c • (mat P.back *ᵥ (mat P.fwd).col i) = _
  rw [← mulVec_single_one,mulVec_mulVec,inv,one_mulVec]

def FirstThree (G : Array45) :=
  ∀ i : Fin 3, act G (Pi.single i.castSucc.castSucc 1) = β • Pi.single i.castSucc 1

theorem first (m : ∀ i : Fin 3, act G (bitWord (Q.fwd.col i.castSucc.castSucc)) =
    β • bitWord (P.fwd.col i.castSucc)) : FirstThree (transform P Q G) := by
  intro i
  rw [act_eq,mulVec_single_one]
  change mat P.back *ᵥ act G (bitWord (Q.fwd.col i.castSucc.castSucc)) = _
  rw [m,mulVec_smul]
  change β • (mat P.back *ᵥ (mat P.fwd).col i.castSucc) = _
  rw [← mulVec_single_one,mulVec_mulVec,inv,one_mulVec]

theorem distinct_iff (l : Five) : ¬ Distinct l ↔ ∃ c : R, ∀ i, l i ∈ F ∙ c := by
  constructor
  · intro n
    by_cases z : ∃ i, l i ≠ 0
    · obtain ⟨i,hi⟩ := z
      refine ⟨l i,fun j => ?_⟩
      by_cases hj : l j = 0
      · rw [hj]; exact Submodule.zero_mem _
      have e : l i = l j := Classical.byContradiction fun ne => n ⟨i,j,hi,hj,ne⟩
      rw [← e]
      exact Submodule.mem_span_singleton_self _
    push Not at z
    exact ⟨0,fun i => by rw [z]; exact Submodule.zero_mem _⟩
  · rintro ⟨c,h⟩ ⟨i,j,hi,hj,ne⟩
    have e (k) (hk : l k ≠ 0) : l k = c := by
      obtain ⟨x,hx⟩ := Submodule.mem_span_singleton.mp (h k)
      rcases ResidualLine425.binary x with rfl|rfl
      · simp [hk.symm] at hx
      · simpa using hx.symm
    exact ne ((e i hi).trans (e j hj).symm)

theorem distinct (h : Distinct l) : Distinct (l ᵥ* mat Q.fwd) := by
  by_contra n
  obtain ⟨c,m⟩ := (distinct_iff _).mp n
  have k := subspace_mul Q.back (F ∙ c) m
  rw [vecMul_vecMul,inv',vecMul_one] at k
  exact (distinct_iff l).mpr ⟨c,k⟩ h

def Fits (G : Array45) (l : Five) (x y : Fin 4 → F) (u v : Fin 5 → F) :=
  act G (mix u v) = (l ⬝ᵥ (mix u v)^2) • mix x y

theorem fit {x y : Fin 4 → F} {u v : Fin 5 → F} (e : Fits G l x y u v) :
    Fits (transform P Q G) (l ᵥ* mat Q.fwd)
      (P.back *ᵥ x) (P.back *ᵥ y) (Q.back *ᵥ u) (Q.back *ᵥ v) := by
  unfold Fits at *
  rw [mix_change,mix_change,act_eq,mulVec_mulVec,inv',one_mulVec,e,mulVec_smul,mul_sq,
    dotProduct_mulVec,vecMul_vecMul,inv',vecMul_one]

end MovePencils425
end
