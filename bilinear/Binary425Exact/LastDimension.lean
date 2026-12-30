import Binary425
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Restriction to the rank-one positions

On the complement of I, squaring each of the Y words just rescales
the entries by a common, nonvanishing diagonal. The circuit argument
in circuits.md supplies the two hypotheses about the relation map R.
This file proves the resulting dimension obstruction.
-/

set_option autoImplicit false
namespace LastDimension425
open Module Binary425.Growth

variable {K J U : Type} [Field K] [Fintype J] [AddCommGroup U] [Module K U]

section Pencil
open Binary425 Matrix Polynomial
variable {m n : Type} [Fintype m] [Fintype n]

/-- A polynomial family of columns spanning all target coordinates at
zero also spans them over the rational function field. The hypothesis is
injectivity on combinations of rows, as in Section 14 of the draft. -/
theorem specialize (M : Matrix m n (Polynomial F))
    (h : Function.Injective (fun x => x ᵥ* M.map constantCoeff)) :
    Function.Surjective (M.map ev).mulVec := by
  classical
  let A := M.map constantCoeff
  have on : Function.Surjective A.mulVec := by
    apply mulVec_surjective_iff_rank_eq_card.mpr
    rw [← finrank_span_range_row]
    exact finrank_span_eq_card (vecMul_injective_iff.mp h)
  choose s hs using fun j : m => on (Pi.single j 1)
  let B : Matrix n m (Polynomial F) := Matrix.of fun i j => C (s j i)
  have id : (M * B).map constantCoeff = 1 := by
    rw [Matrix.map_mul]
    ext i j
    change (A * B.map constantCoeff) i j = _
    have he := congrFun (hs j) i
    change ∑ k, A i k * s j k = _ at he
    simpa [Matrix.mul_apply,B,Matrix.one_apply,Pi.single_apply] using he
  have nz : (M * B).det ≠ 0 := by
    intro z
    have bad : constantCoeff (M * B).det = ((M * B).map constantCoeff).det :=
      constantCoeff.map_det (M * B)
    rw [id,z,map_zero,det_one] at bad
    exact zero_ne_one bad
  have nz' : IsUnit ((M * B).map ev) := by
    have map : ev (M * B).det = ((M * B).map ev).det := ev.map_det (M * B)
    rw [Matrix.isUnit_iff_isUnit_det,← map,isUnit_iff_ne_zero]
    intro z
    apply nz
    exact RatFunc.algebraMap_injective F (z.trans (map_zero ev).symm)
  rw [Matrix.map_mul] at nz'
  intro y
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr nz' y
  exact ⟨B.map ev *ᵥ x, (mulVec_mulVec x _ _).trans hx⟩

omit [Fintype J] in
/-- Use the preceding specialization to supply the relation coverage
hypothesis of the final dimension argument from a family of words. -/
theorem cover {S T : Submodule R (J → R)}
    (L : (J → R) →ₗ[R] (m → R)) (M : Matrix m n (Polynomial F))
    (h : Function.Injective (fun x => x ᵥ* M.map constantCoeff))
    (w : n → J → R) (mem : ∀ j, w j ∈ S ⊓ T)
    (eq : ∀ i j, L (w j) i = ev (M i j)) :
    S.map L ≤ (S ⊓ T : Submodule R (J → R)).map L := by
  intro y _
  obtain ⟨a,ha⟩ := specialize M h y
  refine Submodule.mem_map.mpr ⟨∑ j, a j • w j,?_,?_⟩
  · exact (S ⊓ T : Submodule R (J → R)).sum_mem
      (fun j _ => (S ⊓ T : Submodule R (J → R)).smul_mem _ (mem j))
  · rw [map_sum,← ha]
    ext i
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq,Matrix.mulVec,
      dotProduct,Matrix.map_apply]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
end Pencil

def supported (I : J → Prop) : Submodule K (J → K) where
  carrier := {x | ∀ j, ¬ I j → x j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    exact (congrArg₂ (· + ·) (hx j hj) (hy j hj)).trans (zero_add _)
  smul_mem' := by
    intro c x hx j hj
    exact (congrArg (c * ·) (hx j hj)).trans (mul_zero _)

theorem supported_size (I : J → Prop) [DecidablePred I] :
    Fintype.card {j // I j} ≤ finrank K (supported (K:=K) I) := by
  let f : supported (K:=K) I →ₗ[K] ({j // I j} → K) :=
    { toFun := fun v j => v.val j.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have sur : Function.Surjective f := by
    intro w
    let v : J → K := fun j => if h : I j then w ⟨j,h⟩ else 0
    have hv : v ∈ supported (K:=K) I := by
      intro j hj
      simp [v,hj]
    refine ⟨⟨v,hv⟩,?_⟩
    ext j
    change v j.val = w j
    simp [v,j.property]
  have bound := LinearMap.finrank_le_finrank_of_surjective sur
  rw [finrank_pi] at bound
  exact bound

omit [Fintype J] in
theorem fill {S H T : Submodule K (J → K)} (R : (J → K) →ₗ[K] U)
    (h : H ≤ T) (relations : S ⊓ R.ker ≤ H)
    (hit : S.map R ≤ (S ⊓ T : Submodule K (J → K)).map R) :
    S ≤ T := by
  intro x hx
  obtain ⟨y,hy,eq⟩ := Submodule.mem_map.mp (hit (Submodule.mem_map.mpr ⟨x,hx,rfl⟩))
  have m : x - y ∈ H := relations ⟨S.sub_mem hx hy.1, LinearMap.mem_ker.mpr
    (by rw [map_sub,eq,sub_self])⟩
  simpa using T.add_mem (h m) hy.2

def diagonal (v : J → K) : (J → K) →ₗ[K] (J → K) where
  toFun := fun x j => v j * x j
  map_add' := by intro x y; ext; exact mul_add _ _ _
  map_smul' := by intro c x; ext; exact mul_left_comm _ _ _

/-- A dimension inequality valid for general fields and arbitrary lengths. -/
theorem restrict {I : J → Prop} [DecidablePred I]
    {D T : Submodule K (J → K)} (v : J → K) (nz : ∀ j, ¬ I j → v j ≠ 0)
    (allWords : supported (K:=K) I ≤ T) (scale : D.map (diagonal v) ≤ T) :
    Fintype.card {j // I j} + finrank K D ≤
      finrank K T + finrank K (D ⊓ T : Submodule K (J → K)) := by
  let S := supported (K:=K) I
  have pre : S.comap (diagonal v) ≤ T := by
    intro x hx
    apply allWords
    intro j hj
    have h : v j * x j = 0 := hx j hj
    exact (mul_eq_zero.mp h).resolve_left (nz j hj)
  have le := Submodule.finrank_mono (sup_le allWords scale)
  have le' := Submodule.finrank_mono (inf_le_inf_left D pre)
  have dim := increment S D (diagonal v)
  have card : Fintype.card {j // I j} ≤ finrank K S := supported_size I
  dsimp only [S] at dim le' card
  omega

/-- The last step for 4-by-2 by 2-by-5. D is the span of the twenty
products Y_i C_j and T the second product. The rows of R are the
dependencies of the wedge rows on I. The second circuit hypothesis
states that the images are covered by words in T supported on I. -/
theorem last {I : J → Prop} [DecidablePred I]
    {D T H : Submodule K (J → K)}
    (Y : Fin 4 → J → K) (C : Fin 5 → J → K)
    (gen : D = Submodule.span K (Set.range
      (fun p : Fin 4 × Fin 5 => fun j => Y p.1 j * C p.2 j)))
    (sq : ∀ i l, (fun j => Y i j ^ 2 * C l j) ∈ T)
    (binary : ∀ j, ¬ I j → ∃ b : K, b ≠ 0 ∧ ∀ i, Y i j ^ 2 = b * Y i j)
    (R : (J → K) →ₗ[K] U) (h : H ≤ T)
    (relations : supported I ⊓ R.ker ≤ H)
    (hit : (supported I).map R ≤ (supported I ⊓ T : Submodule K (J → K)).map R)
    (d : finrank K D = 12) (t : finrank K T ≤ 21)
    (small : finrank K (D ⊓ T : Submodule K (J → K)) ≤ 1) :
    Fintype.card {j // I j} ≤ 10 := by
  have exists_v (j : J) : ∃ b : K, ¬ I j → b ≠ 0 ∧ ∀ i, Y i j ^ 2 = b * Y i j := by
    by_cases hj : I j
    · exact ⟨1,fun n => False.elim (n hj)⟩
    · obtain ⟨b,hb⟩ := binary j hj
      exact ⟨b, fun _ => hb⟩
  choose v hv using exists_v
  have full := fill R h relations hit
  have scale : D.map (diagonal v) ≤ T := by
    apply Submodule.map_le_iff_le_comap.mpr
    rw [gen]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,l⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    let w : J → K := fun j => Y i j ^ 2 * C l j
    have hw : diagonal v (fun j => Y i j * C l j) - w ∈ supported I := by
      intro j hj
      change v j * (Y i j * C l j) - Y i j ^ 2 * C l j = 0
      rw [(hv j hj).2 i,mul_assoc,sub_self]
    have one : w ∈ T := sq i l
    simpa only [sub_add_cancel] using T.add_mem (full hw) one
  have := restrict v (fun j hj => (hv j hj).1) full scale
  omega

end LastDimension425
