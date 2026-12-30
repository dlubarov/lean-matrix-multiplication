import Binary425Exact.Cubics
import Binary425Exact.Small

/-!
# Three independent targets already have binary preimages

For preimages A and J of βI and tβI with entries of degree at most
one, the columns of tA − J lie on the kernel line. Taking degree four
in their two by two minors shows that the linear coefficients of A
have rank at most one. Eliminate a single pivot to get three binary
preimages and independent target vectors.
-/

set_option autoImplicit false
noncomputable section
namespace ThreeTargets425
open Binary425 BinaryGrowth425 Pencils425 ResidualWords425 PolynomialLine425
open Polynomial Finset Module
open scoped Classical

variable {G : Array45}

theorem lift {c : R} (h : Target G c) :
    ∃ P : Fin 4 → Fin 5 → F[X], (∀ i j, (P i j).natDegree ≤ 1) ∧
      ∀ i, act G (ev ∘ P i) = c • Pi.single i 1 := by
  choose w m e using h
  choose P d f using fun i j => (polynomial (by decide : 0 < 2) _).mp (m i j)
  exact ⟨P,fun i j => Nat.le_of_lt_succ (d i j),fun i =>
    (congrArg (act G) (funext (f i))).trans (e i)⟩

theorem leading (P Q : Fin 4 → Fin 5 → F[X])
    (dp : ∀ i j, (P i j).natDegree ≤ 1) (dq : ∀ i j, (Q i j).natDegree ≤ 1)
    (ph : ∀ i, act G (ev ∘ P i) = β • Pi.single i 1)
    (qh : ∀ i, act G (ev ∘ Q i) = (t*β) • Pi.single i 1)
    (dim : finrank R (act G).ker = 1) (i k : Fin 4) (j l : Fin 5) :
    (P i j).coeff 1 * (P k l).coeff 1 = (P k j).coeff 1 * (P i l).coeff 1 := by
  let W := fun i j => X * P i j - Q i j
  have mem (i) : (ev ∘ W i) ∈ (act G).ker := by
    have id : ev ∘ W i = t • (ev ∘ P i) - ev ∘ Q i := by
      funext j
      simp [W,t]
    rw [LinearMap.mem_ker,id,map_sub,map_smul,ph,qh,smul_smul,sub_self]
  have e : W i j * W k l = W k j * W i l := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul,map_mul]
    exact Small425.det dim (mem i) (mem k) j l
  have d (i j) : (W i j).natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le _ ((dq i j).trans (by decide))
    exact natDegree_mul_le.trans (by rw [natDegree_X]; have := dp i j; omega)
  have top (i j) : (W i j).coeff 2 = (P i j).coeff 1 := by
    unfold W
    rw [coeff_sub,coeff_X_mul,
      coeff_eq_zero_of_natDegree_lt (show (Q i j).natDegree < 2 from Nat.lt_succ_of_le (dq i j)),
      sub_zero]
  have f := congrArg (fun p => p.coeff (2+2)) e
  rw [coeff_mul_add_eq_of_natDegree_le (d i j) (d k l),
    coeff_mul_add_eq_of_natDegree_le (d k j) (d i l),top,top,top,top] at f
  exact f

theorem factor (B : Fin 4 → Fin 5 → F)
    (eq : ∀ i k j l, B i j * B k l = B k j * B i l) :
    ∃ (n : Fin 4) (v : Bits), ∀ i j, B i j = v i * B n j := by
  by_cases h : ∃ n k, B n k = 1
  · obtain ⟨n,k,hk⟩ := h
    exact ⟨n,fun i => B i k,fun i j => by simpa [hk,mul_comm] using eq i n j k⟩
  push Not at h
  exact ⟨0,0,fun i j => by rw [Pi.zero_apply,zero_mul]; exact (ResidualLine425.binary _).resolve_right (h i j)⟩

def basis3 (n : Fin 4) (v : Bits) (i : Fin 3) : Bits :=
  Pi.single (n.succAbove i) 1 - v (n.succAbove i) • Pi.single n 1

theorem independent (n : Fin 4) (v : Bits) : LinearIndependent F (basis3 n v) := by
  rw [Fintype.linearIndependent_iff]
  intro g e i
  have h := congrFun e (n.succAbove i)
  simpa [Finset.sum_apply,basis3,Pi.single_apply,Fin.succAbove_ne,Fin.succAbove_right_inj] using h

theorem three (h : Target G β) (k : Target G (t*β)) :
    ∃ (z : Fin 3 → Bits) (w : Fin 3 → Fin 5 → F), LinearIndependent F z ∧
      ∀ i, act G (bitWord (w i)) = β • bitWord (z i) := by
  obtain ⟨P,dp,ph⟩ := lift h
  obtain ⟨Q,dq,qh⟩ := lift k
  obtain ⟨n,v,e⟩ := factor (fun i j => (P i j).coeff 1)
    (leading P Q dp dq ph qh (h.kernel t_valid))
  let w i j := (P i j).coeff 0 - v i * (P n j).coeff 0
  have ew (i) : bitWord (w i) =
      (ev ∘ P i) - algebraMap F R (v i) • (ev ∘ P n) := by
    funext j
    change algebraMap F R (w i j) = ev (P i j) - algebraMap F R (v i) * ev (P n j)
    have expand (r) : ev (P r j) = algebraMap F R ((P r j).coeff 1) * t +
        algebraMap F R ((P r j).coeff 0) := by
      conv => lhs; rw [eq_X_add_C_of_natDegree_le_one (dp r j)]
      rw [map_add,map_mul,CubicWords425.constant,CubicWords425.constant,t]
    rw [expand,expand,e i j,map_mul]
    simp only [w,map_sub,map_mul]
    ring
  refine ⟨basis3 n v,fun i => w (n.succAbove i),independent n v,fun i => ?_⟩
  rw [ew,map_sub,map_smul,ph,ph]
  funext r
  simp only [basis3,bitWord,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_sub,map_mul,
    Pi.single_apply,mul_sub]
  have bit (x y : Fin 4) : algebraMap F R (if x = y then 1 else 0) =
      if x = y then 1 else 0 := by split <;> simp
  simp only [bit]
  ring

end ThreeTargets425
end
