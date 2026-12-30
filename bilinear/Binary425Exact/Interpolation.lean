import Binary425

/-!
# Combining numerical witnesses into a polynomial witness

Choose nonzero weights that kill eleven vector moments. Multiply the
weighted partial fractions by their common denominator. Multiplying
the samples by their parameters now corresponds to multiplication by X,
for up to eleven successive powers. Evaluation at a sample with nonzero
weight detects a nonzero polynomial.
-/

noncomputable section
namespace Interpolation425
open Polynomial Module Finset
open scoped Classical

variable {K E ι : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype ι]

private def basisPoly (r : ι → K) (i : ι) :=
  ∏ j ∈ univ.erase i, (X - C (r j))

private def pack (r w u : ι → K) :=
  ∑ i, C (w i * u i) * basisPoly r i

private theorem raise (r w u : ι → K) (z : ∑ i, w i * u i = 0) :
    pack r w (fun i => r i * u i) = X * pack r w u := by
  have e (i : ι) :
      X * (C (w i * u i) * basisPoly r i) - C (w i * (r i * u i)) * basisPoly r i =
        C (w i * u i) * ∏ j, (X - C (r j)) := by
    rw [← prod_erase_mul univ (fun j => X - C (r j)) (mem_univ i)]
    unfold basisPoly
    simp only [map_mul]
    ring
  apply Eq.symm
  rw [← sub_eq_zero,pack,pack,mul_sum,← sum_sub_distrib]
  simp_rw [e]
  rw [← sum_mul,← map_sum,z,map_zero,zero_mul]

private theorem detect (r w u : ι → K) (inj : Function.Injective r) (i : ι)
    (hi : w i ≠ 0) (hu : u i ≠ 0) : pack r w u ≠ 0 := by
  suffices eval (r i) (pack r w u) ≠ 0 by
    intro h
    exact this (by rw [h,eval_zero])
  rw [pack,eval_finsetSum,sum_eq_single i]
  · rw [eval_mul,eval_C,basisPoly,eval_prod]
    refine mul_ne_zero (mul_ne_zero hi hu) (prod_ne_zero_iff.mpr ?_)
    intro j hj
    rw [eval_sub,eval_X,eval_C]
    exact sub_ne_zero.mpr (inj.ne (ne_of_mem_erase hj).symm)
  · intro j _ ne
    rw [eval_mul,basisPoly,eval_prod]
    have h : i ∈ (univ : Finset ι).erase j := mem_erase.mpr ⟨ne.symm,mem_univ _⟩
    rw [prod_eq_zero h (by rw [eval_sub,eval_X,eval_C,sub_self]),mul_zero]
  · simp

private def moments (r : ι → K) (ψ : ι → Dual K E) :
    (ι → K) →ₗ[K] (Fin 11 → Dual K E) where
  toFun w k := ∑ i, (w i * r i ^ k.val) • ψ i
  map_add' w v := by ext k x; simp [add_mul,add_smul,sum_add_distrib]
  map_smul' c w := by
    ext k x
    simp [Finset.mul_sum,mul_assoc]

private def poly (r w : ι → K) (ψ : ι → Dual K E) : E →ₗ[K] K[X] where
  toFun x := pack r w fun i => ψ i x
  map_add' x y := by simp [pack,mul_add,add_mul,sum_add_distrib]
  map_smul' c x := by
    simp only [pack,map_smul,smul_eq_mul,RingHom.id_apply,← C_mul',mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [map_mul]
    ring

/-- The same polynomial-valued functional works for every tested pair
of vectors and every exponent from 0 through 11. -/
theorem interpolate [FiniteDimensional K E] (r : ι → K) (inj : Function.Injective r)
    (ψ : ι → Dual K E) (big : finrank K (Fin 11 → Dual K E) < Fintype.card ι) :
    ∃ (F : E →ₗ[K] K[X]) (i : ι), (∀ v, ψ i v ≠ 0 → F v ≠ 0) ∧
      ∀ (v x : E) (n : ℕ), n ≤ 11 → (∀ j, ψ j x = r j ^ n * ψ j v) →
        F x = X ^ n * F v := by
  have small : (moments r ψ).ker ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rwa [finrank_pi]
  obtain ⟨w,mem,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot small
  obtain ⟨i,hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  refine ⟨poly r w ψ,i,fun v => detect r w (fun j => ψ j v) inj i hi,?_⟩
  intro v x n le eq
  have moment (k : ℕ) (hk : k < 11) : ∑ j, w j * (r j ^ k * ψ j v) = 0 := by
    have e := LinearMap.congr_fun (congrFun (LinearMap.mem_ker.mp mem) ⟨k,hk⟩) v
    simpa [moments,LinearMap.sum_apply,mul_assoc] using e
  have step (k : ℕ) (hk : k ≤ 11) :
      pack r w (fun j => r j ^ k * ψ j v) = X ^ k * poly r w ψ v := by
    induction k with
    | zero => simp [poly]
    | succ k ih =>
      simp only [pow_succ',mul_assoc]
      rw [raise r w (fun j => r j ^ k * ψ j v) (moment _ hk),ih (by omega)]
  change pack r w (fun j => ψ j x) = _
  rw [funext eq]
  exact step n le

end Interpolation425
end
