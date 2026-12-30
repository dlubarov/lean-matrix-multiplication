import Binary425Exact.Multiplier

/-!
# Cubic entries of the scaled matrix

Each product λYᵢ has degree at most four. Multiply by the two binary
left slices of row zero and read the output on that row. The two
results are Gᵢⱼ and tGᵢⱼ, so Gᵢⱼ is a polynomial of degree at most three.
This avoids having to construct dual functionals to ten right words.
-/

set_option autoImplicit false
noncomputable section
namespace Cubics425
open Binary425 BinaryGrowth425 Pencils425 Multiplier425 PolynomialLine425 ResidualWords425
open Polynomial Finset
open scoped Classical

abbrev Quartic := scaled 1 5
abbrev Cubic := scaled 1 4

theorem mul {x y : R} (hx : x ∈ H) (hy : y ∈ Cubic) : x*y ∈ Quartic := by
  obtain ⟨p,d,rfl⟩ := (polynomial (by decide : 0 < 2) _).mp hx
  obtain ⟨q,e,rfl⟩ := (polynomial (by decide : 0 < 4) _).mp hy
  exact (polynomial (by decide : 0 < 5) _).mpr
    ⟨p*q,natDegree_mul_le.trans_lt (by omega),map_mul _ _ _⟩

theorem lower {x : R} (m : x ∈ Quartic) (n : t*x ∈ Quartic) : x ∈ Cubic := by
  obtain ⟨p,d,rfl⟩ := (polynomial (by decide : 0 < 5) _).mp m
  obtain ⟨q,e,f⟩ := (polynomial (by decide : 0 < 5) _).mp n
  have eq : q = X*p := RatFunc.algebraMap_injective F (f.trans (map_mul ev X p).symm)
  refine (polynomial (by decide : 0 < 4) _).mpr ⟨p,?_,rfl⟩
  by_cases z : p = 0
  · simp [z]
  rw [eq,natDegree_X_mul z] at e
  omega

variable {J : Type} [Fintype J] {a : J → Left} {b : J → Right} {p : J → Out}
variable {u : J → R} {l : Five} {G : Array45}

omit [Fintype J] in
theorem degree (m : Model a b u l G) (lin : ∀ k, l k ∈ H) (i : Fin 4) (j : J) :
    (u * leftWord a i) j ∈ Quartic := by
  rw [← m.sq,Finset.sum_mul,Finset.sum_apply]
  apply Quartic.sum_mem
  intro k _
  rw [smul_mul_assoc,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,Pi.pow_apply]
  exact mul (lin k) (CubicWords425.sq_mul (CubicWords425.pencil _ _) (CubicWords425.pencil _ _))

theorem read (p : J → Out) (v : J → R) (hv : ∀ j, v j ∈ Quartic)
    (w : J → F) (j : Fin 5) :
    output p (bitWord w * v) (0,j) ∈ Quartic := by
  change ∑ k, algebraMap F R (p k 0 j) * (algebraMap F R (w k) * v k) ∈ Quartic
  apply Quartic.sum_mem
  intro k _
  rw [← Algebra.smul_def,← Algebra.smul_def]
  exact Quartic.smul_mem _ (Quartic.smul_mem _ (hv k))

theorem cubic (form : valid a b p) (m : Model a b u l G) (lin : ∀ k, l k ∈ H)
    (i : Fin 4) (j : Fin 5) : G i j ∈ Cubic := by
  have both (k) := read p _ (degree m lin i) (A a k 0) j
  have first (j) : output p (liftB (A a 0) 0 * rightWord b j) = t • Pi.single (0,j) 1 := by
    rw [rightWord,mixed_eq,mul_add,mul_smul_comm,map_add,map_smul,blocks form,blocks form]
    simp
  have e (k) : output p (liftB (A a k) 0 * (∑ j, G i j • rightWord b j)) (0,j) ∈ Quartic := by
    rw [m.rows]
    exact both k
  apply lower
  · simpa [mul_sum,mul_smul_comm,map_sum,map_smul,dx form,Finset.sum_apply,
      Pi.single_apply] using e 1
  · rw [mul_comm t]
    simpa [mul_sum,mul_smul_comm,map_sum,map_smul,first,Finset.sum_apply,
      Pi.single_apply] using e 0

/-- Necessary conditions for the search, valid on every available pair. -/
theorem normal (form : valid a b p) (len : Fintype.card J = 32)
    (large : Lifts425.Large a b) :
    ∃ (u : Lifts425.ListOf a b → R) (l : Five) (G : Array45),
      Model (Lifts425.left a b) (Lifts425.right a b) u l G ∧
      (∀ j, l j ∈ H) ∧ Distinct l ∧ (∀ i j, G i j ∈ Cubic) ∧
      Target G β ∧ Target G (t*β) := by
  obtain ⟨u,l,G,nz,sq,rows⟩ := Squares425.multiplier form len large
  have m : Model (Lifts425.left a b) (Lifts425.right a b) u l G := ⟨nz,sq,rows⟩
  have ext := Lifts425.valid_lifts form
  obtain ⟨v,q,M,h,lin,dist,t₁,t₂⟩ := m.normalize ext (Lifts425.active_lifts form len)
  exact ⟨v,q,M,h,lin,dist,cubic ext h lin,t₁,t₂⟩

end Cubics425
end
