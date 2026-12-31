import Binary425Exact.PlaneBranches

/-!
# Equations for membership in the private subspace

If the first four rectangles span at least 14 dimensions, at most
two linear equations cut out the span of the four private functionals
inside the annihilator. Only their values on the supplied generators
are needed. This argument also works with any number of equations.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

theorem equations_aux {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {A U : Submodule K V} (le : U ≤ A) {d : ℕ}
    (hi : finrank K A ≤ finrank K U + d) :
    ∃ f : V →ₗ[K] Fin d → K, ∀ x ∈ A, f x = 0 → x ∈ U := by
  let q := U.mkQ.domRestrict A
  have e : q.ker.map A.subtype = U := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      have h : x.val ∈ U.mkQ.ker := m
      rwa [Submodule.ker_mkQ] at h
    intro h
    refine ⟨⟨_,le h⟩,?_,rfl⟩
    change y ∈ U.mkQ.ker
    rwa [Submodule.ker_mkQ]
  have dim : finrank K q.range ≤ finrank K (Fin d → K) := by
    have b := q.finrank_range_add_finrank_ker
    rw [← Submodule.finrank_map_subtype_eq A,e] at b
    simp only [finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨g,k⟩ := finrank_le_iff_exists_linearMap.mp dim
  obtain ⟨f,u⟩ := (g.comp q.rangeRestrict).exists_extend
  refine ⟨f,fun x a b => ?_⟩
  let y : A := ⟨x,a⟩
  have z : g (q.rangeRestrict y) = g 0 := by
    rw [map_zero,← LinearMap.comp_apply,← u]
    exact b
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val (k z))

theorem Extra.equations {s : List Code} (v : Extra s) {d : ℕ} (hi : 16 ≤ rank s + d) :
    ∃ f : Dual F Z →ₗ[F] Fin d → F, ∀ x, Vanishes s x → f x = 0 → x ∈ v.core := by
  have h := dimension (s := s)
  have k := v.core_dim
  obtain ⟨g,u⟩ := equations_aux v.core_le (d := d) (by omega)
  exact ⟨g,fun x t => u x (dual_mem.mpr t)⟩

theorem equation (f : Dual F Z →ₗ[F] F) (l : List ℕ) :
    ∃ c < 2^l.length, ∀ x, odd l.length c x = false ↔ f (linear (reduce l x)) = 0 := by
  induction l with
  | nil => exact ⟨0,by decide,fun x => iff_of_true rfl (by rw [reduce,linear_zero,map_zero])⟩
  | cons a l ih =>
    obtain ⟨c,cl,t⟩ := ih
    let d := if f (linear a) = 0 then 0 else 1
    have small : d = 0 ∨ d = 1 := by unfold d; split <;> simp
    refine ⟨2*c+d,by rw [List.length_cons,pow_succ]; omega,fun x => ?_⟩
    have high : (2*c+d) >>> 1 = c := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [List.length_cons,odd,high,reduce,linear_add,map_add]
    have z : (2*c+d).testBit 0 = false ↔ f (linear a) = 0 := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      unfold d
      split <;> simp [*]
    cases e : x.testBit 0
    · simp [linear_zero,t]
    have bin : ∀ u w : F, u + w = 0 ↔ (u = 0 ↔ w = 0) := by decide +kernel
    simp only [Bool.and_true,↓reduceIte,bin]
    have g := t (x >>> 1)
    rw [← z,← g]
    cases (2*c+d).testBit 0 <;> cases odd l.length c (x >>> 1) <;> decide

end PlanePairs425
end
