import Binary425
import Mathlib.RingTheory.Polynomial.Basic

/-!
# A rational line containing several independent polynomial vectors

On a line over F₂(t), every nonzero coordinate projection is injective.
Take the ideal of all values of one such coordinate on polynomial vectors
in the line. A vector attaining its generator divides all the others.
If the binary span of the cubics has dimension at least three, every
entry of this generator has degree at most one.
-/

noncomputable section
namespace PolynomialLine425
open Binary425 Polynomial Module Submodule.IsPrincipal

variable {J : Type} {L : Submodule R (J → R)} {U : Submodule F (J → R)}

def scaled (d : R) (n : ℕ) : Submodule F R :=
  (degreeLT F n).map ((LinearMap.mul F R d).comp (IsScalarTower.toAlgHom F F[X] R).toLinearMap)

theorem representation (d : R) {n : ℕ} (pos : 0 < n) (z : R) :
    z ∈ scaled d n ↔ ∃ p : F[X], p.natDegree < n ∧ d * ev p = z := by
  have e (p : F[X]) : p ∈ degreeLT F n ↔ p.natDegree < n := by
    by_cases h : p = 0
    · simp [h,pos]
    rw [mem_degreeLT,← natDegree_lt_iff_degree_lt h]
  exact exists_congr fun p => and_congr_left' (e p)

theorem polynomial {n : ℕ} (pos : 0 < n) (z : R) :
    z ∈ scaled 1 n ↔ ∃ p : F[X], p.natDegree < n ∧ ev p = z := by
  simp only [representation _ pos,one_mul]

private instance degFinite (n : ℕ) : FiniteDimensional F (degreeLT F n) :=
  FiniteDimensional.of_injective _ (degreeLTEquiv F n).injective

instance finite (d : R) (n : ℕ) : FiniteDimensional F (scaled d n) := by
  unfold scaled
  infer_instance

theorem bound (d : R) (n : ℕ) : finrank F (scaled d n) ≤ n := by
  apply (Submodule.finrank_map_le _ _).trans
  rw [(degreeLTEquiv F n).finrank_eq,finrank_pi,Fintype.card_fin]

theorem projection (line : finrank R L = 1) (j : J)
    (vis : ∃ v ∈ L, v j ≠ 0) (u v : J → R) (hu : u ∈ L) (hv : v ∈ L)
    (e : u j = v j) : u = v := by
  obtain ⟨w,m,nz⟩ := vis
  have ne : (⟨w,m⟩ : L) ≠ 0 := fun h => nz (congrFun (congrArg Subtype.val h) j)
  have top := (finrank_eq_one_iff_of_ne_zero _ ne).mp line
  have all (z : J → R) (h : z ∈ L) : ∃ c : R, c • w = z := by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
      (show (⟨z,h⟩ : L) ∈ R ∙ (⟨w,m⟩ : L) by rw [top]; exact Submodule.mem_top)
    exact ⟨c,congrArg Subtype.val hc⟩
  obtain ⟨c,rfl⟩ := all u hu
  obtain ⟨d,rfl⟩ := all v hv
  rw [show c = d from mul_right_cancel₀ nz e]

theorem estimate (line : finrank R L = 1) (sub : U ≤ L.restrictScalars F)
    {j : J} (vis : ∃ v ∈ L, v j ≠ 0) (d : R) (n : ℕ)
    (small : ∀ w ∈ U, w j ∈ scaled d n) : finrank F U ≤ n := by
  let f : U →ₗ[F] scaled d n :=
    ((LinearMap.proj j).domRestrict U).codRestrict _ (fun w => small w w.property)
  refine le_trans (LinearMap.finrank_le_finrank_of_injective (f:=f) ?_) (bound d n)
  intro u v h
  exact Subtype.ext (projection line j vis _ _ (sub u.property) (sub v.property)
    (congrArg Subtype.val h))

def integral (L : Submodule R (J → R)) (j : J) : Ideal F[X] where
  carrier := {p | ∃ g ∈ L, g j = ev p ∧ ∀ i, ∃ q, ev q = g i}
  zero_mem' := ⟨0,L.zero_mem,(map_zero ev).symm,fun _ => ⟨0,map_zero ev⟩⟩
  add_mem' := by
    rintro p q ⟨g,hg,eg,ig⟩ ⟨h,hh,eh,ih⟩
    refine ⟨g+h,L.add_mem hg hh,by rw [Pi.add_apply,eg,eh,map_add],fun i => ?_⟩
    obtain ⟨a,rfl'⟩ := ig i
    obtain ⟨b,eq⟩ := ih i
    exact ⟨a+b,by rw [map_add,rfl',eq,Pi.add_apply]⟩
  smul_mem' := by
    rintro c p ⟨g,hg,eg,ig⟩
    refine ⟨ev c • g,L.smul_mem _ hg,by rw [Pi.smul_apply,smul_eq_mul,eg,smul_eq_mul,map_mul],
      fun i => ?_⟩
    obtain ⟨a,e⟩ := ig i
    exact ⟨c*a,by rw [map_mul,e,Pi.smul_apply,smul_eq_mul]⟩

/-- A polynomial generator, with polynomial multipliers for all integral words. -/
theorem principal (line : finrank R L = 1) {j : J} (vis : ∃ v ∈ L, v j ≠ 0) :
    ∃ g ∈ L, (∀ i, ∃ p, ev p = g i) ∧ ∀ w ∈ L, (∀ i, ∃ q, ev q = w i) →
      ∃ c : F[X], ev c • g = w := by
  obtain ⟨g,m,e,int⟩ := generator_mem (integral L j)
  refine ⟨g,m,int,fun w mw iw => ?_⟩
  obtain ⟨p,hp⟩ := iw j
  obtain ⟨c,hc⟩ := (mem_iff_eq_smul_generator (integral L j)).mp
    (show p ∈ integral L j from ⟨w,mw,hp.symm,iw⟩)
  refine ⟨c,projection line j vis _ _ (L.smul_mem _ m) mw ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,e,← map_mul,← hp,hc,smul_eq_mul]

/-- Three independent cubics on a line force a linear generator. -/
theorem linear (line : finrank R L = 1) (sub : U ≤ L.restrictScalars F)
    (many : 3 ≤ finrank F U) (cubic : ∀ w ∈ U, ∀ i, w i ∈ scaled 1 4) :
    ∃ g ∈ L, g ≠ 0 ∧ (∀ i, g i ∈ scaled 1 2) ∧
      ∀ w ∈ U, ∃ c : F[X], ev c • g = w := by
  have un : U ≠ ⊥ := by intro h; rw [h,finrank_bot] at many; omega
  obtain ⟨u,hu,nu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot un
  obtain ⟨j,nj⟩ := Function.ne_iff.mp nu
  obtain ⟨g,m,int,fac⟩ := principal line (j:=j) ⟨u,sub hu,nj⟩
  have factors (w) (hw : w ∈ U) : ∃ c : F[X], ev c • g = w := by
    apply fac w (sub hw)
    intro i
    obtain ⟨p,_,e⟩ := (polynomial (by decide : 0 < 4) _).mp (cubic w hw i)
    exact ⟨p,e⟩
  have ng : g ≠ 0 := by
    obtain ⟨c,e⟩ := factors _ hu
    exact fun h => nu (e.symm.trans (by rw [h,smul_zero]))
  refine ⟨g,m,ng,fun i => ?_,factors⟩
  obtain ⟨p,ep⟩ := int i
  by_cases lo : p.natDegree < 2
  · exact (polynomial (by decide : 0 < 2) _).mpr ⟨p,lo,ep⟩
  have np : p ≠ 0 := fun h => lo (by simp [h])
  have vis : ∃ v ∈ L, v i ≠ 0 := ⟨g,m,by rw [← ep]; exact RatFunc.algebraMap_ne_zero np⟩
  suffices finrank F U ≤ 2 by omega
  apply estimate line sub vis (g i)
  intro w hw
  obtain ⟨c,ec⟩ := factors w hw
  obtain ⟨q,dq,eq⟩ := (polynomial (by decide : 0 < 4) _).mp (cubic w hw i)
  have e : g i * ev c = w i := by rw [mul_comm]; exact congrFun ec i
  have mul : p*c = q := by
    apply RatFunc.algebraMap_injective F
    rw [map_mul,ep,eq,e]
  refine (representation _ (by decide : 0 < 2) _).mpr ⟨c,?_,e⟩
  by_cases nc : c = 0
  · simp [nc]
  rw [← mul,natDegree_mul np nc] at dq
  omega

end PolynomialLine425
end
