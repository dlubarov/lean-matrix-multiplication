module

public import Minors.Groups
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.Cofinite

/-! Good specializations over an infinite field. We avoid zero sets of nonzero polynomials
simultaneously for all gates, outputs and subsets of gates. -/
@[expose] public section

namespace Minors
open Module Submodule MvPolynomial Filter
noncomputable section
variable {F V ι J : Type} [Field F] [AddCommGroup V] [Module F V]

lemma generic_linear [Infinite F] (s : Finset (Dual F V)) :
    ∃ z : V, ∀ f ∈ s, f z = 0 → f = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert f s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases h : f = 0
    · exact ⟨x,by simpa [h] using hx⟩
    obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
      by_contra! hn; exact h (LinearMap.ext hn)
    have good : ∀ᶠ t : F in cofinite, ∀ g ∈ insert f s, g (x + t • y) = 0 → g = 0 := by
      apply (Filter.eventually_all_finset _).mpr
      intro g hg
      by_cases gy : g y = 0
      · have gs := (Finset.mem_insert.mp hg).resolve_left (fun he => hy (he ▸ gy))
        exact Eventually.of_forall fun t ht => hx g gs (by simpa [gy] using ht)
      filter_upwards [eventually_cofinite_ne (-g x / g y)] with t ht hzero
      simp only [map_add, map_smul, smul_eq_mul] at hzero
      exact False.elim (ht ((eq_div_iff gy).mpr (by linear_combination hzero)))
    obtain ⟨t,ht⟩ := good.exists
    exact ⟨_,ht⟩


variable {D U : Type} [AddCommGroup U] [Module F U]

lemma generic_eval [Infinite F] (s : Finset (MvPolynomial D F)) :
    ∃ t : D → F, ∀ p ∈ s, eval t p = 0 → p = 0 := by
  classical
  let S := s.erase 0
  have nz : ∏ p ∈ S, p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (Finset.mem_erase.mp hp).1)
  by_contra! h
  apply nz
  apply MvPolynomial.funext
  intro t
  obtain ⟨p,hp,he,hn⟩ := h t
  rw [map_zero,map_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hn,hp⟩) he

variable [Fintype D]

/-- An affine family of linear substitutions. -/
def pencil (B : V →ₗ[F] U) (M : D → V →ₗ[F] U) (t : D → F) : V →ₗ[F] U :=
  B + ∑ a, t a • M a

def pol (B : V →ₗ[F] U) (M : D → V →ₗ[F] U) (z : V) (f : Dual F U) :
    MvPolynomial D F := C (f (B z)) + ∑ a, X a * C (f (M a z))

lemma pol_eval (B : V →ₗ[F] U) (M : D → V →ₗ[F] U) (z : V) (f : Dual F U)
    (t : D → F) : eval t (pol B M z f) = f (pencil B M t z) := by
  simp [pol,pencil,LinearMap.sum_apply]

lemma pol_deriv (B : V →ₗ[F] U) (M : D → V →ₗ[F] U) (z : V) (f : Dual F U)
    (a : D) : pderiv a (pol B M z f) = C (f (M a z)) := by
  classical
  simp [pol,Pi.single_apply]

def chunk (f g : ι → Dual F U) (c : ι → F) (s : Finset ι) : U × U → F :=
  ∑ i ∈ s, c i • quad (f i) (g i)

def restrictPair (L : V →ₗ[F] U) : (U × U → F) →ₗ[F] (V × V → F) :=
  LinearMap.funLeft F F (fun x => (L x.1,L x.2))

lemma chunk_eval (f g : ι → Dual F U) (c : ι → F) (s : Finset ι) (x y : U) :
    chunk f g c s (x,y) = ∑ i ∈ s, c i * (f i x * g i y + g i x * f i y) := by
  simp [chunk,Finset.sum_apply,quad]

/-- A single parameter value detects vanishing of the entire restricted
bilinear form for each partial output. Differentiate that identity. -/
lemma choose_parameter [Infinite F] [Fintype ι] [Fintype J]
    (B : V →ₗ[F] U) (M : D → V →ₗ[F] U) (f g : ι → Dual F U) (c : J → ι → F) :
    ∃ t : D → F, ∀ j s, restrictPair (pencil B M t) (chunk f g (c j) s) = 0 →
      ∀ a x y, chunk f g (c j) s (pencil B M t x, M a y) +
        chunk f g (c j) s (pencil B M t y, M a x) = 0 := by
  classical
  let P (k : J × Finset ι) (x y : V) := ∑ i ∈ k.2, C (c k.1 i) *
    (pol B M x (f i) * pol B M y (g i) + pol B M x (g i) * pol B M y (f i))
  have witness (k) : ∃ x y, P k x y = 0 → ∀ u v, P k u v = 0 := by
    by_cases h : ∀ u v, P k u v = 0
    · exact ⟨0,0,fun _ => h⟩
    push Not at h
    obtain ⟨x,y,hxy⟩ := h
    exact ⟨x,y,fun h => (hxy h).elim⟩
  choose x y xy using witness
  obtain ⟨t,ht⟩ := generic_eval (Finset.univ.image fun k => P k (x k) (y k))
  refine ⟨t,?_⟩
  intro j s h a u v
  have zero : P (j,s) u v = 0 := by
    apply xy
    apply ht _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j,s)))
    have e := congrFun h (x (j,s), y (j,s))
    change chunk f g (c j) s (pencil B M t (x (j,s)),pencil B M t (y (j,s))) = 0 at e
    simpa [P,pol_eval,chunk_eval] using e
  have eq := congrArg (fun p => eval t (pderiv a p)) zero
  simp only [P,map_sum,pderiv_mul,pderiv_C,zero_mul,zero_add,pol_deriv,map_add,map_mul,
    eval_C,pol_eval,map_zero] at eq
  rw [chunk_eval,chunk_eval,← Finset.sum_add_distrib,← eq]
  apply Finset.sum_congr rfl
  intro i _
  ring
