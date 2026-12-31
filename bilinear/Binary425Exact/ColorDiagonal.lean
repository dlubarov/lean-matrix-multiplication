import Binary425Exact.ColorWidth
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# A projection of dimension three would be diagonal

Independent lists on both sides of a simple basis imply that the
only nonzero simple matrices in its span are the basis elements.
Subtract one lift for each such element. Every remaining contribution
to the target quotient must be in the intersection of a row space
and the corresponding column space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Color425
open Module Projection425

theorem coefficients {V : Type} [AddCommGroup V] [Module F V] {k : ℕ} {b : Fin k → V}
    (h : LinearIndependent F b) {f g : Fin k → F}
    (e : ∑ i, f i • b i = ∑ i, g i • b i) : f = g := by
  have q : ∑ i, (f i - g i) • b i = 0 := by
    simp only [sub_smul,Finset.sum_sub_distrib,e,sub_self]
  exact funext fun i => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp h (fun j => f j-g j) q i)

theorem diagonal {k : ℕ} {a : Fin k → X} {b : Fin k → Y}
    (ha : LinearIndependent F a) (hb : LinearIndependent F b) {x : X} {u : Y}
    (n : outer x u ≠ 0)
    (h : outer x u ∈ support (fun i => outer (a i) (b i))) :
    ∃ i, x = a i ∧ u = b i := by
  obtain ⟨g,e⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp h
  have nx : x ≠ 0 := by rintro rfl; exact n (by ext; simp [outer])
  obtain ⟨r,z⟩ := Function.ne_iff.mp nx
  have bin : ∀ s : F, s ≠ 0 → s = 1 := by decide
  have row_eq (j : Fin 4) : ∑ i, (g i * a i j) • b i = x j • u := by
    have y := congrArg (row j) e
    rw [map_sum] at y
    simp only [map_smul] at y
    simp only [mul_smul]
    exact y
  have nz : ∃ i, g i ≠ 0 := by
    by_contra! f
    exact n (by rw [← e]; simp [f])
  have xi (i : Fin k) (m : g i ≠ 0) : x = a i := by
    have rel (j : Fin 4) : (fun t => g t * a t j) =
        (fun t => x j * (g t * a t r)) := by
      apply coefficients hb
      rw [row_eq]
      have s := congrArg (fun v : Y => x j • v) (row_eq r)
      rw [bin _ z,one_smul,Finset.smul_sum] at s
      simp only [mul_smul] at s ⊢
      exact s.symm
    have w (j : Fin 4) : a i j = x j * a i r := by
      simpa only [bin _ m,one_mul] using congrFun (rel j) i
    have one : a i r = 1 := by
      apply bin
      intro k
      exact ha.ne_zero i (funext fun j => (w j).trans (by rw [k,mul_zero]; rfl))
    exact funext fun j => ((w j).trans (by rw [one,mul_one])).symm
  obtain ⟨i,m⟩ := nz
  refine ⟨i,xi i m,?_⟩
  have q := row_eq r
  rw [Finset.sum_eq_single i] at q
  · rw [bin _ m,← xi i m,bin _ z,one_mul,one_smul,one_smul] at q
    exact q.symm
  · intro j _ ne
    have y : g j = 0 := by
      by_contra v
      exact ne (ha.injective ((xi j v).symm.trans (xi i m)))
    rw [y,zero_mul,zero_smul]
  simp

theorem interpolate {k : ℕ} {a : Fin k → Z} (h : LinearIndependent F a) (b : Fin k → Z) :
    ∃ f : Z →ₗ[F] Z, ∀ i, f (a i) = b i := by
  have t : (combine a).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact fun _ _ e => coefficients h e
  obtain ⟨u,r⟩ := (combine a).exists_leftInverse_of_injective t
  have unit (v : Fin k → Z) (i : Fin k) : combine v (Pi.single i 1) = v i := by
    simp [combine,Pi.single_apply,ite_smul]
  refine ⟨(combine b).comp u,fun i => ?_⟩
  rw [LinearMap.comp_apply,← unit a i,← LinearMap.comp_apply u,r,LinearMap.id_apply,unit]

def fixedRow (x : X) : Y →ₗ[F] Z where
  toFun := outer x
  map_add' _ _ := by ext; simp [outer,mul_add]
  map_smul' _ _ := by ext; simp [outer,mul_left_comm]

def fixedColumn (u : Y) : X →ₗ[F] Z where
  toFun x := outer x u
  map_add' _ _ := by ext; simp [outer,add_mul]
  map_smul' _ _ := by ext; simp [outer,mul_assoc]

namespace View
variable {c : View} {W : Space}

theorem iso_factors (h : Complete W) (dim : finrank F W = 12)
    (e : finrank F (c.color W) = 3) {a : Fin 3 → X} {b : Fin 3 → Y}
    (sp : support (fun i => outer (a i) (b i)) = c.color W) :
    LinearIndependent F a ∧ LinearIndependent F b := by
  obtain ⟨x,y⟩ := widths h sp
  have lo := c.target_lower W dim
  rw [linearIndependent_iff_card_eq_finrank_span,linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin]
  change 3 = finrank F (support a) ∧ 3 = finrank F (support b)
  have u := support_le a
  have v := support_le b
  omega

end View
end Color425
end
