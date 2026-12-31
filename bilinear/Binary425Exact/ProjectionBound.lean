import Binary425Exact.NoEight
import Binary425Exact.Ordinary

/-!
# Two remaining projection cases for rank 33

No eight independent crosses exist. This gives a joint dimension
bound at every formula length and for every complete space.
At length 32 the only remaining exclusions have joint dimension
13 or 14 and sum of projection dimensions at most 14.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Projection425
open Module

theorem noEight : NoEight := PlanePairs425.noEight

theorem joint_lower {J : Type} [Fintype J] {x y : J → X} {u v : J → Y}
    (s : Spans x y u v) : 13 ≤ finrank F (joint x y u v) := by
  by_contra! lt
  obtain ⟨f,hf⟩ := extract x y u v s (n := 8) (by omega)
  exact noEight _ _ _ _ hf

theorem projection_bounds {W : Space} (c : Complete W) : 13 ≤ h W ∧ h W ≤ d W := by
  classical
  obtain ⟨b,m,sp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq F (lifts W)
  choose x y u v eq using fun i => (m i).2
  have e : b = ProductSpan425.terms x y u v := funext eq
  rw [e] at sp
  obtain ⟨s,r⟩ := FortyCost425.supported W x y u v (sp.trans c)
  obtain ⟨p,q⟩ := proj x y u v
  rw [r] at p q
  rw [p,q]
  exact ⟨joint_lower s,joint_le_total ..⟩

theorem nine {J : Type} [Fintype J]
    (a : J → L →ₗ[F] F) (b : J → R →ₗ[F] F) (p : J → Z)
    (formula : ∀ A B, A * B = ∑ t, (a t A * b t B) • p t)
    (len : Fintype.card J = 32) :
    9 ≤ size (full (cols a 0) (cols a 1)) ∧
    9 ≤ size (full (rows b 1) (rows b 0)) := by
  have lo := joint_lower (realize a b p formula)
  have hi := joint_le_total (cols a 0) (cols a 1) (rows b 1) (rows b 0)
  obtain ⟨l,r⟩ := matrix_multiplication a b p formula len
  constructor <;> omega

/-- On the remaining search space only the sum of the three
projection dimensions needs to be bounded. -/
def Narrow : Prop := ∃ W : Space, finrank F W = 12 ∧ d W ≤ 14 ∧ Complete W

theorem narrow_iff : ¬ Narrow ↔ NoSmallThirteen ∧ NoDirectFourteen := by
  constructor
  · intro a
    exact ⟨fun W k _ d c => a ⟨W,k,d,c⟩,fun W k _ d c => a ⟨W,k,d.le,c⟩⟩
  rintro ⟨seven,six⟩ ⟨W,k,u,c⟩
  obtain ⟨a,b⟩ := projection_bounds c
  by_cases e : h W = 13
  · exact seven W k e u c
  exact six W k (by omega) (by omega) c

end Projection425

namespace Binary425Exact
open Projection425

theorem exact_ranks (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    rank F = 33 ∧ rank ℤ = 33 :=
  Ordinary425.exact_ranks noEight seven six

theorem rank_eq_33_iff_projections :
    rank F = 33 ↔ NoSmallThirteen ∧ NoDirectFourteen := by
  rw [← narrow_iff]
  constructor
  · rintro e ⟨W,k,_,c⟩
    exact rank_eq_33_iff.mp e ⟨W,k,c⟩
  intro h
  obtain ⟨seven,six⟩ := narrow_iff.mp h
  exact (exact_ranks seven six).1

theorem rank_eq_32_iff_narrow : rank F = 32 ↔ Narrow := by
  have r := rank_eq_33_iff_projections.trans narrow_iff.symm
  have b := binary_bounds
  constructor
  · intro e
    by_contra k
    have := r.mpr k
    omega
  intro k
  have ne : rank F ≠ 33 := fun e => r.mp e k
  omega

end Binary425Exact
end
