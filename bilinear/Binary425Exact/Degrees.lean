import Binary425Exact.Shifts

/-!
# Counting leading degrees of subspaces of univariate polynomials

Cutting by a nonzero coefficient functional drops the dimension by one.
Thus a finite dimensional space admits a list of as many distinct leading
degrees as its dimension, and no list can be longer.
-/

noncomputable section
namespace Degrees425
open Polynomial Module Finset Shifts425

variable {K : Type} [Field K]

def occurs (V : Submodule K K[X]) (n : ℕ) : Prop :=
  ∃ f ∈ V, f ≠ 0 ∧ f.natDegree = n

private def cut (V : Submodule K K[X]) (n : ℕ) : Submodule K K[X] :=
  ((lcoeff K n).domRestrict V).ker.map V.subtype

private theorem cut_le (V : Submodule K K[X]) (n : ℕ) : cut V n ≤ V :=
  fun _ ⟨x,_,e⟩ => e ▸ x.property

private theorem inside (V : Submodule K K[X]) (n : ℕ) (f : K[X]) :
    f ∈ cut V n ↔ f ∈ V ∧ f.coeff n = 0 := by
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨x.property,h⟩
  · rintro ⟨h,z⟩
    exact ⟨⟨f,h⟩,z,rfl⟩

private theorem dim_cut (V : Submodule K K[X]) [FiniteDimensional K V]
    (n : ℕ) (h : occurs V n) :
    finrank K (cut V n) + 1 = finrank K V := by
  obtain ⟨f,m,nz,rfl⟩ := h
  unfold cut
  rw [Submodule.finrank_map_subtype_eq]
  apply Module.Dual.finrank_ker_add_one_of_ne_zero
  intro e
  have t : f.coeff f.natDegree = 0 := LinearMap.congr_fun e ⟨f,m⟩
  exact leadingCoeff_ne_zero.mpr nz (coeff_natDegree.symm.trans t)

private theorem attain (V : Submodule K K[X]) [FiniteDimensional K V] :
    ∃ s : Finset ℕ, #s = finrank K V ∧ ∀ n ∈ s, occurs V n := by
  suffices ∀ b : ℕ, ∀ W : Submodule K K[X], ∀ [FiniteDimensional K W],
      finrank K W ≤ b → ∃ s : Finset ℕ, #s = finrank K W ∧ ∀ n ∈ s, occurs W n from
    this _ V le_rfl
  intro b
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro W inst le
    by_cases z : finrank K W = 0
    · exact ⟨∅,by simp [z],by simp⟩
    have pos := finrank_pos_iff.mp (Nat.pos_of_ne_zero z)
    obtain ⟨f,nz⟩ := exists_ne (0 : W)
    have nz' : (f : K[X]) ≠ 0 := fun h => nz (Subtype.ext h)
    let n := (f : K[X]).natDegree
    have yes : occurs W n := ⟨f,f.property,nz',rfl⟩
    have dim := dim_cut W n yes
    have := Submodule.finiteDimensional_of_le (cut_le W n)
    obtain ⟨s,card,ok⟩ := ih (finrank K (cut W n)) (by omega) (cut W n) le_rfl
    have fresh : n ∉ s := by
      intro a
      obtain ⟨g,m,ng,e⟩ := ok n a
      have t := ((inside _ _ _).mp m).2
      rw [← e,coeff_natDegree] at t
      exact leadingCoeff_ne_zero.mpr ng t
    refine ⟨insert n s,by rw [card_insert_of_notMem fresh,card,dim],?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact yes
    obtain ⟨g,m,ng,e⟩ := ok i h
    exact ⟨g,cut_le W n m,ng,e⟩

private theorem at_most (s : Finset ℕ) (V : Submodule K K[X]) [FiniteDimensional K V]
    (h : ∀ n ∈ s, occurs V n) : #s ≤ finrank K V := by
  induction s using Finset.induction_on_max generalizing V with
  | empty => simp
  | insert n s lt ih =>
    have dim := dim_cut V n (h n (mem_insert_self _ _))
    have := Submodule.finiteDimensional_of_le (cut_le V n)
    have small : #s ≤ finrank K (cut V n) := by
      apply ih
      intro i hi
      obtain ⟨f,m,nz,e⟩ := h i (mem_insert_of_mem hi)
      exact ⟨f,(inside _ _ _).mpr ⟨m,coeff_eq_zero_of_natDegree_lt (e.symm ▸ lt i hi)⟩,nz,e⟩
    rw [card_insert_of_notMem (show n ∉ s from fun m => lt_irrefl _ (lt n m))]
    omega

/-- A nonzero polynomial space of dimension at most five grows sufficiently
under the four shifts to contradict expansion on its kernel. -/
theorem growth (A D : Submodule K K[X]) [FiniteDimensional K A] [FiniteDimensional K D]
    (pos : 0 < finrank K A) (small : finrank K A ≤ 5)
    (shifts : ∀ p ∈ A, ∀ i ∈ row 0, X ^ i * p ∈ D) :
    29 * finrank K A + 23 < 14 * finrank K D := by
  obtain ⟨s,e,good⟩ := attain A
  have one := count s (card_pos.mp (by omega)) (by omega)
  have two : #(spread s) ≤ finrank K D := by
    apply at_most
    intro n hn
    obtain ⟨m,hm,h⟩ := mem_biUnion.mp hn
    obtain ⟨p,mp,nz,rfl⟩ := good m hm
    obtain ⟨i,hi,rfl⟩ : ∃ i ∈ row 0, p.natDegree + i = n := by
      simp only [row,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl
      · exact ⟨0,by decide,by simp⟩
      · exact ⟨1,by decide,rfl⟩
      · exact ⟨7,by decide,rfl⟩
      · exact ⟨11,by decide,rfl⟩
    exact ⟨_,shifts p mp _ hi,mul_ne_zero (pow_ne_zero _ X_ne_zero) nz,natDegree_X_pow_mul i nz⟩
  omega

end Degrees425
end
