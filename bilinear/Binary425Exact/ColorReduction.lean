import Binary425Exact.ColorCases
import Binary425Exact.ColorSix

/-!
# Reduction to six choices of first projection in each dimension class

The remaining condition still quantifies over the space W, including
the relative positions of the other projections and the equations
within the product of all three.
-/

set_option autoImplicit false
namespace Color425.Frame
open Projection425

def Possible (p : X × X) :=
  Fixed (pattern p.1 p.2) 4 5 ∨ Fixed (pattern p.1 p.2) 4 6 ∨ Fixed (pattern p.1 p.2) 5 5

theorem cases_forms : Cases ↔ ∃ p ∈ six, Possible p := by
  rw [Cases,six_iff,six_iff,six_iff]
  constructor
  · rintro (⟨p,h,w⟩|⟨p,h,w⟩|⟨p,h,w⟩)
    · exact ⟨p,h,.inl w⟩
    · exact ⟨p,h,.inr (.inl w)⟩
    exact ⟨p,h,.inr (.inr w)⟩
  rintro ⟨p,h,u|v|w⟩
  · exact .inl ⟨p,h,u⟩
  · exact .inr (.inl ⟨p,h,v⟩)
  exact .inr (.inr ⟨p,h,w⟩)

end Color425.Frame

namespace Binary425Exact
open Color425.Frame

theorem rank_eq_32_iff_forms : rank F = 32 ↔ ∃ p ∈ six, Possible p :=
  rank_eq_32_iff_cases.trans cases_forms

theorem rank_eq_33_iff_forms : rank F = 33 ↔ ∀ p ∈ six, ¬ Possible p := by
  rw [rank_eq_33_iff_projections,← Projection425.narrow_iff,Color425.cases_iff,cases_forms]
  simp only [not_exists,not_and]

theorem exact_of_forms (h : ∀ p ∈ six, ¬ Possible p) : rank F = 33 ∧ rank ℤ = 33 :=
  ⟨rank_eq_33_iff_forms.mpr h,integer_of_binary (rank_eq_33_iff_forms.mpr h)⟩

end Binary425Exact
