import Binary425Exact.ColorSort
import Binary425Exact.ProjectionBound

/-!
# Three ordered triples of projection dimensions

The binary rank is 32 if and only if at least one of these three
types of complete spaces exists. All dimensions refer to binary
vector spaces. The same three exclusions suffice for both rank
equalities at 33.
-/

set_option autoImplicit false
namespace Color425
open Module Projection425

def Cases := ExistsWith 4 4 5 ∨ ExistsWith 4 4 6 ∨ ExistsWith 4 5 5

theorem ExistsWith.narrow {a b c : ℕ} (h : ExistsWith a b c) (m : a+b+c ≤ 14) : Narrow := by
  obtain ⟨W,k,f,p,q,r⟩ := h
  exact ⟨W,k,by rwa [d,p,q,r],f⟩

theorem cases_iff : Narrow ↔ Cases := by
  constructor
  · rintro ⟨W,k,dw,c⟩
    have h : ExistsWith (finrank F (first W)) (finrank F (second W)) (finrank F (third W)) :=
      ⟨W,k,c,rfl,rfl,rfl⟩
    obtain ⟨x,y,z,u,v,e,m⟩ := h.sort
    obtain ⟨l,b⟩ := projection_bounds c
    have n : 4 ≤ x := by
      obtain ⟨S,dim,p,g,_⟩ := m
      rw [← g]
      exact (four p dim).1
    change x+y+z = d W at e
    have q : x = 4 ∧ ((y = 4 ∧ z = 5) ∨ (y = 4 ∧ z = 6) ∨ (y = 5 ∧ z = 5)) := by omega
    rcases q with ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact .inl m
    · exact .inr (.inl m)
    exact .inr (.inr m)
  rintro (h|h|h) <;> exact h.narrow (by decide)

end Color425

namespace Binary425Exact
open Color425

theorem rank_eq_32_iff_cases : rank F = 32 ↔ Cases :=
  rank_eq_32_iff_narrow.trans cases_iff

theorem rank_eq_33_iff_cases :
    rank F = 33 ↔ ¬ ExistsWith 4 4 5 ∧ ¬ ExistsWith 4 4 6 ∧ ¬ ExistsWith 4 5 5 := by
  rw [rank_eq_33_iff_projections,← Projection425.narrow_iff,cases_iff,Cases,not_or,not_or]

theorem exact_of_cases (a : ¬ ExistsWith 4 4 5) (b : ¬ ExistsWith 4 4 6)
    (c : ¬ ExistsWith 4 5 5) : rank F = 33 ∧ rank ℤ = 33 := by
  have h := rank_eq_33_iff_cases.mpr ⟨a,b,c⟩
  exact ⟨h,integer_of_binary h⟩

end Binary425Exact
