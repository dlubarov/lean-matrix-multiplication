import Binary425Exact.CanonicalCuts
import Binary425Exact.FifthBasis

/-!
# The two remaining searches on the cubic systems

The first system admits the specialized fifth-column test. For all
others use recursive cuts with a numerical tie breaker in each system.
Both exclusions are explicit hypotheses. No search result is imported.
-/

set_option autoImplicit false
noncomputable section
namespace FinalSearch425
open Module Projection425
open Truth425 (Case)
open CutHistory425 (Tie History)
open FifthBasis425 (viable pure target)

def exceptional : Case := (100663296,1,2)

theorem split : Separators425.residual = exceptional :: Separators425.residual.tail := by decide +kernel

def Fifth : Prop := ¬ ∃ W : Space, finrank F W = 12 ∧ viable exceptional W

def Ordinary (tie : Case → Tie) : Prop :=
  ∀ z ∈ Separators425.residual.tail, ¬ ∃ (V : Space) (path : History), finrank F V = 12 ∧
    CutSearch425.Reached z (tie z) V path ∧ CanonicalCuts425.canonical z (tie z) path

def Excluded (tie : Case → Tie) : Prop := Fifth ∧ Ordinary tie

/-- In the reverse direction the pure products need only be genuine
products. Even if some were absent from the list, we would have a
32-product algorithm and could not have rank 33. -/
theorem complete_of_viable {z : Case} {W : Space} (v : viable z W) : Complete W := by
  obtain ⟨_,_,b,m,_,_,sp,_⟩ := v
  change Submodule.span F (lifts W) = target W
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => ⟨Submodule.mem_top,h.1⟩
  rw [← sp]
  apply sup_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span (FifthBasis425.real_product (m i))
  exact Submodule.span_mono fun _ h => ⟨h.1.1,h.2⟩

theorem necessary (tie : Case → Tie) (h : Binary425Exact.rank F = 33) : Excluded tie := by
  constructor
  · rintro ⟨W,d,v⟩
    exact Binary425Exact.rank_eq_33_iff.mp h ⟨W,d,complete_of_viable v⟩
  · intro z m v
    have u : z ∈ Separators425.residual := by
      rw [split]
      exact List.mem_cons_of_mem _ m
    exact SeparatorReduction425.necessary h z u ((CanonicalCuts425.reachable_iff z (tie z)).mpr v)

theorem sufficient {tie : Case → Tie} (h : Excluded tie) : SeparatorReduction425.Excluded := by
  intro z m v
  rw [split] at m
  rcases List.mem_cons.mp m with rfl | k
  · obtain ⟨W,d,c⟩ := ProductSpan425.solution_space v
    exact h.1 ⟨W,d,FifthBasis425.required d c⟩
  exact h.2 z k ((CanonicalCuts425.reachable_iff z (tie z)).mp v)

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Case → Tie) : Binary425Exact.rank F = 33 ↔ Excluded tie :=
  ⟨necessary tie,fun h => (SeparatorReduction425.rank_eq_33_iff eight seven six).mpr (sufficient h)⟩

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Case → Tie) (search : Excluded tie) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  SeparatorReduction425.exact_ranks eight seven six (sufficient search)

end FinalSearch425
end
