import Binary425Exact.LineMinimum
import Binary425Exact.LineLast

/-!
# Eliminating the exceptional system

Under the three projection exclusions, the exceptional system needs
no further hypothesis. The remaining search condition is precisely
the ordinary cut criterion on the other twenty-four systems.
-/

set_option autoImplicit false
namespace Exceptional425
open Projection425 FortyReduction425 FinalSearch425

theorem line (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    ¬ Extension 1 0x3f00 :=
  fun h => LineLast425.exclude eight seven six (LineMinimum425.reduce eight seven six h)

theorem excluded (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    FortyOrbit425.Excluded := by
  intro k x m e
  have candidate : FortyTriples425.Candidate k x := by
    obtain ⟨n,W,b,f,w⟩ := e
    exact ⟨n,W,b,f,w,FortyTriples425.eleven eight seven six w⟩
  rcases FortyTriples425.representative m candidate with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact FortyZero425.exclude eight seven six e
  exact line eight seven six e

theorem fifth (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) : Fifth :=
  FortyReduction425.exclude (FortyOrbit425.exclude (excluded eight seven six))

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) :
    Binary425Exact.rank F = 33 ↔ Ordinary tie :=
  ⟨fun h => (FinalSearch425.necessary tie h).2,fun h =>
    (FinalSearch425.rank_eq_33_iff eight seven six tie).mpr ⟨fifth eight seven six,h⟩⟩

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) (search : Ordinary tie) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  FinalSearch425.exact_ranks eight seven six tie ⟨fifth eight seven six,search⟩

end Exceptional425
