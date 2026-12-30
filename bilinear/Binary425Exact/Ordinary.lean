import Binary425Exact.Restricted
import Binary425Exact.SupportOne.Layer14
import Binary425Exact.SupportFour.Layer14

/-!
# Completion of the ordinary cubic systems

Two trees of forced supports close the 110- and 112-product cases.
These certificates use neither projection exclusions nor search assumptions.
Only the three projection hypotheses remain in the rank theorem.
-/

set_option autoImplicit false
namespace Ordinary425
open Projection425 Support425 SupportTree425
open Truth425 (Case)
open CutHistory425 (Tie)

theorem first : Forced Case1.system Case1.points Case1.first :=
  fun {_} => Case1.Node60.forced

theorem fourth : Forced Case4.system Case4.points Case4.first :=
  fun {_} => Case4.Node25.forced

theorem excluded : TwentySupport425.Remaining := ⟨first, fourth⟩

theorem restricted :
    Restricted425.Excluded Restricted425.ninety ∧ Restricted425.Excluded Restricted425.ninetyTwo :=
  Restricted425.remaining_iff.mp excluded

theorem ordinary (tie : Case → Tie) : FinalSearch425.Ordinary tie :=
  (ForcedSupport425.ordinary_iff tie).mpr (TwentySupport425.remaining_iff.mpr excluded)

theorem systems (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    SeparatorReduction425.Excluded :=
  FinalSearch425.sufficient (tie := fun _ _ _ => 0)
    ⟨Exceptional425.fifth eight seven six, ordinary _⟩

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  TwentySupport425.exact_ranks eight seven six excluded

end Ordinary425
