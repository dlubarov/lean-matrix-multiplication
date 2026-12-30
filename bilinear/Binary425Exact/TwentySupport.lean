import Binary425Exact.ForcedSupport
import Binary425Exact.SupportDimension
import Binary425Exact.SupportCase1
import Binary425Exact.SupportCase4

/-!
# The two remaining twenty-product supports

If either system has a solution, it has one in which none of a
specified twenty products is active. Thus it suffices to exclude
complete twelve-spaces missing those products. There are 90 and
92 other products respectively.
-/

set_option autoImplicit false
namespace TwentySupport425
open Module Projection425 Support425 SupportTree425
open Truth425 (Case)
open Catalog425 (Pair)

def kept (P : List Pair) (x : ℕ) :=
  (List.range P.length).filter fun j => !(x.testBit j)

theorem counts :
    Case1.points.length = 110 ∧ (kept Case1.points Case1.first).length = 90 ∧
    Case4.points.length = 112 ∧ (kept Case4.points Case4.first).length = 92 := by
  decide +kernel

def Remaining : Prop :=
  Forced Case1.system Case1.points Case1.first ∧
  Forced Case4.system Case4.points Case4.first

theorem criterion {z : Case} {P : List Pair} {x : ℕ}
    (test : Forced z P x → ∀ {W : Space}, ProductSpan425.complete z W → 13 ≤ finrank F W) :
    (¬ SeparatorReduction425.Solves z) ↔ Forced z P x := by
  constructor
  · intro no W h d
    exact (no (ProductSpan425.space_solution (le_antisymm d (SupportAction425.dimension h)) h)).elim
  · intro f sol
    obtain ⟨W,d,h⟩ := ProductSpan425.solution_space sol
    exact Nat.not_succ_le_self 12 ((test f h).trans_eq d)

theorem remaining_iff : ForcedSupport425.Remaining ↔ Remaining := by
  have a := criterion (z := Case1.system) (P := Case1.points) (x := Case1.first) Case1.lower
  have b := criterion (z := Case4.system) (P := Case4.points) (x := Case4.first) Case4.lower
  unfold Remaining
  rw [← a, ← b]
  change (∀ z ∈ [Case1.system,Case4.system], ¬ SeparatorReduction425.Solves z) ↔ _
  simp

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Remaining :=
  (ForcedSupport425.rank_eq_33_iff eight seven six).trans remaining_iff

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (search : Remaining) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  ForcedSupport425.exact_ranks eight seven six (remaining_iff.mpr search)

end TwentySupport425
