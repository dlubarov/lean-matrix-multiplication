import Binary425Exact.Support
import Binary425Exact.SupportCase2
import Binary425Exact.SupportCase3

/-!
# Two-step certificates and the final two ordinary systems

The first step uses supports that have to meet the active set in any
complete space of dimension at most twelve. Each of those obligations
is proved separately by deleting the indicated support and applying
the rank test again.
-/

set_option autoImplicit false
namespace ForcedSupport425
open Module Projection425
open Truth425 (Case)
open CutHistory425 (Tie History)

def remaining : List Case := [(100663296,1,16), (1107296256,1,25)]

def certified : List Case :=
  Support425.Case2.system :: Support425.Case3.system :: Support425.certified

theorem split (z : Case) : z ∈ Separators425.residual.tail ↔ z ∈ remaining ∨ z ∈ certified := by
  rw [Support425.split]
  simp only [Support425.remaining, remaining, certified, Support425.Case2.system,
    Support425.Case3.system, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

theorem count : remaining.length = 2 ∧ certified.length = 22 := by decide +kernel

theorem lower {z : Case} (m : z ∈ certified) {W : Space} (h : ProductSpan425.complete z W) :
    13 ≤ finrank F W := by
  simp only [certified, List.mem_cons] at m
  rcases m with rfl|rfl|m
  · exact Support425.Case2.lower h
  · exact Support425.Case3.lower h
  exact Support425.lower m h

theorem excluded {z : Case} (m : z ∈ certified) : ¬ SeparatorReduction425.Solves z := by
  intro e
  obtain ⟨W,d,h⟩ := ProductSpan425.solution_space e
  exact Nat.not_succ_le_self 12 ((lower m h).trans_eq d)

def Remaining : Prop := ∀ z ∈ remaining, ¬ SeparatorReduction425.Solves z

theorem ordinary_iff (tie : Case → Tie) : FinalSearch425.Ordinary tie ↔ Remaining := by
  simp only [FinalSearch425.Ordinary, split, ← CanonicalCuts425.reachable_iff]
  exact ⟨fun h z m => h z (.inl m), fun h z m => m.elim (h z) excluded⟩

theorem cuts_iff (tie : Case → Tie) : Remaining ↔
    ∀ z ∈ remaining, ¬ ∃ (V : Space) (path : History), finrank F V = 12 ∧
      CutSearch425.Reached z (tie z) V path ∧ CanonicalCuts425.canonical z (tie z) path := by
  simp only [Remaining, ← CanonicalCuts425.reachable_iff]

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Remaining :=
  (Exceptional425.rank_eq_33_iff eight seven six (fun _ _ _ => 0)).trans (ordinary_iff _)

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (search : Remaining) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  Exceptional425.exact_ranks eight seven six (fun _ _ _ => 0) ((ordinary_iff _).mpr search)

end ForcedSupport425
