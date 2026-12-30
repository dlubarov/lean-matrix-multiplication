import Binary425Exact.Exceptional
import Binary425Exact.SupportCase5
import Binary425Exact.SupportCase6
import Binary425Exact.SupportCase7
import Binary425Exact.SupportCase8
import Binary425Exact.SupportCase9
import Binary425Exact.SupportCase10
import Binary425Exact.SupportCase11
import Binary425Exact.SupportCase12
import Binary425Exact.SupportCase13
import Binary425Exact.SupportCase14
import Binary425Exact.SupportCase15
import Binary425Exact.SupportCase16
import Binary425Exact.SupportCase17
import Binary425Exact.SupportCase18
import Binary425Exact.SupportCase19
import Binary425Exact.SupportCase20
import Binary425Exact.SupportCase21
import Binary425Exact.SupportCase22
import Binary425Exact.SupportCase23
import Binary425Exact.SupportCase24

/-!
# Reducing the ordinary systems to four

For twenty systems the defect functionals certified in the individual
files restrict to thirteen independent forms on every complete space.
A solution would provide a complete space of dimension twelve.
-/

set_option autoImplicit false
namespace Support425
open Module Projection425
open Truth425 (Case)
open CutHistory425 (Tie History)

def remaining : List Case :=
  [(100663296,1,16), (1107296256,1,8), (1107296256,1,16), (1107296256,1,25)]

def certified : List Case :=
  [Case5.system, Case6.system, Case7.system, Case8.system, Case9.system,
   Case10.system, Case11.system, Case12.system, Case13.system, Case14.system,
   Case15.system, Case16.system, Case17.system, Case18.system, Case19.system,
   Case20.system, Case21.system, Case22.system, Case23.system, Case24.system]

theorem split : Separators425.residual.tail = remaining ++ certified := by decide +kernel

theorem count : remaining.length = 4 ∧ certified.length = 20 := by decide +kernel

theorem lower {z : Case} (m : z ∈ certified) {W : Space} (h : ProductSpan425.complete z W) :
    13 ≤ finrank F W := by
  simp only [certified, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Case5.lower h
  · exact Case6.lower h
  · exact Case7.lower h
  · exact Case8.lower h
  · exact Case9.lower h
  · exact Case10.lower h
  · exact Case11.lower h
  · exact Case12.lower h
  · exact Case13.lower h
  · exact Case14.lower h
  · exact Case15.lower h
  · exact Case16.lower h
  · exact Case17.lower h
  · exact Case18.lower h
  · exact Case19.lower h
  · exact Case20.lower h
  · exact Case21.lower h
  · exact Case22.lower h
  · exact Case23.lower h
  · exact Case24.lower h

theorem excluded {z : Case} (m : z ∈ certified) : ¬ SeparatorReduction425.Solves z := by
  intro e
  obtain ⟨W,d,h⟩ := ProductSpan425.solution_space e
  exact Nat.not_succ_le_self 12 ((lower m h).trans_eq d)

def Remaining : Prop := ∀ z ∈ remaining, ¬ SeparatorReduction425.Solves z

theorem ordinary_iff (tie : Case → Tie) : FinalSearch425.Ordinary tie ↔ Remaining := by
  unfold FinalSearch425.Ordinary
  rw [split]
  simp only [List.mem_append, ← CanonicalCuts425.reachable_iff]
  exact ⟨fun h z m => h z (.inl m), fun h z m => m.elim (h z) excluded⟩

/-- The recursive tests for the four remaining systems may use any tie breaker. -/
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

end Support425
