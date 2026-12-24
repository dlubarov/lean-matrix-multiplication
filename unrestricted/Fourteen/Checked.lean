module

public import Fourteen.PrefixProof
meta import Check14.Conditions

@[expose] public section

namespace Fourteen.Search

def expected : Array Nat := #[118,2846,2769,16,8149,64,25,5,94,3,783,2636,4,48,52,432]

/-- All enumerations terminate successfully with the reported diagnostic counts.
This theorem concerns the executable search. -/
theorem report_correct : report 2 = some expected := by native_decide

theorem checked : ∃ h counts, tables 2 = some h ∧ prefixes h = some counts := by
  have e := report_correct
  unfold report at e
  cases t : tables 2 with
  | none => rw [t] at e; contradiction
  | some h =>
    cases p : prefixes h with
    | none => simp [t,p] at e
    | some c => exact ⟨h,c,rfl,p⟩

theorem masked : (tables 2).all rejects = true := by native_decide

theorem reject_at {h : Tables} (hT : tables 2 = some h) : rejects h = true := by
  have e := masked
  rwa [hT,Option.all_some] at e

theorem no_triple {h : Tables} (hT : tables 2 = some h)
    (x y a b k m n : Nat) : ¬ Triple h x y a b k m n :=
  fun p => p.refute (reject_at hT)

theorem no_repeat {h : Tables} (hT : tables 2 = some h)
    {x y : Nat} (p : Start h x y) (b : (inside x && inside y) = true) {z : Nat} (r : z < 4096)
    (c : common h x y z = true) (u : ¬inside z) :
    pureForm z = true ∧ shifted h x y z = false :=
  p.noRepeat (reject_at hT) b r c u

theorem exhaustive : ∃ h, tables 2 = some h ∧
    ∀ x y a b k m n, ¬ Triple h x y a b k m n := by
  obtain ⟨h,_,e,_⟩ := checked
  exact ⟨h,e,no_triple e⟩

end Fourteen.Search
