module

public import Fourteen.Plans
meta import Fourteen.Plans

@[expose] public section

namespace Fourteen
theorem Run.pad {X : Type} {S B : Reg X} {k n : ℕ} (r : Run B k S) (le : k ≤ n) :
    Run B n S := by
  induction le with
  | refl => exact r
  | step _ ih =>
    simpa using ih.gate S.zero_mem S.zero_mem

namespace Matrix
theorem pivot_ok : ∀ a : C, narrow a → pays (initial a) (remove a) := by native_decide
theorem plans : ∀ a b : C, good a b = true := by native_decide

theorem after_last (a : C) {S : Reg Input} {n : ℕ} (r : Run inputs (n+1) S)
    (g : Gives S (stage a)) : (if narrow a then 6 else 8 : ℕ) ≤ n := by
  obtain ⟨b,U,r',g'⟩ := last r g
  have e := plans a b
  unfold good at e
  split <;> rename_i i
  · rw [ite_eq_left i] at e
    exact six r' g' e
  · rw [ite_eq_right i] at e
    exact eight r' g' e

theorem two_by_three {S : Reg Input} {n : ℕ} (r : Run inputs n S)
    (g : Gives S allRows) : 10 ≤ n := by
  by_contra! lt
  obtain ⟨a,U,r',g'⟩ := last (r.pad (show n ≤ 8+1 by omega)) g
  change Gives U (initial a) at g'
  by_cases h : narrow a
  · obtain ⟨k,V,hk,run,give⟩ := onepay r' g' (pivot_ok a h)
    have gs : Gives V (stage a) := by rw [stage,ite_eq_left h]; exact give
    have w := after_last a (run.pad (show k ≤ 5+1 by omega)) gs
    simp [h] at w
  · have gs : Gives U (stage a) := by rw [stage,ite_eq_right h]; exact g'
    have w := after_last a (n := 7) r' gs
    simp [h] at w
end Matrix
end Fourteen
