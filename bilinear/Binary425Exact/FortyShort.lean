import Binary425Exact.FortyWeight

/-!
# Short equations in the exceptional system

Each of the twelve coordinate equations has weight six. Two from
different blocks have sum of weight ten. These are all the nonzero
equations of weight at most ten. The computation branches on the twelve
coordinates of a functional, using only binary arithmetic.
-/

set_option autoImplicit false
namespace FortyShort425
open Module Projection425 FortyCode425 FortyWeight425

def singles := (List.finRange 12).map row

def pairs := (List.finRange 12).flatMap fun i =>
  ((List.finRange 12).filter fun j => i.val / 4 < j.val / 4).map fun j => (row i,row j)

def lines := singles ++ pairs.map fun t => t.1 ^^^ t.2

def planes := pairs.map fun t => t.1 ||| t.2

theorem counts : singles.length = 12 ∧ lines.length = 60 ∧ planes.length = 48 := by
  decide +kernel

theorem distinct : lines.Nodup ∧ planes.Nodup := by decide +kernel

def check : List Slot → ℕ → Bool
  | [], x => x == 0 || weight x > 10 || lines.contains x
  | j::js, x => check js x && check js (x ^^^ row j)

set_option maxHeartbeats 90000000 in
set_option maxRecDepth 4096 in
theorem checked : check (List.finRange 12) 0 = true := by decide +kernel

theorem weights : lines.all (fun x => (weight x == 6 && singles.contains x) || weight x == 10)
    = true := by decide +kernel

theorem check_sound (φ : Dual F V) (l : List Slot) (a : ℕ) (h : check l a = true) :
    let x := a ^^^ encode φ l
    x ≠ 0 → weight x ≤ 10 → x ∈ lines := by
  induction l generalizing a with
  | nil =>
    simp only [check,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at h
    simp only [encode,Nat.xor_zero]
    intro n w
    exact h.resolve_left fun t => t.elim n (Nat.not_lt_of_le w)
  | cons j l ih =>
    rw [check,Bool.and_eq_true] at h
    simp only [encode]
    split
    · exact ih a h.1
    · rw [← Nat.xor_assoc]
      exact ih _ h.2

theorem short (φ : Dual F V) (n : mask φ ≠ 0) (w : weight (mask φ) ≤ 10) : mask φ ∈ lines := by
  have h := check_sound φ _ _ checked
  simp only [Nat.zero_xor] at h
  exact h n w

theorem gap (φ : Dual F V) (n : mask φ ≠ 0) :
    weight (mask φ) = 6 ∧ mask φ ∈ singles ∨ 10 ≤ weight (mask φ) := by
  by_cases h : weight (mask φ) ≤ 10
  · have w := List.all_eq_true.mp weights _ (short φ n h)
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at w
    exact w.imp_right fun e => e.ge
  exact Or.inr (by omega)

end FortyShort425
