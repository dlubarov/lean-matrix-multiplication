import Binary425Exact.FortyCode

/-!
# Weights of equations on the projected defects

The weight is the number of points deleted by an equation. Two
independent equations and their sum count their union exactly twice.
-/

set_option autoImplicit false
namespace FortyWeight425
open Forty425

def wt : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2 + wt n (x >>> 1)

def weight (x : ℕ) := wt 40 x

theorem wt_sum (n x : ℕ) :
    wt n x = ∑ i : Fin n, if x.testBit i.val then 1 else 0 := by
  induction n generalizing x with
  | zero => simp [wt]
  | succ n ih =>
    rw [wt,ih,Fin.sum_univ_succ]
    congr 1
    · simp only [Fin.val_zero,Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one]
      simp only [decide_eq_true_eq]
      split <;> omega
    · apply Finset.sum_congr rfl
      intro i _
      rw [Nat.testBit_shiftRight,Fin.val_succ,Nat.add_comm 1]

theorem twice (x y : ℕ) :
    weight x + weight y + weight (x ^^^ y) = 2 * weight (x ||| y) := by
  simp only [weight,wt_sum,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.testBit_or,Nat.testBit_xor]
  cases x.testBit i.val <;> cases y.testBit i.val <;> decide

theorem capacity {n : ℕ} (f : Fin n → Index) (inj : Function.Injective f)
    (x : ℕ) (ok : ∀ i, x.testBit (f i).val = false) : n + weight x ≤ 40 := by
  let g : Fin n → {j : Index // ¬ x.testBit j.val = true} :=
    fun i => ⟨f i,by simp [ok i]⟩
  have h := Fintype.card_le_of_injective g (fun _ _ e => inj (congrArg Subtype.val e))
  rw [Fintype.card_fin,Fintype.card_subtype_compl,Fintype.card_subtype,
    Fintype.card_fin,Finset.card_filter,← wt_sum] at h
  have k : wt 40 x ≤ 40 := by
    rw [wt_sum,← Finset.card_filter]
    exact (Finset.card_filter_le _ _).trans (by simp)
  unfold weight
  omega

end FortyWeight425
