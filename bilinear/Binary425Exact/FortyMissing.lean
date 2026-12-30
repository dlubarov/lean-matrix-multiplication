import Binary425Exact.FortyCharge

/-!
# Accounting for the eight missing points

Each exceptional vertex costs at least one missing point in its pair.
If all the selected vertex points have zero transverse coordinates,
an exceptional vertex must lack both points.
-/

set_option autoImplicit false
noncomputable section
namespace FortyMissing425
open Module Projection425 Forty425 FortyCode425 FortyGrid425 FortySection425
open FortyRegular425 FortyCount425

def hitsS (S : Finset Index) (i : Index) := if i ∈ S then 1 else 0

def amount (S : Finset Index) (j : Slot) := ∑ b, hitsS S (unit j b)
def used (S : Finset Index) := ∑ e, hitsS S (edge e)

theorem decompose (S : Finset Index) : S.card = (∑ j, amount S j) + used S := by
  rw [← show (∑ i, hitsS S i) = S.card by simp [hitsS], sum_points]
  rfl

theorem limit (S : Finset Index) : used S ≤ 16 := by
  calc
    _ ≤ ∑ _e : Edge, (1 : ℕ) := Finset.sum_le_sum fun i _ => by unfold hitsS; split <;> omega
    _ = 16 := by simp [Edge]

theorem both {S : Finset Index} {z : Values} (fit : Fits (· ∈ S) z)
    (j : Slot) (h : unit j 0 ∈ S) (k : unit j 1 ∈ S) : Regular z j := by
  intro a
  by_cases e : z j a = 0
  · exact .inl e
  have x := (fit.units j _ h a).resolve_left e
  have y := (fit.units j _ k a).resolve_left e
  have c : colour j = a := by
    by_contra ne
    rcases unit_zero j a ne with t|t
    · exact e (x.trans t)
    exact e (y.trans t)
  exact .inr ⟨c,x.trans (by rw [← c]; exact own _ _ ((FortySolo425.at_unit _ _ _).mpr rfl))⟩

theorem account {S : Finset Index} {z : Values} (n : ℕ)
    (h : ∀ j ∈ bad z, amount S j + n ≤ 2) :
    S.card + (bad z).card * n ≤ 24 + used S := by
  have a (j : Slot) : amount S j + (if j ∈ bad z then n else 0) ≤ 2 := by
    by_cases u : j ∈ bad z
    · rw [ite_eq_left u]; exact h _ u
    rw [ite_eq_right u,add_zero,amount,Fin.sum_univ_two]
    unfold hitsS
    split_ifs <;> omega
  have k := Finset.sum_le_sum (s:=Finset.univ) fun j _ => a j
  rw [Finset.sum_add_distrib,← Finset.sum_filter] at k
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] at k
  rw [decompose]
  omega

theorem many {S : Finset Index} {z : Values} (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z)
    (b : 6 ≤ (bad z).card) : 14 ≤ used S := by
  have t : S.card + (bad z).card * 1 ≤ 24 + used S := by
    apply account
    intro j m
    have no := fun p q => marked.mp m (both fit j p q)
    rw [amount,Fin.sum_univ_two]
    unfold hitsS
    split_ifs <;> first | omega | exact (no (by assumption) (by assumption)).elim
  omega

def atBit (i : Fin 4) : X →ₗ[F] F := LinearMap.proj i

def transverse : Axis → X →ₗ[F] F :=
  ![atBit 0,atBit 1,atBit 0 + atBit 1]

theorem nonzero : ∀ (j : Slot) (a : Axis), colour j ≠ a → transverse a (vec j) = 1 := by
  decide +kernel

theorem few {S : Finset Index} {z : Values} (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z)
    (h : ∀ a j, transverse a (z j a) = 0) : (bad z).card ≤ 4 := by
  have t := account (S:=S) (z:=z) 2 (by
    intro j m
    have no (b : Fin 2) : unit j b ∉ S := by
      intro u
      apply marked.mp m
      intro a
      by_cases e : z j a = 0
      · exact .inl e
      have k := (fit.units j _ u a).resolve_left e
      have g := k.trans ((unit_input j b a).resolve_left fun p => e (k.trans p))
      refine .inr ⟨?_,g⟩
      by_contra p
      exact zero_ne_one ((h a j).symm.trans ((congrArg (transverse a) g).trans (nonzero _ _ p)))
    simp [amount,hitsS,no])
  have := limit S
  omega

end FortyMissing425
end
