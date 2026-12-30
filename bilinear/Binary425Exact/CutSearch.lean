import Binary425Exact.CutHistory

/-!
# Correctness of recursive least weight cuts

A path records the ancestor spaces and their defining equations. The
step tests refer only to the list, the path, the candidate equation
and a choice of tie breaker. No hidden solution occurs in these tests.
-/

set_option autoImplicit false
noncomputable section
namespace CutSearch425
open Binary425 Module ProductSpan425 CutWeight425 CutRank425 CutHistory425
open Projection425 (Z D Space)
open Truth425 (Case)
open scoped Classical

inductive Reached (z : Case) (tie : Tie) : Space → History → Prop where
  | start (c : complete z (initial z)) : Reached z tie (initial z) []
  | step {U : Space} {past : History} {t : ℕ} (prev : Reached z tie U past)
      (d : finrank F U = 12 + (t+1)) (f : Equation) (nonzero : f ∉ forms U)
      (limit : weight z U f ≤ ((points z U).card - 32) * 2^t / (2^(t+1) - 1))
      (lifts : respects z tie past U f)
      (rank : finrank F (Submodule.span F (active z (child U f))) = 32 + t) :
      Reached z tie (child U f) ((U,f) :: past)

variable {z : Case} {tie : Tie} {W U : Space} {past : History}

theorem Reached.complete_at (r : Reached z tie U past) : complete z U := by
  cases r with
  | start c => exact c
  | @step V _ t _ d f n _ _ rank =>
    apply Submodule.eq_of_le_of_finrank_eq (span_le _ _)
    rw [rank,(Submodule.prodEquiv (⊤ : Submodule F Z) (child V f)).finrank_eq,
      finrank_prod,finrank_top]
    have h : finrank F Z = 20 := by simp [Z,finrank_matrix]
    have e := drop n
    omega

theorem descend (w : complete z W) (dw : finrank F W = 12)
    {t : ℕ} (d : finrank F U = 12 + t) (r : Reached z tie U past)
    (h : W ≤ U) (p : consistent z tie W U past) : ∃ path, Reached z tie W path := by
  induction t generalizing U past with
  | zero =>
    have e := Submodule.eq_of_le_of_finrank_eq h (dw.trans d.symm)
    exact ⟨past,e.symm ▸ r⟩
  | succ t ih =>
    obtain ⟨f,s⟩ := choose_best z tie h (t:=t) (by omega)
    have n := (Finset.mem_sdiff.mp s.1).2
    have pos : 0 < 2^(t+1) - 1 := by
      have : 0 < (2:ℕ)^t := by positivity
      rw [pow_succ]
      omega
    have a := (Nat.le_div_iff_mul_le pos).mpr (light h dw d w s.least)
    have g := r.step d f n a (compare_all h p s) (full_rank h r.complete_at w s.least d)
    exact ih (by have := drop n; omega) g (retain h s.1) (extend p s)

theorem reachable_iff (z : Case) (tie : Tie) :
    SeparatorReduction425.Solves z ↔
      ∃ (W : Space) (path : History), finrank F W = 12 ∧ Reached z tie W path := by
  rw [solves_iff]
  constructor
  · rintro ⟨W,d,w⟩
    have h := included w
    have le : finrank F W ≤ finrank F (initial z) := Submodule.finrank_mono h
    refine ⟨W,?_⟩
    have r := descend w d (t:=finrank F (initial z) - 12) (by omega)
      (Reached.start (tie:=tie) (initial_complete w)) h (by simp [consistent])
    obtain ⟨path,m⟩ := r
    exact ⟨path,d,m⟩
  · rintro ⟨W,path,d,m⟩
    exact ⟨W,d,m.complete_at⟩

/-- The same test can use a different tie breaker in each case. -/
def Excluded (tie : Case → Tie) : Prop :=
  ∀ z ∈ Separators425.residual, ∀ (W : Space) (path : History), finrank F W = 12 → ¬ Reached z (tie z) W path

theorem exclusion_iff (tie : Case → Tie) : Excluded tie ↔ SeparatorReduction425.Excluded := by
  unfold Excluded SeparatorReduction425.Excluded
  apply forall_congr'
  intro a
  rw [reachable_iff a (tie a)]
  simp only [not_exists,not_and]

theorem rank_eq_33_iff (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (tie : Case → Tie) :
    Binary425Exact.rank F = 33 ↔ Excluded tie :=
  (SeparatorReduction425.rank_eq_33_iff eight seven six).trans (exclusion_iff tie).symm

theorem exact_ranks (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (order : Case → Tie) (scaled : Excluded order) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  SeparatorReduction425.exact_ranks eight seven six ((exclusion_iff order).mp scaled)

end CutSearch425
end
