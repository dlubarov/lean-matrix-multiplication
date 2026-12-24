module

public import Fourteen.Model
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace Fourteen
open Submodule Module

variable {X : Type}
theorem bit_cases (c : F) : c = 0 ∨ c = 1 := (by decide : ∀ x : F, x = 0 ∨ x = 1) c

@[simp] theorem twice (f : Wire X) : f + f = 0 := by
  funext x
  exact (by decide : ∀ a : F, a+a=0) _

theorem shift {U : Reg X} {a b : Wire X} (hb : b ∈ U) : a+b ∈ U ↔ a ∈ U := by
  constructor
  · intro h
    simpa [add_assoc] using U.add_mem h hb
  · exact fun h => U.add_mem h hb

theorem split_span {U : Reg X} {a b : Wire X} (h : a ∈ U ⊔ F ∙ b) :
    a ∈ U ∨ a+b ∈ U := by
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp h
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp hy
  rcases bit_cases c with rfl | rfl
  · exact Or.inl (by simpa)
  · exact Or.inr (by simpa [add_assoc])

def sign (a : F) : ℤ := if a = 0 then 1 else -1
variable [Fintype X]
def bias (f : Wire X) : ℤ := ∑ x, sign (f x)

/-- Walsh expansion of a single AND, with no normalization by the input size. -/
theorem bias_and (q a b : Wire X) :
    2 * bias (q+a*b) = bias q + bias (q+a) + bias (q+b) - bias (q+a+b) := by
  unfold bias
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  exact (by decide : ∀ z u v : F, 2*sign (z+u*v) =
    sign z + sign (z+u) + sign (z+v) - sign (z+u+v)) _ _ _

/-- At least one of the four cells has density at most 1/4. -/
theorem small_cell (a b : Wire X) :
    ∃ w ∈ ({0,a,b,a+b+1} : Set (Wire X)), (Fintype.card X : ℤ) ≤ 2 * bias (a*b+w) := by
  have total :
      bias (a*b+0)+bias (a*b+a)+bias (a*b+b)+bias (a*b+(a+b+1)) =
      2*(Fintype.card X : ℤ) := by
    unfold bias
    simp only [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x : X, (2 : ℤ) := by
        apply Finset.sum_congr rfl
        intro x _
        exact (by decide : ∀ u v : F, sign (u*v+0)+sign (u*v+u)+
          sign (u*v+v)+sign (u*v+(u+v+1))=2) _ _
      _ = _ := by simp [mul_comm]
  by_contra! h
  have h0 := h 0 (by simp)
  have ha := h a (by simp)
  have hb := h b (by simp)
  have hc := h (a+b+1) (by simp)
  omega

variable {B S T P : Reg X} {n : ℕ}

/-- A spanning argument. If an ambient subspace contains B and all small
cells of W, it contains the whole circuit, without any depth assumption. -/
theorem Run.cells (h : Run B n S) (h1 : 1 ∈ B) (hb : B ≤ P)
    (hs : ∀ w ∈ S, (Fintype.card X : ℤ) ≤ 2 * bias w → w ∈ P) : S ≤ P := by
  induction h with
  | start => exact hb
  | @gate n U a b h ha hb' ih =>
    have hu := ih fun w hw => hs w (mem_sup_left hw)
    obtain ⟨w,hw,e⟩ := small_cell a b
    have hw' : w ∈ U := by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact U.zero_mem
      · exact ha
      · exact hb'
      · exact U.add_mem (U.add_mem ha hb') (h.base h1)
    refine sup_le hu ((span_singleton_le_iff_mem ..).mpr ?_)
    apply (shift (hu hw')).mp
    apply hs _ _ e
    rw [add_comm]
    exact add_mem_sup hw' (mem_span_singleton_self _)

omit [Fintype X] in
/-- The first gate outside any proposed space has both inputs inside it. -/
theorem Run.escape (h : Run B n S) (hB : B ≤ P) (hS : ¬ S ≤ P) :
    ∃ a ∈ P, ∃ b ∈ P, a*b ∈ S ∧ a*b ∉ P := by
  induction h with
  | start => exact (hS hB).elim
  | @gate n U a b _ ha hb ih =>
    by_cases h : U ≤ P
    · exact ⟨a,h ha,b,h hb,mem_sup_right (mem_span_singleton_self _),
        fun hm => hS (sup_le h ((span_singleton_le_iff_mem ..).mpr hm))⟩
    · obtain ⟨u,hu,v,hv,hw,e⟩ := ih h
      exact ⟨u,hu,v,hv,mem_sup_left hw,e⟩

/-- The first product outside T can only use functions in the span of
the small cells of T. -/
theorem Run.first (h : Run B n S) (h1 : 1 ∈ B) (hb : B ≤ P)
    (hs : ∀ w ∈ T, (Fintype.card X : ℤ) ≤ 2 * bias w → w ∈ P)
    (hout : ¬ S ≤ T) (hp : P ≤ T) :
    ∃ a ∈ P, ∃ b ∈ P, a*b ∈ S ∧ a*b ∉ T := by
  induction h with
  | start => exact (hout (hb.trans hp)).elim
  | @gate n U a b h ha hb' ih =>
    by_cases e : U ≤ T
    · have u := h.cells h1 hb fun w hw => hs w (e hw)
      exact ⟨a,u ha,b,u hb',mem_sup_right (mem_span_singleton_self _),
        fun hm => hout (sup_le e ((span_singleton_le_iff_mem ..).mpr hm))⟩
    · obtain ⟨u,hu,v,hv,hw,f⟩ := ih e
      exact ⟨u,hu,v,hv,mem_sup_left hw,f⟩

/-- Equality case of the four-term Walsh inequality. -/
def Tight (q a b : Wire X) : Prop :=
  4 * bias q = (Fintype.card X : ℤ) ∧
  4 * bias (q+a) = (Fintype.card X : ℤ) ∧
  4 * bias (q+b) = (Fintype.card X : ℤ) ∧
  4 * bias (q+a+b) = -(Fintype.card X : ℤ)

theorem saturate {q a b : Wire X}
    (hs : ∀ w ∈ T, w ∉ P → |4*bias w| ≤ (Fintype.card X : ℤ))
    (hp : P ≤ T) (ha : a ∈ P) (hb : b ∈ P)
    (h : q ∈ T) (e : q ∉ P)
    (hu : (Fintype.card X : ℤ) ≤ 2 * bias (q+a*b)) : Tight q a b := by
  have h0 := (abs_le.mp (hs q h e)).2
  have h1 := (abs_le.mp (hs _ (T.add_mem h (hp ha)) (mt (shift ha).mp e))).2
  have h2 := (abs_le.mp (hs _ (T.add_mem h (hp hb)) (mt (shift hb).mp e))).2
  have h3 := (abs_le.mp (hs _ (T.add_mem (T.add_mem h (hp ha)) (hp hb))
    (mt (shift hb).mp (mt (shift ha).mp e)))).1
  rw [bias_and] at hu
  unfold Tight
  omega

/-- One-extra-gate obstruction. The low-bias condition on T outside P
is automatic for quadratic targets if P contains all rank-two classes.
The conclusion is stated by its universal spanning property. -/
theorem oneExtra [Nonempty X] (h : Run B n S) (h1 : 1 ∈ B)
    (hb : B ≤ P) (hp : P ≤ T) (ht : T ≤ S) (hne : P ≠ T)
    (hs : ∀ w ∈ T, w ∉ P → |4*bias w| ≤ (Fintype.card X : ℤ))
    (dim : finrank F S ≤ finrank F T + 1) :
    ∃ a ∈ P, ∃ b ∈ P, a*b ∈ S ∧ a*b ∉ T ∧
    (∀ R : Reg X, P ≤ R → R ≤ T → (∀ q ∈ T, q ∉ P → Tight q a b → q ∈ R) → T ≤ R) := by
  have small : ∀ w ∈ T, (Fintype.card X : ℤ) ≤ 2 * bias w → w ∈ P := by
    intro w hw he
    by_contra e
    have pos := Fintype.card_pos (α := X)
    have v := (abs_le.mp (hs _ hw e)).2
    omega
  have hout : ¬S ≤ T := fun le =>
    hne (le_antisymm hp (ht.trans (h.cells h1 hb fun w hw => small _ (le hw))))
  obtain ⟨a,ha,b,hb',hab,he⟩ := h.first h1 hb small hout hp
  let U := T ⊔ F ∙ (a*b)
  have le : U ≤ S := sup_le ht ((span_singleton_le_iff_mem ..).mpr hab)
  have gt : ¬ finrank F U ≤ finrank F T := by
    intro hd
    have e : T = U := eq_of_le_of_finrank_le le_sup_left hd
    apply he
    rw [e]
    exact mem_sup_right (mem_span_singleton_self _)
  have eq : U = S := eq_of_le_of_finrank_le le (by omega)
  refine ⟨a,ha,b,hb',hab,he,?_⟩
  intro R hr rt hq
  have incl : S ≤ R ⊔ F ∙ (a*b) := by
    apply h.cells h1 ((hb.trans hr).trans le_sup_left)
    intro w hw low
    rw [← eq] at hw
    rcases split_span hw with l | l
    · exact mem_sup_left (hr (small _ l low))
    have r : w+a*b ∈ R := by
      by_cases ep : w+a*b ∈ P
      · exact hr ep
      · exact hq _ l ep (saturate hs hp ha hb' l ep (by simpa [add_assoc]))
    simpa [add_assoc] using (add_mem_sup r (mem_span_singleton_self (R := F) (a*b)))
  intro t tT
  rcases split_span (incl (ht tT)) with l | l
  · exact l
  · apply False.elim
    apply he
    simpa [← add_assoc] using T.add_mem tT (rt l)

end Fourteen
