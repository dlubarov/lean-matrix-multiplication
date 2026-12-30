import Binary425Exact.ProductSpan
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The least weight bound for a defect cut

If W is a hidden complete subspace of U, average over linear equations
vanishing on W but nonzero on U. Every point outside W contributes to
at most half the equations vanishing on W. At least 32 products lie
over W. The ambient extensions of any equation on U all have the same
multiplicity, which cancels out of the final inequality.
-/

set_option autoImplicit false
noncomputable section
namespace CutWeight425
open Binary425 Module ProductSpan425 Finset
open Projection425 (D Z Space)
open Truth425 (Case)
open scoped Classical

abbrev Equation := Dual F D

local instance : Fintype Equation :=
  Fintype.ofInjective (fun f : Equation => (f : D → F))
    (fun _ _ e => LinearMap.ext (congrFun e))

def forms (U : Space) := (U.dualAnnihilator : Set Equation).toFinset
@[irreducible] def points (z : Case) (U : Space) : Finset (Z × D) := (active z U).toFinset
def removed (z : Case) (U : Space) (f : Equation) :=
  (points z U).filter fun a => f a.2 ≠ 0
def weight (z : Case) (U : Space) (f : Equation) := (removed z U f).card

variable {z : Case} {W U : Space} {f : Equation}

theorem mem_forms : f ∈ forms U ↔ ∀ x ∈ U, f x = 0 := by
  rw [forms,Set.mem_toFinset]
  exact Submodule.mem_dualAnnihilator f

theorem mem_points {a : Z × D} : a ∈ points z U ↔ a ∈ available z ∧ a.2 ∈ U :=
  by unfold points; rw [Set.mem_toFinset]; rfl

theorem forms_anti (h : W ≤ U) : forms U ⊆ forms W :=
  fun _ m => mem_forms.mpr fun x n => mem_forms.mp m x (h n)

theorem points_mono (z : Case) (h : W ≤ U) : points z W ⊆ points z U := by
  intro a m
  rw [mem_points] at m ⊢
  exact ⟨m.1,h m.2⟩

theorem count_forms (U : Space) :
    (forms U).card = 2 ^ finrank F U.dualAnnihilator := by
  rw [forms,Set.toFinset_card]
  exact (Module.card_eq_pow_finrank (K:=F) (V:=U.dualAnnihilator)).trans (by rw [ZMod.card])

theorem rank_points (c : complete z U) : 20 + finrank F U ≤ (points z U).card := by
  have b := finrank_span_le_card (R:=F) (active z U)
  rw [c,(Submodule.prodEquiv (⊤ : Submodule F Z) U).finrank_eq,finrank_prod,finrank_top] at b
  have d : finrank F Z = 20 := by simp [Z,finrank_matrix]
  rw [d] at b
  unfold points; exact b

theorem half (W : Space) (x : D) :
    2 * ((forms W).filter fun f => f x ≠ 0).card ≤ (forms W).card := by
  let s := (forms W).filter fun g => g x ≠ 0
  by_cases h : s.Nonempty
  · obtain ⟨g,m⟩ := h
    obtain ⟨gW,gx⟩ := mem_filter.mp m
    have le : s.card ≤ ((forms W).filter fun f => ¬ f x ≠ 0).card := by
      apply card_le_card_of_injOn (fun f => f + g)
      · intro f fm
        obtain ⟨fW,fx⟩ := mem_filter.mp fm
        refine mem_filter.mpr ⟨mem_forms.mpr fun a h => ?_,?_⟩
        · simp [mem_forms.mp gW a h,mem_forms.mp fW a h]
        · have u := (ResidualLine425.binary (f x)).resolve_left fx
          have v := (ResidualLine425.binary (g x)).resolve_left gx
          simp [u,v,ZModModule.add_self]
      · exact fun _ _ _ _ e => add_right_cancel e
    have e := card_filter_add_card_filter_not (s:=forms W) (fun f => f x ≠ 0)
    exact (two_mul s.card).le.trans ((Nat.add_le_add_left le _).trans e.le)
  · rw [not_nonempty_iff_eq_empty] at h
    change 2*s.card ≤ _
    simp [h]

theorem average (z : Case) (h : W ≤ U) :
    2 * ∑ f ∈ forms W, weight z U f ≤
    ((points z U).card - (points z W).card) * (forms W).card := by
  let A := points z U \ points z W
  have e (f) (m : f ∈ forms W) : weight z U f =
      ∑ a ∈ A, if f a.2 ≠ 0 then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id]
    unfold weight removed
    apply congrArg Finset.card
    apply Finset.ext
    intro a
    simp only [A,mem_filter,mem_sdiff]
    rw [mem_points,mem_points]
    exact ⟨fun ⟨n,r⟩ => ⟨⟨n,fun p => r (mem_forms.mp m _ p.2)⟩,r⟩,
      fun ⟨⟨n,_⟩,r⟩ => ⟨n,r⟩⟩
  rw [sum_congr rfl e,sum_comm,Finset.mul_sum,← card_sdiff_of_subset (points_mono z h)]
  refine (sum_le_sum (g:=fun _ => (forms W).card) ?_).trans ?_
  · intro a _
    rw [sum_boole,Nat.cast_id]
    exact half W _
  · simp [A]


def cuts (W U : Space) := forms W \ forms U

theorem ratio {t : ℕ} (d : finrank F U = finrank F W + t) :
    (forms W).card = (forms U).card * 2^t := by
  have w := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have u := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  change finrank F W + finrank F W.dualAnnihilator = finrank F D at w
  change finrank F U + finrank F U.dualAnnihilator = finrank F D at u
  rw [count_forms,count_forms,← pow_add]
  congr 1
  omega

theorem count_cuts {t : ℕ} (h : W ≤ U) (d : finrank F U = finrank F W + t) :
    (cuts W U).card = (forms U).card * (2^t - 1) := by
  rw [cuts,card_sdiff_of_subset (forms_anti h),ratio d,Nat.mul_sub,Nat.mul_one]

theorem many (U : Space) : 0 < (forms U).card := by rw [count_forms]; positivity

theorem available_cut {t : ℕ} (h : W ≤ U) (d : finrank F U = finrank F W + (t+1)) :
    (cuts W U).Nonempty := by
  rw [← card_pos,count_cuts h d]
  apply Nat.mul_pos (many U)
  have : 0 < (2:ℕ)^t := by positivity
  rw [pow_succ]
  omega

def Least (z : Case) (W U : Space) (f : Equation) :=
  f ∈ cuts W U ∧ ∀ g ∈ cuts W U, weight z U f ≤ weight z U g

theorem least (z : Case) {t : ℕ} (h : W ≤ U) (d : finrank F U = finrank F W + (t+1)) :
    ∃ f, Least z W U f :=
  exists_min_image _ _ (available_cut h d)

theorem light {t : ℕ} (h : W ≤ U) (dw : finrank F W = 12) (du : finrank F U = 12 + (t+1))
    (c : complete z W) (s : Least z W U f) :
    weight z U f * (2^(t+1)-1) ≤ ((points z U).card-32) * 2^t := by
  have d : finrank F U = finrank F W + (t+1) := by omega
  have b : 32 ≤ (points z W).card := by have := rank_points c; omega
  have sm : (cuts W U).card * weight z U f ≤ ∑ g ∈ forms W, weight z U g := calc
    _ = ∑ _g ∈ cuts W U, weight z U f := by simp
    _ ≤ ∑ g ∈ cuts W U, weight z U g := sum_le_sum s.2
    _ ≤ _ := sum_le_sum_of_subset (sdiff_subset)
  have a := (Nat.mul_le_mul_left 2 sm).trans (average z h)
  have k := a.trans (Nat.mul_le_mul_right (forms W).card (Nat.sub_le_sub_left b _))
  rw [count_cuts h d,ratio d,pow_succ 2 t] at k
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 2) (many U))
  rw [pow_succ]
  convert k using 1 <;> ac_rfl

end CutWeight425
end
