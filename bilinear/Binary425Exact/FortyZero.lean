import Binary425Exact.FortyMissing
import Binary425Exact.FortyParity

/-!
# No extension with zero vertical kernel

The incidence argument and the projection costs force at least six
exceptions. Then at least fourteen edges remain. The transverse
coordinate of each block vanishes on those edges, so the parity
certificates force it to vanish everywhere. Every exceptional vertex
would have to lose both points, exceeding the deletion budget.
-/

set_option autoImplicit false
noncomputable section
namespace FortyZero425
open Module Projection425 ColumnProjection425 Forty425 FortyCode425 FortyGrid425
open FortySection425 FortyRegular425 FortyCount425 FortyMissing425 FortyParity425
open FortyReduction425 FortyWeight425 FortyPlane425

def equation (z : Values) (a : Axis) : Dual F V :=
  (Pi.basisFun F Slot).constr F (fun j => transverse a (z j a))

theorem at_square (z : Values) (a : Axis) (j : Slot) :
    equation z a (label (FortyGrid425.sq j)) = transverse a (z j a) := by
  rw [FortyGrid425.sq,pivot_eq,equation,Basis.constr_basis]

theorem checked : (∀ (a : Axis) (i : Index), (zeros a).testBit i.val = true →
      transverse a (input i a) = 0) ∧
    (∀ (a : Axis) (e : Edge), (zeros a).testBit (edge e).val = true) ∧
    (∀ (j : Slot) (b : Fin 2), triples.testBit (unit j b).val = false) := by decide +kernel

variable {S : Finset Index} {z : Values}

theorem vanishes (fit : Fits (· ∈ S) z) {i : Index} (m : i ∈ S) {a : Axis}
    (h : (zeros a).testBit i.val = true) : (mask (equation z a)).testBit i.val = false := by
  have t := checked.1 _ _ h
  have eq : equation z a (label (point i).2) = 0 := by
    obtain ⟨⟨j,b⟩|e,rfl⟩ := bij.surjective i
    · rw [index,unit_sq,at_square]
      rcases fit.units j b m a with u|u
      · rw [u,map_zero]
      rw [u]
      exact t
    · rw [index,edge_sq,map_add,map_add,map_add,map_add,at_square,at_square,at_square,
        ← map_add,← map_add]
      have q := fit.edges e m a
      rw [Fin.sum_univ_three] at q
      rcases q with u|u
      · rw [u,map_zero]
      rw [u,← edge_input]
      exact t
  rw [← mask_bit] at eq
  unfold TruthBits425.get TruthBits425.bit at eq
  split at eq
  · exact (one_ne_zero eq).elim
  exact Bool.eq_false_iff.mpr (by assumption)

theorem few_edges (fit : Fits (· ∈ S) z) (a : Axis) (many : 14 ≤ used S) :
    weight (mask (equation z a) &&& triples) ≤ 2 := by
  let x := mask (equation z a) &&& triples
  let cost (i : Index) := if x.testBit i.val then 1 else 0
  have e : weight x = ∑ i, cost i := wt_sum _ _
  rw [sum_points] at e
  have c : ∀ j b, cost (unit j b) = 0 := by
    intro j b
    simp [cost,x,Nat.testBit_and,checked.2.2]
  simp only [c,Finset.sum_const_zero,zero_add] at e
  have u : (∑ j, cost (edge j)) + used S ≤ 16 := by
    unfold used
    rw [← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _ : Edge, (1 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases m : edge j ∈ S
        · simp [cost,hitsS,m,x,Nat.testBit_and,vanishes fit m (checked.2.1 a j)]
        simp [cost,hitsS,m]
        split <;> decide
      _ = 16 := by simp [Edge]
  change weight x ≤ _
  omega

theorem transverse_zero {n : ℕ} {f : Fin n → Index}
    (sp : FortyOutput425.spans f) (fit : Fits (· ∈ chosen f) z) (many : 14 ≤ used (chosen f))
    (a : Axis) (j : Slot) : transverse a (z j a) = 0 := by
  have h : avoids f (mask (equation z a) &&& zeros a) := by
    intro i
    rw [Nat.testBit_and]
    cases e : (zeros a).testBit (f i).val
    · simp
    rw [vanishes fit (selected.mpr (Set.mem_range_self i)) e]
    rfl
  rw [← at_square,FortyParity425.zero sp a _ (few_edges fit a many) h]
  rfl

theorem exclude (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen) :
    ¬ Extension 0 0 := by
  rintro ⟨n,W,b,f,w⟩
  obtain ⟨v,s⟩ := choose_section w
  have size : 32 ≤ (chosen f).card := by
    rw [card w.distinct]
    simpa using w.bounds.1
  have fit : Fits (· ∈ chosen f) (values v) := by
    simpa only [selected] using fits w s
  rcases cases_left size fit with low|high
  · have c := FortyCharge425.total size fit low
    have r := FortyCharge425.rank_le s
    have h := (FortyCost425.lower eight seven six w.dim w.complete).2
    omega
  have sp : FortyOutput425.spans f := by
    intro M
    rw [show point ∘ f = all4 takeFour ∘ b from funext w.projected,FifthBasis425.projected_span w.full]
    exact ⟨Submodule.mem_top,Submodule.zero_mem _⟩
  have l := many size fit high
  have c := few size fit (transverse_zero sp fit l)
  omega


/-- Only the 34-point fifth-column case and the ordinary cut tests remain. -/
def Remaining (tie : Truth425.Case → CutHistory425.Tie) :=
  (¬ FortyTriples425.Candidate 1 0x3f00) ∧ FinalSearch425.Ordinary tie

theorem sufficient (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    {tie : Truth425.Case → CutHistory425.Tie} (h : Remaining tie) :
    FortyTriples425.Remaining tie := by
  refine ⟨?_,h⟩
  rintro ⟨n,W,b,f,w,_⟩
  exact exclude eight seven six ⟨n,W,b,f,w⟩

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) :
    Binary425Exact.rank F = 33 ↔ Remaining tie := by
  rw [FortyTriples425.rank_eq_33_iff eight seven six tie]
  exact ⟨fun h => h.2,sufficient eight seven six⟩

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) (search : Remaining tie) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  FortyTriples425.exact_ranks eight seven six tie (sufficient eight seven six search)

end FortyZero425
end
