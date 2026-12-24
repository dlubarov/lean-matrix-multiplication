module
public import Fourteen.Obstruction
public import Fourteen.Certified
public import Fourteen.Leaves
@[expose] public section

namespace Fourteen.Matrix
open Search Submodule Module

/-- A certificate rules out a circuit on the actual common zero set.
The chart, selection of entries, proposed ordinary subspace and claimed
two-pair decompositions can all come from arbitrary hint generators. -/
theorem check_sound {j : Job} {n : Nat} {d : Chart} {h : Hints}
    (rk : rankChecks j d h n) (keys : keyChecks n h) : Hard j.1 j.2 := by
  simp only [rankChecks,Bool.and_eq_true_iff,decide_eq_true_eq] at rk
  obtain ⟨⟨⟨⟨cost,inside⟩,lt⟩,_⟩,verified⟩ := rk
  have ok : Verified d n h := fun c hc => List.all_eq_true.mp verified c (List.mem_range.mpr hc)
  apply hard_of_param (parametrization d)
  · intro z i hi
    have eq : d.pull i = 0 := eq_of_beq (List.all_eq_true.mp inside i hi)
    rw [chart_pull,eq,mask_zero]; rfl
  · intro possible
    obtain ⟨m,hm,S,run,go⟩ := (chart_param d).promote possible
    have ht : space d n none ≤ required (parametrization d) := space_out
    have quad := ht.trans (chart_param d).quad
    have budget : finrank F (affine Input) + j.2 ≤ finrank F (space d n none) + 1 := by
      have bound := ok.indep.budget
      omega
    have proper := ok.indep.proper lt
    apply quadratic_obstruction space_base proper.le quad proper.ne ok.covers _ budget
      ⟨m,hm,S,run,ht.trans go⟩
    intro u hu v hv escape
    obtain ⟨R,r,s,t⟩ := ok.bad lt keys u hu v hv escape
    exact ⟨R,r,s,fun q hq ne hit => t q hq ne
      (hit.matches quad proper.le ok.covers hu hv hq ne)⟩

theorem certify_sound {j : Job} (e : certify j) : Hard j.1 j.2 :=
  check_sound (Bool.and_eq_true_iff.mp e).1 (Bool.and_eq_true_iff.mp e).2

theorem all_hard {h : Tables} (e : tables 2 = some h) : AllHard h := by
  have r := certified
  rw [e,Option.all_some] at r
  exact fun j hj => certify_sound (List.all_eq_true.mp r j hj)
end Fourteen.Matrix
