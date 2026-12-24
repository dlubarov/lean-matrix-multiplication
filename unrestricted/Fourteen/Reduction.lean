module
public import Fourteen.Repeat
public import Fourteen.SliceBound
@[expose] public section
namespace Fourteen.Matrix
open Submodule Module

/-- All of these properties refer to actual Boolean functions on the
twelve input bits. There is no bit packing or orbit table in this statement. -/
structure Candidate (s : Three inputs) : Prop where
  cuts : Survives target s
  first : ¬Pure s.x ∧ ¬Pure s.y ∧ ¬Pure (s.x+s.y)
  second : ¬Pure s.c
  secondLinear : s.v ∈ inputs → ¬Pure s.v ∧ ¬Pure (s.c+s.v)
  thirdLinear : s.u ∈ inputs → s.w ∈ inputs →
    ¬Pure s.u ∧ ¬Pure s.w ∧ ¬Pure (s.u+s.w)
  localCase : Local s.g → Local s.h →
    ∃ l ∈ inputs, ¬Local l ∧ ∃ e : F, (e=0 → ¬Pure l) ∧
      ∀ f, Kills f s.x s.y → ConstantOn f (l + e • s.g) → sliced inputs target 11 f

variable {S : Reg Input}
theorem Possible.candidate (p : Possible S) {s : Three inputs} (hs : s.space ≤ S) :
    Candidate s := by
  obtain ⟨k,hk,r,t⟩ := p
  have first := s.oneLe.trans (s.twoLe.trans hs)
  have gS := first (newMem _ _)
  have hS := hs (s.twoLe (newMem _ _))
  have kS := hs (newMem _ _)
  have pos : Possible S := ⟨k,hk,r,t⟩
  refine ⟨r.survives t hk hs,pos.ordinary s.hx s.hy gS s.first,?_,?_,?_,?_⟩
  · intro e
    exact s.second (extend_space (old inputs s.g) s.hv
      (pos.later s.hc (first s.hv) hS e))
  · intro e
    exact (pos.ordinary s.hc e hS (fun z => s.second ((old inputs s.g) z))).2
  · intro a b
    exact pos.ordinary a b kS (fun z => s.third (s.oneLe ((old inputs s.g) z)))
  · intro a b
    exact (InBlock.mk pos hs a b).witness

theorem Possible.reduction (p : Possible S) :
    ∃ s : Three inputs, s.space ≤ S ∧ Candidate s := by
  obtain ⟨k,hk,r,t⟩ := p
  obtain ⟨s,hs⟩ := r.beginning t (by rw [target_dimension.1]; omega)
  exact ⟨s,hs,(Possible.candidate ⟨k,hk,r,t⟩ hs)⟩

theorem candidates (h : achievable 13) : ∃ s : Three inputs, Candidate s := by
  obtain ⟨k,hk,S,r,t⟩ := can_target h
  obtain ⟨s,_,v⟩ := Possible.reduction (S := S) ⟨k,hk,r,t⟩
  exact ⟨s,v⟩

/-- The unrestricted multiplicative complexity is in [13,14]. -/
theorem bounds : (∀ n, achievable n → 13 ≤ n) ∧ achievable 14 := ⟨fun _ => lower,upper⟩
end Fourteen.Matrix
