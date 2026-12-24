module
public import Fourteen.Local
public import Fourteen.Cuts
@[expose] public section

/-! If the first two gates are confined to one block, their span already
accounts for its unique target. A third gate cannot use any input
combination confined to that block. -/
namespace Fourteen.Matrix
open Submodule
variable {S : Reg Input} {u v : Wire Input} {s : Three inputs}

theorem Possible.constrain (h : Possible S)
    (hu : u ∈ S) (hv : v ∈ S) (x : u ∉ target)
    (a : Local u) (b : Falls target cutBlock v) (r : Simple v) :
    v ∈ addGate (addGate inputs u) (entry corner) := by
  let U := addGate (addGate inputs u) (entry corner)
  have l : addGate inputs (entry corner) ≤ U := extend_space
    ((old inputs u).trans (old _ _)) (newMem _ _)
  rcases split_span (h.block hu hv x a.falls b) with t|t
  · exact l (r.target t)
  · have e : u ∈ U := (old _ _) (newMem _ _)
    exact (shift e).mp (l ((r.add a.hidden).target t))

structure InBlock (S : Reg Input) (s : Three inputs) : Prop where
  possible : Possible S
  le : s.space ≤ S
  first : Local s.g
  second : Local s.h

namespace InBlock
theorem gS (p : InBlock S s) : s.g ∈ S := p.le (s.twoLe (s.oneLe (newMem _ _)))
theorem hS (p : InBlock S s) : s.h ∈ S := p.le (s.twoLe (newMem _ _))
theorem kS (p : InBlock S s) : s.k ∈ S := p.le (newMem _ _)
theorem outside (s : Three inputs) : s.g ∉ target :=
  fun t => s.first (no_target_product s.hx s.hy t)

theorem corner_mem (p : InBlock S s) : entry corner ∈ s.two := by
  have h := p.possible.constrain p.gS p.hS (outside s) p.first p.second.falls
    p.second.hidden.simple
  rcases split_span h with e|e
  · exact (s.second e).elim
  · have w : s.h ∈ s.two := newMem _ _
    simpa [← add_assoc] using s.two.add_mem w (s.oneLe e)

theorem handles (p : InBlock S s) (hu : u ∈ s.two) :
    Gentle u ∧ Falls target cutBlock u := by
  obtain ⟨l,hl,i,j,rfl⟩ := twoWires hu
  constructor
  · intro z x
    have a := base_flat (LinearMap.id : Input →ₗ[F] Input) l hl (cutBlock z) x
    change l (x+cutBlock z)+l x = l (0+cutBlock z)+l 0 at a
    simp only [delta,Pi.add_apply,Pi.smul_apply,p.first x z,p.first 0 z,
      p.second x z,p.second 0 z]
    have id (a b c d r t f g : F) : a+b=c+d → a+r+t+(b+r+t)=c+f+g+(d+f+g) := by
      intro e
      have reduce (x y r s : F) : x+r+s+(y+r+s)=x+y := by
        rw [add_add_add_comm,bit_twice,add_zero,add_add_add_comm,bit_twice,add_zero]
      rwa [reduce,reduce]
    exact id _ _ _ _ _ _ _ _ a
  · unfold Falls
    rw [map_add,map_add,map_smul,map_smul]
    let T := target.map (restrictW cutBlock)
    exact T.add_mem (T.add_mem (mem_map_of_mem (mem_sup_left hl))
      (T.smul_mem _ p.first.falls)) (T.smul_mem _ p.second.falls)

theorem next (p : InBlock S s) (hv : v ∈ s.two) (prod : u*v ∈ S) (e : Local u) :
    u*v ∈ s.two := by
  obtain ⟨g,f⟩ := p.handles hv
  exact extend_space s.oneLe p.corner_mem
    (p.possible.constrain p.gS prod (outside s) p.first (e.times f) (e.simple g))

theorem external (p : InBlock S s) : ¬Local s.u ∧ ¬Local s.w ∧ ¬Local (s.u+s.w) := by
  refine ⟨fun e => s.third (p.next s.hw p.kS e),?_,?_⟩
  · intro e
    apply s.third
    rw [mul_comm s.u s.w]
    exact p.next s.hu (by rw [mul_comm]; exact p.kS) e
  · intro e
    have w : s.w ∈ s.two := s.hw
    have val : (s.u+s.w)*s.w = s.k+s.w := by rw [add_mul,square,Three.k]
    have t := p.next (u := s.u+s.w) s.hw (by rw [val]; exact S.add_mem p.kS (p.le (s.twoLe w))) e
    rw [val] at t
    exact s.third ((shift w).mp t)

/-- One combination of the two AND inputs is free of the second gate. -/
theorem pick (p : InBlock S s) :
    ∃ u ∈ addGate inputs s.g, ∃ v ∈ s.two, u*v ∈ S ∧ u*v ∉ s.two ∧ ¬Local u := by
  rcases split_span (show s.u ∈ s.two from s.hu) with x|x
  · exact ⟨_,x,_,s.hw,p.kS,s.third,p.external.1⟩
  rcases split_span (show s.w ∈ s.two from s.hw) with y|y
  · exact ⟨_,y,_,s.hu,by rw [mul_comm]; exact p.kS,
      by rw [mul_comm s.w]; exact s.third,p.external.2.1⟩
  have z : s.u+s.w ∈ addGate inputs s.g := by
    simpa [add_add_add_comm s.u s.g s.w s.g,add_add_add_comm s.u s.h s.w s.h] using
      (addGate inputs s.g).add_mem x y
  have w : s.w ∈ s.two := s.hw
  have val : (s.u+s.w)*s.w = s.k+s.w := by rw [add_mul,square,Three.k]
  refine ⟨_,z,_,s.hw,?_,?_,p.external.2.2⟩
  · rw [val]; exact S.add_mem p.kS (p.le (s.twoLe w))
  · rw [val,shift w]; exact s.third

theorem price (p : InBlock S s) (hv : v ∈ s.two) (prod : u*v ∈ S)
    (out : u*v ∉ s.two) (f : Input → Input) (a : Falls inputs f s.g)
    (b : ConstantOn f u) : sliced inputs target 11 f := by
  have vS := p.le (s.twoLe hv)
  obtain ⟨k,hk,r,t⟩ := p.possible
  have save (w) (hw : w ∈ S) (ne : w ∉ s.two) (z : restrictW f w = 0) :
      sliced inputs target 11 f := by
    have falls : Falls inputs f w := by unfold Falls; rw [z]; exact zero_mem _
    exact r.save (d := 2) t (extend_space (s.oneLe.trans (s.twoLe.trans p.le)) hw) f
      (falls_extend (falls_extend le_rfl a) falls)
      ((Nat.succ_le_succ (grow s.first)).trans (grow (fun h => ne (s.oneLe h)))) hk
  have val : restrictW f (u*v) = restrictW f u * restrictW f v := rfl
  rcases b with e|e
  · exact save _ prod out (by rw [val,e,zero_mul])
  · exact save _ (S.add_mem prod vS) (by rwa [shift hv]) (by rw [map_add,val,e,one_mul,twice])

/-- This is the parity checked in the repeated-pair branch.
There is no requirement to classify the second product or all products
in its coset. -/
theorem witness (p : InBlock S s) :
    ∃ l ∈ inputs, ¬Local l ∧ ∃ e : F, (e=0 → ¬Pure l) ∧
      ∀ f, Kills f s.x s.y → ConstantOn f (l + e • s.g) → sliced inputs target 11 f := by
  obtain ⟨u,hu,v,hv,a,b,ext⟩ := p.pick
  have base (l) (hl : l ∈ inputs) (e : F) (val : u = l + e • s.g) :
      ∃ l ∈ inputs, ¬Local l ∧ ∃ e : F, (e=0 → ¬Pure l) ∧
        ∀ f, Kills f s.x s.y → ConstantOn f (l + e • s.g) → sliced inputs target 11 f := by
    refine ⟨l,hl,?_,e,?_,?_⟩
    · intro t
      apply ext
      intro x z
      simp only [val,Pi.add_apply,Pi.smul_apply,t x z,p.first x z]
    · intro he j
      have eq : u=l := by simpa [he] using val
      rw [eq] at a b
      exact b (extend_space ((old inputs s.g).trans s.oneLe) hv
        (p.possible.later hl (p.le (s.twoLe hv)) a j))
    · intro f kill c
      rw [← val] at c
      exact p.price hv a b f (kill.falls (mem_map_of_mem s.hx) (mem_map_of_mem s.hy)) c
  rcases split_span hu with e|e
  · exact base _ e 0 (by simp)
  · exact base _ e 1 (by simp [add_assoc])

end InBlock
end Fourteen.Matrix
