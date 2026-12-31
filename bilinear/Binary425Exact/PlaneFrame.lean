import Binary425Exact.PlaneJump

/-!
# A basis for the annihilator of a marked quadruple

The supplied forms are dual to the extra matrices used to span the
ambient space. They give the exact dimension of the quadruple and
allow the row and column tests to run on all possible extensions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

structure Frame where
  extra : List ℕ
  basis : ℕ
  forms : List ℕ

def Frame.dual (k : Frame) (i : Fin k.forms.length) := linear (k.forms.get i)
def Frame.probe (k : Frame) (i : Fin k.forms.length) := matrix (k.extra[i.val]?.getD 0)

def Frame.check (k : Frame) (s : List Code) :=
  k.extra.length == k.forms.length && generate 24 s k.extra k.basis &&
  k.forms.all (fun a => clears s (indices a)) &&
  (List.finRange k.forms.length).all fun i =>
    (List.finRange k.forms.length).all fun j =>
      k.dual i (k.probe j) == (if i = j then 1 else 0)

def Frame.Valid (k : Frame) (s : List Code) :=
  rank s + k.forms.length = 20 ∧
  (spanOf s).dualAnnihilator = Submodule.span F (Set.range k.dual)

variable {k : Frame} {s : List Code}

theorem Frame.check_sound (leg : ∀ p ∈ s, Legal p) (c : k.check s = true) : k.Valid s := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,
    forall_const] at c
  obtain ⟨⟨⟨len,g⟩,h⟩,u⟩ := c
  have li : LinearIndependent F k.dual := by
    apply Fintype.linearIndependent_iff.mpr
    intro b v j
    have e := congrArg (fun f : Dual F Z => f (k.probe j)) v
    simpa [LinearMap.sum_apply,u] using e
  have sub : Submodule.span F (Set.range k.dual) ≤ (spanOf s).dualAnnihilator := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact dual_mem.mpr (clears_sound leg (h _ (List.get_mem _ i)))
  have dim := finrank_span_eq_card li
  rw [Fintype.card_fin] at dim
  have eq := Extra.dimension (s := s)
  have lower := span_bound leg g
  have e := Submodule.eq_of_le_of_finrank_le sub (by omega)
  unfold Valid
  refine ⟨?_,e.symm⟩
  rw [e] at dim
  omega

theorem Frame.Valid.sees (b : k.Valid s) {p : Code} (h : Legal p) {x : ℕ} {φ : Dual F Z}
    (v : Vanishes s φ) (e : φ (sample p x) ≠ 0) : (seen k.forms x).testBit (location p) = true := by
  rw [seen_iff h]
  by_contra! z
  have m := dual_mem.mpr v
  rw [b.2] at m
  obtain ⟨f,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp m
  have a (i) : k.dual i (sample p x) = 0 := z _ (List.get_mem _ i)
  exact e (by simp [LinearMap.sum_apply,a])

theorem Frame.Valid.strip_test (b : k.Valid s) {p : Code} (h : Legal p) {x y : ℕ}
    (m : strip (spanOf s) (sample p x) (sample p y)) :
    (seen k.forms x ||| seen k.forms y).testBit (location p) = true := by
  obtain ⟨φ,v,e⟩ := read_strip m
  rw [Nat.testBit_or,Bool.or_eq_true]
  exact e.imp (b.sees h v) (b.sees h v)

def freeBits (l : List ℕ) :=
  (seen l 1 ||| seen l 2) &&& (seen l 4 ||| seen l 8) &&&
  (seen l 5 ||| seen l 10) &&& (seen l 1 ||| seen l 4) &&&
  (seen l 2 ||| seen l 8) &&& (seen l 3 ||| seen l 12)

theorem free_samples {p : Code} (h : Legal p) {S : Submodule F Z} (a : Free S (decode p)) :
    strip S (sample p 1) (sample p 2) ∧ strip S (sample p 4) (sample p 8) ∧
    strip S (sample p 5) (sample p 10) ∧ strip S (sample p 1) (sample p 4) ∧
    strip S (sample p 2) (sample p 8) ∧ strip S (sample p 3) (sample p 12) := by
  obtain ⟨x,y,u,v⟩ := read_corners h
  rw [show (5:ℕ) = 1 ^^^ 4 by decide,show (10:ℕ) = 2 ^^^ 8 by decide,
    show (3:ℕ) = 1 ^^^ 2 by decide,show (12:ℕ) = 4 ^^^ 8 by decide]
  simp only [sample_xor]
  have c : sample p 1 = matrix (nw p) := by
    change matrix (nw p ^^^ (0 ^^^ (0 ^^^ (0 ^^^ 0)))) = _
    simp
  have d : sample p 2 = matrix (ne p) := by
    change matrix (0 ^^^ (ne p ^^^ (0 ^^^ (0 ^^^ 0)))) = _
    simp
  have e : sample p 4 = matrix (sw p) := by
    change matrix (0 ^^^ (0 ^^^ (sw p ^^^ (0 ^^^ 0)))) = _
    simp
  have f : sample p 8 = matrix (se p) := by
    change matrix (0 ^^^ (0 ^^^ (0 ^^^ (se p ^^^ 0)))) = _
    simp
  simp only [c,d,e,f,x,y,u,v]
  exact a

theorem Frame.Valid.free (b : k.Valid s) {p : Code} (h : Legal p)
    (a : Free (spanOf s) (decode p)) : (freeBits k.forms).testBit (location p) = true := by
  obtain ⟨m,n,q,r,t,u⟩ := free_samples h a
  simp only [freeBits,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨b.strip_test h m,b.strip_test h n⟩,b.strip_test h q⟩,b.strip_test h r⟩,
    b.strip_test h t⟩,b.strip_test h u⟩

end PlanePairs425
end
