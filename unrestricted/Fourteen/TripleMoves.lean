module
public import Fourteen.PairBounds
public import Check14.Triples
meta import Check14.Triples
@[expose] public section
namespace Fourteen.Matrix
open Search

def Hard3 (t : Trio) := Hard [t.1,t.2.1,t.2.2] 10

variable {t u v : Trio}
theorem hard3_move (k : Fin 6) (small : fits3 t 4096)
    (d : Hard3 (simultaneous k t)) : Hard3 t := by
  simp [fits3] at small
  apply Hard.pull d (move_act k)
  intro z h
  have e (m) (l : m < 4096) : mask m (act k z) = mask (moveMask k m) z :=
    congrFun (act_mask k l) z
  simpa [simultaneous,e _ small.1.1,e _ small.1.2,e _ small.2] using h

theorem hard3_next (k : Fin 6) (small : fits3 t 4096)
    (d : Hard3 (advance k t)) : Hard3 t := by
  fin_cases k
  · apply Hard.pull d identity_move
    intro z h
    simp [advance,mask_xor] at h
    simpa [h.1,h.2.2] using h.2.1
  · apply Hard.pull d identity_move
    intro z h
    simp [advance,mask_xor] at h
    simpa [h.1,h.2.1] using h.2.2
  · apply Hard.pull d identity_move
    intro z h
    simp [advance,mask_xor] at h
    simpa [h.2.1,h.2.2] using h.1
  · exact hard3_move 3 small d
  · exact hard3_move 4 small d
  · exact hard3_move 5 small d

theorem half_action : ∀ a b : Fin 64,
    moveMask 5 (a.val+64*b.val) = b.val+64*a.val ∧
      ∀ k : Fin 3, moveMask k (a.val+64*b.val) = moveMask k a.val+64*b.val := by
  native_decide

theorem fused (hu : fits3 u 64) (hv : fits3 v 64) : fits3 (fuse u v) 4096 := by
  simp [fits3] at *
  simp only [fuse]
  omega

theorem half_swap (hu : fits3 u 64) (hv : fits3 v 64)
    (d : Hard3 (fuse v u)) : Hard3 (fuse u v) := by
  apply hard3_move 5 (fused hu hv)
  simp [fits3] at hu hv
  have e (a b : Nat) (ha : a < 64) (hb : b < 64) :
      moveMask 5 (a+64*b) = b+64*a := (half_action ⟨_,ha⟩ ⟨_,hb⟩).1
  simpa [simultaneous,fuse,e _ _ hu.1.1 hv.1.1,e _ _ hu.1.2 hv.1.2,
    e _ _ hu.2 hv.2] using d

theorem half_move (k : Fin 3) (hu : fits3 u 64) (hv : fits3 v 64)
    (d : Hard3 (fuse (simultaneous k u) v)) : Hard3 (fuse u v) := by
  apply hard3_move ⟨k.val,by omega⟩ (fused hu hv)
  simp [fits3] at hu hv
  have e (a b : Nat) (ha : a < 64) (hb : b < 64) :
      moveMask k (a+64*b) = moveMask k a+64*b := (half_action ⟨_,ha⟩ ⟨_,hb⟩).2 k
  simpa [simultaneous,fuse,e _ _ hu.1.1 hv.1.1,e _ _ hu.1.2 hv.1.2,
    e _ _ hu.2 hv.2] using d

theorem split3 (small : fits3 t 4096) :
    fits3 (lhs3 t) 64 ∧ fits3 (rhs3 t) 64 ∧ fuse (lhs3 t) (rhs3 t) = t := by
  rcases t with ⟨x,y,z⟩
  simp [fits3] at *
  simp [lhs3,rhs3,fuse]
  omega

end Fourteen.Matrix
