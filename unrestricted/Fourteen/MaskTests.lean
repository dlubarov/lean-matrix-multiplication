module
public import Fourteen.Normalize
public import Check14.Conditions
meta import Fourteen.Normalize
meta import Check14.Conditions
@[expose] public section
namespace Fourteen.Matrix
open Search

theorem check_pure : ∀ n : Fin 4096, pureForm n.val → ∃ p : V, p ≠ 0 ∧ ∃ a b : F,
    (triple n.val 0 = a • p ∧ triple n.val 3 = b • p ∧ triple n.val 6 = 0 ∧ triple n.val 9 = 0) ∨
    (triple n.val 6 = a • p ∧ triple n.val 9 = b • p ∧ triple n.val 0 = 0 ∧ triple n.val 3 = 0) := by
  native_decide

theorem pure_mask {m : Nat} (r : m < 4096) (h : pureForm m) (c : F) : Pure (mask m + offset c) := by
  obtain ⟨p,hp,a,b,e|e⟩ := check_pure ⟨_,r⟩ h
  · refine ⟨_,hp,a,b,c,Or.inl ?_⟩
    funext z
    dsimp only at e
    simp [mask,mix,e.1,e.2.1,e.2.2.1,e.2.2.2,offset,rowForm,x,y,dot]
    ring
  · refine ⟨_,hp,a,b,c,Or.inr ?_⟩
    funext z
    dsimp only at e
    simp [mask,mix,e.1,e.2.1,e.2.2.1,e.2.2.2,offset,rowForm,restrictW,swap,x,y,dot]
    ring

theorem mask_pure {m : Nat} (r : m < 4096) (h : pureForm m) : Pure (mask m) := by
  simpa [show offset 0 = 0 from rfl] using pure_mask r h 0

theorem local_mask {m : Nat} (h : inside m) : Local (mask m) := by
  have e (i) (r : Nat.testBit 1755 i = true) : bit m i = 0 := by
    have f : m &&& 1755 = 0 := eq_of_beq h
    have z := congrArg (fun t => Nat.testBit t i) f
    simp only [Nat.testBit_and,r,Nat.zero_testBit,Bool.and_true] at z
    simp [bit,z]
  intro w z
  simp [mask,mix,triple,cutBlock,x,y,e 0 (by decide),e 1 (by decide),
    e 3 (by decide),e 4 (by decide),e 6 (by decide),e 7 (by decide),
    e 9 (by decide),e 10 (by decide)]

theorem Local.mul {u v : Wire Input} (h : Local u) (j : Local v) : Local (u*v) := by
  intro a b
  simp only [Pi.mul_apply,h a b,j a b]

theorem Local.add {u v : Wire Input} (h : Local u) (j : Local v) : Local (u+v) := by
  intro a b
  simp only [Pi.add_apply,h a b,j a b]
end Fourteen.Matrix
