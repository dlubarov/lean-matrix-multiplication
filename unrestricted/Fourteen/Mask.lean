module
public import Fourteen.Reduction
public import Fourteen.Elimination
public import Check14.Prefix
@[expose] public section
namespace Fourteen.Matrix
open Submodule

def bit (n i : Nat) : F := if n.testBit i then 1 else 0
def triple (n k : Nat) : V := fun i => bit n (k+i.val)

/-- Coefficients of A's first and second columns followed by B's first
and second rows. This is the convention of the executable search. -/
def mask (n : Nat) : Wire Input :=
  mix (triple n 0) (fun i => x (.inl i)) + mix (triple n 3) (fun i => y (.inl i)) +
  mix (triple n 6) (fun j => y (.inr j)) + mix (triple n 9) (fun j => x (.inr j))

theorem mask_mem (n) : mask n ∈ inputs :=
  inputs.add_mem (inputs.add_mem (inputs.add_mem
    (mix_mem (fun i => x_mem (.inl i)) _) (mix_mem (fun i => y_mem (.inl i)) _))
    (mix_mem (fun i => y_mem (.inr i)) _)) (mix_mem (fun i => x_mem (.inr i)) _)

theorem mix_add (u v : V) (w) : mix (u+v) w = mix u w + mix v w := by
  simp only [mix,Pi.add_apply,add_smul]
  ac_rfl

theorem bit_xor (m n i : Nat) : bit (m ^^^ n) i = bit m i + bit n i := by
  unfold bit
  rw [Nat.testBit_xor]
  cases m.testBit i <;> cases n.testBit i <;> decide

theorem mask_xor (m n) : mask (m ^^^ n) = mask m + mask n := by
  have e (i) : triple (m ^^^ n) i = triple m i + triple n i := funext fun _ => bit_xor _ _ _
  simp only [mask,e,mix_add]
  ac_rfl

@[simp] theorem mask_zero : mask 0 = 0 := by
  simpa using mask_xor 0 0

def offset (a : F) : Wire Input := fun _ => a

theorem encoding {w : Wire Input} (h : w ∈ inputs) :
    ∃ n : Nat, n < 4096 ∧ ∃ c, w = mask n + offset c := by
  have singleton (i : Fin 3) :
      x (.inl i) = mask (1 <<< i.val) ∧ y (.inl i) = mask (8 <<< i.val) ∧
      y (.inr i) = mask (64 <<< i.val) ∧ x (.inr i) = mask (512 <<< i.val) := by
    fin_cases i <;> simp [mask,mix,triple,bit,Nat.testBit]
  induction h using Submodule.span_induction with
  | mem w h =>
    rcases h with rfl|⟨i|i,rfl⟩|⟨i|i,rfl⟩
    · exact ⟨0,by decide,1,by rw [mask_zero,zero_add]; rfl⟩
    · exact ⟨1 <<< i.val,by fin_cases i <;> decide,0,by simpa [show offset 0 = 0 from rfl] using (singleton i).1⟩
    · exact ⟨512 <<< i.val,by fin_cases i <;> decide,0,by simpa [show offset 0 = 0 from rfl] using (singleton i).2.2.2⟩
    · exact ⟨8 <<< i.val,by fin_cases i <;> decide,0,by simpa [show offset 0 = 0 from rfl] using (singleton i).2.1⟩
    · exact ⟨64 <<< i.val,by fin_cases i <;> decide,0,by simpa [show offset 0 = 0 from rfl] using (singleton i).2.2.1⟩
  | zero => exact ⟨0,by decide,0,by rw [mask_zero,zero_add]; rfl⟩
  | add u v _ _ a b =>
    obtain ⟨m,hm,c,rfl⟩ := a
    obtain ⟨n,hn,d,rfl⟩ := b
    exact ⟨m ^^^ n,Nat.xor_lt_two_pow (n:=12) hm hn,c+d,
      by rw [mask_xor,add_add_add_comm]; rfl⟩
  | smul c w _ h =>
    rcases bit_cases c with rfl|rfl
    · exact ⟨0,by decide,0,by rw [mask_zero,zero_add,zero_smul]; rfl⟩
    · simpa

theorem encoding_on {f : Input → Input} {b : Search.Basis}
    (hb : ∀ x ∈ b, ConstantOn f (mask x)) (v : Nat)
    (e : Search.reduce (Search.basisOf b.toArray) v = 0) : ConstantOn f (mask v) := by
  rw [Search.basis_correct,List.toList_toArray] at e
  induction b generalizing v with
  | nil => exact Or.inl (by rw [show v=0 from e,mask_zero,map_zero])
  | cons x xs ih =>
    have rec' := ih (fun n h => hb n (List.mem_cons_of_mem _ h))
    rcases e with e|e
    · exact rec' v e
    · have t := rec' _ e
      have a := hb x (by simp)
      have val : restrictW f (mask v) = restrictW f (mask (v ^^^ x)) + restrictW f (mask x) := by
        rw [mask_xor,map_add,add_assoc,twice,add_zero]
      unfold ConstantOn
      rw [val]
      rcases a with h|h <;> rcases t with u|u <;> simp [h,u]

end Fourteen.Matrix
