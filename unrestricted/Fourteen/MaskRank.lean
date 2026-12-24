module
public import Fourteen.Translate
@[expose] public section
namespace Fourteen.Search
variable {b : Basis} {x y : Nat}

theorem combines_zero (a : Basis) : combinations a 0 := by
  induction a with
  | nil => rfl
  | cons _ _ ih => exact Or.inl ih

theorem combines_row (e : x ∈ b) : combinations b x := by
  induction b with
  | nil => simp at e
  | cons v b ih =>
    rcases List.mem_cons.mp e with rfl|h
    · exact Or.inr (by rw [Nat.xor_self]; exact combines_zero b)
    · exact Or.inl (ih h)

theorem combines_xor (a : combinations b x) (c : combinations b y) : combinations b (x ^^^ y) := by
  induction b generalizing x y with
  | nil => rw [show x=0 from a,show y=0 from c,Nat.xor_self]; rfl
  | cons v b ih =>
    rcases a with h|h <;> rcases c with e|e
    · exact Or.inl (ih h e)
    · exact Or.inr (by rw [Nat.xor_assoc]; exact ih h e)
    · exact Or.inr (by rw [Nat.xor_assoc,Nat.xor_comm y,←Nat.xor_assoc]; exact ih h e)
    · have z := ih h e
      rw [Nat.xor_assoc x v,Nat.xor_comm v,Nat.xor_assoc y,Nat.xor_self,Nat.xor_zero] at z
      exact Or.inl z

theorem in_basis {a : Array Nat} (e : x ∈ basisOf a) : combinations a.toList x := by
  exact (basis_correct ..).mp ((points_span ..).mp ((points_correct ..).mpr (combines_row e)))
end Fourteen.Search

namespace Fourteen.Matrix
open Search Submodule Module

def binSpace : Basis → Reg Input
  | [] => ⊥
  | x::xs => addGate (binSpace xs) (mask x)

theorem in_bin {b : Basis} {w : Wire Input} (e : w ∈ binSpace b) :
    ∃ x, combinations b x ∧ w = mask x := by
  induction b generalizing w with
  | nil => exact ⟨0,rfl,(show w = 0 from e).trans mask_zero.symm⟩
  | cons v b ih =>
    rcases split_span e with e|e
    · obtain ⟨x,h,rfl⟩ := ih e
      exact ⟨x,Or.inl h,rfl⟩
    · obtain ⟨x,h,t⟩ := ih e
      exact ⟨x ^^^ v,Or.inr (by simpa [Nat.xor_assoc]),by rw [mask_xor,←t,add_assoc,twice,add_zero]⟩

theorem bin_rank {b : Basis} {n : Nat} (ok : Echelon n b) (e : n ≤ 12) :
    b.length ≤ finrank F (binSpace b) := by
  induction ok with
  | nil => exact Nat.zero_le _
  | @cons n x b ne small h ih =>
    have l : x.log2 < n := (Nat.log2_lt ne).mpr small
    have out : mask x ∉ binSpace b := by
      intro hm
      obtain ⟨v,hv,w⟩ := in_bin hm
      have lt := h.bound hv
      have less := Nat.lt_of_lt_of_le lt (Nat.log2_self_le ne)
      have nz : x ^^^ v ≠ 0 := by
        intro a
        have j := congrArg (· ^^^ v) a
        simp [Nat.xor_assoc] at j
        omega
      have a : x < 4096 := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) e)
      obtain ⟨z,hz⟩ := hit (bits12 a (less.trans a)) nz
      rw [mask_xor,w,twice] at hz
      exact zero_ne_one (show (0:F) = 1 from hz)
    exact (Nat.succ_le_succ (ih (by omega))).trans (grow out)

theorem mask_sum_mem {U : Reg Input} {b : Basis} {x : Nat} (incl : ∀ i ∈ b, mask i ∈ U)
    (e : combinations b x) : mask x ∈ U := by
  induction b generalizing x with
  | nil => rw [show x = 0 from e,mask_zero]; exact U.zero_mem
  | cons j b ih =>
    have next {u} (k : combinations b u) := ih (fun i hi => incl i (List.mem_cons_of_mem _ hi)) k
    rcases e with k|k
    · exact next k
    · have z := U.add_mem (next k) (incl j (by simp))
      simpa [mask_xor,add_assoc] using z

theorem bin_le {U : Reg Input} {b : Basis} (incl : ∀ i ∈ b, mask i ∈ U) : binSpace b ≤ U := by
  intro w e
  obtain ⟨_,h,rfl⟩ := in_bin e
  exact mask_sum_mem incl h

theorem calculated_rank {U : Reg Input} (a : Array Nat)
    (incl : ∀ i ∈ a, mask i ∈ U) (small : ∀ i ∈ a, i < 4096) :
    (basisOf a).length ≤ finrank F U := by
  have ok : Echelon 12 (basisOf a) := by
    rw [basisOf,← Array.foldl_toList]
    exact (Echelon.nil 12).fold _ (fun i hi => small i (by simpa using hi))
  apply (bin_rank ok le_rfl).trans
  apply finrank_mono
  apply bin_le
  exact fun _ h => mask_sum_mem (fun i e => incl i (by simpa using e)) (in_basis h)
end Fourteen.Matrix
