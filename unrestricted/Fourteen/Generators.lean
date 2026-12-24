module
public import Fourteen.Mask
public import Check14.Routes
meta import Fourteen.Mask
meta import Check14.Routes
@[expose] public section

namespace Fourteen.Matrix
open Search Submodule
def shear (i j : Fin 3) (v : V) : V :=
  fun p => if p=i then v i + v j else v p

/-- In input coordinates the two inner slot operations act by inverse
transposes on the two matrices. -/
def act (k : Nat) (z : Input) : Input :=
  let row := fun i j => ((fun p t => shear i j (fun l => z.1 l t) p),z.2)
  let slot := fun (i j : Fin 2) =>
    (fun p t => if t=i then z.1 p i + z.1 p j else z.1 p t,
     fun t p => if t=j then z.2 j p + z.2 i p else z.2 t p)
  if k=0 then row 0 1 else if k=1 then row 1 2 else if k=2 then row 2 0
  else if k=3 then slot 0 1 else if k=4 then slot 1 0 else swap z

abbrev Parts := V × V × V × V
def parts (n : Nat) : Parts := (triple n 0,triple n 3,triple n 6,triple n 9)

def dualOp (k : Nat) (p : Parts) : Parts :=
  let (a,b,c,d) := p
  let row := fun i j => (shear j i a,shear j i b,c,d)
  if k=0 then row 0 1 else if k=1 then row 1 2 else if k=2 then row 2 0
  else if k=3 then (a,a+b,d+c,d) else if k=4 then (b+a,b,c,c+d) else (c,d,a,b)

theorem coeffs : ∀ k : Fin 6, ∀ m : Fin 4096,
    parts (moveMask k m) = dualOp k (parts m) := by native_decide

theorem act_mask (k : Fin 6) {m : Nat} (hm : m < 4096) :
    restrictW (act k) (mask m) = mask (moveMask k m) := by
  have t := coeffs k ⟨m,hm⟩
  simp only [parts] at t
  funext z
  fin_cases k <;> simp [dualOp] at t <;>
    simp [mask,t.1,t.2.1,t.2.2.1,t.2.2.2,mix,restrictW,x,y,act,shear,swap] <;> ring

theorem act_rev (k : Fin 6) : Function.Involutive (act k) := by
  intro z
  have t (a b : F) : a+b+b=a := by rw [add_assoc,bit_twice,add_zero]
  fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [act,swap,shear,t]

theorem act_out (k : Fin 6) (e : Edge) : restrictW (act k) (entry e) ∈ target := by
  have eq (i j : Fin 3) (k : Fin 6)
      (r : ∀ z p b, (act k z).1 p b = shear i j (fun q => z.1 q b) p)
      (s : ∀ z, (act k z).2 = z.2) : restrictW (act k) (entry e) ∈ target := by
    have t : restrictW (act k) (entry e) =
        (if e.1=i then entry (i,e.2)+entry (j,e.2) else entry e) := by
      funext z
      by_cases h : e.1=i <;> simp [entry,restrictW,r,s,shear,h] ; ring
    rw [t]
    have mem (v : Edge) : entry v ∈ target := mem_sup_right (subset_span ⟨v,rfl⟩)
    split
    · exact target.add_mem (mem _) (mem _)
    · exact mem _
  have both (a b c d : F) : (a+b)*c+b*(d+c)=a*c+b*d ∧
      a*(c+d)+(b+a)*d=a*c+b*d :=
    (by decide : ∀ a b c d : F, (a+b)*c+b*(d+c)=a*c+b*d ∧
      a*(c+d)+(b+a)*d=a*c+b*d) _ _ _ _
  fin_cases k
  · exact eq 0 1 _ (fun _ _ _ => rfl) (fun _ => rfl)
  · exact eq 1 2 _ (fun _ _ _ => rfl) (fun _ => rfl)
  · exact eq 2 0 _ (fun _ _ _ => rfl) (fun _ => rfl)
  · have t : restrictW (act 3) (entry e) = entry e :=
      funext fun z => (both (z.1 e.1 0) (z.1 e.1 1) (z.2 0 e.2) (z.2 1 e.2)).1
    change restrictW (act 3) (entry e) ∈ target
    rw [t]; exact mem_sup_right (subset_span ⟨e,rfl⟩)
  · have t : restrictW (act 4) (entry e) = entry e :=
      funext fun z => (both (z.1 e.1 0) (z.1 e.1 1) (z.2 0 e.2) (z.2 1 e.2)).2
    change restrictW (act 4) (entry e) ∈ target
    rw [t]; exact mem_sup_right (subset_span ⟨e,rfl⟩)
  · exact swap_move.out e

theorem move_act (k : Fin 6) : Move (act k) := by
  refine ⟨act_rev k,?_,act_out k⟩
  intro w hw
  obtain ⟨m,hm,c,rfl⟩ := encoding hw
  rw [map_add,act_mask k hm]
  exact inputs.add_mem (mask_mem _) (constant _)

theorem step_change (k x y : Nat) (px : x < 4096) (py : y < 4096) :
    ∃ f, Move f ∧
      restrictW f (mask x * mask y) + mask (step k x y).1 * mask (step k x y).2 ∈ inputs := by
  have mid : Move id := ⟨fun _ => rfl,fun _ e => e,fun t => mem_sup_right (subset_span ⟨t,rfl⟩)⟩
  by_cases a : k=6
  · refine ⟨id,mid,?_⟩
    change mask x*mask y + _ ∈ inputs
    simp [step,a,mul_comm (mask y)]
  by_cases b : k=7
  · refine ⟨id,mid,?_⟩
    change mask x*mask y + _ ∈ inputs
    simp only [b,step,beq_of_eq,show ((7:Nat)==6) = false by decide,↓reduceIte,
      Bool.false_eq_true,mask_xor,mul_add,square]
    rw [add_comm (mask x) _,← add_assoc,twice,zero_add]
    exact mask_mem _
  let i : Fin 6 := ⟨min k 5,by omega⟩
  have move (z) : moveMask k z = moveMask i z := by
    by_cases v : k ≤ 5
    · simp [i,Nat.min_eq_left v]
    · have g : min k 5 = 5 := by omega
      simp only [i,g,moveMask]
      split_ifs <;> first | rfl | simp_all
  refine ⟨act i,move_act i,?_⟩
  have e : step k x y = (moveMask i x,moveMask i y) := by simp [step,a,b,move]
  rw [e]
  change restrictW (act i) (mask x) * restrictW (act i) (mask y) + _ ∈ inputs
  rw [act_mask i px,act_mask i py,twice]
  exact inputs.zero_mem

end Fourteen.Matrix
