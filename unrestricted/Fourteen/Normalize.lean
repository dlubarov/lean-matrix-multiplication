module
public import Fourteen.Third
@[expose] public section
namespace Fourteen.Matrix
open Submodule Module

/-- Dropping the constants in both inputs keeps the new gate independent
and does not change what can be computed for free afterwards. -/
theorem strip {B S : Reg Input} {u v : Wire Input}
    (base : inputs ≤ B) (le : B ≤ S) (hu : u ∈ B) (hv : v ∈ B)
    {a b : F} (mem : (u+offset a)*(v+offset b) ∈ S)
    (out : (u+offset a)*(v+offset b) ∉ B) : u*v ∈ S ∧ u*v ∉ B := by
  let r := b • u + a • v + offset (a*b)
  have hr : r ∈ B := B.add_mem (B.add_mem (B.smul_mem _ hu) (B.smul_mem _ hv))
    (base (constant _))
  have eq : (u+offset a)*(v+offset b) = u*v+r := by
    funext z
    simp only [r,Pi.add_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,offset]
    ring
  rw [eq,shift (le hr)] at mem
  exact ⟨mem,fun t => out (eq.symm ▸ B.add_mem t hr)⟩

variable {S : Reg Input} {x y : Nat}

/-- A genuine first product. The rest of the circuit can be recovered
after replacing the first product by any one with these properties. -/
structure Initial (S : Reg Input) (x y : Nat) : Prop where
  rangeX : x < 4096
  rangeY : y < 4096
  mem : mask x * mask y ∈ S
  out : mask x * mask y ∉ inputs

theorem Possible.initial (p : Possible S) : ∃ x y, Initial S x y := by
  obtain ⟨s,le,_⟩ := p.reduction
  obtain ⟨m,hm,a,va⟩ := encoding s.hx
  obtain ⟨n,hn,b,vb⟩ := encoding s.hy
  have h : s.x*s.y ∈ S := le (s.twoLe (s.oneLe (newMem _ _)))
  have ne := s.first
  rw [va,vb] at h ne
  obtain ⟨_,_,r,_⟩ := p
  obtain ⟨u,v⟩ := strip le_rfl r.base (mask_mem _) (mask_mem _) h ne
  exact ⟨m,n,hm,hn,u,v⟩

theorem Possible.room (p : Possible S) {k : Nat} {W : Reg Input} (r : Run inputs k W)
    (small : k < 9) : ¬ S ≤ W := by
  obtain ⟨_,_,_,t⟩ := p
  intro le
  have lo := finrank_mono (t.trans le)
  have hi := r.dimension
  rw [target_dimension.1] at lo
  omega

def carried (g : Wire Input) (k : Nat) := if k = 1 then g else 0
def gate2 (g : Wire Input) (a b k : Nat) := mask (a ^^^ b) * (mask a + carried g k)
structure Second (S : Reg Input) (g : Wire Input) (a b k : Nat) : Prop where
  rangeA : a < 4096
  rangeB : b < 4096
  bit : k = 0 ∨ k = 1
  mem : gate2 g a b k ∈ S
  out : gate2 g a b k ∉ addGate inputs g

theorem Possible.second (p : Possible S) (q : Initial S x y) :
    ∃ a b k, Second S (mask x * mask y) a b k := by
  let g := mask x * mask y
  let W := addGate inputs g
  have small : ¬S ≤ W := p.room (Run.start.gate (mask_mem x) (mask_mem y)) (by decide)
  obtain ⟨_,_,r,_⟩ := p
  have le : W ≤ S := extend_space r.base q.mem
  obtain ⟨u,hu,v,hv,mem,out⟩ := r.escapeOne le small
  obtain ⟨c,hc,i,hi⟩ := encoding hu
  have h : ∃ a, a < 4096 ∧ ∃ k, (k=0 ∨ k=1) ∧
      ∃ j, v = (mask a + carried g k) + offset j := by
    rcases split_span hv with e|e
    · obtain ⟨a,ha,j,hj⟩ := encoding e
      exact ⟨a,ha,0,Or.inl rfl,j,by simpa [carried]⟩
    · obtain ⟨a,ha,j,hj⟩ := encoding e
      exact ⟨a,ha,1,Or.inr rfl,j,by rw [carried,ite_eq_left rfl,add_right_comm,← hj,add_assoc,twice,add_zero]⟩
  obtain ⟨a,ha,k,hk,j,hj⟩ := h
  rw [hi,hj] at mem out
  have hG : carried g k ∈ W := by
    unfold carried; split
    · exact newMem _ _
    · exact zero_mem _
  have hV := W.add_mem ((old _ _) (mask_mem a)) hG
  obtain ⟨m,n⟩ := strip (old inputs g) le ((old _ _) (mask_mem c)) hV mem out
  refine ⟨a,a ^^^ c,k,ha,Nat.xor_lt_two_pow (n:=12) ha hc,hk,?_,?_⟩ <;>
    rw [gate2,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  · exact m
  · exact n

namespace Second
variable {g : Wire Input} {a b k : Nat}

theorem transfer {i j : Nat} (r : Second S g a b k) (le : inputs ≤ S)
    (hi : i < 4096) (hj : j < 4096) {z : Wire Input}
    (hz : z ∈ inputs) (e : gate2 g i j k = gate2 g a b k + z) :
    Second S g i j k := by
  refine ⟨hi,hj,r.bit,?_,?_⟩
  · rw [e]; exact S.add_mem r.mem (le hz)
  · rw [e,shift ((old inputs g) hz)]; exact r.out

theorem exchange (r : Second S g a b k) (le : inputs ≤ S) :
    Second S g b a k := by
  apply r.transfer le r.rangeB r.rangeA (mask_mem (a ^^^ b))
  have z : mask b + carried g k = mask a + carried g k + mask (a ^^^ b) := by
    rw [mask_xor,add_right_comm,← add_assoc,twice,zero_add]
  rw [gate2,gate2,Nat.xor_comm b,z,mul_add,square]

theorem flip (r : Second S g a b 0) (le : inputs ≤ S) :
    Second S g a (a ^^^ b) 0 := by
  apply r.transfer le r.rangeA (Nat.xor_lt_two_pow (n:=12) r.rangeA r.rangeB) (mask_mem a)
  simp only [gate2,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,carried,zero_ne_one,↓reduceIte,
    add_zero,mask_xor,add_mul,square]
  rw [add_comm (mask a),add_assoc,twice,add_zero]

theorem distinct (r : Second S g a b k) : a ≠ b := by
  intro h
  apply r.out
  rw [gate2,h,Nat.xor_self,mask_zero,zero_mul]
  exact zero_mem _

theorem ordered (r : Second S g a b k) (le : inputs ≤ S) :
    ∃ i j, Second S g i j k ∧ j < i ∧ (k=0 → i ^^^ j < j) := by
  have swap := r.exchange le
  rcases r.bit with rfl|rfl
  · have ac := r.flip le
    have ca := ac.exchange le
    have bc : Second S g b (a ^^^ b) 0 := by rw [Nat.xor_comm]; exact swap.flip le
    have cb := bc.exchange le
    have d := r.distinct
    have e := ac.distinct
    have f := bc.distinct
    have t : a ^^^ (a ^^^ b) = b := by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    have s : b ^^^ (a ^^^ b) = a := by rw [Nat.xor_comm a b,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
    by_cases h : a ^^^ b < b ∧ b < a
    · exact ⟨_,_,r,h.2,fun _ => h.1⟩
    by_cases i : a ^^^ b < a ∧ a < b
    · exact ⟨_,_,swap,i.2,fun _ => by rw [Nat.xor_comm]; exact i.1⟩
    by_cases j : a < a ^^^ b ∧ a ^^^ b < b
    · exact ⟨_,_,bc,j.2,fun _ => by rw [s]; exact j.1⟩
    by_cases l : b < a ^^^ b ∧ a ^^^ b < a
    · exact ⟨_,_,ac,l.2,fun _ => by rw [t]; exact l.1⟩
    by_cases z : b < a
    · exact ⟨_,_,ca,by omega,fun _ => by rw [Nat.xor_comm,t]; exact z⟩
    · exact ⟨_,_,cb,by omega,fun _ => by rw [Nat.xor_comm,s]; omega⟩
  · rcases Nat.lt_or_gt_of_ne r.distinct with h|h
    · exact ⟨_,_,swap,h,by simp⟩
    · exact ⟨_,_,r,h,by simp⟩
end Second

/-- The masks and order conventions of the first two gates. -/
structure Normal (s : Three inputs) (x y a b k : Nat) : Prop where
  xBound : x < 4096
  yBound : y < 4096
  aBound : a < 4096
  bBound : b < 4096
  mode : k=0 ∨ k=1
  order : b < a
  order0 : k=0 → a ^^^ b < b
  left : s.x = mask x
  right : s.y = mask y
  mixed : s.v = mask a + carried s.g k
  plain : s.c = mask (a ^^^ b)

theorem Possible.complete (p : Possible S) (q : Initial S x y) :
    ∃ a b k, ∃ s : Three inputs, s.space ≤ S ∧ Candidate s ∧ Normal s x y a b k := by
  obtain ⟨a₀,b₀,k,d⟩ := p.second q
  have base : inputs ≤ S := by obtain ⟨_,_,r,_⟩ := p; exact r.base
  obtain ⟨a,b,e,l,j⟩ := d.ordered base
  let g := mask x * mask y
  let v := mask a + carried g k
  let c := mask (a ^^^ b)
  have t : v ∈ addGate inputs g := by
    apply add_mem ((old inputs g) (mask_mem _))
    unfold carried
    split
    · exact newMem _ _
    · exact zero_mem _
  have ct : c ∈ inputs := mask_mem _
  have low := ((Run.start.gate (mask_mem x) (mask_mem y)).gate ((old _ g) ct) t)
  have lt := p.room low (by decide)
  have inS : addGate (addGate inputs g) (c*v) ≤ S :=
    extend_space (extend_space base q.mem) e.mem
  obtain ⟨n,hn,r,out⟩ := p
  obtain ⟨u,hu,w,hw,hp,hne⟩ := r.escape ((old inputs g).trans (old _ (c*v))) lt
  let s : Three inputs := ⟨_,_,v,c,u,w,mask_mem x,mask_mem y,t,ct,hu,hw,q.out,e.out,hne⟩
  have ss : s.space ≤ S := extend_space inS hp
  have pp : Possible S := ⟨n,hn,r,out⟩
  exact ⟨a,b,k,s,ss,pp.candidate ss,q.rangeX,q.rangeY,e.rangeA,e.rangeB,e.bit,l,j,rfl,rfl,rfl,rfl⟩

theorem normalized (h : achievable 13) :
    ∃ x y a b k, ∃ s : Three inputs, Candidate s ∧ Normal s x y a b k ∧
      ∃ m n, Search.plane m n ∧ ThirdOK s m ∧ ThirdOK s n ∧ ThirdOK s (m ^^^ n) := by
  obtain ⟨j,hj,S,r,t⟩ := can_target h
  have p : Possible S := ⟨j,hj,r,t⟩
  obtain ⟨x,y,q⟩ := p.initial
  obtain ⟨a,b,k,s,_,c,e⟩ := p.complete q
  exact ⟨x,y,a,b,k,s,c,e,third_plane c⟩
end Fourteen.Matrix
