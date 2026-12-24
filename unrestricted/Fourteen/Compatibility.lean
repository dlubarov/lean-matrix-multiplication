module
public import Fourteen.Valid
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule
variable {h : Tables} {s : Three inputs} {S : Reg Input} {x y a b k m n z : Nat}

theorem short_mask (g h : Wire Input) (hz : z < 4096) : wire14 g h z = mask z := by
  have v : z &&& 4095 = z := (Nat.and_two_pow_sub_one_eq_mod z 12).trans (Nat.mod_eq_of_lt hz)
  have a : z.testBit 12 = false := by rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt hz]; rfl
  have b : z.testBit 13 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt (show z < 2^13 by omega)]; rfl
  simp [wire14,v,bit,a,b]

theorem Appears.product (e : Appears s z) (sub : s.space ≤ S) :
    ∃ c, ∃ v ∈ s.two, (wire14 s.g s.h z + offset c) * v ∈ S ∧
      (wire14 s.g s.h z + offset c) * v ∉ s.two := by
  have t : s.u*s.w ∈ S := sub (newMem _ _)
  have out : s.u*s.w ∉ s.two := s.third
  obtain ⟨c,g|g|g⟩ := e
  · exact ⟨c,_,s.hw,by rw [← g]; exact t,by rw [← g]; exact out⟩
  · exact ⟨c,_,s.hu,by rw [← g,mul_comm]; exact t,by rw [← g,mul_comm]; exact out⟩
  · have val : (s.u+s.w)*s.w = s.u*s.w+s.w := by rw [add_mul,square]
    have w : s.w ∈ s.two := s.hw
    exact ⟨c,_,w,by rw [← g,val]; exact S.add_mem t (sub (s.twoLe w)),
      by rwa [← g,val,shift w]⟩

theorem Appears.low (e : Appears s z) (sub : s.space ≤ S) (p : Possible S) (hz : z < 4096) :
    ¬pureForm z ∧ ∀ q ∈ s.two, q ∉ inputs → ∀ f, Falls inputs f q →
      ConstantOn f (mask z) → sliced inputs target 11 f := by
  obtain ⟨c,v,hv,mem,out⟩ := e.product sub
  rw [short_mask _ _ hz] at mem out
  have vs := sub (s.twoLe hv)
  constructor
  · intro pure
    exact out (extend_space ((old inputs s.g).trans s.oneLe) hv
      (p.later (inputs.add_mem (mask_mem _) (constant _)) vs mem (pure_mask hz pure c)))
  intro q hq nq f a b
  obtain ⟨j,hj,r,t⟩ := p
  have save (w) (hw : w ∈ S) (ne : w ∉ s.two) (zero : restrictW f w = 0) :
      sliced inputs target 11 f := by
    have falls : Falls inputs f w := by unfold Falls; rw [zero]; exact zero_mem _
    have small := extend_space ((old inputs s.g).trans s.oneLe) hq
    exact r.save (d := 2) t (extend_space (small.trans (s.twoLe.trans sub)) hw) f
      (falls_extend (falls_extend le_rfl a) falls)
      ((Nat.succ_le_succ (grow nq)).trans (grow (fun t => ne (small t)))) hj
  have val : restrictW f ((mask z + offset c)*v) =
      restrictW f (mask z + offset c) * restrictW f v := rfl
  rcases (shift_constant _ c).mpr b with rfl'|rfl'
  · exact save _ mem out (by rw [val,rfl',zero_mul])
  · exact save _ (S.add_mem mem vs) (by rwa [shift hv]) (by rw [map_add,val,rfl',one_mul,twice])

theorem Normal.zero_ready (d : Normal s x y a b 0) (c : Candidate s) : Ready a b := by
  have v : s.v = mask a := by simp [d.mixed,carried]
  have e := c.secondLinear (by rw [v]; exact mask_mem _)
  have w : s.c + s.v = mask b := by rw [d.plain,v,mask_xor,add_right_comm,twice,zero_add]
  refine ⟨d.aBound,d.bBound,Ne.symm (Nat.ne_of_lt d.order),
    Nat.ne_of_gt (Nat.zero_lt_of_lt (d.order0 rfl)),?_⟩
  intro r hr u
  have p := mask_pure (side d.aBound d.bBound hr) u
  simp at hr
  rcases hr with t|t|t <;> subst r
  · exact e.1 (by rwa [v])
  · exact e.2 (by rwa [w])
  · exact c.second (by rwa [d.plain])

theorem Normal.compat (d : Normal s x y a b k) (c : Candidate s)
    (p : Possible S) (sub : s.space ≤ S) (prices : Prices h) (r : Ready x y)
    (e : Appears s z) (hz : z < 4096) :
    (!pureForm z && common h x y z && (k == 1 || common h a b z)) = true := by
  obtain ⟨l,low⟩ := e.low sub p hz
  have one : Forces x y z 0 := by
    intro f u v
    rw [← d.left,← d.right] at u
    exact low _ (s.oneLe (newMem _ _)) s.first f
      (u.falls (mem_map_of_mem s.hx) (mem_map_of_mem s.hy)) (by simpa [carried] using v)
  have first := one.common r prices (Or.inl rfl) hz
  rcases d.mode with i|i
  · subst k
    have two : Forces a b z 0 := by
      intro f u v
      have j : s.h = mask a*mask b + mask a := by
        simp [Three.h,d.plain,d.mixed,carried,mask_xor,mul_add,mul_comm,add_comm]
      have bnd : Falls inputs f s.h := by
        have g := u.falls (B:=inputs) (mem_map_of_mem (mask_mem _)) (mem_map_of_mem (mask_mem _))
        unfold Falls
        rw [j,map_add]
        exact (inputs.map _).add_mem g (mem_map_of_mem (mask_mem a))
      exact low _ (newMem _ _) (fun m => s.second ((old inputs s.g) m)) f bnd
        (by simpa [carried] using v)
    have second := two.common (d.zero_ready c) prices (Or.inl rfl) hz
    simp [l,first,second]
  · simp [i,l,first]
end Fourteen.Matrix
