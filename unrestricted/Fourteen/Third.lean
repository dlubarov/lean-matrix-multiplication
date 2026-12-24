module
public import Fourteen.Mask
@[expose] public section
namespace Fourteen.Matrix
open Submodule Search
variable {g h w : Wire Input}

/-- Decode a 14-bit mask as a parity including two earlier gate outputs. -/
def wire14 (g h : Wire Input) (m : Nat) :=
  mask (m &&& 4095) + bit m 12 • g + bit m 13 • h

theorem wire14_xor (g h : Wire Input) (x y : Nat) :
    wire14 g h (x ^^^ y) = wire14 g h x + wire14 g h y := by
  simp only [wire14,Nat.and_xor_distrib_right,mask_xor,bit_xor,add_smul]
  ac_rfl

theorem pack {m : Nat} (hm : m < 4096) (i j : F) :
    ∃ n, n < 16384 ∧ n &&& 4095 = m ∧ bit n 12 = i ∧ bit n 13 = j := by
  have aux (d : Nat) : d &&& 4095 = d % 4096 := Nat.and_two_pow_sub_one_eq_mod d 12
  refine ⟨m+4096*i.val+8192*j.val,?_⟩
  rw [aux]
  rcases bit_cases i with rfl|rfl <;> rcases bit_cases j with rfl|rfl <;>
    simp only [ZMod.val_zero,ZMod.val_one,bit,Nat.testBit_eq_decide_div_mod_eq,
      show (2:Nat)^12=4096 from rfl, show (2:Nat)^13=8192 from rfl,decide_eq_true_eq] <;>
    split_ifs <;> first | omega | (simp_all; omega)

theorem third_encoding (p : w ∈ addGate (addGate inputs g) h) :
    ∃ n, n < 16384 ∧ ∃ c, w = wire14 g h n + offset c := by
  obtain ⟨l,hl,i,j,rfl⟩ := twoWires p
  obtain ⟨m,hm,c,rfl⟩ := encoding hl
  obtain ⟨n,hn,z,a,b⟩ := pack hm i j
  refine ⟨n,hn,c,?_⟩
  rw [wire14,z,a,b]
  ac_rfl

/-- The search's residue is exactly the remaining linear part when
the first two gates become the specified parities on the cut. -/
theorem cut_residue {f : Input → Input} {c : Cut}
    (a : restrictW f g = restrictW f (mask c.u)) (b : restrictW f h = restrictW f (mask c.w))
    (z : Nat) : restrictW f (wire14 g h z) = restrictW f (mask (c.residue z)) := by
  have d (i v : Nat) : mask (if z.testBit i then v else 0) = bit z i • mask v := by
    unfold bit
    split <;> simp
  simp only [wire14,Cut.residue,mask_xor,d,map_add,map_smul,a,b]

theorem shift_constant {f : Input → Input} (x : Wire Input) (b : F) :
    ConstantOn f (x + offset b) ↔ ConstantOn f x := by
  have k : restrictW f (offset b) = offset b := rfl
  unfold ConstantOn
  rw [map_add,k]
  rcases bit_cases b with rfl|rfl
  · rw [show offset 0 = 0 from rfl,add_zero]
  · rw [show offset 1 = 1 from rfl]
    have a : ∀ q : Wire Input, q+1=0 ↔ q=1 := by
      intro q
      constructor
      · intro e
        simpa [add_assoc] using congrArg (fun w : Wire Input => w+1) e
      · rintro rfl; exact twice _
    rw [a,add_eq_right,or_comm]

theorem third_cut {f : Input → Input} {c : Cut} (d : F) (z : Nat)
    (a : restrictW f g = restrictW f (mask c.u)) (b : restrictW f h = restrictW f (mask c.w)) :
    ConstantOn f (wire14 g h z + offset d) ↔ ConstantOn f (mask (c.residue z)) := by
  rw [shift_constant,ConstantOn,cut_residue a b,ConstantOn]

theorem orient {x y : Nat} (p : Nat → Prop) (a : x ≠ 0) (b : y ≠ 0)
    (d : x ^^^ y ≠ 0) (u : p x) (v : p y) (w : p (x ^^^ y)) :
    ∃ m n, plane m n ∧ p m ∧ p n ∧ p (m ^^^ n) := by
  have r : x ^^^ (x ^^^ y) = y := by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have s : y ^^^ (x ^^^ y) = x := by
    rw [Nat.xor_comm x y,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have xy : x ≠ y := by rintro rfl; exact d (Nat.xor_self x)
  have xz : x ≠ x ^^^ y := fun h => b (by rw [← h,Nat.xor_self] at r; exact r.symm)
  have yz : y ≠ x ^^^ y := fun h => a (by rw [← h,Nat.xor_self] at s; exact s.symm)
  have choose (i j k : Nat) (hi : p i) (hj : p j) (hk : p k) (e : i ^^^ j = k)
      (h : k < j ∧ j < i) : ∃ m n, plane m n ∧ p m ∧ p n ∧ p (m ^^^ n) :=
    ⟨i,j,by simpa [plane,e] using h.symm,hi,hj,e.symm ▸ hk⟩
  by_cases h1 : x ^^^ y < y ∧ y < x
  · exact choose _ _ _ u v w rfl h1
  by_cases h2 : x ^^^ y < x ∧ x < y
  · exact choose _ _ _ v u w (Nat.xor_comm ..) h2
  by_cases h3 : y < x ^^^ y ∧ x ^^^ y < x
  · exact choose _ _ _ u w v r h3
  by_cases h4 : x < x ^^^ y ∧ x ^^^ y < y
  · exact choose _ _ _ v w u s h4
  by_cases h5 : y < x ∧ x < x ^^^ y
  · exact choose _ _ _ w u v ((Nat.xor_comm ..).trans r) h5
  exact choose _ _ _ w v u ((Nat.xor_comm ..).trans s) (by omega)

def ThirdOK (s : Three inputs) (z : Nat) : Prop :=
  z < 16384 ∧ z ≠ 0 ∧
    ∀ f (c : Cut), Kills f s.x s.y → Kills f s.v s.c →
      restrictW f s.g = restrictW f (mask c.u) →
      restrictW f s.h = restrictW f (mask c.w) →
      ConstantOn f (mask (c.residue z)) → sliced inputs target 10 f

def Appears (s : Three inputs) (z : Nat) :=
  ∃ c, let v := wire14 s.g s.h z + offset c
       s.u = v ∨ s.w = v ∨ s.u+s.w = v

def Form (s : Three inputs) (z : Nat) := ThirdOK s z ∧ Appears s z

theorem plane_forms {s : Three inputs} (h : Candidate s) :
    ∃ m n, plane m n ∧ Form s m ∧ Form s n ∧ Form s (m ^^^ n) := by
  obtain ⟨m,hm,i,mi⟩ := third_encoding (show s.u ∈ s.two from s.hu)
  obtain ⟨n,hn,j,nj⟩ := third_encoding (show s.w ∈ s.two from s.hw)
  have ok (z : Nat) (d : F) (bound : z < 16384)
      (kill : ∀ f, ConstantOn f (wire14 s.g s.h z + offset d) → Kills f s.u s.w) :
      ThirdOK s z := by
    refine ⟨bound,?_,?_⟩
    · rintro rfl
      have e : ConstantOn id (wire14 s.g s.h 0 + offset d) := by
        rw [shift_constant,show wire14 s.g s.h 0 = 0 by simp [wire14,bit]]
        exact Or.inl (map_zero _)
      have a : Falls s.two id s.u := mem_map_of_mem s.hu
      have b : Falls s.two id s.w := mem_map_of_mem s.hw
      obtain ⟨w,hw,eq⟩ := mem_map.mp ((kill id e).falls a b)
      change w = s.u*s.w at eq
      exact s.third (eq ▸ hw)
    · intro f c a b g t e
      obtain ⟨u,v,_⟩ := survives_second h.cuts a b
      exact survives_third h.cuts u v (kill _ ((third_cut d z g t).mpr e))
  have l := ok m i hm (fun f e => Or.inl (by rwa [mi]))
  have r := ok n j hn (fun f e => Or.inr (Or.inl (by rwa [nj])))
  have t := ok (m ^^^ n) (i+j) (Nat.xor_lt_two_pow (n := 14) hm hn) (by
    intro f e
    refine Or.inr (Or.inr ?_)
    rw [mi,nj,add_add_add_comm,← wire14_xor]
    exact e)
  refine orient (Form s) l.2.1 r.2.1 t.2.1 ⟨l,i,Or.inl mi⟩ ⟨r,j,Or.inr (Or.inl nj)⟩
    ⟨t,i+j,Or.inr (Or.inr ?_)⟩
  rw [mi,nj,add_add_add_comm,← wire14_xor]
  rfl

theorem third_plane {s : Three inputs} (h : Candidate s) :
    ∃ m n, plane m n ∧ ThirdOK s m ∧ ThirdOK s n ∧ ThirdOK s (m ^^^ n) := by
  obtain ⟨m,n,e,l,r,t⟩ := plane_forms h
  exact ⟨m,n,e,l.1,r.1,t.1⟩
end Fourteen.Matrix
