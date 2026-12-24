module
public import Fourteen.Pair
@[expose] public section
namespace Fourteen.Matrix
open Search
variable {h : Tables} {s : Three inputs} {x y a b k r u t w z : Nat}

theorem residual_bound (c : Cut) (hu : c.u < 4096) (hw : c.w < 4096) :
    c.residue z < 4096 := by
  unfold Cut.residue
  apply bits12
  · apply bits12
    · rw [show z &&& 4095 = z % 4096 from Nat.and_two_pow_sub_one_eq_mod z 12]
      exact Nat.mod_lt _ (by decide)
    · split <;> omega
  · split <;> omega

theorem actual_second (d : Normal s x y a b k) {f : Input → Input}
    (e : restrictW f s.g = restrictW f (mask u))
    (kill : Kills f (mask (a ^^^ (k*u))) (mask (a ^^^ b)))
    (res : restrictW f (mask (a ^^^ (k*u)) * mask (a ^^^ b)) = restrictW f (mask w)) :
    Kills f s.v s.c ∧ restrictW f s.h = restrictW f (mask w) := by
  have p : restrictW f s.v = restrictW f (mask (a ^^^ (k*u))) := by
    rw [d.mixed]; exact carried_eq d.mode e _
  constructor
  · unfold Kills ConstantOn at *
    rw [d.plain,map_add,p]
    rwa [map_add] at kill
  · rw [Three.h,d.plain,mul_comm]
    change restrictW f s.v * restrictW f _ = _
    rw [p]
    exact res

theorem valid_at (d : Normal s x y a b k) (c : Candidate s)
    (pr : Prices h) (start : Ready x y) (v : ThirdOK s z)
    (hr : r ∈ [x,y,x ^^^ y]) (hu : u ∈ modes x y r)
    (ht : t ∈ [a ^^^ (k*u),b ^^^ (k*u),a ^^^ b])
    (hw : w ∈ modes (a ^^^ (k*u)) (a ^^^ b) t) (keep : h.second r t ≠ 2) :
    h.third r t ((Cut.mk r t u w).residue z) = true := by
  have l := shifted_bound start d.mode hu d.aBound
  have m := shifted_bound start d.mode hu d.bBound
  have n := bits12 d.aBound d.bBound
  have te : t < 4096 := by
    simp at ht
    rcases ht with a|a|a <;> rw [a] <;> assumption
  have we : w < 4096 := by
    simp [modes,remnant] at hw
    rcases hw with a|a
    · omega
    · rw [a]; split <;> omega
  have ue : u < 4096 := by
    simp [modes] at hu
    rcases hu with e|e
    · omega
    · rw [e]; exact rem_range start _
  have good : h.second r t ≠ 0 := by
    obtain ⟨pa,pb,pc⟩ := d.force c
    simp at ht
    rcases ht with a|a|a <;> rw [a]
    · exact pa.approved start pr d.mode d.aBound hr hu
    · exact pb.approved start pr d.mode d.bBound hr hu
    · exact common_iff.mp (pc.common start pr (Or.inl rfl) n) _ hr
  have ht' : t ∈ [a ^^^ (k*u),a ^^^ b,(a ^^^ (k*u)) ^^^ (a ^^^ b)] := by
    have e : a ^^^ (k*u) ^^^ (a ^^^ b) = b ^^^ (k*u) := by
      rw [Nat.xor_comm a (k*u),Nat.xor_assoc,← Nat.xor_assoc a a,Nat.xor_self,
        Nat.zero_xor,Nat.xor_comm]
    simp [e]
    simp at ht
    grind
  obtain ⟨i,hi⟩ := factor hr hu
  obtain ⟨j,hj⟩ := factor ht' hw
  apply Bool.of_not_eq_false
  intro bad
  obtain ⟨f,fi,fj,fk,price⟩ := pr.triple _ _ _ (side start.rangeX start.rangeY hr)
    te (residual_bound ⟨r,t,u,w⟩ ue we)
    (start.clean r hr) good keep bad i j
  obtain ⟨g,gr⟩ := hi _ fi
  rw [← d.left,← d.right] at g gr
  obtain ⟨q,qr⟩ := hj _ fj
  obtain ⟨p,xp⟩ := actual_second d gr q qr
  exact price (v.2.2 f ⟨r,t,u,w⟩ g p gr xp fk)

theorem ThirdOK.valid (v : ThirdOK s z) (d : Normal s x y a b k) (c : Candidate s)
    (pr : Prices h) (start : Ready x y) : Valid h x y a b k z := by
  refine ⟨v.2.1,?_⟩
  intro q e
  obtain ⟨r,hr,e⟩ := List.mem_flatMap.mp e
  obtain ⟨u,hu,e⟩ := List.mem_flatMap.mp e
  obtain ⟨t,ht,e⟩ := List.mem_flatMap.mp e
  split at e
  · contradiction
  · rename_i ne
    have keep : h.second r t ≠ 2 := by simpa using ne
    rcases List.mem_cons.mp e with e|e
    · subst q
      exact valid_at d c pr start v hr hu ht (w:=0) (by simp [modes]) keep
    · have a := List.mem_singleton.mp e
      subst q
      exact valid_at d c pr start v hr hu ht (w:=remnant _ _ t) (by simp [modes]) keep
end Fourteen.Matrix
