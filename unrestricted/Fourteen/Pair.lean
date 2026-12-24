module
public import Fourteen.Prices
public import Fourteen.Checked
@[expose] public section
namespace Fourteen.Matrix
open Search
variable {h : Tables} {s : Three inputs} {x y a b k r u : Nat}

theorem Normal.force (d : Normal s x y a b k) (c : Candidate s) :
    Forces x y a k ∧ Forces x y b k ∧ Forces x y (a ^^^ b) 0 := by
  have sum : s.v + s.c = mask b + carried s.g k := by
    rw [d.mixed,d.plain,mask_xor,add_add_add_comm,twice,zero_add,add_comm]
  have e (f) (g : Kills f (mask x) (mask y)) (t : Kills f s.v s.c) :
      sliced inputs target 11 f := by
    rw [← d.left,← d.right] at g
    exact (survives_second c.cuts g t).2.2
  have eq : s.g = mask x * mask y := by rw [Three.g,d.left,d.right]
  refine ⟨fun f g t => e _ g (Or.inl ?_),fun f g t => e _ g (Or.inr (Or.inr ?_)),
    fun f g t => e _ g (Or.inr (Or.inl ?_))⟩
  · rwa [d.mixed,eq]
  · rwa [sum,eq]
  · rw [d.plain]; simpa [carried] using t

theorem Normal.no_block (d : Normal s x y a b k) (c : Candidate s)
    (t : tables 2 = some h) (r : Ready x y) (z : Start h x y) (prices : Prices h) :
    ¬(inside x && inside y && inside a && inside b) = true := by
  intro fail
  simp only [Bool.and_eq_true_iff] at fail
  obtain ⟨⟨⟨hx,hy⟩,ha⟩,hb⟩ := fail
  have lg : Local s.g := by
    rw [Three.g,d.left,d.right]
    exact (local_mask hx).mul (local_mask hy)
  have lh : Local s.h := by
    rw [Three.h,d.mixed,d.plain,mask_xor]
    apply ((local_mask ha).add (local_mask hb)).mul
    apply (local_mask ha).add
    unfold carried; split
    · exact lg
    · exact fun _ _ => rfl
  obtain ⟨l,hl,out,e,ne,ob⟩ := c.localCase lg lh
  obtain ⟨m,hm,i,eq⟩ := encoding hl
  have ext : ¬inside m := fun a => out (by
    rw [eq]
    exact (local_mask a).add (fun _ _ => rfl))
  have test (k' : Nat) (he : ∀ g : Wire Input, carried g k' = e • g) : Forces x y m k' := by
    intro f kill o
    rw [← d.left,← d.right] at kill o
    apply ob f kill
    rw [eq,add_right_comm,shift_constant,← he]
    exact o
  have bl := Bool.and_eq_true_iff.mpr (And.intro hx hy)
  rcases bit_cases e with rfl|rfl
  · have w := test 0 (by simp [carried])
    have q := no_repeat t z bl hm (w.common r prices (Or.inl rfl) hm) ext
    exact ne rfl (eq.symm ▸ pure_mask hm q.1 i)
  · have w := test 1 (by simp [carried])
    have q := no_repeat t z bl hm (w.common r prices (Or.inr rfl) hm) ext
    exact Bool.noConfusion (q.2.symm.trans (w.shifted r prices hm))

theorem Normal.pair (d : Normal s x y a b k) (c : Candidate s)
    (t : tables 2 = some h) (r : Ready x y) (z : Start h x y) (prices : Prices h) :
    Pair h x y a b k := by
  obtain ⟨f,g,w⟩ := d.force c
  have plain : ¬pureForm (a ^^^ b) := fun e =>
    c.second (by rw [d.plain]; exact mask_pure (bits12 d.aBound d.bBound) e)
  have good := w.common r prices (Or.inl rfl) (bits12 d.aBound d.bBound)
  refine ⟨z,d.aBound,d.bBound,d.mode,f.common r prices d.mode d.aBound,
    g.common r prices d.mode d.bBound,?_⟩
  have nob := d.no_block c t r z prices
  have ba := d.order
  unfold secondOK
  rw [Bool.and_eq_true_iff]
  refine ⟨?_,?_⟩
  · simp [ba,plain,good,nob]
  rcases d.mode with i|i
  · have v : s.v = mask a := by simp [d.mixed,i,carried]
    have e := c.secondLinear (by rw [v]; exact mask_mem _)
    have w : s.c + s.v = mask b := by rw [d.plain,v,mask_xor,add_right_comm,twice,zero_add]
    have aa : ¬pureForm a := fun j => e.1 (by rw [v]; exact mask_pure d.aBound j)
    have bb : ¬pureForm b := fun j => e.2 (by rw [w]; exact mask_pure d.bBound j)
    simp [i,d.order0 i,aa,bb]
  · subst k
    simp [f.shifted r prices d.aBound,g.shifted r prices d.bBound]
end Fourteen.Matrix
