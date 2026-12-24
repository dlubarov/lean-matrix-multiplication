module
public import Fourteen.Beginning
@[expose] public section

/-! Work with exact affine representatives. Translating a cut can make
the product zero or leave a nonconstant input to a later multiplication. -/
namespace Fourteen
open Submodule
variable {X : Type} {B T : Reg X} {f : X → X}
variable {l r w a p q : Wire X}

def ConstantOn (f : X → X) (l : Wire X) : Prop :=
  restrictW f l = 0 ∨ restrictW f l = 1
def Kills (f : X → X) (l r : Wire X) :=
  ConstantOn f l ∨ ConstantOn f r ∨ ConstantOn f (l+r)

/-- The two exact residuals on a factor cut, for all three factors. -/
theorem residual (h : Kills f l r) :
    (ConstantOn f l ∧
      (restrictW f (l*r) = 0 ∨ restrictW f (l*r) = restrictW f r)) ∨
    ((ConstantOn f r ∨ ConstantOn f (l+r)) ∧
      (restrictW f (l*r) = 0 ∨ restrictW f (l*r) = restrictW f l)) := by
  change (ConstantOn f l ∧ (restrictW f l * restrictW f r = 0 ∨ _)) ∨ _
  have mul : restrictW f (l*r) = restrictW f l * restrictW f r := rfl
  rcases h with e|e|e
  · refine Or.inl ⟨e,?_⟩
    rcases e with z|z
    · exact Or.inl (by rw [z,zero_mul])
    · exact Or.inr (by rw [mul,z,one_mul])
  · refine Or.inr ⟨Or.inl e,?_⟩
    rcases e with z|z
    · exact Or.inl (by rw [mul,z,mul_zero])
    · exact Or.inr (by rw [mul,z,mul_one])
  · refine Or.inr ⟨Or.inr e,?_⟩
    have val : restrictW f (l*r) = restrictW f l * restrictW f (l+r) + restrictW f l := by
      rw [mul,map_add,mul_add,square,add_comm _ (_*_),add_assoc,twice,add_zero]
    rcases e with z|z
    · exact Or.inr (by rw [val,z,mul_zero,zero_add])
    · exact Or.inl (by rw [val,z,mul_one,twice])

theorem Kills.falls (e : Kills f l r) (hl : Falls B f l) (hr : Falls B f r) :
    Falls B f (l*r) := by
  unfold Falls
  rcases residual e with ⟨_,z|z⟩|⟨_,z|z⟩ <;> rw [z]
  · exact zero_mem _
  · exact hr
  · exact zero_mem _
  · exact hl

theorem falls_of_eq (hl : l ∈ B) (e : restrictW f p = restrictW f l) : Falls B f p :=
  mem_map.mpr ⟨_,hl,e.symm⟩

theorem residual_second {e : F} (h : restrictW f p = restrictW f w)
    (hc : ConstantOn f a) (ht : q = a + e • p) :
    ConstantOn f (q + e • w) := by
  have d : restrictW f (q + e • w) = restrictW f a := by
    rw [ht,map_add,map_add,map_smul,map_smul,h,add_assoc,twice,add_zero]
  unfold ConstantOn
  rwa [d]

theorem on_two {i j : F} (a : Wire X) (g h : Wire X)
    (e : restrictW f p = restrictW f g) (d : restrictW f q = restrictW f h) :
    restrictW f (a + i • p + j • q) = restrictW f (a + i • g + j • h) := by
  simp only [map_add,map_smul,e,d]

theorem survives_second {s : Three B} (h : Survives T s)
    (e : Kills f s.x s.y) (d : Kills f s.v s.c) :
    Falls B f s.g ∧ Falls B f s.h ∧ sliced B T 11 f := by
  have free (x) (hx : x ∈ B) : Falls B f x := mem_map_of_mem hx
  have g : Falls B f s.g := e.falls (free _ s.hx) (free _ s.hy)
  have v : Falls B f s.v :=
    falls_extend le_rfl g (mem_map_of_mem s.hv)
  have q : Falls B f s.h := by
    rw [Three.h,mul_comm]
    exact d.falls v (free _ s.hc)
  exact ⟨g,q,h.second f g q⟩

theorem survives_third {s : Three B} (h : Survives T s)
    (e : Falls B f s.g) (d : Falls B f s.h) (z : Kills f s.u s.w) :
    sliced B T 10 f := by
  have le : s.two.map (restrictW f) ≤ B.map (restrictW f) :=
    falls_extend (falls_extend le_rfl e) d
  exact h.third f e d (z.falls (le (mem_map_of_mem s.hu)) (le (mem_map_of_mem s.hw)))

theorem must_keep {s : Three B} (h : Survives T s)
    (e : Kills f s.x s.y) (d : Kills f s.v s.c) (hard : ¬sliced B T 10 f) :
    ¬ ConstantOn f s.u ∧ ¬ ConstantOn f s.w ∧ ¬ ConstantOn f (s.u+s.w) := by
  obtain ⟨g,m,_⟩ := survives_second h e d
  exact ⟨fun t => hard (survives_third h g m (Or.inl t)),
    fun t => hard (survives_third h g m (Or.inr (Or.inl t))),
    fun t => hard (survives_third h g m (Or.inr (Or.inr t)))⟩
end Fourteen
