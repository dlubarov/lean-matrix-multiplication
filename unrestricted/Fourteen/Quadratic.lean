module
public import Fourteen.Substitution
@[expose] public section

/-! Quadratics on an arbitrary binary vector space. If a quadratic is
neither affine nor one product modulo affines, split off two paired
products. Each split doubles its bias exactly. -/
namespace Fourteen
open Submodule
variable {X : Type} [AddCommGroup X]

def affine (X : Type) [AddCommGroup X] : Reg X where
  carrier := {w | ∀ a, ConstDiff w a}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro w v h g a x
    have t (z : X) : delta (w+v) a z = delta w a z + delta v a z := by
      simp only [delta,Pi.add_apply]; ac_rfl
    rw [t,h a x,g a x,t]
  smul_mem' := by
    intro c w h a x
    simpa only [delta,Pi.smul_apply,smul_add] using congrArg (c • ·) (h a x)

def quadratic (X : Type) [AddCommGroup X] : Reg X where
  carrier := {w | ∀ a, delta w a ∈ affine X}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := by
    intro w v h g a
    have z : delta (w+v) a = delta w a + delta v a := by
      funext x
      simp only [delta,Pi.add_apply]; ac_rfl
    rw [z]
    exact (affine X).add_mem (h a) (g a)
  smul_mem' := by
    intro c w h a
    have z : delta (c • w) a = c • delta w a := by
      funext x
      simp only [delta,Pi.smul_apply,smul_add]
    rw [z]
    exact (affine X).smul_mem _ (h a)

def ordinary (w : Wire X) : Prop :=
  ∃ l ∈ affine X, ∃ m ∈ affine X, w + l*m ∈ affine X

theorem const_mem (c : F) : (fun _ : X => c) ∈ affine X := fun _ _ => rfl

theorem affine_quad : affine X ≤ quadratic X := by
  intro w hw a
  rw [show delta w a = fun _ => delta w a 0 from funext (hw a)]
  exact const_mem _

theorem affine_product {l m : Wire X} (hl : l ∈ affine X) (hm : m ∈ affine X) :
    l*m ∈ quadratic X := by
  intro a
  let r := delta l a 0
  let s := delta m a 0
  have e : delta (l*m) a = r • m + s • l + (fun _ => r*s) := by
    funext x
    exact (by decide : ∀ a b c d r s : F, a+b=r → c+d=s →
      a*c+b*d = r*d+s*b+r*s) _ _ _ _ _ _ (hl a x) (hm a x)
  rw [e]
  exact (affine X).add_mem ((affine X).add_mem
    ((affine X).smul_mem _ hm) ((affine X).smul_mem _ hl)) (const_mem _)

variable [Module F X]
theorem vector_twice (x : X) : x+x = 0 := by
  simpa using (add_smul (1:F) 1 x).symm.trans (by rw [bit_twice,zero_smul])

omit [Module F X] in
theorem delta_symm (w : Wire X) (a b : X) : delta (delta w a) b 0 = delta (delta w b) a 0 := by
  simp only [delta,zero_add,add_comm b a]
  ac_rfl

theorem delta_self (w : Wire X) (a x : X) : delta w a (x+a) = delta w a x := by
  unfold delta
  rw [add_assoc, vector_twice, add_zero, add_comm]

variable [Fintype X]
omit [Module F X] in
theorem bias_zero_of_flip (w : Wire X) (a : X) (h : ∀ x, w (x+a) = w x + 1) :
    bias w = 0 := by
  have eq : bias w = -bias w := by
    unfold bias
    rw [← Finset.sum_neg_distrib]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight a) (fun x => sign (w x))]
    apply Finset.sum_congr rfl
    intro x _
    change sign (w (x+a)) = _
    rw [h]
    exact (by decide : ∀ i : F, sign (i+1) = -sign i) _
  omega

theorem split_product {w : Wire X} (hw : w ∈ quadratic X) (n : w ∉ affine X) :
    ∃ l ∈ affine X, ∃ m ∈ affine X, 2 * bias w = bias (w + l*m) := by
  change ¬∀ a x, delta w a x = delta w a 0 at n
  push Not at n
  obtain ⟨a,b,ne⟩ := n
  let l := delta w a
  let m := delta w b
  have t : delta l b 0 = 1 := by
    rw [delta_zero]
    exact (by decide : ∀ a b : F, a ≠ b → a+b=1) _ _ ne
  have t' : delta m a 0 = 1 := (delta_symm w b a).trans t
  have flipL (x) : l (x+b) = l x + 1 :=
    (by decide : ∀ a b : F, a+b=1 → a=b+1) _ _ ((hw a b x).trans t)
  have flipM (x) : m (x+a) = m x + 1 :=
    (by decide : ∀ a b : F, a+b=1 → a=b+1) _ _ ((hw b a x).trans t')
  let q := w+l*m
  have va (x) : q (x+a) = q x := by
    simp only [q,Pi.add_apply,Pi.mul_apply,flipM,show l (x+a)=l x from delta_self _ _ _]
    exact (by decide : ∀ x y z : F, x+(x+y)*(z+1)=y+(x+y)*z) _ _ _
  have vb (x) : q (x+b) = q x := by
    simp only [q,Pi.add_apply,Pi.mul_apply,flipL,show m (x+b)=m x from delta_self _ _ _]
    exact (by decide : ∀ x y z : F, x+(z+1)*(x+y)=y+z*(x+y)) _ _ _
  have z1 : bias (q+l) = 0 := bias_zero_of_flip _ b fun x => by
    simp only [Pi.add_apply,vb,flipL,add_assoc]
  have z2 : bias (q+m) = 0 := bias_zero_of_flip _ a fun x => by
    simp only [Pi.add_apply,va,flipM,add_assoc]
  have z3 : bias (q+l+m) = 0 := bias_zero_of_flip _ a fun x => by
    simp only [Pi.add_apply,va,flipM,show l (x+a)=l x from delta_self _ _ _,add_assoc]
  refine ⟨l,hw a,m,hw b,?_⟩
  have i := bias_and q l m
  rw [z1,z2,z3,show q+l*m=w by simp [q,add_assoc]] at i
  simpa using i

omit [AddCommGroup X] [Module F X] in
theorem bias_range (w : Wire X) : |bias w| ≤ (Fintype.card X : ℤ) := by
  have a := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : X => (-1:ℤ))
    (g := fun x => sign (w x)) (fun x _ => (by decide : ∀ a : F, -1 ≤ sign a) _)
  have b := Finset.sum_le_sum (s := Finset.univ) (f := fun x => sign (w x))
    (g := fun _ : X => (1:ℤ)) (fun x _ => (by decide : ∀ a : F, sign a ≤ 1) _)
  apply abs_le.mpr
  simpa [bias] using And.intro a b

omit [AddCommGroup X] [Module F X] in
theorem bias_exact (w : Wire X) {c : F}
    (h : bias w = (Fintype.card X : ℤ) * sign c) : w = fun _ => c := by
  have e : ∑ x, sign (w x) = ∑ _ : X, sign c := by simpa [bias] using h
  funext x
  rcases bit_cases c with rfl|rfl
  · have z := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun i => sign (w i)) (g := fun _ => sign 0)
      (fun i _ => (by decide : ∀ a : F, sign a ≤ sign 0) _)).mp e x (Finset.mem_univ _)
    exact (by decide : ∀ a : F, sign a = sign 0 → a=0) _ z
  · have z := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (g := fun i => sign (w i)) (f := fun _ => sign 1)
      (fun i _ => (by decide : ∀ a : F, sign 1 ≤ sign a) _)).mp e.symm x (Finset.mem_univ _)
    exact (by decide : ∀ a : F, sign 1 = sign a → a=1) _ z

theorem two_pairs {w : Wire X} (hw : w ∈ quadratic X) (n : ¬ordinary w) :
    ∃ l ∈ affine X, ∃ m ∈ affine X, ∃ u ∈ affine X, ∃ v ∈ affine X,
      4 * bias w = bias (w+l*m+u*v) := by
  have ne : w ∉ affine X := fun h =>
    n ⟨0,zero_mem _,0,zero_mem _,by simpa⟩
  obtain ⟨l,hl,m,hm,e⟩ := split_product hw ne
  obtain ⟨u,hu,v,hv,e'⟩ := split_product
    ((quadratic X).add_mem hw (affine_product hl hm)) (fun x => n ⟨_,hl,_,hm,x⟩)
  exact ⟨l,hl,m,hm,u,hu,v,hv,by omega⟩

theorem four_bound {w : Wire X} (hw : w ∈ quadratic X) (n : ¬ordinary w) :
    |4 * bias w| ≤ (Fintype.card X : ℤ) := by
  obtain ⟨l,_,m,_,u,_,v,_,e⟩ := two_pairs hw n
  rw [e]
  exact bias_range _

theorem four_equality {w : Wire X} (hw : w ∈ quadratic X) (n : ¬ordinary w)
    {c : F} (e : 4 * bias w = (Fintype.card X : ℤ) * sign c) :
    ∃ l ∈ affine X, ∃ m ∈ affine X, ∃ u ∈ affine X, ∃ v ∈ affine X,
      w = (fun _ => c) + l*m + u*v := by
  obtain ⟨l,hl,m,hm,u,hu,v,hv,d⟩ := two_pairs hw n
  have z := bias_exact _ (d.symm.trans e)
  exact ⟨_,hl,_,hm,_,hu,_,hv,by rw [← z,add_right_comm _ (u*v) (l*m),add_assoc w,twice,add_zero,add_assoc,twice,add_zero]⟩

/-- An application-ready version of the one-extra-gate obstruction.
It suffices to cover ordinary products, with no bias premise. -/
theorem quadratic_obstruction {T P : Reg X} {n : ℕ}
    (hb : affine X ≤ P) (hp : P ≤ T) (ht : T ≤ quadratic X) (hne : P ≠ T)
    (covers : ∀ w ∈ T, ordinary w → w ∈ P)
    (bad : ∀ a ∈ P, ∀ b ∈ P, a*b ∉ T → ∃ R : Reg X,
      P ≤ R ∧ R < T ∧ ∀ q ∈ T, q ∉ P → Tight q a b → q ∈ R)
    (budget : Module.finrank F (affine X) + n ≤ Module.finrank F T + 1) :
    ¬Can (affine X) n T :=
  no_one_extra (const_mem 1) hb hp hne
    (fun _ h e => four_bound (ht h) (mt (covers _ h) e)) bad budget
end Fourteen
