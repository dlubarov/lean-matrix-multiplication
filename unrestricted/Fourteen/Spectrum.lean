module
public import Fourteen.Quadratic
@[expose] public section
namespace Fourteen

/-! A nonzero Walsh coefficient of a quadratic given by two pairs has
one of sixteen possible signed frequencies. Only necessity is needed,
so the four linear forms need not be certified independent. -/
variable {X : Type} [Fintype X]

def hasSign (c : F) (w : Wire X) := 0 < sign c * bias w

theorem choose_pair (w l m : Wire X) (c : F) (h : hasSign c (w+l*m)) :
    ∃ a b : F, hasSign (c+a*b) (w + a • l + b • m) := by
  have e : hasSign c w ∨ hasSign c (w+l) ∨ hasSign c (w+m) ∨ hasSign (c+1) (w+l+m) := by
    have z := bias_and w l m
    rcases bit_cases c with rfl|rfl
    · simp only [hasSign,zero_add,show sign 0 = 1 from rfl,show sign 1 = -1 from rfl,
        one_mul,neg_one_mul] at h ⊢
      omega
    · simp only [hasSign,bit_twice,show sign 0 = 1 from rfl,show sign 1 = -1 from rfl,
        one_mul,neg_one_mul] at h ⊢
      omega
  rcases e with t|t|t|t
  · exact ⟨0,0,by simpa⟩
  · exact ⟨1,0,by simpa⟩
  · exact ⟨0,1,by simpa⟩
  · exact ⟨1,1,by simpa⟩

variable [AddCommGroup X]
theorem affine_sign {w : Wire X} (hw : w ∈ affine X) {c : F} (h : hasSign c w) :
    w = fun _ => c := by
  have e (x : X) : w x = w 0 := by
    by_contra ne
    have t : delta w x 0 = 1 := by
      rw [delta_zero]
      exact (by decide : ∀ a b : F, a ≠ b → a+b=1) _ _ ne
    have z := bias_zero_of_flip w x fun y =>
      (by decide : ∀ a b : F, a+b=1 → a=b+1) _ _ ((hw x y).trans t)
    simp [hasSign,z] at h
  have le : bias w = (Fintype.card X : ℤ) * sign (w 0) := by
    unfold bias
    simp [e]
  have z : w 0 = c := by
    unfold hasSign at h
    rw [le] at h
    rcases bit_cases (w 0) with a|a <;> rcases bit_cases c with b|b <;>
      simp only [a,b,show sign 0 = 1 from rfl,show sign 1 = -1 from rfl,
        one_mul,neg_one_mul,mul_one,mul_neg] at h ⊢ <;> omega
  exact funext fun x => (e x).trans z

def frequency (w l m u v : Wire X) (c : F) : Prop :=
  ∃ a b i j : F, ∀ x,
    w x = a * l x + b * m x + i * u x + j * v x + (c + a*b + i*j)

/-- A signed frequency is a necessary condition for a specified bias sign. -/
theorem spectrum {w l m u v : Wire X} {c : F}
    (hw : w ∈ affine X) (hl : l ∈ affine X) (hm : m ∈ affine X)
    (hu : u ∈ affine X) (hv : v ∈ affine X) (h : hasSign c (w+l*m+u*v)) :
    frequency w l m u v c := by
  obtain ⟨i,j,hij⟩ := choose_pair _ _ _ _ h
  rw [add_right_comm w (l*m),add_right_comm _ (l*m)] at hij
  obtain ⟨a,b,g⟩ := choose_pair _ _ _ _ hij
  let B := affine X
  have e := affine_sign (B.add_mem (B.add_mem (B.add_mem (B.add_mem hw (B.smul_mem i hu))
    (B.smul_mem j hv)) (B.smul_mem a hl)) (B.smul_mem b hm)) g
  refine ⟨a,b,i,j,fun x => ?_⟩
  have z := congrFun e x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at z
  rw [add_right_comm c (a*b), ← z]
  calc
    w x = w x + ((i*u x+j*v x+(a*l x+b*m x)) + (i*u x+j*v x+(a*l x+b*m x))) := by
      rw [bit_twice,add_zero]
    _ = _ := by ac_rfl

/-- A condition expressed using only products and equality of functions.
The second part applies to whichever decomposition a verifier chooses. -/
def Signed (z : Wire X) (c : F) :=
  (∃ l ∈ affine X, ∃ m ∈ affine X, ∃ u ∈ affine X, ∃ v ∈ affine X,
    z = (fun _ => c) + l*m + u*v) ∧
  ∀ w ∈ affine X, ∀ l ∈ affine X, ∀ m ∈ affine X, ∀ u ∈ affine X, ∀ v ∈ affine X,
    z = w + l*m + u*v → frequency w l m u v c

def Match (q a b : Wire X) : Prop :=
  Signed q 0 ∧ Signed (q+a) 0 ∧ Signed (q+b) 0 ∧ Signed (q+a+b) 1

variable [Module F X]
theorem signed_of_sharp {w : Wire X} {c : F}
    (hw : w ∈ quadratic X) (n : ¬ordinary w)
    (e : 4 * bias w = (Fintype.card X : ℤ) * sign c) : Signed w c := by
  refine ⟨four_equality hw n e,?_⟩
  intro p hp l hl m hm u hu v hv eq
  apply spectrum hp hl hm hu hv
  rw [← eq]
  have pos := Fintype.card_pos (α := X)
  unfold hasSign
  rcases bit_cases c with rfl|rfl <;>
    simp only [show sign 0 = 1 from rfl,show sign 1 = -1 from rfl,
      one_mul,mul_one,mul_neg,neg_one_mul] at e ⊢ <;> omega

theorem Tight.matches {T P : Reg X} {a b q : Wire X}
    (t : Tight q a b) (ht : T ≤ quadratic X) (hp : P ≤ T)
    (covers : ∀ w ∈ T, ordinary w → w ∈ P)
    (ha : a ∈ P) (hb : b ∈ P) (hq : q ∈ T) (ne : q ∉ P) : Match q a b := by
  have s (w : Wire X) (hw : w ∈ T) (hn : w ∉ P) (c : F)
      (e : 4*bias w = (Fintype.card X : ℤ) * sign c) :=
    signed_of_sharp (ht hw) (mt (covers _ hw) hn) e
  have l := T.add_mem hq (hp ha)
  have m := mt (shift ha).mp (show q ∉ P from ne)
  exact ⟨s _ hq ne 0 (by simpa [sign] using t.1),
    s _ l m 0 (by simpa [sign] using t.2.1),
    s _ (T.add_mem hq (hp hb)) (mt (shift hb).mp ne) 0 (by simpa [sign] using t.2.2.1),
    s _ (T.add_mem l (hp hb)) (mt (shift hb).mp m) 1 (by simpa [sign] using t.2.2.2)⟩
end Fourteen
