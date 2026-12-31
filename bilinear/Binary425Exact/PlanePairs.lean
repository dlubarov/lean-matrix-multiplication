import Binary425Exact.RectangleSpan
import Binary425Exact.TruthBits

/-!
# Coordinates for unordered planes

A binary plane has exactly three nonzero points. Store the two with
smallest binary labels. Swapping the basis or adding the first vector
to the second preserves both the determinant and the zero test.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425
open TruthBits425 (get get_zero)

abbrev Point (n : ℕ) := Fin n → F
abbrev Side := ℕ × ℕ
abbrev Code := Side × Side

def vec (n a : ℕ) : Point n := fun i => get i.val a

theorem vec_add (n a b : ℕ) : vec n (a ^^^ b) = vec n a + vec n b :=
  funext fun j => TruthBits425.xor j.val a b

theorem vec_zero (n : ℕ) : vec n 0 = 0 := funext fun _ => get_zero _

def sort2 (a b : ℕ) : Side := if b < a then (b,a) else (a,b)

def plane (a b : ℕ) : Side :=
  let p := sort2 a b
  sort2 p.1 (min p.2 (p.1 ^^^ p.2))

def pool (m : ℕ) : List Side :=
  (List.range m).flatMap fun a =>
    ((List.range m).filter fun b => 0 < a && a < b && b < a ^^^ b).map fun b => (a,b)

theorem mem_pool (m a b : ℕ) :
    (a,b) ∈ pool m ↔ a < m ∧ b < m ∧ 0 < a ∧ a < b ∧ b < a ^^^ b := by
  simp [pool,and_assoc]

theorem sizes : (pool 16).length = 35 ∧ (pool 32).length = 155 := by decide +kernel

def decode (c : Code) : Box :=
  ⟨vec 4 c.1.1,vec 4 c.1.2,vec 5 c.2.1,vec 5 c.2.2⟩

def Legal (c : Code) := c.1 ∈ pool 16 ∧ c.2 ∈ pool 32

inductive Change {n : ℕ} (x y : Point n) : Point n → Point n → Prop
  | start : Change x y x y
  | swap {u v} : Change x y u v → Change x y v u
  | add {u v} : Change x y u v → Change x y u (u+v)

variable {n : ℕ} {x y : Point n}

theorem ordered {a b : ℕ} (h : Change x y (vec n a) (vec n b)) :
    Change x y (vec n (sort2 a b).1) (vec n (sort2 a b).2) := by
  unfold sort2
  split
  · exact h.swap
  exact h

theorem choose_basis (n a b : ℕ) :
    Change (vec n a) (vec n b) (vec n (plane a b).1) (vec n (plane a b).2) := by
  have p := ordered (n := n) (a := a) (b := b) .start
  unfold plane
  apply ordered
  rcases le_total (sort2 a b).2 ((sort2 a b).1 ^^^ (sort2 a b).2) with e|e
  · rw [min_eq_left e]
    exact p
  rw [min_eq_right e,vec_add]
  exact p.add

def EqualData (s t : Box) : Prop :=
  ∀ φ : Dual F Z, det φ s = det φ t ∧ (ZeroOn φ s ↔ ZeroOn φ t)

theorem EqualData.trans {s t u : Box} (h : EqualData s t) (k : EqualData t u) :
    EqualData s u := fun φ => ⟨(h φ).1.trans (k φ).1,(h φ).2.trans (k φ).2⟩

theorem expandL (x y : X) (u : Y) : outer (x+y) u = outer x u + outer y u := by
  ext
  simp [outer,add_mul]

theorem expandR (x : X) (u v : Y) : outer x (u+v) = outer x u + outer x v := by
  ext
  simp [outer,mul_add]

theorem cancel (a b c d : F) :
    a * (b+d) + b * (a+c) = a*d + b*c := by
  rw [mul_add,mul_add,mul_comm b a,add_add_add_comm,ZModModule.add_self,zero_add]

theorem left_change {x y x' y' : X} (u v : Y) (h : Change x y x' y') :
    EqualData ⟨x,y,u,v⟩ ⟨x',y',u,v⟩ := by
  induction h with
  | start => exact fun _ => ⟨rfl,Iff.rfl⟩
  | swap _ ih =>
    refine ih.trans fun φ => ?_
    simp only [det,ZeroOn]
    exact ⟨by ring,by tauto⟩
  | add _ ih =>
    refine ih.trans fun φ => ?_
    simp only [det,ZeroOn,expandL,map_add]
    exact ⟨(cancel ..).symm,by grind⟩

theorem right_change {u v u' v' : Y} (x y : X) (h : Change u v u' v') :
    EqualData ⟨x,y,u,v⟩ ⟨x,y,u',v'⟩ := by
  induction h with
  | start => exact fun _ => ⟨rfl,Iff.rfl⟩
  | swap _ ih =>
    refine ih.trans fun φ => ?_
    simp only [det,ZeroOn]
    exact ⟨by ring,by tauto⟩
  | add _ ih =>
    refine ih.trans fun φ => ?_
    simp only [det,ZeroOn,expandR,map_add]
    constructor
    · rw [add_mul,mul_add,add_add_add_comm,ZModModule.add_self,zero_add]
    · grind

theorem point4 (x : X) : ∃ a < 16, vec 4 a = x := by
  let m := Packing425.four (x 0) (x 1) (x 2) (x 3)
  have k : ∀ a b c d : F, Packing425.four a b c d < 16 ∧
      ∀ i : Fin 4, vec 4 (Packing425.four a b c d) i = ![a,b,c,d] i := by decide +kernel
  refine ⟨m,(k _ _ _ _).1,?_⟩
  funext j
  rw [show vec 4 m j = _ from (k (x 0) (x 1) (x 2) (x 3)).2 j]
  fin_cases j <;> rfl

theorem point5 (u : Y) : ∃ a < 32, vec 5 a = u := by
  refine ⟨PairBits425.mask u, PairBits425.mask_lt u,?_⟩
  funext i
  exact (TruthBits425.coord _ _).trans (congrFun (PairBits425.read_mask u) i)

def validSide (m : ℕ) (p : Side) : Bool :=
  p.1 < m && p.2 < m && 0 < p.1 && p.1 < p.2 && p.2 < p.1 ^^^ p.2

theorem valid_iff (m : ℕ) (p : Side) : p ∈ pool m ↔ validSide m p = true := by
  obtain ⟨a,b⟩ := p
  simp [mem_pool,validSide,and_assoc]

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 3000000 in
theorem valid : ∀ a b : Fin 32, (a.val ≠ 0 → b.val ≠ 0 → a ≠ b →
    plane a b ∈ pool 32 ∧ (a.val < 16 → b.val < 16 → plane a b ∈ pool 16)) := by
  simp only [valid_iff]
  decide +kernel

theorem full_pair {t : Box} {φ : Dual F Z} (h : det φ t = 1) :
    (t.x ≠ 0 ∧ t.y ≠ 0 ∧ t.x ≠ t.y) ∧ (t.u ≠ 0 ∧ t.v ≠ 0 ∧ t.u ≠ t.v) := by
  have l (u : Y) : outer 0 u = 0 := by ext; simp [outer]
  have r (x : X) : outer x 0 = 0 := by ext; simp [outer]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> intro e
  · simp [det,e,l] at h
  · simp [det,e,l] at h
  · simp [det,e,mul_comm,ZModModule.add_self] at h
  · simp [det,e,r] at h
  · simp [det,e,r] at h
  · simp [det,e,ZModModule.add_self] at h

theorem labels {a b : ℕ} (u : a < 32) (v : b < 32)
    (z : vec n a ≠ 0 ∧ vec n b ≠ 0 ∧ vec n a ≠ vec n b) :
    plane a b ∈ pool 32 ∧ (a < 16 → b < 16 → plane a b ∈ pool 16) := by
  apply valid ⟨a,u⟩ ⟨b,v⟩
  · exact fun h => z.1 ((congrArg (vec n) h).trans (vec_zero _))
  · exact fun h => z.2.1 ((congrArg (vec n) h).trans (vec_zero _))
  exact fun h => z.2.2 (congrArg (vec n) (congrArg Fin.val h))

theorem encode {t : Box} {φ : Dual F Z} (h : det φ t = 1) :
    ∃ c, Legal c ∧ EqualData t (decode c) := by
  obtain ⟨x,y,u,v⟩ := t
  obtain ⟨a,p,rfl⟩ := point4 x
  obtain ⟨b,q,rfl⟩ := point4 y
  obtain ⟨c,r,rfl⟩ := point5 u
  obtain ⟨d,s,rfl⟩ := point5 v
  obtain ⟨e,f⟩ := full_pair h
  exact ⟨(plane a b,plane c d),⟨(labels (by omega) (by omega) e).2 p q,(labels r s f).1⟩,
    (left_change _ _ (choose_basis 4 a b)).trans (right_change _ _ (choose_basis 5 c d))⟩

abbrev Index := Fin 8

def Arrangement (f : Index → Code) : Prop :=
  (∀ i, Legal (f i)) ∧ Separated (decode ∘ f)

theorem pack {t : Index → Box} (s : Separated t) : ∃ f, Arrangement f := by
  choose φ a using s
  choose f p g using fun i => encode (a i).1
  refine ⟨f,p,fun i => ⟨φ i,?_,?_⟩⟩
  · exact (g i _).1.symm.trans (a i).1
  intro j ne
  exact (g j _).2.mp ((a i).2 j ne)

theorem noEight_iff : NoEight ↔ ¬ ∃ f, Arrangement f := by
  rw [Rectangles425.noEight_iff]
  exact ⟨fun n ⟨_,_,h⟩ => n _ h,fun n _ h => n (pack h)⟩

end PlanePairs425
end
