import Binary425Exact.PlaneDimension

/-!
# Evaluating functionals on all 5,425 rectangles

The bit position is the left plane index times 155 plus the right
plane index. A matrix coordinate is an outer product of Boolean
columns. Four masks give the values on the four corners.
-/

set_option autoImplicit false
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425
open TruthBits425 (bit)

def join (n : ℕ) (f : Side → ℕ) : List Side → ℕ
  | [] => 0
  | a::l => (f a % 2^n) ||| (join n f l <<< n)

theorem join_bit {n j : ℕ} (h : j < n) (f : Side → ℕ) {a : Side} {l : List Side}
    (m : a ∈ l) : (join n f l).testBit (l.idxOf a * n + j) = (f a).testBit j := by
  induction l with
  | nil => simp at m
  | cons b l ih =>
    rw [join,List.idxOf_cons,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    by_cases e : b = a
    · subst b
      simp [h,Nat.not_le_of_lt h]
    have t : a ∈ l := (List.mem_cons.mp m).resolve_left (Ne.symm e)
    have big : n ≤ (l.idxOf a + 1) * n + j := by rw [Nat.add_mul]; omega
    have sub : (l.idxOf a + 1) * n + j - n = l.idxOf a * n + j := by
      rw [Nat.add_mul]; omega
    simp only [beq_iff_eq,e,↓reduceIte,decide_eq_false (Nat.not_lt_of_ge big),decide_eq_true big,
      Bool.false_and,Bool.false_or,Bool.true_and,sub,ih t]

def location (p : Code) := (pool 16).idxOf p.1 * 155 + (pool 32).idxOf p.2

theorem in_bounds {p : Code} (h : Legal p) :
    (pool 16).idxOf p.1 < 35 ∧ (pool 32).idxOf p.2 < 155 := by
  rw [← sizes.1,← sizes.2]
  exact ⟨List.idxOf_lt_length_iff.mpr h.1,List.idxOf_lt_length_iff.mpr h.2⟩

theorem location_inj {p q : Code} (hp : Legal p) (hq : Legal q)
    (e : location p = location q) : p = q := by
  obtain ⟨_,u⟩ := in_bounds hp
  obtain ⟨_,v⟩ := in_bounds hq
  unfold location at e
  apply Prod.ext
  · have f : (pool 16).idxOf p.1 = (pool 16).idxOf q.1 := by omega
    exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp.1)).symm.trans
      ((congrArg (pool 16).get (Fin.ext f)).trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hq.1)))
  have f : (pool 32).idxOf p.2 = (pool 32).idxOf q.2 := by omega
  exact (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hp.2)).symm.trans
    ((congrArg (pool 32).get (Fin.ext f)).trans (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hq.2)))

def crossMask (x y : Side → ℕ) (i : Fin 4) (j : Fin 5) : ℕ :=
  let m := join 1 (fun q => if (y q).testBit j.val then 1 else 0) (pool 32)
  join 155 (fun p => if (x p).testBit i.val then m else 0) (pool 16)

theorem cross_bit {p : Code} (h : Legal p) (x y : Side → ℕ) (i : Fin 4) (j : Fin 5) :
    TruthBits425.get (location p) (crossMask x y i j) =
      outer (vec 4 (x p.1)) (vec 5 (y p.2)) i j := by
  have e := join_bit (j := 0) (n := 1) (by decide)
    (fun q => if (y q).testBit j.val then 1 else 0) h.2
  rw [mul_one,add_zero] at e
  simp only [crossMask,TruthBits425.get,location,join_bit (in_bounds h).2 _ h.1,
    outer,Matrix.of_apply,vec]
  cases a : (x p.1).testBit i.val <;> cases b : (y p.2).testBit j.val <;>
    simp [e,b,bit]

abbrev Mask := ℕ × ℕ × ℕ × ℕ
def coord (k : ℕ) : Fin 4 × Fin 5 := (⟨k / 5 % 4,by omega⟩,⟨k % 5,by omega⟩)
def eval (k : ℕ) : Dual F Z where
  toFun z := z (coord k).1 (coord k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def form : List ℕ → Dual F Z
  | [] => 0
  | k::l => eval k + form l

def word (x y : Side → ℕ) : List ℕ → ℕ
  | [] => 0
  | k::l => crossMask x y (coord k).1 (coord k).2 ^^^ word x y l

theorem word_value {p : Code} (h : Legal p) (x y : Side → ℕ) (l : List ℕ) :
    TruthBits425.get (location p) (word x y l) =
      form l (outer (vec 4 (x p.1)) (vec 5 (y p.2))) := by
  induction l with
  | nil => exact TruthBits425.get_zero _
  | cons k l ih =>
    rw [word,TruthBits425.xor,cross_bit h,ih,form]
    rfl

def masks (l : List ℕ) : Mask :=
  (word Prod.fst Prod.fst l,word Prod.fst Prod.snd l,
   word Prod.snd Prod.fst l,word Prod.snd Prod.snd l)

def read (i : ℕ) (M : Mask) : Four :=
  (TruthBits425.get i M.1, TruthBits425.get i M.2.1,
   TruthBits425.get i M.2.2.1, TruthBits425.get i M.2.2.2)

theorem read_masks {p : Code} (h : Legal p) (l : List ℕ) :
    read (location p) (masks l) = values (decode p) (form l) := by
  simp only [read,masks,word_value h]
  rfl

def touch (a : Mask) := a.1 ||| a.2.1 ||| a.2.2.1 ||| a.2.2.2

theorem zero_touch (i : ℕ) (a : Mask) :
    (touch a).testBit i = false ↔ read i a = 0 := by
  simp only [touch,read,TruthBits425.get,Nat.testBit_or]
  generalize a.1.testBit i = w
  generalize a.2.1.testBit i = x
  generalize a.2.2.1.testBit i = y
  generalize a.2.2.2.testBit i = z
  cases w <;> cases x <;> cases y <;> cases z <;> decide

theorem zero_values (t : Box) (φ : Dual F Z) :
    values t φ = 0 ↔ ZeroOn φ t := by simp [values,ZeroOn]

def clears (s : List Code) (l : List ℕ) :=
  s.all fun p => !(touch (masks l)).testBit (location p)

theorem clears_sound {s : List Code} (h : ∀ p ∈ s, Legal p) {l : List ℕ}
    (k : clears s l = true) : Vanishes s (form l) := by
  rw [vanishes_iff]
  intro p m
  have t := List.all_eq_true.mp k p m
  rwa [show ∀ b : Bool, (!b) = true ↔ b = false by decide,zero_touch,read_masks (h p m),zero_values] at t

def determinant (a : Mask) :=
  (a.1 &&& a.2.2.2) ^^^ (a.2.1 &&& a.2.2.1)

theorem det_bit (i : ℕ) (a : Mask) :
    (determinant a).testBit i = true ↔ nonsingular (read i a) := by
  simp only [determinant,read,TruthBits425.get,Nat.testBit_xor,Nat.testBit_and,nonsingular]
  generalize a.1.testBit i = w
  generalize a.2.1.testBit i = x
  generalize a.2.2.1.testBit i = y
  generalize a.2.2.2.testBit i = z
  cases w <;> cases x <;> cases y <;> cases z <;> decide

def diff (a b : Mask) : Mask :=
  (a.1 ^^^ b.1,a.2.1 ^^^ b.2.1,a.2.2.1 ^^^ b.2.2.1,a.2.2.2 ^^^ b.2.2.2)

theorem read_diff (i : ℕ) (a b : Mask) : read i (diff a b) = read i a + read i b := by
  simp only [read,diff,TruthBits425.xor]
  rfl

end PlanePairs425
end
