import Binary425Exact.Shears

/-!
# Minimizing the four rows of a shape

Choose the first bottom digit (put zero last), the second bottom digit,
then the total weight of the top rows. Finally sort the three reduced
rows, with zeros last. All operations used here preserve a witness.
-/

set_option autoImplicit false
noncomputable section
namespace MinimumShape425
open Binary425 ShapeOrbit425 Shapes425 Shears425 Finset
open scoped Classical

def digit (x : Digit) : ℕ := (x 0).val + 2*(x 1).val + 4*(x 2).val + 8*(x 3).val
def number (a : Byte) : ℕ := digit (a 0) + 16 * digit (a 1)
def first (d : Digit) : ℕ := if digit d = 0 then 16 else digit d
def order (a : Byte) : ℕ := if number a = 0 then 256 else number a
def weight (a : Byte) : ℕ :=
  if a 0 1 = 0 ∧ a 1 1 = 0 then number a else 256 + number a
def total (S : Shape) := ∑ i, weight (S i)
def key₁ (S : Shape) := first (S 3 0)
def key₂ (S : Shape) := digit (S 3 1)
def priority (i : Fin 4) (S : Shape) := order (S i)

def best (P : Shape → Prop) (f : Shape → ℕ) (S : Shape) :=
  P S ∧ ∀ T, P T → f S ≤ f T

theorem pick {P : Shape → Prop} (h : ∃ S, P S) (f : Shape → ℕ) : ∃ S, best P f S := by
  have e : ∃ n, ∃ S, P S ∧ f S = n := by obtain ⟨S,s⟩ := h; exact ⟨_,S,s,rfl⟩
  obtain ⟨S,s,k⟩ := Nat.find_spec e
  exact ⟨S,s,fun T m => k.symm ▸ Nat.find_min' e ⟨T,m,rfl⟩⟩

variable {S T : Shape}

theorem keep {P : Shape → Prop} {f : Shape → ℕ}
    (s : best P f S) (p : P T) (e : f T = f S) : best P f T :=
  ⟨p,fun A a => e.symm ▸ s.2 A a⟩

def low := best (best Possible key₁) key₂
def reduced := best low total
def canonical := best (best reduced (priority 0)) (priority 1)

theorem choose (h : ∃ S, Possible S) : ∃ S, canonical S :=
  pick (pick (pick (pick (pick h key₁) key₂) total) (priority 0)) (priority 1)

theorem preserve (s : low S) (p : Possible T) (e : T 3 = S 3) : low T :=
  keep s (keep s.1 p (by rw [key₁,key₁,e])) (by rw [key₂,key₂,e])

theorem bottom_order (s : low S) :
    first (S 3 0) ≤ first (S 3 1) ∧ digit (S 3 1) ≤ digit (S 3 1 + S 3 0) := by
  have a := column s.1.1 0 1 (by decide)
  have b := column a 1 0 (by decide)
  have e := s.1.2 _ b
  have f := s.2 _ (keep s.1 a (by simp [key₁,col]))
  exact ⟨by simpa [key₁,col,add_comm,← add_assoc,ZModModule.add_self] using e,
    by simpa [key₂,col] using f⟩

theorem optimal (s : reduced S) (p : Possible T) (i : Fin 3)
    (eq : ∀ j, j ≠ i.castSucc → T j = S j) : weight (S i.castSucc) ≤ weight (T i.castSucc) := by
  have n : (3 : Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
  have h := s.2 _ (preserve s.1 p (eq 3 n))
  have r : ∑ j ∈ univ.erase i.castSucc, weight (T j) =
      ∑ j ∈ univ.erase i.castSucc, weight (S j) :=
    sum_congr rfl fun j m => congrArg weight (eq _ (mem_erase.mp m).1)
  unfold total at h
  rw [← sum_erase_add _ _ (mem_univ i.castSucc),← sum_erase_add _ (fun j => weight (T j))
    (mem_univ i.castSucc),r] at h
  exact Nat.le_of_add_le_add_left h

theorem swap (s : Possible S) (i j : Fin 3) (n : i ≠ j) :
    Possible (S ∘ Equiv.swap i.castSucc j.castSucc) := by
  have h := top (top (top s i j n) j i (Ne.symm n)) i j n
  have e : row (row (row S i j.castSucc) j i.castSucc) i j.castSucc =
      S ∘ Equiv.swap i.castSucc j.castSucc := by
    funext k
    by_cases a : k = i.castSucc
    · subst k
      simp [row,n,Ne.symm n,add_left_comm,add_comm,ZModModule.add_self]
      rw [← add_assoc,ZModModule.add_self,zero_add]
    by_cases b : k = j.castSucc
    · subst k
      simp [row,Ne.symm n]
      rw [add_left_comm,ZModModule.add_self,add_zero]
    simp [row,a,b,Equiv.swap_apply_of_ne_of_ne a b]
  exact e ▸ h

theorem swap_reduced (s : reduced S) (i j : Fin 3) (n : i ≠ j) :
    reduced (S ∘ Equiv.swap i.castSucc j.castSucc) := by
  have eq : (S ∘ Equiv.swap i.castSucc j.castSucc) 3 = S 3 := by
    have a : (3:Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
    have b : (3:Fin 4) ≠ j.castSucc := by fin_cases j <;> decide
    simp [Equiv.swap_apply_of_ne_of_ne a b]
  refine keep s (preserve s.1 (swap s.1.1.1 i j n) eq) ?_
  exact Equiv.sum_comp (Equiv.swap i.castSucc j.castSucc) (fun k => weight (S k))

theorem sorted (s : canonical S) : order (S 0) ≤ order (S 1) ∧ order (S 1) ≤ order (S 2) := by
  have a := swap_reduced s.1.1 0 1 (by decide)
  have b := swap_reduced s.1.1 1 2 (by decide)
  have f := s.1.2 _ a
  have g := s.2 _ (keep s.1 b rfl)
  exact ⟨f,g⟩

end MinimumShape425
end
