import Binary425Exact.MinimumShape

/-!
# Row inequalities for a minimum shape

At a minimum we can first clear both linear coefficients of each upper
row. We can also compare that row with its sum with the bottom row (after
clearing again), and with its sum with any of the other two upper rows.
-/

set_option autoImplicit false
noncomputable section
namespace RowReduction425
open Binary425 ShapeOrbit425 Shapes425 Shears425 MinimumShape425
open scoped Classical

variable {S : Shape}

theorem digit_lt (x : Digit) : digit x < 16 := by
  have h (i : Fin 4) : (x i).val < 2 := ZMod.val_lt _
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  unfold digit
  omega

theorem number_lt (x : Byte) : number x < 256 := by
  have := digit_lt (x 0)
  have := digit_lt (x 1)
  unfold number
  omega

def remove (a : Digit) : Digit := if a 1 = 0 then a else a + betaBits
def clearRow (x : Byte) : Byte := fun j => remove (x j)

theorem clear_weight (x : Byte) : weight (clearRow x) = number (clearRow x) := by
  have h (a : Digit) : remove a 1 = 0 := by
    rcases ResidualLine425.binary (a 1) with z|z <;>
      simp [remove,z,betaBits,ZModModule.add_self]
  rw [weight,ite_eq_left ⟨h _,h _⟩]

def step (S : Shape) (p : Fin 3) (q : Fin 2) : Shape :=
  fun i j => if i = p.castSucc ∧ j = q then remove (S i j) else S i j

theorem possible_step (s : Possible S) (p q) : Possible (step S p q) := by
  by_cases h : S p.castSucc q 1 = 0
  · have e : step S p q = S := by
      funext i j
      unfold step
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; simp [remove,h]
      · rfl
    rwa [e]
  · have e : step S p q = toggle S p q := by
      funext i j
      unfold step toggle
      split
      · next e => obtain ⟨rfl,rfl⟩ := e; simp [remove,h]
      · rfl
    rw [e]
    exact Shears425.beta s p q

theorem can_clear (s : Possible S) (i : Fin 3) :
    ∃ T, Possible T ∧ (∀ j, j ≠ i.castSucc → T j = S j) ∧
       T i.castSucc = clearRow (S i.castSucc) := by
  refine ⟨_,possible_step (possible_step s i 0) i 1,fun j n => ?_,?_⟩
  · funext k
    simp [step,n]
  · funext k
    fin_cases k <;> simp [step,clearRow]

theorem clean (s : reduced S) (i : Fin 3) :
    S i.castSucc 0 1 = 0 ∧ S i.castSucc 1 1 = 0 := by
  obtain ⟨_,p,e,r⟩ := can_clear s.1.1.1 i
  have h := optimal s p i e
  rw [r,clear_weight,weight] at h
  split at h
  · assumption
  · have := number_lt (clearRow (S i.castSucc))
    omega

theorem against_bottom (s : reduced S) (i : Fin 3) :
    number (S i.castSucc) ≤ number (clearRow (S i.castSucc + S 3)) := by
  obtain ⟨_,p,e,r⟩ := can_clear (bottom s.1.1.1 i) i
  have h := optimal s p i fun j n => (e j n).trans (by simp [row,n])
  rw [r,clear_weight,weight,ite_eq_left (clean s i)] at h
  simpa only [row,↓reduceIte] using h

theorem against_top (s : reduced S) (i j : Fin 3) (n : i ≠ j) :
    number (S i.castSucc) ≤ number (S i.castSucc + S j.castSucc) := by
  have h := optimal s (top s.1.1.1 i j n) i fun k m => by simp [row,m]
  simpa [row,weight,(clean s i).1,(clean s i).2,(clean s j).1,(clean s j).2] using h

end RowReduction425
end
