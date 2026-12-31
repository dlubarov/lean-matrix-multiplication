import Binary425Exact.ColorFrame
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Sorting the two dependencies

The four generators can be reordered simultaneously. Sort on the
pair of bits at each index, with the left relation more significant.
A unit relation would give a zero generator. A weight-two relation
shared by both sides would give two equal generators.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Color425.Frame
open Module Projection425

def key (r s : X) (i : I) : ℕ := 2 * (r i).val + (s i).val

def frames : List (X × X) :=
  [(![0,0,0,0], ![0,0,0,0]),
   (![0,0,0,0], ![0,0,1,1]),
   (![0,0,1,1], ![0,0,0,0]),
   (![0,0,0,0], ![0,1,1,1]),
   (![0,0,1,1], ![0,1,0,1]),
   (![0,0,1,1], ![0,1,1,1]),
   (![0,1,1,1], ![0,0,0,0]),
   (![0,1,1,1], ![0,0,1,1]),
   (![0,1,1,1], ![0,1,1,1]),
   (![0,0,0,0], ![1,1,1,1]),
   (![0,0,1,1], ![1,1,0,0]),
   (![0,0,1,1], ![1,1,0,1]),
   (![0,0,1,1], ![1,1,1,1]),
   (![0,1,1,1], ![1,0,0,1]),
   (![0,1,1,1], ![1,0,1,1]),
   (![0,1,1,1], ![1,1,1,1]),
   (![1,1,1,1], ![0,0,0,0]),
   (![1,1,1,1], ![0,0,1,1]),
   (![1,1,1,1], ![0,1,1,1]),
   (![1,1,1,1], ![1,1,1,1])]

theorem count : frames.length = 20 := by decide

set_option synthInstance.maxSize 2000 in
theorem sorted :
    ∀ a b c d e f g h : F,
    let r : X := ![a,b,c,d]
    let s : X := ![e,f,g,h]
    key r s 0 ≤ key r s 1 → key r s 1 ≤ key r s 2 → key r s 2 ≤ key r s 3 →
    (∀ i, r ≠ unit i) → (∀ i, s ≠ unit i) →
    (∀ i j, i ≠ j → r = unit i + unit j → s ≠ unit i + unit j) →
    (r,s) ∈ frames := by decide +kernel

theorem listed {r s : X} (h : Monotone (key r s))
    (n : ∀ i, r ≠ unit i) (m : ∀ i, s ≠ unit i)
    (w : ∀ i j, i ≠ j → r = unit i + unit j → s ≠ unit i + unit j) :
    (r,s) ∈ frames := by
  have expand (x : X) : ![x 0,x 1,x 2,x 3] = x := by
    funext i
    fin_cases i <;> rfl
  have t := sorted (r 0) (r 1) (r 2) (r 3) (s 0) (s 1) (s 2) (s 3)
  dsimp only at t
  rw [expand,expand] at t
  exact t (h (by decide)) (h (by decide)) (h (by decide)) n m w

end Color425.Frame
end
