import Binary425Exact.SupportShear
import Binary425Exact.SupportCase4Action

/-!
# A larger set of changes for the 112 products

Retain three original shears. The fourth adds the third coordinate to
two right coordinates. As for the original moves, check the permutation
on both inputs of every product.
-/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192
namespace Support425.Case4.Extended
open Projection425 ProductSpan425 SupportTree425 FortyShears425 SupportAction425

def extra : List (Fin 112) := [
  0, 1, 2, 13, 14, 15, 16, 7, 8, 9, 10, 11, 12, 3, 4, 5,
  6, 17, 18, 19, 20, 26, 27, 23, 24, 25, 21, 22, 28, 29, 30, 31,
  32, 38, 39, 35, 36, 37, 33, 34, 88, 89, 91, 90, 92, 98, 99, 96,
  97, 93, 94, 95, 100, 101, 103, 102, 104, 110, 111, 108, 109, 105, 106, 107,
  64, 65, 66, 67, 68, 69, 74, 75, 72, 73, 70, 71, 76, 77, 78, 79,
  80, 81, 86, 87, 84, 85, 82, 83, 40, 41, 43, 42, 44, 49, 50, 51,
  47, 48, 45, 46, 52, 53, 55, 54, 56, 61, 62, 63, 59, 60, 57, 58]

theorem size : extra.length = 112 := by decide +kernel

def atIndex (i : Fin 112) := lookup extra size i

theorem left_inputs : ∀ (i : Fin 112) (j : I),
    x (atIndex i) j = addAt 2 3 (x i) j ∧ y (atIndex i) j = addAt 2 3 (y i) j := by
  decide +kernel

theorem right_inputs : ∀ (i : Fin 112) (j : Fin 5),
    u (atIndex i) j = SupportShear425.spread (u i) j ∧
    v (atIndex i) j = SupportShear425.spread (v i) j := by
  decide +kernel

theorem move_extra (m : ℕ) (f : Forced system points m) : Forced system points (push extra m) := by
  refine transport enumeration SupportShear425.change extra size ?_ f
  intro i
  change blocks (x (atIndex i)) (y (atIndex i)) (u (atIndex i)) (v (atIndex i)) =
    SupportShear425.full (blocks (x i) (y i) (u i) (v i))
  rw [SupportShear425.sends,funext (fun j => (left_inputs i j).1),
    funext (fun j => (left_inputs i j).2),funext (fun j => (right_inputs i j).1),
    funext (fun j => (right_inputs i j).2)]

def moves : Key → List (Fin 112) := ![letters 0, letters 2, letters 3, extra]

theorem moves_forced (a : Key) (m : ℕ) (f : Forced system points m) :
    Forced system points (push (moves a) m) := by
  fin_cases a
  · exact shift 0 m f
  · exact shift 2 m f
  · exact shift 3 m f
  · exact move_extra m f

end Support425.Case4.Extended
