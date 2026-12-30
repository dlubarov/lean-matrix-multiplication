import Binary425Exact.SupportCase1Data
import Binary425Exact.SupportAction

/-! # Four simultaneous shears of the 110-product system -/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192
namespace Support425.Case1
open Module Projection425 ProductSpan425 ProductTest425 SupportTree425
open FortyTransport425 FortyChanges425 FortyShears425 SupportAction425

def src : Key → I := ![
  0, 1, 2, 3]
def dst : Key → I := ![
  1, 2, 3, 1]
def letters : Key → List (Fin 110) := ![
  [
  2, 1, 0, 3, 6, 5, 4, 7, 10, 9, 8, 11, 14, 13, 12, 27,
  28, 29, 31, 30, 32, 33, 34, 35, 36, 37, 26, 15, 16, 17, 19, 18,
  20, 21, 22, 23, 24, 25, 38, 51, 52, 53, 54, 55, 57, 56, 58, 59,
  60, 61, 50, 39, 40, 41, 42, 43, 45, 44, 46, 47, 48, 49, 62, 75,
  76, 77, 78, 79, 80, 81, 83, 82, 84, 85, 74, 63, 64, 65, 66, 67,
  68, 69, 71, 70, 72, 73, 86, 99, 100, 101, 102, 103, 104, 105, 106, 107,
  109, 108, 98, 87, 88, 89, 90, 91, 92, 93, 94, 95, 97, 96],
  [
  0, 5, 6, 3, 4, 1, 2, 7, 8, 13, 14, 11, 12, 9, 10, 15,
  16, 17, 18, 21, 20, 19, 22, 25, 24, 23, 50, 51, 52, 53, 56, 57,
  55, 54, 58, 61, 60, 59, 38, 39, 40, 41, 45, 43, 44, 42, 46, 49,
  48, 47, 26, 27, 28, 29, 33, 32, 30, 31, 34, 37, 36, 35, 62, 63,
  64, 65, 68, 67, 66, 69, 70, 73, 72, 71, 98, 99, 100, 101, 104, 103,
  102, 105, 108, 109, 107, 106, 86, 87, 88, 89, 92, 91, 90, 93, 97, 95,
  96, 94, 74, 75, 76, 77, 80, 79, 78, 81, 85, 84, 82, 83],
  [
  0, 1, 2, 11, 12, 13, 14, 7, 8, 9, 10, 3, 4, 5, 6, 15,
  16, 17, 18, 19, 24, 25, 22, 23, 20, 21, 26, 27, 28, 29, 30, 31,
  36, 37, 34, 35, 32, 33, 86, 87, 88, 89, 90, 95, 96, 97, 93, 94,
  91, 92, 98, 99, 100, 101, 102, 107, 108, 109, 105, 106, 103, 104, 62, 63,
  64, 65, 66, 72, 73, 69, 70, 71, 67, 68, 74, 75, 76, 77, 78, 84,
  85, 81, 82, 83, 79, 80, 38, 39, 40, 41, 42, 48, 49, 46, 47, 43,
  44, 45, 50, 51, 52, 53, 54, 60, 61, 58, 59, 55, 56, 57],
  [
  0, 1, 2, 3, 4, 5, 6, 9, 10, 7, 8, 13, 14, 11, 12, 15,
  16, 17, 18, 19, 20, 21, 23, 22, 25, 24, 26, 27, 28, 29, 30, 31,
  32, 33, 35, 34, 37, 36, 38, 39, 40, 41, 42, 43, 44, 45, 47, 46,
  49, 48, 50, 51, 52, 53, 54, 55, 56, 57, 59, 58, 61, 60, 74, 75,
  76, 77, 78, 79, 80, 82, 83, 81, 85, 84, 62, 63, 64, 65, 66, 67,
  68, 71, 69, 70, 73, 72, 98, 99, 100, 101, 102, 103, 104, 106, 105, 108,
  109, 107, 86, 87, 88, 89, 90, 91, 92, 94, 93, 97, 95, 96]]

theorem sizes : ∀ a, (letters a).length = 110 := by decide +kernel
theorem different : ∀ a, src a ≠ dst a := by decide +kernel

def perm (a : Key) (i : Fin 110) := lookup (letters a) (sizes a) i
def x (i : Fin 110) := lx (points.get i).1
def y (i : Fin 110) := ly (points.get i).1
def u (i : Fin 110) := ru (points.get i).2
def v (i : Fin 110) := rv (points.get i).2

theorem left_inputs : ∀ (a : Key) (i : Fin 110) (j : I),
    x (perm a i) j = addAt (src a) (dst a) (x i) j ∧
    y (perm a i) j = addAt (src a) (dst a) (y i) j := by
  decide +kernel

theorem right_inputs : ∀ (a : Key) (i : Fin 110) (j : Fin 5),
    u (perm a i) j = addAt (src a).castSucc (dst a).castSucc (u i) j ∧
    v (perm a i) j = addAt (src a).castSucc (dst a).castSucc (v i) j := by
  decide +kernel

theorem shift (a : Key) (m : ℕ) (f : Forced system points m) :
    Forced system points (push (letters a) m) := by
  refine transport enumeration (move .none (src a) (dst a) (different a))
    (letters a) (sizes a) ?_ f
  intro i
  change blocks (x (perm a i)) (y (perm a i)) (u (perm a i)) (v (perm a i)) =
    each (src a) (dst a) (mix .none (blocks (x i) (y i) (u i) (v i)))
  rw [sends,funext (fun j => (left_inputs a i j).1),funext (fun j => (left_inputs a i j).2),
    funext (fun j => (right_inputs a i j).1),funext (fun j => (right_inputs a i j).2)]
  rfl

end Support425.Case1
