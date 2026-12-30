import Binary425Exact.SupportCase4Data
import Binary425Exact.SupportAction

/-! # Four simultaneous shears of the 112-product system -/

set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8192
namespace Support425.Case4
open Module Projection425 ProductSpan425 ProductTest425 SupportTree425
open FortyTransport425 FortyChanges425 FortyShears425 SupportAction425

def src : Key → I := ![
  0, 0, 1, 2]
def dst : Key → I := ![
  1, 2, 2, 1]
def letters : Key → List (Fin 112) := ![
  [
  2, 1, 0, 3, 6, 5, 4, 7, 8, 9, 12, 11, 10, 13, 16, 15,
  14, 29, 30, 31, 32, 33, 34, 35, 37, 36, 38, 39, 28, 17, 18, 19,
  20, 21, 22, 23, 25, 24, 26, 27, 40, 53, 54, 55, 56, 57, 58, 59,
  60, 61, 63, 62, 52, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 50,
  64, 77, 78, 79, 81, 80, 82, 83, 84, 85, 86, 87, 76, 65, 66, 67,
  69, 68, 70, 71, 72, 73, 74, 75, 88, 101, 102, 103, 104, 105, 107, 106,
  108, 109, 110, 111, 100, 89, 90, 91, 92, 93, 95, 94, 96, 97, 98, 99],
  [
  4, 1, 6, 3, 0, 5, 2, 7, 8, 9, 14, 11, 16, 13, 10, 15,
  12, 41, 42, 43, 44, 45, 46, 47, 50, 48, 49, 51, 28, 53, 54, 55,
  56, 57, 58, 59, 60, 63, 61, 62, 40, 17, 18, 19, 20, 21, 22, 23,
  25, 26, 24, 27, 52, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 37,
  64, 89, 90, 91, 94, 92, 93, 95, 96, 97, 98, 99, 76, 101, 102, 103,
  104, 107, 105, 106, 108, 109, 110, 111, 88, 65, 66, 67, 69, 70, 68, 71,
  72, 73, 74, 75, 100, 77, 78, 79, 80, 82, 83, 81, 84, 85, 86, 87],
  [
  0, 5, 6, 3, 4, 1, 2, 7, 8, 9, 10, 15, 16, 13, 14, 11,
  12, 17, 18, 19, 22, 21, 20, 23, 24, 27, 26, 25, 52, 53, 54, 55,
  58, 57, 56, 59, 62, 63, 61, 60, 40, 41, 42, 43, 46, 45, 44, 47,
  51, 49, 50, 48, 28, 29, 30, 31, 34, 33, 32, 35, 39, 38, 36, 37,
  64, 65, 66, 67, 68, 71, 70, 69, 72, 75, 74, 73, 100, 101, 102, 103,
  106, 107, 105, 104, 108, 111, 110, 109, 88, 89, 90, 91, 95, 93, 94, 92,
  96, 99, 98, 97, 76, 77, 78, 79, 83, 82, 80, 81, 84, 87, 86, 85],
  [
  0, 1, 2, 5, 6, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 13,
  14, 17, 18, 19, 20, 22, 21, 23, 24, 25, 27, 26, 28, 29, 30, 31,
  32, 34, 33, 35, 36, 37, 39, 38, 52, 53, 54, 55, 56, 58, 57, 59,
  60, 62, 63, 61, 40, 41, 42, 43, 44, 46, 45, 47, 48, 51, 49, 50,
  64, 65, 66, 67, 68, 69, 71, 70, 72, 73, 75, 74, 76, 77, 78, 79,
  80, 81, 83, 82, 84, 85, 87, 86, 100, 101, 102, 103, 104, 106, 107, 105,
  108, 109, 111, 110, 88, 89, 90, 91, 92, 95, 93, 94, 96, 97, 99, 98]]

theorem sizes : ∀ a, (letters a).length = 112 := by decide +kernel
theorem different : ∀ a, src a ≠ dst a := by decide +kernel

def perm (a : Key) (i : Fin 112) := lookup (letters a) (sizes a) i
def x (i : Fin 112) := lx (points.get i).1
def y (i : Fin 112) := ly (points.get i).1
def u (i : Fin 112) := ru (points.get i).2
def v (i : Fin 112) := rv (points.get i).2

theorem left_inputs : ∀ (a : Key) (i : Fin 112) (j : I),
    x (perm a i) j = addAt (src a) (dst a) (x i) j ∧
    y (perm a i) j = addAt (src a) (dst a) (y i) j := by
  decide +kernel

theorem right_inputs : ∀ (a : Key) (i : Fin 112) (j : Fin 5),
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

end Support425.Case4
