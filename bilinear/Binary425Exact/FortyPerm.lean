import Binary425Exact.FortyChanges

/-!
# Eight permutations of the forty projections

The first six transformations act only on the outer vectors. The last
two also change both inner inputs. We verify their effect on both full
input vectors, including the zero fifth coordinate of the representative.
-/

set_option autoImplicit false
namespace FortyPerm425
open Projection425 ColumnProjection425 Forty425 FortyShears425 FortyChanges425
open FortyTransport425 ProductSpan425 ProductTest425

abbrev Letter := Fin 8
abbrev Word := List Letter

def src : Letter → I := ![0,1,0,1,2,3,1,0]
def dst : Letter → I := ![2,2,3,3,3,2,0,1]

def mode : Letter → Inner := ![
  .none,.none,.none,.none,.none,.none,.upper,.lower]

def perm : Letter → Index → Index := ![
  ![0,3,2,1,4,7,6,5,16,18,17,19,20,21,14,23,8,10,9,11,12,13,22,15,32,33,34,36,35,37,30,39,24,25,26,28,27,29,38,31],
  ![2,3,0,1,6,7,4,5,8,9,11,10,13,12,22,23,16,19,18,17,21,20,14,15,24,26,25,27,29,28,38,39,32,34,33,37,36,35,30,31],
  ![0,5,2,7,4,1,6,3,24,27,25,26,28,29,14,31,32,33,36,34,35,37,22,39,8,10,11,9,12,13,30,15,16,17,19,20,18,21,38,23],
  ![4,5,6,7,0,1,2,3,8,9,12,13,10,11,30,31,16,20,18,21,17,19,38,39,24,28,29,27,25,26,14,15,32,35,37,33,36,34,22,23],
  ![0,1,6,7,4,5,2,3,8,9,10,13,12,11,14,15,32,33,36,37,35,34,38,39,24,25,29,27,28,26,30,31,16,17,21,20,18,19,22,23],
  ![0,1,2,3,6,7,4,5,8,9,10,11,13,12,14,15,16,17,18,19,21,20,22,23,32,33,34,36,37,35,38,39,24,25,26,29,27,28,30,31],
  ![1,0,3,2,5,4,7,6,9,8,10,11,12,13,15,14,18,19,16,17,21,20,23,22,27,28,29,24,25,26,31,30,36,37,35,34,32,33,39,38],
  ![14,9,22,18,30,27,38,36,15,1,10,19,28,37,0,8,23,17,3,11,35,29,2,16,31,25,34,5,12,21,4,24,39,33,26,20,7,13,6,32]]

theorem different : ∀ a : Letter, src a ≠ dst a := by decide +kernel

theorem involution : ∀ a : Letter, ∀ i : Index, perm a (perm a i) = i := by decide +kernel

noncomputable section
def change (a : Letter) := move (mode a) (src a) (dst a) (different a)

def x (i : Index) := lx (rep i).1
def y (i : Index) := ly (rep i).1
def u (i : Index) := ru (rep i).2
def v (i : Index) := rv (rep i).2

set_option maxHeartbeats 20000000 in
theorem left_inputs : ∀ (a : Letter) (i : Index) (j : I),
    x (perm a i) j = addAt (src a) (dst a) (firstInput (mode a) (x i) (y i)) j ∧
    y (perm a i) j = addAt (src a) (dst a) (secondInput (mode a) (x i) (y i)) j := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem right_inputs : ∀ (a : Letter) (i : Index) (j : Fin 5),
    u (perm a i) j = addAt (src a).castSucc (dst a).castSucc (firstInput (mode a) (u i) (v i)) j ∧
    v (perm a i) j = addAt (src a).castSucc (dst a).castSucc (secondInput (mode a) (u i) (v i)) j := by
  decide +kernel

theorem acts (a : Letter) : (change a).acts (perm a) := by
  intro i
  rw [point_eq]
  apply congrArg project4
  change blocks (x (perm a i)) (y (perm a i)) (u (perm a i)) (v (perm a i)) =
    each (src a) (dst a) (mix (mode a) (blocks (x i) (y i) (u i) (v i)))
  rw [sends,funext (fun j => (left_inputs a i j).1),funext (fun j => (left_inputs a i j).2),
    funext (fun j => (right_inputs a i j).1),funext (fun j => (right_inputs a i j).2)]

end

def run : Word → Index → Index
  | [], i => i
  | a::p, i => run p (perm a i)

theorem run_injective (p : Word) : Function.Injective (run p) := by
  induction p with
  | nil => exact Function.injective_id
  | cons a p ih => exact ih.comp (Function.Involutive.injective (involution a))

end FortyPerm425
