import Binary425Exact.FortyTransport

/-!
# Elementary changes on the four outer coordinates

Add coordinate i to coordinate j on both sides. The right input has a
fifth coordinate which this operation leaves alone. The same operation
on each matrix block adds row i to row j and column i to column j.
-/

set_option autoImplicit false
noncomputable section
namespace FortyShears425
open Projection425 ColumnProjection425 FortyTransport425

abbrev I := Fin 4

def addAt {ι : Type} [DecidableEq ι] (i j : ι) (x : ι → F) (r : ι) :=
  if r = j then x j + x i else x r

theorem addAt_add {ι : Type} [DecidableEq ι] (i j : ι) (x y : ι → F) :
    addAt i j (x+y) = addAt i j x + addAt i j y := by
  ext r
  by_cases e : r = j <;> simp [addAt,e,add_add_add_comm]

theorem addAt_twice {ι : Type} [DecidableEq ι] {i j : ι} (h : i ≠ j) (x : ι → F) :
    addAt i j (addAt i j x) = x := by
  funext r
  by_cases e : r = j <;> simp [addAt,e,h,add_assoc,ZModModule.add_self]

def changeRow (i j : I) : Z →ₗ[F] Z where
  toFun M := Matrix.of fun a b => addAt i j (fun k => M k b) a
  map_add' A B := by
    ext a b
    exact congrFun (addAt_add i j (fun k => A k b) (fun k => B k b)) a
  map_smul' r A := by ext a b; by_cases e : a = j <;> simp [e,addAt,mul_add]

def changeCol (i j : I) : Z →ₗ[F] Z where
  toFun M := Matrix.of fun a b => addAt i.castSucc j.castSucc (M a) b
  map_add' A B := by
    ext a b
    exact congrFun (addAt_add i.castSucc j.castSucc (A a) (B a)) b
  map_smul' r A := by ext a b; by_cases e : b = j.castSucc <;> simp [e,addAt,mul_add]

def both (i j : I) := (changeRow i j).comp (changeCol i j)

theorem commute (i j : I) (A : Z) :
    changeCol i j (changeRow i j A) = changeRow i j (changeCol i j A) := by
  ext a b
  by_cases e : a = j <;> by_cases f : b = j.castSucc <;>
    simp [e,f,changeCol,changeRow,addAt,add_add_add_comm]

theorem twice {i j : I} (h : i ≠ j) : Function.Involutive (both i j) := by
  have row (A : Z) : changeRow i j (changeRow i j A) = A := by
    ext a b
    exact congrFun (addAt_twice h (fun k => A k b)) a
  have col (A : Z) : changeCol i j (changeCol i j A) = A := by
    ext a b
    exact congrFun (addAt_twice (show i.castSucc ≠ j.castSucc by simpa) (A a)) b
  intro A
  simp only [both,LinearMap.comp_apply,commute,row,col]

theorem pair (i j : I) (x : X) (u : Y) :
    both i j (outer x u) = outer (addAt i j x) (addAt i.castSucc j.castSucc u) := by
  ext a b
  by_cases e : a = j <;> by_cases f : b = j.castSucc <;>
    simp [both,changeRow,changeCol,outer,e,f,addAt,add_mul,mul_add,add_add_add_comm]

theorem zero (i j : I) {M : Z} (z : project takeFour M = 0) :
    project takeFour (both i j M) = 0 := by
  have k (a b : I) : M a b.castSucc = 0 := by rw [← project_apply M a b,z]; rfl
  ext a b
  rw [project_apply]
  simp [both,changeRow,changeCol,addAt,k]

end FortyShears425
end
