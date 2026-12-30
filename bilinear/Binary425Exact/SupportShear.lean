import Binary425Exact.SupportAction

/-!
# A simultaneous shear that also changes the fifth coordinate

For system 4, adding coordinate 2 to coordinate 3 on the left must be
paired with adding coordinate 2 to both 3 and 4 on the right. The
operation is an involution on the four blocks of the product.
-/

set_option autoImplicit false
noncomputable section
namespace SupportShear425
open Projection425 ColumnProjection425 FortyTransport425 FortyShears425

def spread (v : Y) (i : Fin 5) :=
  if i = 3 ∨ i = 4 then v i + v 2 else v i

theorem add (v w : Y) : spread (v+w) = spread v + spread w := by
  ext i
  by_cases h : i = 3 ∨ i = 4 <;> simp [spread,h,add_add_add_comm]

theorem inv (v : Y) : spread (spread v) = v := by
  ext i
  by_cases h : i = 3 ∨ i = 4 <;> simp [spread,h,add_assoc,ZModModule.add_self]

def rightChange : Z →ₗ[F] Z where
  toFun M := Matrix.of fun i => spread (M i)
  map_add' A B := by
    ext i j
    exact congrFun (add (A i) (B i)) j
  map_smul' r A := by
    ext i j
    by_cases h : j = 3 ∨ j = 4 <;> simp [spread,h,mul_add]

theorem commute (M : Z) :
    rightChange (changeRow 2 3 M) = changeRow 2 3 (rightChange M) := by
  ext a b
  by_cases h : a = 3 <;> by_cases k : b = 3 ∨ b = 4 <;>
    simp [rightChange,changeRow,spread,addAt,h,k,add_add_add_comm]

def block := (changeRow 2 3).comp rightChange

theorem involutive (M : Z) : block (block M) = M := by
  have row (A : Z) : changeRow 2 3 (changeRow 2 3 A) = A := by
    ext a b
    exact congrFun (addAt_twice (show (2 : I) ≠ 3 by decide) (fun k => A k b)) a
  simp only [block,LinearMap.comp_apply,commute,row]
  ext i j
  exact congrFun (inv (M i)) j

theorem pair (x : X) (v : Y) :
    block (outer x v) = outer (addAt 2 3 x) (spread v) := by
  ext a b
  by_cases h : a = 3 <;> by_cases k : b = 3 ∨ b = 4 <;>
    simp [block,rightChange,changeRow,spread,outer,addAt,h,k,mul_add,add_mul,add_add_add_comm]

theorem zero {M : Z} (z : project takeFour M = 0) :
    project takeFour (block M) = 0 := by
  have k (a b : I) : M a b.castSucc = 0 := by rw [← project_apply M a b,z]; rfl
  have t (a : I) : M a 2 = 0 := k a 2
  ext a b
  rw [project_apply]
  simp [block,changeRow,rightChange,addAt,spread,k,t]

def part := block.prodMap (block.prodMap block)
def full := block.prodMap part

theorem sends (x y : X) (u v : Y) :
    full (blocks x y u v) = blocks (addAt 2 3 x) (addAt 2 3 y) (spread u) (spread v) := by
  simp [full,part,blocks,pair,addAt_add,add]

def change : Change where
  full := full
  part := part
  twice := by intro a; simp [full,part,involutive]
  twiceD := by intro a; simp [part,involutive]
  project _ := rfl
  sends x y u v := ⟨_,_,_,_,sends x y u v⟩
  keeps a z := by
    simp only [project4,all4,defects4,full,part,LinearMap.prodMap_apply,Prod.mk_eq_zero] at z ⊢
    exact ⟨zero z.1,zero z.2.1,zero z.2.2.1,zero z.2.2.2⟩

end SupportShear425
end
