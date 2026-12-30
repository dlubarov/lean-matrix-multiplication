import Binary425Exact.FortyShears

/-!
# Combining the outer and inner elementary transformations

The two nontrivial inner changes simultaneously add the second input
coordinate to the first or the first to the second. They permute the
three defects and can add a defect block to the output.
-/

set_option autoImplicit false
noncomputable section
namespace FortyChanges425
open Projection425 ColumnProjection425 FortyTransport425 FortyShears425

inductive Inner where
  | none
  | upper
  | lower
  deriving DecidableEq

open Inner

def mixed (s : Inner) (a : Whole) : Whole :=
  match s with
  | .none => a
  | .upper => (a.1 + a.2.2.1,a.2.2.2,a.2.2.1,a.2.1)
  | .lower => (a.1 + a.2.1,a.2.1,a.2.2.2,a.2.2.1)

def mix (s : Inner) : Whole →ₗ[F] Whole where
  toFun := mixed s
  map_add' a b := by cases s <;> simp [mixed,add_add_add_comm]
  map_smul' r a := by cases s <;> simp [mixed,smul_add]

def mixD (s : Inner) : D →ₗ[F] D :=
  (LinearMap.snd F Z D).comp ((mix s).comp (LinearMap.inr F Z D))

def eachD (i j : I) : D →ₗ[F] D :=
  (both i j).prodMap ((both i j).prodMap (both i j))

def each (i j : I) := (both i j).prodMap (eachD i j)

def firstInput {ι : Type} (s : Inner) (x y : ι → F) :=
  match s with
  | .upper => x+y
  | _ => x

def secondInput {ι : Type} (s : Inner) (x y : ι → F) :=
  match s with
  | .lower => x+y
  | _ => y

theorem mix_blocks (s : Inner) (x y : X) (u v : Y) :
    mix s (blocks x y u v) = blocks (firstInput s x y) (secondInput s x y)
      (firstInput s u v) (secondInput s u v) := by
  have cancel {A : Type} (x y : A → F) : x + (x+y) = y := by
    rw [← add_assoc,ZModModule.add_self,zero_add]
  have cancel' {A : Type} (x y : A → F) : (x+y) + y = x := by
    rw [add_assoc,ZModModule.add_self,add_zero]
  cases s with
  | none => rfl
  | upper =>
    change _ = blocks (x+y) y (u+v) v
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,mixed,blocks,cancel',Prod.mk.injEq,and_true]
    ext i j
    simp [outer,add_mul]
  | lower =>
    change _ = blocks x (x+y) u (u+v)
    simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,mixed,blocks,cancel,Prod.mk.injEq,and_true]
    ext i j
    simp [outer,mul_add,add_comm]

theorem sends (s : Inner) (i j : I) (x y : X) (u v : Y) :
    each i j (mix s (blocks x y u v)) =
      blocks (addAt i j (firstInput s x y)) (addAt i j (secondInput s x y))
        (addAt i.castSucc j.castSucc (firstInput s u v))
        (addAt i.castSucc j.castSucc (secondInput s u v)) := by
  rw [mix_blocks]
  simp [each,eachD,blocks,FortyShears425.pair,addAt_add]

theorem keep (s : Inner) (i j : I) (a : Whole) (z : project4 a = 0) :
    project4 (each i j (mix s a)) = 0 := by
  simp only [project4,all4,defects4,LinearMap.prodMap_apply,Prod.mk_eq_zero] at z ⊢
  have t : project4 (mix s a) = 0 := by
    cases s <;> simp [project4,all4,defects4,mix,mixed,z.1,z.2.1,z.2.2.1,z.2.2.2]
  simp only [project4,all4,defects4,LinearMap.prodMap_apply,Prod.mk_eq_zero] at t
  exact ⟨zero i j t.1,zero i j t.2.1,zero i j t.2.2.1,zero i j t.2.2.2⟩

def move (s : Inner) (i j : I) (h : i ≠ j) : Change where
  full := (each i j).comp (mix s)
  part := (eachD i j).comp (mixD s)
  twice := by
    intro a
    have e (M) : both i j (both i j M) = M := FortyShears425.twice h _
    cases s <;> simp [each,eachD,mix,mixed,e,add_assoc,ZModModule.add_self]
  twiceD := by
    intro a
    have e (M) : both i j (both i j M) = M := FortyShears425.twice h _
    cases s <;> simp [eachD,mixD,mix,mixed,e]
  project a := by cases s <;> rfl
  sends x y u v := ⟨_,_,_,_,sends s i j x y u v⟩
  keeps := keep s i j

end FortyChanges425
end
