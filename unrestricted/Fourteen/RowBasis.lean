module
public import Fourteen.Translate
public import Fourteen.SliceBound
@[expose] public section
namespace Fourteen.Matrix
open Submodule

abbrev Ix := Fin 12
def unitBit (i : Ix) : Input :=
  (fun r c => if r.val+3*c.val = i.val then 1 else 0,
   fun c r => if r.val+3*c.val+6 = i.val then 1 else 0)

def readBit (z : Input) (i : Ix) : F :=
  if _h : i.val < 6 then z.1 ⟨i.val%3,by omega⟩ ⟨i.val/3,by omega⟩
  else z.2 ⟨(i.val-6)/3,by omega⟩ ⟨i.val%3,by omega⟩

theorem reassemble (z : Input) : ∑ i : Ix, readBit z i • unitBit i = z := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Ix,Fin.sum_univ_succ,unitBit,readBit]

theorem delta_unique (w : Wire Input) (base : w 0 = 0)
    (step : ∀ i, ∀ z, delta w (unitBit i) z = 0) : w = 0 := by
  funext z
  have h (s : Finset Ix) : w (∑ i ∈ s, readBit z i • unitBit i) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using base
    | @insert i s ne ih =>
      rw [Finset.sum_insert ne,add_comm]
      rcases bit_cases (readBit z i) with e|e
      · rwa [e,zero_smul,add_zero]
      rw [e,one_smul]
      have q := step i (∑ j ∈ s, readBit z j • unitBit j)
      rwa [delta,ih,add_zero] at q
  change w z = 0
  simpa only [reassemble] using h Finset.univ

theorem mask_at_unit (x : Nat) (i : Ix) : mask x (unitBit i) = bit x i := by
  fin_cases i <;> simp [unitBit,mask,mix,triple,Matrix.x,Matrix.y]

theorem unit_dual : ∀ i j : Ix, mask (1 <<< i.val) (unitBit j) = if i = j then 1 else 0 := by
  intro i j
  rw [mask_at_unit]
  exact (by decide : ∀ i j : Fin 12, bit (1 <<< i.val) j.val = if i = j then 1 else 0) _ _

theorem affine_input : affine Input = inputs := by
  apply le_antisymm _ (base_flat (LinearMap.id : Input →ₗ[F] Input))
  intro w hw
  let t (i : Ix) := delta w (unitBit i) 0
  let v := ∑ i : Ix, t i • mask (1 <<< i.val)
  have hv : v ∈ inputs := inputs.sum_mem fun i _ => inputs.smul_mem _ (mask_mem _)
  have z : v 0 = 0 := by simp [v,Finset.sum_apply,mask_at_zero]
  have a (i) : v (unitBit i) = t i := by simp [v,Finset.sum_apply,unit_dual]
  have f : w + (v + offset (w 0)) = 0 := by
    apply delta_unique
    · simp [offset,z,bit_twice]
    intro i u
    have d := base_flat (LinearMap.id : Input →ₗ[F] Input) v hv (unitBit i) u
    change delta v (unitBit i) u = delta v (unitBit i) 0 at d
    have eq : delta (w + (v + offset (w 0))) (unitBit i) u =
        delta w (unitBit i) u + delta v (unitBit i) u := by
      simp only [delta,Pi.add_apply,offset]
      rw [add_add_add_comm (w _),add_add_add_comm (v _),bit_twice,add_zero]
    rw [eq,hw _ _,d,show delta v (unitBit i) 0 = t i by rw [delta,zero_add,a,z,add_zero]]
    exact bit_twice _
  have c : offset (w 0) ∈ inputs := constant _
  exact (shift (inputs.add_mem hv c)).mp (by rw [f]; exact zero_mem _)
end Fourteen.Matrix
