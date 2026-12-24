module

public import Fourteen.Beginning
public import Fourteen.Matrix

@[expose] public section

namespace Fourteen.Matrix
open Module Submodule

def target := inputs ⊔ outputs

/-- Read the coefficient of one edge by evaluating a mixed second difference. -/
def unitA (e : Edge) (b : Fin 2) : Input :=
  (fun i t => if i=e.1 ∧ t=b then 1 else 0, 0)
def unitB (e : Edge) (b : Fin 2) : Input :=
  (0,fun t j => if t=b ∧ j=e.2 then 1 else 0)

def polar (r s : Input) : Wire Input →ₗ[F] F where
  toFun w := w (r+s) + w r + w s + w 0
  map_add' _ _ := by simp only [Pi.add_apply]; ac_rfl
  map_smul' _ _ := by simp [mul_add]

theorem flat (r s : Input) : inputs ≤ LinearMap.ker (polar r s) := by
  have add : ∀ a b : F, a+b+a+b+0=0 := by decide
  apply span_le.mpr
  rintro w (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact (by decide : (1:F)+1+1+1=0)
  · cases i <;> exact add _ _
  · cases i <;> exact add _ _

def readout : Wire Input →ₗ[F] (Edge → F) :=
  LinearMap.pi (fun e => polar (unitA e 0) (unitB e 0))

theorem input_zero : inputs ≤ LinearMap.ker readout := by
  intro w hw
  apply LinearMap.mem_ker.mpr
  funext e
  exact LinearMap.mem_ker.mp (flat (unitA e 0) (unitB e 0) hw)

theorem entry_read : ∀ i j : Edge, readout (entry i) j = if i=j then 1 else 0 := by
  intro i j
  change polar (unitA j 0) (unitB j 0) (entry i) = _
  simp [polar,unitA,unitB,entry,Prod.ext_iff,ite_and]
  split <;> split <;> simp_all

theorem onto : target.map readout = ⊤ := by
  apply eq_top_iff.mpr
  intro c _
  refine mem_map.mpr ⟨∑ i : Edge, c i • entry i,?_,?_⟩
  · apply mem_sup_right
    exact outputs.sum_mem fun i _ => outputs.smul_mem _ (subset_span ⟨i,rfl⟩)
  · rw [map_sum]
    funext j
    simp [Finset.sum_apply,entry_read]

theorem target_dimension : finrank F target = finrank F inputs + 9 ∧
    target ⊓ LinearMap.ker readout = inputs := by
  have out : finrank F outputs ≤ 9 := by
    have z := finrank_range_le_card (R := F) entry
    exact z.trans (by simp [Edge,Fintype.card_prod])
  have d := rank_map readout target
  rw [onto,finrank_top,finrank_pi] at d
  have size : Fintype.card Edge = 9 := by simp [Edge,Fintype.card_prod]
  rw [size] at d
  have le : inputs ≤ target ⊓ LinearMap.ker readout := le_inf le_sup_left input_zero
  have a := finrank_mono le
  have b := finrank_add_le_finrank_add_finrank inputs outputs
  change finrank F target ≤ _ at b
  exact ⟨by omega,(eq_of_le_of_finrank_le le (by omega)).symm⟩

theorem can_target {n : ℕ} (h : achievable n) : Can inputs n target := by
  obtain ⟨k,hk,S,r,t⟩ := h
  exact ⟨k,hk,S,r,sup_le r.base t⟩

theorem first_three (h : achievable 13) : ∃ s : Three inputs, Survives target s :=
  (can_target h).survivor (by rw [target_dimension.1]; omega)

end Fourteen.Matrix
