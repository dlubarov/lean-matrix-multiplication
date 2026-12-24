module
public import Fourteen.Pure
@[expose] public section
namespace Fourteen
open Submodule Module

/-- If a restriction leaves at most one fewer surplus gate, two independent
functions modulo the target cannot both become target functions. -/
theorem Run.preservePair {X Y : Type} [Finite X] [Finite Y]
    {B S T : Reg X} {n s : ℕ} {u v : Wire X}
    (r : Run B n S) (ht : T ≤ S) (hu : u ∈ S) (hv : v ∈ S)
    (x : u ∉ T) (y : v ∉ addGate T u) (f : Y → X)
    (hard : ¬Can (B.map (restrictW f)) s (T.map (restrictW f)))
    (size : finrank F B + n + finrank F (T.map (restrictW f)) ≤
      finrank F T + 2 + finrank F (B.map (restrictW f)) + s)
    (u' : restrictW f u ∈ T.map (restrictW f)) (v' : restrictW f v ∈ T.map (restrictW f)) :
    False := by
  apply hard
  apply r.restrict f _ (map_mono ht)
  have dr := rank_drop (restrictW f) (extend_space (extend_space ht hu) hv)
  have le : (addGate (addGate T u) v).map (restrictW f) ≤ T.map (restrictW f) := by
    simp only [addGate,Submodule.map_sup,map_span,Set.image_singleton]
    exact extend_space (extend_space le_rfl u') v'
  have d₁ := grow x
  have d₂ := grow y
  have d₃ := finrank_mono le
  have d₄ := r.dimension
  unfold addGate at *
  omega

namespace Matrix

def cutBlock (z : Input) : Input :=
  (fun i => if i = 2 then 0 else z.1 i, fun k j => if j = 2 then 0 else z.2 k j)

theorem free_block : inputs.map (restrictW cutBlock) ≤ inputs := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro w (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact subset_span (Set.mem_insert _ _)
  · rcases i with i|j
    · fin_cases i
      · exact x_mem (.inl 0)
      · exact x_mem (.inl 1)
      · exact inputs.zero_mem
    · fin_cases j
      · exact x_mem (.inr 0)
      · exact x_mem (.inr 1)
      · exact inputs.zero_mem
  · rcases i with i|j
    · fin_cases i
      · exact y_mem (.inl 0)
      · exact y_mem (.inl 1)
      · exact inputs.zero_mem
    · fin_cases j
      · exact y_mem (.inr 0)
      · exact y_mem (.inr 1)
      · exact inputs.zero_mem

theorem block_hard : ¬ sliced inputs target 6 cutBlock := by
  rintro ⟨k,hk,S,run,h⟩
  obtain ⟨W,r,le⟩ := run.moreFree free_block
  have e : 7 ≤ k := by
    apply seven r
    intro i j hi hj
    apply le
    apply h
    refine mem_map.mpr ⟨entry (i,j),mem_sup_right (subset_span ⟨(i,j),rfl⟩),?_⟩
    funext z
    simp [restrictW,cutBlock,entry,hi,hj]
  omega

theorem block_size : finrank F (target.map (restrictW cutBlock)) ≤
    finrank F (inputs.map (restrictW cutBlock)) + 4 := by
  let small := fun (e : Fin 2 × Fin 2) => entry (e.1.castSucc,e.2.castSucc)
  have d : finrank F (span F (Set.range small)) ≤ 4 :=
    (finrank_range_le_card (R := F) small).trans (by simp [Fintype.card_prod])
  have h : outputs.map (restrictW cutBlock) ≤ span F (Set.range small) := by
    apply map_le_iff_le_comap.mpr
    apply span_le.mpr
    rintro w ⟨⟨i,j⟩,rfl⟩
    change restrictW cutBlock (entry (i,j)) ∈ span F (Set.range small)
    by_cases e : i = 2 ∨ j = 2
    · have z : restrictW cutBlock (entry (i,j)) = 0 := by
        funext x
        rcases e with rfl|rfl <;> simp [restrictW,entry,cutBlock]
      rw [z]
      exact zero_mem _
    · push Not at e
      obtain ⟨hi,hj⟩ := e
      have ii : i.val < 2 := by omega
      have jj : j.val < 2 := by omega
      refine subset_span ⟨(⟨i.val,ii⟩,⟨j.val,jj⟩),?_⟩
      change entry (i,j) = _
      funext z
      simp [restrictW,entry,cutBlock,hi,hj]
  rw [target,Submodule.map_sup]
  exact (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ((finrank_mono h).trans d) _)

theorem Possible.block {S : Reg Input} (h : Possible S) {u v : Wire Input}
    (hu : u ∈ S) (hv : v ∈ S) (x : u ∉ target)
    (u' : Falls target cutBlock u) (v' : Falls target cutBlock v) :
    v ∈ addGate target u := by
  obtain ⟨k,hk,r,t⟩ := h
  by_contra y
  apply r.preservePair t hu hv x y cutBlock block_hard _ u' v'
  have := block_size
  rw [target_dimension.1]
  omega

end Matrix
end Fourteen
