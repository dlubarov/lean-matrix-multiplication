module

public import Fourteen.LowerTwo
meta import Fourteen.LowerTwo

@[expose] public section

namespace Fourteen
open Submodule Module

theorem Run.moreFree {X : Type} {B C S : Reg X} {k : ℕ} (h : Run B k S) (e : B ≤ C) :
    ∃ S', Run C k S' ∧ S ≤ S' := by
  induction h with
  | start => exact ⟨C,.start,e⟩
  | gate _ ha hb ih =>
    obtain ⟨W,hW,le⟩ := ih
    exact ⟨_,hW.gate (le ha) (le hb),sup_le_sup le le_rfl⟩

namespace Matrix

theorem ten {W : Reg Input} {k : ℕ} (r : Run inputs k W)
    (h : ∀ i j, i ≠ (2 : Fin 3) → entry (i,j) ∈ W) : 10 ≤ k := by
  apply two_by_three r
  intro c _
  unfold form
  apply W.add_mem <;> apply W.add_mem
  · exact W.add_mem (W.smul_mem _ (h _ _ (by decide))) (W.smul_mem _ (h _ _ (by decide)))
  · exact W.smul_mem _ (h _ _ (by decide))
  · exact W.add_mem (W.smul_mem _ (h _ _ (by decide))) (W.smul_mem _ (h _ _ (by decide)))
  · exact W.smul_mem _ (h _ _ (by decide))

def col2 : C := (fun j => if j = 2 then 1 else 0,0)
theorem retained2 : ∀ c, stage col2 c = true → c.1 2 = 0 ∧ c.2 2 = 0 := by native_decide

theorem seven {W : Reg Input} {k : ℕ} (r : Run inputs k W)
    (h : ∀ i j, i ≠ (2 : Fin 3) → j ≠ (2 : Fin 3) → entry (i,j) ∈ W) : 7 ≤ k := by
  by_contra! lt
  have use : Gives W (stage col2) := by
    intro c hc
    obtain ⟨a,b⟩ := retained2 _ hc
    rw [form,a,b,zero_smul,zero_smul,add_zero,add_zero]
    apply W.add_mem <;> apply W.add_mem <;>
      exact W.smul_mem _ (h _ _ (by decide) (by decide))
  have e := after_last col2 (r.pad (show k ≤ 5+1 by omega)) use
  rw [ite_eq_left (by decide : narrow col2 = true)] at e
  omega

def dropRow (z : Input) : Input :=
  ((fun i => if i = 2 then 0 else z.1 i), z.2)

theorem free_drop : inputs.map (restrictW dropRow) ≤ inputs := by
  apply map_le_iff_le_comap.mpr
  apply span_le.mpr
  rintro w (rfl | ⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact (subset_span (Set.mem_insert _ _) : (1 : Wire Input) ∈ inputs)
  · rcases i with i|j
    · fin_cases i
      · exact x_mem (.inl 0)
      · exact x_mem (.inl 1)
      · exact inputs.zero_mem
    · exact x_mem (.inr j)
  · rcases i with i|j
    · fin_cases i
      · exact y_mem (.inl 0)
      · exact y_mem (.inl 1)
      · exact inputs.zero_mem
    · exact y_mem (.inr j)

def row (j : Fin 3) := entry (2,j)
def lost : Reg Input := addGate (addGate (addGate inputs (row 0)) (row 1)) (row 2)

theorem falls_row (j : Fin 3) : Falls inputs dropRow (row j) := by
  have e : restrictW dropRow (row j) = 0 := by
    funext z
    simp [restrictW,dropRow,row,entry]
  unfold Falls
  rw [e]
  exact zero_mem _

theorem row_dimension : finrank F inputs + 3 ≤ finrank F lost := by
  have a (w : Wire Input) (h : w ∈ inputs) (j) : readout w (2,j) = 0 :=
    congrFun (LinearMap.mem_ker.mp (input_zero h)) _
  have b (j k : Fin 3) : readout (row j) (2,k) = if j=k then 1 else 0 := by
    simp [row,entry_read]
  have n0 : row 0 ∉ inputs := by
    intro h
    have e := a _ h 0
    simp [b] at e
  have level (w : Wire Input) (h : w ∈ addGate inputs (row 0)) (j : Fin 3)
      (e : (0 : Fin 3) ≠ j) : readout w (2,j) = 0 := by
    rcases split_span h with hm | hm
    · exact a _ hm _
    · simpa [b,e] using a _ hm j
  have n1 : row 1 ∉ addGate inputs (row 0) := by
    intro h
    have e := level _ h 1 (by decide)
    simp [b] at e
  have n2 : row 2 ∉ addGate (addGate inputs (row 0)) (row 1) := by
    intro h
    rcases split_span h with hm | hm <;>
      have e := level _ hm 2 (by decide) <;> simp [b] at e
  exact (Nat.succ_le_succ ((Nat.succ_le_succ (grow n0)).trans (grow n1))).trans (grow n2)

theorem drop_hard : ¬ sliced inputs target 9 dropRow := by
  rintro ⟨k,hk,S,run,h⟩
  obtain ⟨W,r,le⟩ := run.moreFree free_drop
  have e : 10 ≤ k := by
    apply ten r
    intro i j hi
    apply le
    apply h
    refine mem_map.mpr ⟨entry (i,j),mem_sup_right (subset_span ⟨(i,j),rfl⟩),?_⟩
    funext z
    simp [restrictW,dropRow,entry,hi]
  omega

theorem lost_le : lost ≤ target := by
  have e (i) : row i ∈ target := mem_sup_right (subset_span ⟨(2,i),rfl⟩)
  exact extend_space (extend_space (extend_space le_sup_left (e 0)) (e 1)) (e 2)
theorem drop_lost : lost.map (restrictW dropRow) ≤ inputs.map (restrictW dropRow) :=
  falls_extend (falls_extend (falls_extend le_rfl (falls_row 0)) (falls_row 1)) (falls_row 2)

theorem lower {n : ℕ} (h : achievable n) : 13 ≤ n := by
  by_contra! e
  obtain ⟨k,hk,S,r,t⟩ := can_target h
  exact drop_hard (r.save t (lost_le.trans t) dropRow drop_lost row_dimension (by omega))

theorem drop_rigidity {k : ℕ} {S : Reg Input} (r : Run inputs k S) (t : target ≤ S)
    (budget : k ≤ 13) {g : Wire Input} (hg : g ∈ S) (h : Falls inputs dropRow g) :
    g ∈ lost :=
  r.rigid t (lost_le.trans t) dropRow drop_lost row_dimension budget drop_hard hg h

end Matrix
end Fourteen
