import Binary425Exact.ShapeOrbit

/-!
# Elementary operations that preserve the prescribed columns

Adding a prescribed column to a free column toggles β in one entry.
Adding a top row to another top row requires a matching operation on
the prescribed columns. The bottom row can be added directly.
-/

set_option autoImplicit false
noncomputable section
namespace Shears425
open Binary425 BinaryGrowth425 Pencils425 OuterBases425 MovePencils425
open ShapeOrbit425 Shapes425 Matrix
open scoped Classical

variable {n : ℕ} {M : Array45} {S : Shape}

def id (n : ℕ) : Change n := ⟨1,1,one_mul _,one_mul _⟩

def trans (i j : Fin n) (ne : i ≠ j) : Change n :=
  let T : Square n := 1 + Matrix.single i j 1
  have e : T*T = 1 := by
    unfold T
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,
      Matrix.mul_one,Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm ne),add_zero,
      add_assoc,ZModModule.add_self,add_zero]
  ⟨T,T,e,e⟩

theorem id_mat (n) : mat (id n).back = 1 := Matrix.map_one _ (map_zero _) (map_one _)

theorem trans_mat (i j : Fin n) (ne : i ≠ j) :
    mat (trans i j ne).back = 1 + Matrix.single i j 1 := by
  ext r s
  change algebraMap F R ((1 + Matrix.single i j 1 : Square n) r s) = _
  simp only [Matrix.add_apply,Matrix.one_apply,Matrix.single_apply,map_add]
  split_ifs <;> simp

theorem add_col (P : Change 4) (i j : Fin 5) (ne : i ≠ j) (M : Array45) (r s) :
    transform P (trans i j ne) M r s = transform P (id 5) M r s +
      if s = j then transform P (id 5) M r i else 0 := by
  have h : mat (trans i j ne).fwd = 1 + Matrix.single i j 1 := trans_mat i j ne
  have z : mat (id 5).fwd = 1 := id_mat 5
  simp only [transform,h,z,Matrix.mul_add,Matrix.mul_one,Matrix.add_apply]
  by_cases e : s = j
  · subst s
    rw [Matrix.mul_single_apply_same,ite_eq_left rfl,mul_one]
  rw [Matrix.mul_single_apply_of_ne 1 _ _ _ _ e,ite_eq_right e]

theorem add_row (i j : Fin 4) (ne : i ≠ j) (M : Array45) (r s) :
    transform (trans i j ne) (id 5) M r s = M r s + if r = i then M j s else 0 := by
  have z : mat (id 5).fwd = 1 := id_mat 5
  simp only [transform,trans_mat,z,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one,Matrix.add_apply,
    Matrix.of_apply]
  by_cases e : r = i
  · subst r
    rw [Matrix.single_mul_apply_same,ite_eq_left rfl,one_mul,Matrix.of_apply]
  rw [Matrix.single_mul_apply_of_ne 1 _ _ _ _ e,ite_eq_right e]

theorem add_col_only (i j : Fin 5) (ne : i ≠ j) (M : Array45) (r s) :
    transform (id 4) (trans i j ne) M r s = M r s +
      if s = j then M r i else 0 := by
  rw [add_col]
  have z : mat (id 5).fwd = 1 := id_mat 5
  simp only [transform,z,id_mat,Matrix.one_mul,Matrix.mul_one,Matrix.of_apply]

theorem before (i j) : embed i ≠ last j := by
  intro e
  have h := congrArg Fin.val e
  simp [embed,last] at h
  omega

def col (S : Shape) (p q : Fin 2) : Shape :=
  fun i j => if j = q then S i j + S i p else S i j

def toggle (S : Shape) (p : Fin 3) (q : Fin 2) : Shape :=
  fun i j => if i = p.castSucc ∧ j = q then S i j + betaBits else S i j

def row (S : Shape) (p : Fin 3) (q : Fin 4) : Shape :=
  fun i => if i = p.castSucc then S i + S q else S i

theorem column (s : Possible S) (p q) (ne : p ≠ q) : Possible (col S p q) := by
  obtain ⟨M,l,m,w⟩ := s
  have n : last p ≠ last q := fun h => ne (Fin.ext (Nat.add_right_cancel (congrArg Fin.val h)))
  refine ⟨_,_,?_,w.change (id 4) (trans _ _ n)⟩
  apply represents
  · intro i j
    rw [add_col_only,ite_eq_right (before j q),add_zero,fixed m]
  · intro i j
    have e : last j = last q ↔ j = q := by simp [last,Fin.ext_iff]
    rw [add_col_only,tail m,tail m,col]
    simp only [e]
    split <;> simp [value_add]

theorem beta (s : Possible S) (p q) : Possible (toggle S p q) := by
  obtain ⟨M,l,m,w⟩ := s
  refine ⟨_,_,?_,w.change (id 4) (trans _ _ (before p q))⟩
  apply represents
  · intro i j
    rw [add_col_only,ite_eq_right (before j q),add_zero,fixed m]
  · intro i j
    have e : last j = last q ↔ j = q := by simp [last,Fin.ext_iff]
    rw [add_col_only,tail m,fixed m,toggle]
    simp only [e]
    by_cases h : i = p.castSucc <;> by_cases k : j = q <;>
      simp [h,k,value_add,value_beta]

theorem bottom (s : Possible S) (p) : Possible (row S p 3) := by
  obtain ⟨M,l,m,w⟩ := s
  have n : p.castSucc ≠ (3:Fin 4) := by fin_cases p <;> decide
  refine ⟨_,_,?_,w.change (trans _ _ n) (id 5)⟩
  apply represents
  · intro i j
    have k : (3:Fin 4) ≠ j.castSucc := by fin_cases j <;> decide
    rw [add_row,fixed m,fixed m,ite_eq_right k,ite_self,add_zero]
  · intro i j
    rw [add_row,tail m,tail m,row]
    split <;> simp [value_add]

theorem top (s : Possible S) (p q : Fin 3) (ne : p ≠ q) :
    Possible (row S p q.castSucc) := by
  obtain ⟨M,l,m,w⟩ := s
  have n : p.castSucc ≠ q.castSucc := by simpa using ne
  have n' : embed p ≠ embed q := by simpa [embed] using ne
  refine ⟨_,_,?_,w.change (trans _ _ n) (trans _ _ n')⟩
  apply represents
  · intro i j
    have e : embed j = embed q ↔ j = q := by simp [embed]
    rw [add_col,add_row,add_row,fixed m,fixed m,fixed m,fixed m]
    simp only [e]
    by_cases hj : j = q
    · subst j
      by_cases hi : i = p.castSucc <;> simp [hi,ne,Ne.symm ne,double]
    · simp [hj,Ne.symm hj]
  · intro i j
    rw [add_col,ite_eq_right (Ne.symm (before q j)),add_zero,add_row,tail m,tail m,row]
    split <;> simp [value_add]

end Shears425
end
