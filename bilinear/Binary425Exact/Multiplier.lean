import Binary425Exact.Normalize

/-!
# A linear coefficient vector for the scaled copy

The output functionals give attainable values β lⱼ. Differentiation
rules out a single nonzero value up to a common scalar. The ratio
argument then supplies one scalar simultaneously normalizing all five
coefficients. It also gives the two target equations used in the search.
-/

set_option autoImplicit false
noncomputable section
namespace Multiplier425
open Binary425 BinaryGrowth425 Pencils425 ResidualWords425 Module Finset
open scoped Classical

variable {J : Type} [Fintype J] {a : J → Left} {b : J → Right} {p : J → Out}
variable {u : J → R} {l : Five} {G : Array45}

structure Model (a : J → Left) (b : J → Right) (u : J → R) (l : Five) (G : Array45) : Prop where
  nz : u ≠ 0
  sq : (∑ j, l j • rightWord b j ^ 2) = u
  rows : ∀ i, ∑ j, G i j • rightWord b j = u * leftWord a i

omit [Fintype J] in
theorem Model.scale (m : Model a b u l G) (s : R) (n : s ≠ 0) :
    Model a b (s • u) (s • l) (s • G) := by
  refine ⟨smul_ne_zero n m.nz,?_,fun i => ?_⟩
  · conv => rhs; rw [← m.sq]
    simp only [Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul]
  rw [smul_mul_assoc,← m.rows]
  simp only [Finset.smul_sum,Pi.smul_apply,smul_eq_mul,mul_smul]

theorem dx (form : valid a b p) (i j) :
    output p (liftB (A a 1) i * rightWord b j) = Pi.single (i,j) 1 := by
  rw [rightWord,mixed_eq,mul_add,mul_smul_comm,map_add,map_smul,blocks form,blocks form]
  simp

theorem db (form : valid a b p) (i j) :
    output p (leftWord a i * liftB (B b 0) j) = Pi.single (i,j) 1 := by
  rw [leftWord,mixed_eq,add_mul,smul_mul_assoc,map_add,map_smul,blocks form,blocks form]
  simp

theorem right_square (form : valid a b p) (i j) :
    output p (leftWord a i * rightWord b j ^ 2) = β • Pi.single (i,j) 1 := by
  have sq : rightWord b j ^ 2 = liftB (B b 1) j + t^2 • liftB (B b 0) j := by
    funext k
    simp only [rightWord,mixed,liftB,Pi.pow_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      CharTwo.add_sq,mul_pow,bit_sq]
  have first : output p (leftWord a i * liftB (B b 1) j) = t • Pi.single (i,j) 1 := by
    rw [leftWord,mixed_eq,add_mul,smul_mul_assoc,map_add,map_smul,blocks form,blocks form]
    simp
  rw [sq,mul_add,mul_smul_comm,map_add,map_smul,first,db form,← add_smul,add_comm t,β]

theorem Model.target (m : Model a b u l G) (form : valid a b p) (k : Fin 5) :
    Target G (β * l k) := by
  intro i
  refine ⟨fun j => output p (rightWord b j) (i,k),?_,?_⟩
  · intro j
    change ∑ s, algebraMap F R (p s i k) * rightWord b j s ∈ H
    refine H.sum_mem fun s _ => ?_
    rw [← Algebra.smul_def]
    exact H.smul_mem _ (CubicWords425.pencil _ _)
  funext r
  have e := congrArg (fun v => output p v (i,k)) (m.rows r)
  conv at e => rhs; rw [mul_comm,← m.sq,mul_sum]
  simp only [map_sum,mul_smul_comm,map_smul,right_square form,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul] at e
  change ∑ j, G r j * output p (rightWord b j) (i,k) = _
  rw [e]
  simp [Pi.single_apply,Prod.mk.injEq,ite_and,eq_comm,mul_comm]

theorem Model.moving (m : Model a b u l G) (form : valid a b p)
    (active : ∀ j, ∃ i, leftWord a i j ≠ 0) : diff ∘ u ≠ 0 := by
  intro z
  have zero (j : Fin 4) : G j = 0 := by
    obtain ⟨i,ne⟩ := exists_ne j
    have h := polar_row m.rows (mixed_slope (A a 0) (A a 1)) (mixed_slope (B b 1) (B b 0))
      (rules form).1 (dx form) (db form) i j i
    simpa [z,ne] using h.symm
  apply m.nz
  funext j
  obtain ⟨i,hi⟩ := active j
  have h := m.rows i
  simp only [zero,Pi.zero_apply,zero_smul,sum_const_zero] at h
  exact (mul_eq_zero.mp (congrFun h.symm j)).resolve_right hi

def Distinct (l : Five) := ∃ i j, l i ≠ 0 ∧ l j ≠ 0 ∧ l i ≠ l j

theorem Model.distinct (m : Model a b u l G) (form : valid a b p)
    (active : ∀ j, ∃ i, leftWord a i j ≠ 0) : Distinct l := by
  have pos : ∃ i, l i ≠ 0 := by
    by_contra! no
    exact m.nz (by rw [← m.sq]; simp [no])
  obtain ⟨i,hi⟩ := pos
  by_contra n
  have eq (j) : l j = 0 ∨ l j = l i := or_iff_not_imp_left.mpr
    fun hj => Classical.byContradiction fun ne => n ⟨i,j,hi,hj,Ne.symm ne⟩
  have scaled := m.scale _ (inv_ne_zero hi)
  apply scaled.moving form active
  funext j
  change diff (((l i)⁻¹ • u) j) = 0
  rw [← scaled.sq,Finset.sum_apply,diff_sum]
  apply sum_eq_zero
  intro k _
  simp only [Pi.smul_apply,smul_eq_mul,Pi.pow_apply]
  rcases eq k with z|z
  · rw [z,mul_zero,zero_mul,diff_zero]
  · rw [z,inv_mul_cancel₀ hi,one_mul,diff_square]

theorem Model.normalize (m : Model a b u l G) (form : valid a b p)
    (active : ∀ j, ∃ i, leftWord a i j ≠ 0) :
    ∃ (v : J → R) (q : Five) (M : Array45),
      Model a b v q M ∧ (∀ j, q j ∈ H) ∧ Distinct q ∧ Target M β ∧ Target M (t*β) := by
  obtain ⟨i,j,hi,hj,ne⟩ := m.distinct form active
  have bn : β ≠ 0 := t_valid
  obtain ⟨s,ns,one,ind⟩ := Normalize425.normalize (m.target form i) (m.target form j)
    (mul_ne_zero bn hi) (mul_ne_zero bn hj) (fun e => ne (mul_left_cancel₀ bn e))
  have mm := m.scale (β*s) (mul_ne_zero bn ns)
  refine ⟨_,_,_,mm,fun k => ?_,mm.distinct form active,?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,mul_comm β,mul_assoc]
    exact Normalize425.all_linear one ind ((m.target form k).scale s)
  · simpa only [smul_smul,mul_one] using one.scale β
  · simpa only [smul_smul,mul_comm β t] using ind.scale β

end Multiplier425
end
