import Binary425Exact.ColorSort

/-!
# Normalizing four factors using one binary relation

A list of four vectors spanning at least three dimensions has at
most one nonzero binary relation. Its relation, with zero denoting
independence, determines the list up to a change of coordinates.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Color425
namespace Frame
open Module Projection425

abbrev I := Fin 4
variable {V : Type} [AddCommGroup V] [Module F V]

def lin (a : I → V) : X →ₗ[F] V where
  toFun w := ∑ i, w i • a i
  map_add' w z := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c w := by simp [Finset.smul_sum,mul_smul]

def unit (i : I) : X := Pi.single i 1

@[simp] theorem lin_unit (a : I → V) (i : I) : lin a (unit i) = a i := by
  simp [lin,unit,Pi.single_apply,ite_smul]

theorem lin_range (a : I → V) : (lin a).range = support a := by
  ext x
  exact (Submodule.mem_span_range_iff_exists_fun F).symm

def Code (a : I → V) (r : X) : Prop := ∀ x, lin a x = 0 ↔ x = 0 ∨ x = r

theorem has_code {a : I → V} (h : 3 ≤ finrank F (support a)) : ∃ r, Code a r := by
  have k := (lin a).finrank_range_add_finrank_ker
  rw [lin_range,show finrank F X = 4 by simp [X]] at k
  by_cases e : ∃ r, lin a r = 0 ∧ r ≠ 0
  · obtain ⟨r,u,n⟩ := e
    have sub : Submodule.span F {r} ≤ (lin a).ker :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (LinearMap.mem_ker.mpr u))
    have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton n]; omega)
    refine ⟨r,fun x => ⟨fun m => ?_,?_⟩⟩
    · have y := LinearMap.mem_ker.mpr m
      rw [← eq] at y
      obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp y
      rcases (show ∀ s : F, s = 0 ∨ s = 1 by decide) s with rfl|rfl <;> simp
    rintro (rfl|rfl)
    · exact map_zero _
    exact u
  push Not at e
  exact ⟨0,fun x => ⟨fun h => .inl (e x h),by rintro (rfl|rfl) <;> exact map_zero _⟩⟩

theorem extend [FiniteDimensional F V] (f g : X →ₗ[F] V) (eq : f.ker = g.ker) :
    ∃ e : V ≃ₗ[F] V, ∀ x, e (f x) = g x := by
  let q := Submodule.quotEquivOfEq _ _ eq
  let t := f.quotKerEquivRange.symm.trans (q.trans g.quotKerEquivRange)
  obtain ⟨e,m⟩ := Submodule.exists_linearEquiv_restrict_eq t
  refine ⟨e,fun x => ?_⟩
  rw [← m (⟨f x,LinearMap.mem_range_self f x⟩ : f.range)]
  simp only [t,q,LinearEquiv.trans_apply,LinearMap.quotKerEquivRange_symm_apply_image]
  change (g.quotKerEquivRange (Submodule.quotEquivOfEq _ _ eq
    (Submodule.Quotient.mk x))).val = g x
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivRange_apply_mk]

def pivot (r : X) : I :=
  if r 0 = 1 then 0 else if r 1 = 1 then 1 else if r 2 = 1 then 2 else 3

theorem pivot_one {r : X} (h : r ≠ 0) : r (pivot r) = 1 := by
  have bin : ∀ x : F, x ≠ 1 → x = 0 := by decide
  unfold pivot
  split_ifs with a b c
  · exact a
  · exact b
  · exact c
  by_contra d
  apply h
  ext i
  fin_cases i
  · exact bin _ a
  · exact bin _ b
  · exact bin _ c
  exact bin _ d

def reduce (r : X) : X →ₗ[F] X where
  toFun x := x - x (pivot r) • r
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [smul_sub,mul_smul]

theorem reduce_zero (r x : X) : reduce r x = 0 ↔ x = 0 ∨ x = r := by
  change x - x (pivot r) • r = 0 ↔ _
  rw [sub_eq_zero]
  constructor
  · intro e
    rcases (show ∀ s : F, s = 0 ∨ s = 1 by decide) (x (pivot r)) with h|h
    · exact .inl (by simpa only [h,zero_smul] using e)
    exact .inr (by simpa only [h,one_smul] using e)
  rintro (rfl|rfl)
  · simp
  by_cases n : x = 0
  · simp [n]
  rw [pivot_one n,one_smul]

def pad : X →ₗ[F] Y where
  toFun x i := if h : i.val < 4 then x ⟨i.val,h⟩ else 0
  map_add' _ _ := by ext i; simp; split <;> simp
  map_smul' _ _ := by ext i; simp

theorem pad_inj : Function.Injective pad := by
  intro x y e
  ext i
  simpa [pad,i.isLt] using congrFun e (Fin.castSucc i)

theorem normalize [FiniteDimensional F V] {a : I → V} {r : X} (c : Code a r)
    (p : X →ₗ[F] V) (h : Function.Injective p) :
    ∃ e : V ≃ₗ[F] V, ∀ i, e (a i) = p (reduce r (unit i)) := by
  have eq : (lin a).ker = (p.comp (reduce r)).ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply,c x,
      ← map_zero p,h.eq_iff,reduce_zero]
  obtain ⟨e,m⟩ := extend _ _ eq
  exact ⟨e,fun i => by simpa only [lin_unit,LinearMap.comp_apply] using m (unit i)⟩

end Frame
end Color425
end
