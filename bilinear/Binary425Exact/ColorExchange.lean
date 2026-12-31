import Binary425Exact.ColorCover

/-!
# Redundant pairs of relations

If two generators have the same left factor, replacing the second
right factor by the sum of the two right factors is a basis change
within the first projection. There is a symmetric move on the left.
These moves suffice to remove four entries from the sorted list.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Color425.Frame
open Module Projection425

variable {V : Type} [AddCommGroup V] [Module F V]

def addLast (a : I → V) : I → V := ![a 0,a 1,a 2,a 3 + a 2]
def toggle (x : X) : X := ![x 0,x 1,x 2 + x 3,x 3]

theorem twice (a : I → V) : addLast (addLast a) = a := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  change a 3 + a 2 + a 2 = _
  rw [add_assoc,ZModModule.add_self,add_zero]
  rfl

theorem twice_toggle (x : X) : toggle (toggle x) = x := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change x 2 + x 3 + x 3 = _
    rw [add_assoc,ZModModule.add_self,add_zero]
    rfl
  rfl

theorem Code.addLast {a : I → V} {r : X} (c : Code a r) :
    Code (Frame.addLast a) (toggle r) := by
  intro x
  have e : lin (Frame.addLast a) x = lin a (toggle x) := by
    simp [lin,Frame.addLast,toggle,Fin.sum_univ_four,add_smul,smul_add]
    abel
  have v (y : X) : toggle x = y ↔ x = toggle y :=
    ⟨fun w => (twice_toggle x).symm.trans (congrArg toggle w),
      fun w => (congrArg toggle w).trans (twice_toggle y)⟩
  have z : toggle 0 = 0 := by decide +kernel
  rw [e,c,v,v,z]

theorem support_addLast (a : I → V) : support (addLast a) = support a := by
  have le (f : I → V) : support (addLast f) ≤ support f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have m (j : I) : f j ∈ support f := Submodule.subset_span ⟨j,rfl⟩
    fin_cases i
    · exact m 0
    · exact m 1
    · exact m 2
    exact Submodule.add_mem _ (m 3) (m 2)
  exact le_antisymm (le a) (by simpa only [twice] using le (addLast a))

theorem reindex (a : I → V) (e : Equiv.Perm I) : support (a ∘ e) = support a := by
  rw [support,Set.range_comp,Set.range_eq_univ.mpr e.surjective,Set.image_univ]
  rfl

theorem Code.model (p : X →ₗ[F] V) (h : Function.Injective p) (r : X) :
    Code (fun i => p (reduce r (unit i))) r := by
  intro x
  have decomp : ∑ i, x i • unit i = x := by
    ext j
    simp [Finset.sum_apply,unit,Pi.single_apply]
  have e : lin (fun i => p (reduce r (unit i))) x = p (reduce r x) := by
    change ∑ i, x i • p (reduce r (unit i)) = _
    conv => rhs; rw [← decomp]
    simp only [map_sum,map_smul]
  rw [e,← map_zero p,h.eq_iff,reduce_zero]

variable {j k : ℕ} {r s : X}

theorem right_move (m : Fixed (pattern r s) j k) (h : r = unit 2 + unit 3)
    (e : Equiv.Perm I) : Fixed (pattern (r ∘ e) (toggle s ∘ e)) j k := by
  let a := fun i => reduce r (unit i)
  let b := fun i => pad (reduce s (unit i))
  have c : Code a r := Code.model LinearMap.id (fun _ _ u => u) r
  have d : Code b s := Code.model pad pad_inj s
  have y : (fun i => outer (a i) (addLast b i)) = addLast (fun i => outer (a i) (b i)) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    change outer (a 3) (b 3 + b 2) = outer (a 3) (b 3) + outer (a 2) (b 2)
    rw [c.repeated h]
    exact map_add (fixedRow _) _ _
  apply standardize _ (c.reindex e) (d.addLast.reindex e)
  change Fixed (support ((fun i => outer (a i) (addLast b i)) ∘ e)) j k
  rw [reindex,y,support_addLast]
  exact m

theorem left_move (m : Fixed (pattern r s) j k) (h : s = unit 2 + unit 3)
    (e : Equiv.Perm I) : Fixed (pattern (toggle r ∘ e) (s ∘ e)) j k := by
  let a := fun i => reduce r (unit i)
  let b := fun i => pad (reduce s (unit i))
  have c : Code a r := Code.model LinearMap.id (fun _ _ u => u) r
  have d : Code b s := Code.model pad pad_inj s
  have y : (fun i => outer (addLast a i) (b i)) = addLast (fun i => outer (a i) (b i)) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    change outer (a 3 + a 2) (b 3) = outer (a 3) (b 3) + outer (a 2) (b 2)
    rw [d.repeated h]
    exact map_add (fixedColumn _) _ _
  apply standardize _ (c.addLast.reindex e) (d.reindex e)
  change Fixed (support ((fun i => outer (addLast a i) (b i)) ∘ e)) j k
  rw [reindex,y,support_addLast]
  exact m

end Color425.Frame
end
