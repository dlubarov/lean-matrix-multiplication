import Binary425Exact.LineRecover

/-!
# At most one missing position can still be charged

The count of eleven triples used only the selected points. The same
argument counts any further projected coordinate recovered in its
block kernel. There are twelve available triples, so the total slack
is at most one.
-/

set_option autoImplicit false
noncomputable section
namespace LineBudget425
open Module Projection425 ColumnProjection425 FifthColumn425 FifthBudget425
open Forty425 FortyCode425 FortyTypes425 FortyCount425 FortyReduction425
open LinePlans425 LineRecover425 FortyTriples425

variable {n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem subset (w : Witness 1 0x3f00 n W b f) : chosen f ⊆ allowed := by
  intro i m
  obtain ⟨j,rfl⟩ := selected.mp m
  exact (available _).mpr (w.allowed j)

theorem extra (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (T : Finset Index)
    (t : T ⊆ allowed) (p : ∀ i ∈ T, paid W i) : T.card ≤ n + 1 := by
  let g : Fin T.card → Index := fun j => T.equivFin.symm j
  have inj : Function.Injective g :=
    Subtype.val_injective.comp T.equivFin.symm.injective
  have m (j : Fin T.card) : g j ∈ T := (T.equivFin.symm j).property
  have lo (j : Fin T.card) (ne : kind (g j) ≠ 3) :
      (point (g j)).2 ∈ projected W (block (kind (g j))) := (p _ (m j)).resolve_left ne
  have c₀ : count g 0 ≤ finrank F (projected W FifthColumn425.p) :=
    independent_count inj lo 0 (by decide)
  have c₁ : count g 1 ≤ finrank F (projected W q) :=
    independent_count inj lo 1 (by decide)
  have c₂ : count g 2 ≤ finrank F (projected W r) :=
    independent_count inj lo 2 (by decide)
  have c₃ : count g 3 ≤ 12 := by
    let e : {j // kind (g j) = 3} → {i : Index // kind i = 3 ∧ (0x3f00 : ℕ).testBit i.val = false} :=
      fun j => ⟨_,j.property,(available _).mp (t (m j.val))⟩
    rw [← capacities.2.1]
    exact Fintype.card_le_of_injective e
      (fun j k z => Subtype.ext (inj (show g j.val = g k.val from congrArg (fun v => v.val) z)))
  have hi := budget W w.dim
  have lower := (FortyCost425.lower eight seven six w.dim w.complete).2
  have size := w.size
  have sum := total g
  omega

def holes (S : Finset Index) := positions.filter (fun i => i ∉ S)

theorem list_eq (S : Finset Index) : (holes S).toFinset = allowed \ S := by
  ext i
  simp [holes,allowed]

theorem nodup (S : Finset Index) : (holes S).Nodup := counts.2.2.filter _

theorem len (w : Witness 1 0x3f00 n W b f) :
    2 ≤ (holes (chosen f)).length ∧ (holes (chosen f)).length ≤ 4 := by
  have h := Finset.card_sdiff_add_card_eq_card (subset w)
  rw [← list_eq,List.toFinset_card_of_nodup (nodup _),card w.distinct,counts.1] at h
  have lo := w.bounds.1
  have hi := w.size
  omega

theorem at_most_one (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness 1 0x3f00 n W b f) (x : ℕ)
    (ok : ∀ j ∈ allowed, x.testBit j.val = false → j ∈ chosen f) :
    ((holes (chosen f)).filter (gain x)).length ≤ 1 := by
  let D := (holes (chosen f)).filter (gain x)
  have u : D.toFinset ⊆ allowed \ chosen f := by
    rw [← list_eq]
    intro i m
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp m)).1
  have h := extra eight seven six w (chosen f ∪ D.toFinset)
    (Finset.union_subset (subset w) (u.trans Finset.sdiff_subset)) (by
      intro i m
      rcases Finset.mem_union.mp m with a|a
      · exact selected_paid (covers w) a
      exact recover w.vert (covers w) ok (List.mem_filter.mp (List.mem_toFinset.mp a)).2)
  have dj : Disjoint (chosen f) D.toFinset := Finset.disjoint_left.mpr fun _ a r =>
    (Finset.mem_sdiff.mp (u r)).2 a
  rw [Finset.card_union_of_disjoint dj,card w.distinct,List.toFinset_card_of_nodup
      ((nodup _).filter _)] at h
  exact Nat.le_of_add_le_add_left h

end LineBudget425
end
