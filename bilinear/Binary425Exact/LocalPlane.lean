import Binary425Exact.CircuitRank

/-!
# Three equal sums determine one left plane

Read any minor in the sum of alternating rows. Each group contributes
the right sum of a subset, with at most two distinct labels. If this
subset is proper and nonempty there is only one label. Thus at most one
of the three groups can contribute a proper subset to a nonzero value.
Each nonzero value is the whole right sum in at least two groups, so
there is only one such value. Within each group the subset is uniquely
determined by the value, and every position occurs for some minor.
-/

set_option autoImplicit false
noncomputable section
namespace LocalPlane425
open Binary425 BinaryGrowth425 CrossRows425 Labels425 Moments425 CircuitRank425 Module Finset
open CommonPlane425 hiding F
open scoped Classical symmDiff

variable {J : Type} {a : J → Left} {b : J → Right} {U A B C S D : Finset J}

theorem subfew (small : few a S) (d : D ⊆ S) : few a D := by
  obtain ⟨u,v,h⟩ := small
  exact ⟨u,v,fun j hj => h j (d hj)⟩

theorem unique (ok : Good a b U) (su : S ⊆ U) (small : few a S)
    (as' : A ⊆ S) (bs : B ⊆ S) (eq : total b A = total b B) : A = B := by
  by_contra ne
  have sub : A ∆ B ⊆ S := symmDiff_subset_union.trans (union_subset as' bs)
  apply ok.total_ne (sub.trans su) (ne_empty_iff_nonempty.mp (mt symmDiff_eq_empty.mp ne))
    (subfew small sub)
  have ha := sum_sdiff (f:=b) (inter_subset_left : A ∩ B ⊆ A)
  have hb := sum_sdiff (f:=b) (inter_subset_right : A ∩ B ⊆ B)
  have e : A ∆ B = A \ (A ∩ B) ∪ (B \ (A ∩ B)) := by
    ext i
    simp only [mem_symmDiff,mem_sdiff,mem_union,mem_inter]
    tauto
  have dis : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := by
    apply disjoint_left.mpr
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [total,e,sum_union dis,add_right_cancel (ha.trans (eq.trans hb.symm)),twice]

theorem proper_mono (small : few a S) (i k) (ne : part a S i k ≠ S) :
    mono a (part a S i k) := by
  obtain ⟨u,v,h⟩ := small
  by_cases z : minor u i k = 1
  · have n : minor v i k ≠ 1 := by
      intro e
      apply ne
      apply filter_true_of_mem
      intro j hj
      rcases h j hj with m|m <;> simp [m,z,e]
    refine ⟨u,fun j hj => (h j (mem_filter.mp hj).1).resolve_right fun f => n ?_⟩
    exact f ▸ (mem_filter.mp hj).2
  · refine ⟨v,fun j hj => (h j (mem_filter.mp hj).1).resolve_left fun f => z ?_⟩
    exact f ▸ (mem_filter.mp hj).2

theorem whole (ok : Good a b U) (au : A ⊆ U) (bu : B ⊆ U)
    (ab : Disjoint A B) (sa : few a A) (sb : few a B) (i k) {z : Right} (nz : z ≠ 0)
    (ha : total b (part a A i k) = z) (hb : total b (part a B i k) = z) :
    z = total b A ∨ z = total b B := by
  by_cases p : part a A i k = A
  · exact .inl (ha.symm.trans (congrArg (total b) p))
  by_cases q : part a B i k = B
  · exact .inr (hb.symm.trans (congrArg (total b) q))
  have non (D : Finset J) (h : total b D = z) : D.Nonempty := by
    by_contra! n
    exact nz (h.symm.trans (by simp [n,total]))
  exact False.elim <| ok.sep _ _ ((filter_subset _ _).trans au) ((filter_subset _ _).trans bu)
    (non _ ha) (non _ hb) (ab.mono (filter_subset _ _) (filter_subset _ _))
    (proper_mono sa i k p) (proper_mono sb i k q) (ha.trans hb.symm)

theorem all_one (ok : Good a b U) (su : S ⊆ U) (small : few a S)
    (z : Fin 4 → Fin 4 → Right)
    (one : ∀ i k r s, z i k ≠ 0 → z r s ≠ 0 → z i k = z r s)
    (eq : ∀ i k, total b (part a S i k) = z i k)
    (j : J) (hj : j ∈ S) (i k) : minor (a j) i k = 1 ↔ z i k ≠ 0 := by
  have hit (r s) (e : minor (a j) r s = 1) : z r s ≠ 0 := by
    rw [← eq]
    exact ok.total_ne ((filter_subset _ _).trans su) ⟨j,mem_filter.mpr ⟨hj,e⟩⟩
      (subfew small (filter_subset _ _))
  refine ⟨hit i k,fun nz => ?_⟩
  obtain ⟨r,s,m⟩ := Elimination425.pivot _ (ok.full j (su hj))
  have e : part a S r s = part a S i k :=
    unique ok su small (filter_subset _ _) (filter_subset _ _)
      ((eq r s).trans ((one r s i k (hit r s m) nz).trans (eq i k).symm))
  have nj : j ∈ part a S r s := mem_filter.mpr ⟨hj,m⟩
  rw [e] at nj
  exact (mem_filter.mp nj).2

theorem triple (ok : Good a b U)
    (au : A ⊆ U) (bu : B ⊆ U) (cu : C ⊆ U) (cover : ∀ j ∈ U, j ∈ A ∨ j ∈ B ∨ j ∈ C)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (sa : few a A) (sb : few a B) (sc : few a C)
    (eb : ∑ j ∈ B, T a b j = ∑ j ∈ A, T a b j)
    (ec : ∑ j ∈ C, T a b j = ∑ j ∈ A, T a b j) :
    ∀ j ∈ U, ∀ l ∈ U, minor (a j) = minor (a l) := by
  let z := fun i k => total b (part a A i k)
  have one (i k r s) (n : z i k ≠ 0) (m : z r s ≠ 0) : z i k = z r s := by
    have p := whole ok au bu ab sa sb i k n rfl (part_eq eb i k)
    have q := whole ok au cu ac sa sc i k n rfl (part_eq ec i k)
    have u := whole ok bu cu bc sb sc i k n (part_eq eb i k) (part_eq ec i k)
    have p' := whole ok au bu ab sa sb r s m rfl (part_eq eb r s)
    have q' := whole ok au cu ac sa sc r s m rfl (part_eq ec r s)
    have u' := whole ok bu cu bc sb sc r s m (part_eq eb r s) (part_eq ec r s)
    grind
  have e (j) (hj : j ∈ U) (i k) : minor (a j) i k = 1 ↔ z i k ≠ 0 := by
    rcases cover j hj with h|h|h
    · exact all_one ok au sa z one (fun _ _ => rfl) j h i k
    · exact all_one ok bu sb z one (part_eq eb) j h i k
    · exact all_one ok cu sc z one (part_eq ec) j h i k
  intro j hj l hl
  funext i k
  by_cases nz : z i k ≠ 0
  · exact ((e j hj i k).mpr nz).trans ((e l hl i k).mpr nz).symm
  exact ((TwoLabels425.binary _).resolve_right (mt (e j hj i k).mp nz)).trans
    ((TwoLabels425.binary _).resolve_right (mt (e l hl i k).mp nz)).symm

end LocalPlane425
end
