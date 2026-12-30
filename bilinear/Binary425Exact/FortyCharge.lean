import Binary425Exact.FortyCount

/-!
# Bounding the sum of the three block ranks

Count one possible contribution for the block of each vertex and
one for each nonzero off-block component. In the case of two bad
vertices, the shared point and the two private points force each
vertex to vanish in the block of the other.
-/

set_option autoImplicit false
noncomputable section
namespace FortyCharge425
open Module Projection425 ColumnProjection425 Forty425 FortyCode425 FortyGrid425
open FortySection425 FortySolo425 FortyRegular425 FortyCount425

def useBlock (z : Values) (j : Slot) (a : Axis) := colour j = a ∨ z j a ≠ 0

open Classical in
def charge (z : Values) (j : Slot) :=
  ∑ a : Axis, if useBlock z j a then 1 else 0

theorem small {z : Values} {j : Slot} (h : Regular z j) : charge z j ≤ 1 := by
  classical
  have use (a : Axis) : useBlock z j a ↔ colour j = a := by
    unfold useBlock
    specialize h a
    tauto
  simp [charge,use]

theorem cheap {z : Values} {j : Slot} {a : Axis} (h : ¬useBlock z j a) :
    charge z j ≤ 2 := by
  classical
  have sub : Finset.univ.filter (useBlock z j) ⊆ Finset.univ.erase a := by
    intro b u
    exact Finset.mem_erase.mpr ⟨fun e => h (e ▸ (Finset.mem_filter.mp u).2),Finset.mem_univ _⟩
  rw [charge,← Finset.card_filter]
  exact (Finset.card_le_card sub).trans (by simp [Axis])

theorem full (z : Values) (j : Slot) : charge z j ≤ 3 := by
  rw [charge,← Finset.card_filter]
  exact (Finset.card_le_univ _).trans (by simp [Axis])

theorem distinct {j k : Slot} {i : Index} (h : hits j i) (m : hits k i)
    (ne : j ≠ k) : colour j ≠ colour k := by
  obtain ⟨⟨l,b⟩|e,rfl⟩ := bij.surjective i
  · rw [index,at_unit] at h m
    exact (ne (h.trans m.symm)).elim
  rw [index,at_edge] at h m
  exact fun r => ne (h.symm.trans ((congrArg (vertex e) r).trans m))

variable {S : Finset Index} {z : Values}

theorem pair (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z)
    {j k : Slot} (ne : j ≠ k) (eq : bad z = {j,k}) : charge z j ≤ 2 := by
  have two : (bad z).card = 2 := by rw [eq,Finset.card_pair ne]
  obtain ⟨i,m,h⟩ := single size fit two (j:=j) (by simp [eq])
  obtain ⟨l,n,g⟩ := single size fit two (j:=k) (by simp [eq])
  obtain ⟨t,o,u,v⟩ := shared size fit ne eq
  have c := distinct u v ne
  have it : i ≠ t := fun e => ne (h.2.2 k g.1 (e.symm ▸ v)).symm
  have w : On (input t (colour k)) (z j (colour k)) := by
    apply conform fit o u
    intro r ht d
    by_cases p : r = k
    · subst r
      rw [own _ _ v,← own _ _ g.2.1]
      exact agrees fit n g _
    have reg : Regular z r := by
      by_contra no
      have mem := marked.mpr no
      simp [eq,p,d] at mem
    exact .inl ((reg _).resolve_right fun a => distinct ht v p a.1)
  apply cheap (a:=colour k)
  rintro (e|a)
  · exact c e
  have e := (agrees fit m h (colour k)).resolve_left a
  exact c (different j i t h.2.1 u it _ (e.symm.trans (w.resolve_left a)) (e ▸ a))

theorem total (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z) (b : (bad z).card ≤ 2) :
    ∑ j, charge z j ≤ 14 := by
  classical
  let n := if (bad z).card = 2 then 1 else 2
  have h (j : Slot) : charge z j ≤ 1 + (if j ∈ bad z then n else 0) := by
    by_cases p : j ∈ bad z
    · rw [ite_eq_left p]
      dsimp [n]
      split
      next t =>
        obtain ⟨x,y,ne,eq⟩ := Finset.card_eq_two.mp t
        rw [eq,Finset.mem_insert,Finset.mem_singleton] at p
        rcases p with rfl|rfl
        · exact pair size fit ne eq
        exact pair size fit ne.symm (eq.trans (Finset.pair_comm _ _))
      exact full _ _
    rw [ite_eq_right p,add_zero]
    apply small
    exact of_not_not (fun q => p (marked.mpr q))
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  rw [Finset.sum_add_distrib,← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one]
  unfold n
  split <;> omega

theorem rank_block {W : Space} {v : Family} (s : Section W v) (a : Axis) :
    finrank F (W.map (axis a)) ≤ ∑ j : Slot, by
      classical
      exact if useBlock (values v) j a then 1 else 0 := by
  classical
  let J := {j // useBlock (values v) j a}
  let g : J → Z := fun j => axis a (v j)
  have le : W.map (axis a) ≤ Submodule.span F (Set.range g) := by
    rw [s.span,Submodule.map_span,← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases p : useBlock (values v) j a
    · exact Submodule.subset_span ⟨⟨j,p⟩,rfl⟩
    unfold useBlock at p
    push Not at p
    have e := zero_block j a p.1 _ (s.project j)
    have t : axis a (v j) = 0 := by
      ext i c
      by_cases h : c = 4
      · subst c; exact congrFun p.2 i
      obtain ⟨l,rfl⟩ : ∃ l : Fin 4, l.castSucc = c := ⟨⟨c,by omega⟩,by rfl⟩
      exact (project_apply (axis a (v j)) i l).symm.trans (congrArg (fun M : Q => M i l) e)
    rw [Function.comp_apply,t]
    exact Submodule.zero_mem _
  apply (Submodule.finrank_mono le).trans
  apply (finrank_range_le_card (R:=F) g).trans
  rw [Fintype.card_subtype,Finset.card_filter]

theorem rank_le {W : Space} {v : Family} (s : Section W v) :
    d W ≤ ∑ j, charge (values v) j := by
  unfold charge
  rw [Finset.sum_comm]
  have e : d W = ∑ a : Axis, finrank F (W.map (axis a)) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [e]
  exact Finset.sum_le_sum fun a _ => rank_block s a

end FortyCharge425
end
