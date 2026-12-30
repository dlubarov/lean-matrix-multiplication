import Binary425Exact.LocalPlane

/-!
# The common plane in a linear residual

When the cubic coefficient vanishes, the weighted sums of all circuits
belong to the same three-dimensional space. This supplies the dimension
and local geometry hypotheses of the abstract common-plane theorem.
-/

set_option autoImplicit false
noncomputable section
namespace CommonLabels425
open Binary425 BinaryGrowth425 CrossRows425 Labels425 Moments425 CircuitRank425 Module Finset
open CommonPlane425 hiding F
open scoped Classical symmDiff

variable {J : Type} {a : J → Left} {b : J → Right} {U S D : Finset J}
variable {Γ : Submodule F Row}

def bound (a : J → Left) (b : J → Right) (Γ : Submodule F Row) :=
  ∀ S, dep (T a b) S → V a b S ≤ Γ

theorem spaces (ok : Good a b U) (h : bound a b Γ) :
    ∀ S, S ⊆ U → circuit (T a b) S → ∃ W : Submodule F Row,
      2 ≤ finrank F W ∧ W ≤ Γ ∧ W ≤ rows a b S :=
  fun S su c => ⟨V a b S,lower ok su c,h S c.1,inside a b S⟩

theorem local_plane (ok : Good a b U) (m : minimalTwo (T a b) U)
    (dim : finrank F Γ ≤ 3) (h : bound a b Γ) :
    ∀ i ∈ U, ∀ j ∈ U, minor (a i) = minor (a j) := by
  obtain ⟨P,Q,pu,qu,p,q,ne⟩ := m.1
  obtain ⟨cover,cp,cq,cr,_⟩ := three m Γ dim (spaces ok h) pu qu p q ne
  have ru : P ∆ Q ⊆ U := symmDiff_subset_union.trans (union_subset pu qu)
  have fa := group m pu ru cr.1 dim (h P p) (h _ cr.1) (lower ok ru cr)
  have fb := group m pu qu q dim (h P p) (h Q q) (lower ok qu cq)
  have fc := group m qu pu p dim (h Q q) (h P p) (lower ok pu cp)
  have diff_sum (A B : Finset J) (rel : dep (T a b) A) :
      ∑ j ∈ A \ B, T a b j = ∑ j ∈ A ∩ B, T a b j := by
    have e := sum_sdiff (f:=T a b) (inter_subset_left : A ∩ B ⊆ A)
    have k : A \ (A ∩ B) = A \ B := by
      ext j
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [k,rel.2,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self] at e
    exact e
  apply LocalPlane425.triple ok (inter_subset_left.trans pu) (sdiff_subset.trans pu)
    (sdiff_subset.trans qu) _ _ _ _ _ fb fc (diff_sum P Q p) (by rw [diff_sum Q P q,inter_comm])
  · intro j hj
    rw [← cover,mem_union] at hj
    simp only [mem_inter,mem_sdiff]
    tauto
  · exact disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (mem_inter.mp l).2
  · exact disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (mem_inter.mp l).1
  · exact disjoint_left.mpr fun _ l r => (mem_sdiff.mp r).2 (mem_sdiff.mp l).1
  · exact LocalPlane425.subfew fa fun i hi => by
      simp only [mem_sdiff,mem_symmDiff]
      rw [mem_inter] at hi
      tauto

theorem common (ok : Good a b U) (many : two (T a b) U)
    (dim : finrank F Γ ≤ 3) (h : bound a b Γ) (su : S ⊆ U) (rel : dep (T a b) S) :
    ∀ i ∈ S, ∀ j ∈ S, minor (a i) = minor (a j) :=
  common_of_dimensions many (fun i => minor (a i))
    (fun _ wu m => local_plane (ok.sub wu) m dim h) Γ dim (spaces ok h) S S su su rel rel

theorem linear {g f : J → F} {r s v : Row} (eq : Equations a b g f r s v 0) :
    ∃ Γ : Submodule F Row, finrank F Γ ≤ 3 ∧ bound a b Γ := by
  let Γ := Submodule.span F ({r,s,v} : Set Row)
  have yr : r ∈ Γ := Submodule.subset_span (by simp)
  have ys : s ∈ Γ := Submodule.subset_span (by simp)
  have yv : v ∈ Γ := Submodule.subset_span (by simp)
  refine ⟨Γ,?_,?_⟩
  · have est := finrank_span_le_card (R:=F) ({r,s,v} : Set Row)
    apply est.trans
    simp only [Set.toFinset_insert,Set.toFinset_singleton]
    exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))
  intro S rel
  apply V_le.mpr
  intro k i
  fin_cases k
  · change weighted a b S 0 i ∈ Γ
    rw [eq.first S rel.2]
    exact Γ.add_mem (Γ.add_mem (Γ.smul_mem _ yv) (Γ.smul_mem _ ys)) (Γ.smul_mem _ yr)
  · change weighted a b S 1 i ∈ Γ
    rw [eq.second S rel.2,smul_zero,zero_add]
    exact Γ.add_mem (Γ.add_mem (Γ.smul_mem _ ys) (Γ.smul_mem _ yr)) (Γ.smul_mem _ yv)

end CommonLabels425
end
