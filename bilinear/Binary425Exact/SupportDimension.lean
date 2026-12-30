import Binary425Exact.SupportAction

/-!
# Why a missed support only needs to be considered in dimension twelve

A basis of the active product span gives a formula with one term per
basis element. The unconditional lower bound of 32 forces at least
twelve defect dimensions.
-/

set_option autoImplicit false
namespace SupportAction425
open Module Projection425 ProductSpan425
open Truth425 (Case)

theorem dimension {z : Case} {W : Space} (h : ProductSpan425.complete z W) :
    12 ≤ finrank F W := by
  have size : finrank F (Submodule.span F (active z W)) = 20 + finrank F W := by
    rw [h,(Submodule.prodEquiv (⊤ : Submodule F Z) W).finrank_eq,finrank_prod,finrank_top]
    simp [Z,finrank_matrix]
  have base := Submodule.exists_fun_fin_finrank_span_eq F (active z W)
  rw [size] at base
  obtain ⟨B,m,sp,_⟩ := base
  choose x y u v e _ using fun i => mem_available (m i).1
  have s : Spans x y u v := by
    intro a
    have inside : (a,(0 : D)) ∈ Submodule.span F (Set.range B) := by
      rw [sp,h]
      exact ⟨Submodule.mem_top,W.zero_mem⟩
    obtain ⟨w,hw⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp inside
    have eq : B = terms x y u v := funext e
    rw [eq,combine_terms] at hw
    simp only [defects,LinearMap.prod_apply,Function.prod,Prod.mk.injEq,Prod.mk_eq_zero] at hw
    obtain ⟨a₁,a₂,a₃,a₄⟩ := hw
    refine ⟨w,a₁,a₂,a₃,?_⟩
    rw [prodL,prodR,prodR,a₁,a₂,a₃,zero_add,add_zero] at a₄
    exact add_left_cancel (a₄.trans (ZModModule.add_self a).symm)
  obtain ⟨p,b⟩ := basis_of_spans x y u v s
  have lower := Binary425.matrix_multiplication (fun t => left (x t) (y t))
    (fun t => right (u t) (v t)) p (extend_basis _ _ _ b)
  rw [Fintype.card_fin] at lower
  exact Nat.le_of_add_le_add_left (show 20 + 12 ≤ 20 + finrank F W from lower)

end SupportAction425
