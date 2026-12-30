import Binary425Exact.SupportData

/-!
# Cuts formed by adding entry masks

In two systems the thirteen forms include sums of defect coordinates.
Use the same sparse representation as for the output obstructions,
with a check that every summand is a defect entry.
-/

set_option autoImplicit false
namespace SupportMixed425
open Module Projection425 SupportData425 SupportRank425 ProductSpan425
open Catalog425 (Pair)
open Products425 (products)
open Truth425 (Case)

abbrev Mix := Row × ℕ

def isMix (T : Table) (c : Mix) :=
  c.1.all (fun j => j.val < 60) && SupportData425.combine T c.1 == c.2

noncomputable section

theorem factor (l : Row) (h : l.all (fun j => j.val < 60) = true) :
    ∃ G : Dual F D, ∀ t : Full, form l t = G t.2 := by
  induction l with
  | nil => exact ⟨0,fun _ => rfl⟩
  | cons j l ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨G,k⟩ := ih h.2
    have aux : ∃ L : Dual F D, ∀ t : Full, coordinate j t = L t.2 := by
      unfold coordinate
      dsimp only
      split
      · exact ⟨(atPos j.val).comp FifthColumn425.p,fun _ => rfl⟩
      split
      · exact ⟨(atPos j.val).comp FifthColumn425.q,fun _ => rfl⟩
      simp only [ite_eq_left h.1]
      exact ⟨(atPos j.val).comp FifthColumn425.r,fun _ => rfl⟩
    obtain ⟨L,a⟩ := aux
    exact ⟨L+G,fun t => by rw [form,LinearMap.add_apply,a,k]; rfl⟩

theorem bound {z : Case} {W : Space} (P : List Pair) (T : Table) (l : List Mix) (B : List Block)
    (e : products z = P) (table : correct P T) (cuts : l.all (isMix T) = true)
    (blocks : B.all (isBlock T) = true)
    (ok : verify (B.map (fun b => b.2.1)) (l.map Prod.snd) = true)
    (h : ProductSpan425.complete z W) : l.length ≤ finrank F W := by
  rw [← List.length_map (f:=Prod.snd)]
  refine SupportRank425.rank h e _ _ ?_ ?_ ok
  · intro x m
    obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
    have hc := List.all_eq_true.mp cuts _ r
    simp only [isMix,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨G,m⟩ := factor _ hc.1
    refine ⟨G,fun i => ?_⟩
    rw [← m,← hc.2,meaning table]
  intro y m
  obtain ⟨c,r,rfl⟩ := List.mem_map.mp m
  have hc := List.all_eq_true.mp blocks _ r
  simp only [isBlock,Bool.and_eq_true,beq_iff_eq] at hc
  exact ⟨form c.1,⟨sample c.2.2,by rw [hc.2]; exact one_ne_zero⟩,
    fun i => by rw [← hc.1,meaning table]⟩

end
end SupportMixed425
