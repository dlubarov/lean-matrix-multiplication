import Binary425Exact.CutSearch

/-!
# Symmetries of the defect search

An automorphism permutes the listed products and induces an invertible
linear map on defects. It may mix the defect blocks into the output
block. This suffices to transport complete spaces and to preserve the
weight of a cut on any stabilized space.
-/

set_option autoImplicit false
noncomputable section
namespace CutSymmetry425
open Binary425 Module ProductSpan425 CutWeight425 CutRank425 CutHistory425
open Projection425 (Z D Space)
open Truth425 (Case)
open scoped Classical

structure Symmetry (z : Case) where
  full : (Z × D) ≃ₗ[F] (Z × D)
  defect : D ≃ₗ[F] D
  project (a) : (full a).2 = defect a.2
  permute (a) : full a ∈ available z ↔ a ∈ available z

variable {z : Case} {U W : Space} {f : Equation}

def feasible (z : Case) (U : Space) (f : Equation) := f ∉ forms U ∧
  ∃ W : Space, W ≤ child U f ∧ finrank F W = 12 ∧ complete z W

namespace Symmetry
variable (s : Symmetry z)

def send (f : Equation) : Equation := f.comp s.defect.symm.toLinearMap

def fixes (U : Space) : Prop := ∀ a, s.defect a ∈ U ↔ a ∈ U

theorem send_apply (f : Equation) (x : D) : s.send f (s.defect x) = f x := by
  simp [send]

theorem transport (w : complete z W) : complete z (W.map s.defect.toLinearMap) := by
  let V := W.map s.defect.toLinearMap
  have maple : (Submodule.span F (active z W)).map s.full.toLinearMap ≤
      Submodule.span F (active z V) := by
    apply (Submodule.map_span_le _ _ _).mpr
    intro a m
    refine Submodule.subset_span ⟨(s.permute a).mpr m.1,?_⟩
    change (s.full a).2 ∈ V
    rw [s.project]
    exact ⟨_,m.2,rfl⟩
  rw [w] at maple
  apply le_antisymm (span_le _ _)
  intro t m
  obtain ⟨a,rfl⟩ := s.full.surjective t
  have h : (s.full a).2 ∈ V := m.2
  rw [s.project] at h
  obtain ⟨x,hx,eq⟩ := h
  have e : x = a.2 := s.defect.injective eq
  apply maple
  exact ⟨a,⟨Submodule.mem_top,e ▸ hx⟩,rfl⟩

theorem preserves (fix : s.fixes U) (ok : feasible z U f) : feasible z U (s.send f) := by
  obtain ⟨n,W,h,d,w⟩ := ok
  refine ⟨?_,_,?_,(s.defect.finrank_map_eq W).trans d,s.transport w⟩
  · intro vanish
    apply n
    exact mem_forms.mpr fun x m =>
      (s.send_apply f x).symm.trans (mem_forms.mp vanish _ ((fix x).mpr m))
  · rintro _ ⟨x,m,rfl⟩
    exact ⟨(fix x).mpr (h m).1,
      LinearMap.mem_ker.mpr ((s.send_apply f x).trans (LinearMap.mem_ker.mp (h m).2))⟩

theorem same_weight (fix : s.fixes U) (f : Equation) :
    weight z U f = weight z U (s.send f) := by
  have e (a : Z × D) : s.full a ∈ removed z U (s.send f) ↔ a ∈ removed z U f := by
    rw [mem_removed,mem_removed]
    change (s.full a ∈ available z ∧ (s.full a).2 ∈ U) ∧ s.send f (s.full a).2 ≠ 0 ↔ _
    rw [s.project,s.permute,fix,s.send_apply]
    rfl
  unfold weight
  apply Finset.card_bij (fun a _ => s.full a)
  · exact fun a m => (e a).mpr m
  · exact fun _ _ _ _ h => s.full.injective h
  · intro y m
    obtain ⟨x,rfl⟩ := s.full.surjective y
    exact ⟨x,(e x).mp m,rfl⟩

end Symmetry
end CutSymmetry425
end
