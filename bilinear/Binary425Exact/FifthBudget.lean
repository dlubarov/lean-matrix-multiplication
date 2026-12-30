import Binary425Exact.FifthBasis

/-!
# Counting pure products together with kernels in the projection

For each defect block, split its kernel on W into the vertical part
and the image under projection. The first parts pay for the pure
products. The other parts bound the numbers of projected products
with a specified vanishing input coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace FifthBudget425
open Module Projection425 ColumnProjection425 FifthColumn425

abbrev Map := D →ₗ[F] Z

def null (W : Space) (a : Map) := W ⊓ a.ker
def projected (W : Space) (a : Map) := (null W a).map (defects4 takeFour)

theorem rank_formula {E : Type} [AddCommGroup E] [Module F E] (f : D →ₗ[F] E) (U : Space) :
    finrank F (U.map f) + finrank F (U ⊓ f.ker : Space) = finrank F U := by
  have e : (f.domRestrict U).ker.map U.subtype = U ⊓ f.ker := by
    ext y
    constructor
    · rintro ⟨x,m,rfl⟩
      exact ⟨x.property,m⟩
    exact fun h => ⟨⟨_,h.1⟩,h.2,rfl⟩
  rw [← e,Submodule.finrank_map_subtype_eq,← LinearMap.range_domRestrict,
    LinearMap.finrank_range_add_finrank_ker]

theorem split (W : Space) (a : Map) :
    finrank F (W.map a) + finrank F (projected W a) + finrank F (null (vertical W) a)
      = finrank F W := by
  rw [add_assoc,projected,show null (vertical W) a =
    null W a ⊓ (defects4 takeFour).ker from inf_right_comm _ _ _,rank_formula]
  exact rank_formula a W

theorem pure_sum (W : Space) :
    finrank F (FifthBasis425.pure W) ≤ finrank F (null (vertical W) p) +
      finrank F (null (vertical W) q) + finrank F (null (vertical W) r) := by
  let K := vertical W
  have le : FifthBasis425.pure W ≤ graphs K :=
    Submodule.span_le.mpr fun _ m => classified m
  refine (Submodule.finrank_mono le).trans ?_
  have hp : finrank F (graph K p (q+r)) ≤ finrank F (null K p) :=
    Submodule.finrank_map_le _ _
  have hq : finrank F (graph K q 0) ≤ finrank F (null K q) :=
    Submodule.finrank_map_le _ _
  have hr : finrank F (graph K r p) ≤ finrank F (null K r) :=
    Submodule.finrank_map_le _ _
  have j := Submodule.finrank_sup_add_finrank_inf_eq (graph K p (q+r)) (graph K q 0)
  have k := Submodule.finrank_sup_add_finrank_inf_eq (graph K p (q+r) ⊔ graph K q 0)
    (graph K r p)
  unfold graphs
  change _ ≤ finrank F (null K p) + finrank F (null K q) + finrank F (null K r)
  omega

theorem budget (W : Space) (dim : finrank F W = 12) :
    d W + finrank F (FifthBasis425.pure W) +
      (finrank F (projected W p) + finrank F (projected W q) + finrank F (projected W r)) ≤ 36 := by
  have hp := split W p
  have hq := split W q
  have hr := split W r
  have hs := pure_sum W
  rw [show d W = finrank F (W.map p) + finrank F (W.map q) + finrank F (W.map r) from rfl]
  omega

end FifthBudget425
end
