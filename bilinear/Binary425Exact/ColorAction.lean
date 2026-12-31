import Binary425Exact.ColorFrame
import Binary425Exact.PlaneMaximum

/-!
# Simultaneous changes of outer coordinates

The action on the target and the three auxiliary blocks is the same.
It preserves completeness and every projection dimension. We use this
action to put a four-dimensional first projection into a standard form.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Color425.Frame
open Module Projection425 PlanePairs425

abbrev Left := X ≃ₗ[F] X
abbrev Right := Y ≃ₗ[F] Y

def matrix (a : Left) (b : Right) : Z ≃ₗ[F] Z :=
  LinearEquiv.ofInjectiveEndo (grid a.toLinearMap b.toLinearMap)
    (grid_injective a.injective b.injective)

def triple (e : Z ≃ₗ[F] Z) : D ≃ₗ[F] D := e.prodCongr (e.prodCongr e)

theorem transport_outer {W : Space} (h : Complete W) (a : Left) (b : Right) :
    Complete (W.map (triple (matrix a b)).toLinearMap) := by
  let e := matrix a b
  let f := (triple e).toLinearMap
  let g := e.toLinearMap.prodMap f
  have le : Submodule.map g (Submodule.span F (lifts W)) ≤ Submodule.span F (lifts (W.map f)) := by
    rw [Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨t,⟨m,x,y,u,v,rfl⟩,rfl⟩
    refine ⟨Submodule.mem_map_of_mem m,a x,a y,b u,b v,?_⟩
    let G := grid a.toLinearMap b.toLinearMap
    change (G (outer x v),G (outer x u),G (outer y v),G (outer (x+y) (u+v))) = _
    simp only [G,grid_outer,blocks,map_add,LinearEquiv.coe_toLinearMap]
  rw [h] at le
  refine le_antisymm (Submodule.span_le.mpr (fun t m => ⟨Submodule.mem_top,m.1⟩)) ?_
  rintro ⟨z,d⟩ ⟨_,w,m,rfl⟩
  apply le
  exact ⟨(e.symm z,w),⟨Submodule.mem_top,m⟩,Prod.ext (e.apply_symm_apply z) rfl⟩

theorem first_map (W : Space) (e : Z ≃ₗ[F] Z) :
    first (W.map (triple e).toLinearMap) = (first W).map e.toLinearMap := by
  rw [first,first,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem second_map (W : Space) (e : Z ≃ₗ[F] Z) :
    second (W.map (triple e).toLinearMap) = (second W).map e.toLinearMap := by
  rw [second,second,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem third_map (W : Space) (e : Z ≃ₗ[F] Z) :
    third (W.map (triple e).toLinearMap) = (third W).map e.toLinearMap := by
  rw [third,third,← Submodule.map_comp,← Submodule.map_comp]
  rfl

def pattern (r s : X) : Submodule F Z :=
  support fun i => outer (reduce r (unit i)) (pad (reduce s (unit i)))

def Fixed (P : Submodule F Z) (j k : ℕ) : Prop :=
  ∃ W : Space, finrank F W = 12 ∧ Complete W ∧ first W = P ∧
    finrank F (first W) = 4 ∧ finrank F (second W) = j ∧ finrank F (third W) = k

theorem Fixed.forget {P : Submodule F Z} {j k : ℕ} (h : Fixed P j k) : ExistsWith 4 j k := by
  obtain ⟨W,m,c,_,x⟩ := h
  exact ⟨W,m,c,x⟩

theorem Fixed.move {P : Submodule F Z} {j k : ℕ} (h : Fixed P j k) (a : Left) (b : Right) :
    Fixed (P.map (matrix a b).toLinearMap) j k := by
  obtain ⟨W,m,c,w,x,y,z⟩ := h
  let e := matrix a b
  refine ⟨_,((triple e).submoduleMap W).finrank_eq.symm.trans m,transport_outer c a b,?_⟩
  rw [first_map,second_map,third_map]
  exact ⟨congrArg (fun S : Submodule F Z => S.map e.toLinearMap) w,
    (e.submoduleMap _).finrank_eq.symm.trans x,(e.submoduleMap _).finrank_eq.symm.trans y,
    (e.submoduleMap _).finrank_eq.symm.trans z⟩

theorem standardize {a : I → X} {b : I → Y} {r s : X} {j k : ℕ}
    (p : Fixed (support (fun i => outer (a i) (b i))) j k)
    (c : Code a r) (d : Code b s) : Fixed (pattern r s) j k := by
  obtain ⟨e,u⟩ := normalize c LinearMap.id (fun _ _ h => h)
  obtain ⟨f,v⟩ := normalize d pad pad_inj
  have m := p.move e f
  rw [support,Submodule.map_span,← Set.range_comp] at m
  have w : (matrix e f).toLinearMap ∘ (fun i => outer (a i) (b i)) =
      (fun i => outer (reduce r (unit i)) (pad (reduce s (unit i)))) := by
    funext i
    change grid e.toLinearMap f.toLinearMap (outer (a i) (b i)) = _
    rw [grid_outer]
    exact congrArg₂ outer (u i) (v i)
  rw [w] at m
  exact m

end Color425.Frame
end
