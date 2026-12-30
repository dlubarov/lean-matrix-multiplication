import Binary425Exact.FortyReduction

/-!
# Transporting a choice of fifth-column lifts

An elementary change acts on the full product and its defect. It need
not fix the output component separately. Preserving the kernel of the
projection suffices to preserve all ranks used by the fifth-column test.
-/

set_option autoImplicit false
noncomputable section
namespace FortyTransport425
open Module Projection425 ColumnProjection425 FifthBasis425 Forty425 FortyPlane425
open FortyReduction425
open ProductSpan425 (product)

abbrev Whole := Z × D
abbrev project4 := all4 takeFour
abbrev trimD := defects4 takeFour

structure Change where
  full : Whole →ₗ[F] Whole
  part : D →ₗ[F] D
  twice : Function.Involutive full
  twiceD : Function.Involutive part
  project (a : Whole) : (full a).2 = part a.2
  sends (x y : X) (u v : Y) : ∃ r s p q, full (blocks x y u v) = blocks r s p q
  keeps (a : Whole) : project4 a = 0 → project4 (full a) = 0

namespace Change
variable (g : Change)

theorem vertical_zero (a : D) (z : trimD a = 0) : trimD (g.part a) = 0 := by
  have t : project4 (0,a) = 0 := Prod.ext ((ColumnProjection425.project takeFour).map_zero) z
  have u := congrArg Prod.snd (g.keeps _ t)
  change trimD (g.full (0,a)).2 = 0 at u
  rwa [g.project] at u

theorem vertical_map (W : Space) : (vertical W).map g.part = vertical (W.map g.part) := by
  apply le_antisymm
  · rintro _ ⟨a,m,rfl⟩
    exact ⟨⟨a,m.1,rfl⟩,LinearMap.mem_ker.mpr (g.vertical_zero a (LinearMap.mem_ker.mp m.2))⟩
  · rintro _ ⟨⟨a,m,rfl⟩,k⟩
    have h := g.vertical_zero _ (LinearMap.mem_ker.mp k)
    rw [g.twiceD] at h
    exact ⟨a,⟨m,LinearMap.mem_ker.mpr h⟩,rfl⟩

theorem send_lift {a : Whole} {W : Space} (m : a ∈ lifts W) :
    g.full a ∈ lifts (W.map g.part) := by
  refine ⟨⟨a.2,m.1,(g.project a).symm⟩,?_⟩
  obtain ⟨x,y,u,v,rfl⟩ := m.2
  exact g.sends x y u v

theorem lift_map (W : Space) : g.full '' lifts W = lifts (W.map g.part) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a,m,rfl⟩
    exact g.send_lift m
  intro a h
  have u := g.send_lift h
  obtain ⟨b,⟨c,m,rfl⟩,e⟩ := u.1
  rw [g.twiceD] at e
  exact ⟨g.full a,⟨e ▸ m,u.2⟩,g.twice a⟩

theorem pure_map (W : Space) : (pure W).map g.full = pure (W.map g.part) := by
  unfold FifthBasis425.pure
  rw [Submodule.map_span,g.lift_map,g.vertical_map]

theorem target_map (W : Space) : (target W).map g.full = target (W.map g.part) := by
  apply le_antisymm
  · rintro _ ⟨a,m,rfl⟩
    exact ⟨Submodule.mem_top,a.2,m.2,(g.project a).symm⟩
  rintro ⟨z,_⟩ ⟨_,a,m,rfl⟩
  refine ⟨g.full (z,g.part a),⟨Submodule.mem_top,?_⟩,g.twice _⟩
  rw [g.project]
  exact (g.twiceD a).symm ▸ m

theorem vertical_rank (W : Space) :
    finrank F (vertical (W.map g.part)) = finrank F (vertical W) := by
  rw [← g.vertical_map]
  exact (LinearEquiv.ofInvolutive g.part g.twiceD).finrank_map_eq _

theorem pure_rank (W : Space) :
    finrank F (pure (W.map g.part)) = finrank F (pure W) := by
  rw [← g.pure_map]
  exact (LinearEquiv.ofInvolutive g.full g.twice).finrank_map_eq _

theorem same {a b : Whole} (e : project4 a = project4 b) :
    project4 (g.full a) = project4 (g.full b) := by
  have z := g.keeps (a-b) (by rw [map_sub,e,sub_self])
  rwa [map_sub,map_sub,sub_eq_zero] at z

def acts (p : Index → Index) :=
  ∀ i, point (p i) = project4 (g.full (product (rep i)))

theorem move {k x y n : ℕ} {W : Space} {b : Fin n → Whole} {f : Fin n → Index}
    {p : Index → Index} (ip : Function.Injective p) (action : g.acts p)
    (w : Witness k x n W b f) (a : avoids (p ∘ f) y) :
    Witness k y n (W.map g.part) (g.full ∘ b) (p ∘ f) where
  dim := ((LinearEquiv.ofInvolutive g.part g.twiceD).finrank_map_eq W).trans w.dim
  vert := (g.vertical_rank W).trans w.vert
  size := by rw [g.pure_rank,w.size]
  terms i := g.send_lift (w.terms i)
  projected i := (action (f i)).trans (g.same ((point_eq _).symm.trans (w.projected i)))
  distinct := ip.comp w.distinct
  allowed := a
  full := by
    rw [Set.range_comp,← Submodule.map_span,← g.pure_map,← Submodule.map_sup,w.full,g.target_map]

end Change
end FortyTransport425
end
