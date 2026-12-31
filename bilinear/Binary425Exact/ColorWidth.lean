import Binary425Exact.Color

/-!
# Widths of simple generators of a projection

The span of the left factors of the generators must supply every
column of a target matrix modulo the error space. The corresponding
right factors must supply every row. In dimension three, both lists
of factors must therefore be independent.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Color425
open Module Projection425

def rowsOf (U : Submodule F Y) : (Fin 4 → U) →ₗ[F] Z where
  toFun f := Matrix.of fun i => (f i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def colsOf (U : Submodule F X) : (Fin 5 → U) →ₗ[F] Z where
  toFun f := Matrix.of fun i j => (f j).val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def row (i : Fin 4) : Z →ₗ[F] Y where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def col (j : Fin 5) : Z →ₗ[F] X where
  toFun z i := z i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def support {V : Type} [AddCommGroup V] [Module F V] {k : ℕ} (a : Fin k → V) :=
  Submodule.span F (Set.range a)

theorem support_le {V : Type} [AddCommGroup V] [Module F V] {k : ℕ} (a : Fin k → V) :
    finrank F (support a) ≤ k := by
  have h := finrank_range_le_card (R := F) a
  rw [Fintype.card_fin] at h
  exact h

theorem outside {V : Type} [AddCommGroup V] [Module F V] {A : Submodule F V}
    {x : V} {a : F} (n : a ≠ 0) (m : a • x ∈ A) : x ∈ A := by
  simpa [smul_smul,n] using A.smul_mem a⁻¹ m

theorem factors {k : ℕ} {a : Fin k → X} {b : Fin k → Y} {x : X} {u : Y}
    (n : outer x u ≠ 0)
    (h : outer x u ∈ support (fun i => outer (a i) (b i))) :
    x ∈ support a ∧ u ∈ support b := by
  have nx : x ≠ 0 := by rintro rfl; exact n (by ext; simp [outer])
  have nu : u ≠ 0 := by rintro rfl; exact n (by ext; simp [outer])
  obtain ⟨i,r⟩ := Function.ne_iff.mp nx
  obtain ⟨j,s⟩ := Function.ne_iff.mp nu
  have l : support (fun i => outer (a i) (b i)) ≤ (support a).comap (col j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change col j (outer (a t) (b t)) ∈ support a
    rw [show col j (outer (a t) (b t)) = b t j • a t by ext k; exact mul_comm (a t k) (b t j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  have w : support (fun i => outer (a i) (b i)) ≤ (support b).comap (row i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change a t i • b t ∈ support b
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,rfl⟩)
  refine ⟨outside (a := u j) s ?_,outside (a := x i) r (w h)⟩
  rw [show u j • x = col j (outer x u) by ext k; exact mul_comm (u j) (x k)]
  exact l h

namespace View
variable {c : View} {W : Space}

theorem onto {V : Type} [AddCommGroup V] [Module F V]
    (h : Complete W) (g : (Z × D) →ₗ[F] c.Target W) (f : V →ₗ[F] c.Target W)
    (z : ∀ a, g (a,0) = c.mask W a) (m : ∀ t ∈ lifts W, g t ∈ f.range) :
    Function.Surjective f := by
  have u : Submodule.span F (lifts W) ≤ f.range.comap g :=
    Submodule.span_le.mpr m
  rw [h] at u
  intro y
  obtain ⟨a,rfl⟩ := (c.error W).mkQ_surjective y
  have v : g (a,0) ∈ f.range := u ⟨Submodule.mem_top,W.zero_mem⟩
  rw [z] at v
  exact v

theorem widths (h : Complete W) {k : ℕ} {a : Fin k → X} {b : Fin k → Y}
    (e : support (fun i => outer (a i) (b i)) = c.color W) :
    finrank F (c.Target W) ≤ 5 * finrank F (support a) ∧
    finrank F (c.Target W) ≤ 4 * finrank F (support b) := by
  have mem {t : Z × D} (m : t ∈ lifts W) : c.A t ∈ support (fun i => outer (a i) (b i)) :=
    e.symm ▸ (show c.A t ∈ c.color W from ⟨_,m.1,rfl⟩)
  constructor
  · have surj : Function.Surjective ((c.mask W).comp (colsOf (support a))) := by
      apply onto h ((c.mask W).comp c.L)
      · intro z
        simp [L]
      intro t m
      by_cases n : c.A t = 0
      · exact ⟨0,by rw [map_zero,LinearMap.comp_apply,(c.zero W m n).1]⟩
      obtain ⟨x,y,u,v,d,l,_⟩ := c.read W m
      have r := mem m
      rw [d] at r n
      have k := (factors n r).1
      refine ⟨fun j => ⟨v j • x,Submodule.smul_mem _ _ k⟩,?_⟩
      rw [LinearMap.comp_apply,LinearMap.comp_apply,l]
      congr 1
      ext i j
      exact mul_comm (v j) (x i)
    simpa [finrank_pi_fintype,Target] using LinearMap.finrank_le_finrank_of_surjective surj
  have surj : Function.Surjective ((c.mask W).comp (rowsOf (support b))) := by
    apply onto h ((c.mask W).comp c.B)
    · intro z
      simp [B]
    intro t m
    by_cases n : c.A t = 0
    · exact ⟨0,by rw [map_zero,LinearMap.comp_apply,(c.zero W m n).2]⟩
    obtain ⟨x,y,u,v,d,_,r⟩ := c.read W m
    have l := mem m
    rw [d] at l n
    have k := (factors n l).2
    refine ⟨fun i => ⟨y i • u,Submodule.smul_mem _ _ k⟩,?_⟩
    rw [LinearMap.comp_apply,LinearMap.comp_apply,r]
    rfl
  simpa [finrank_pi_fintype,Target] using LinearMap.finrank_le_finrank_of_surjective surj

theorem simple_basis (c : View) (h : Complete W) {k : ℕ} (e : finrank F (c.color W) = k) :
    ∃ (a : Fin k → X) (b : Fin k → Y),
    support (fun i => outer (a i) (b i)) = c.color W ∧
    LinearIndependent F (fun i => outer (a i) (b i)) ∧
    ∀ i, ∃ t ∈ lifts W, c.A t = outer (a i) (b i) := by
  obtain ⟨f,m,li,sp⟩ := c.lift_basis W h e
  choose a y b v r using fun i => c.read W (m i)
  have w : c.A ∘ f = fun i => outer (a i) (b i) := funext fun i => (r i).1
  rw [w] at li sp
  exact ⟨a,b,sp,li,fun i => ⟨_,m i,(r i).1⟩⟩

theorem at_least_three (c : View) (h : Complete W) (dim : finrank F W = 12) :
    3 ≤ finrank F (c.color W) := by
  obtain ⟨a,b,e,_⟩ := c.simple_basis h rfl
  have u := (widths h e).2
  have v := c.target_lower W dim
  have w := support_le b
  omega

end View
end Color425
end
