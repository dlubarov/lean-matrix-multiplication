import Binary425Exact.Encoding
import Binary425Exact.Endpoint

/-!
# The case without a scaled copy on the lifts

Restriction to the original list maps the second product onto the
second product there. On the extended list the residual line gives
the determinant identities at all available products at once.
-/

set_option autoImplicit false
noncomputable section
namespace Small425
open Binary425 BinaryGrowth425 CubicWords425 Lifts425 Module Directions425
open FirstProduct425 Encoding425
open scoped Classical

variable {J : Type} [Fintype J] {a : J → Left} {b : J → Right} {p : J → Out}

def pull (a : J → Left) (b : J → Right) : (ListOf a b → R) →ₗ[R] (J → R) where
  toFun x j := x (.inl j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_le (a : J → Left) (b : J → Right) :
    finrank R (space a b) ≤ finrank R (space (left a b) (right a b)) := by
  have h : space a b ≤ (space (left a b) (right a b)).map (pull a b) := by
    apply act_le.mpr
    intro i v hv
    have mem : extend a b v ∈ products (leftWord (left a b)) (rightWord (right a b)) := by
      rw [← graph]
      exact Submodule.mem_map_of_mem hv
    exact ⟨_,act_mem _ _ i mem,rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

theorem small_dims (eight : Projection425.NoEight) (form : valid a b p)
    (len : Fintype.card J = 32) (small : ¬ Large a b) :
    finrank R (space a b) = 21 ∧
    finrank R (line (left a b) (right a b) (out a b p)) = 1 := by
  obtain ⟨eq,hi,large⟩ := growth_lifts form len
  have := mt large small
  have := Endpoint425.lower eight form len
  have := restrict_le a b
  omega

theorem det {I : Type} [Fintype I] {L : Submodule R (I → R)} {u v : I → R}
    (dim : finrank R L = 1) (hu : u ∈ L) (hv : v ∈ L) (i j : I) :
    u i * v j = v i * u j := by
  by_cases z : u = 0
  · simp [z]
  have ne : (⟨u,hu⟩ : L) ≠ 0 := fun h => z (congrArg Subtype.val h)
  have top := (finrank_eq_one_iff_of_ne_zero _ ne).mp dim
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (show (⟨v,hv⟩ : L) ∈ R ∙ (⟨u,hu⟩ : L) by rw [top]; exact Submodule.mem_top)
  rw [← show c • u = v from congrArg Subtype.val hc]
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm,mul_assoc]

theorem degenerate (a : J → Left) (b : J → Right) (p : J → Out)
    (u : Left) (v : Right) (e : u = 0 ∨ v = 0) (c : Index) :
    LiftRank425.entry a b p u v c = 0 := by
  have r : CrossRows425.row u v c = 0 := by
    rcases e with rfl|rfl <;> simp [CrossRows425.row,CrossRows425.minor,CrossRows425.x,CrossRows425.y]
  have z (k l) : ResidualRank425.raw u v k l = 0 := by
    ext
    rcases e with rfl|rfl <;> simp [ResidualRank425.raw,CrossRows425.x,CrossRows425.y]
  funext k l
  simp [LiftRank425.entry,r,ResidualRank425.blockWord,z]

theorem line_on_lifts (eight : Projection425.NoEight) (form : valid a b p)
    (len : Fintype.card J = 32) (small : ¬ Large a b) :
    LiftRank425.Line a b p Cubic425.encode := by
  intro u v h j c d
  by_cases z : u = 0 ∨ v = 0
  · simp only [degenerate a b p u v z,map_zero,zero_mul]
  let s : ListOf a b := .inr ⟨(u,v),(not_or.mp z).1,(not_or.mp z).2,h⟩
  have e := det (small_dims eight form len small).2
    (in_line form len c) (in_line form len d) s (.inl j)
  simp only [← lift_entry] at e
  exact e

theorem reduction (eight : Projection425.NoEight) (seven : Projection425.NoSmallThirteen)
    (six : Projection425.NoDirectFourteen) (form : valid a b p)
    (len : Fintype.card J = 32) (clean : Minimal425.Clean a b) (small : ¬ Large a b) :
    finrank R (space a b) = 21 ∧ 3 ≤ δ a b p ∧ EqualRows425.NoPair a b := by
  refine ⟨(small_dims eight form len small).1,?_⟩
  rw [← rank_eq]
  exact Cubic425.lower eight seven six form len clean (line_on_lifts eight form len small)

end Small425
end
