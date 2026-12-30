import Binary425Exact.Functional
import Binary425Exact.Separators

/-!
# Only 25 cubic systems require a defect-space test

The first span test rejects 836 systems by linear equations. A missing
certificate, or a zero coefficient mask, simply leaves a case to check.
-/

set_option autoImplicit false
noncomputable section
namespace SeparatorReduction425
open Binary425 Shapes425 Packing425 PairBits425 OrbitData425 Truth425 Separators425

def Solves (z : Case) := success (decode z.1) (read z.2.1) (read z.2.2)

theorem keep_success {z : Case} (s : Solves z) {cases : List Case}
    (m : z ∈ cases) (qs : List ℕ) : z ∈ sieve cases qs := by
  induction cases generalizing qs with
  | nil => simp at m
  | cons a l ih =>
    cases qs with
    | nil => exact m
    | cons q qs =>
      rw [sieve]
      split
      next h =>
        rcases List.mem_cons.mp m with rfl|e
        · exact (Functional425.excludes_sound h s).elim
        · exact ih e qs
      next =>
        exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun h => ih h qs)

theorem survives {z : Case} (m : z ∈ candidates) (s : Solves z) : z ∈ Separators425.residual := by
  obtain ⟨r,h,k⟩ := List.mem_flatMap.mp m
  obtain ⟨i,lt,e⟩ := List.mem_iff_getElem.mp h
  let j : Fin 16 := ⟨i,by rwa [shape_count] at lt⟩
  have eq : root j = r := e
  have row : z ∈ block (root j) := by rw [eq]; exact k
  obtain ⟨qs,w⟩ := verified j
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,w ▸ keep_success s row qs⟩

def Excluded : Prop := ∀ z ∈ Separators425.residual, ¬ Solves z

theorem exclude_orbits (h : Excluded) : OrbitReduction425.Excluded :=
  fun _ m s => h _ (survives m s) s

theorem necessary (eq : Binary425Exact.rank F = 33) : Excluded :=
  fun _ _ => FiniteReduction425.no_success eq _ _ _

theorem rank_eq_33_iff (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Excluded :=
  ⟨necessary,fun h => (OrbitReduction425.rank_eq_33_iff eight seven six).mpr (exclude_orbits h)⟩

theorem exact_ranks (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (scaled : Excluded) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  OrbitReduction425.exact_ranks eight seven six (exclude_orbits scaled)

end SeparatorReduction425
end
