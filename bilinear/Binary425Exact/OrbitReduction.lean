import Binary425Exact.OrbitData
import Binary425Exact.PairBits

/-!
# Reduction to 861 cubic systems

Move to one of sixteen shapes and choose the least successful multiplier
pair for that shape. All listed stabilizers must send the pair to a pair
of at least its index. This suffices even without proving that different
survivors are inequivalent.
-/

set_option autoImplicit false
noncomputable section
namespace OrbitReduction425
open Binary425 Shapes425 Grid425 Moves425 MoveBits425 Catalog425 Packing425
open PairBits425 OrbitData425
open scoped Classical

def good (k : ℕ) (p : X5 × X5) := Solution (anchored (decode k)) p

theorem route {k : ℕ} (h : k ∈ catalog) :
    ∃ r ∈ roots, ∃ ops, sends k r.1 ops := by
  have e := List.all_eq_true.mp cover k h
  obtain ⟨z,_,a⟩ := List.any_eq_true.mp e
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨_,d⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨r,m,n⟩ := List.any_eq_true.mp d
  exact ⟨r,m,z.2.2,by rwa [beq_iff_eq.mp n]⟩

theorem masks_valid {p : X5 × X5} (h : Independent p.1 p.2) :
    masks p ∈ (pairs 32).filter valid := by
  have e : mask 0 = 0 := by decide +kernel
  apply List.mem_filter.mpr
  refine ⟨mem_pairs (mask_lt _) (mask_lt _),?_⟩
  simp only [valid,masks,Bool.and_eq_true_iff,bne_iff_ne,← e]
  exact ⟨⟨mask_injective.ne h.1,mask_injective.ne h.2.1⟩,mask_injective.ne h.2.2⟩

theorem least {k : ℕ} (h : ∃ p, good k p) :
    ∃ p, good k p ∧ ∀ q, good k q → index (masks p) ≤ index (masks q) := by
  have e : ∃ n, ∃ p, good k p ∧ index (masks p) = n := by
    obtain ⟨p,s⟩ := h
    exact ⟨_,p,s,rfl⟩
  obtain ⟨p,s,n⟩ := Nat.find_spec e
  exact ⟨p,s,fun q g => n.symm ▸ Nat.find_min' e ⟨_,g,rfl⟩⟩

theorem survivor {r : ℕ × List Script} (m : r ∈ roots) (h : ∃ p, good r.1 p) :
    ∃ p, good r.1 p ∧ (r.1,masks p) ∈ candidates := by
  obtain ⟨p,w,l⟩ := least h
  refine ⟨p,w,List.mem_flatMap.mpr ⟨r,m,List.mem_map.mpr ⟨masks p,?_,rfl⟩⟩⟩
  refine List.mem_filter.mpr ⟨masks_valid w.1,List.all_eq_true.mpr fun ops n => ?_⟩
  have e := List.all_eq_true.mp (List.all_eq_true.mp stab r m) ops n
  exact decide_eq_true (by rw [← masks_run]; exact l _ (transport w e))

def Excluded : Prop :=
  ∀ z ∈ candidates, ¬ success (decode z.1) (read z.2.1) (read z.2.2)

theorem exclude_catalog (exclude : Excluded) : Coverage425.Excluded := by
  intro k h c d nc nd ne e
  obtain ⟨r,m,ops,a⟩ := route h
  have s : good k (c,d) := ⟨⟨nc,nd,ne⟩,works_iff.mpr e⟩
  obtain ⟨p,w,t⟩ := survivor m ⟨_,transport s a⟩
  apply exclude _ t
  simp only [masks,read_mask]
  exact works_iff.mp w.2

theorem necessary (eq : Binary425Exact.rank F = 33) : Excluded :=
  fun _ _ => FiniteReduction425.no_success eq _ _ _

theorem rank_eq_33_iff (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen) :
    Binary425Exact.rank F = 33 ↔ Excluded :=
  ⟨necessary,fun exclude => (Coverage425.rank_eq_33_iff eight seven six).mpr (exclude_catalog exclude)⟩

theorem exact_ranks (eight : Projection425.NoEight)
    (seven : Projection425.NoSmallThirteen) (six : Projection425.NoDirectFourteen)
    (scaled : Excluded) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  Coverage425.exact_ranks eight seven six (exclude_catalog scaled)

end OrbitReduction425
end
