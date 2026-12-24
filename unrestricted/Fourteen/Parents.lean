module
public import Fourteen.PairTests
public import Check14.Parents
meta import Check14.Parents
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule
variable {h : Tables}

theorem spanned_iff {b : List Nat} {x : Nat} : spanned b x ↔ combinations b x := by
  simp only [spanned,beq_iff_eq,basis_correct]

theorem reject_parent {x y : Nat} (e : tables 2 = some h) (rep : ThreeBounds h)
    (hx : x < 4096) (hy : y < 4096) (d : Hard [x,y] 10)
    (check : pairTest h x y) : Hard [x,y] 11 := by
  let ls := (List.range 4096).filter (h.third x y)
  have mem (z : Nat) (hz : z < 4096) (g : h.third x y z) : z ∈ ls :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hz,g⟩
  have ban (z) (hz : z < 4096) (bad : h.third x y z = false) :=
    triple_bound e rep hx hy hz d bad
  simp only [pairTest,Bool.or_eq_true_iff] at check
  rcases check with (plane|empty)|exceptional
  · let pq := proposedPlane [x,y] ls
    apply thin_at (p:=pq.1) (q:=pq.2) (m:=10)
    · exact fun le => d ⟨1,by decide,_,(Run.start.gate (form_mem _ _) (form_mem _ _)),le⟩
    · intro z hz out
      apply ban z hz
      exact Bool.eq_false_iff.mpr fun good =>
        out (spanned_iff.mp (List.all_eq_true.mp plane _ (mem _ hz good)))
  · apply no_plane_at (m:=10) _ (h.third x y) ban
    · intro t ht good u hu yes
      have test := (List.all_eq_true.mp (List.all_eq_true.mp empty _
        (mem _ ht good)) _ (mem _ hu yes))
      simpa using test
    · exact fun le => d ⟨0,by decide,_,Run.start,le⟩
  · simp only [Bool.and_eq_true_iff,Bool.or_eq_true_iff,beq_iff_eq,Bool.not_eq_true'] at exceptional
    exact special_at exceptional.1 (ban _ (by decide) exceptional.2)

theorem parents_checked : (tables 2).all allParents = true := by native_decide

/-- All 88 rejected independent pairs cost more than eleven as soon
as the ten-gate tests on their children and on full pairs are sound. -/
theorem parent_bounds (e : tables 2 = some h) (rep : ThreeBounds h)
    (full : RepBounds h (· ≠ 2) 10) : RepBounds h (· = 0) 11 := by
  intro i hi nz
  dsimp only
  intro bad
  have r := parents_checked
  rw [e,Option.all_some] at r
  have c := List.all_eq_true.mp r _ (List.mem_range.mpr hi)

  simp only [beq_iff_eq,nz,↓reduceIte,bad,Bool.and_eq_true_iff,decide_eq_true_eq] at c
  apply reject_parent e rep c.1.1 c.1.2 _ c.2
  apply full i hi nz
  rw [bad]
  decide
end Fourteen.Matrix
