module
public import Fourteen.Parents
public import Check14.Leaves
meta import Check14.Leaves
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule

theorem same_cut {b : List Nat} {t v m : Nat} (d : Hard (b ++ [v]) m)
    (e : combinations b (t ^^^ v)) : Hard (b ++ [t]) m := by
  have z : formAt b (t ^^^ v) ∈ (⊥ : Reg Input) := by
    apply combination_mem _ e
    intro i hi
    rw [formAt,vanishes hi]; exact zero_mem _
  rw [Submodule.mem_bot,form_add] at z
  apply d.pull identity_move
  intro w hw i hi
  have u (j) (hj : j ∈ b) := hw j (List.mem_append_left _ hj)
  have a := congrFun z w
  change mask t (zeroCut b w) + mask v (zeroCut b w) = 0 at a
  rw [zeroCut_eq u,hw v (by simp),add_zero] at a
  rcases List.mem_append.mp hi with k|k
  · exact u i k
  · rw [List.mem_singleton.mp k]; exact a

theorem sparse_parent {b : List Nat} {s : Slice} (ok : extraOK b s)
    (d : ∀ y ∈ fourths s, Hard (b ++ [y]) 9) : Hard b 10 := by
  obtain ⟨ne,go⟩ := Bool.and_eq_true_iff.mp ok
  let pq := choices b s
  apply thin_at (p:=pq.1) (q:=pq.2) (m:=9)
  · obtain ⟨y,hy⟩ : ∃ y, y ∈ fourths s := by
      cases e : fourths s with
      | nil => simp [e] at ne
      | cons a l => exact ⟨a,by simp⟩
    exact many_at (d y hy) (by decide) _ _
  · intro z hz out
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp go z (List.mem_range.mpr hz)) with e|e
    · exact (out (spanned_iff.mp e)).elim
    obtain ⟨y,hy,v⟩ := List.any_eq_true.mp e
    exact same_cut (d y hy) (spanned_iff.mp v)

variable {h : Tables}
def AllHard (h : Tables) : Prop := ∀ j ∈ jobs h, Hard j.1 j.2

theorem AllHard.full (d : AllHard h) : RepBounds h (· ≠ 2) 10 := by
  intro i hi nz
  dsimp only
  intro ne
  refine d ([(h.two.reps[i]!)[0]!,(h.two.reps[i]!)[1]!],10) (List.mem_append_left _ ?_)
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,by simp [pairJobs,nz,ne]⟩

set_option maxHeartbeats 2000000 in
theorem leaf_checks : (tables 2).all (fun h => parents3 h && leavesOK h) = true := by
  native_decide

theorem AllHard.three (d : AllHard h) (e : tables 2 = some h) : ThreeBounds h := by
  intro i hi nz bad
  let b := equations h.three.reps[i]!
  let s := slice b.toArray
  have go (j) (hj : j ∈ tripleJobs h i) : Hard j.1 j.2 :=
    d j (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hj⟩))
  change Hard b 10
  by_cases small : s.forms.size = 256
  · have r := leaf_checks
    rw [e,Option.all_some] at r
    have c := List.all_eq_true.mp (Bool.and_eq_true_iff.mp r).1 _ (List.mem_range.mpr hi)
    have ok : extraOK b s := by
      simpa [b,s,bad,nz,show (slice (equations h.three.reps[i]!).toArray).forms.size = 256 from small] using c
    apply sparse_parent ok
    intro y hy
    apply go (b ++ [y],9)
    simp only [tripleJobs,beq_iff_eq,nz,bad,Bool.or_eq_true, Bool.false_eq_true,or_self,
      ↓reduceIte]
    change _ ∈ (if s.forms.size = 256 then _ else _)
    rw [ite_eq_left small]
    exact List.mem_map.mpr ⟨_,hy,rfl⟩
  · apply go (b,10)
    have no : (slice (equations h.three.reps[i]!).toArray).forms.size ≠ 256 := small
    simp [tripleJobs,b,nz,bad,no]

theorem leaf_results (e : tables 2 = some h) :
    (jobs h).length = 11028 ∧ ∀ j ∈ jobs h, leafTest j = true := by
  have r := leaf_checks
  rw [e,Option.all_some] at r
  simpa only [leavesOK,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true]
    using (Bool.and_eq_true_iff.mp r).2
end Fourteen.Matrix
