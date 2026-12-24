import Fourteen

/- Restate the theorem using all twelve coordinates and mathlib's
matrix product. This also checks the correspondence with the compact
notation used for the 14-gate construction. -/
open Fourteen in
example (n : Nat) :
    let left := fun p : Fin 3 × Fin 2 => fun z : Fourteen.Matrix.Input => z.1 p.1 p.2
    let right := fun p : Fin 2 × Fin 3 => fun z : Fourteen.Matrix.Input => z.2 p.1 p.2
    let free := Submodule.span (ZMod 2) (insert 1 (Set.range left ∪ Set.range right))
    (∃ d ≤ n, ∃ S, Run free d S ∧ ∀ i j : Fin 3,
      (fun z : Fourteen.Matrix.Input => (Matrix.of z.1 * Matrix.of z.2) i j) ∈ S) ↔ 14 ≤ n := by
  intro left right free
  have e : Set.range left ∪ Set.range right =
      Set.range Fourteen.Matrix.x ∪ Set.range Fourteen.Matrix.y := by
    ext f
    constructor
    · rintro (⟨⟨i,k⟩,rfl⟩|⟨⟨k,j⟩,rfl⟩) <;> fin_cases k
      · exact Or.inl ⟨.inl i,rfl⟩
      · exact Or.inr ⟨.inl i,rfl⟩
      · exact Or.inr ⟨.inr j,rfl⟩
      · exact Or.inl ⟨.inr j,rfl⟩
    · rintro (⟨i|j,rfl⟩|⟨i|j,rfl⟩)
      · exact Or.inl ⟨(i,0),rfl⟩
      · exact Or.inr ⟨(1,j),rfl⟩
      · exact Or.inl ⟨(i,1),rfl⟩
      · exact Or.inr ⟨(0,j),rfl⟩
  rw [← Fourteen.Matrix.optimal, show free = Fourteen.Matrix.inputs by unfold free; rw [e]; rfl]
  simp only [Fourteen.Matrix.achievable, Can, Fourteen.Matrix.outputs, Submodule.span_le,
    Set.range_subset_iff, Prod.forall, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
  rfl

/-- info: 'Fourteen.Matrix.upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.upper

/-- info: 'Fourteen.Matrix.first_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.first_three

/-- info: 'Fourteen.Matrix.candidates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.candidates

/-- info: 'Fourteen.Matrix.bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.bounds

/-- info: 'Fourteen.Matrix.InBlock.witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.InBlock.witness

/-- info: 'Fourteen.Matrix.Param.reject' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Param.reject

/-- info: 'Fourteen.oneExtra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.oneExtra

/-- info: 'Fourteen.four_equality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.four_equality

/-- info: 'Fourteen.quadratic_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.quadratic_obstruction

/-- info: 'Fourteen.Run.eliminate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Run.eliminate

/-- info: 'Fourteen.Matrix.ten' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.ten

/-- info: 'Fourteen.Matrix.seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.seven

/-- info: 'Fourteen.Matrix.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.lower

/-- info: 'Fourteen.Matrix.Possible.ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Possible.ordinary

/-- info: 'Fourteen.Matrix.Possible.block' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Possible.block

/-- info: 'Fourteen.Search.checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Search.checked

/-- info: 'Fourteen.Search.exhaustive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Search.exhaustive

/-- info: 'Fourteen.Search.no_repeat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Search.no_repeat

/-- info: 'Fourteen.Search.basis_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Search.basis_correct

/-- info: 'Fourteen.Search.points_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Search.points_span

/-- info: 'Fourteen.Matrix.encoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.encoding

/-- info: 'Fourteen.Matrix.encoding_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.encoding_on

/-- info: 'Fourteen.Matrix.third_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.third_plane

/-- info: 'Fourteen.Matrix.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.normalized

/-- info: 'Fourteen.Matrix.exclude_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.check_pure._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.exclude_start

/-- info: 'Fourteen.Matrix.exact_of_tables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.check_pure._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.exact_of_tables

/-- info: 'Fourteen.Matrix.covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.routes_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.covers

/-- info: 'Fourteen.Matrix.exact_of_prices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.routes_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.check_pure._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.exact_of_prices

/-- info: 'Fourteen.Matrix.hard_of_param' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.hard_of_param

/-- info: 'Fourteen.Matrix.exact_of_cuts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.routes_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.check_pure._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.exact_of_cuts

/-- info: 'Fourteen.thin_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.thin_plane

/-- info: 'Fourteen.Matrix.pair_follow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.pair_follow

/-- info: 'Fourteen.Matrix.one_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.one_cut

/-- info: 'Fourteen.Matrix.three_follow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.verify_paths._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.half_action._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.three_follow

/-- info: 'Fourteen.Matrix.parent_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.parents_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.verify_paths._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.half_action._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.parent_bounds

/-- info: 'Fourteen.Matrix.same_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.same_cut

/-- info: 'Fourteen.Matrix.special_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.special_product

/-- info: 'Fourteen.Matrix.sparse_parent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.sparse_parent

/-- info: 'Fourteen.Matrix.leaf_results' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.leaf_checks._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.leaf_results

/-- info: 'Fourteen.Matrix.AllHard.bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.routes_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.leaf_checks._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.parents_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.verify_paths._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.half_action._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.AllHard.bounds

/-- info: 'Fourteen.Matrix.affine_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.affine_input

/-- info: 'Fourteen.Matrix.Represents.rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Represents.rank

/-- info: 'Fourteen.Matrix.rank_ordinary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.rank_ordinary

/-- info: 'Fourteen.Matrix.rank_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.rank_signed

/-- info: 'Fourteen.Matrix.frequency_of_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.frequency_of_pairs

/-- info: 'Fourteen.Matrix.chart_pull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.chart_pull

/-- info: 'Fourteen.Matrix.Independent.budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Independent.budget

/-- info: 'Fourteen.Matrix.Verified.indep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Verified.indep

/-- info: 'Fourteen.Search.group_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Fourteen.Search.group_bound

/-- info: 'Fourteen.Matrix.Verified.bad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.Verified.bad

/-- info: 'Fourteen.Matrix.check_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.check_sound

/-- info: 'Fourteen.Matrix.certify_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.certify_sound

/-- info: 'Fourteen.Search.certified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.certified._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Search.certified

/-- info: 'Fourteen.Matrix.all_hard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.certified._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.all_hard

/-- info: 'Fourteen.Matrix.optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.certified._native.native_decide.ax_1_1✝,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.routes_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.leaf_checks._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.check_pure._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.parents_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.verify_paths._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.half_action._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.optimal

/-- info: 'Fourteen.Matrix.no_thirteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Fourteen.Search.certified._native.native_decide.ax_1_1✝,
 Fourteen.Search.masked._native.native_decide.ax_1_1✝,
 Fourteen.Search.report_correct._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.routes_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.retained2._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.coeffs._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.leaf_checks._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.pivot_ok._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.plans._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.check_pure._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.parents_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.hit_checked._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.verify_paths._native.native_decide.ax_1_1✝,
 Fourteen.Matrix.half_action._native.native_decide.ax_1_1✝] -/
#guard_msgs in
#print axioms Fourteen.Matrix.no_thirteen
