module

public import Minors.Pointwise

-- Run during lake build, even when Audit.lean is not invoked.

/-- info: 'Minors.inner_dimension_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.inner_dimension_two

/-- info: 'Minors.minors_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.minors_iff

/-- info: 'Minors.circuit_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.circuit_matrix

/-- info: 'Minors.circuit_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.circuit_minors

/-- info: 'Minors.bilinear_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.bilinear_minors

/-- info: 'Minors.selected_entries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.selected_entries

/-- info: 'Minors.arbitrary_inner_dimension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.arbitrary_inner_dimension

/-- info: 'Minors.circuit_arbitrary_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.circuit_arbitrary_inner

/-- info: 'Minors.pointwise_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.pointwise_matrix

/-- info: 'Minors.pointwise_minors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.pointwise_minors

/-- info: 'Minors.pointwise_selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.pointwise_selected

/-- info: 'Minors.pointwise_arbitrary_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minors.pointwise_arbitrary_inner
