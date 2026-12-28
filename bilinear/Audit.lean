import BinaryMM
import Binary424
import Binary425

-- Fail on any change to the trusted axioms of the public results.

#check Audit43.Binary.matrix_multiplication
/-- info: 'Audit43.Binary.matrix_multiplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Audit43.Binary.matrix_multiplication

#check BinaryMM.coefficient_bound
/-- info: 'BinaryMM.coefficient_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BinaryMM.coefficient_bound

#check Binary424.matrix_multiplication
/-- info: 'Binary424.matrix_multiplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Binary424.matrix_multiplication

#check Binary425.matrix_multiplication
/-- info: 'Binary425.matrix_multiplication' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Binary425.matrix_multiplication
