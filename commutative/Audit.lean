import Minors

#print Minors.SchemeFrom
#print Minors.HasScheme
#print Minors.Lin
#print Minors.matrixOutputs
#print Minors.graphOutputs
#check Minors.inner_dimension_two
#check Minors.minors_iff
#print axioms Minors.inner_dimension_two
#print axioms Minors.minors_iff
#print Minors.Registers
#print Minors.HasCircuit
#check Minors.circuit_matrix
#check Minors.circuit_minors
#print axioms Minors.circuit_matrix
#print axioms Minors.circuit_minors
#check Minors.bilinear_minors
#check Minors.selected_entries
#print axioms Minors.bilinear_minors
#print axioms Minors.selected_entries

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ) :
    Minors.HasScheme (Minors.matrixOutputs (Fin 3) (Fin 4) K) p ↔ 18 ≤ p :=
  Minors.inner_dimension_two K 3 4 p (by decide) (by decide)

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ) :
    Minors.HasCircuit (Minors.matrixOutputs (Fin 3) (Fin 3) K) p ↔ 14 ≤ p :=
  Minors.circuit_matrix K 3 3 p (by decide) (by decide)

#print Minors.entries
#check Minors.arbitrary_inner_dimension
#check Minors.circuit_arbitrary_inner
#print axioms Minors.arbitrary_inner_dimension
#print axioms Minors.circuit_arbitrary_inner

-- Check every lower bound in the article's table over nontrivial commutative rings.

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 3) (Fin 3) 2 K) p) : 14 ≤ p :=
  Minors.arbitrary_inner_dimension K 3 2 3 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 3) (Fin 4) 2 K) p) : 18 ≤ p :=
  Minors.arbitrary_inner_dimension K 3 2 4 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 3) (Fin 5) 2 K) p) : 22 ≤ p :=
  Minors.arbitrary_inner_dimension K 3 2 5 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 4) (Fin 4) 2 K) p) : 23 ≤ p :=
  Minors.arbitrary_inner_dimension K 4 2 4 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 4) (Fin 5) 2 K) p) : 28 ≤ p :=
  Minors.arbitrary_inner_dimension K 4 2 5 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 5) (Fin 5) 2 K) p) : 34 ≤ p :=
  Minors.arbitrary_inner_dimension K 5 2 5 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 4) (Fin 4) 3 K) p) : 27 ≤ p :=
  Minors.arbitrary_inner_dimension K 4 3 4 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 4) (Fin 5) 3 K) p) : 33 ≤ p :=
  Minors.arbitrary_inner_dimension K 4 3 5 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 5) (Fin 5) 3 K) p) : 39 ≤ p :=
  Minors.arbitrary_inner_dimension K 5 3 5 p (by decide) (by decide) (by decide) h

example (K : Type) [CommRing K] [Nontrivial K] (p : ℕ)
    (h : Minors.HasScheme (Minors.entries (Fin 5) (Fin 5) 4 K) p) : 44 ≤ p :=
  Minors.arbitrary_inner_dimension K 5 4 5 p (by decide) (by decide) (by decide) h

-- A concrete specialization over the integers.
example (p : ℕ) :
    Minors.HasCircuit (Minors.matrixOutputs (Fin 3) (Fin 3) ℤ) p ↔ 14 ≤ p :=
  Minors.circuit_matrix ℤ 3 3 p (by decide) (by decide)

#print Minors.HasPointwise
#check Minors.pointwise_matrix
#print axioms Minors.pointwise_matrix
#check Minors.pointwise_minors
#print axioms Minors.pointwise_minors
#check Minors.pointwise_selected
#print axioms Minors.pointwise_selected
#check Minors.pointwise_arbitrary_inner
#print axioms Minors.pointwise_arbitrary_inner

-- Boolean inputs, one layer of AND gates and free affine operations.
example (p : ℕ) :
    Minors.HasPointwise (Minors.matrixOutputs (Fin 3) (Fin 3) (ZMod 2)) p ↔ 14 ≤ p :=
  Minors.pointwise_matrix (ZMod 2) 3 3 p (by decide) (by decide)

example (p : ℕ) :
    Minors.HasPointwise (Minors.matrixOutputs (Fin 3) (Fin 4) (ZMod 2)) p ↔ 18 ≤ p :=
  Minors.pointwise_matrix (ZMod 2) 3 4 p (by decide) (by decide)

example (p : ℕ)
    (h : Minors.HasPointwise (Minors.entries (Fin 4) (Fin 4) 3 (ZMod 2)) p) : 27 ≤ p :=
  Minors.pointwise_arbitrary_inner (ZMod 2) 4 3 4 p (by decide) (by decide) (by decide) h
