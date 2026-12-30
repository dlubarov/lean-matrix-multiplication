import Binary425Exact.Substitution

/-!
# Certificates for equivalence of cubic systems

The same operations can be used between two different shapes and
in the stabilizer of one shape. Each operation preserves independence
of the multiplier pair and transports every successful list of products.
-/

set_option autoImplicit false
namespace Moves425
open Binary425 Grid425 Shapes425 ShapeOrbit425 Substitution425
open OuterBases425 Shears425 Matrix

inductive Op where
  | rev
  | shift
  | row (src dst : Fin 4)
  | col (src dst : Fin 5)

abbrev Script := List Op

noncomputable section

def move (A : Grid) : Op → Grid
  | .rev => fun i j => rev (A i j)
  | .shift => fun i j => shift (A i j)
  | .row i j => fun r s => if i ≠ j ∧ r = j then A r s + A i s else A r s
  | .col i j => fun r s => if i ≠ j ∧ s = j then A r s + A r i else A r s

def plusAt (c : X5) (i j : Fin 5) : X5 :=
  fun k => if i ≠ j ∧ k = j then c k + c i else c k

def movePair (p : X5 × X5) : Op → X5 × X5
  | .rev => (p.2,p.1)
  | .shift => (p.1+p.2,p.2)
  | .row _ _ => p
  | .col i j => (plusAt p.1 i j,plusAt p.2 i j)

def Solution (A : Grid) (p : X5 × X5) := Independent p.1 p.2 ∧ Works A p.1 p.2

variable {A : Grid} {p : X5 × X5}

theorem row_matrix (A : Grid) (i j : Fin 4) (n : i ≠ j) :
    MovePencils425.transform (trans j i (Ne.symm n)) (Shears425.id 5) (matrix A) =
      matrix (move A (.row i j)) := by
  funext r s
  rw [add_row]
  by_cases h : r = j <;> simp [move,matrix,n,h,value_add]

theorem col_matrix (A : Grid) (i j : Fin 5) (n : i ≠ j) :
    MovePencils425.transform (Shears425.id 4) (trans i j n) (matrix A) =
      matrix (move A (.col i j)) := by
  funext r s
  rw [add_col_only]
  by_cases h : s = j <;> simp [move,matrix,n,h,value_add]

theorem vector (c : X5) (i j : Fin 5) (n : i ≠ j) :
    c ᵥ* (trans i j n).fwd = plusAt c i j := by
  change c ᵥ* (1 + Matrix.single i j 1) = _
  rw [vecMul_add,vecMul_one]
  funext k
  by_cases h : k = j <;>
    simp [vecMul,dotProduct,Matrix.single_apply,plusAt,n,h,Ne.symm]

theorem step (s : Solution A p) (a : Op) : Solution (move A a) (movePair p a) := by
  rcases s with ⟨n,w⟩
  cases a with
  | rev => exact ⟨⟨n.2.1,n.1,Ne.symm n.2.2⟩,works_rev w⟩
  | shift => exact ⟨indep_shift n,works_shift w⟩
  | row i j =>
    by_cases h : i = j
    · have e : move A (.row i j) = A := by funext r s; simp [move,h]
      rw [e]
      exact ⟨n,w⟩
    have a := w.change _ _ (row_matrix A i j h)
    simp only [Shears425.id,vecMul_one] at a
    exact ⟨n,a⟩
  | col i j =>
    by_cases h : i = j
    · have e : move A (.col i j) = A := by funext r s; simp [move,h]
      have f (a) : plusAt a i j = a := by funext r; simp [plusAt,h]
      rw [e,movePair,f,f]
      exact ⟨n,w⟩
    have a := w.change _ _ (col_matrix A i j h)
    have b := n.change (trans i j h)
    simp only [vector] at a b
    exact ⟨b,a⟩

theorem run (s : Solution A p) (ops : Script) :
    Solution (ops.foldl move A) (ops.foldl movePair p) := by
  induction ops generalizing A p with
  | nil => exact s
  | cons op ops ih => exact ih (step s op)

end
end Moves425
