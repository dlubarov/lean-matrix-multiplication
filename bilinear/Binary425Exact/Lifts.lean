import Binary425Exact.CubicWords

/-!
# Passing from a length-32 basis to all nonzero lifts

Adjoin every nonzero product in the binary span, assigning zero output
to the new positions. The first product is the graph of the extension
map on the original first product, so it still has dimension twelve.
The original kernel identity need not hold on the enlarged list.
-/

noncomputable section
namespace Lifts425
open Binary425 BinaryGrowth425 Module Wedge425 ResidualWords425 FirstProduct425
open CubicWords425 Directions425
open scoped Classical

variable {J : Type} [Fintype J]

def Represents (a : J → Left) (b : J → Right) (w : J → F) (u : Left) (v : Right) : Prop :=
  ∀ X Y, u X * v Y = ∑ j, w j * (a j X * b j Y)

def Available (a : J → Left) (b : J → Right) (u : Left) (v : Right) : Prop :=
  ∃ w, Represents a b w u v

def Extra (a : J → Left) (b : J → Right) :=
  {z : Left × Right // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ Available a b z.1 z.2}

instance (a : J → Left) (b : J → Right) : Fintype (Extra a b) := by
  have : Finite Left := Finite.of_injective (fun u : Left => ⇑u) DFunLike.coe_injective
  have : Finite Right := Finite.of_injective (fun v : Right => ⇑v) DFunLike.coe_injective
  unfold Extra
  exact Fintype.ofFinite _

abbrev ListOf (a : J → Left) (b : J → Right) := J ⊕ Extra a b

def left (a : J → Left) (b : J → Right) : ListOf a b → Left :=
  Sum.elim a (fun z => z.val.1)

def right (a : J → Left) (b : J → Right) : ListOf a b → Right :=
  Sum.elim b (fun z => z.val.2)

def out (a : J → Left) (b : J → Right) (p : J → Out) : ListOf a b → Out :=
  Sum.elim p (fun _ => 0)

variable {a : J → Left} {b : J → Right} {p : J → Out}

theorem valid_lifts (form : valid a b p) :
    valid (left a b) (right a b) (out a b p) := by
  intro X Y
  rw [form X Y,Fintype.sum_sum_type]
  simp [left,right,out]

def extend (a : J → Left) (b : J → Right) : (J → R) →ₗ[R] (ListOf a b → R) where
  toFun w := Sum.elim w fun z => ∑ i, algebraMap F R (z.property.2.2.choose i) * w i
  map_add' w v := by
    ext s
    cases s <;> simp [mul_add,Finset.sum_add_distrib]
  map_smul' c w := by
    ext s
    cases s <;> simp [Finset.mul_sum,mul_left_comm]

theorem injective (a : J → Left) (b : J → Right) : Function.Injective (extend a b) :=
  fun _ _ e => funext fun j => congrFun e (.inl j)

theorem raw (a : J → Left) (b : J → Right) (k l : Fin 2) (i : Fin 4) (j : Fin 5) :
    extend a b (bitWord (A a k i) * bitWord (B b l j)) =
    bitWord (A (left a b) k i) * bitWord (B (right a b) l j) := by
  funext s
  cases s with
  | inl s => rfl
  | inr z =>
    have e := congrArg (algebraMap F R) (z.property.2.2.choose_spec
      (Matrix.single i k 1) (Matrix.single l j 1))
    rw [map_sum] at e
    simp only [map_mul] at e
    exact e.symm

theorem mixed (a : J → Left) (b : J → Right) (i j) :
    extend a b (leftWord a i * rightWord b j) =
    leftWord (left a b) i * rightWord (right a b) j := by
  have eq₁ {S : Type} (u : S → Left) : leftWord u i =
      bitWord (A u 0 i) + t • bitWord (A u 1 i) := rfl
  have eq₂ {S : Type} (v : S → Right) : rightWord v j =
      bitWord (B v 1 j) + t • bitWord (B v 0 j) := rfl
  simp only [eq₁,eq₂,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,map_add,map_smul,raw]

theorem graph (a : J → Left) (b : J → Right) :
    (products (leftWord a) (rightWord b)).map (extend a b) =
      products (leftWord (left a b)) (rightWord (right a b)) := by
  rw [products,Submodule.map_span,← Set.range_comp,Function.comp_def]
  simp only [mixed,products]

theorem first (form : valid a b p) (len : Fintype.card J = 32) :
    finrank R (products (leftWord (left a b)) (rightWord (right a b))) = 12 := by
  rw [← graph,← (Submodule.equivMapOfInjective _ (injective a b) _).finrank_eq]
  exact (kernel form len).2

theorem blocks (form : valid a b p) (len : Fintype.card J = 32)
    (i : Fin 4) (j : Fin 5) (k l : Fin 2) (ne : k ≠ l) :
    bitWord (A (left a b) k i) * bitWord (B (right a b) l j) ∈
      products (leftWord (left a b)) (rightWord (right a b)) := by
  rw [← graph,← raw]
  exact Submodule.mem_map_of_mem (matched form len i j k l ne)

theorem active_lifts (form : valid a b p) (len : Fintype.card J = 32)
    (s : ListOf a b) : ∃ i, leftWord (left a b) i s ≠ 0 := by
  have nz : ∃ i, A (left a b) 0 i s ≠ 0 ∨ A (left a b) 1 i s ≠ 0 := by
    cases s with
    | inl j => exact active form len j
    | inr z =>
      by_contra! h
      apply z.property.1
      apply LinearMap.ext
      apply Projection425.linear_zero
      intro i k
      fin_cases k
      · exact (h i).1
      · exact (h i).2
  obtain ⟨i,h⟩ := nz
  exact ⟨i,two_bits (fun e => t_valid (by simp [e])) (fun e => t_valid (by simp [e,double])) h⟩

def Large (a : J → Left) (b : J → Right) :=
  Scaled (leftWord (left a b)) (words ⊥ (rightWord (right a b)))

theorem growth_lifts (form : valid a b p) (len : Fintype.card J = 32) :
    let T := space (left a b) (right a b)
    20 + finrank R (line (left a b) (right a b) (out a b p)) = finrank R T ∧
    finrank R T ≤ 22 ∧ (finrank R T = 22 → Large a b) := by
  let : Infinite R := Infinite.of_injective _ (RatFunc.algebraMap_injective F)
  have r := WordGrowth425.bounds (active_lifts form len) (paid (valid_lifts form))
    (first form len)
  have e : (normalized (out a b p)).ker = (output (out a b p)).ker := by
    ext v
    change β⁻¹ • output (out a b p) v = 0 ↔ output (out a b p) v = 0
    exact smul_eq_zero_iff_right (inv_ne_zero (show β ≠ 0 from t_valid))
  rw [e] at r
  exact r

theorem in_line (form : valid a b p) (len : Fintype.card J = 32) (c : Index) :
    col (left a b) (right a b) (out a b p) c ∈ line (left a b) (right a b) (out a b p) :=
  residual_mem (valid_lifts form) (wedge_of (blocks form len) _ _ _ _)

end Lifts425
end
