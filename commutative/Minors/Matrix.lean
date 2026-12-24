module

public import Minors.Components

@[expose] public section

namespace Minors
open Module MvPolynomial
noncomputable section

variable (I J : Type)

/-- A pattern of requested output entries, each requested once. -/
def pattern {E : Type} (pos : E ↪ I × J) : Graph (I ⊕ J) E where
  src e := .inl (pos e).1
  dst e := .inr (pos e).2
  unique _ _ h k := pos.injective (Prod.ext (Sum.inl.inj h) (Sum.inr.inj k))
  oriented _ _ h := by cases h

abbrev bipartite := pattern I J (Function.Embedding.refl (I × J))

def bipRoots [Nonempty I] [Nonempty J] : Roots (bipartite I J) where
  root _ := .inl (Classical.arbitrary I)
  edge _ := rfl
  idem _ := rfl
  propagate P hp := by
    rintro (i|j) hi
    · let j := Classical.arbitrary J
      exact (hp (Classical.arbitrary I,j)).mpr ((hp (i,j)).mp hi)
    · exact (hp (Classical.arbitrary I,j)).mpr hi

lemma one_root [Nonempty I] [Nonempty J] [Fintype I] [Fintype J] :
    Nat.card (Node (bipRoots I J)) = 1 := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_eq_one_iff]
  exact ⟨⟨.inl (Classical.arbitrary I),rfl⟩,fun i => Subtype.ext i.property.symm⟩

abbrev Inputs := (I × Fin 2) ⊕ (Fin 2 × J)

variable (K : Type) [CommRing K]

/-- Entry (i,j) of a generic I by 2 matrix times a generic 2 by J matrix. -/
def matrixOutputs (e : I × J) : MvPolynomial (Inputs I J) K :=
  X (.inl (e.1,0)) * X (.inr (0,e.2)) + X (.inl (e.1,1)) * X (.inr (1,e.2))

def matrixInput (F : Type) [Field F] :
    Inputs I J → Dual F (((I ⊕ J) → F) × ((I ⊕ J) → F)) :=
  Sum.elim
    (fun a => if a.2 = 0 then xCoord F _ (.inl a.1) else yCoord F _ (.inl a.1))
    (fun b => if b.1 = 0 then yCoord F _ (.inr b.2) else -xCoord F _ (.inr b.2))

theorem selected_iff [Nontrivial K] {E : Type} [Fintype E] [Fintype I] [Fintype J]
    (pos : E ↪ I × J) (R : Roots (pattern I J pos)) (p : ℕ) :
    HasScheme (matrixOutputs I J K ∘ pos) p ↔
      Fintype.card E + (Fintype.card (I ⊕ J) - Nat.card (Node R)) ≤ p := by
  constructor
  · obtain ⟨F,_,_,⟨_⟩⟩ := infinite_field K
    apply lower R (matrixInput I J F)
    intro e x y
    simp [Function.comp,matrixInput,matrixOutputs,xCoord,yCoord,minor,pattern]
    ring
  · let x : I ⊕ J → MvPolynomial (Inputs I J) K :=
      Sum.elim (fun i => X (.inl (i,0))) (fun j => -X (.inr (1,j)))
    let y : I ⊕ J → MvPolynomial (Inputs I J) K :=
      Sum.elim (fun i => X (.inl (i,1))) (fun j => X (.inr (0,j)))
    refine upper R x y ?_ ?_ ?_
    · rintro (i|j)
      · exact X_mem _
      · exact (Lin _ _).neg_mem (X_mem _)
    · rintro (i|j) <;> exact X_mem _
    · intro e
      simp [Function.comp,x,y,pattern,matrixOutputs]
      ring

theorem selected_entries [Nontrivial K] {E : Type} [Fintype E] [Fintype I] [Fintype J]
    (pos : E ↪ I × J) (p : ℕ) :
    HasScheme (matrixOutputs I J K ∘ pos) p ↔
      Fintype.card E + (Fintype.card I + Fintype.card J -
        Nat.card (Component (pattern I J pos))) ≤ p := by
  rw [← Nat.card_congr (rootEquiv _),← Fintype.card_sum]
  exact selected_iff I J K pos (roots _) p

/-- Exact multiplicative complexity of rectangular matrix multiplication
with inner dimension two, over any nontrivial commutative ring, allowing mixed linear factors. -/
theorem matrix_iff [Nontrivial K] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J] (p : ℕ) :
    HasScheme (matrixOutputs I J K) p ↔
      Fintype.card I * Fintype.card J + Fintype.card I + Fintype.card J - 1 ≤ p := by
  have size : Fintype.card (I × J) +
      (Fintype.card (I ⊕ J) - Nat.card (Node (bipRoots I J))) =
      Fintype.card I * Fintype.card J + Fintype.card I + Fintype.card J - 1 := by
    rw [Fintype.card_prod,Fintype.card_sum,one_root]
    have := Fintype.card_pos (α:=I)
    omega
  rw [← size]
  exact selected_iff I J K (Function.Embedding.refl (I × J)) (bipRoots I J) p

theorem inner_dimension_two [Nontrivial K] (m n p : ℕ) (hm : 0 < m) (hn : 0 < n) :
    HasScheme (matrixOutputs (Fin m) (Fin n) K) p ↔ m * n + m + n - 1 ≤ p := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  simpa using matrix_iff (Fin m) (Fin n) K p
