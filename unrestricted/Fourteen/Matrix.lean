module

public import Fourteen.Model
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Fourteen.Matrix
open Submodule
abbrev Input := (Fin 3 → Fin 2 → F) × (Fin 2 → Fin 3 → F)
abbrev Vertex := Fin 3 ⊕ Fin 3
abbrev Edge := Fin 3 × Fin 3
def x : Vertex → Wire Input
  | .inl i => fun z => z.1 i 0
  | .inr j => fun z => z.2 1 j
def y : Vertex → Wire Input
  | .inl i => fun z => z.1 i 1
  | .inr j => fun z => z.2 0 j

def entry (e : Edge) : Wire Input := fun z =>
  z.1 e.1 0 * z.2 0 e.2 + z.1 e.1 1 * z.2 1 e.2

def inputs : Reg Input := span F (insert 1 (Set.range x ∪ Set.range y))
def outputs : Reg Input := span F (Set.range entry)
def achievable (n : ℕ) : Prop := Can inputs n outputs

theorem x_mem (v : Vertex) : x v ∈ inputs :=
  subset_span (Or.inr (Or.inl ⟨v,rfl⟩))
theorem y_mem (v : Vertex) : y v ∈ inputs :=
  subset_span (Or.inr (Or.inr ⟨v,rfl⟩))

def root : Vertex := .inl 0
abbrev Shared := {v : Vertex // v ≠ root}
abbrev Gates := Shared ⊕ Edge
def left : Gates → Wire Input
  | .inl v => x v
  | .inr e => x (.inl e.1) + x (.inr e.2)
def right : Gates → Wire Input
  | .inl v => y v + y root
  | .inr e => y (.inl e.1) + y (.inr e.2) + y root

theorem identity :
    ∀ a b c d h : F, a*d+b*c = (a+c)*(b+d+h)+a*(b+h)+c*(d+h) := by decide

theorem upper : achievable 14 := by
  have card : Fintype.card Gates = 14 := by
    rw [Fintype.card_sum,Fintype.card_prod]
    decide
  unfold achievable
  rw [← card]
  apply layer left right
  · rintro (v|e)
    · exact x_mem _
    · exact inputs.add_mem (x_mem _) (x_mem _)
  · rintro (v|e)
    · exact inputs.add_mem (y_mem _) (y_mem _)
    · exact inputs.add_mem (inputs.add_mem (y_mem _) (y_mem _)) (y_mem _)
  · intro U _ hp
    have shared (v : Vertex) : x v * (y v + y root) ∈ U := by
      by_cases e : v = root
      · subst v
        have h : y root + y root = 0 := by
          funext t
          exact (by decide : ∀ a : F, a+a=0) _
        rw [h,mul_zero]
        exact U.zero_mem
      · exact hp (.inl ⟨v,e⟩)
    apply span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    have h : entry (i,j) = left (.inr (i,j)) * right (.inr (i,j)) +
        x (.inl i) * (y (.inl i) + y root) + x (.inr j) * (y (.inr j) + y root) := by
      funext z
      exact identity (z.1 i 0) (z.1 i 1) (z.2 1 j) (z.2 0 j) (y root z)
    rw [h]
    exact U.add_mem (U.add_mem (hp _) (shared _)) (shared _)

end Fourteen.Matrix
