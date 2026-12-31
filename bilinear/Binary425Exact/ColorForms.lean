import Binary425Exact.ColorExchange

/-!
# Sixteen first projections

The list covers every complete space of dimension twelve with first
projection of dimension four, up to changes of outer coordinates.
We only require coverage. No pairwise inequivalence claim is needed.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Color425.Frame
open Projection425

def forms : List (X × X) :=
  [(![0,0,0,0], ![0,0,0,0]),
   (![0,0,0,0], ![0,0,1,1]),
   (![0,0,1,1], ![0,0,0,0]),
   (![0,0,0,0], ![0,1,1,1]),
   (![0,0,1,1], ![0,1,0,1]),
   (![0,1,1,1], ![0,0,0,0]),
   (![0,1,1,1], ![0,1,1,1]),
   (![0,0,0,0], ![1,1,1,1]),
   (![0,0,1,1], ![1,1,0,0]),
   (![0,0,1,1], ![1,1,0,1]),
   (![0,1,1,1], ![1,0,0,1]),
   (![0,1,1,1], ![1,0,1,1]),
   (![0,1,1,1], ![1,1,1,1]),
   (![1,1,1,1], ![0,0,0,0]),
   (![1,1,1,1], ![0,1,1,1]),
   (![1,1,1,1], ![1,1,1,1])]

theorem forms_count : forms.length = 16 := by decide

theorem exchanges : ∀ t ∈ frames,
    t ∈ forms ∨
    (t.1 = unit 2 + unit 3 ∧ (t.1,toggle t.2) ∈ forms) ∨
    (t.2 = unit 2 + unit 3 ∧
     ((toggle t.1 ∘ Equiv.swap 1 2, t.2 ∘ Equiv.swap 1 2) ∈ forms ∨
      (toggle t.1 ∘ Equiv.swap 0 2, t.2 ∘ Equiv.swap 0 2) ∈ forms)) := by
  decide +kernel

theorem forms_iff (j k : ℕ) : ExistsWith 4 j k ↔ Covered forms j k := by
  refine ⟨fun h => ?_,Covered.forget⟩
  obtain ⟨t,u,m⟩ := cover h
  rcases exchanges t u with v|⟨x,y⟩|⟨x,y|y⟩
  · exact ⟨t,v,m⟩
  · exact ⟨_,y,right_move m x (Equiv.refl I)⟩
  · exact ⟨_,y,left_move m x (Equiv.swap 1 2)⟩
  exact ⟨_,y,left_move m x (Equiv.swap 0 2)⟩

end Color425.Frame
end
