import Binary425Exact.ColorCut
import Binary425Exact.ColorForms

/-!
# Nine applications of the row and two-column obstruction

Each record supplies one pivoted line in the left space and two
discarded coordinates in the right space. Only the four generators
and their sixteen linear combinations are used in the check.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 24000
noncomputable section
namespace Color425.Frame
open Module Projection425

def gen (r s : X) (i : I) := outer (reduce r (unit i)) (pad (reduce s (unit i)))

def word (r s : X) (a b d e : F) : Z :=
  a • gen r s 0 + b • gen r s 1 + d • gen r s 2 + e • gen r s 3

abbrev Test (r s : X) (c : Cut) : Prop :=
  c.a c.p = 1 ∧
  (∀ t i l, l ≠ c.j → l ≠ c.k → (gen r s t i l == c.a i * gen r s t c.p l) = true) ∧
  ∀ a b d e : F,
    let z := word r s a b d e
    (∀ i l, l ≠ c.j → l ≠ c.k → (z i l == 0) = true) →
    (∀ i l, (z i l == c.a i * z c.p l) = true) →
    a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0

theorem test_sound {r s : X} {c : Cut} (h : Test r s c) : c.Separates (pattern r s) := by
  simp only [Test,beq_iff_eq] at h
  refine ⟨h.1,?_,?_⟩
  · have v : pattern r s ≤ c.drop.ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      apply LinearMap.mem_ker.mpr
      funext i l
      exact sub_eq_zero.mpr (h.2.1 t i.val l.val l.property.1 l.property.2)
    exact fun z m => v m
  intro z m u v
  change z ∈ support (gen r s) at m
  obtain ⟨x,hx⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp m
  rw [Fin.sum_univ_four] at hx
  change word r s (x 0) (x 1) (x 2) (x 3) = z at hx
  have w := h.2.2 (x 0) (x 1) (x 2) (x 3)
  rw [hx] at w
  obtain ⟨a,b,d,e⟩ := w (fun i l j k => congrFun (congrFun v i) ⟨l,j,k⟩)
    (fun i l => sub_eq_zero.mp (congrArg (fun M : Z => M i l) u))
  simp [← hx,word,a,b,d,e]

def remaining : List (X × X) :=
  [(![0,0,0,0], ![0,0,0,0]),
   (![0,1,1,1], ![0,0,0,0]),
   (![0,0,0,0], ![1,1,1,1]),
   (![0,0,1,1], ![1,1,0,1]),
   (![0,1,1,1], ![1,1,1,1]),
   (![1,1,1,1], ![0,0,0,0]),
   (![1,1,1,1], ![1,1,1,1])]

def cuts : List ((X × X) × Cut) :=
  [((![0,0,0,0], ![0,0,1,1]), ⟨![1,0,0,0],0,1,3⟩),
   ((![0,0,1,1], ![0,0,0,0]), ⟨![0,0,0,1],3,0,1⟩),
   ((![0,0,0,0], ![0,1,1,1]), ⟨![1,0,0,0],0,2,3⟩),
   ((![0,0,1,1], ![0,1,0,1]), ⟨![1,0,0,0],0,2,3⟩),
   ((![0,1,1,1], ![0,1,1,1]), ⟨![1,0,0,0],0,2,3⟩),
   ((![0,0,1,1], ![1,1,0,0]), ⟨![0,0,0,1],3,0,1⟩),
   ((![0,1,1,1], ![1,0,0,1]), ⟨![0,0,1,0],2,1,3⟩),
   ((![0,1,1,1], ![1,0,1,1]), ⟨![0,0,1,1],2,2,3⟩),
   ((![1,1,1,1], ![0,1,1,1]), ⟨![0,1,1,1],1,2,3⟩)]

theorem partition : ∀ t ∈ forms, t ∈ remaining ∨ t ∈ cuts.map Prod.fst := by decide +kernel

theorem tests : ∀ t ∈ cuts, Test t.1.1 t.1.2 t.2 := by
  unfold Test
  decide +kernel

theorem remaining_count : remaining.length = 7 := by decide

theorem remaining_iff (j k : ℕ) : ExistsWith 4 j k ↔ Covered remaining j k := by
  refine ⟨fun h => ?_,Covered.forget⟩
  obtain ⟨t,u,m⟩ := (forms_iff j k).mp h
  rcases partition t u with v|v
  · exact ⟨t,v,m⟩
  obtain ⟨⟨t,c⟩,w,rfl⟩ := List.mem_map.mp v
  obtain ⟨W,d,f,g,x,_⟩ := m
  have sep := test_sound (tests _ w)
  rw [← g] at sep
  exact (c.impossible f d x sep).elim

end Color425.Frame
end
