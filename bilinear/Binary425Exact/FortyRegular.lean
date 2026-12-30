import Binary425Exact.FortySection
import Binary425Exact.FortySolo

/-!
# Regular vertices and the cost of exceptions

A regular vertex contributes only along its own vector, in its own
block. If a selected point sees just one exceptional vertex, the
exception must follow the three input directions of that point. Two
different such points would make the vertex regular.
-/

set_option autoImplicit false
noncomputable section
namespace FortyRegular425
open Projection425 Forty425 FortyCode425 FortyGrid425 FortySection425 FortySolo425

def Regular (z : Values) (j : Slot) :=
  ∀ a, z j a = 0 ∨ (colour j = a ∧ z j a = vec j)

open Classical in
def bad (z : Values) := Finset.univ.filter fun j => ¬ Regular z j

theorem marked {z : Values} {j : Slot} : j ∈ bad z ↔ ¬ Regular z j := by
  simp [bad]

theorem on_add {v x y : X} (hx : On v x) (hy : On v y) : On v (x+y) := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [On,ZModModule.add_self]

theorem on_sum {v : X} (s : Finset Axis) (f : Axis → X)
    (h : ∀ a ∈ s, On v (f a)) : On v (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => simp [On]
  | @insert a s n ih =>
    rw [Finset.sum_insert n]
    exact on_add (h _ (by simp)) (ih fun b m => h b (by simp [m]))

theorem own : ∀ (j : Slot) (i : Index), hits j i → input i (colour j) = vec j := by
  unfold hits
  decide +kernel

set_option maxHeartbeats 30000000 in
theorem different : ∀ (j : Slot) (i k : Index), hits j i → hits j k → i ≠ k →
    ∀ a : Axis, input i a = input k a → input i a ≠ 0 → colour j = a := by
  unfold hits
  decide +kernel

theorem conform {z : Values} {S : Index → Prop} (fit : Fits S z)
    {j : Slot} {i : Index} (m : S i) (h : hits j i) (a : Axis)
    (others : ∀ l, hits l i → l ≠ j → On (input i a) (z l a)) :
    On (input i a) (z j a) := by
  obtain ⟨⟨k,b⟩|e,rfl⟩ := bij.surjective i
  · rw [index,at_unit] at h
    subst k
    exact fit.units _ _ m _
  rw [index,at_edge] at h
  rw [index,edge_input]
  have u := fit.edges e m a
  have t : On (vec (vertex e a)) (∑ c ∈ Finset.univ.erase (colour j), z (vertex e c) a) := by
    refine on_sum _ _ fun c mc => ?_
    rw [← edge_input]
    exact others (vertex e c) (hits_vertex e c) (fun eq =>
      (Finset.mem_erase.mp mc).1 ((coloured e c).symm.trans (congrArg colour eq)))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (colour j)),h] at u
  have r := on_add t u
  rwa [← add_assoc,ZModModule.add_self,zero_add] at r

theorem agrees {z : Values} {S : Index → Prop} (fit : Fits S z)
    {j : Slot} {i : Index} (m : S i) (h : alone (bad z) j i) (a : Axis) :
    On (input i a) (z j a) := by
  apply conform fit m h.2.1
  intro l hit ne
  have reg : Regular z l := by
    by_contra no
    exact ne (h.2.2 l (marked.mpr no) hit)
  rcases reg a with z|⟨rfl,z⟩
  · exact .inl z
  exact .inr (z.trans (own l i hit).symm)

theorem one {z : Values} {S : Index → Prop} (fit : Fits S z)
    {j : Slot} {i k : Index} (m : S i) (h : alone (bad z) j i)
    (n : S k) (g : alone (bad z) j k) : i = k := by
  by_contra ne
  apply marked.mp h.1
  intro a
  by_cases b : z j a = 0
  · exact .inl b
  have x := (agrees fit m h a).resolve_left b
  have y := (agrees fit n g a).resolve_left b
  have c := different j i k h.2.1 g.2.1 ne a (x.symm.trans y) (x ▸ b)
  exact .inr ⟨c,x.trans (by rw [← c,own j i h.2.1])⟩

end FortyRegular425
end
