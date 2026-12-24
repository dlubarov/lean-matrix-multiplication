module
public import Fourteen.Generators
public import Fourteen.Bridge
meta import Check14.Routes
@[expose] public section
namespace Fourteen.Matrix
open Search Submodule

def way (x y a b : Nat) :=
  ∃ f : Input → Input, inputs.map (restrictW f) = inputs ∧ target.map (restrictW f) = target ∧
    restrictW f (mask x * mask y) + mask a * mask b ∈ inputs ∧ mask a * mask b ∉ inputs

variable {x y a b l m : Nat} {f : Input → Input}

theorem step_nonfree (move : Move f)
    (e : restrictW f (mask x * mask y) + mask a * mask b ∈ inputs)
    (ne : mask x * mask y ∉ inputs) : mask a * mask b ∉ inputs :=
  fun h => ne (by rw [← move.back (mask x * mask y)]; exact move.base _ ((shift h).mp e))

theorem way.prepend (move : Move f)
    (e : restrictW f (mask x * mask y) + mask a * mask b ∈ inputs)
    (w : way a b l m) : way x y l m := by
  obtain ⟨g,hg,tg,r,n⟩ := w
  have comp (B : Reg Input) (p : B.map (restrictW f) = B) (q : B.map (restrictW g) = B) :
      B.map (restrictW (f ∘ g)) = B := by
    have u := congrArg (Submodule.map (restrictW g)) p
    rw [← map_comp,q] at u
    exact u
  refine ⟨_,comp _ (move.eq move.base) hg,comp _ move.target tg,?_,n⟩
  have v := mem_map_of_mem (f := restrictW g) e
  rw [hg,map_add] at v
  have s := inputs.add_mem v r
  rw [← add_assoc,add_assoc (restrictW g _),twice,add_zero] at s
  exact s

theorem follow (reps : Reps) (p : Array Nat) (check : routed reps p)
    (hx : x < 4096) (hy : y < 4096) (mark : p[idx x y]! ≠ 0)
    (ne : mask x * mask y ∉ inputs) :
    ∃ i, i < reps.size ∧ i ≠ 0 ∧
      (reps[i]!)[0]! < 4096 ∧ (reps[i]!)[1]! < 4096 ∧
      way x y (reps[i]!)[0]! (reps[i]!)[1]! := by
  generalize eq : p[idx x y]! = n at mark
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    have e := List.all_eq_true.mp (List.all_eq_true.mp check x (List.mem_range.mpr hx))
      y (List.mem_range.mpr hy)
    unfold routeOK at e
    rw [eq,ite_eq_right (by simpa using mark : ¬(n == 0) = true)] at e
    split at e
    · simp only [Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq] at e
      obtain ⟨⟨bound,r⟩,s⟩ := e
      refine ⟨n,bound,mark,?_,?_,?_⟩
      · rwa [r]
      · rwa [s]
      · rw [r,s]
        have idM : Move id := ⟨fun _ => rfl,fun _ h => h,fun i => mem_sup_right (subset_span ⟨i,rfl⟩)⟩
        exact ⟨id,idM.eq idM.base,idM.target,by
          change mask x*mask y+mask x*mask y ∈ inputs
          rw [twice]; exact zero_mem _,ne⟩
    · simp only [Bool.and_eq_true_iff,decide_eq_true_eq] at e
      obtain ⟨⟨⟨smallX,smallY⟩,pos⟩,lt⟩ := e
      obtain ⟨f,move,d⟩ := step_change (n%128) x y hx hy
      obtain ⟨i,hi,z,r,s,w⟩ := ih _ lt smallX smallY (step_nonfree move d ne)
        rfl (Nat.ne_of_gt pos)
      exact ⟨i,hi,z,r,s,w.prepend move d⟩

theorem coverage_of_routes {h : Tables} {p : Array Nat} (e : routed h.two.reps p) : Covers h := by
  intro x y live ne
  have ok := List.all_eq_true.mp (List.all_eq_true.mp e x (List.mem_range.mpr live.rangeX))
    y (List.mem_range.mpr live.rangeY)
  have mark : p[idx x y]! ≠ 0 := by
    intro z
    simp [routeOK,z,ready_iff.mpr live.clean] at ok
  exact follow _ _ e live.rangeX live.rangeY mark ne

end Fourteen.Matrix
