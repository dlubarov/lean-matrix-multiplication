import Binary425Exact.PlaneGate

/-!
# One extra dimension in the annihilator

For a prefix of rank at least fifteen the span of the four private
functionals has codimension at most one in the annihilator. Membership
can therefore be read by one binary linear equation. On a supplied
list of five functionals there are just 32 patterns to check.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

def linear (a : ℕ) := form (indices a)

theorem linear_zero : linear 0 = 0 := by
  simp [linear,indices,form]

theorem linear_add (a b : ℕ) : linear (a ^^^ b) = linear a + linear b := by
  suffices h : ∀ l : List ℕ, form (l.filter (fun i => (a ^^^ b).testBit i)) =
      form (l.filter (fun i => a.testBit i)) + form (l.filter (fun i => b.testBit i)) from h _
  intro l
  induction l with
  | nil => simp [form]
  | cons i l ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons,Nat.testBit_xor]
    cases u : a.testBit i <;> cases v : b.testBit i <;>
      simp only [Bool.false_xor,Bool.true_xor,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,↓reduceIte,form,ih]
    · abel
    · abel
    rw [add_add_add_comm,ZModModule.add_self,zero_add]

def odd : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | n+1,x,y => (x.testBit 0 && y.testBit 0) ^^ odd n (x >>> 1) (y >>> 1)

namespace Extra
variable {s : List Code} (v : Extra s)

theorem sum_core (hi : 15 ≤ rank s) {a b : Dual F Z}
    (p : Vanishes s a) (q : Vanishes s b) :
    a + b ∈ v.core ↔ (a ∈ v.core ↔ b ∈ v.core) := by
  constructor
  · intro h
    constructor
    · intro m
      have d := v.core.add_mem m h
      rwa [← add_assoc,ZModModule.add_self,zero_add] at d
    intro m
    have d := v.core.add_mem h m
    rwa [add_assoc,ZModModule.add_self,add_zero] at d
  intro same
  by_cases e : a ∈ v.core
  · exact v.core.add_mem e (same.mp e)
  have le : v.core ⊔ Submodule.span F {a} ≤ (spanOf s).dualAnnihilator :=
    sup_le v.core_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (dual_mem.mpr p)))
  have d := Submodule.finrank_sup_span_singleton e
  have k := v.core_dim
  have l := dimension (s := s)
  have eq := Submodule.eq_of_le_of_finrank_le le (by omega)
  have m := dual_mem.mpr q
  rw [← eq] at m
  obtain ⟨x,u,y,w,rfl⟩ := Submodule.mem_sup.mp m
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp w
  rcases (show ∀ c : F, c = 0 ∨ c = 1 by decide) c with rfl|rfl
  · simp only [zero_smul,add_zero] at same
    exact (e (same.mpr u)).elim
  rwa [one_smul,add_comm x,← add_assoc,ZModModule.add_self,zero_add]

theorem sums {l : List ℕ} (h : ∀ a ∈ l, Vanishes s (linear a)) (x : ℕ) :
    Vanishes s (linear (reduce l x)) := by
  induction l generalizing x with
  | nil =>
    rw [reduce,linear_zero]
    exact dual_mem.mp (Submodule.zero_mem _)
  | cons a l ih =>
    rw [reduce,linear_add]
    apply dual_mem.mp
    refine Submodule.add_mem _ ?_ (dual_mem.mpr (ih (fun u m => h u (List.mem_cons_of_mem _ m)) _))
    split
    · exact dual_mem.mpr (h _ List.mem_cons_self)
    rw [linear_zero]
    exact Submodule.zero_mem _

theorem pattern (hi : 15 ≤ rank s) {l : List ℕ} (h : ∀ a ∈ l, Vanishes s (linear a)) :
    ∃ c < 2^l.length, ∀ x, odd l.length c x = false → linear (reduce l x) ∈ v.core := by
  suffices r : ∃ c < 2^l.length, ∀ x, odd l.length c x = false ↔ linear (reduce l x) ∈ v.core by
    obtain ⟨c,m,t⟩ := r
    exact ⟨c,m,fun x => (t x).mp⟩
  induction l with
  | nil => exact ⟨0,by decide,fun x => iff_of_true rfl (by rw [reduce,linear_zero]; exact v.core.zero_mem)⟩
  | cons a l ih =>
    have b := h a List.mem_cons_self
    have tail : ∀ u ∈ l, Vanishes s (linear u) := fun u m => h u (List.mem_cons_of_mem _ m)
    obtain ⟨c,cl,t⟩ := ih tail
    classical
    let d := if linear a ∈ v.core then 0 else 1
    have small : d = 0 ∨ d = 1 := by unfold d; split <;> simp
    refine ⟨2*c+d,by rw [List.length_cons,pow_succ]; omega,fun x => ?_⟩
    have high : (2*c+d) >>> 1 = c := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [List.length_cons,odd,high,reduce,linear_add]
    have z : (2*c+d).testBit 0 = false ↔ linear a ∈ v.core := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      unfold d
      split <;> simp [*]
    cases f : x.testBit 0
    · simp [linear_zero,t]
    simp only [Bool.and_true,↓reduceIte,v.sum_core hi b (sums tail _)]
    have g := t (x >>> 1)
    rw [← z,← g]
    cases (2*c+d).testBit 0 <;> cases odd l.length c (x >>> 1) <;> decide

end Extra
end PlanePairs425
end
