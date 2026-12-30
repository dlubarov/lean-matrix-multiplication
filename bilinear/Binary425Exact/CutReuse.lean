import Binary425Exact.CutSearch

/-!
# Restricting cached equations to the next space

On the parent, the two lifts of the same equation on a child differ
by the parent cut. They agree on all survivors and split the removed
positions between them. This proves the factor-two pruning test and the
bound needed for reusing the lighter lift of each equation.
-/

set_option autoImplicit false
noncomputable section
namespace CutReuse425
open Binary425 Module ProductSpan425 Finset CutWeight425 CutRank425 CutHistory425
open Projection425 (Z D Space)
open Truth425 (Case)
open scoped Classical

variable {z : Case} {W U : Space} {f g : Equation} {past : History} {tie : Tie}

theorem same (U : Space) (f g : Equation) : ∀ x ∈ child U f, (g+f) x = g x := by
  intro x m
  rw [LinearMap.add_apply,LinearMap.mem_ker.mp m.2,add_zero]

theorem two_lifts (n : f ∉ forms U) (p : Equation) (eq : ∀ x ∈ child U f, p x = g x) :
    (∀ x ∈ U, p x = g x) ∨ (∀ x ∈ U, p x = (g+f) x) := by
  obtain ⟨a,m,e⟩ := hits n
  have aux (x) (h : x ∈ U) : p x + f x * p a = g x + f x * g a := by
    have k : x + f x • a ∈ child U f :=
      ⟨U.add_mem h (U.smul_mem _ m),LinearMap.mem_ker.mpr (by simp [e,ZModModule.add_self])⟩
    simpa using eq _ k
  rcases ResidualLine425.binary (p a - g a) with h|h
  · left
    intro x l
    have t := aux x l
    rw [sub_eq_zero.mp h] at t
    exact add_right_cancel t
  · right
    intro x l
    have t := aux x l
    rw [sub_eq_iff_eq_add.mp h,mul_add,mul_one,← add_assoc] at t
    have k := add_right_cancel t
    rw [LinearMap.add_apply,← k,add_assoc,ZModModule.add_self,add_zero]

theorem unchanged (z : Case) (U : Space) (f g : Equation) :
    weight z (child U f) (g+f) = weight z (child U f) g := by
  unfold weight
  apply congrArg Finset.card
  ext a
  rw [mem_removed,mem_removed]
  exact and_congr_right fun m => by rw [same U f g _ m.2]

theorem partition (z : Case) (U : Space) (f g : Equation) :
    weight z U g + weight z U (g+f) = 2 * weight z (child U f) g + weight z U f := by
  let C := removed z (child U f) g
  have inter : removed z U g ∩ removed z U (g+f) = C := by
    ext a
    unfold C
    rw [mem_inter,mem_removed,mem_removed,mem_removed,LinearMap.add_apply]
    simp only [active,child,Set.mem_ofPred_eq,Submodule.mem_inf,LinearMap.mem_ker]
    rcases ResidualLine425.binary (g a.2) with e|e <;>
      rcases ResidualLine425.binary (f a.2) with h|h <;> simp [e,h,ZModModule.add_self]
  have union : removed z U g ∪ removed z U (g+f) = C ∪ removed z U f := by
    ext a
    unfold C
    rw [mem_union,mem_union,mem_removed,mem_removed,mem_removed,mem_removed,LinearMap.add_apply]
    simp only [active,child,Set.mem_ofPred_eq,Submodule.mem_inf,LinearMap.mem_ker]
    rcases ResidualLine425.binary (g a.2) with e|e <;>
      rcases ResidualLine425.binary (f a.2) with h|h <;> simp [e,h,ZModModule.add_self]
  have dis : Disjoint C (removed z U f) := by
    apply disjoint_left.mpr
    intro a h k
    exact (mem_removed.mp k).2 (LinearMap.mem_ker.mp (mem_removed.mp h).1.2.2)
  unfold weight
  rw [← card_union_add_card_inter,inter,union,card_union_of_disjoint dis,two_mul]
  change C.card + _ + C.card = C.card + C.card + _
  omega

theorem doubling (h : respects z tie ((U,f) :: past) (child U f) g) :
    weight z U f ≤ 2 * weight z (child U f) g := by
  have a : weight z U f ≤ weight z U g := (h (U,f) (by simp) g (fun _ _ => rfl)).1
  have b : weight z U f ≤ weight z U (g+f) :=
    (h (U,f) (by simp) (g+f) (same U f g)).1
  have := partition z U f g
  omega


theorem count_survivors (z : Case) (U : Space) (f : Equation) :
    (points z (child U f)).card + weight z U f = (points z U).card := by
  rw [survivors]
  exact card_sdiff_add_card_eq_card (filter_subset _ _)

def lost (z : Case) (U : Space) (f g : Equation) :=
  (removed z U g ∩ removed z U f).card

theorem loss (z : Case) (U : Space) (f g : Equation) :
    weight z (child U f) g + lost z U f g = weight z U g := by
  have r : removed z (child U f) g = removed z U g \ removed z U f := by
    ext a
    rw [mem_sdiff,mem_removed,mem_removed,mem_removed]
    simp only [active,child,Set.mem_ofPred_eq,Submodule.mem_inf,LinearMap.mem_ker]
    tauto
  unfold weight lost
  rw [r,card_sdiff_add_card_inter]

theorem preferred (z : Case) (U : Space) (tie : Tie) (f g : Equation) :
    ∃ p : Equation, (p = g ∨ p = g+f) ∧ (∀ x ∈ child U f, p x = g x) ∧
      priority z tie U p (p+f) := by
  by_cases h : priority z tie U g (g+f)
  · exact ⟨g,Or.inl rfl,fun _ _ => rfl,h⟩
  refine ⟨g+f,Or.inr rfl,same U f g,?_⟩
  rw [add_assoc,ZModModule.add_self,add_zero]
  unfold priority at h ⊢
  omega

/-- The preferred parent lift loses at most half of the deleted positions
and passes the parent weight test with the same allowance E. -/
theorem lighter {E : ℕ} (n : 32 ≤ (points z (child U f)).card)
    (h : 2 * weight z (child U f) g ≤ (points z (child U f)).card - 32 + E)
    (tie : Tie) :
    ∃ p : Equation, (∀ x ∈ child U f, p x = g x) ∧
      2 * weight z U p ≤ (points z U).card - 32 + E ∧
      2 * lost z U f p ≤ weight z U f ∧
      (2 * lost z U f p = weight z U f → tie U p ≤ tie U (p+f)) := by
  obtain ⟨p,a,e,le,k⟩ := preferred z U tie f g
  have eq : weight z (child U f) p = weight z (child U f) g := by
    rcases a with rfl|rfl
    · rfl
    · exact unchanged _ _ _ _
  have := partition z U f p
  have := loss z U f p
  have := count_survivors z U f
  refine ⟨p,e,by omega,by omega,fun t => k ?_⟩
  omega

end CutReuse425
end
