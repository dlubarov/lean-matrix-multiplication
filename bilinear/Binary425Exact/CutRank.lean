import Binary425Exact.CutWeight

/-!
# A least weight cut lowers rank by exactly one

Every equation vanishing on the survivors is either zero or the chosen
equation on the ambient defect space. Otherwise it would cut a strict
subset of the removed products. The hidden solution supplies the full
twenty-dimensional output space.
-/

set_option autoImplicit false
noncomputable section
namespace CutRank425
open Binary425 Module ProductSpan425 Finset CutWeight425
open Projection425 (D Z Space)
open Truth425 (Case)
open scoped Classical

variable {z : Case} {W U V : Space} {f g : Equation}

def child (U : Space) (f : Equation) := U ⊓ LinearMap.ker f

theorem retain (h : W ≤ U) (s : f ∈ cuts W U) : W ≤ child U f :=
  fun a m => ⟨h m,LinearMap.mem_ker.mpr (mem_forms.mp (mem_sdiff.mp s).1 a m)⟩

theorem hits (n : f ∉ forms U) : ∃ a ∈ U, f a = 1 := by
  rw [mem_forms] at n
  push Not at n
  obtain ⟨a,m,h⟩ := n
  exact ⟨a,m,(ResidualLine425.binary _).resolve_left h⟩

theorem drop (n : f ∉ forms U) :
    finrank F (child U f) + 1 = finrank F U := by
  obtain ⟨a,m,e⟩ := hits n
  have full : U ⊔ LinearMap.ker f = (⊤ : Space) := by
    apply top_unique
    intro b _
    exact Submodule.mem_sup.mpr ⟨f b • a,U.smul_mem _ m,b - f b • a,
      LinearMap.mem_ker.mpr (by simp [e]),by abel⟩
  have sur : Function.Surjective f := fun x => ⟨x • a,by simp [e]⟩
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_self] at h
  have k := Submodule.finrank_sup_add_finrank_inf_eq U (LinearMap.ker f)
  rw [full,finrank_top] at k
  change finrank F D + finrank F (child U f) = finrank F U + finrank F (LinearMap.ker f) at k
  omega

theorem active_mono (z : Case) (h : W ≤ U) : active z W ⊆ active z U :=
  fun _ m => ⟨m.1,h m.2⟩

theorem span_le (z : Case) (U : Space) :
    Submodule.span F (active z U) ≤ (⊤ : Submodule F Z).prod U :=
  Submodule.span_le.mpr fun _ m => ⟨Submodule.mem_top,m.2⟩

theorem agree_on (c : complete z U) (h : ∀ a ∈ active z U, f a.2 = g a.2) :
    ∀ x ∈ U, f x = g x := by
  let e := (f-g).comp (LinearMap.snd F Z D)
  have sub : Submodule.span F (active z U) ≤ LinearMap.ker e := by
    apply Submodule.span_le.mpr
    intro a m
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h a m))
  rw [c] at sub
  intro x m
  have r := sub (show ((0 : Z),x) ∈ (⊤ : Submodule F Z).prod U from ⟨Submodule.mem_top,m⟩)
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp r)

theorem mem_removed {a : Z × D} :
    a ∈ removed z U f ↔ a ∈ active z U ∧ f a.2 ≠ 0 := by
  rw [removed,mem_filter,mem_points]
  rfl

theorem agree_when_equal (c : complete z U) (e : removed z U f = removed z U g) :
    ∀ x ∈ U, f x = g x := by
  apply agree_on c
  intro a m
  have h : f a.2 ≠ 0 ↔ g a.2 ≠ 0 := by
    simpa only [mem_removed,m,true_and] using (show a ∈ removed z U f ↔ a ∈ removed z U g by rw [e])
  rcases ResidualLine425.binary (f a.2) with l|l <;>
    rcases ResidualLine425.binary (g a.2) with r|r <;> simp_all only [ne_eq,one_ne_zero,not_true_eq_false,
      not_false_eq_true,iff_false,iff_true,not_true_eq_false]

theorem no_further (c : complete z U) (s : Least z W U f)
    (w : g ∈ forms W) (v : ∀ a ∈ active z (child U f), g a.2 = 0) :
    g ∈ forms (child U f) := by
  by_cases h : g ∈ forms U
  · exact forms_anti (show child U f ≤ U from inf_le_left) h
  have inc : removed z U g ⊆ removed z U f := by
    intro a m
    rw [mem_removed] at m ⊢
    exact ⟨m.1,fun e => m.2 (v a ⟨m.1.1,m.1.2,LinearMap.mem_ker.mpr e⟩)⟩
  have eq := eq_of_subset_of_card_le inc (s.2 g (mem_sdiff.mpr ⟨w,h⟩))
  exact mem_forms.mpr fun x m => (agree_when_equal c eq x m.1).trans (LinearMap.mem_ker.mp m.2)


theorem child_complete (h : W ≤ U) (c : complete z U) (w : complete z W) (s : Least z W U f) :
    complete z (child U f) := by
  let V := child U f
  let L := Submodule.span F (active z V)
  have base : (⊤ : Submodule F Z).prod W ≤ L := by
    rw [← w]
    exact Submodule.span_mono (active_mono _ (retain h s.1))
  apply le_antisymm (span_le _ _)
  rintro ⟨a,x⟩ m
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff L _).mp
  intro p hp
  have van := (Submodule.mem_dualAnnihilator p).mp hp
  have left (a : Z) : p (a,0) = 0 := van _ (base ⟨Submodule.mem_top,W.zero_mem⟩)
  let g := p.comp (LinearMap.inr F Z D)
  have e (t : Z × D) : p t = g t.2 := by
    rcases t with ⟨r,b⟩
    have split : (r,b) = (r,0) + (0,b) := by simp
    change p (r,b) = p (0,b)
    rw [split,map_add,left,zero_add]
  have kill : g ∈ forms W :=
    mem_forms.mpr fun b k => van (0,b) (base ⟨Submodule.mem_top,k⟩)
  have small : ∀ t ∈ active z V, g t.2 = 0 :=
    fun t k => (e t).symm.trans (van _ (Submodule.subset_span k))
  rw [e]
  exact mem_forms.mp (no_further c s kill small) x m.2

theorem full_rank {t : ℕ} (h : W ≤ U) (c : complete z U) (w : complete z W) (s : Least z W U f)
    (du : finrank F U = 12 + (t+1)) :
    finrank F (Submodule.span F (active z (child U f))) = 32 + t := by
  have r := drop (mem_sdiff.mp s.1).2
  rw [child_complete h c w s,
    (Submodule.prodEquiv (⊤ : Submodule F Z) (child U f)).finrank_eq,finrank_prod,finrank_top]
  have a : finrank F Z = 20 := by simp [Z,finrank_matrix]
  omega

theorem survivors (z : Case) (U : Space) (f : Equation) :
    points z (child U f) = points z U \ removed z U f := by
  ext a
  rw [mem_sdiff,mem_removed,mem_points,mem_points]
  change _ ∧ (_ ∧ f a.2 = 0) ↔ (_ ∧ _) ∧ ¬ ((_ ∧ _) ∧ f a.2 ≠ 0)
  tauto

end CutRank425
end
