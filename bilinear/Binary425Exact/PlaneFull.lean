import Binary425Exact.PlaneBlock

/-!
# A saturated span of four rectangles

Sixteen independent corners leave four dimensions in the annihilator.
The private functionals of any four further rectangles form its basis.
On each of the four further rectangles, every functional in the
annihilator is either zero or agrees with the private functional there.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

def spanOf (s : List Code) : Submodule F Z :=
  space (decode '' {p | p ∈ s})

def rank (s : List Code) := finrank F (spanOf s)

def Vanishes (s : List Code) (φ : Dual F Z) : Prop := spanOf s ≤ φ.ker

theorem vanishes_iff {s : List Code} {φ : Dual F Z} :
    Vanishes s φ ↔ ∀ p ∈ s, ZeroOn φ (decode p) := by
  rw [Vanishes,spanOf,annihilates]
  simp

theorem dual_mem {s : List Code} {φ : Dual F Z} :
    φ ∈ (spanOf s).dualAnnihilator ↔ Vanishes s φ := by
  rw [Submodule.mem_dualAnnihilator]
  exact ⟨fun h _ m => LinearMap.mem_ker.mpr (h _ m),fun h _ m => LinearMap.mem_ker.mp (h m)⟩

theorem four_more {s : List Code} {t : Index → Code} (h : Arrangement t) (l : s.length ≤ 4) :
    ∃ e : Fin 4 ↪ Index, ∀ i, t (e i) ∉ s := by
  classical
  let A := Finset.univ.filter fun i => t i ∈ s
  let B := Finset.univ.filter fun i => t i ∉ s
  have b : A.card ≤ s.toFinset.card := by
    apply Finset.card_le_card_of_injOn t
    · intro i hi
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hi).2
    exact (inj h).injOn
  have n : A.card + B.card = 8 :=
    (Finset.card_filter_add_card_filter_not (fun i => t i ∈ s)).trans (by simp [Index])
  have hi : Fintype.card (Fin 4) ≤ Fintype.card B := by
    rw [Fintype.card_coe,Fintype.card_fin]
    have := s.toFinset_card_le
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hi
  exact ⟨f.trans (Function.Embedding.subtype _),fun i => (Finset.mem_filter.mp (f i).2).2⟩

theorem nonzero_corner {p : Box} {φ : Dual F Z} (d : det φ p = 1) :
    ∃ z ∈ corners p, φ z = 1 := by
  have a : φ (outer p.x p.u) = 1 ∨ φ (outer p.x p.v) = 1 := by
    have c : ∀ a b c d : F, a*d + b*c = 1 → (a = 1 ∨ b = 1) := by decide +kernel
    exact c _ _ _ _ d
  rcases a with h|h
  · exact ⟨_,by simp [corners],h⟩
  exact ⟨_,by simp [corners],h⟩

theorem zero_on {p : Box} {φ : Dual F Z} (h : ZeroOn φ p) {z} (m : z ∈ corners p) :
    φ z = 0 := by
  simp only [corners,Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  exact h.2.2.2

structure Extra (s : List Code) where
  p : Fin 4 → Code
  legal : ∀ i, Legal (p i)
  outside : ∀ i, p i ∉ s
  φ : Fin 4 → (spanOf s).dualAnnihilator
  own : ∀ i, det (φ i).val (decode (p i)) = 1
  rest : ∀ i j, j ≠ i → ZeroOn (φ i).val (decode (p j))
  possible : Possible (s ++ List.ofFn p)

variable {s : List Code}

theorem extra (h : Possible s) (l : s.length ≤ 4) : Nonempty (Extra s) := by
  obtain ⟨t,a,w⟩ := h
  obtain ⟨e,m⟩ := four_more a l
  choose ψ k using a.2
  have n (i : Fin 4) : ψ (e i) ∈ (spanOf s).dualAnnihilator := by
    rw [dual_mem,vanishes_iff]
    intro p hp
    obtain ⟨j,rfl⟩ := w _ hp
    exact (k _).2 j (fun r => m i (r ▸ hp))
  refine ⟨⟨t ∘ e,fun i => a.1 _,m,fun i => ⟨_,n i⟩,fun i => (k _).1,
    fun i j ne => (k _).2 _ (fun eq => ne (e.injective eq)),t,a,?_⟩⟩
  intro p hp
  rcases List.mem_append.mp hp with mem|mem
  · exact w _ mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  exact ⟨e i,rfl⟩

namespace Extra
variable (v : Extra s)

theorem independent : LinearIndependent F (fun i => (v.φ i).val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  obtain ⟨z,m,b⟩ := nonzero_corner (v.own i)
  have u : ∀ j, (v.φ j).val z = if j = i then 1 else 0 := by
    intro j
    by_cases e : j = i
    · subst j; simpa using b
    simpa [e] using zero_on (v.rest j i (Ne.symm e)) m
  have r := congrArg (fun f : Dual F Z => f z) h
  simpa [LinearMap.sum_apply,u] using r

theorem dimension : finrank F (spanOf s).dualAnnihilator + rank s = 20 := by
  rw [add_comm,rank,Subspace.finrank_add_finrank_dualAnnihilator_eq]
  simp [Z,finrank_matrix]

def core := Submodule.span F (Set.range fun i => (v.φ i).val)

theorem core_le : v.core ≤ (spanOf s).dualAnnihilator := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (v.φ i).property

theorem core_dim : finrank F v.core = 4 := by
  unfold core
  rw [finrank_span_eq_card v.independent,Fintype.card_fin]

theorem mem_core (hi : 16 ≤ rank s) {ψ : Dual F Z} (h : Vanishes s ψ) : ψ ∈ v.core := by
  have d := dimension (s := s)
  have dim := v.core_dim
  have eq : v.core = (spanOf s).dualAnnihilator :=
    Submodule.eq_of_le_of_finrank_le v.core_le (by omega)
  exact eq.symm ▸ dual_mem.mpr h

theorem basis_mem (ψ : Dual F Z) (h : ψ ∈ v.core) :
    ∃ c : Fin 4 → F, ∑ i, c i • (v.φ i).val = ψ :=
  (Submodule.mem_span_range_iff_exists_fun F).mp h

theorem evaluate (c : Fin 4 → F) (i : Fin 4) {z} (m : z ∈ corners (decode (v.p i))) :
    (∑ j, c j • (v.φ j).val) z = c i * (v.φ i).val z := by
  rw [LinearMap.sum_apply,Finset.sum_eq_single i]
  · rfl
  · intro j _ e
    simp [zero_on (v.rest j i (Ne.symm e)) m]
  simp

theorem restriction (ψ : Dual F Z) (h : ψ ∈ v.core) (i : Fin 4) :
    ZeroOn ψ (decode (v.p i)) ∨
      values (decode (v.p i)) ψ = values (decode (v.p i)) (v.φ i).val := by
  obtain ⟨c,rfl⟩ := v.basis_mem ψ h
  let b := decode (v.p i)
  have a := v.evaluate c i (z := outer b.x b.u) (by simp [corners,b])
  have d := v.evaluate c i (z := outer b.x b.v) (by simp [corners,b])
  have e := v.evaluate c i (z := outer b.y b.u) (by simp [corners,b])
  have f := v.evaluate c i (z := outer b.y b.v) (by simp [corners,b])
  change ZeroOn _ b ∨ values b _ = values b _
  rcases (show ∀ x : F, x = 0 ∨ x = 1 by decide) (c i) with z|z
  · left; simp only [ZeroOn,a,d,e,f,z,zero_mul,and_self]
  right; simp only [values,a,d,e,f,z,one_mul]

theorem detected (ψ : Dual F Z) (h : ψ ∈ v.core) (ne : ψ ≠ 0) :
    ∃ i, values (decode (v.p i)) ψ = values (decode (v.p i)) (v.φ i).val := by
  obtain ⟨c,rfl⟩ := v.basis_mem ψ h
  obtain ⟨i,hc⟩ : ∃ i, c i ≠ 0 := by
    by_contra! k
    exact ne (by simp [k])
  rcases v.restriction _ h i with g|g
  · obtain ⟨z,m,w⟩ := nonzero_corner (v.own i)
    have a := zero_on g m
    rw [v.evaluate c i m,w,mul_one] at a
    exact (hc a).elim
  exact ⟨i,g⟩

end Extra
end PlanePairs425
end
