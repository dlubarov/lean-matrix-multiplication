import Binary425Exact.PlaneFull

/-!
# A dimension certificate for a span of corners

Adjoin four matrices to the corners. Certify that all twenty matrix
units are subset sums of the resulting list. The original span must
then have dimension at least sixteen.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace PlanePairs425
open Module Projection425 Rectangles425

def generate (bits : ℕ) (s : List Code) (extras : List ℕ) (w : ℕ) :=
  let rows := s.flatMap raw ++ extras
  (List.range 20).all fun j =>
    reduce rows (field bits w j) == 2^j

theorem matrix_unit (i : Fin 4) (j : Fin 5) :
    matrix (2^(5*i.val+j.val)) = Matrix.single i j (1 : F) := by
  ext k l
  exact (show ∀ i k : Fin 4, ∀ j l : Fin 5,
    TruthBits425.get (5*k.val+l.val) (2^(5*i.val+j.val)) =
      (if i = k ∧ j = l then (1:F) else 0) by decide +kernel) i k j l |>.trans
    (by simp [Matrix.single_apply])

theorem span_bound {bits : ℕ} {s : List Code} (h : ∀ p ∈ s, Legal p) {extras : List ℕ} {w : ℕ}
    (c : generate bits s extras w = true) : 20 ≤ rank s + extras.length := by
  simp only [generate,beq_iff_eq,List.all_eq_true,List.mem_range] at c
  let U := Submodule.span F (matrix '' {a | a ∈ extras})
  let T := spanOf s ⊔ U
  have mem : ∀ a ∈ s.flatMap raw ++ extras, matrix a ∈ T := by
    intro a m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨p,b,e⟩ := List.mem_flatMap.mp m
      exact Submodule.mem_sup_left
        (Submodule.subset_span ⟨_,⟨p,b,rfl⟩,mem_raw (h _ b) e⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨a,m,rfl⟩)
  have units (i : Fin 4) (j : Fin 5) : Matrix.single i j (1 : F) ∈ T := by
    rw [← matrix_unit,← c (5*i.val+j.val) (by omega)]
    exact reduce_mem mem _
  have all : T = ⊤ := by
    apply top_unique
    intro A _
    have expand : A = ∑ i, ∑ k, A i k • Matrix.single i k (1 : F) := by
      simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single A
    rw [expand]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      T.smul_mem _ (units i j)
  have bound : finrank F U ≤ extras.length := by
    let L : Fin extras.length → Z := fun i => matrix (extras.get i)
    have up : U ≤ Submodule.span F (Set.range L) := by
      apply Submodule.span_mono
      rintro _ ⟨a,m,rfl⟩
      obtain ⟨j,e⟩ := List.mem_iff_get.mp m
      exact ⟨j,congrArg matrix e⟩
    have k := (Submodule.finrank_mono up).trans (finrank_range_le_card (R:=F) L)
    simpa using k
  have d := Submodule.finrank_sup_add_finrank_inf_eq (spanOf s) U
  change finrank F T + _ = _ at d
  rw [all,finrank_top,show finrank F Z = 20 by simp [Z,finrank_matrix]] at d
  unfold rank
  omega

def basisCheck (s : List Code) (extras : List ℕ) (w : ℕ) :=
  extras.length == 4 && generate 20 s extras w

theorem basis_bound {s : List Code} (h : ∀ p ∈ s, Legal p) {extras : List ℕ} {w : ℕ}
    (c : basisCheck s extras w = true) : 16 ≤ rank s := by
  rw [basisCheck,Bool.and_eq_true,beq_iff_eq] at c
  have := span_bound h c.2
  omega

theorem legal_of_possible {s : List Code} (h : Possible s) : ∀ p ∈ s, Legal p := by
  obtain ⟨t,a,m⟩ := h
  intro p hp
  obtain ⟨i,rfl⟩ := m p hp
  exact a.1 i

end PlanePairs425
end
