import Binary425Exact.EqualRows

/-!
# Lower bounds on binary residual rank

For any binary linear map whose kernel on words is read by cross
coordinates, columns forming a basis of its image on alternating words
separate the reduced rows. Count the possible nonzero strings on those
columns. The second count needs uniqueness on a common right input
only after the first count has given dimension at least two.
-/

set_option autoImplicit false
noncomputable section
namespace CrossRank425
open Projection425 Minimal425 CrossRows425 Elimination425 EqualRows425 Module
open scoped Classical

variable {J V : Type} [Fintype J] [AddCommGroup V] [Module F V]
variable {a : J → Input} {b : J → Other} {p : J → Z} {n : ℕ}

def columns (a : J → Input) (b : J → Other) (c : Index) : J → F :=
  fun j => row (a j) (b j) c

def rank (a : J → Input) (b : J → Other) (P : (J → F) →ₗ[F] V) :=
  finrank F (Submodule.span F (Set.range (P ∘ columns a b)))

def Reads (a : J → Input) (b : J → Other) (P : (J → F) →ₗ[F] V) : Prop :=
  ∀ w, P w = 0 → ∃ φ : Dual F Z, E a b ≤ φ.ker ∧ ∀ j, φ (cross a b j) = w j

variable (C : Chart a b n) {P : (J → F) →ₗ[F] V}

def test (j : J) : Dual F (J → F) where
  toFun w := w j + ∑ i, C.coeff i j * w (C.f i)
  map_add' w v := by
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c w := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum,
      mul_left_comm]

theorem test_eq (j : J) (c : Index) :
    test C j (columns a b c) = reduced C j c := by
  simp only [test,columns,reduced,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,Pi.add_apply,smul_eq_mul]

theorem kill (h : Reads a b P) (j : J) : P.ker ≤ (test C j).ker := by
  intro w hw
  obtain ⟨φ,mem,e⟩ := h w (LinearMap.mem_ker.mp hw)
  apply LinearMap.mem_ker.mpr
  change w j + ∑ i, C.coeff i j * w (C.f i) = 0
  have r := C.recover φ mem j
  simp only [e] at r
  rw [← r,ZModModule.add_self]

/-- Restrict to columns spanning the binary image. This preserves
zero tests and equality tests on all reduced rows. -/
theorem sample (h : Reads a b P) :
    ∃ g : J → Fin (rank a b P) → F, (∀ j, g j = 0 → reduced C j = 0) ∧
      ∀ j k, g j = g k → reduced C j = reduced C k := by
  let m := P ∘ columns a b
  have : FiniteDimensional F (Submodule.span F (Set.range m)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  obtain ⟨v,hv,sp,_⟩ := Submodule.exists_fun_fin_finrank_span_eq F (Set.range m)
  choose f hf using hv
  have all (ψ : Dual F (J → F)) (sub : P.ker ≤ ψ.ker)
      (zero : ∀ i, ψ (columns a b (f i)) = 0) : ∀ c, ψ (columns a b c) = 0 := by
    have le : Submodule.span F (Set.range m) ≤ ψ.ker.map P := by
      rw [← sp]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨_,LinearMap.mem_ker.mpr (zero i),hf i⟩
    intro c
    obtain ⟨w,mem,e⟩ := le (Submodule.subset_span (Set.mem_range_self c))
    have d : columns a b c - w ∈ P.ker := by
      rw [LinearMap.mem_ker,map_sub,e]
      exact sub_self _
    have s := LinearMap.mem_ker.mp (sub d)
    rwa [map_sub,LinearMap.mem_ker.mp mem,sub_zero] at s
  refine ⟨fun j i => reduced C j (f i),?_,?_⟩
  · intro j z
    have x := all (test C j) (kill C h j) (by
      intro i
      rw [test_eq]
      exact congrFun z i)
    exact funext fun c => (test_eq C j c).symm.trans (x c)
  · intro j k e
    have sub : P.ker ≤ (test C j - test C k).ker := by
      intro w hw
      rw [LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.mem_ker.mp (kill C h j hw),
        LinearMap.mem_ker.mp (kill C h k hw),sub_self]
    have x := all _ sub (by
      intro i
      rw [LinearMap.sub_apply,test_eq,test_eq]
      exact sub_eq_zero.mpr (congrFun e i))
    funext c
    have q := x c
    rwa [LinearMap.sub_apply,test_eq,test_eq,sub_eq_zero] at q

theorem lower_two (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (many : 4 ≤ size (outside C)) (h : Reads a b P) : 2 ≤ rank a b P := by
  obtain ⟨j,k,hj,hk,diff⟩ := two C form len clean many
  obtain ⟨g,z,sep⟩ := sample C h
  have nj : g j ≠ 0 := fun e => nonzero C form len j hj (z j e)
  have nk : g k ≠ 0 := fun e => nonzero C form len k hk (z k e)
  have ne : g j ≠ g k := fun e => diff (sep j k e)
  have three : 3 ≤ Fintype.card (Fin (rank a b P) → F) := by
    have t : ({g j,g k,0} : Finset (Fin (rank a b P) → F)).card = 3 := by
      simp [ne,nj,nk]
    rw [← t]
    exact Finset.card_le_univ _
  rw [Fintype.card_fun,Fintype.card_fin,show Fintype.card F = 2 from ZMod.card _] at three
  by_contra! lt
  have choices : rank a b P = 0 ∨ rank a b P = 1 := by omega
  rcases choices with d|d <;> simp [d] at three

theorem lower_three (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (many : 4 ≤ size (outside C)) (h : Reads a b P) (no : 2 ≤ rank a b P → NoPair a b) :
    3 ≤ rank a b P := by
  have two := lower_two C form len clean many h
  have unique := distinct C form len clean (no two)
  obtain ⟨g,z,sep⟩ := sample C h
  let O := {s // outside C s}
  let T := {v : Fin (rank a b P) → F // v ≠ 0}
  let f : O → T := fun j => ⟨g j.val,fun e => nonzero C form len _ j.property (z _ e)⟩
  have inj : Function.Injective f := fun j k eq =>
    Subtype.ext (unique j.property k.property (sep _ _ (congrArg Subtype.val eq)))
  have hi := Fintype.card_le_of_injective f inj
  have lo : 4 ≤ Fintype.card O := many
  by_contra! lt
  have eq : rank a b P = 2 := by omega
  have small : Fintype.card T = 3 := by
    change Fintype.card {v : Fin (rank a b P) → F // ¬v = 0} = 3
    rw [Fintype.card_subtype_compl]
    simp [Fintype.card_fun,eq,F,ZMod.card]
  omega

theorem reduction (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (form : Formula a b p) (len : Fintype.card J = 32) (clean : Clean a b)
    (h : Reads a b P) (no : 2 ≤ rank a b P → NoPair a b) :
    3 ≤ rank a b P := by
  obtain ⟨_,D,many⟩ := four eight seven six form len
  exact lower_three D form len clean many h no

end CrossRank425
end
