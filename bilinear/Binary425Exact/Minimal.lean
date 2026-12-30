import Binary425Exact.Bounds

/-!
# Choosing a formula with the fewest rank-two left inputs

A rank-one left product in the span of the full left positions can
replace a term of that span, reducing the count. The replacement
only uses a binary change of basis among product words. In particular
the output matrices may change.
-/

set_option autoImplicit false
noncomputable section
namespace Minimal425
open Projection425
open scoped Classical

abbrev Input := L →ₗ[F] F
abbrev Other := R →ₗ[F] F

variable {J : Type} [Fintype J]

def Full (u : Input) : Prop :=
  let x := fun i => u (Matrix.single i 0 1)
  let y := fun i => u (Matrix.single i 1 1)
  x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0

def Formula (a : J → Input) (b : J → Other) (p : J → Z) : Prop :=
  ∀ A B, A * B = ∑ t, (a t A * b t B) • p t

def Clean (a : J → Input) (b : J → Other) : Prop :=
  ∀ (w : J → F) (u : Input) (v : Other), w ≠ 0 →
    (∀ j, w j ≠ 0 → Full (a j)) →
    (∀ A B, u A * v B = ∑ j, w j * (a j A * b j B)) → Full u

def count (a : J → Input) := size (fun j => Full (a j))

theorem count_eq (a : J → Input) :
    count a = size (Projection425.full (cols a 0) (cols a 1)) := rfl

variable {a : J → Input} {b : J → Other} {p : J → Z}

/-- Exchange at a nonzero coordinate of a binary product relation. -/
theorem exchange (form : Formula a b p) (w : J → F) (u : Input) (v : Other)
    (rep : ∀ A B, u A * v B = ∑ j, w j * (a j A * b j B))
    (i : J) (hi : w i ≠ 0) :
    ∃ (a' : J → Input) (b' : J → Other) (p' : J → Z),
      Formula a' b' p' ∧ a' i = u ∧ ∀ j, j ≠ i → a' j = a j := by
  have hi1 : w i = 1 := (show ∀ r : F, r ≠ 0 → r = 1 by decide) _ hi
  let q := fun t => p t + w t • p i
  have qi : q i = 0 := by simp [q,hi1,ZModModule.add_self]
  let a' := fun j => if j = i then u else a j
  let b' := fun j => if j = i then v else b j
  let p' := fun j => if j = i then p i else q j
  refine ⟨a',b',p',?_,by simp [a'],fun j h => by simp [a',h]⟩
  intro A B
  have each (j : J) : (a' j A * b' j B) • p' j =
      (a j A * b j B) • q j + if j = i then (u A * v B) • p i else 0 := by
    by_cases h : j = i
    · subst j
      simp [a',b',p',qi]
    · simp [a',b',p',h]
  simp only [each,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [form A B]
  simp only [q,smul_add,smul_smul,mul_comm _ (w _),Finset.sum_add_distrib,
    ← Finset.sum_smul,← rep A B,add_assoc,ZModModule.add_self,add_zero]

theorem drop (a' : J → Input) (i : J) (hi : Full (a i)) (no : ¬ Full (a' i))
    (same : ∀ j, j ≠ i → a' j = a j) : count a' < count a := by
  unfold count size
  rw [Fintype.card_subtype,Fintype.card_subtype]
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp hj
    have ne : j ≠ i := by rintro rfl; exact no h
    rw [same j ne] at h
    exact Finset.mem_filter.mpr ⟨mem,h⟩
  · intro sub
    exact no (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩))).2

theorem clean_of_min (form : Formula a b p)
    (least : ∀ (x : J → Input) (y : J → Other) (z : J → Z), Formula x y z → count a ≤ count x) :
    Clean a b := by
  intro w u v nz support rep
  obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
  obtain ⟨a',b',p',valid,e,same⟩ := exchange form w u v rep i hi
  by_contra h
  exact Nat.not_lt_of_le (least a' b' p' valid)
    (drop a' i (support i hi) (by rw [e]; exact h) same)

/-- It suffices to exclude clean formulas. -/
theorem choose {n : ℕ} (h : Binary425Exact.HasFormula F n) :
    ∃ (a : Fin n → Input) (b : Fin n → Other) (p : Fin n → Z), Formula a b p ∧ Clean a b := by
  let costs := {m : ℕ | ∃ (x : Fin n → Input) (y : Fin n → Other) (z : Fin n → Z),
    Formula x y z ∧ count x = m}
  have nonempty : costs.Nonempty := by
    obtain ⟨a,b,p,h⟩ := h
    exact ⟨count a,a,b,p,h,rfl⟩
  obtain ⟨a,b,p,form,e⟩ := Nat.sInf_mem nonempty
  refine ⟨a,b,p,form,clean_of_min form ?_⟩
  intro x y z valid
  rw [e]
  exact Nat.sInf_le (s:=costs) ⟨x,y,z,valid,rfl⟩

theorem rank_eq_33_iff_no_clean :
    Binary425Exact.rank F = 33 ↔
      ¬ ∃ (a : Fin 32 → Input) (b : Fin 32 → Other) (p : Fin 32 → Z),
        Formula a b p ∧ Clean a b := by
  rw [Binary425Exact.rank_eq_33_iff,← Projection425.rank32_iff]
  change ¬ Binary425Exact.HasFormula F 32 ↔ _
  exact not_congr ⟨choose,fun ⟨a,b,p,h,_⟩ => ⟨a,b,p,h⟩⟩

end Minimal425
end
