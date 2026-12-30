import Binary425Exact.FortyTypes
import Binary425Exact.FortyOrbit

/-!
# At least eleven triples

The three classes with a vanishing input coordinate inject into bases
of three different projected kernel spaces. Combine their dimensions
with the cost of the pure terms. This excludes the two representatives
having only ten and nine triples, respectively.
-/

set_option autoImplicit false
namespace FortyTriples425
open Module Projection425 ColumnProjection425 FifthColumn425 FifthBudget425
open Forty425 FortyCode425 FortyReduction425 FortyTypes425

def count {n : ℕ} (f : Fin n → Index) (c : Fin 4) :=
  Fintype.card {j // kind (f j) = c}

theorem total {n : ℕ} (f : Fin n → Index) :
    count f 0 + count f 1 + count f 2 + count f 3 = n := by
  simp only [count,Fintype.card_subtype,Finset.card_filter,← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      generalize kind (f i) = c
      fin_cases c <;> decide
    _ = n := by simp

variable {k x n : ℕ} {W : Space} {b : Fin n → Z × D} {f : Fin n → Index}

theorem independent_count (inj : Function.Injective f)
    (mem : ∀ i, kind (f i) ≠ 3 →
      (point (f i)).2 ∈ projected W (block (kind (f i)))) (c : Fin 4) (ne : c ≠ 3) :
    count f c ≤ finrank F (projected W (block c)) := by
  let J := {j // kind (f j) = c}
  let g : J → Slot := fun j => slot (f j.val)
  have other (j : J) : kind (f j.val) ≠ 3 := fun h => ne (j.property.symm.trans h)
  have inj : Function.Injective g := by
    intro i j e
    exact Subtype.ext (inj (FortyTypes425.unique _ _ (other i)
      (i.property.trans j.property.symm) e))
  let M := (projected W (block c)).map label
  have image (j : J) : Pi.basisFun F Slot (g j) ∈ M := by
    change Pi.basisFun F Slot (slot (f j.val)) ∈ M
    rw [← coordinate _ (other j)]
    refine ⟨_,?_,rfl⟩
    have r := mem j.val (other j)
    rw [j.property] at r
    exact r
  let t : J → M := fun j => ⟨_,image j⟩
  have lin : LinearIndependent F t := LinearIndependent.of_comp M.subtype
    ((Pi.basisFun F Slot).linearIndependent.comp g inj)
  exact lin.fintype_card_le_finrank.trans (Submodule.finrank_map_le _ _)

theorem count_le (w : Witness k x n W b f) (c : Fin 4) (ne : c ≠ 3) :
    count f c ≤ finrank F (projected W (block c)) := by
  refine independent_count w.distinct ?_ c ne
  intro j _
  exact ⟨(b j).2,⟨(w.terms j).1,LinearMap.mem_ker.mpr
    (vanishes (w.terms j) (w.projected j))⟩,congrArg Prod.snd (w.projected j).symm⟩

theorem eleven (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (w : Witness k x n W b f) : 11 ≤ count f 3 := by
  have c₀ : count f 0 ≤ finrank F (projected W p) := count_le w 0 (by decide)
  have c₁ : count f 1 ≤ finrank F (projected W q) := count_le w 1 (by decide)
  have c₂ : count f 2 ≤ finrank F (projected W r) := count_le w 2 (by decide)
  have hi := budget W w.dim
  have lo := (FortyCost425.lower eight seven six w.dim w.complete).2
  have e := total f
  have a := w.size
  omega

def capacity (x : ℕ) :=
  Fintype.card {i : Index // kind i = 3 ∧ x.testBit i.val = false}

theorem fits (w : Witness k x n W b f) : count f 3 ≤ capacity x := by
  let g : {j // kind (f j) = 3} → {i : Index // kind i = 3 ∧ x.testBit i.val = false} :=
    fun j => ⟨_,j.property,w.allowed j.val⟩
  exact Fintype.card_le_of_injective g
    (fun _ _ e => Subtype.ext (w.distinct (congrArg Subtype.val e)))

theorem capacities : capacity 0 = 16 ∧ capacity 0x3f00 = 12 ∧
    capacity 0x70921818 = 10 ∧ capacity 0x202027f01 = 9 := by
  decide +kernel


/-- Retain the triple count as a constraint on each of the two remaining searches. -/
def Candidate (k x : ℕ) := ∃ (n : ℕ) (W : Space) (b : Fin n → Z × D) (f : Fin n → Index),
  Witness k x n W b f ∧ 11 ≤ count f 3

theorem representative {k x : ℕ} (m : x ∈ FortyOrbit425.representatives k)
    (h : Candidate k x) : (k = 0 ∧ x = 0) ∨ (k = 1 ∧ x = 0x3f00) := by
  obtain ⟨n,W,b,f,w,t⟩ := h
  have bound := t.trans (fits w)
  match k with
  | 0 => exact .inl ⟨rfl,by simpa [FortyOrbit425.representatives] using m⟩
  | 1 =>
    simp [FortyOrbit425.representatives] at m
    rcases m with rfl|rfl
    · exact .inr ⟨rfl,rfl⟩
    have e := capacities.2.2.1
    omega
  | 2 =>
    simp [FortyOrbit425.representatives] at m
    subst x
    have e := capacities.2.2.2
    omega
  | _+3 => simp [FortyOrbit425.representatives] at m

def Remaining (tie : Truth425.Case → CutHistory425.Tie) :=
  (¬ Candidate 0 0) ∧ (¬ Candidate 1 0x3f00) ∧ FinalSearch425.Ordinary tie

theorem sufficient (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    {tie : Truth425.Case → CutHistory425.Tie} (h : Remaining tie) :
    FortyOrbit425.Remaining tie := by
  refine ⟨?_,h.2.2⟩
  rintro k x m ⟨n,W,b,f,w⟩
  have t : Candidate k x := ⟨n,W,b,f,w,eleven eight seven six w⟩
  rcases representative m t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1 t
  exact h.2.1 t

theorem rank_eq_33_iff (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) :
    Binary425Exact.rank F = 33 ↔ Remaining tie := by
  rw [FortyOrbit425.rank_eq_33_iff eight seven six tie]
  refine ⟨fun h => ⟨?_,?_,h.2⟩,sufficient eight seven six⟩
  · rintro ⟨n,W,b,f,w,_⟩
    exact h.1 0 0 (by decide) ⟨n,W,b,f,w⟩
  · rintro ⟨n,W,b,f,w,_⟩
    exact h.1 1 0x3f00 (by decide) ⟨n,W,b,f,w⟩

theorem exact_ranks (eight : NoEight) (seven : NoSmallThirteen) (six : NoDirectFourteen)
    (tie : Truth425.Case → CutHistory425.Tie) (search : Remaining tie) :
    Binary425Exact.rank F = 33 ∧ Binary425Exact.rank ℤ = 33 :=
  FortyOrbit425.exact_ranks eight seven six tie (sufficient eight seven six search)

end FortyTriples425
