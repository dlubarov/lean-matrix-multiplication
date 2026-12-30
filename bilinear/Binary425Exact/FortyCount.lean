import Binary425Exact.FortyRegular

/-!
# Counting the exceptional vertices

At most eight positions are missing. The points touching a single
exceptional vertex which were selected inject into the exceptional
vertices. With two exceptions, equality forces a selected point at
each one and a further selected point touching both.
-/

set_option autoImplicit false
noncomputable section
namespace FortyCount425
open Forty425 FortyCode425 FortyGrid425 FortySection425 FortySolo425 FortyRegular425

def chosen {n : ℕ} (f : Fin n → Index) := Finset.univ.image f

theorem selected {n : ℕ} {f : Fin n → Index} {i : Index} : i ∈ chosen f ↔ present f i := by
  simp [chosen,present,Set.mem_range]

theorem card {n : ℕ} {f : Fin n → Index} (h : Function.Injective f) : (chosen f).card = n := by
  rw [chosen,Finset.card_image_of_injective _ h,Finset.card_univ,Fintype.card_fin]

theorem large {S T : Finset Index} (size : 32 ≤ S.card) :
    T.card ≤ 8 + (S ∩ T).card := by
  have u : (S ∪ T).card ≤ 40 := by simpa [Index] using Finset.card_le_univ (S ∪ T)
  have h := Finset.card_union_add_card_inter S T
  omega

variable {S : Finset Index} {z : Values}

theorem inject (fit : Fits (· ∈ S) z) (T : Finset Index) (B : Finset Slot)
    (h : ∀ i ∈ S ∩ T, ∃ j ∈ B, alone (bad z) j i) :
    (S ∩ T).card ≤ B.card := by
  classical
  let g : ↥(S ∩ T) → ↥B := fun i =>
    ⟨(h i i.property).choose,(h i i.property).choose_spec.1⟩
  have inj : Function.Injective g := by
    intro i k e
    have l : alone (bad z) (g i) i := (h i i.property).choose_spec.2
    have r : alone (bad z) (g k) k := (h k k.property).choose_spec.2
    rw [e] at l
    exact Subtype.ext (one fit (Finset.mem_inter.mp i.property).1 l
      (Finset.mem_inter.mp k.property).1 r)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj

theorem bound (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z) :
    (solo (bad z)).card ≤ 8 + (bad z).card := by
  apply (large size).trans
  refine Nat.add_le_add_left (inject fit _ _ ?_) _
  intro i h
  obtain ⟨j,a⟩ := mem.mp (Finset.mem_inter.mp h).2
  exact ⟨j,a.1,a⟩

theorem cases_left (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z) :
    (bad z).card ≤ 2 ∨ 6 ≤ (bad z).card := by
  have b := bound size fit
  have c := FortySolo425.count (bad z)
  by_cases e : (bad z).card = 2
  · exact .inl e.le
  simp only [ite_eq_right e] at c
  omega

theorem single (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z)
    (two : (bad z).card = 2) {j : Slot} (m : j ∈ bad z) :
    ∃ i ∈ S, alone (bad z) j i := by
  by_contra h
  have a : (S ∩ solo (bad z)).card ≤ ((bad z).erase j).card := by
    apply inject fit
    intro i hi
    obtain ⟨s,t⟩ := Finset.mem_inter.mp hi
    obtain ⟨k,v⟩ := mem.mp t
    exact ⟨k,Finset.mem_erase.mpr ⟨fun e => h ⟨i,s,e ▸ v⟩,v.1⟩,v⟩
  rw [Finset.card_erase_of_mem m,two] at a
  have c := FortySolo425.count (bad z)
  simp only [two,ite_true] at c
  have t := large (T:=solo (bad z)) size
  omega

def either (j k : Slot) := Finset.univ.filter fun i : Index =>
  (row j).testBit i.val = true ∨ (row k).testBit i.val = true

theorem union_size : ∀ j k : Slot, j ≠ k → 11 ≤ (either j k).card := by decide +kernel

theorem shared (size : 32 ≤ S.card) (fit : Fits (· ∈ S) z) {j k : Slot}
    (ne : j ≠ k) (eq : bad z = {j,k}) : ∃ i ∈ S, hits j i ∧ hits k i := by
  by_contra no
  have b : (S ∩ either j k).card ≤ (bad z).card := by
    apply inject fit
    intro i h
    obtain ⟨s,t⟩ := Finset.mem_inter.mp h
    have u : ¬(hits j i ∧ hits k i) := fun h => no ⟨i,s,h⟩
    have v : hits j i ∨ hits k i := (Finset.mem_filter.mp t).2
    rw [eq]
    simp only [alone,Finset.mem_insert,Finset.mem_singleton]
    grind
  rw [eq,Finset.card_pair ne] at b
  have r := large (T:=either j k) size
  have l := union_size _ _ ne
  omega

end FortyCount425
end
