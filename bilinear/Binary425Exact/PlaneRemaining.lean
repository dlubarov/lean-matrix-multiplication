import Binary425Exact.Planes.FullLast

/-!
# Exclusion of 364 four-rectangle prefixes

For 361 of the prefixes four additional private functionals cannot
fit in the annihilator. Three prefixes require explicit row or
column obstructions after at most two further choices.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable section
namespace PlanePairs425
open Data Projection425

def removed : ℕ := 0x1dfffffff86c3ccffffbbafe3ff1fdffffffffffffc077ff87d8bcdffffffff15dfaeffe1fffc000000000fe07f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fedfffffddd7fffffffffffffffc0000000000000000000000000

theorem excluded : Excluded level4 removed := by
  exact full1_excluded.join (
    full2_excluded.join (
    full3_excluded.join (
    full4_excluded.join (
    full5_excluded.join (
    full6_excluded.join (
    full7_excluded.join (
    full8_excluded.join (
    full9_excluded.join (
    full10_excluded.join (
    full11_excluded.join (
    full12_excluded.join (
    special1104_excluded.join (
    special1107_excluded.join (
    special1108_excluded))))))))))))))

def rest : List ℕ := (List.range 1109).filter fun i => !removed.testBit i

theorem size : rest.length = 745 := by decide +kernel

theorem rest_of_hit {I : Focus} (q : Hit I level4 1109) :
    ∃ i ∈ rest, Chosen I (entry level4 i) := by
  obtain ⟨i,b,p⟩ := q
  have e : removed.testBit i = false :=
    Bool.eq_false_iff.mpr (fun h => excluded i h p.possible)
  exact ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr b,by simp [e]⟩,p⟩

def Remaining : Prop := ∀ i ∈ rest, ¬ Possible (entry level4 i)

theorem remaining_iff : NoEight ↔ Remaining := by
  rw [seeds_iff]
  constructor
  · intro h i m
    exact h i (List.mem_range.mp (List.mem_filter.mp m).1)
  intro h i b p
  by_cases e : removed.testBit i = true
  · exact excluded i e p
  exact h i (List.mem_filter.mpr ⟨List.mem_range.mpr b,by simp [e]⟩) p

end PlanePairs425
end
