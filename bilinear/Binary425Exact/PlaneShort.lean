import Binary425Exact.PlaneLow
import Binary425Exact.Planes.Pairs17
import Binary425Exact.Planes.Pairs18
import Binary425Exact.Planes.Pairs19
import Binary425Exact.Planes.Pairs20
import Binary425Exact.Planes.Pairs21
import Binary425Exact.Planes.Pairs22
import Binary425Exact.Planes.Pairs23

/-!
# Forty-four cases after the two-equation test

The dimension-fourteen check removes 221 further representatives.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable section
namespace PlanePairs425
open Data Projection425

def fourteen : ℕ := 0x200000000004110000000000000020000000000000000000002000000000000000000000000001c1c7249000000000000ff00000003c001e807c03fe00007ac1e01a3b20055540000000400071009c00000491fffc7e3fcfba80000001e8fc7f8fff1000000000f003bffe3f00001ef800000000000000000000000000000000024410f8000011084ffda

theorem exclude_fourteen : Excluded level4 fourteen := by
  exact pairs1_excluded.join (
    pairs2_excluded.join (
    pairs3_excluded.join (
    pairs4_excluded.join (
    pairs5_excluded.join (
    pairs6_excluded.join (
    pairs7_excluded.join (
    pairs8_excluded.join (
    pairs9_excluded.join (
    pairs10_excluded.join (
    pairs11_excluded.join (
    pairs12_excluded.join (
    pairs13_excluded.join (
    pairs14_excluded.join (
    pairs15_excluded.join (
    pairs16_excluded.join (
    pairs17_excluded.join (
    pairs18_excluded.join (
    pairs19_excluded.join (
    pairs20_excluded.join (
    pairs21_excluded.join (
    pairs22_excluded.join (
    pairs23_excluded))))))))))))))))))))))

def shortList : List ℕ := low.filter fun i => !fourteen.testBit i

theorem shortList_size : shortList.length = 44 := by decide +kernel

theorem shortList_of_hit {I : Focus} (q : Hit I level4 1109) :
    ∃ i ∈ shortList, Chosen I (entry level4 i) := by
  obtain ⟨i,b,p⟩ := low_of_hit q
  have e : fourteen.testBit i = false :=
    Bool.eq_false_iff.mpr (fun h => exclude_fourteen i h p.possible)
  exact ⟨i,List.mem_filter.mpr ⟨b,by simp [e]⟩,p⟩

def ShortCases : Prop := ∀ i ∈ shortList, ¬ Possible (entry level4 i)

theorem short_iff : NoEight ↔ ShortCases := by
  rw [low_iff]
  constructor
  · intro h i m
    exact h i (List.mem_filter.mp m).1
  intro h i b p
  by_cases e : fourteen.testBit i = true
  · exact exclude_fourteen i e p
  exact h i (List.mem_filter.mpr ⟨b,by simp [e]⟩) p

end PlanePairs425
end
