import Binary425Exact.PlaneRemaining
import Binary425Exact.Planes.Parity20
import Binary425Exact.Planes.Cases523
import Binary425Exact.Planes.Cases524
import Binary425Exact.Planes.Cases542
import Binary425Exact.Planes.Cases543
import Binary425Exact.Planes.Cases591
import Binary425Exact.Planes.Cases592

/-!
# Exclusion of the 480 prefixes of dimension fifteen

All but six prefixes use empty candidate lists for all 32 patterns.
For the other six prefixes, 55 individual patterns require branching.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
noncomputable section
namespace PlanePairs425
open Data Projection425

def fifteen : ℕ := 0x793822000044501c00e000000000000003f8800782543200000000ea2051001e0003fe3e18db601f80fffffff00fffffffc3ffe07f83fc00ffff851e1fe5c45ffaaabfffffffbfff8eff63fffffb6e0000000000003ffffffe1703800000001fffffff0ffc0000000fffe1000120000022280000000000000003fffffdbbef03ffffeef7b0000

theorem exclude_fifteen : Excluded level4 fifteen := by
  exact parity1_excluded.join (
    parity2_excluded.join (
    parity3_excluded.join (
    parity4_excluded.join (
    parity5_excluded.join (
    parity6_excluded.join (
    parity7_excluded.join (
    parity8_excluded.join (
    parity9_excluded.join (
    parity10_excluded.join (
    parity11_excluded.join (
    parity12_excluded.join (
    parity13_excluded.join (
    parity14_excluded.join (
    parity15_excluded.join (
    parity16_excluded.join (
    parity17_excluded.join (
    parity18_excluded.join (
    parity19_excluded.join (
    parity20_excluded.join (
    cases523_excluded.join (
    cases524_excluded.join (
    cases542_excluded.join (
    cases543_excluded.join (
    cases591_excluded.join (
    cases592_excluded)))))))))))))))))))))))))

def low : List ℕ := rest.filter fun i => !fifteen.testBit i

theorem low_size : low.length = 265 := by decide +kernel

theorem low_of_hit {I : Focus} (q : Hit I level4 1109) :
    ∃ i ∈ low, Chosen I (entry level4 i) := by
  obtain ⟨i,b,p⟩ := rest_of_hit q
  have e : fifteen.testBit i = false :=
    Bool.eq_false_iff.mpr (fun h => exclude_fifteen i h p.possible)
  exact ⟨i,List.mem_filter.mpr ⟨b,by simp [e]⟩,p⟩

def LowCases : Prop := ∀ i ∈ low, ¬ Possible (entry level4 i)

theorem low_iff : NoEight ↔ LowCases := by
  rw [remaining_iff]
  constructor
  · intro h i m
    exact h i (List.mem_filter.mp m).1
  intro h i b p
  by_cases e : fifteen.testBit i = true
  · exact exclude_fifteen i e p
  exact h i (List.mem_filter.mpr ⟨b,by simp [e]⟩) p

end PlanePairs425
end
