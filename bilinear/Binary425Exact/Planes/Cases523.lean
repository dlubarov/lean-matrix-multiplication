import Binary425Exact.PlaneBranches
import Binary425Exact.PlaneSeeds

set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 16384
namespace PlanePairs425.Data

/-! The patterns whose schedules have a zero field use branching. -/

def schedule523 : PatternTest := ⟨[0x8,0x10,0x80,0x800,0x10000],0x40000100251045000000a200a082000208000080400000001000040000100200000000200000820000080000000800000400001,[0x8008,0x20010,0x80,0x4800,0x30000],0x3a47221d52090f148887c0824598b242cd20a1742890ba082838e4821e48090f14088740824830c5841860c20c28a10608303a47021d50090e98088780824598b042cd00a1658090b8082838e0821e08090f04088782044⟩

def cases523 : List (ℕ × List Step) := [
   (28,[
      ⟨0x46083a,[(((1,8),(6,16)),0x108000008008822),
        (((1,8),(7,24)),0x188000008008822)]⟩]),
   (29,[
      ⟨0x46145a,[(((1,8),(6,16)),0x108000008008822),
        (((1,8),(7,24)),0x188000008008822)]⟩]),
   (30,[
      ⟨0x464826,[(((1,8),(6,16)),0x108000008008822),
        (((1,8),(7,24)),0x188000008008822)]⟩]),
   (31,[
      ⟨0x461646,[(((1,8),(6,16)),0x108000008008822),
        (((1,8),(7,24)),0x188000008008822)]⟩])]

theorem cases523_checked : branchCheck (entry level4 523) schedule523 cases523 = true :=
  by decide +kernel

theorem cases523_excluded : Excluded level4 (labelsOf [523]) := by
  apply excluded_of
  intro j mem
  simp only [List.mem_singleton] at mem
  subst j
  exact branchCheck_sound cases523_checked

end PlanePairs425.Data
