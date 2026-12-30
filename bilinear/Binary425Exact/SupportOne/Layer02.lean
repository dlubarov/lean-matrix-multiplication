import Binary425Exact.SupportOne.Layer01

/-! Forced supports for the 110-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case1
open SupportTree425 SupportDecode425 SupportAction425

namespace Node08

def banned : ℕ := 0x2e83eb5af9c3ffbfffe03ff5658

def rows : List ℕ := [
  0x9, 0xd, 0xe, 0x13, 0x15, 0x16,
  0x17, 0x18, 0x1c, 0x29, 0x2a, 0x2c,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x4a49,0x6), (0x4b4947,0x21),
  (0x504f4c,0x9), (0x4a494544,0x544f),
  (0x4b493047,0x5f), (0x504f4c41403d,0x20),
  (0x4e4b4a490e0d090847,0x69), (0x4542403d,0x1f0e01),
  (0x4e4a4847443f,0x6d60), (0x490e0944,0x6157),
  (0x504f4d4b4a3048,0x4746), (0x4f4c4a130d090847,0x52463f),
  (0x4b4948470944,0x6d6c630e), (0x464342413e1c173d,0x605947),
  (0x4d45423e,0x6d6c6b521f), (0x4b490d0847,0x6c60570c),
  (0x480e0d090844,0x6c62), (0x4b490e0d0847,0x6d63620e),
  (0x50454241403d,0x1f0c0803), (0x4d48454442303e,0x6d62521f),
  (0x4944413e0e093d,0x574703), (0x4d484544422a3e,0x6d6c1f1e1c03),
  (0x46432a130d090842,0x6c463f1e1c08), (0x504d4c464342413e3d,0x60460c08)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node08

namespace Node09

def banned : ℕ := 0x2ebd7bdf83c7ff3ff7ff3d05488

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0xe, 0x13, 0x15,
  0x18, 0x1c, 0x29, 0x2a, 0x2b, 0x2c,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0x9), (0x4b4948464443,0x5c),
  (0x504f4c41403d,0x13), (0x4b494846441c16130d090843,0x5e),
  (0x4e4d4b4a49484746454443423f130d09083e,0x14), (0x4844,0x6c6b),
  (0x4a49484746440e0d43,0x6933), (0x461c43,0x6c65),
  (0x4f4e4a494544401c163f,0x4a07), (0x4f45130940,0x6e6957),
  (0x4e4d4a4845130d090844,0x4948), (0x4846441c43,0x6b65),
  (0x4b494846440d0843,0x6c57490c), (0x4e4d49130d090848,0xa05),
  (0x46450943,0x6d6b634b), (0x4b3f,0x6e0e0c06),
  (0x4b493047,0x493405), (0x4a49464443,0x4a490e05),
  (0x41403e,0x470501), (0x464543,0x4a480e0a),
  (0x4b4a0e49,0x6d6c6357), (0x46453043,0x4834160e0a07),
  (0x504d4b48464340,0x6d524705), (0x4b46444341403e,0x470c01),
  (0x504d4b484643411c163e,0x6d01), (0x4e4d49484140130d09083e,0x470a01)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node09

namespace Node10

def banned : ℕ := 0x3c03eb56f8ebffbc2bff7ff1752

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0xe, 0x13, 0x15,
  0x16, 0x17, 0x18, 0x1c, 0x29, 0x2a,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0xf), (0x504f4c41403d,0x2d),
  (0x504f4e4c4b4a49302b47,0x5f), (0x42073e,0x63330e06),
  (0x464442413f3d,0x4745), (0x41403f3d,0x6e61),
  (0x464341302b3e,0x6d01), (0x4b4947464442,0x5450),
  (0x47423f0d073e,0x57270c04), (0x4d4c4847454440302b08073f,0x462c),
  (0x504f4c4645090742,0x4533), (0x4b49484746444342,0x6c6b03),
  (0x4645444241403f093d,0x6361), (0x504c4b4a494745130e090744,0x473f33),
  (0x4645440942,0x6e63), (0x4643411c3e,0x6e6c666501),
  (0x504f4c4b49484744423e,0x6d6c), (0x504a48444241403f3e3d,0x626008),
  (0x464442413f1c1716153d,0x4641), (0x504e4c413f3d,0x524608),
  (0x4b494746441c1642,0x524d), (0x413f3e3d,0x6e4703),
  (0x4b4948474644432b2a42,0x62522e1c), (0x4b4a49474645440e0942,0x6157),
  (0x4b4a49474645444241403f0e093d,0x6e57), (0x4b49474541093e,0x635001),
  (0x4b49474645302b0943,0x6d6350), (0x4b4a4846450e0d090843,0x6b6160502c27),
  (0x4b4948474645442b2a09080743,0x6d63521c03)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node10

namespace Node11

def banned : ℕ := 0x3c07a936bcffd2fff3ff3ff15e0

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0xe, 0x13, 0x15,
  0x16, 0x17, 0x18, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0xf), (0x504d4c4a484140130e09083d,0x38),
  (0x504e4c45444140130e09083d,0x37), (0x41403f3e,0x6e01),
  (0x4e4c44130e090842,0xc03), (0x4d4c48130e090847,0xa05),
  (0x4e4b4a4947413f3d,0x6b54), (0x504f4e4d464544130e090843,0x6c0c),
  (0x4b4a4741400e0d3d,0x504527), (0x504e4d464443,0x61605b),
  (0x45434009073e,0x62611b), (0x464542414009073d,0x5b451b),
  (0x504f4e4d4b4a494846454443,0x6e6d46), (0x504f4e4d4b4a49130e090848,0x6b0a),
  (0x4b4947413f17153d,0x534d46), (0x403e,0x613a03),
  (0x4b4a4746450e0d090742,0x5b50271b), (0x42073e,0x634b1b0e0a02),
  (0x3f3d,0x540301), (0x4b4a494741403f0e3d,0x635756),
  (0x41403f3d,0x6e6105), (0x4b4a490e0848,0x6e6d6057),
  (0x464544090843,0x6e6d534b), (0x3e3d,0x610501),
  (0x41403e3d,0x6e5403), (0x4844420e0d3e,0x6d6c532704),
  (0x4645434241403e093d,0x63624b), (0x504f4e4d4b4a49484645444341403f3e,0x6d4601),
  (0x4f4a45130e0940,0x63615b5450), (0x4441400908073d,0x6e6b63561b02),
  (0x4a49413f3e0e0d3d,0x6e562703), (0x4543413f3e09073d,0x6e621b05),
  (0x4f4b4a494746454342403f3e,0x6d460e), (0x403d,0x3a050301),
  (0x470d3f,0x6357270e0c04), (0x44423f3d,0x5653450e01),
  (0x48473e3d,0x6260450e01), (0x413f3e3d,0x6e3a0503),
  (0x403f3e3d,0x61543a01), (0x464342413e3d,0x62615b45),
  (0x4b4947413f3d,0x56545045), (0x504e4d413f3e,0x626056530e01),
  (0x48474409073f,0x6d6b601b02), (0x4a49400e0d3d,0x56270301),
  (0x4b4947413f083d,0x6d636254500e), (0x4841400e0d083d,0x6e6c63622704),
  (0x45444309080742,0x6d6354533a1b), (0x4c48474442403f130e093e,0x6c6b6362560e),
  (0x504c4a484645432c2a130e090842,0x623a1c)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node11

namespace Node12

def banned : ℕ := 0xfe9bdb3eb9eb75be69edad75554

def rows : List ℕ := [
  0xd, 0xe, 0x13, 0x15, 0x16, 0x17,
  0x18, 0x1c, 0x1d, 0x22, 0x29, 0x2a,
  0x2b]

noncomputable def pairs : List PairCode := [
  (0x41,0x1), (0x403e,0x47),
  (0x41403d,0x2d), (0x41403f3d,0x6e),
  (0x41403f3e3d,0x54), (0x4e130e4a,0x534b463f0a08),
  (0x504f4c46432a1d1642,0x19), (0x4b,0xe0c0604),
  (0x4e4a,0x5f3c), (0x4e4d4a45,0x6226),
  (0x4b492218171547,0x1e14), (0x4d484544,0x3821),
  (0x4b494847464443221d1817161542,0x3616), (0x48221c44,0x5a362621),
  (0x4d2a1d1645,0x1614), (0x4e4d4a4645432a1d1642,0x623c),
  (0x4a4941403d,0x382c0604), (0x504f4e4c41403f0e3d,0x635f57)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node12

namespace Node13

def banned : ℕ := 0x2e83ebff83c7ff3ff7ff3d05488

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0xe, 0x15, 0x16,
  0x17, 0x18, 0x29, 0x2a08, 0x2b08, 0x2c,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0x9), (0x504f4c41403d,0x13),
  (0x4b4a4746450e0d090742,0x1b), (0x4b4a47,0x1606),
  (0x4f4e4a494544403f,0x4a07), (0x461643,0x6c65),
  (0x504f4e4b4a49,0x4847), (0x4f4a450e0d0840,0x6361),
  (0x504d4b484643413e,0x6d01), (0x4c4742403f0e0d083e,0x63140e),
  (0x4f4e4d4c4b4948464443,0x620e), (0x4b49484644171643,0x6259),
  (0x4e4d4a4745423f17163e,0x615914), (0x4f450d0840,0x6e6957),
  (0x4f4e4c4a4947454442,0x6e6d621403), (0x4c474009083f,0x4b330a06),
  (0x4844,0x6c6b625f), (0x41403f,0x470301),
  (0x4e4d4948,0x5f0a05), (0x504a47403f,0x47160a),
  (0x484744423f3e,0x6260494814), (0x4b4a49484645440e0943,0x605f574b),
  (0x4b484643,0x6c6b0c05), (0x4f4c4542,0x16140c0703),
  (0x4e4d4a181745,0x6c6b624a474241), (0x4c42400e083e,0x5733140c06),
  (0x4b49484746444342,0x6c6b4948140503), (0x484744423f18173e,0x62604a47424114),
  (0x4b4a474645444342,0x625f140a03)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node13

namespace Node14

def banned : ℕ := 0x2e85ebffbff1ceacc7ff7b8544a

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0x13, 0x15, 0x16,
  0x17, 0x18, 0x1d07, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x4b4947,0x5), (0x464442,0xa),
  (0x4b4947413f3d,0x13), (0x49474442,0xc03),
  (0x504e4c464442,0x1708), (0x4a49484745444342,0x6160),
  (0x504f4e4d4b4a49484645444341403f3e,0x6d01), (0x4b4a47464542,0x312d),
  (0x4e4c4947,0x170906), (0x504947464442,0x90806),
  (0x47423f0d083e,0x6b570c), (0x46432a42,0x6c1c),
  (0x4d48430908073e,0x63623a), (0x3e,0x6e3a03),
  (0x461643,0x6c6535), (0x4c4742403f130d073e,0x633f0e08),
  (0x41403f3e,0x6e2d01), (0x46451d1642,0x352e06),
  (0x4b44423f3e,0x612d0c), (0x4b4947403f,0x3a2d09),
  (0x4a474645443f3e,0x61310c), (0x4b4a4746450d0842,0x6c60572d0c),
  (0x464443,0x622e0e06), (0x50184f,0x696559),
  (0x4d431d3e,0x6d6b653906), (0x4d48451d44,0x6e6d6c653e2e),
  (0x49474442403e,0x613a0c09), (0x4b4947403f3e,0x6e2d0903),
  (0x4e4c4947464443,0x622e170e09), (0x4c4742403f0908073e,0x635e170e),
  (0x504f4c,0x3e311709), (0x4f4e464442,0x3e310908),
  (0x4d4309073e,0x6e6c332e), (0x504f0d084c,0x6c60573e170c09),
  (0x4b4a411d40,0x6e6b656260060301), (0x4e4a47423f3e,0x6c69605e3e),
  (0x4e4c49474442,0x170e0903), (0x46454441403f,0x3e392e2d0e01),
  (0x49484643423f3e,0x60310c), (0x46454409080742,0x6e6b69633e),
  (0x4b4a4841401d183e,0x615e593e390e01), (0x4a4948454443403f3e,0x6e6c6b3109)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node14

end Support425.Case1
