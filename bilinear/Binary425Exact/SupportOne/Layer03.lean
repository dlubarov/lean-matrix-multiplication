import Binary425Exact.SupportOne.Layer02

/-! Forced supports for the 110-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case1
open SupportTree425 SupportDecode425 SupportAction425

namespace Node15

def banned : ℕ := 0x3e85ebff3ffadafff7b03705168

def rows : List ℕ := [
  0x807, 0x9, 0xd, 0x13, 0x1507, 0x1607,
  0x1707, 0x18, 0x1c, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x4b4947,0x5), (0x504f2c4c,0x4c),
  (0x504f4e4947,0x3d), (0x504e4d4b49130d090848,0x3f),
  (0x504f4d4c4b4a48090847,0x4b), (0x470d3f,0x63570e0c),
  (0x50184f,0x6559), (0x4b4947413f3d,0x2013),
  (0x504f4e49181747,0x3a3735), (0x464542414009073d,0x1b1813),
  (0x504f4c4b4a474645090742,0x23201b), (0x4b4948464443413f2b2a293e,0x6d1210),
  (0x504f4d4c46454342,0x6c1403), (0x4b4948464443413f3e,0x601f01),
  (0x504f4d4c4a4948454442403f3e,0x6d621f14), (0x4645,0x6e6d6b620302),
  (0x4b491c1748,0x5e590e), (0x46441c1643,0x62231e1d0e),
  (0x4b481c1747,0x5e590c), (0x46454441403f,0x370e0201),
  (0x4b4a481c181747,0x6b650e), (0x4e4d4c4943423f,0x6e6b601402),
  (0x464342413e16153d,0x605e591211), (0x504f4d4c464543090742,0x6c371f1b0302),
  (0x4b4a49464544414018173f,0x350c0201), (0x4d4c4342,0x61605e1402),
  (0x41403e3d,0x6e1303), (0x4b49473e3d,0x611301),
  (0x4b4948464443,0x6160201f), (0x4b4947403f3e,0x6e2003),
  (0x48474645443f,0x6e6260370302), (0x4b4a484741403e3d,0x6d6c130e03),
  (0x4a4948454443403f3e,0x6e6c6b1f02), (0x4b4948464443413f1c163e,0x6023201e1d01),
  (0x504f4d4c4645434241403e3d,0x6e6c1413), (0x504f4e4d4b4a494846454443,0x6e6d23201f),
  (0x504f4d4c4b4a48474645434241403e3d,0x6d14130e)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node15

namespace Node16

def banned : ℕ := 0x3ebff3ff3ffa4e98c5947ff414a

def rows : List ℕ := [
  0x807, 0x9, 0xd, 0x13, 0x15, 0x16,
  0x17, 0x18, 0x29, 0x2a, 0x2b, 0x2c,
  0x3107]

noncomputable def pairs : List PairCode := [
  (0x50184f,0x65), (0x4b4947464442413f3d,0xa),
  (0x4b4948464443413f3e,0x1), (0x4b4847464342413e3d,0xc),
  (0x504f4a4948454443403f3e,0x6d), (0x504f4645,0x6c0603),
  (0x504f4b4a,0x6b0605), (0x4b4a4645,0x6c6b0503),
  (0x464342413e16153d,0x2f2a29), (0x4b4a4746454241403d,0x3d3c3a),
  (0x4a49484745444342,0x3d3c0d0b), (0x4b494846444341403d,0x3a0d0b),
  (0x4b4947413f3d,0x262220), (0x504f4c4a4945433f3e,0x2f2e2322),
  (0x4d4c4342,0x2f2e0d06), (0x4d4c43161542,0x322d2a290d06),
  (0x464342413e312a3d,0x6c322d1e1c03), (0x413f3d,0x200d05),
  (0x464342,0x322e0b03), (0x4b4947,0x26220d05),
  (0x4e4c4947,0x23220b06), (0x504f4d4c46454342,0x6c2f2e0d03),
  (0x504f4e4c4b4a4947,0x6b23220b05), (0x4b4947413f09073d,0x39332e262006),
  (0x484744423f312a17153e,0x6c3223201d1c03), (0x4a49464542403117153f,0x4c3c3a321e1d0b),
  (0x504d4c4b4847464342413e3d,0x322f0b08), (0x504e4c4b4947464442413f3d,0x26230d08),
  (0x504d4c4b4847464342413e16153d,0x2e2d2a290b08), (0x504e4c4b4947464442413f17153d,0x22201e1d0d08),
  (0x403f,0x3a2d0b05), (0x464342413e09073d,0x3933322d2206),
  (0x484744423f09073e,0x3933322606), (0x504d4c4b4847413e3d,0x2f2e0803),
  (0x504e4c464442413f3d,0x23220805), (0x4b4947413f3117153d,0x4c3d321e1d0b),
  (0x484744423f3117153e,0x4c3d2e201e1d0b), (0x504e4c464442413f17153d,0x26201e1d0805)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node16

namespace Node17

def banned : ℕ := 0x2e836bff83c7ff3ff3ff7c85482

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0xe, 0x15, 0x16,
  0x17, 0x18, 0x29, 0x2a, 0x2b, 0x2c,
  0x3007]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0x9), (0x504f4c41403d,0x13),
  (0x461643,0x6c65), (0x4645090742,0x6933),
  (0x504e18174c,0x42410a), (0x4b4a47464542,0x1504),
  (0x4b49484644171643,0x6259), (0x4b4a4746450e0d090742,0x5c27),
  (0x504f4e4b4a49,0x4847), (0x3f3e,0x610503),
  (0x3e,0x6e0703), (0x464542,0x1606),
  (0x4d48433e,0x6d0e07), (0x504f4e4b4a4946454441403f,0x4a0e01),
  (0x504e4d45444342413f3e,0x601601), (0x4e4d44433f3e,0x600c05),
  (0x504f4e46454441403f,0x490c01), (0x41403f,0x470301),
  (0x504f4e4b4a4941403f,0x480301), (0x4c42400e083e,0x57330c06),
  (0x504d4a4847454342413e,0x6d1501), (0x4b4a49,0x4a490e0c),
  (0x4f4b4a49484440,0x6d60480a), (0x4443,0x625f0a03),
  (0x4f4d464342403e,0x6049160c), (0x4c4742403f0e0d083e,0x63270e04),
  (0x4f4e4d4b49484746444342403f3e,0x6d4a150e), (0x4843,0x6c6b0a03),
  (0x464544,0x4a480e03), (0x4b4947,0x4a4916150705),
  (0x4645181744,0x494742410e03), (0x4b4a49464544,0x49480c03),
  (0x4b4a494645181744,0x4a4742410c03), (0x3f,0x6e610705),
  (0x945,0x6e69634b), (0x464442,0x4a48160a07),
  (0x464543,0x625f4a480e0a), (0x464342,0x625f4a48160703),
  (0x481643,0x6e6d69650a03), (0x4f4c4542,0x160c0703),
  (0x46443042,0x5f48340a), (0x50454241,0x160c0501),
  (0x46302a1643,0x6562481c03), (0x4f450e0940,0x6e6b695f574b480a),
  (0x4b4947464442,0x4948150a05), (0x504a47454241,0x150e0701),
  (0x4d4845302a1644,0x6e6d65624a1c03), (0x4b4a494846454443,0x6c6b49480c0a),
  (0x4b49484746444342,0x6c6b4948150503), (0x4b49484430171642,0x59483403),
  (0x4f4c4b4a49443043,0x624934160703), (0x4d4c45424018163e,0x615c5947424116),
  (0x4f4c4a474644302a42,0x6c624a1c150503)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node17

namespace Node18

def banned : ℕ := 0x2e836bffbff5c43ff3ff7c85482

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0xe, 0x15, 0x16,
  0x17, 0x18, 0x29, 0x2a07, 0x2b, 0x2c,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x504e4c,0xa), (0x504f4c,0x3e09),
  (0x504e4c464442,0x1607), (0x4c42400e083e,0x57330c06),
  (0x4b4947413f17153d,0x1211), (0x4b49484644171643,0x6259),
  (0x4b4a4746450e0d090742,0x5c27), (0x504e4c4b4947464442,0x1505),
  (0x504f4e4d4b4a494846454443,0x6e6d), (0x41403f,0x3a0301),
  (0x4c4742403f0e0d083e,0x63270e04), (0x4c424009073e,0x6c603306),
  (0x504f4e4b4a4941403f,0x39380301), (0x4b4a4946454441403f,0x3a380c01),
  (0x504f4e4b4a49,0x3a3938), (0x504f4e46454441403f,0x390c01),
  (0x46454441403f,0x3e390e01), (0x464443,0x625f0e0706),
  (0x50494846171641,0x5f59060401), (0x464544414018173f,0x3a3836350e01),
  (0x504c4a4644412c0908073f,0x69636140390e01), (0x4f4e4d4c4b4948454341403f,0x625c3901),
  (0x4e4c,0xe0c09), (0x41403d,0x3a1309),
  (0x504f4e,0x3e0e0c), (0x504f4e464544,0x3a390c03),
  (0x4e4a422c083e,0x6340330e0906), (0x504e4d464443413f3e,0x600601),
  (0x3f3e,0x610503), (0x504a474644302b181742,0x6b36352809),
  (0x4d4309073e,0x6e6c3316), (0x4645090742,0x693e3a33),
  (0x4644171643,0x61605c590e0706), (0x4b4948464443,0x61605f5c),
  (0x4b4a49464544,0x380c03), (0x46452c090742,0x5c403a3309),
  (0x504f4e4b4a49464544,0x3e380e03), (0x504947464442413f3e,0x6115060401),
  (0x504f4e4b4a494645181744,0x3a3936350e03), (0x413e,0x6e3a090501),
  (0x403f,0x3a090705), (0x4e4c4947,0x1615090604),
  (0x46450842,0x6d6963623a330e), (0x504d4643,0x6c693a390c09),
  (0x403f3e3d,0x613a130701), (0x4643090742,0x69625f3933070603),
  (0x4e4d49474342,0x61601504), (0x504947464442,0x1509070604),
  (0x4d48430908073e,0x63623a3807), (0x4f4d4a484509080743,0x6d635c380e0903),
  (0x504b4a494818171646,0x6b650903), (0x4c48442c0e0d090740,0x6d69604027150904),
  (0x4a4948454443403f3e,0x6e6c6b0904), (0x4f4d4c4b4a4946444342,0x6c6938160603),
  (0x4f4d4c4b4a4948464443423e,0x6d3e39160e)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node18

namespace Node19

def banned : ℕ := 0x2e83ebffbff5c83ff7503ff5488

def rows : List ℕ := [
  0x7, 0x8, 0x9, 0xe, 0x15, 0x16,
  0x17, 0x18, 0x29, 0x2a, 0x2b0d, 0x2c,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x504e4c,0x240a), (0x504d16154c,0x590c),
  (0x504d4c4b4847,0x5f07), (0x4b4947413f3d,0x2220),
  (0x4e4c4a47402c0e0d3f,0x40330906), (0x504f4e4b4a49,0x3a39),
  (0x4c4742403f0908073e,0x631b0e02), (0x504d4c4b4847464342,0x6203),
  (0x464342413e16153d,0x6059), (0x403e3d,0x6e0501),
  (0x504d4c464342413e0d083d,0x6c57), (0x4e4c494744423f3d,0x1f0e01),
  (0x504d4c464342413e3d,0x600c), (0x4f4d4c4a4847454342403e3d,0x6d0201),
  (0x4c474009083f,0x4b330a06), (0x41403f,0x3a0301),
  (0x464342413e3d,0x62615f), (0x504f4c,0x3e2409),
  (0x4a494544,0x370a05), (0x4c4742403f0e0d083e,0x63371f0e),
  (0x413e3d,0x610703), (0x464342413e303d,0x6261363407),
  (0x4b4a4746450e0d090742,0x24201b), (0x403f3e3d,0x613a0701),
  (0x504f4e4947,0x3e2206), (0x4f4a,0x6b695f0a09),
  (0x4c464342413e2c1816153d,0x656040), (0x504f4d4c4645434241403e3d,0x6e6c69),
  (0x2c0945,0x6e634b4009), (0x47423f0d073e,0x574b1b0c0a02),
  (0x504b4544414018173d,0x3a36352005), (0x504f4d4c4a49484645434241403e3d,0x6d220e05),
  (0x40,0x6e6109), (0x4f2c08074a,0x4b403e371f1b02),
  (0x4e4a4847443f,0x6d603937), (0x4e490e0d0844,0x6e633705),
  (0x470d3f,0x6357330e0c06), (0x4f450d0840,0x6e6957),
  (0x4f4d4c4a4847,0x6b690605), (0x4645434241403e3d,0x6d6b690e0a09),
  (0x4b4947413f17153d,0x241f1e1d), (0x464342413e302a3d,0x6c615f1e1c03),
  (0x4b49474442413f3d,0x241f0e0603), (0x504f4c46454241403d,0x3937221f0602),
  (0x504e4d464443413f3e,0x60221f0601), (0x4f4d4c4a4818161547,0x6e6d6c650605),
  (0x50494745444018173f,0x3a36352205), (0x4e4944413f3e0e0d083d,0x633a3703),
  (0x504e4d464443413f17153e,0x6024201e1d0601), (0x504947454442403f0e0d09083d,0x6d6962614b1f0a0901),
  (0x4b4948464443413f0e0d09083e,0x6b604b1f0a090701), (0x3f3e,0x61200503),
  (0x403f3d,0x6e61200301), (0x413f3d,0x200705),
  (0x4b4a0847,0x6d6963623a330e), (0x4e490e0d3f,0x6e6b615f3322),
  (0x504641403e3d,0x6e0c0602), (0x4e4c4a161540,0x6d6c69615f5924),
  (0x494744423f3d,0x241f0c0901), (0x4f4945443e3d,0x6b69615f3701),
  (0x4d302a0e0d090845,0x6b694b3e1e1c0a03), (0x504e4c464442413f3d,0x221f0502),
  (0x504b46454418171643,0x6c651e1d0905), (0x4e4944403e0e0d083d,0x633701),
  (0x4b4a4746452c0e0d090742,0x69403e201b09), (0x4b49484746444342413f3e3d,0x6e6c6b3a37)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node19

namespace Node20

def banned : ℕ := 0x2e85e91ebff3ffacc7ff7b8544a

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0x13, 0x15, 0x16,
  0x17, 0x18, 0x1c08, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x464542,0x2e06), (0x4b4947,0x5605),
  (0x504f2c4c,0x6940), (0x4b4a47464542,0x312d),
  (0x47423f0d073e,0x574b0c0a), (0x4c4742403f130d073e,0x633f0e08),
  (0x504f4c4b4a4746454241403d,0x1713), (0x504f4e4d4b4a49484645444341403f3e,0x6d01),
  (0x3e,0x6e5403), (0x504f4d464543,0x61605e),
  (0x49440d083f,0x6e6b57), (0x484308073e,0x6e6c4b),
  (0x4543,0x620603), (0x464342,0x622e03),
  (0x4645090742,0x6933), (0x41403d,0x2d1309),
  (0x504f4c,0x311709), (0x413f3d,0x541305),
  (0x41403f3e,0x6e2d01), (0x504e4c464442,0x521708),
  (0x4b4a4746454241403d,0x311309), (0x4b4a1c18171647,0x2a2906),
  (0x403e,0x610903), (0x4b4947413f3d,0x565413),
  (0x47423f0d083e,0x6b57530c), (0x461643,0x6c65524d),
  (0x470d3f,0x6357330e0c06), (0x4d2a45,0x692e1c03),
  (0x45444309080742,0x6d635453), (0x403f,0x542d0905),
  (0x4542,0x2e0e0a03), (0x464543,0x620e0a),
  (0x4b4a4746450d0842,0x6c60572d0c), (0x4a4948454443403f3e,0x6e6c6b3109),
  (0x462a1c44,0x65521c0a), (0x46441c1642,0x524d0a),
  (0x4b480d0847,0x6c6261572e2d), (0x504f18164d,0x590e0a),
  (0x4f45130940,0x6e6957543f3117), (0x4a484543403e,0x600c09),
  (0x504f4e464544,0x52312e0c03), (0x40,0x6e615409),
  (0x2a1c44,0x65521c0e0603), (0x4645441c42,0x6c65620e),
  (0x4d4c48474342,0x625e2d170e0905), (0x4b494744083f,0x6b6361332d),
  (0x4b44421c163e,0x6e54524d0c05), (0x4d48430908073e,0x63625452),
  (0x504a484342403e,0x602e0803), (0x4a474645443f3e,0x615653310c),
  (0x4a49480d090747,0x6d6c636157310c), (0x5049484746401c3e,0x6b65610806),
  (0x4e4d4c494847444342,0x6e6d1709), (0x4f4e4b4a47454441403d,0x521308),
  (0x504f4e4d49464544433f,0x6d62600e), (0x504f4e46451c18171644,0x522d2a290c03),
  (0x413e,0x6e54090501), (0x413e3d,0x612d1303),
  (0x403f3d,0x6e61130301), (0x41403f,0x542d0301),
  (0x4f4c4542,0x312e170c0803), (0x48080743,0x6c544b03),
  (0x41403f3d,0x6e61130905), (0x4b4947403f,0x56542d09),
  (0x470d09073f,0x6963572e0e0c), (0x49484643423f3e,0x605654310c),
  (0x5046454341403d,0x622d130c08), (0x4d4c48474544403f,0x5e565317),
  (0x4a49484745444342,0x61605453), (0x4b4a48414018163e,0x615e590e01),
  (0x4b4a484645441c42,0x6c65616005), (0x4b4947464442403f,0x532d0a09),
  (0x4d48432a0908073e,0x6c63542e1c03), (0x4b4a4841400d083e,0x6c6257310e0c01),
  (0x4b4947464442413f3d,0x53130a), (0x504e4c4b494746441c1642,0x54534d170805)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node20

namespace Node21

def banned : ℕ := 0x3c05e91ebffb8eb4c7ff7ff154a

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0x13, 0x1508, 0x16,
  0x17, 0x1808, 0x1d, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x4b4a47414009073d,0x33), (0x504f2c4c,0x6664),
  (0x4b4a47464542,0x302d), (0x47423f0d073e,0x574b0c0a),
  (0x4b4947413f3d,0x5654), (0x504e4c464442,0x5208),
  (0x504f4d4c4645432c2a42,0x621c), (0x504f4c4b4a4746454241403d,0x3b3a),
  (0x504f4e4d4b4a49484645444341403f3e,0x6d01), (0x41403f3d,0x6e6105),
  (0x4c4742403f130d073e,0x633f0e08), (0x4b4a48474645434241403e08073d,0x6e6c4b),
  (0x4b4a49474645444241403f0d083d,0x6e6b57), (0x504f4e4c4b4a494741403f3d,0x6e6b615e),
  (0x413f3d,0x540f05), (0x4e4c49474442,0x56520e03),
  (0x504f4e4c4b4a4947,0x6b5e05), (0x494744423f3d,0x530c01),
  (0x4b4947413f17153d,0x53524d), (0x403e,0x613a03),
  (0x4d2c2a45,0x3b2e1c03), (0x4b4a4841403e,0x6260390e01),
  (0x46454409080742,0x6e6b6356), (0x4d4c474542403f0d083e,0x6d605e57560c),
  (0x4b4a474543413e3d,0x62612e), (0x504e4c4b4947464442413f17153d,0x534d08),
  (0x504f4e4c4b4a49474645444241403f1d183d,0x6d60590e), (0x504f4e4c4645440d0842,0x615e57),
  (0x4d4c474542403f2c2a0908073e,0x635e522e1c0e03), (0x41403d,0x3a2d0f),
  (0x464442413f17153d,0x54524d0a05), (0x464442413f0908073d,0x6d6362530e0a05),
  (0x4b4a49474645440d0842,0x6b615705), (0x3e,0x6e543a0f03),
  (0x3f3d,0x540301), (0x413e,0x6e543a0501),
  (0x403f3d,0x6e610f0301), (0x403f3e,0x6e2d0f0503),
  (0x504f4c,0x3b300f), (0x41403e3d,0x6e542d03),
  (0x41403f3e,0x6e2d01), (0x504f1d164c,0x3a3935300f),
  (0x504f4d1d4c,0x66654d300e0a), (0x4643411d3e,0x6e6c666554524d390501),
  (0x4a4948403f3e,0x6d6c2e0e03), (0x464442413f3d,0x56530a05),
  (0x4f130d09074a,0x544b3f3b30), (0x48474342403f,0x6160543a300a),
  (0x4645441d171542,0x6c6665620e), (0x4b4a494741403f3d,0x6d6c62600e0c),
  (0x4f4541403f13093d,0x6e573f3b05), (0x4b49474644423f3e,0x61532d0a03),
  (0x504f4c464342403f3e,0x6e623b2e2d0f05), (0x4b4947464442413f3d,0x530f0a),
  (0x504f4e4d494847464543,0x6b62300e), (0x504f4e4c494847464543,0x6b61605e0a),
  (0x4d4c48474544402c2b3f,0x6b53392a2805), (0x4645434241403e08073d,0x6d564b2e2d0e),
  (0x4e4d4947432c2a1d1842,0x6c5954531c03), (0x4645434241403e2c2a093d,0x6c63524b2d1c03),
  (0x504f4e4c4b4a49474645444241403f0908073d,0x63615e56)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node21

end Support425.Case1
