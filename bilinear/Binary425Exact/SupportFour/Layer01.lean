import Binary425Exact.SupportDecode
import Binary425Exact.SupportMoves

/-! Forced supports for the 112-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case4
open SupportTree425 SupportDecode425 SupportAction425

namespace Node01

def banned : ℕ := 0x31affc651aa0eeeffcffdffd0842

def rows : List ℕ := [
  0xd, 0xe, 0x13, 0x15, 0x16, 0x17,
  0x29, 0x2a, 0x2b, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x4f40,0x3d), (0x4f080740,0x39),
  (0x46454341403e,0x45), (0x4b4a4917080747,0x67),
  (0x4b4a4948474645444342,0x52), (0x3f,0x6c0f05),
  (0x4342,0x1006), (0x4a45080740,0xb04),
  (0x4b4746424108073d,0xe01), (0x43073e,0x6535),
  (0x80745,0xd06), (0x46080742,0x1003),
  (0x4f130e40,0x55490a08), (0x46312a1645,0x6f551e03),
  (0x4f0940,0x70583510), (0x494844433f3e,0xe04),
  (0x4e4936170e3f,0x6c5a3529), (0x490e3f,0x6b6a584b35290604),
  (0x4f090840,0x6b655406), (0x4f0e0940,0x6f4b290e),
  (0x36170e0d4e,0x6c655a5958544b47), (0x4645444241403f08073d,0x706b0b01),
  (0x40,0xf0d0b), (0x4b47,0x100e05),
  (0x490e0d3f,0x706f65595447100e), (0x4f0e0d090840,0x6a594704),
  (0x464543413f3d,0x6c0f0d01), (0x4e4c4b474117153f,0x54504f474443),
  (0x4b49484744423f3e,0x60504)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node01

namespace Node02

def banned : ℕ := 0x31affc651aa0196ffcffdffd0842

def rows : List ℕ := [
  0xd, 0x13, 0x15, 0x16, 0x17, 0x18,
  0x29, 0x2a, 0x2b, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x46454341403e,0x45), (0x4b4a4948474645444342,0x52),
  (0x4f40,0x3f3e), (0x4342,0x1006),
  (0x464543,0xd03), (0x4b36174a,0x5a54470f),
  (0x4b362b174a,0x584b2a05), (0x4b4a491747,0x6738),
  (0x4645171644,0x55504f), (0x494844433f3e,0xe04),
  (0x4f4e4a49403f,0x6b6a), (0x4e4936170e3f,0x6c5a3529),
  (0x4e362b170e0d3f,0x6559402a), (0x43073e,0x6535),
  (0x4e0e40,0x584b35290d0b), (0x4e49400e0d3f,0x655954470d0b),
  (0x4c49484443403f133e,0x3529100a0804), (0x4c494847444340130d3e,0x65590e0a0806),
  (0x4c1340,0x3529100e0a08), (0x4b4936170e47,0x706f5a403b3a3529),
  (0x4b362b170e0d47,0x706f6c65593b3a2a), (0x4b49484746444342413f3e0e0d09073d,0x6a5947403e01),
  (0x45430942,0x7058403b350d), (0x454443090742,0x706c65543b0d),
  (0x4d312a160943,0x403e3a351e), (0x4a484543400e0d09073e,0x6f6c59473a0b),
  (0x4b4847464342413e0e093d,0x6c6a4b3e2901), (0x403f,0x6c0d0b05),
  (0x4936173f,0x6c5a584b400f), (0x464543403f,0x6c0b0503),
  (0x4f4645311640,0x6a504e3f0d), (0x4e4a474443424140362c2a17153f,0x5544421e0b03),
  (0x40,0x400f0d0b), (0x4643,0x403f3b0603),
  (0x430942,0x70583f3506), (0x46440943,0x6c6b583f3503),
  (0x45444342,0x706c6b0d06), (0x43090742,0x6b65543b10),
  (0x4c43421340,0x35290e0a0806), (0x4f43420940,0x70583e3506),
  (0x464543413d,0x400d0501), (0x4c47434240130d3f,0x6559100a0804),
  (0x4f4e4a4943424009073f,0x6a65543b10), (0x4a46454443363117160e42,0x705a504e403b35290d),
  (0x4b484645434140312c16150e3e,0x6f5a4442403a35290b), (0x4f4e4a4847444342403e36312c1716153d,0x6a44423f01),
  (0x413d,0x40050301), (0x4540,0x3f3b0f0b06),
  (0x4a45,0x3e3a0f0d04), (0x4544,0x706c6b100d),
  (0x4b1847,0x38100e05), (0x46311645,0x6a504e3e0d),
  (0x46090743,0x6b6554403f03), (0x46454340,0x400f0b03),
  (0x4b474642,0x3e3a0e0503), (0x46312a1645,0x6f553a1e03),
  (0x4b47431842,0x380e0605), (0x4e45180940,0x6f583a38350e0b06),
  (0x4644090742,0x706c65543b03), (0x45312c0e40,0x6f5a4943423e35290e),
  (0x4e4b47180e3f,0x6c584b383529100e), (0x4c47400e0d3f,0x655955490604),
  (0x464543413f3d,0x6c0f0d01), (0x4f49400e0d3f,0x706f65595447100e),
  (0x50474118150e3f,0x67504f44433b3a35290a09), (0x4645444241403f3d,0x706b3f3b0b01),
  (0x494645434036173f,0x6c5a584b0b03), (0x49464543362b1740,0x5447402a0b03),
  (0x494645434136173d,0x5a584b400d01), (0x45434241403f093d,0x706c583b350b0301),
  (0x4b474642410e093d,0x6f4b403a2901), (0x4f4d464340312a163e,0x6b543a1e03),
  (0x4f49484443403f0e3e,0x706f584b35291004), (0x4b49484744433f183e,0x38100504),
  (0x504f41362c2b29181540,0x6754471e120a0906040301), (0x49464543413f362b173d,0x6c54472a0d01),
  (0x4544434241403f09073d,0x706554403b0b0301), (0x4f46454443423118171640,0x6f67504e403b0d),
  (0x4b474645424140312c0e3d,0x6f5a494342403a352901), (0x4d4743412b2a29171509073e,0x6a65504f43423a120501),
  (0x4a47464541312c2a2916150e0d40,0x6f6c6559493a2a1201), (0x4f494847444342403f3e36312c1716153d,0x6b44423e01)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node02

namespace Node03

def banned : ℕ := 0x31affc651aa0ffeffc531ffd0842

def rows : List ℕ := [
  0xd, 0x13, 0x15, 0x16, 0x17, 0x18,
  0x29, 0x2a, 0x2b, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x4b4a491747,0x67), (0x46454341403e,0x45),
  (0x4f40,0x2824), (0x4342,0x1006),
  (0x4a4540,0xb04), (0x4b474642413d,0xe01),
  (0x4f4e4d4a4948454443403f3e,0x5855), (0x464543,0xd03),
  (0x43073e,0x6535), (0x4a4948454443403f3e,0xe0b),
  (0x4b49484746444342413f3e3d,0x401), (0x484743423f,0x6c4b47),
  (0x494844433f3e,0xe04), (0x3f,0x6c0f05),
  (0x48433e,0x6f6c6a), (0x4645444241403f3d,0x706b0b01),
  (0x4e,0x706f100f0e), (0x4f1840,0x2623201f),
  (0x4f4d464340312a163e,0x6b541f1e03), (0x46311645,0x6a504e240d),
  (0x4f130e40,0x5549280a08), (0x4e493f,0x6b6a0f0604),
  (0x48474342,0x4b470f05), (0x46312a1645,0x6f551f1e03),
  (0x49440e093f,0x6c6a4b2904), (0x4a46433f3e,0x520d0504),
  (0x4a362b170e0d49,0x6b6a65592a), (0x480944,0x706f6a54352310),
  (0x4b474642,0x260e0503), (0x4c4740130d3f,0x65590a080604),
  (0x4e3f,0x706f6c100e05), (0x90744,0x706c65542310),
  (0x4f0940,0x7058352410), (0x4936173f,0x6c5a584b230f),
  (0x49362b173f,0x6c54472a2805), (0x4e48474342,0x706f4b47100e05),
  (0x4f4d4543403e,0x6f6b5554), (0x4e362b170e0d3f,0x65592a2823),
  (0x48474342414016153f,0x5249444326), (0x45,0x2826230d06),
  (0x413d,0x26050301), (0x403f,0x6c260d0b05),
  (0x4a45,0x260f0d04), (0x184f,0x23201f0f0d0b),
  (0x1845,0x24201f0d06), (0x413e3d,0x6c520d0501),
  (0x413f3d,0x6c260f0301), (0x450943,0x6c6b5452352803),
  (0x460942,0x705835262303), (0x454342,0x282623100d),
  (0x2b0e4e,0x5a5447352a292305), (0x4d130d48,0x6c65594947260d0a0804),
  (0x46090743,0x6b6554282603), (0x46454340,0x260f0b03),
  (0x413f3e3d,0x520f0d01), (0x46090744,0x6b655852230d),
  (0x362b1749,0x54472a280f), (0x4644430942,0x70545235280d),
  (0x4b4746423f,0x6c260f0e03), (0x464543413d,0x260d0501),
  (0x4c130e0940,0x6f4b35100a08), (0x46312a181745,0x6f585452504f1f1e03),
  (0x464543403f3e,0x520d0b05), (0x464543413f3e3d,0x520f0301),
  (0x4e362b18170e0d3f,0x65592a2624201f), (0x4f48474342411816153f,0x5249444323201f),
  (0x4d4c454442411817153e,0x55504f47444326), (0x4c45434240312a181609073e,0x654b49201e)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node03

namespace Node04

def banned : ℕ := 0x39c35eb9a76a77059e9d6d6a5415

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x3e3d,0x45), (0x41403f3d,0x40),
  (0x422a2916153d,0x43), (0x4645434241403e3d,0x706b),
  (0x3f3e,0x5226), (0x41403d,0x1107),
  (0x484744423f1c173e,0x1a15), (0x46454241403d,0x100c0602),
  (0x4b4a4947464543423f1c173e,0x6f6a), (0x36170e0d4e,0x66655957534c48),
  (0x4c2c291d181541,0x3c3736272207), (0x4b45444241403f1d1c17163d,0x4f322e0e02),
  (0x4b4a494741403f22173d,0x34322f2e), (0x403f,0x2607),
  (0x413e3d,0x5211), (0x4846454241403e1d1c3d,0x575352200c02),
  (0x464342413e2a291d183d,0x635e0602), (0x4b4a494741403f221c3d,0x6463605e),
  (0x49483f17163e,0x4f200e04), (0x4846454241403e1d163d,0x4f2726220c02),
  (0x4c4b4a4740362c2217153d,0x5348383722), (0x4b4a4741403d,0x100e0604),
  (0x4b4744413f2a29221d1c173d,0x2018130e06), (0x4b362c17150e0d41,0x6559534827261a18),
  (0x4a4645312c16150e0d41,0x6a656059534834272618), (0x4947464541403f363122163d,0x6a60322f2e1a),
  (0x4c46454240312c1d1c1716153d,0x6f64575248383734322e222015)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node04

namespace Node05

def banned : ℕ := 0x39c35eb9a76a99cae69d6d6a5415

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x41403f3d,0x33), (0x41403f3e,0x45),
  (0x403f,0x2607), (0x403f3e,0x5211),
  (0x422a2916153d,0x432c), (0x484744423f1d1c18173e,0x1813),
  (0x4a1d40,0x200604), (0x4a48401d163e,0x4f1004),
  (0x4645434241403e3d,0x706b3f3b), (0x413f3d,0x2611),
  (0x41403d,0x1107), (0x41403e3d,0x5226),
  (0x413f3e3d,0x5207), (0x4645434241403e1c3d,0x6f6a3e3a),
  (0x4846454241403e163d,0x4f200c02), (0x4b4a494741403f1c3d,0x6463605e),
  (0x4b4847413e1d163d,0x4f0e06), (0x4a4847403e1816153d,0x43201004),
  (0x4847464541403e2a291d183d,0x2c0c02), (0x4b4a4947464543423f22173e,0x706b3e3a),
  (0x48474645444341403f22173d,0x6f6a3f3b1a15), (0x4f4e4a4740362c22153d,0x3b3a22),
  (0x464541312c161540,0x6b5e3f18), (0x43423e312c16153d,0x705e3b18),
  (0x464541312c2a29161540,0x70633b13), (0x43423e312c2a2916153d,0x6b633f13),
  (0x464541312c2217161540,0x706f6a6463603f18), (0x4b4a494741403f221c173d,0x706f6b6a),
  (0x4b4a4741403d,0x100e0604), (0x494443312c221c3e,0x705e433f3e3a130e04),
  (0x4c4a454342312a163e,0x6b633b36180402), (0x4847454340312c2a2916153d,0x705e3f131002),
  (0x4f40,0x3f3e31271a18), (0x504f4c,0x11100e0c0a09),
  (0x4f4a45,0x3f3a2d221815110402), (0x4a221749,0x2722100e07),
  (0x4f221d1840,0x3b3a31271513), (0x4f4d4543403e,0x6f6b572d1815),
  (0x4948443631171643,0x6f603a15), (0x4e4d4a4745423f3e,0x6f6a645e5331270e0c0402),
  (0x4b4a494741403f22173d,0x3f3e3b3a), (0x4f4d4a4742312c1d183e,0x6a5e53433f311a070402),
  (0x4f4d454340221d1c183e,0x706a572d1a13), (0x504a4536311d18171541,0x70635348433e1a100a09),
  (0x4847454340312c16153d,0x6b633b181002), (0x4c4b4a4740362c2217153d,0x53482d2c22),
  (0x4c4a47452c221d18171642,0x6f6a666460430402), (0x4c46454240312c221d1716153d,0x706b6a645752483a2d222015),
  (0x4947464541403f36311c17163d,0x6a64635e3e1a), (0x4947464541403f3631221c163d,0x706f6b603e1a),
  (0x4c46454240312c221d1c1716153d,0x6f645752483f3e3b2d222015), (0x4f4e4a4745362c1d1817160e0d42,0x6f6b65645e595348430402)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node05

namespace Node06

def banned : ℕ := 0x39cdaab9acd6770ae6e6ad6a5415

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x3f3d,0x52), (0x41403f3e,0x40),
  (0x4a40,0x604), (0x41403d,0x1107),
  (0x48473e3d,0x1006), (0x4b47413d,0x100e),
  (0x4b48413e,0xe06), (0x4a4847403e3d,0x1004),
  (0x422a2916153d,0x5b2c), (0x4944422a291c1716153d,0x6f6a0e04),
  (0x4846454241403e1d163d,0x4f0c02), (0x403f,0x5f07),
  (0x413f3d,0x5f11), (0x413f3e,0x3311),
  (0x403f3e3d,0x3307), (0x4b4a494741403f221c3d,0x33312d2c),
  (0x4b4a494741403f22173d,0x625f5d5b), (0x4645434241403e3d,0x706b2521),
  (0x4b4a494741403f3d,0x706f6b6a), (0x464541312c161540,0x6b442518),
  (0x43423e312c16153d,0x70442118), (0x4645434241403e2a293d,0x49441813),
  (0x4b4a494741403f1d1c3d,0x2524211f), (0x4b4a4947464543423f3e,0x6f6a2521),
  (0x464541312c2a29161540,0x70492113), (0x43423e312c2a2916153d,0x6b492513),
  (0x464541312c221c181740,0x6b4a494624211f18), (0x464541312c2a29221c181740,0x704a464425241f13),
  (0x4f40,0x3c3125241a18), (0x4f4a1d45,0x38372d251f1815110402),
  (0x4f221840,0x3c31211f1513), (0x4f4a221d1845,0x38372d24211a13110402),
  (0x4948443631171643,0x6f4a2415), (0x484744423f22183e,0x4a46241f1813),
  (0x484744423f221c181716153e,0x4944241f1a15)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node06

namespace Node07

def banned : ℕ := 0x39eeb075acd66e6b70e6ad6b1445

def rows : List ℕ := [
  0x15, 0x16, 0x17, 0x18, 0x1c, 0x1d,
  0x22, 0x29, 0x2a, 0x2c, 0x31, 0x36,
  0x3c]

noncomputable def pairs : List PairCode := [
  (0x3f3d,0x52), (0x3f3e3d,0x40),
  (0x4a40,0x604), (0x2a1642,0x4f38),
  (0x4846454443421d1c3e,0x241f), (0x4a48401d163e,0x4f1004),
  (0x413f3d,0x5f0f), (0x413f3e,0x3305),
  (0x464543,0x4a461a15), (0x4b4a494741403f221c3d,0x33302c2b),
  (0x3b134c,0x5b5a4f), (0x4b48413e,0xe06),
  (0x4c2c2922181541,0x3d39302b2a05), (0x464542,0x100c0602),
  (0x4c422c2a291816153d,0x4f2c2a), (0x4846452a1d3e,0x380c02),
  (0x4e413f36170e0d3d,0x65615c5a5958540f), (0x4b4a494741403f22173d,0x615f5c5b),
  (0x4b4a494741403f3d,0x706f6b6a), (0x46451c17161543,0x49441813),
  (0x484442221d1c183e,0x4a4625211813), (0x484442221d181716153e,0x494425211a15)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node07

end Support425.Case4
