import Binary425Exact.SupportDecode
import Binary425Exact.SupportCase1Action

/-! Forced supports for the 110-product system, proved in dependency order.
Each node checks all 8191 nonzero sums of its thirteen forms. -/

set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16384
namespace Support425.Case1
open SupportTree425 SupportDecode425 SupportAction425

namespace Node01

def banned : ℕ := 0x3ebff3ffbffb4eb8c7ff6f8454a

def rows : List ℕ := [
  0x7, 0x8, 0x9, 0xd, 0x13, 0x15,
  0x16, 0x17, 0x18, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x464442,0xa), (0x50184f,0x65),
  (0x4e4c4947,0x6), (0x4b4948464443,0x2d),
  (0x464342,0x2e03), (0x504f4e4c4b4a4947,0x6b05),
  (0x4b4948464443413f3e,0x1), (0x504f4d464543,0x3a39),
  (0x4b4947413f17153d,0x1211), (0x504f4a4948454443403f3e,0x6d),
  (0x504f4c4a49484745444342,0x2f), (0x4f45,0x6c0d0c08),
  (0x504f4e4c46454442,0x6c190c), (0x4a49484745444342,0x3c190d)]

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

def banned : ℕ := 0x3e86ebff23afffbff7d03ff51c8

def rows : List ℕ := [
  0x7, 0x8, 0x9, 0xd, 0xe, 0x15,
  0x16, 0x17, 0x18, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x504f4c41403d,0x20), (0x504e4d4a494847,0x5d),
  (0x4b4a47,0x2206), (0x4b492b47,0x6b28),
  (0x41403e3d,0x6e03), (0x4a4945444018173f,0x410a),
  (0x4f4e4a494544403f,0x430b), (0x4b4a4746454241403d,0x1f02),
  (0x504f4d4c4b4a48474645434241403e3d,0x6d0e), (0x4a49484745444342403f3e3d,0x600201),
  (0x501816154d,0x650c), (0x504f4d4c4645434241403e3d,0x6e6c),
  (0x504d48474441403f3e0d083d,0x5703), (0x4b4948464443413f3e,0x601f01),
  (0x403f3e3d,0x610b01), (0x4a49,0x490605),
  (0x4c484744403f,0x6c6248), (0x504f4d4c4b4a4847,0x6b0a),
  (0x4f4c4b4544403f,0x484743), (0x4844420e0d09073e,0x6d6c481b02),
  (0x4b4947,0x492205), (0x464342413e16153d,0x60594941),
  (0x4b4948464443413f0d083e,0x6c57491f0c01), (0x4b490d0847,0x6c6057220c05),
  (0x4f4b484745,0x6c624743), (0x4f4c4542403d,0x221f0c0501),
  (0x4c4742403f0908073e,0x631b0e02), (0x4e4d4c4948474443423f3e3d,0x6d430201),
  (0x4f4c4847464544434241403f3e3d,0x60490c)]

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

def banned : ℕ := 0x3e87eb5effb1dafd5fbf7a8567a

def rows : List ℕ := [
  0xd, 0xe, 0x13, 0x15, 0x16, 0x17,
  0x18, 0x1c, 0x1d, 0x22, 0x29, 0x2a,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x4b,0xe0c), (0x4b4947,0x15),
  (0x4c4740130d3f,0x3f08), (0x4b4a4746450e0d090742,0x43),
  (0x41403f3e,0x6e01), (0x48464443080742,0x6c03),
  (0x4b224a,0x6b6559), (0x4644221842,0x524d),
  (0x4e090849,0x3a2c), (0x45444009073f,0x3e09),
  (0x4b4a0e0d47,0x3e3a), (0x454442,0x6e6d6b6203),
  (0x4645444341403f09073e,0x6d6b3701), (0x4b490e0d47,0x2e2c),
  (0x41403d,0x3a1309), (0x504f1d164c,0x3a37351709),
  (0x4b4947464442413f1c1716153d,0x171211), (0x41403e,0x613a01),
  (0x4643411d163e,0x6d6b3a35230901), (0x464544221c1816090843,0x6e6d23),
  (0x504f4e4d4a431d18090842,0x625923)]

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

def banned : ℕ := 0x2ebd7bff3ff7ff8cc7ff37050c8

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0xe, 0x13, 0x15,
  0x16, 0x17, 0x29, 0x2a, 0x2b, 0x2c,
  0x31]

noncomputable def pairs : List PairCode := [
  (0x4b4947,0x5), (0x504f4d464543,0x5e),
  (0x4b4947413f3d,0x13), (0x4e4a484744130e093f,0x630e),
  (0x504f4d4645130d090843,0x5c), (0x504f4e4d4c4a48464544434240130d09083e,0x14),
  (0x4d45,0x6c69), (0x4c4740130d3f,0x4b330a06),
  (0x49440d083f,0x6e6b57), (0x504d4b484643413e,0x6d01),
  (0x461643,0x6c65), (0x4d46451643,0x6965),
  (0x4f4e4a494544403f,0x320b), (0x4f4d4a130d090848,0x906),
  (0x4b494846440d0843,0x6c572d0c), (0x4e4d4a4845130d090844,0x312e),
  (0x4b4947403f,0x2d0b09), (0x4a494544403f,0x310a09),
  (0x504f4d4645130943,0x6c57310c), (0x4c4740130d09083f,0x6b692e18)]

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

def banned : ℕ := 0x3e86eb5c79abffbfffff3e05358

def rows : List ℕ := [
  0x8, 0x9, 0xd, 0xe, 0x13, 0x15,
  0x16, 0x17, 0x18, 0x1c, 0x29, 0x2a,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x4a49,0x6), (0x4b4947,0x15),
  (0x504f4c,0xb), (0x4a494544403f,0x4743),
  (0x504f4c41403d,0x13), (0x4b490e0d090847,0x6b),
  (0x4e4b4a490e0d090847,0x5d), (0x4542,0x140e03),
  (0x4e4a4844,0x6c62), (0x49440e093f,0x6e57),
  (0x4b4948464443413f3e,0x6001), (0x4f4c4a130d090847,0x52463f),
  (0x4b4a494542,0x140c03), (0x504d461c1643,0x6c544e4d0c08),
  (0x461c43,0x6c6554), (0x504d4643,0x6c520c08),
  (0x4e49454442,0x6e6d621403), (0x4b490e0d0847,0x6d63620e),
  (0x504f4d4c4b4a480e0d090847,0x5452)]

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

def banned : ℕ := 0x1e86ebff23afffbff7c03ff51c8

def rows : List ℕ := [
  0x7, 0x9, 0xd, 0xe, 0x13, 0x15,
  0x16, 0x17, 0x18, 0x29, 0x2a, 0x2b,
  0x2c]

noncomputable def pairs : List PairCode := [
  (0x504f4c41403d,0x20), (0x504e4d4a494847,0x5d),
  (0x41403e3d,0x6e03), (0x4e4944130e093f,0x6361),
  (0x4f4e4a494544403f,0x430b), (0x4a4945444018173f,0x410a),
  (0x504f4d4c4b4a48130e47,0x4b48), (0x504d48474441403f3e13093d,0x5703),
  (0x504f4d4c4b4a48474645434241403e130e093d,0x6362), (0x4b4a4746454241400e0d09073d,0x431b),
  (0x501816154d,0x650c), (0x504d4b48464341130d09083e,0x6d1f01),
  (0x504d4b130d090848,0x6b2205), (0x4b4a47,0x222106),
  (0x504f4d4c4645434241403e3d,0x6e6c6a), (0x4a49484745444342403f3e3d,0x600201),
  (0x4b4a4746454241403d,0x211f02), (0x4b4a484741403e3d,0x6d6c0e03),
  (0x4f4c4b4544403f,0x484743), (0x403f,0x470b05),
  (0x403f3e3d,0x610b01), (0x41403f3e3d,0x610503),
  (0x4b4a130d090847,0x6a2206), (0x4b4a484746454342,0x6c6b0a03),
  (0x480e0d44,0x6c6b623306), (0x464342413e16153d,0x60594941),
  (0x4b4948464443413f130d09083e,0x6a601f01), (0x3f,0x6e6105),
  (0x4c484744403f,0x6c6a6248), (0x4844420e0d09073e,0x6d6c481b02),
  (0x3e3d,0x61470501), (0x504b,0xb0a0605),
  (0x3f3e3d,0x6e4701), (0x41403f,0x470301),
  (0x504641,0xc0b06050201), (0x4b4947,0x49222105),
  (0x504d494847,0x6b6a49), (0x4f4b484745,0x6c6a624743),
  (0x46454241403d,0x221f0602), (0x4b49130d090847,0x6a492205),
  (0x4a49484745444342,0x61600b02), (0x4b4948464443413f3e,0x60211f01),
  (0x4e4d49484443413f130d09083d,0x6a62471f0302), (0x4f4c4847464544434241403f3e3d,0x60490c)]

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

def banned : ℕ := 0x2e836bdbbdf7ff3ff3ff7c85482

def rows : List ℕ := [
  0x9, 0xd, 0xe, 0x13, 0x15, 0x16,
  0x17, 0x1c, 0x29, 0x2a, 0x2b, 0x2c,
  0x30]

noncomputable def pairs : List PairCode := [
  (0x504f4c,0x9), (0x504f4c41403d,0x13),
  (0x504f4e4b4a130e080749,0x4f), (0x504f4e4b4a1c16130e080749,0x52),
  (0x41403f,0x301), (0x464542,0x1606),
  (0x504e4c4644130e080742,0x1607), (0x4b4a49,0xe0c),
  (0x504f4e4c4b4a49484440,0x6d60), (0x504e4c4b49474644130e080742,0x1505),
  (0x4c424013073e,0x57330c06), (0x42073e,0x634b330e0a06),
  (0x4e4d4a4845130e080744,0x5f5c46), (0x4e4d4a4845171644,0x62616059),
  (0x4d48451644,0x6e6d6c65), (0x4b4a0e0d47,0x695c3327),
  (0x4a4941403e,0x6107060401), (0x464543,0x625f0e0a),
  (0x4b49461716130e43,0x6c594b460a), (0x3e,0x6e0703),
  (0x4f4a130e40,0x6e69615c4b), (0x504f4e4b4a494645130e080744,0xe03),
  (0x44080743,0x6b624b03), (0x46080743,0x6e6d695f4b0a),
  (0x504e13094c,0x6c60570c0a), (0x504e4644413f,0x6e6c696001),
  (0x4843414008073f,0x6c5f4b01), (0x4c46444113093f,0x6e69570c0a01),
  (0x4b49460e09080743,0x6b62615c570c), (0x4f4a464441130e093f,0x63615c0e01),
  (0x504f4e4645130e080744,0xc03)]

def kids : List ℕ := []

noncomputable def sub : List ℕ := []

theorem inputs : testRows data rows = true := by decide +kernel

theorem outputs : testBlocks data pairs = true := by decide +kernel

theorem masks : testMasks data banned pairs kids sub = true := by decide +kernel

theorem sums : testSums data rows pairs sub = true := by decide +kernel

theorem forced : Forced system points banned :=
  step enumeration coordinates banned rows pairs kids sub (by simp [kids]) inputs outputs masks sums

end Node07

end Support425.Case1
